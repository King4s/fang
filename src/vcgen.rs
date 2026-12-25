use std::collections::{BTreeSet, HashMap};

use crate::ast::{Block, CheckedProgram, Expr, ExprKind, Function, Span, Stmt, Type};
pub use crate::formula::{Formula, Term, VcKind, VerificationCondition};
use crate::formula::{collect_modified_vars, SymVal};

pub fn generate_vcs(checked: &CheckedProgram) -> Vec<VerificationCondition> {
    let mut gen = VcGen {
        checked,
        vcs: Vec::new(),
        next_vc_id: 1,
        fresh_id: 1,
        current_fn: None,
        env: HashMap::new(),
        var_types: HashMap::new(),
        path_conds: Vec::new(),
        seq_facts: Vec::new(),
        f64_axiom_pairs: BTreeSet::new(),
        result_val: None,
        spec_depth: 0,
        terminated: false,
        loop_stack: Vec::new(),
    };
    for f in &checked.program.functions {
        if f.attrs.trusted || f.attrs.unproved {
            continue;
        }
        gen.verify_fn(f);
    }
    gen.vcs
}

struct LoopCtx {
    invariants: Vec<Expr>,
    decreases: Option<Expr>,
    dec_before: Option<Term>,
    for_next: Option<(String, Term)>,
}

pub(crate) struct VcGen<'a> {
    pub(crate) checked: &'a CheckedProgram,
    pub(crate) vcs: Vec<VerificationCondition>,
    pub(crate) next_vc_id: usize,
    pub(crate) fresh_id: usize,
    pub(crate) current_fn: Option<&'a Function>,
    pub(crate) env: HashMap<String, SymVal>,
    pub(crate) var_types: HashMap<String, Type>,
    pub(crate) path_conds: Vec<Formula>,
    pub(crate) seq_facts: Vec<Formula>,
    pub(crate) f64_axiom_pairs: BTreeSet<(String, String)>,
    pub(crate) result_val: Option<SymVal>,
    pub(crate) spec_depth: usize,
    pub(crate) terminated: bool,
    loop_stack: Vec<LoopCtx>,
}

impl<'a> VcGen<'a> {
    pub(crate) fn fresh_name(&mut self, prefix: &str) -> String {
        let id = self.fresh_id;
        self.fresh_id += 1;
        format!("__{}_{}", prefix, id)
    }

    pub(crate) fn emit(
        &mut self,
        kind: VcKind,
        description: impl Into<String>,
        span: Span,
        goal: Formula,
    ) {
        if self.terminated {
            return;
        }
        let fn_name = self.current_fn.map(|f| f.name.clone()).unwrap_or_default();
        let mut premises = self.path_conds.clone();
        premises.extend(self.seq_facts.iter().cloned());
        let vc = VerificationCondition {
            id: self.next_vc_id,
            function: fn_name,
            kind,
            description: description.into(),
            span,
            premises,
            goal,
        };
        self.next_vc_id += 1;
        self.vcs.push(vc);
    }

    pub(crate) fn assume_type_bounds(&mut self, term: &Term, ty: &Type) {
        self.assume_type_bounds_depth(term, ty, 0);
    }

    fn assume_type_bounds_depth(&mut self, term: &Term, ty: &Type, depth: usize) {
        if let Some((min, max)) = ty.int_bounds() {
            self.path_conds.push(Formula::Ge(term.clone(), Term::Int(min)));
            self.path_conds.push(Formula::Le(term.clone(), Term::Int(max)));
        } else if ty.is_seq() {
            let len_t = Term::Len(Box::new(term.clone()));
            self.path_conds.push(Formula::Ge(len_t.clone(), Term::Int(0)));
            if let Type::Array(_, n) = ty {
                self.path_conds.push(Formula::Eq(len_t, Term::Int(*n as i128)));
            } else {
                self.path_conds
                    .push(Formula::Le(len_t, Term::Int(u64::MAX as i128)));
            }
        } else if let Type::Struct(name) = ty {
            if depth < 3 {
                if let Some(def) = self.checked.struct_map.get(name).cloned() {
                    for fld in def.fields {
                        let ft = Term::Field(Box::new(term.clone()), fld.name);
                        self.assume_type_bounds_depth(&ft, &fld.ty, depth + 1);
                    }
                }
            }
        }
    }

    pub(crate) fn fresh_sym(&mut self, prefix: &str, ty: &Type) -> SymVal {
        let name = self.fresh_name(prefix);
        match ty {
            Type::Bool => SymVal::Bool(Formula::Atom(name)),
            _ => {
                let t = Term::Var(name);
                self.assume_type_bounds(&t, ty);
                SymVal::Int(t)
            }
        }
    }

    fn verify_fn(&mut self, f: &'a Function) {
        self.current_fn = Some(f);
        self.env.clear();
        self.var_types.clear();
        self.path_conds.clear();
        self.seq_facts.clear();
        self.f64_axiom_pairs.clear();
        self.result_val = None;
        self.terminated = false;

        for c in &self.checked.program.consts {
            self.var_types.insert(c.name.clone(), c.ty.clone());
            let val = match &c.ty {
                Type::Bool => {
                    let b = self.eval_formula(&c.value, false);
                    let atom = Formula::Atom(c.name.clone());
                    self.path_conds.push(Formula::Implies(Box::new(atom.clone()), Box::new(b.clone())));
                    self.path_conds.push(Formula::Implies(Box::new(b), Box::new(atom.clone())));
                    SymVal::Bool(atom)
                }
                _ => {
                    let t = Term::Var(c.name.clone());
                    self.assume_type_bounds(&t, &c.ty);
                    let init = self.eval_expr(&c.value, false);
                    if let SymVal::Int(it) = &init {
                        if !c.ty.is_seq() {
                            self.path_conds.push(Formula::Eq(t.clone(), it.clone()));
                        } else {
                            self.path_conds.push(Formula::Eq(
                                Term::Len(Box::new(t.clone())),
                                Term::Len(Box::new(it.clone())),
                            ));
                        }
                    }
                    SymVal::Int(t)
                }
            };
            self.env.insert(c.name.clone(), val);
        }

        for p in &f.params {
            self.var_types.insert(p.name.clone(), p.ty.clone());
            let val = match &p.ty {
                Type::Bool => SymVal::Bool(Formula::Atom(p.name.clone())),
                _ => {
                    let t = Term::Var(p.name.clone());
                    self.assume_type_bounds(&t, &p.ty);
                    SymVal::Int(t)
                }
            };
            self.env.insert(p.name.clone(), val);
        }

        for req in &f.requires {
            let cond = self.eval_formula(req, false);
            self.path_conds.push(cond);
        }

        let body_val = self.eval_block(&f.body);
        if !self.terminated && !f.ensures.is_empty() {
            let ret = body_val.unwrap_or(SymVal::Int(Term::Int(0)));
            self.check_postconditions(f, &ret, f.body.span);
        }
        self.current_fn = None;
    }

    fn check_postconditions(&mut self, f: &Function, ret_val: &SymVal, _span: Span) {
        let prev_res = self.result_val.replace(ret_val.clone());
        for ens in &f.ensures {
            let goal = self.eval_formula(ens, false);
            self.emit(
                VcKind::Postcondition,
                format!("postcondition of '{}' holds", f.name),
                ens.span,
                goal,
            );
        }
        self.result_val = prev_res;
    }

    pub(crate) fn eval_block(&mut self, block: &Block) -> Option<SymVal> {
        let saved_keys: BTreeSet<String> = self.env.keys().cloned().collect();
        for stmt in &block.stmts {
            if self.terminated {
                break;
            }
            self.exec_stmt(stmt);
        }
        let tail = if !self.terminated {
            block.tail.as_ref().map(|e| self.eval_expr(e, true))
        } else {
            None
        };
        let outer_keys: Vec<String> = self
            .env
            .keys()
            .filter(|k| !saved_keys.contains(*k))
            .cloned()
            .collect();
        for k in outer_keys {
            self.env.remove(&k);
        }
        tail
    }

    fn exec_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let val = self.eval_expr(value, true);
                let ty = self.checked.expr_type(value).clone();
                self.var_types.insert(name.clone(), ty);
                self.env.insert(name.clone(), val);
            }
            Stmt::Assign { name, value, .. } => {
                let val = self.eval_expr(value, true);
                self.env.insert(name.clone(), val);
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                span,
            } => {
                let arr_term = self
                    .env
                    .get(target)
                    .cloned()
                    .unwrap_or_else(|| SymVal::Int(Term::Var(target.clone())))
                    .into_term();
                let idx_term = self.eval_term(index, true);
                let val_term = self.eval_term(value, true);
                let len_t = Term::Len(Box::new(arr_term.clone()));
                self.emit(
                    VcKind::BoundsCheck,
                    "index is within bounds for mutation (0 <= idx && idx < len)",
                    *span,
                    Formula::And(vec![
                        Formula::Ge(idx_term.clone(), Term::Int(0)),
                        Formula::Lt(idx_term.clone(), len_t.clone()),
                    ]),
                );
                let next_arr = Term::Store(
                    Box::new(arr_term.clone()),
                    Box::new(idx_term),
                    Box::new(val_term),
                );
                self.seq_facts.push(Formula::Eq(
                    Term::Len(Box::new(next_arr.clone())),
                    len_t,
                ));
                self.env.insert(target.clone(), SymVal::Int(next_arr));
            }
            Stmt::FieldAssign {
                target,
                field,
                value,
                ..
            } => {
                let s_old = self
                    .env
                    .get(target)
                    .cloned()
                    .unwrap_or_else(|| SymVal::Int(Term::Var(target.clone())))
                    .into_term();
                let val_term = self.eval_term(value, true);
                let s_next = Term::Var(self.fresh_name(target));
                self.seq_facts.push(Formula::Eq(
                    Term::Field(Box::new(s_next.clone()), field.clone()),
                    val_term,
                ));
                if let Some(Type::Struct(sname)) = self.var_types.get(target).cloned() {
                    if let Some(def) = self.checked.struct_map.get(&sname) {
                        for fdef in &def.fields {
                            if &fdef.name != field {
                                self.seq_facts.push(Formula::Eq(
                                    Term::Field(Box::new(s_next.clone()), fdef.name.clone()),
                                    Term::Field(Box::new(s_old.clone()), fdef.name.clone()),
                                ));
                            }
                        }
                    }
                }
                self.env.insert(target.clone(), SymVal::Int(s_next));
            }
            Stmt::For {
                var,
                start,
                end,
                invariants,
                body,
                ..
            } => {
                self.exec_for(var, start, end, invariants, body);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                span,
            } => {
                self.exec_while(cond, invariants, decreases.as_ref(), body, *span);
            }
            Stmt::Assert { expr, span } => {
                let goal = self.eval_formula(expr, false);
                self.emit(VcKind::Assertion, "assertion holds", *span, goal.clone());
                self.path_conds.push(goal);
            }
            Stmt::Assume { expr, .. } => {
                let f = self.eval_formula(expr, false);
                self.path_conds.push(f);
            }
            Stmt::Break(_) => {
                self.terminated = true;
            }
            Stmt::Continue(_) => {
                if let Some(ctx) = self.loop_stack.last() {
                    let invariants = ctx.invariants.clone();
                    let decreases = ctx.decreases.clone();
                    let dec_before = ctx.dec_before.clone();
                    let for_next = ctx.for_next.clone();
                    let saved_var = for_next
                        .as_ref()
                        .and_then(|(v, next)| self.env.insert(v.clone(), SymVal::Int(next.clone())));
                    for inv in &invariants {
                        let goal = self.eval_formula(inv, false);
                        self.emit(
                            VcKind::LoopInvariantPreserved,
                            "loop invariant is preserved on continue",
                            inv.span,
                            goal,
                        );
                    }
                    if let (Some(d), Some(before)) = (&decreases, dec_before) {
                        let after = self.eval_term(d, false);
                        self.emit(
                            VcKind::LoopTerminationDecreases,
                            "decreases measure strictly decreases on continue",
                            d.span,
                            Formula::Lt(after, before),
                        );
                    }
                    if let Some((v, _)) = for_next {
                        if let Some(old) = saved_var {
                            self.env.insert(v, old);
                        }
                    }
                }
                self.terminated = true;
            }
            Stmt::Return { value, span } => {
                let ret = value
                    .as_ref()
                    .map(|e| self.eval_expr(e, true))
                    .unwrap_or(SymVal::Int(Term::Int(0)));
                if let Some(f) = self.current_fn {
                    self.check_postconditions(f, &ret, *span);
                }
                self.terminated = true;
            }
            Stmt::Print { expr, .. } => {
                let _ = self.eval_expr(expr, true);
            }
            Stmt::Expr(expr) => {
                let _ = self.eval_expr(expr, true);
            }
        }
    }

    pub(crate) fn havoc_preserving_seq_len(&mut self, prefix: &str, var: &str, ty: &Type) {
        let old_len = if ty.is_seq() && !matches!(ty, Type::Vec(_)) {
            self.env
                .get(var)
                .cloned()
                .map(|v| Term::Len(Box::new(v.into_term())))
        } else {
            None
        };
        let sym = self.fresh_sym(&format!("{}_{}", prefix, var), ty);
        if let Some(olen) = old_len {
            let new_len = Term::Len(Box::new(sym.clone().into_term()));
            self.path_conds.push(Formula::Eq(new_len, olen));
        }
        self.env.insert(var.to_string(), sym);
    }

    fn exec_for(
        &mut self,
        var: &str,
        start: &Expr,
        end: &Expr,
        invariants: &[Expr],
        body: &Block,
    ) {
        let s = self.eval_term(start, true);
        let e = self.eval_term(end, true);
        let iter_ty = self.checked.expr_type(start).clone();

        // 1. Invariants hold on entry when s <= e
        let prev_var = self.env.insert(var.to_string(), SymVal::Int(s.clone()));
        let prev_ty = self.var_types.insert(var.to_string(), iter_ty.clone());
        let saved_pcs_init = self.path_conds.clone();
        self.path_conds.push(Formula::Le(s.clone(), e.clone()));
        for inv in invariants {
            let goal = self.eval_formula(inv, false);
            self.emit(
                VcKind::LoopInvariantInit,
                "for loop invariant holds on entry",
                inv.span,
                goal,
            );
        }
        self.path_conds = saved_pcs_init;

        let mut modified = BTreeSet::new();
        collect_modified_vars(body, &mut modified);
        let modified: Vec<String> = modified
            .into_iter()
            .filter(|v| v != var && self.env.contains_key(v))
            .collect();

        // 2. Arbitrary iteration: s <= i < e, invariants hold
        let saved_env = self.env.clone();
        let saved_pcs = self.path_conds.clone();
        let saved_term = self.terminated;

        for mv in &modified {
            if let Some(ty) = self.var_types.get(mv).cloned() {
                self.havoc_preserving_seq_len("for", mv, &ty);
            }
        }
        let i_sym = self.fresh_sym(&format!("iter_{}", var), &iter_ty).into_term();
        self.path_conds.push(Formula::Ge(i_sym.clone(), s.clone()));
        self.path_conds.push(Formula::Lt(i_sym.clone(), e.clone()));
        self.env.insert(var.to_string(), SymVal::Int(i_sym.clone()));
        for inv in invariants {
            let f = self.eval_formula(inv, false);
            self.path_conds.push(f);
        }

        self.loop_stack.push(LoopCtx {
            invariants: invariants.to_vec(),
            decreases: None,
            dec_before: None,
            for_next: Some((var.to_string(), Term::add(i_sym.clone(), Term::Int(1)))),
        });
        let _ = self.eval_block(body);
        self.loop_stack.pop();

        if !self.terminated {
            self.env
                .insert(var.to_string(), SymVal::Int(Term::add(i_sym, Term::Int(1))));
            for inv in invariants {
                let goal = self.eval_formula(inv, false);
                self.emit(
                    VcKind::LoopInvariantPreserved,
                    "for loop invariant is preserved",
                    inv.span,
                    goal,
                );
            }
        }

        // 3. Post-loop: restore, havoc modified vars, assume invariants at var = end if s <= e
        self.env = saved_env;
        self.path_conds = saved_pcs;
        self.terminated = saved_term;
        for mv in &modified {
            if let Some(ty) = self.var_types.get(mv).cloned() {
                self.havoc_preserving_seq_len("postfor", mv, &ty);
            }
        }
        let has_break = block_has_break(body);
        if !has_break {
            self.env.insert(var.to_string(), SymVal::Int(e.clone()));
        }
        let mut post_invs = Vec::new();
        for inv in invariants {
            post_invs.push(self.eval_formula(inv, false));
        }
        if !post_invs.is_empty() {
            if has_break {
                self.path_conds.push(Formula::and_all(post_invs));
            } else {
                self.path_conds.push(Formula::implies(
                    Formula::Le(s, e),
                    Formula::and_all(post_invs),
                ));
            }
        }
        if let Some(old) = prev_var {
            self.env.insert(var.to_string(), old);
        } else {
            self.env.remove(var);
        }
        if let Some(old_t) = prev_ty {
            self.var_types.insert(var.to_string(), old_t);
        } else {
            self.var_types.remove(var);
        }
    }

    fn exec_while(
        &mut self,
        cond: &Expr,
        invariants: &[Expr],
        decreases: Option<&Expr>,
        body: &Block,
        _span: Span,
    ) {
        // 1. Invariants hold on entry
        for inv in invariants {
            let goal = self.eval_formula(inv, false);
            self.emit(
                VcKind::LoopInvariantInit,
                "loop invariant holds on entry",
                inv.span,
                goal,
            );
        }

        let mut modified = BTreeSet::new();
        collect_modified_vars(body, &mut modified);
        let modified: Vec<String> = modified
            .into_iter()
            .filter(|v| self.env.contains_key(v))
            .collect();

        // 2. Arbitrary iteration state
        let saved_env = self.env.clone();
        let saved_pcs = self.path_conds.clone();
        let saved_term = self.terminated;

        for var in &modified {
            if let Some(ty) = self.var_types.get(var).cloned() {
                self.havoc_preserving_seq_len("loop", var, &ty);
            }
        }
        for inv in invariants {
            let f = self.eval_formula(inv, false);
            self.path_conds.push(f);
        }
        let cond_f = self.eval_formula(cond, true);
        self.path_conds.push(cond_f);

        let dec_before = decreases.map(|d| {
            let t = self.eval_term(d, false);
            self.emit(
                VcKind::LoopTerminationNonNeg,
                "decreases measure is non-negative",
                d.span,
                Formula::Ge(t.clone(), Term::Int(0)),
            );
            t
        });

        self.loop_stack.push(LoopCtx {
            invariants: invariants.to_vec(),
            decreases: decreases.cloned(),
            dec_before: dec_before.clone(),
            for_next: None,
        });
        let _ = self.eval_block(body);
        self.loop_stack.pop();

        if !self.terminated {
            for inv in invariants {
                let goal = self.eval_formula(inv, false);
                self.emit(
                    VcKind::LoopInvariantPreserved,
                    "loop invariant is preserved",
                    inv.span,
                    goal,
                );
            }
            if let (Some(d), Some(before)) = (decreases, dec_before) {
                let after = self.eval_term(d, false);
                self.emit(
                    VcKind::LoopTerminationDecreases,
                    "decreases measure strictly decreases",
                    d.span,
                    Formula::Lt(after, before),
                );
            }
        }

        // 3. Post-loop state
        self.env = saved_env;
        self.path_conds = saved_pcs;
        self.terminated = saved_term;
        for var in &modified {
            if let Some(ty) = self.var_types.get(var).cloned() {
                self.havoc_preserving_seq_len("post", var, &ty);
            }
        }
        for inv in invariants {
            let f = self.eval_formula(inv, false);
            self.path_conds.push(f);
        }
        if !block_has_break(body) {
            let exit_cond = self.eval_formula(cond, false);
            self.path_conds.push(Formula::not(exit_cond));
        }
    }
}

fn block_has_break(block: &Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Break(_) => return true,
            Stmt::Expr(e) => {
                if expr_has_break(e) {
                    return true;
                }
            }
            _ => {}
        }
    }
    block.tail.as_ref().is_some_and(|t| expr_has_break(t))
}

fn expr_has_break(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::If {
            then_branch,
            else_branch,
            ..
        } => block_has_break(then_branch) || else_branch.as_ref().is_some_and(block_has_break),
        ExprKind::Match { arms, .. } => arms.iter().any(|a| expr_has_break(&a.body)),
        _ => false,
    }
}

/// Extract deterministic `(type_bounds, requires, ensures)` formulas for a function contract.
/// When `param_aliases` is provided, parameter `i` is bound to `param_aliases[i]` so semantic
/// `contract-diff` works seamlessly even across parameter renames.
pub(crate) fn extract_fn_contract_formulas(
    checked: &CheckedProgram,
    f: &Function,
    param_aliases: Option<&[String]>,
) -> (Vec<Formula>, Vec<Formula>, Vec<Formula>) {
    let mut gen = VcGen {
        checked,
        vcs: Vec::new(),
        next_vc_id: 1,
        fresh_id: 1,
        current_fn: Some(f),
        env: HashMap::new(),
        var_types: HashMap::new(),
        path_conds: Vec::new(),
        seq_facts: Vec::new(),
        f64_axiom_pairs: BTreeSet::new(),
        result_val: None,
        spec_depth: 0,
        terminated: false,
        loop_stack: Vec::new(),
    };
    for c in &checked.program.consts {
        gen.var_types.insert(c.name.clone(), c.ty.clone());
        let val = match &c.ty {
            Type::Bool => {
                let b = gen.eval_formula(&c.value, false);
                let atom = Formula::Atom(c.name.clone());
                gen.path_conds.push(Formula::Implies(Box::new(atom.clone()), Box::new(b.clone())));
                gen.path_conds.push(Formula::Implies(Box::new(b), Box::new(atom.clone())));
                SymVal::Bool(atom)
            }
            _ => {
                let t = Term::Var(c.name.clone());
                gen.assume_type_bounds(&t, &c.ty);
                let init = gen.eval_expr(&c.value, false);
                if let SymVal::Int(it) = &init {
                    if !c.ty.is_seq() {
                        gen.path_conds.push(Formula::Eq(t.clone(), it.clone()));
                    } else {
                        gen.path_conds.push(Formula::Eq(
                            Term::Len(Box::new(t.clone())),
                            Term::Len(Box::new(it.clone())),
                        ));
                    }
                }
                SymVal::Int(t)
            }
        };
        gen.env.insert(c.name.clone(), val);
    }
    for (i, p) in f.params.iter().enumerate() {
        let sym_name = param_aliases
            .and_then(|a| a.get(i))
            .map(|s| s.as_str())
            .unwrap_or(p.name.as_str());
        gen.var_types.insert(p.name.clone(), p.ty.clone());
        let val = match &p.ty {
            Type::Bool => SymVal::Bool(Formula::Atom(sym_name.to_string())),
            _ => {
                let t = Term::Var(sym_name.to_string());
                gen.assume_type_bounds(&t, &p.ty);
                SymVal::Int(t)
            }
        };
        gen.env.insert(p.name.clone(), val);
    }
    if f.ret_type != Type::Unit {
        gen.result_val = Some(match &f.ret_type {
            Type::Bool => SymVal::Bool(Formula::Atom("result".into())),
            _ => {
                let rt = Term::Var("result".into());
                gen.assume_type_bounds(&rt, &f.ret_type);
                SymVal::Int(rt)
            }
        });
    }
    let mut bounds = gen.path_conds.clone();
    let reqs: Vec<Formula> = f.requires.iter().map(|r| gen.eval_formula(r, false)).collect();
    bounds.extend(gen.seq_facts.drain(..));
    let ens: Vec<Formula> = f.ensures.iter().map(|e| gen.eval_formula(e, false)).collect();
    bounds.extend(gen.seq_facts.drain(..));
    (bounds, reqs, ens)
}
