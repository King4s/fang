use std::collections::{BTreeSet, HashMap};

use crate::ast::{Block, CheckedProgram, Function, Span, Stmt, Type};
pub use crate::formula::{Formula, Term, VcKind, VerificationCondition};
use crate::formula::SymVal;
use crate::vcgen_loop::LoopCtx;

pub fn generate_vcs(checked: &CheckedProgram) -> Vec<VerificationCondition> {
    generate_vcs_with_ptr_bits(checked, 64)
}

pub fn generate_vcs_with_ptr_bits(
    checked: &CheckedProgram,
    ptr_bits: u32,
) -> Vec<VerificationCondition> {
    let mut gen = VcGen {
        checked,
        vcs: Vec::new(),
        next_vc_id: 1,
        fresh_id: 1,
        ptr_bits,
        current_fn: None,
        env: HashMap::new(),
        var_types: HashMap::new(),
        param_entry_env: HashMap::new(),
        scope_shadows: Vec::new(),
        path_conds: Vec::new(),
        seq_facts: Vec::new(),
        f64_axiom_pairs: BTreeSet::new(),
        result_val: None,
        spec_depth: 0,
        terminated: false,
        loop_stack: Vec::new(),
        fn_entry_measure: None,
    };
    for f in &checked.program.functions {
        if f.attrs.trusted || f.attrs.unproved || f.attrs.prop_test {
            continue;
        }
        gen.verify_fn(f);
    }
    gen.vcs
}

pub(crate) type ShadowEntry = (Option<SymVal>, Option<Type>);

pub(crate) struct VcGen<'a> {
    pub(crate) checked: &'a CheckedProgram,
    pub(crate) vcs: Vec<VerificationCondition>,
    pub(crate) next_vc_id: usize,
    pub(crate) fresh_id: usize,
    pub(crate) ptr_bits: u32,
    pub(crate) current_fn: Option<&'a Function>,
    pub(crate) env: HashMap<String, SymVal>,
    pub(crate) var_types: HashMap<String, Type>,
    pub(crate) param_entry_env: HashMap<String, SymVal>,
    pub(crate) scope_shadows: Vec<HashMap<String, ShadowEntry>>,
    pub(crate) path_conds: Vec<Formula>,
    pub(crate) seq_facts: Vec<Formula>,
    pub(crate) f64_axiom_pairs: BTreeSet<(String, String)>,
    pub(crate) result_val: Option<SymVal>,
    pub(crate) spec_depth: usize,
    pub(crate) terminated: bool,
    pub(crate) loop_stack: Vec<LoopCtx>,
    pub(crate) fn_entry_measure: Option<Term>,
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
        if let Type::MutRef(inner) = ty {
            self.assume_type_bounds_depth(term, inner, depth);
            return;
        }
        if let Some((min, max)) = ty.int_bounds_for(self.ptr_bits) {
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
        self.param_entry_env.clear();
        self.scope_shadows.clear();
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
        self.param_entry_env = self.env.clone();

        for req in &f.requires {
            let cond = self.eval_formula(req, false);
            self.path_conds.push(cond);
        }

        self.fn_entry_measure = None;
        if let Some(dec) = &f.decreases {
            let entry_m = self.eval_term(dec, false);
            self.emit(
                VcKind::LoopTerminationNonNeg,
                format!("function '{}' decreases measure is non-negative at entry", f.name),
                dec.span,
                Formula::Ge(entry_m.clone(), Term::Int(0)),
            );
            self.fn_entry_measure = Some(entry_m);
        }

        let body_val = self.eval_block(&f.body);
        if !self.terminated && !f.ensures.is_empty() {
            let ret = body_val.unwrap_or(SymVal::Int(Term::Int(0)));
            self.check_postconditions(f, &ret, f.body.span);
        }
        self.fn_entry_measure = None;
        self.current_fn = None;
    }

    pub(crate) fn check_postconditions(&mut self, f: &Function, ret_val: &SymVal, _span: Span) {
        let saved_env = self.env.clone();
        let prev_res = self.result_val.replace(ret_val.clone());
        for p in &f.params {
            if matches!(p.ty, Type::MutSlice(_) | Type::MutRef(_)) {
                for frame in &self.scope_shadows {
                    if let Some((orig, _)) = frame.get(&p.name) {
                        if let Some(val) = orig {
                            self.env.insert(p.name.clone(), val.clone());
                        }
                        break;
                    }
                }
            } else if let Some(entry_val) = self.param_entry_env.get(&p.name) {
                self.env.insert(p.name.clone(), entry_val.clone());
            }
        }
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
        self.env = saved_env;
    }

    pub(crate) fn eval_block(&mut self, block: &Block) -> Option<SymVal> {
        self.scope_shadows.push(HashMap::new());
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
        if let Some(shadows) = self.scope_shadows.pop() {
            for (k, (old_val, old_ty)) in shadows {
                if let Some(v) = old_val {
                    self.env.insert(k.clone(), v);
                } else {
                    self.env.remove(&k);
                }
                if let Some(t) = old_ty {
                    self.var_types.insert(k, t);
                } else {
                    self.var_types.remove(&k);
                }
            }
        }
        tail
    }

    fn exec_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let val = self.eval_expr(value, true);
                let ty = self.checked.expr_type(value).clone();
                if let Some(frame) = self.scope_shadows.last_mut() {
                    frame
                        .entry(name.clone())
                        .or_insert_with(|| (self.env.get(name).cloned(), self.var_types.get(name).cloned()));
                }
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
                // Evaluate RHS first, then index, and only then read target (matching Rust).
                let val_term = self.eval_term(value, true);
                let idx_term = self.eval_term(index, true);
                let arr_term = self
                    .env
                    .get(target)
                    .cloned()
                    .unwrap_or_else(|| SymVal::Int(Term::Var(target.clone())))
                    .into_term();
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
                // Evaluate RHS first, then read target struct (matching Rust).
                let val_term = self.eval_term(value, true);
                let s_old = self
                    .env
                    .get(target)
                    .cloned()
                    .unwrap_or_else(|| SymVal::Int(Term::Var(target.clone())))
                    .into_term();
                let s_next = Term::Var(self.fresh_name(target));
                self.seq_facts.push(Formula::Eq(
                    Term::Field(Box::new(s_next.clone()), field.clone()),
                    val_term,
                ));
                let sname_opt = match self.var_types.get(target).cloned() {
                    Some(Type::Struct(sname)) => Some(sname),
                    Some(Type::MutRef(inner)) => match *inner {
                        Type::Struct(sname) => Some(sname),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(sname) = sname_opt {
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
            Stmt::DerefAssign { target, value, .. } => {
                let v = self.eval_expr(value, true);
                self.env.insert(target.clone(), v);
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
                if let Some(ctx) = self.loop_stack.last() {
                    let invariants = ctx.invariants.clone();
                    let loop_depth = ctx.loop_scope_depth;
                    self.eval_in_loop_scope(loop_depth, |this| {
                        for inv in &invariants {
                            let goal = this.eval_formula(inv, false);
                            this.emit(
                                VcKind::LoopInvariantPreserved,
                                "loop invariant holds on break",
                                inv.span,
                                goal,
                            );
                        }
                    });
                }
                self.terminated = true;
            }
            Stmt::Continue(_) => {
                if let Some(ctx) = self.loop_stack.last() {
                    let invariants = ctx.invariants.clone();
                    let decreases = ctx.decreases.clone();
                    let dec_before = ctx.dec_before.clone();
                    let for_next = ctx.for_next.clone();
                    let loop_depth = ctx.loop_scope_depth;
                    self.eval_in_loop_scope(loop_depth, |this| {
                        let saved_var = for_next
                            .as_ref()
                            .and_then(|(v, next)| this.env.insert(v.clone(), SymVal::Int(next.clone())));
                        for inv in &invariants {
                            let goal = this.eval_formula(inv, false);
                            this.emit(
                                VcKind::LoopInvariantPreserved,
                                "loop invariant is preserved on continue",
                                inv.span,
                                goal,
                            );
                        }
                        if let (Some(d), Some(before)) = (&decreases, dec_before) {
                            let after = this.eval_term(d, false);
                            this.emit(
                                VcKind::LoopTerminationDecreases,
                                "decreases measure strictly decreases on continue",
                                d.span,
                                Formula::Lt(after, before),
                            );
                        }
                        if let Some((v, _)) = for_next {
                            if let Some(old) = saved_var {
                                this.env.insert(v, old);
                            }
                        }
                    });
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

    fn eval_in_loop_scope<R>(&mut self, loop_depth: usize, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved_env = self.env.clone();
        let saved_types = self.var_types.clone();
        if loop_depth < self.scope_shadows.len() {
            for frame in self.scope_shadows[loop_depth..].iter().rev() {
                for (k, (old_val, old_ty)) in frame {
                    if let Some(v) = old_val {
                        self.env.insert(k.clone(), v.clone());
                    } else {
                        self.env.remove(k);
                    }
                    if let Some(t) = old_ty {
                        self.var_types.insert(k.clone(), t.clone());
                    } else {
                        self.var_types.remove(k);
                    }
                }
            }
        }
        let res = f(self);
        self.env = saved_env;
        self.var_types = saved_types;
        res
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
        ptr_bits: 64,
        current_fn: Some(f),
        env: HashMap::new(),
        var_types: HashMap::new(),
        param_entry_env: HashMap::new(),
        scope_shadows: Vec::new(),
        path_conds: Vec::new(),
        seq_facts: Vec::new(),
        f64_axiom_pairs: BTreeSet::new(),
        result_val: None,
        spec_depth: 0,
        terminated: false,
        loop_stack: Vec::new(),
        fn_entry_measure: None,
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
        gen.env.insert(p.name.clone(), val.clone());
        let old_val = if matches!(p.ty, Type::MutSlice(_) | Type::MutRef(_)) {
            let ot = Term::Var(format!("old_{}", sym_name));
            gen.assume_type_bounds(&ot, &p.ty);
            SymVal::Int(ot)
        } else {
            val
        };
        gen.param_entry_env.insert(p.name.clone(), old_val);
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
    bounds.append(&mut gen.seq_facts);
    let ens: Vec<Formula> = f.ensures.iter().map(|e| gen.eval_formula(e, false)).collect();
    bounds.append(&mut gen.seq_facts);
    (bounds, reqs, ens)
}
