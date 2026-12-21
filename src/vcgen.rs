use std::collections::{BTreeSet, HashMap};

use crate::ast::{
    BinOp, Block, CheckedProgram, Expr, ExprKind, Function, Span, Stmt, Type, UnOp,
};
pub use crate::formula::{Formula, Term, VcKind, VerificationCondition};
use crate::formula::{collect_modified_vars, merge_sym_val, SymVal};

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
        result_val: None,
        spec_depth: 0,
        terminated: false,
    };
    for f in &checked.program.functions {
        if f.attrs.trusted || f.attrs.unproved {
            continue;
        }
        gen.verify_fn(f);
    }
    gen.vcs
}

struct VcGen<'a> {
    checked: &'a CheckedProgram,
    vcs: Vec<VerificationCondition>,
    next_vc_id: usize,
    fresh_id: usize,
    current_fn: Option<&'a Function>,
    env: HashMap<String, SymVal>,
    var_types: HashMap<String, Type>,
    path_conds: Vec<Formula>,
    result_val: Option<SymVal>,
    spec_depth: usize,
    terminated: bool,
}

impl<'a> VcGen<'a> {
    fn fresh_name(&mut self, prefix: &str) -> String {
        let id = self.fresh_id;
        self.fresh_id += 1;
        format!("__{}_{}", prefix, id)
    }

    fn emit(&mut self, kind: VcKind, description: impl Into<String>, span: Span, goal: Formula) {
        if self.terminated {
            return;
        }
        let fn_name = self.current_fn.map(|f| f.name.clone()).unwrap_or_default();
        let vc = VerificationCondition {
            id: self.next_vc_id,
            function: fn_name,
            kind,
            description: description.into(),
            span,
            premises: self.path_conds.clone(),
            goal,
        };
        self.next_vc_id += 1;
        self.vcs.push(vc);
    }

    fn assume_type_bounds(&mut self, term: &Term, ty: &Type) {
        if let Some((min, max)) = ty.int_bounds() {
            self.path_conds.push(Formula::Ge(term.clone(), Term::Int(min)));
            self.path_conds.push(Formula::Le(term.clone(), Term::Int(max)));
        } else if ty.is_seq() {
            let len_t = Term::Len(Box::new(term.clone()));
            self.path_conds.push(Formula::Ge(len_t.clone(), Term::Int(0)));
            if let Type::Array(_, n) = ty {
                self.path_conds.push(Formula::Eq(len_t, Term::Int(*n as i128)));
            } else {
                self.path_conds.push(Formula::Le(len_t, Term::Int(u64::MAX as i128)));
            }
        }
    }

    fn fresh_sym(&mut self, prefix: &str, ty: &Type) -> SymVal {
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
        self.result_val = None;
        self.terminated = false;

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

    fn check_postconditions(&mut self, f: &Function, ret_val: &SymVal, span: Span) {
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
        let _ = span;
    }

    fn eval_block(&mut self, block: &Block) -> Option<SymVal> {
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
        // Remove block-local variables while keeping updated outer variables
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
            Stmt::While { cond, invariants, decreases, body, span } => {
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

    fn exec_while(
        &mut self,
        cond: &Expr,
        invariants: &[Expr],
        decreases: Option<&Expr>,
        body: &Block,
        span: Span,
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

        // Collect modified outer variables
        let mut modified = BTreeSet::new();
        collect_modified_vars(body, &mut modified);
        let modified: Vec<String> = modified
            .into_iter()
            .filter(|v| self.env.contains_key(v))
            .collect();

        // 2. Arbitrary iteration state: havoc modified vars, assume invariants & cond
        let saved_env = self.env.clone();
        let saved_pcs = self.path_conds.clone();
        let saved_term = self.terminated;

        for var in &modified {
            if let Some(ty) = self.var_types.get(var).cloned() {
                let sym = self.fresh_sym(&format!("loop_{}", var), &ty);
                self.env.insert(var.clone(), sym);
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

        let _ = self.eval_block(body);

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

        // 3. Post-loop state: restore base path_conds, havoc modified vars, assume invariants & !cond
        self.env = saved_env;
        self.path_conds = saved_pcs;
        self.terminated = saved_term;
        for var in &modified {
            if let Some(ty) = self.var_types.get(var).cloned() {
                let sym = self.fresh_sym(&format!("post_{}", var), &ty);
                self.env.insert(var.clone(), sym);
            }
        }
        for inv in invariants {
            let f = self.eval_formula(inv, false);
            self.path_conds.push(f);
        }
        let exit_cond = self.eval_formula(cond, false);
        self.path_conds.push(Formula::not(exit_cond));
        let _ = span;
    }

    fn eval_term(&mut self, expr: &Expr, check_runtime: bool) -> Term {
        self.eval_expr(expr, check_runtime).into_term()
    }

    fn eval_formula(&mut self, expr: &Expr, check_runtime: bool) -> Formula {
        self.eval_expr(expr, check_runtime).into_formula()
    }

    fn eval_expr(&mut self, expr: &Expr, check_runtime: bool) -> SymVal {
        let ty = self.checked.expr_type(expr).clone();
        match &expr.kind {
            ExprKind::IntLit(n) => SymVal::Int(Term::Int(*n)),
            ExprKind::BoolLit(b) => SymVal::Bool(Formula::Bool(*b)),
            ExprKind::Var(name) => self
                .env
                .get(name)
                .cloned()
                .unwrap_or_else(|| {
                    if ty == Type::Bool {
                        SymVal::Bool(Formula::Atom(name.clone()))
                    } else {
                        SymVal::Int(Term::Var(name.clone()))
                    }
                }),
            ExprKind::Result => self.result_val.clone().unwrap_or(SymVal::Int(Term::Var("result".into()))),
            ExprKind::Unary(op, inner) => match op {
                UnOp::Not => SymVal::Bool(Formula::not(self.eval_formula(inner, check_runtime))),
                UnOp::Neg => {
                    let t = self.eval_term(inner, check_runtime);
                    let res = Term::neg(t);
                    if check_runtime {
                        if let Some((min, max)) = ty.int_bounds() {
                            self.emit(
                                VcKind::Overflow,
                                format!("unary negation stays within {} bounds", ty),
                                expr.span,
                                Formula::And(vec![
                                    Formula::Ge(res.clone(), Term::Int(min)),
                                    Formula::Le(res.clone(), Term::Int(max)),
                                ]),
                            );
                        }
                    }
                    SymVal::Int(res)
                }
            },
            ExprKind::Binary(op, lhs, rhs) => self.eval_binary(*op, lhs, rhs, &ty, expr.span, check_runtime),
            ExprKind::If { cond, then_branch, else_branch } => {
                let c = self.eval_formula(cond, check_runtime);
                let base_env = self.env.clone();
                let base_pcs = self.path_conds.clone();

                // Then branch
                self.path_conds.push(c.clone());
                let then_term = self.terminated;
                let then_val = self.eval_block(then_branch);
                let then_env = self.env.clone();
                let then_terminated = self.terminated;

                // Else branch
                self.env = base_env.clone();
                self.path_conds = base_pcs.clone();
                self.terminated = then_term;
                self.path_conds.push(Formula::not(c.clone()));
                let else_val = else_branch.as_ref().and_then(|eb| self.eval_block(eb));
                let else_env = self.env.clone();
                let else_terminated = self.terminated;

                // Merge state
                self.path_conds = base_pcs;
                self.env = base_env;
                self.terminated = then_terminated && else_terminated;

                if then_terminated && !else_terminated {
                    self.env = else_env;
                    self.path_conds.push(Formula::not(c));
                    return else_val.unwrap_or(SymVal::Int(Term::Int(0)));
                }
                if else_terminated && !then_terminated {
                    self.env = then_env;
                    self.path_conds.push(c);
                    return then_val.unwrap_or(SymVal::Int(Term::Int(0)));
                }

                // Merge variables modified in either branch
                let keys: Vec<String> = self.env.keys().cloned().collect();
                for k in keys {
                    let tv = then_env.get(&k);
                    let ev = else_env.get(&k);
                    if let (Some(t), Some(e)) = (tv, ev) {
                        let merged = merge_sym_val(&c, t, e);
                        self.env.insert(k, merged);
                    }
                }

                match (then_val, else_val) {
                    (Some(tv), Some(ev)) => merge_sym_val(&c, &tv, &ev),
                    (Some(tv), None) => tv,
                    (None, Some(ev)) => ev,
                    (None, None) => SymVal::Int(Term::Int(0)),
                }
            }
            ExprKind::Call { callee, args } => self.eval_call(callee, args, &ty, expr.span, check_runtime),
            ExprKind::Index { base, index } => {
                let bt = self.eval_term(base, check_runtime);
                let it = self.eval_term(index, check_runtime);
                if check_runtime {
                    let len_t = Term::Len(Box::new(bt.clone()));
                    self.emit(
                        VcKind::BoundsCheck,
                        "index is within bounds (0 <= idx && idx < len)",
                        expr.span,
                        Formula::And(vec![
                            Formula::Ge(it.clone(), Term::Int(0)),
                            Formula::Lt(it.clone(), len_t),
                        ]),
                    );
                }
                let sel = Term::Select(Box::new(bt), Box::new(it));
                if ty == Type::Bool {
                    SymVal::Bool(Formula::Ne(sel, Term::Int(0)))
                } else {
                    SymVal::Int(sel)
                }
            }
            ExprKind::Len(base) => {
                let bt = self.eval_term(base, check_runtime);
                SymVal::Int(Term::Len(Box::new(bt)))
            }
            ExprKind::ArrayLit(elems) => {
                let name = self.fresh_name("arr");
                let arr = Term::Var(name);
                self.path_conds.push(Formula::Eq(
                    Term::Len(Box::new(arr.clone())),
                    Term::Int(elems.len() as i128),
                ));
                for (i, e) in elems.iter().enumerate() {
                    let val = self.eval_term(e, check_runtime);
                    self.path_conds.push(Formula::Eq(
                        Term::Select(Box::new(arr.clone()), Box::new(Term::Int(i as i128))),
                        val,
                    ));
                }
                SymVal::Int(arr)
            }
            ExprKind::StructLit { name, fields } => {
                let sym = Term::Var(self.fresh_name(name));
                for (fname, fexpr) in fields {
                    let val = self.eval_term(fexpr, check_runtime);
                    self.path_conds.push(Formula::Eq(
                        Term::Field(Box::new(sym.clone()), fname.clone()),
                        val,
                    ));
                }
                SymVal::Int(sym)
            }
            ExprKind::FieldAccess { base, field } => {
                let bt = self.eval_term(base, check_runtime);
                let fld = Term::Field(Box::new(bt), field.clone());
                if ty == Type::Bool {
                    SymVal::Bool(Formula::Ne(fld, Term::Int(0)))
                } else {
                    SymVal::Int(fld)
                }
            }
            ExprKind::Cast { expr: inner, ty: target } => {
                let t = self.eval_term(inner, check_runtime);
                if check_runtime {
                    if let Some((min, max)) = target.int_bounds() {
                        self.emit(
                            VcKind::Overflow,
                            format!("cast to {} stays in bounds [{}, {}]", target, min, max),
                            expr.span,
                            Formula::And(vec![
                                Formula::Ge(t.clone(), Term::Int(min)),
                                Formula::Le(t.clone(), Term::Int(max)),
                            ]),
                        );
                    }
                }
                SymVal::Int(t)
            }
        }
    }

    fn eval_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        res_ty: &Type,
        span: Span,
        check_runtime: bool,
    ) -> SymVal {
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                let res = match op {
                    BinOp::Add => Term::add(lt, rt),
                    BinOp::Sub => Term::sub(lt, rt),
                    BinOp::Mul => Term::mul(lt, rt),
                    _ => unreachable!(),
                };
                if check_runtime {
                    if let Some((min, max)) = res_ty.int_bounds() {
                        self.emit(
                            VcKind::Overflow,
                            format!("arithmetic '{}' does not overflow {}", op, res_ty),
                            span,
                            Formula::And(vec![
                                Formula::Ge(res.clone(), Term::Int(min)),
                                Formula::Le(res.clone(), Term::Int(max)),
                            ]),
                        );
                    }
                }
                SymVal::Int(res)
            }
            BinOp::Div | BinOp::Mod => {
                let lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                if check_runtime {
                    self.emit(
                        VcKind::DivByZero,
                        format!("divisor for '{}' is non-zero", op),
                        span,
                        Formula::Ne(rt.clone(), Term::Int(0)),
                    );
                    if res_ty.is_signed() {
                        if let Some((min, _)) = res_ty.int_bounds() {
                            self.emit(
                                VcKind::Overflow,
                                format!("signed '{}' does not overflow {}/-1", op, res_ty),
                                span,
                                Formula::not(Formula::And(vec![
                                    Formula::Eq(lt.clone(), Term::Int(min)),
                                    Formula::Eq(rt.clone(), Term::Int(-1)),
                                ])),
                            );
                        }
                    }
                }
                let res = if op == BinOp::Div {
                    Term::div(lt, rt)
                } else {
                    Term::rem(lt, rt)
                };
                SymVal::Int(res)
            }
            BinOp::Eq => {
                if self.checked.expr_type(lhs) == &Type::Bool {
                    let lf = self.eval_formula(lhs, check_runtime);
                    let rf = self.eval_formula(rhs, check_runtime);
                    SymVal::Bool(Formula::And(vec![
                        Formula::implies(lf.clone(), rf.clone()),
                        Formula::implies(rf, lf),
                    ]))
                } else {
                    SymVal::Bool(Formula::Eq(
                        self.eval_term(lhs, check_runtime),
                        self.eval_term(rhs, check_runtime),
                    ))
                }
            }
            BinOp::Ne => {
                if self.checked.expr_type(lhs) == &Type::Bool {
                    let lf = self.eval_formula(lhs, check_runtime);
                    let rf = self.eval_formula(rhs, check_runtime);
                    SymVal::Bool(Formula::not(Formula::And(vec![
                        Formula::implies(lf.clone(), rf.clone()),
                        Formula::implies(rf, lf),
                    ])))
                } else {
                    SymVal::Bool(Formula::Ne(
                        self.eval_term(lhs, check_runtime),
                        self.eval_term(rhs, check_runtime),
                    ))
                }
            }
            BinOp::Lt => SymVal::Bool(Formula::Lt(
                self.eval_term(lhs, check_runtime),
                self.eval_term(rhs, check_runtime),
            )),
            BinOp::Le => SymVal::Bool(Formula::Le(
                self.eval_term(lhs, check_runtime),
                self.eval_term(rhs, check_runtime),
            )),
            BinOp::Gt => SymVal::Bool(Formula::Gt(
                self.eval_term(lhs, check_runtime),
                self.eval_term(rhs, check_runtime),
            )),
            BinOp::Ge => SymVal::Bool(Formula::Ge(
                self.eval_term(lhs, check_runtime),
                self.eval_term(rhs, check_runtime),
            )),
            BinOp::And => {
                let lf = self.eval_formula(lhs, check_runtime);
                let rf = self.eval_formula(rhs, check_runtime);
                SymVal::Bool(Formula::And(vec![lf, rf]))
            }
            BinOp::Or => {
                let lf = self.eval_formula(lhs, check_runtime);
                let rf = self.eval_formula(rhs, check_runtime);
                SymVal::Bool(Formula::Or(vec![lf, rf]))
            }
            BinOp::Implies => {
                let lf = self.eval_formula(lhs, check_runtime);
                let rf = self.eval_formula(rhs, check_runtime);
                SymVal::Bool(Formula::implies(lf, rf))
            }
        }
    }

    fn eval_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        ret_ty: &Type,
        span: Span,
        check_runtime: bool,
    ) -> SymVal {
        // Inline spec function calls
        if let Some(sp) = self.checked.spec_map.get(callee).cloned() {
            let arg_vals: Vec<SymVal> = args.iter().map(|a| self.eval_expr(a, false)).collect();
            if self.spec_depth > 8 {
                let ts: Vec<Term> = arg_vals.into_iter().map(|v| v.into_term()).collect();
                return SymVal::Int(Term::App(callee.to_string(), ts));
            }
            let saved_env = self.env.clone();
            self.spec_depth += 1;
            for (p, v) in sp.params.iter().zip(arg_vals) {
                self.env.insert(p.name.clone(), v);
            }
            let out = self.eval_expr(&sp.body, false);
            self.spec_depth -= 1;
            self.env = saved_env;
            return out;
        }

        // Runtime function call: check preconditions, havoc return, assume postconditions
        let arg_vals: Vec<SymVal> = args
            .iter()
            .map(|a| self.eval_expr(a, check_runtime))
            .collect();

        if let Some(f) = self.checked.fn_map.get(callee).cloned() {
            let saved_env = self.env.clone();
            let saved_res = self.result_val.clone();

            for (p, v) in f.params.iter().zip(arg_vals.iter()) {
                self.env.insert(p.name.clone(), v.clone());
            }

            if check_runtime {
                for req in &f.requires {
                    let goal = self.eval_formula(req, false);
                    self.emit(
                        VcKind::Precondition,
                        format!("precondition of '{}' holds at call site", callee),
                        span,
                        goal,
                    );
                }
            }

            let ret = self.fresh_sym(&format!("ret_{}", callee), ret_ty);
            self.result_val = Some(ret.clone());
            let mut post_facts = Vec::new();
            for ens in &f.ensures {
                post_facts.push(self.eval_formula(ens, false));
            }

            self.env = saved_env;
            self.result_val = saved_res;
            self.path_conds.extend(post_facts);
            return ret;
        }

        self.fresh_sym("call", ret_ty)
    }
}
