use crate::ast::{BinOp, Expr, ExprKind, Span, Type};
use crate::formula::{extract_root_var, merge_sym_val, Formula, SymVal, Term, VcKind};
use crate::vcgen::VcGen;

impl<'a> VcGen<'a> {
    pub(crate) fn eval_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        ret_ty: &Type,
        span: Span,
        check_runtime: bool,
    ) -> SymVal {
        match callee {
            "read_i64" => return self.fresh_sym("stdin", &Type::I64),
            "vec_new" => {
                let arr = Term::Var(self.fresh_name("vec"));
                self.seq_facts
                    .push(Formula::Eq(Term::Len(Box::new(arr.clone())), Term::Int(0)));
                return SymVal::Int(arr);
            }
            "sqrt_f64" => {
                if let Some(arg) = args.first() {
                    let t = self.eval_term(arg, check_runtime);
                    if check_runtime {
                        let goal = self.f64_cmp(BinOp::Ge, t, Self::f64_zero());
                        self.emit(
                            VcKind::Assertion,
                            "sqrt_f64 argument is non-negative (x >= 0.0)",
                            span,
                            goal,
                        );
                    }
                }
                return self.fresh_sym("sqrt", &Type::F64);
            }
            "str_from" | "str_concat" | "read_line" | "fs_read" => {
                for a in args {
                    let _ = self.eval_expr(a, check_runtime);
                }
                return self.fresh_sym("str", &Type::String);
            }
            "str_len" => {
                for a in args {
                    let _ = self.eval_expr(a, check_runtime);
                }
                return self.fresh_sym("strlen", &Type::Usize);
            }
            "fs_write" => {
                for a in args {
                    let _ = self.eval_expr(a, check_runtime);
                }
                return SymVal::Bool(Formula::Atom(self.fresh_name("io_ok")));
            }
            "test_assert" | "assert_eq" => {
                for a in args {
                    let _ = self.eval_expr(a, check_runtime);
                }
                return SymVal::Int(Term::Int(0));
            }
            _ => {}
        }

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
                if self.current_fn.map(|c| c.name == callee) == Some(true) {
                    if let Some(dec) = &f.decreases {
                        let next_m = self.eval_term(dec, false);
                        self.emit(
                            VcKind::LoopTerminationNonNeg,
                            format!("recursive call to '{}' decreases measure is non-negative", callee),
                            span,
                            Formula::Ge(next_m.clone(), Term::Int(0)),
                        );
                        if let Some(entry_m) = self.fn_entry_measure.clone() {
                            self.emit(
                                VcKind::LoopTerminationDecreases,
                                format!("recursive call to '{}' decreases measure strictly decreases", callee),
                                span,
                                Formula::Lt(next_m, entry_m),
                            );
                        }
                    }
                }
            }

            let ret = self.fresh_sym(&format!("ret_{}", callee), ret_ty);

            // Restore caller env first, then havoc any `&mut [T]` arguments BEFORE evaluating
            // `ensures` so postconditions describe the post-call array state rather than the old one.
            self.env = saved_env;
            let mut post_mut_vals: Vec<(String, SymVal)> = Vec::new();
            for (p, a) in f.params.iter().zip(args.iter()) {
                if matches!(p.ty, Type::MutSlice(_) | Type::MutRef(_)) {
                    let target = match &a.kind {
                        ExprKind::Ref { expr, .. } => &expr.kind,
                        other => other,
                    };
                    match target {
                        ExprKind::Var(name) => {
                            if let Some(ty) = self.var_types.get(name).cloned() {
                                self.havoc_preserving_seq_len("mut", name, &ty);
                                if let Some(new_val) = self.env.get(name).cloned() {
                                    post_mut_vals.push((p.name.clone(), new_val));
                                }
                            }
                        }
                        ExprKind::FieldAccess { base, field } => {
                            let mut handled = false;
                            if let ExprKind::Var(root) = &base.kind {
                                if let Some(Type::Struct(sname)) = self.var_types.get(root).cloned() {
                                    if let Some(def) = self.checked.struct_map.get(&sname).cloned() {
                                        let s_old = self
                                            .env
                                            .get(root)
                                            .cloned()
                                            .unwrap_or_else(|| SymVal::Int(Term::Var(root.clone())))
                                            .into_term();
                                        let s_next = Term::Var(self.fresh_name(root));
                                        for fdef in &def.fields {
                                            let old_f = Term::Field(Box::new(s_old.clone()), fdef.name.clone());
                                            let new_f = Term::Field(Box::new(s_next.clone()), fdef.name.clone());
                                            if &fdef.name != field {
                                                self.seq_facts.push(Formula::Eq(new_f, old_f));
                                            } else if fdef.ty.is_seq() {
                                                self.seq_facts.push(Formula::Eq(
                                                    Term::Len(Box::new(new_f)),
                                                    Term::Len(Box::new(old_f)),
                                                ));
                                            }
                                        }
                                        let new_field = Term::Field(Box::new(s_next.clone()), field.clone());
                                        self.env.insert(root.clone(), SymVal::Int(s_next));
                                        post_mut_vals.push((p.name.clone(), SymVal::Int(new_field)));
                                        handled = true;
                                    }
                                }
                            }
                            if !handled {
                                if let Some(root) = extract_root_var(a) {
                                    if let Some(ty) = self.var_types.get(&root).cloned() {
                                        self.havoc_preserving_seq_len("mut", &root, &ty);
                                    }
                                }
                                post_mut_vals.push((p.name.clone(), self.fresh_sym("mut_arg", &p.ty)));
                            }
                        }
                        _ => {
                            if let Some(root) = extract_root_var(a) {
                                if let Some(ty) = self.var_types.get(&root).cloned() {
                                    self.havoc_preserving_seq_len("mut", &root, &ty);
                                }
                            }
                            post_mut_vals.push((p.name.clone(), self.fresh_sym("mut_arg", &p.ty)));
                        }
                    }
                }
            }

            let post_caller_env = self.env.clone();
            let saved_entry_env = self.param_entry_env.clone();
            let mut callee_entry_env = self.env.clone();
            for (p, v) in f.params.iter().zip(arg_vals.iter()) {
                callee_entry_env.insert(p.name.clone(), v.clone());
                self.env.insert(p.name.clone(), v.clone());
            }
            for (pname, new_val) in post_mut_vals {
                self.env.insert(pname, new_val);
            }
            self.param_entry_env = callee_entry_env;
            self.result_val = Some(ret.clone());
            let mut post_facts = Vec::new();
            for ens in &f.ensures {
                post_facts.push(self.eval_formula(ens, false));
            }

            self.param_entry_env = saved_entry_env;
            self.env = post_caller_env;
            self.result_val = saved_res;
            self.path_conds.extend(post_facts);
            return ret;
        }

        self.fresh_sym("call", ret_ty)
    }

    pub(crate) fn eval_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        res_ty: &Type,
        span: Span,
        check_runtime: bool,
    ) -> SymVal {
        let lhs_ty = self.checked.expr_type(lhs).clone();
        if lhs_ty == Type::F64
            && matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
            )
        {
            return self.eval_float_binary(op, lhs, rhs, span, check_runtime);
        }
        if matches!(op, BinOp::Eq | BinOp::Ne) && self.type_contains_float(&lhs_ty) {
            return self.f64_compound_eq_ne(op, lhs, rhs, check_runtime);
        }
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
                    if let Some((min, max)) = res_ty.int_bounds_for(self.ptr_bits) {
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
                        if let Some((min, _)) = res_ty.int_bounds_for(self.ptr_bits) {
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
            BinOp::Shl => {
                let _lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                if check_runtime {
                    if let Some(width) = res_ty.bit_width_for(self.ptr_bits) {
                        self.emit(
                            VcKind::ShiftBounds,
                            format!(
                                "shift amount for '{}' is within [0, {}) for {}",
                                op, width, res_ty
                            ),
                            span,
                            Formula::And(vec![
                                Formula::Ge(rt.clone(), Term::Int(0)),
                                Formula::Lt(rt, Term::Int(width)),
                            ]),
                        );
                    }
                }
                let res = self.fresh_sym("shift", res_ty);
                if res_ty.is_unsigned() {
                    if let SymVal::Int(ref st) = res {
                        self.seq_facts.push(Formula::Ge(st.clone(), Term::Int(0)));
                    }
                }
                res
            }
            BinOp::Shr => {
                let lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                if check_runtime {
                    if let Some(width) = res_ty.bit_width_for(self.ptr_bits) {
                        self.emit(
                            VcKind::ShiftBounds,
                            format!(
                                "shift amount for '{}' is within [0, {}) for {}",
                                op, width, res_ty
                            ),
                            span,
                            Formula::And(vec![
                                Formula::Ge(rt.clone(), Term::Int(0)),
                                Formula::Lt(rt.clone(), Term::Int(width)),
                            ]),
                        );
                    }
                }
                let res = self.fresh_sym("shift", res_ty);
                if res_ty.is_unsigned() {
                    if let SymVal::Int(ref st) = res {
                        self.seq_facts.push(Formula::Ge(st.clone(), Term::Int(0)));
                        self.seq_facts.push(Formula::Le(st.clone(), lt.clone()));
                        if let Term::Int(k) = rt {
                            if (0..63).contains(&k) {
                                let pow = 1i128 << k;
                                self.seq_facts.push(Formula::Le(
                                    Term::mul(Term::Int(pow), st.clone()),
                                    lt.clone(),
                                ));
                                self.seq_facts.push(Formula::Lt(
                                    lt,
                                    Term::add(Term::mul(Term::Int(pow), st.clone()), Term::Int(pow)),
                                ));
                                if let Some((_, max_val)) = res_ty.int_bounds_for(self.ptr_bits) {
                                    let max_shifted = max_val >> k;
                                    self.seq_facts.push(Formula::Le(st.clone(), Term::Int(max_shifted)));
                                }
                            } else if let Some(w) = res_ty.bit_width_for(self.ptr_bits) {
                                if k >= 0 && k < w {
                                    let max_shifted = (1u128 << (w - k)) - 1;
                                    self.seq_facts.push(Formula::Le(st.clone(), Term::Int(max_shifted as i128)));
                                }
                            }
                        }
                    }
                }
                res
            }
            BinOp::BitAnd => {
                let lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                let res = self.fresh_sym("bit", res_ty);
                if let SymVal::Int(ref bt) = res {
                    if res_ty.is_unsigned() {
                        self.seq_facts.push(Formula::Ge(bt.clone(), Term::Int(0)));
                        self.seq_facts.push(Formula::Le(bt.clone(), lt));
                        self.seq_facts.push(Formula::Le(bt.clone(), rt));
                    } else {
                        if let Term::Int(mask) = rt {
                            if mask >= 0 {
                                self.seq_facts.push(Formula::Ge(bt.clone(), Term::Int(0)));
                                self.seq_facts.push(Formula::Le(bt.clone(), Term::Int(mask)));
                            }
                        }
                        if let Term::Int(mask) = lt {
                            if mask >= 0 {
                                self.seq_facts.push(Formula::Ge(bt.clone(), Term::Int(0)));
                                self.seq_facts.push(Formula::Le(bt.clone(), Term::Int(mask)));
                            }
                        }
                    }
                }
                res
            }
            BinOp::BitOr => {
                let lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                let res = self.fresh_sym("bit", res_ty);
                if res_ty.is_unsigned() {
                    if let SymVal::Int(ref bt) = res {
                        self.seq_facts.push(Formula::Ge(bt.clone(), lt.clone()));
                        self.seq_facts.push(Formula::Ge(bt.clone(), rt.clone()));
                        self.seq_facts.push(Formula::Le(bt.clone(), Term::add(lt, rt)));
                    }
                }
                res
            }
            BinOp::BitXor => {
                let lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                let res = self.fresh_sym("bit", res_ty);
                if res_ty.is_unsigned() {
                    if let SymVal::Int(ref bt) = res {
                        self.seq_facts.push(Formula::Ge(bt.clone(), Term::Int(0)));
                        self.seq_facts.push(Formula::Le(bt.clone(), Term::add(lt, rt)));
                    }
                }
                res
            }
            BinOp::Eq => {
                if self.checked.expr_type(lhs) == &Type::Bool {
                    let lf = self.eval_formula(lhs, check_runtime);
                    let rf = self.eval_formula(rhs, check_runtime);
                    SymVal::Bool(Formula::And(vec![
                        Formula::implies(lf.clone(), rf.clone()),
                        Formula::implies(rf, lf),
                    ]))
                } else if self.checked.expr_type(lhs) == &Type::Str {
                    SymVal::Bool(Formula::Atom(self.fresh_name("streq")))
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
                } else if self.checked.expr_type(lhs) == &Type::Str {
                    SymVal::Bool(Formula::Atom(self.fresh_name("strne")))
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
            BinOp::And | BinOp::Or => {
                let lf = self.eval_formula(lhs, check_runtime);
                let cond = if op == BinOp::And {
                    lf.clone()
                } else {
                    Formula::not(lf.clone())
                };
                let pre_env = self.env.clone();
                let pre_term = self.terminated;
                let saved_len = self.path_conds.len();
                self.path_conds.push(cond.clone());
                let rf = self.eval_formula(rhs, check_runtime);
                let extra: Vec<Formula> = self.path_conds.drain(saved_len + 1..).collect();
                let _ = self.path_conds.pop();
                if !extra.is_empty() {
                    self.path_conds
                        .push(Formula::implies(cond.clone(), Formula::and_all(extra)));
                }
                if self.terminated && !pre_term {
                    self.env = pre_env;
                    self.terminated = pre_term;
                    self.path_conds.push(Formula::not(cond));
                } else {
                    let mut merged = pre_env.clone();
                    for (k, pre_v) in &pre_env {
                        if let Some(after_v) = self.env.get(k) {
                            if after_v != pre_v {
                                merged.insert(k.clone(), merge_sym_val(&cond, after_v, pre_v));
                            }
                        }
                    }
                    self.env = merged;
                }
                if op == BinOp::And {
                    SymVal::Bool(Formula::And(vec![lf, rf]))
                } else {
                    SymVal::Bool(Formula::Or(vec![lf, rf]))
                }
            }
            BinOp::Implies => {
                let lf = self.eval_formula(lhs, check_runtime);
                let rf = self.eval_formula(rhs, check_runtime);
                SymVal::Bool(Formula::implies(lf, rf))
            }
        }
    }
}
