use crate::ast::{Expr, ExprKind, MatchPattern, Type, UnOp};
use crate::formula::{merge_sym_val, Formula, SymVal, Term, VcKind};
use crate::vcgen::VcGen;

impl<'a> VcGen<'a> {
    pub(crate) fn eval_term(&mut self, expr: &Expr, check_runtime: bool) -> Term {
        self.eval_expr(expr, check_runtime).into_term()
    }

    pub(crate) fn eval_formula(&mut self, expr: &Expr, check_runtime: bool) -> Formula {
        self.eval_expr(expr, check_runtime).into_formula()
    }

    pub(crate) fn eval_expr(&mut self, expr: &Expr, check_runtime: bool) -> SymVal {
        let ty = self.checked.expr_type(expr).clone();
        match &expr.kind {
            ExprKind::IntLit(n) => SymVal::Int(Term::Int(*n)),
            ExprKind::FloatLit(s) => SymVal::Int(self.f64_lit(s)),
            ExprKind::BoolLit(b) => SymVal::Bool(Formula::Bool(*b)),
            ExprKind::StrLit(_) => SymVal::Int(Term::Var(self.fresh_name("str"))),
            ExprKind::ByteStr(bytes) => {
                let arr = Term::Var(self.fresh_name("bstr"));
                self.seq_facts.push(Formula::Eq(
                    Term::Len(Box::new(arr.clone())),
                    Term::Int(bytes.len() as i128),
                ));
                if bytes.len() <= 32 {
                    for (i, &b) in bytes.iter().enumerate() {
                        self.seq_facts.push(Formula::Eq(
                            Term::Select(Box::new(arr.clone()), Box::new(Term::Int(i as i128))),
                            Term::Int(b as i128),
                        ));
                    }
                }
                SymVal::Int(arr)
            }
            ExprKind::Ref { expr: inner, .. } | ExprKind::Deref(inner) => self.eval_expr(inner, check_runtime),
            ExprKind::Var(name) => self.env.get(name).cloned().unwrap_or_else(|| {
                if ty == Type::Bool {
                    SymVal::Bool(Formula::Atom(name.clone()))
                } else {
                    SymVal::Int(Term::Var(name.clone()))
                }
            }),
            ExprKind::Result => self
                .result_val
                .clone()
                .unwrap_or(SymVal::Int(Term::Var("result".into()))),
            ExprKind::Unary(op, inner) => match op {
                UnOp::Not => SymVal::Bool(Formula::not(self.eval_formula(inner, check_runtime))),
                UnOp::Neg => {
                    if ty == Type::F64 {
                        return self.f64_neg(inner, check_runtime);
                    }
                    let t = self.eval_term(inner, check_runtime);
                    let res = Term::neg(t);
                    if check_runtime {
                        if let Some((min, max)) = ty.int_bounds_for(self.ptr_bits) {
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
            ExprKind::Binary(op, lhs, rhs) => {
                self.eval_binary(*op, lhs, rhs, &ty, expr.span, check_runtime)
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = self.eval_formula(cond, check_runtime);
                let base_env = self.env.clone();
                let base_pcs = self.path_conds.clone();

                self.path_conds.push(c.clone());
                let then_base_len = self.path_conds.len();
                let then_term = self.terminated;
                let then_val = self.eval_block(then_branch);
                let then_env = self.env.clone();
                let then_terminated = self.terminated;
                let then_added: Vec<Formula> = if !then_terminated && self.path_conds.len() > then_base_len {
                    self.path_conds[then_base_len..].to_vec()
                } else {
                    Vec::new()
                };

                self.env = base_env.clone();
                self.path_conds = base_pcs.clone();
                self.terminated = then_term;
                self.path_conds.push(Formula::not(c.clone()));
                let else_base_len = self.path_conds.len();
                let else_val = else_branch.as_ref().and_then(|eb| self.eval_block(eb));
                let else_env = self.env.clone();
                let else_terminated = self.terminated;
                let else_added: Vec<Formula> = if !else_terminated && self.path_conds.len() > else_base_len {
                    self.path_conds[else_base_len..].to_vec()
                } else {
                    Vec::new()
                };

                self.path_conds = base_pcs;
                self.env = base_env;
                self.terminated = then_terminated && else_terminated;

                if then_terminated && !else_terminated {
                    self.env = else_env;
                    self.path_conds.push(Formula::not(c));
                    self.path_conds.extend(else_added);
                    return else_val.unwrap_or(SymVal::Int(Term::Int(0)));
                }
                if else_terminated && !then_terminated {
                    self.env = then_env;
                    self.path_conds.push(c);
                    self.path_conds.extend(then_added);
                    return then_val.unwrap_or(SymVal::Int(Term::Int(0)));
                }

                if !then_added.is_empty() {
                    self.path_conds
                        .push(Formula::implies(c.clone(), Formula::and_all(then_added)));
                }
                if !else_added.is_empty() {
                    self.path_conds.push(Formula::implies(
                        Formula::not(c.clone()),
                        Formula::and_all(else_added),
                    ));
                }

                let keys: Vec<String> = self.env.keys().cloned().collect();
                for k in keys {
                    if let (Some(t), Some(e)) = (then_env.get(&k), else_env.get(&k)) {
                        self.env.insert(k, merge_sym_val(&c, t, e));
                    }
                }

                match (then_val, else_val) {
                    (Some(tv), Some(ev)) => merge_sym_val(&c, &tv, &ev),
                    (Some(tv), None) => tv,
                    (None, Some(ev)) => ev,
                    (None, None) => SymVal::Int(Term::Int(0)),
                }
            }
            ExprKind::Call { callee, args } => {
                self.eval_call(callee, args, &ty, expr.span, check_runtime)
            }
            ExprKind::MethodCall { receiver, method, args } => {
                match method.as_str() {
                    "push" => {
                        let val = args.first().map(|a| self.eval_term(a, check_runtime)).unwrap_or(Term::Int(0));
                        if let ExprKind::Var(name) = &receiver.kind {
                            let old = self
                                .env
                                .get(name)
                                .cloned()
                                .unwrap_or_else(|| SymVal::Int(Term::Var(name.clone())))
                                .into_term();
                            let old_len = Term::Len(Box::new(old.clone()));
                            let next = Term::Store(Box::new(old), Box::new(old_len.clone()), Box::new(val));
                            self.seq_facts.push(Formula::Eq(
                                Term::Len(Box::new(next.clone())),
                                Term::add(old_len, Term::Int(1)),
                            ));
                            self.env.insert(name.clone(), SymVal::Int(next));
                        }
                        SymVal::Int(Term::Int(0))
                    }
                    "pop" => {
                        if let ExprKind::Var(name) = &receiver.kind {
                            let old = self
                                .env
                                .get(name)
                                .cloned()
                                .unwrap_or_else(|| SymVal::Int(Term::Var(name.clone())))
                                .into_term();
                            let old_len = Term::Len(Box::new(old.clone()));
                            if check_runtime {
                                self.emit(
                                    VcKind::BoundsCheck,
                                    format!("Vec '{}' is non-empty before pop()", name),
                                    expr.span,
                                    Formula::Gt(old_len.clone(), Term::Int(0)),
                                );
                            }
                            let elem = Term::Select(
                                Box::new(old.clone()),
                                Box::new(Term::sub(old_len.clone(), Term::Int(1))),
                            );
                            self.assume_type_bounds(&elem, &ty);
                            let next = Term::Var(self.fresh_name(name));
                            let new_len = Term::sub(old_len, Term::Int(1));
                            self.seq_facts.push(Formula::Eq(
                                Term::Len(Box::new(next.clone())),
                                new_len.clone(),
                            ));
                            let qi = self.fresh_name("pop_i");
                            self.seq_facts.push(Formula::Forall {
                                var: qi.clone(),
                                lo: Term::Int(0),
                                hi: new_len,
                                body: Box::new(Formula::Eq(
                                    Term::Select(Box::new(next.clone()), Box::new(Term::Var(qi.clone()))),
                                    Term::Select(Box::new(old), Box::new(Term::Var(qi))),
                                )),
                            });
                            self.env.insert(name.clone(), SymVal::Int(next));
                            SymVal::Int(elem)
                        } else {
                            self.fresh_sym("pop", &ty)
                        }
                    }
                    _ => self.fresh_sym("method", &ty),
                }
            }
            ExprKind::Try(inner) => {
                let sv = self.eval_term(inner, check_runtime);
                let inner_ty = self.checked.expr_type(inner).clone();
                if let Type::Enum(ename) = &inner_ty {
                    if let Some(edef) = self.checked.enum_map.get(ename) {
                        if let Some(ok_idx) = edef
                            .variants
                            .iter()
                            .position(|v| v.name == "Ok" || v.name == "Some")
                        {
                            // Check postconditions on the early-return error path.
                            if check_runtime {
                                if let Some(f) = self.current_fn {
                                    if !f.ensures.is_empty() {
                                        let saved_pcs = self.path_conds.clone();
                                        self.path_conds.push(Formula::Ne(
                                            Term::Tag(Box::new(sv.clone())),
                                            Term::Int(ok_idx as i128),
                                        ));
                                        let err_ret = if inner_ty == f.ret_type {
                                            sv.clone()
                                        } else {
                                            let r = Term::Var(self.fresh_name("try_err"));
                                            if let Type::Enum(ren) = &f.ret_type {
                                                if let Some(redef) = self.checked.enum_map.get(ren) {
                                                    if let Some(rok) = redef
                                                        .variants
                                                        .iter()
                                                        .position(|v| v.name == "Ok" || v.name == "Some")
                                                    {
                                                        self.path_conds.push(Formula::Ne(
                                                            Term::Tag(Box::new(r.clone())),
                                                            Term::Int(rok as i128),
                                                        ));
                                                    }
                                                }
                                            }
                                            self.path_conds.push(Formula::Eq(
                                                Term::Payload(Box::new(r.clone())),
                                                Term::Payload(Box::new(sv.clone())),
                                            ));
                                            r
                                        };
                                        self.check_postconditions(
                                            f,
                                            &SymVal::Int(err_ret),
                                            expr.span,
                                        );
                                        self.path_conds = saved_pcs;
                                    }
                                }
                            }
                            self.path_conds.push(Formula::Eq(
                                Term::Tag(Box::new(sv.clone())),
                                Term::Int(ok_idx as i128),
                            ));
                        }
                    }
                }
                let payload_t = Term::Payload(Box::new(sv));
                self.assume_type_bounds(&payload_t, &ty);
                SymVal::Int(payload_t)
            }
            ExprKind::EnumLit {
                enum_name,
                variant,
                payload,
                ..
            } => {
                let sym = Term::Var(self.fresh_name(enum_name));
                let tag = self
                    .checked
                    .enum_map
                    .get(enum_name)
                    .and_then(|d| d.variants.iter().position(|v| v.name == *variant))
                    .unwrap_or(0) as i128;
                self.path_conds
                    .push(Formula::Eq(Term::Tag(Box::new(sym.clone())), Term::Int(tag)));
                if let Some(pexpr) = payload {
                    let pv = self.eval_term(pexpr, check_runtime);
                    self.path_conds.push(Formula::Eq(
                        Term::Payload(Box::new(sym.clone())),
                        pv,
                    ));
                }
                SymVal::Int(sym)
            }
            ExprKind::Match { scrutinee, arms } => {
                let s_term = self.eval_term(scrutinee, check_runtime);
                let s_ty = self.checked.expr_type(scrutinee).clone();
                let edef = match &s_ty {
                    Type::Enum(en) => self.checked.enum_map.get(en).cloned(),
                    _ => None,
                };
                let base_env = self.env.clone();
                let base_pcs = self.path_conds.clone();
                let base_term = self.terminated;

                let mut prev_tags: Vec<Formula> = Vec::new();
                let mut results: Vec<(Formula, SymVal, bool, std::collections::HashMap<String, SymVal>)> =
                    Vec::new();

                for arm in arms {
                    self.env = base_env.clone();
                    self.path_conds = base_pcs.clone();
                    self.terminated = base_term;

                    let arm_cond = match &arm.pattern {
                        MatchPattern::Wildcard => {
                            Formula::and_all(prev_tags.iter().map(|f| Formula::not(f.clone())).collect())
                        }
                        MatchPattern::Variant { variant, binding, .. } => {
                            let tag_idx = edef
                                .as_ref()
                                .and_then(|d| d.variants.iter().position(|v| v.name == *variant))
                                .unwrap_or(0) as i128;
                            let cond = Formula::Eq(
                                Term::Tag(Box::new(s_term.clone())),
                                Term::Int(tag_idx),
                            );
                            if let Some(b) = binding {
                                let pty = edef
                                    .as_ref()
                                    .and_then(|d| d.variants.get(tag_idx as usize))
                                    .and_then(|v| v.payload.clone())
                                    .unwrap_or(Type::I64);
                                let pv = Term::Payload(Box::new(s_term.clone()));
                                self.assume_type_bounds(&pv, &pty);
                                self.env.insert(b.clone(), SymVal::Int(pv));
                            }
                            prev_tags.push(cond.clone());
                            cond
                        }
                    };
                    self.path_conds.push(arm_cond.clone());
                    let val = self.eval_expr(&arm.body, check_runtime);
                    results.push((arm_cond, val, self.terminated, self.env.clone()));
                }

                self.path_conds = base_pcs;
                self.env = base_env;
                let live: Vec<_> = results.into_iter().filter(|(_, _, t, _)| !*t).collect();
                if live.is_empty() {
                    self.terminated = true;
                    return SymVal::Int(Term::Int(0));
                }
                self.terminated = false;
                if live.len() == 1 {
                    let (cond, val, _, env) = live.into_iter().next().unwrap();
                    self.env = env;
                    self.path_conds.push(cond);
                    return val;
                }

                let keys: Vec<String> = self.env.keys().cloned().collect();
                for k in keys {
                    let mut acc = live[live.len() - 1].3.get(&k).cloned();
                    for (cond, _, _, env) in live.iter().rev().skip(1) {
                        if let (Some(tv), Some(ev)) = (env.get(&k), acc.as_ref()) {
                            acc = Some(merge_sym_val(cond, tv, ev));
                        }
                    }
                    if let Some(m) = acc {
                        self.env.insert(k, m);
                    }
                }
                let mut ret_acc = live[live.len() - 1].1.clone();
                for (cond, val, _, _) in live.iter().rev().skip(1) {
                    ret_acc = merge_sym_val(cond, val, &ret_acc);
                }
                ret_acc
            }
            ExprKind::Old(inner) => {
                let saved_env = std::mem::replace(&mut self.env, self.param_entry_env.clone());
                let val = self.eval_expr(inner, false);
                self.env = saved_env;
                val
            }
            ExprKind::Forall { var, lo, hi, body } | ExprKind::Exists { var, lo, hi, body } => {
                let is_exists = matches!(&expr.kind, ExprKind::Exists { .. });
                let lo_t = self.eval_term(lo, false);
                let hi_t = self.eval_term(hi, false);
                let fresh_var = self.fresh_name(var);
                let prev = self
                    .env
                    .insert(var.clone(), SymVal::Int(Term::Var(fresh_var.clone())));
                let body_f = self.eval_formula(body, false);
                if let Some(old) = prev {
                    self.env.insert(var.clone(), old);
                } else {
                    self.env.remove(var);
                }
                if is_exists {
                    // ∃i ∈ [lo, hi). P(i)  ≡  ¬(∀i ∈ [lo, hi). ¬P(i))
                    SymVal::Bool(Formula::not(Formula::Forall {
                        var: fresh_var,
                        lo: lo_t,
                        hi: hi_t,
                        body: Box::new(Formula::not(body_f)),
                    }))
                } else {
                    SymVal::Bool(Formula::Forall {
                        var: fresh_var,
                        lo: lo_t,
                        hi: hi_t,
                        body: Box::new(body_f),
                    })
                }
            }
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
                if check_runtime {
                    if let Some((min, max)) = ty.int_bounds_for(self.ptr_bits) {
                        self.seq_facts.push(Formula::Ge(sel.clone(), Term::Int(min)));
                        self.seq_facts.push(Formula::Le(sel.clone(), Term::Int(max)));
                    }
                }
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
                self.seq_facts.push(Formula::Eq(
                    Term::Len(Box::new(arr.clone())),
                    Term::Int(elems.len() as i128),
                ));
                if elems.len() <= 16 {
                    for (i, e) in elems.iter().enumerate() {
                        let val = self.eval_term(e, check_runtime);
                        self.seq_facts.push(Formula::Eq(
                            Term::Select(Box::new(arr.clone()), Box::new(Term::Int(i as i128))),
                            val,
                        ));
                    }
                } else {
                    for e in elems {
                        let _ = self.eval_term(e, check_runtime);
                    }
                }
                SymVal::Int(arr)
            }
            ExprKind::StructLit { name, fields } => {
                let sym = Term::Var(self.fresh_name(name));
                for (fname, fexpr) in fields {
                    let fty = self.checked.expr_type(fexpr).clone();
                    let val = self.eval_term(fexpr, check_runtime);
                    let fld_t = Term::Field(Box::new(sym.clone()), fname.clone());
                    self.seq_facts.push(Formula::Eq(fld_t.clone(), val.clone()));
                    if fty.is_seq() {
                        self.seq_facts.push(Formula::Eq(
                            Term::Len(Box::new(fld_t)),
                            Term::Len(Box::new(val)),
                        ));
                    }
                }
                SymVal::Int(sym)
            }
            ExprKind::FieldAccess { base, field } => {
                let bt = self.eval_term(base, check_runtime);
                let fld = Term::Field(Box::new(bt), field.clone());
                if check_runtime {
                    if let Some((min, max)) = ty.int_bounds_for(self.ptr_bits) {
                        self.seq_facts.push(Formula::Ge(fld.clone(), Term::Int(min)));
                        self.seq_facts.push(Formula::Le(fld.clone(), Term::Int(max)));
                    }
                }
                if ty == Type::Bool {
                    SymVal::Bool(Formula::Ne(fld, Term::Int(0)))
                } else {
                    SymVal::Int(fld)
                }
            }
            ExprKind::Cast { expr: inner, ty: target } => {
                let src_ty = self.checked.expr_type(inner).clone();
                if src_ty == Type::F64 || *target == Type::F64 {
                    return self.eval_float_cast(inner, &src_ty, target, expr.span, check_runtime);
                }
                let t = self.eval_term(inner, check_runtime);
                if check_runtime {
                    if let Some((min, max)) = target.int_bounds_for(self.ptr_bits) {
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
}
