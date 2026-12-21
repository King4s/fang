use crate::ast::{BinOp, Expr, ExprKind, MatchPattern, Span, Type, UnOp};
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
            ExprKind::FloatLit(s) => {
                // Model exact zero float as 0 so `b != 0.0` / `x >= 0.0` proofs work soundly.
                if let Ok(v) = s.parse::<f64>() {
                    if v == 0.0 {
                        return SymVal::Int(Term::Int(0));
                    }
                    if v.fract() == 0.0 && v.abs() < 1e15 {
                        return SymVal::Int(Term::Int(v as i128));
                    }
                }
                SymVal::Int(Term::Var(self.fresh_name("flt")))
            }
            ExprKind::BoolLit(b) => SymVal::Bool(Formula::Bool(*b)),
            ExprKind::StrLit(_) => SymVal::Int(Term::Var(self.fresh_name("str"))),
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
                let then_term = self.terminated;
                let then_val = self.eval_block(then_branch);
                let then_env = self.env.clone();
                let then_terminated = self.terminated;

                self.env = base_env.clone();
                self.path_conds = base_pcs.clone();
                self.terminated = then_term;
                self.path_conds.push(Formula::not(c.clone()));
                let else_val = else_branch.as_ref().and_then(|eb| self.eval_block(eb));
                let else_env = self.env.clone();
                let else_terminated = self.terminated;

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
                            let elem = Term::Select(Box::new(old), Box::new(Term::sub(old_len.clone(), Term::Int(1))));
                            let next = Term::Var(self.fresh_name(name));
                            self.seq_facts.push(Formula::Eq(
                                Term::Len(Box::new(next.clone())),
                                Term::sub(old_len, Term::Int(1)),
                            ));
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
                SymVal::Int(Term::Payload(Box::new(sv)))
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
            ExprKind::Forall { var, lo, hi, body } => {
                let lo_t = self.eval_term(lo, false);
                let hi_t = self.eval_term(hi, false);
                let prev = self
                    .env
                    .insert(var.clone(), SymVal::Int(Term::Var(var.clone())));
                let body_f = self.eval_formula(body, false);
                if let Some(old) = prev {
                    self.env.insert(var.clone(), old);
                } else {
                    self.env.remove(var);
                }
                SymVal::Bool(Formula::Forall {
                    var: var.clone(),
                    lo: lo_t,
                    hi: hi_t,
                    body: Box::new(body_f),
                })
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
                    if let Some((min, max)) = ty.int_bounds() {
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
                if check_runtime {
                    if let Some((min, max)) = ty.int_bounds() {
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
            BinOp::Shl | BinOp::Shr => {
                let _lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                if check_runtime {
                    if let Some(width) = res_ty.bit_width() {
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
                self.fresh_sym("shift", res_ty)
            }
            BinOp::BitAnd => {
                let lt = self.eval_term(lhs, check_runtime);
                let rt = self.eval_term(rhs, check_runtime);
                let res = self.fresh_sym("bit", res_ty);
                if res_ty.is_unsigned() {
                    if let SymVal::Int(ref bt) = res {
                        self.seq_facts.push(Formula::Le(bt.clone(), lt));
                        self.seq_facts.push(Formula::Le(bt.clone(), rt));
                    }
                }
                res
            }
            BinOp::BitOr | BinOp::BitXor => {
                let _lt = self.eval_term(lhs, check_runtime);
                let _rt = self.eval_term(rhs, check_runtime);
                self.fresh_sym("bit", res_ty)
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
            BinOp::And => {
                let lf = self.eval_formula(lhs, check_runtime);
                if check_runtime {
                    self.path_conds.push(lf.clone());
                }
                let rf = self.eval_formula(rhs, check_runtime);
                if check_runtime {
                    self.path_conds.pop();
                }
                SymVal::Bool(Formula::And(vec![lf, rf]))
            }
            BinOp::Or => {
                let lf = self.eval_formula(lhs, check_runtime);
                if check_runtime {
                    self.path_conds.push(Formula::not(lf.clone()));
                }
                let rf = self.eval_formula(rhs, check_runtime);
                if check_runtime {
                    self.path_conds.pop();
                }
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
        match callee {
            "read_i64" => return self.fresh_sym("stdin", &Type::I64),
            "vec_new" => {
                let arr = Term::Var(self.fresh_name("vec"));
                self.seq_facts.push(Formula::Eq(Term::Len(Box::new(arr.clone())), Term::Int(0)));
                return SymVal::Int(arr);
            }
            "sqrt_f64" => {
                if let Some(arg) = args.first() {
                    let t = self.eval_term(arg, check_runtime);
                    if check_runtime {
                        self.emit(
                            VcKind::Assertion,
                            "sqrt_f64 argument is non-negative (x >= 0.0)",
                            span,
                            Formula::Ge(t, Term::Int(0)),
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
            "str_len" => return self.fresh_sym("strlen", &Type::Usize),
            "fs_write" => {
                for a in args {
                    let _ = self.eval_expr(a, check_runtime);
                }
                return SymVal::Bool(Formula::Atom(self.fresh_name("io_ok")));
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

            // Havoc any &mut slice variable passed in, preserving its length
            for (p, a) in f.params.iter().zip(args.iter()) {
                if matches!(p.ty, Type::MutSlice(_)) {
                    if let ExprKind::Var(name) = &a.kind {
                        if let Some(ty) = self.var_types.get(name).cloned() {
                            self.havoc_preserving_seq_len("mut", name, &ty);
                        }
                    }
                }
            }
            return ret;
        }

        self.fresh_sym("call", ret_ty)
    }
}
