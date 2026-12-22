use crate::ast::{Expr, ExprKind, Span, Type};
use crate::formula::{Formula, SymVal, Term, VcKind};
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
                    let target = match &a.kind {
                        ExprKind::Ref { expr, .. } => &expr.kind,
                        other => other,
                    };
                    if let ExprKind::Var(name) = target {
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
