use crate::ast::{BinOp, Diagnostic, Expr, ExprKind, Param, Span, Type, UnOp};
use crate::typecheck::{block_always_returns, TypeChecker};

impl TypeChecker {
    pub(crate) fn check_expr(&mut self, expr: &Expr, expected: Option<&Type>) -> Type {
        let ty = match &expr.kind {
            ExprKind::IntLit(v) => {
                if let Some(exp) = expected {
                    if let Some((min, max)) = exp.int_bounds() {
                        if *v < min || *v > max {
                            self.errors.push(Diagnostic::error(
                                "E0213",
                                format!("integer literal {} out of range for {}", v, exp),
                                expr.span,
                            ));
                        }
                        exp.clone()
                    } else {
                        Type::I64
                    }
                } else {
                    Type::I64
                }
            }
            ExprKind::BoolLit(_) => Type::Bool,
            ExprKind::StrLit(_) => Type::Str,
            ExprKind::Var(name) => {
                if let Some(b) = self.lookup(name) {
                    b.ty.clone()
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0214",
                        format!("unknown variable '{}'", name),
                        expr.span,
                    ));
                    Type::I64
                }
            }
            ExprKind::Result => {
                if !self.in_ensures {
                    self.errors.push(Diagnostic::error(
                        "E0215",
                        "'result' is only valid inside 'ensures' clauses",
                        expr.span,
                    ));
                }
                self.current_ret.clone().unwrap_or(Type::I64)
            }
            ExprKind::Unary(op, inner) => match op {
                UnOp::Neg => {
                    let t = self.check_expr(inner, expected);
                    if !t.is_int() {
                        self.errors.push(Diagnostic::error(
                            "E0216",
                            format!("unary '-' requires integer type, found {}", t),
                            expr.span,
                        ));
                    }
                    t
                }
                UnOp::Not => {
                    let t = self.check_expr(inner, Some(&Type::Bool));
                    self.expect_type(&t, &Type::Bool, inner.span, "unary '!' operand");
                    Type::Bool
                }
            },
            ExprKind::Binary(op, lhs, rhs) => self.check_binary(*op, lhs, rhs, expected, expr.span),
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cty = self.check_expr(cond, Some(&Type::Bool));
                self.expect_type(&cty, &Type::Bool, cond.span, "if condition");
                let tty = self.check_block(then_branch, expected);
                if let Some(eb) = else_branch {
                    let ety = self.check_block(eb, expected.or(Some(&tty)));
                    if tty != ety
                        && !block_always_returns(then_branch)
                        && !block_always_returns(eb)
                    {
                        self.errors.push(Diagnostic::error(
                            "E0217",
                            format!("if branches have incompatible types: {} vs {}", tty, ety),
                            expr.span,
                        ));
                    }
                    if block_always_returns(then_branch) {
                        ety
                    } else {
                        tty
                    }
                } else {
                    if tty != Type::Unit && !block_always_returns(then_branch) {
                        self.errors.push(Diagnostic::error(
                            "E0218",
                            format!("if without else must have unit body, found {}", tty),
                            then_branch.span,
                        ));
                    }
                    Type::Unit
                }
            }
            ExprKind::Call { callee, args } => self.check_call(callee, args, expr.span),
            ExprKind::Index { base, index } => {
                let bty = self.check_expr(base, None);
                let ity = self.check_expr(index, Some(&Type::Usize));
                if ity != Type::Usize {
                    self.errors.push(Diagnostic::error(
                        "E0219",
                        format!("index must have type usize, found {}", ity),
                        index.span,
                    ));
                }
                if let Some(elem) = bty.elem_type() {
                    elem.clone()
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0220",
                        format!("cannot index into non-sequence type {}", bty),
                        base.span,
                    ));
                    Type::I64
                }
            }
            ExprKind::Len(base) => {
                let bty = self.check_expr(base, None);
                if !bty.is_seq() {
                    self.errors.push(Diagnostic::error(
                        "E0221",
                        format!(".len() requires slice or array, found {}", bty),
                        base.span,
                    ));
                }
                Type::Usize
            }
            ExprKind::ArrayLit(elems) => {
                let exp_elem = expected.and_then(|t| t.elem_type());
                if elems.is_empty() {
                    let elem = exp_elem.cloned().unwrap_or(Type::I64);
                    Type::Array(Box::new(elem), 0)
                } else {
                    let first_ty = self.check_expr(&elems[0], exp_elem);
                    for e in &elems[1..] {
                        let t = self.check_expr(e, Some(&first_ty));
                        self.expect_type(&t, &first_ty, e.span, "array literal element");
                    }
                    Type::Array(Box::new(first_ty), elems.len())
                }
            }
            ExprKind::StructLit { name, fields } => {
                if let Some(def) = self.struct_map.get(name).cloned() {
                    if fields.len() != def.fields.len() {
                        self.errors.push(Diagnostic::error(
                            "E0222",
                            format!(
                                "struct '{}' expects {} fields, got {}",
                                name,
                                def.fields.len(),
                                fields.len()
                            ),
                            expr.span,
                        ));
                    }
                    for (fname, fexpr) in fields {
                        if let Some(fdef) = def.fields.iter().find(|f| f.name == *fname) {
                            let fty = self.check_expr(fexpr, Some(&fdef.ty));
                            self.expect_type(&fty, &fdef.ty, fexpr.span, "struct field");
                        } else {
                            self.errors.push(Diagnostic::error(
                                "E0223",
                                format!("struct '{}' has no field '{}'", name, fname),
                                fexpr.span,
                            ));
                            self.check_expr(fexpr, None);
                        }
                    }
                    Type::Struct(name.clone())
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0224",
                        format!("unknown struct '{}'", name),
                        expr.span,
                    ));
                    for (_, fexpr) in fields {
                        self.check_expr(fexpr, None);
                    }
                    Type::Struct(name.clone())
                }
            }
            ExprKind::FieldAccess { base, field } => {
                let bty = self.check_expr(base, None);
                if let Type::Struct(sname) = bty {
                    if let Some(def) = self.struct_map.get(&sname) {
                        if let Some(fdef) = def.fields.iter().find(|f| f.name == *field) {
                            fdef.ty.clone()
                        } else {
                            self.errors.push(Diagnostic::error(
                                "E0225",
                                format!("struct '{}' has no field '{}'", sname, field),
                                expr.span,
                            ));
                            Type::I64
                        }
                    } else {
                        Type::I64
                    }
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0226",
                        format!("cannot access field '{}' on non-struct type {}", field, bty),
                        expr.span,
                    ));
                    Type::I64
                }
            }
            ExprKind::Cast { expr: inner, ty } => {
                self.validate_type(ty, expr.span);
                let src_ty = self.check_expr(inner, None);
                if !src_ty.is_int() || !ty.is_int() {
                    self.errors.push(Diagnostic::error(
                        "E0227",
                        format!("cannot cast {} to {}", src_ty, ty),
                        expr.span,
                    ));
                }
                ty.clone()
            }
        };
        self.expr_types.insert(expr.id, ty.clone());
        ty
    }

    fn check_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&Type>,
        span: Span,
    ) -> Type {
        match op {
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor => {
                let hint = expected.filter(|t| t.is_int());
                let lt = self.check_expr(lhs, hint);
                let rt = self.check_expr(rhs, Some(&lt));
                if !lt.is_int() {
                    self.errors.push(Diagnostic::error(
                        "E0228",
                        format!("operator '{}' requires integer operands, found {}", op, lt),
                        span,
                    ));
                }
                if lt != rt {
                    self.errors.push(Diagnostic::error(
                        "E0229",
                        format!("mismatched operand types for '{}': {} vs {}", op, lt, rt),
                        span,
                    ));
                }
                lt
            }
            BinOp::Shl | BinOp::Shr => {
                let hint = expected.filter(|t| t.is_int());
                let lt = self.check_expr(lhs, hint);
                let rt = self.check_expr(rhs, None);
                if !lt.is_int() {
                    self.errors.push(Diagnostic::error(
                        "E0228",
                        format!("operator '{}' requires integer lhs, found {}", op, lt),
                        span,
                    ));
                }
                if !rt.is_int() {
                    self.errors.push(Diagnostic::error(
                        "E0228",
                        format!("operator '{}' requires integer shift amount, found {}", op, rt),
                        rhs.span,
                    ));
                }
                lt
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let lt = self.check_expr(lhs, None);
                let rhs_hint = if lt.is_int() { Some(&lt) } else { None };
                let rt = self.check_expr(rhs, rhs_hint);
                let lt = if matches!(lhs.kind, ExprKind::IntLit(_)) && rt.is_int() {
                    self.expr_types.insert(lhs.id, rt.clone());
                    rt.clone()
                } else {
                    lt
                };
                if !lt.is_int() || lt != rt {
                    self.errors.push(Diagnostic::error(
                        "E0230",
                        format!(
                            "comparison '{}' requires matching integer types, found {} and {}",
                            op, lt, rt
                        ),
                        span,
                    ));
                }
                Type::Bool
            }
            BinOp::Eq | BinOp::Ne => {
                let lt = self.check_expr(lhs, None);
                let rt = self.check_expr(rhs, Some(&lt));
                let lt = if matches!(lhs.kind, ExprKind::IntLit(_)) && rt.is_int() {
                    self.expr_types.insert(lhs.id, rt.clone());
                    rt.clone()
                } else {
                    lt
                };
                if lt != rt {
                    self.errors.push(Diagnostic::error(
                        "E0231",
                        format!(
                            "equality '{}' requires matching types, found {} and {}",
                            op, lt, rt
                        ),
                        span,
                    ));
                }
                Type::Bool
            }
            BinOp::And | BinOp::Or | BinOp::Implies => {
                let lt = self.check_expr(lhs, Some(&Type::Bool));
                let rt = self.check_expr(rhs, Some(&Type::Bool));
                self.expect_type(&lt, &Type::Bool, lhs.span, "boolean operator lhs");
                self.expect_type(&rt, &Type::Bool, rhs.span, "boolean operator rhs");
                Type::Bool
            }
        }
    }

    fn check_call(&mut self, callee: &str, args: &[Expr], span: Span) -> Type {
        if let Some(sp) = self.spec_map.get(callee).cloned() {
            if !self.in_spec {
                self.errors.push(Diagnostic::error(
                    "E0232",
                    format!(
                        "spec function '{}' can only be called inside contracts/specs",
                        callee
                    ),
                    span,
                ));
            }
            self.check_args(&sp.params, args, callee, span);
            return sp.ret_type;
        }

        if let Some(f) = self.fn_map.get(callee).cloned() {
            if self.in_spec {
                self.errors.push(Diagnostic::error(
                    "E0233",
                    format!(
                        "runtime function '{}' cannot be called inside contracts/specs",
                        callee
                    ),
                    span,
                ));
            }
            if let Some(cur) = &self.current_fn {
                if cur.name == f.name && cur.attrs.total && !cur.attrs.trusted && !cur.attrs.unproved
                {
                    self.errors.push(Diagnostic::error(
                        "E0234",
                        format!(
                            "direct recursion in #[total] function '{}' is not yet supported without a termination measure",
                            cur.name
                        ),
                        span,
                    ));
                }
                let cur_verified = !cur.attrs.trusted && !cur.attrs.unproved;
                if cur_verified && f.attrs.unproved {
                    self.errors.push(Diagnostic::error(
                        "E0235",
                        format!(
                            "verified function '{}' cannot call #[unproved] function '{}'",
                            cur.name, f.name
                        ),
                        span,
                    ));
                }
                if f.attrs.trusted {
                    self.axiom_deps
                        .entry(cur.name.clone())
                        .or_default()
                        .push(f.name.clone());
                }
            }
            self.check_args(&f.params, args, callee, span);
            return f.ret_type;
        }

        self.errors.push(Diagnostic::error(
            "E0236",
            format!("unknown function '{}'", callee),
            span,
        ));
        for a in args {
            self.check_expr(a, None);
        }
        Type::I64
    }

    fn check_args(&mut self, params: &[Param], args: &[Expr], callee: &str, span: Span) {
        if params.len() != args.len() {
            self.errors.push(Diagnostic::error(
                "E0237",
                format!(
                    "function '{}' expects {} arguments, got {}",
                    callee,
                    params.len(),
                    args.len()
                ),
                span,
            ));
        }
        for (p, a) in params.iter().zip(args.iter()) {
            let aty = self.check_expr(a, Some(&p.ty));
            // Allow passing [T; N] or &mut [T] where &[T] is expected
            if matches!((&p.ty, &aty), (Type::Slice(pt), Type::Array(at, _)) if pt == at) {
                continue;
            }
            if matches!((&p.ty, &aty), (Type::Slice(pt), Type::MutSlice(at)) if pt == at) {
                continue;
            }
            // Allow passing mut [T; N] variable where &mut [T] is expected
            if matches!((&p.ty, &aty), (Type::MutSlice(pt), Type::Array(at, _)) if pt == at) {
                if let ExprKind::Var(name) = &a.kind {
                    if let Some(b) = self.lookup(name) {
                        if !b.mutable {
                            self.errors.push(Diagnostic::error(
                                "E0242",
                                format!(
                                    "cannot pass immutable array '{}' as &mut slice (declare with 'let mut')",
                                    name
                                ),
                                a.span,
                            ));
                        }
                    }
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0243",
                        "cannot pass temporary array literal as &mut slice (bind to 'let mut')",
                        a.span,
                    ));
                }
                continue;
            }
            self.expect_type(&aty, &p.ty, a.span, "function argument");
        }
    }
}
