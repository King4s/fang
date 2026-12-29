use std::collections::HashSet;

use crate::ast::{BinOp, Diagnostic, Expr, ExprKind, MatchPattern, Span, Type, UnOp};
use crate::typecheck::{block_always_returns, TypeChecker};
use crate::typecheck_resolve::{check_builtin_call, check_method_call, check_try_expr};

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
            ExprKind::FloatLit(_) => Type::F64,
            ExprKind::StrLit(_) => Type::Str,
            ExprKind::ByteStr(bytes) => Type::Array(Box::new(Type::U8), bytes.len()),
            ExprKind::Ref { mutable, expr: inner } => {
                let ity = self.check_expr(inner, None);
                if *mutable {
                    if let ExprKind::Var(name) = &inner.kind {
                        if let Some(b) = self.lookup(name) {
                            if !b.mutable && !matches!(b.ty, Type::MutSlice(_) | Type::MutRef(_)) {
                                self.errors.push(Diagnostic::error(
                                    "E0207",
                                    format!("cannot take &mut reference to immutable variable '{}'", name),
                                    expr.span,
                                ));
                            }
                        }
                    } else if let Some(root) = crate::formula::extract_root_var(inner) {
                        if let Some(b) = self.lookup(&root) {
                            if !b.mutable && !matches!(b.ty, Type::MutSlice(_) | Type::MutRef(_)) {
                                self.errors.push(Diagnostic::error(
                                    "E0207",
                                    format!("cannot take &mut reference to immutable variable '{}'", root),
                                    expr.span,
                                ));
                            }
                        }
                    }
                    if matches!(ity, Type::Slice(_)) {
                        self.errors.push(Diagnostic::error(
                            "E0207",
                            "cannot take &mut reference to immutable slice &[T]",
                            expr.span,
                        ));
                    }
                }
                match ity {
                    Type::Array(t, _) | Type::Vec(t) | Type::Slice(t) | Type::MutSlice(t) => {
                        if *mutable { Type::MutSlice(t) } else { Type::Slice(t) }
                    }
                    Type::MutRef(t) => Type::MutRef(t),
                    other if *mutable => Type::MutRef(Box::new(other)),
                    other => other,
                }
            }
            ExprKind::Deref(inner) => {
                let ity = self.check_expr(inner, None);
                match ity {
                    Type::MutRef(t) => *t,
                    other => {
                        self.errors.push(Diagnostic::error(
                            "E0226",
                            format!("cannot dereference non-&mut type {}", other),
                            expr.span,
                        ));
                        Type::I64
                    }
                }
            }
            ExprKind::Var(name) => {
                if let Some(b) = self.lookup(name) {
                    b.ty.clone()
                } else if let Some(c) = self.const_map.get(name) {
                    c.ty.clone()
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
                    if !t.is_numeric() {
                        self.errors.push(Diagnostic::error(
                            "E0216",
                            format!("unary '-' requires numeric type, found {}", t),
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
                } else if matches!(cond.kind, ExprKind::BoolLit(true)) {
                    tty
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
            ExprKind::Call { callee, args } => {
                if let Some(bt) = check_builtin_call(self, callee, args, expected, expr.span) {
                    bt
                } else {
                    self.check_call(callee, args, expr.span)
                }
            }
            ExprKind::MethodCall { receiver, method, args } => {
                check_method_call(self, receiver, method, args, expr.span)
            }
            ExprKind::Try(inner) => check_try_expr(self, inner, expr.span),
            ExprKind::EnumLit {
                enum_name,
                variant,
                payload,
                ..
            } => {
                if let Some(edef) = self.enum_map.get(enum_name).cloned() {
                    if let Some(vdef) = edef.variants.iter().find(|v| v.name == *variant) {
                        match (&vdef.payload, payload) {
                            (Some(pty), Some(pexpr)) => {
                                let found = self.check_expr(pexpr, Some(pty));
                                self.expect_type(&found, pty, pexpr.span, "enum variant payload");
                            }
                            (None, None) => {}
                            (Some(pty), None) => {
                                self.errors.push(Diagnostic::error(
                                    "E0247",
                                    format!("variant '{}::{}' requires a payload of type {}", enum_name, variant, pty),
                                    expr.span,
                                ));
                            }
                            (None, Some(pexpr)) => {
                                self.check_expr(pexpr, None);
                                self.errors.push(Diagnostic::error(
                                    "E0247",
                                    format!("variant '{}::{}' does not take a payload", enum_name, variant),
                                    pexpr.span,
                                ));
                            }
                        }
                    } else {
                        self.errors.push(Diagnostic::error(
                            "E0248",
                            format!("enum '{}' has no variant '{}'", enum_name, variant),
                            expr.span,
                        ));
                    }
                    Type::Enum(enum_name.clone())
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0205",
                        format!("unknown enum '{}'", enum_name),
                        expr.span,
                    ));
                    Type::Enum(enum_name.clone())
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let sty = self.check_expr(scrutinee, None);
                let ename = match &sty {
                    Type::Enum(n) => n.clone(),
                    other => {
                        self.errors.push(Diagnostic::error(
                            "E0249",
                            format!("match requires an enum value, found {}", other),
                            scrutinee.span,
                        ));
                        return Type::Unit;
                    }
                };
                let edef = self.enum_map.get(&ename).cloned();
                let mut covered = HashSet::new();
                let mut has_wildcard = false;
                let mut arm_ty: Option<Type> = None;

                for arm in arms {
                    self.push_scope();
                    match &arm.pattern {
                        MatchPattern::Wildcard => has_wildcard = true,
                        MatchPattern::Variant {
                            enum_name,
                            variant,
                            binding,
                        } => {
                            if enum_name != &ename {
                                self.errors.push(Diagnostic::error(
                                    "E0250",
                                    format!(
                                        "match pattern enum '{}' does not match scrutinee enum '{}'",
                                        enum_name, ename
                                    ),
                                    arm.span,
                                ));
                            } else if let Some(vdef) = edef
                                .as_ref()
                                .and_then(|d| d.variants.iter().find(|v| v.name == *variant))
                            {
                                covered.insert(variant.clone());
                                match (&vdef.payload, binding) {
                                    (Some(pty), Some(b)) => {
                                        if self.const_map.contains_key(b) {
                                            self.errors.push(Diagnostic::error(
                                                "E0244",
                                                format!("match binding '{}' cannot shadow constant '{}'", b, b),
                                                arm.span,
                                            ));
                                        }
                                        self.define(b.clone(), pty.clone(), false);
                                    }
                                    (None, Some(_)) => {
                                        self.errors.push(Diagnostic::error(
                                            "E0247",
                                            format!("variant '{}::{}' has no payload to bind", ename, variant),
                                            arm.span,
                                        ));
                                    }
                                    _ => {}
                                }
                            } else {
                                self.errors.push(Diagnostic::error(
                                    "E0248",
                                    format!("enum '{}' has no variant '{}'", ename, variant),
                                    arm.span,
                                ));
                            }
                        }
                    }
                    let cur_ty = self.check_expr(&arm.body, expected.or(arm_ty.as_ref()));
                    self.pop_scope();
                    if let Some(prev) = &arm_ty {
                        if prev != &cur_ty {
                            self.errors.push(Diagnostic::error(
                                "E0217",
                                format!("match arms have incompatible types: {} vs {}", prev, cur_ty),
                                arm.span,
                            ));
                        }
                    } else {
                        arm_ty = Some(cur_ty);
                    }
                }

                if !has_wildcard {
                    if let Some(d) = edef {
                        let missing: Vec<String> = d
                            .variants
                            .iter()
                            .filter(|v| !covered.contains(&v.name))
                            .map(|v| format!("{}::{}", ename, v.name))
                            .collect();
                        if !missing.is_empty() {
                            self.errors.push(Diagnostic::error(
                                "E0244",
                                format!("non-exhaustive match; missing variant(s): {}", missing.join(", ")),
                                expr.span,
                            ));
                        }
                    }
                }
                arm_ty.unwrap_or(Type::Unit)
            }
            ExprKind::Old(inner) => {
                if !self.in_ensures {
                    self.errors.push(Diagnostic::error(
                        "E0248",
                        "old(...) can only be used inside ensures postconditions",
                        expr.span,
                    ));
                }
                self.check_expr(inner, expected)
            }
            ExprKind::Forall { var, lo, hi, body } | ExprKind::Exists { var, lo, hi, body } => {
                let is_exists = matches!(&expr.kind, ExprKind::Exists { .. });
                let kw = if is_exists { "exists" } else { "forall" };
                if !self.in_spec {
                    self.errors.push(Diagnostic::error(
                        if is_exists { "E0247" } else { "E0245" },
                        format!("'{}' is only allowed inside contracts/specs", kw),
                        expr.span,
                    ));
                }
                let lt = self.check_expr(lo, None);
                let ht = self.check_expr(hi, Some(&lt));
                let iter_ty = if matches!(lo.kind, ExprKind::IntLit(_)) && ht.is_int() {
                    self.expr_types.insert(lo.id, ht.clone());
                    ht.clone()
                } else {
                    lt
                };
                if !iter_ty.is_int() || iter_ty != ht {
                    self.errors.push(Diagnostic::error(
                        "E0246",
                        format!("{} range requires matching integer bounds, found {} and {}", kw, iter_ty, ht),
                        expr.span,
                    ));
                }
                self.push_scope();
                self.define(var.clone(), iter_ty, false);
                let bty = self.check_expr(body, Some(&Type::Bool));
                self.expect_type(&bty, &Type::Bool, body.span, if is_exists { "exists body" } else { "forall body" });
                self.pop_scope();
                Type::Bool
            }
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
                let sname_opt = match &bty {
                    Type::Struct(sname) => Some(sname.clone()),
                    Type::MutRef(inner) => match inner.as_ref() {
                        Type::Struct(sname) => Some(sname.clone()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(sname) = sname_opt {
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
                if !src_ty.is_numeric() || !ty.is_numeric() {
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
            | BinOp::Mod => {
                let hint = expected.filter(|t| t.is_numeric());
                let (lt, rt) = if hint.is_none() && matches!(lhs.kind, ExprKind::IntLit(_)) {
                    let rt = self.check_expr(rhs, None);
                    let lhs_hint = if rt.is_int() { Some(&rt) } else { None };
                    let lt = self.check_expr(lhs, lhs_hint);
                    (lt, rt)
                } else {
                    let lt = self.check_expr(lhs, hint);
                    let rt = self.check_expr(rhs, Some(&lt));
                    (lt, rt)
                };
                if !lt.is_numeric() {
                    self.errors.push(Diagnostic::error(
                        "E0228",
                        format!("operator '{}' requires numeric operands, found {}", op, lt),
                        span,
                    ));
                }
                if lt != rt {
                    if self.in_spec && lt.is_int() && rt.is_int() {
                        return Type::I64;
                    }
                    self.errors.push(Diagnostic::error(
                        "E0229",
                        format!("mismatched operand types for '{}': {} vs {}", op, lt, rt),
                        span,
                    ));
                }
                lt
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let hint = expected.filter(|t| t.is_int());
                let (lt, rt) = if hint.is_none() && matches!(lhs.kind, ExprKind::IntLit(_)) {
                    let rt = self.check_expr(rhs, None);
                    let lhs_hint = if rt.is_int() { Some(&rt) } else { None };
                    let lt = self.check_expr(lhs, lhs_hint);
                    (lt, rt)
                } else {
                    let lt = self.check_expr(lhs, hint);
                    let rt = self.check_expr(rhs, Some(&lt));
                    (lt, rt)
                };
                if !lt.is_int() {
                    self.errors.push(Diagnostic::error(
                        "E0228",
                        format!("operator '{}' requires integer operands, found {}", op, lt),
                        span,
                    ));
                }
                if lt != rt {
                    if self.in_spec && lt.is_int() && rt.is_int() {
                        return Type::I64;
                    }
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
                let rhs_hint = if lt.is_numeric() { Some(&lt) } else { None };
                let rt = self.check_expr(rhs, rhs_hint);
                let lt = if matches!(lhs.kind, ExprKind::IntLit(_)) && rt.is_int() {
                    self.expr_types.insert(lhs.id, rt.clone());
                    rt.clone()
                } else {
                    lt
                };
                if !lt.is_numeric() || (lt != rt && !(self.in_spec && lt.is_int() && rt.is_int())) {
                    self.errors.push(Diagnostic::error(
                        "E0230",
                        format!(
                            "comparison '{}' requires matching numeric types, found {} and {}",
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
                if lt != rt && !(self.in_spec && lt.is_int() && rt.is_int()) {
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
}
