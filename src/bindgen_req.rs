use crate::ast::{BinOp, CheckedProgram, Expr, ExprKind, Function, Type, UnOp};

/// Emit Python precondition checks (`if not (<cond>): raise ValueError(...)`)
/// for every pure `requires` clause that can be translated without quantifiers or spec calls.
pub(crate) fn emit_python_requires(checked: &CheckedProgram, f: &Function) -> Vec<String> {
    let mut out = Vec::new();
    for req in &f.requires {
        if let Some(cond) = fmt_py_expr(checked, req) {
            let msg = cond.replace('\\', "\\\\").replace('"', "\\\"");
            out.push(format!(
                "if not ({}): raise ValueError(\"Fang precondition violated: {}\")",
                cond, msg
            ));
        }
    }
    out
}

/// Emit JS/TS precondition checks (`if (!(<cond>)) throw new RangeError(...)`)
/// for every pure `requires` clause that can be translated without quantifiers or spec calls.
/// Uses `BigInt(...)` coercion when `i64`/`u64` values appear so JS never throws `TypeError`.
pub(crate) fn emit_js_requires(checked: &CheckedProgram, f: &Function) -> Vec<String> {
    let mut out = Vec::new();
    for req in &f.requires {
        if let Some(cond) = fmt_js_expr(checked, req) {
            let msg = cond.replace('\\', "\\\\").replace('"', "\\\"");
            out.push(format!(
                "if (!({})) throw new RangeError(\"Fang precondition violated: {}\");",
                cond, msg
            ));
        }
    }
    out
}

fn is_big_int(ty: &Type) -> bool {
    matches!(ty, Type::I64 | Type::U64)
}

fn fmt_py_expr(checked: &CheckedProgram, expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(n.to_string()),
        ExprKind::FloatLit(s) => Some(s.clone()),
        ExprKind::BoolLit(b) => Some(if *b { "True".into() } else { "False".into() }),
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::Len(inner) => Some(format!("len({})", fmt_py_expr(checked, inner)?)),
        ExprKind::FieldAccess { base, field } => {
            Some(format!("{}.{}", fmt_py_expr(checked, base)?, field))
        }
        ExprKind::Ref { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            fmt_py_expr(checked, inner)
        }
        ExprKind::Unary(UnOp::Not, inner) => {
            Some(format!("(not ({}))", fmt_py_expr(checked, inner)?))
        }
        ExprKind::Unary(UnOp::Neg, inner) => {
            Some(format!("(-({}))", fmt_py_expr(checked, inner)?))
        }
        ExprKind::Binary(op, lhs, rhs) => {
            let l = fmt_py_expr(checked, lhs)?;
            let r = fmt_py_expr(checked, rhs)?;
            let s = match op {
                BinOp::Add => format!("({} + {})", l, r),
                BinOp::Sub => format!("({} - {})", l, r),
                BinOp::Mul => format!("({} * {})", l, r),
                BinOp::Eq => format!("({} == {})", l, r),
                BinOp::Ne => format!("({} != {})", l, r),
                BinOp::Lt => format!("({} < {})", l, r),
                BinOp::Le => format!("({} <= {})", l, r),
                BinOp::Gt => format!("({} > {})", l, r),
                BinOp::Ge => format!("({} >= {})", l, r),
                BinOp::And => format!("({} and {})", l, r),
                BinOp::Or => format!("({} or {})", l, r),
                BinOp::Implies => format!("((not ({})) or ({}))", l, r),
                BinOp::BitAnd => format!("({} & {})", l, r),
                BinOp::BitOr => format!("({} | {})", l, r),
                BinOp::BitXor => format!("({} ^ {})", l, r),
                BinOp::Shl => format!("({} << {})", l, r),
                BinOp::Shr => format!("({} >> {})", l, r),
                BinOp::Div | BinOp::Mod => return None, // avoid ZeroDivisionError in precondition check
            };
            Some(s)
        }
        _ => None,
    }
}

fn fmt_js_expr(checked: &CheckedProgram, expr: &Expr) -> Option<String> {
    let ty = checked.expr_type(expr);
    let big = is_big_int(ty);
    fmt_js_expr_mode(checked, expr, big)
}

fn fmt_js_expr_mode(checked: &CheckedProgram, expr: &Expr, as_big: bool) -> Option<String> {
    match &expr.kind {
        ExprKind::IntLit(n) => {
            if as_big {
                Some(format!("BigInt({})", n))
            } else {
                Some(n.to_string())
            }
        }
        ExprKind::FloatLit(s) => Some(s.clone()),
        ExprKind::BoolLit(b) => Some(if *b { "true".into() } else { "false".into() }),
        ExprKind::Var(name) => {
            let vty = checked.expr_type(expr);
            if as_big || is_big_int(vty) {
                Some(format!("BigInt({})", name))
            } else {
                Some(name.clone())
            }
        }
        ExprKind::Len(inner) => {
            let base = fmt_js_expr_mode(checked, inner, false)?;
            if as_big {
                Some(format!("BigInt({}.length)", base))
            } else {
                Some(format!("{}.length", base))
            }
        }
        ExprKind::FieldAccess { base, field } => {
            let b = fmt_js_expr_mode(checked, base, false)?;
            let fty = checked.expr_type(expr);
            if as_big || is_big_int(fty) {
                Some(format!("BigInt({}.{})", b, field))
            } else {
                Some(format!("{}.{}", b, field))
            }
        }
        ExprKind::Ref { expr: inner, .. } => fmt_js_expr_mode(checked, inner, as_big),
        ExprKind::Cast { expr: inner, ty } => {
            let target_big = as_big || is_big_int(ty);
            fmt_js_expr_mode(checked, inner, target_big)
        }
        ExprKind::Unary(UnOp::Not, inner) => {
            Some(format!("(!({}))", fmt_js_expr_mode(checked, inner, false)?))
        }
        ExprKind::Unary(UnOp::Neg, inner) => {
            Some(format!("(-({}))", fmt_js_expr_mode(checked, inner, as_big)?))
        }
        ExprKind::Binary(op, lhs, rhs) => {
            let use_big = as_big
                || is_big_int(checked.expr_type(lhs))
                || is_big_int(checked.expr_type(rhs));
            let op_big = match op {
                BinOp::And | BinOp::Or | BinOp::Implies => false,
                _ => use_big,
            };
            let l = fmt_js_expr_mode(checked, lhs, op_big)?;
            let r = fmt_js_expr_mode(checked, rhs, op_big)?;
            let s = match op {
                BinOp::Add => format!("({} + {})", l, r),
                BinOp::Sub => format!("({} - {})", l, r),
                BinOp::Mul => format!("({} * {})", l, r),
                BinOp::Eq => format!("({} === {})", l, r),
                BinOp::Ne => format!("({} !== {})", l, r),
                BinOp::Lt => format!("({} < {})", l, r),
                BinOp::Le => format!("({} <= {})", l, r),
                BinOp::Gt => format!("({} > {})", l, r),
                BinOp::Ge => format!("({} >= {})", l, r),
                BinOp::And => format!("({} && {})", l, r),
                BinOp::Or => format!("({} || {})", l, r),
                BinOp::Implies => format!("((!({})) || ({}))", l, r),
                BinOp::BitAnd => format!("({} & {})", l, r),
                BinOp::BitOr => format!("({} | {})", l, r),
                BinOp::BitXor => format!("({} ^ {})", l, r),
                BinOp::Shl => format!("({} << {})", l, r),
                BinOp::Shr => format!("({} >> {})", l, r),
                BinOp::Div | BinOp::Mod => return None,
            };
            Some(s)
        }
        _ => None,
    }
}
