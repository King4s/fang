use crate::ast::{BinOp, CheckedProgram, Expr, ExprKind, Function, Type, UnOp};

pub(crate) const PY_TDIV_HELPERS: &str = "def _fang_tdiv(a, b):\n    if b == 0:\n        raise ValueError(\"Fang precondition violated: division by zero\")\n    q = abs(a) // abs(b)\n    return -q if (a < 0) ^ (b < 0) else q\n\ndef _fang_trem(a, b):\n    return a - _fang_tdiv(a, b) * b\n\n";

pub(crate) const JS_TDIV_HELPERS: &str = "\
function _fang_tdiv(a, b) {\n\
  if (typeof a === 'bigint' || typeof b === 'bigint') {\n\
    const ba = BigInt(a), bb = BigInt(b);\n\
    if (bb === 0n) throw new RangeError('Fang precondition violated: division by zero');\n\
    return ba / bb;\n\
  }\n\
  if (b === 0) throw new RangeError('Fang precondition violated: division by zero');\n\
  return Math.trunc(a / b);\n\
}\n\
function _fang_trem(a, b) {\n\
  if (typeof a === 'bigint' || typeof b === 'bigint') {\n\
    const ba = BigInt(a), bb = BigInt(b);\n\
    if (bb === 0n) throw new RangeError('Fang precondition violated: modulo by zero');\n\
    return ba % bb;\n\
  }\n\
  if (b === 0) throw new RangeError('Fang precondition violated: modulo by zero');\n\
  return a % b;\n\
}\n";

/// Emit Python runtime integer argument range checks (`ValueError` on bool or out-of-range).
pub(crate) fn emit_python_arg_checks(f: &Function) -> Vec<String> {
    let mut out = Vec::new();
    for p in &f.params {
        if let Some((min, max)) = p.ty.int_bounds_for(64) {
            out.push(format!(
                "if isinstance({n}, bool) or not isinstance({n}, int) or {n} < {min} or {n} > {max}: raise ValueError(\"Fang argument '{n}' out of range for {ty}\")",
                n = p.name, min = min, max = max, ty = p.ty
            ));
        }
    }
    out
}

/// Emit JS/TS runtime integer argument range checks (`RangeError` on invalid or out-of-range).
pub(crate) fn emit_js_arg_checks(f: &Function) -> Vec<String> {
    let mut out = Vec::new();
    for p in &f.params {
        if matches!(p.ty, Type::I64 | Type::U64) {
            let (min, max) = p.ty.int_bounds_for(32).unwrap();
            out.push(format!(
                "if (typeof {n} !== 'bigint' && !Number.isInteger({n})) throw new RangeError(\"Fang argument '{n}' must be an integer\"); {{ const __v = BigInt({n}); if (__v < {min}n || __v > {max}n) throw new RangeError(\"Fang argument '{n}' out of range for {ty}\"); }}",
                n = p.name, min = min, max = max, ty = p.ty
            ));
        } else if let Some((min, max)) = p.ty.int_bounds_for(32) {
            out.push(format!(
                "if (typeof {n} !== 'number' || !Number.isInteger({n}) || {n} < {min} || {n} > {max}) throw new RangeError(\"Fang argument '{n}' out of range for {ty}\");",
                n = p.name, min = min, max = max, ty = p.ty
            ));
        }
    }
    out
}

/// Emit Python precondition checks; returns `(lines, skipped_count, uses_div_mod)`.
pub(crate) fn emit_python_requires(checked: &CheckedProgram, f: &Function) -> (Vec<String>, usize, bool) {
    let mut out = Vec::new();
    let mut skipped = 0usize;
    let mut uses_dm = false;
    for req in &f.requires {
        let mut dm = false;
        if let Some(cond) = fmt_py_expr(checked, req, &mut dm) {
            uses_dm |= dm;
            let msg = cond.replace('\\', "\\\\").replace('"', "\\\"");
            out.push(format!("if not ({}): raise ValueError(\"Fang precondition violated: {}\")", cond, msg));
        } else {
            skipped += 1;
        }
    }
    if skipped > 0 {
        eprintln!("warning: skipped {} untranslated requires clause(s) in python wrapper for '{}'", skipped, f.name);
        out.push(format!("# warning: {} untranslated requires clause(s) skipped", skipped));
    }
    (out, skipped, uses_dm)
}

/// Emit JS/TS precondition checks; returns `(lines, skipped_count, uses_div_mod)`.
pub(crate) fn emit_js_requires(checked: &CheckedProgram, f: &Function) -> (Vec<String>, usize, bool) {
    let mut out = Vec::new();
    let mut skipped = 0usize;
    let mut uses_dm = false;
    for req in &f.requires {
        let mut dm = false;
        if let Some(cond) = fmt_js_expr(checked, req, &mut dm) {
            uses_dm |= dm;
            let msg = cond.replace('\\', "\\\\").replace('"', "\\\"");
            out.push(format!("if (!({})) throw new RangeError(\"Fang precondition violated: {}\");", cond, msg));
        } else {
            skipped += 1;
        }
    }
    if skipped > 0 {
        eprintln!("warning: skipped {} untranslated requires clause(s) in js/ts wrapper for '{}'", skipped, f.name);
        out.push(format!("/* warning: {} untranslated requires clause(s) skipped */", skipped));
    }
    (out, skipped, uses_dm)
}

/// Emit Go precondition checks; returns `(lines, skipped_count)`.
pub(crate) fn emit_go_requires(checked: &CheckedProgram, f: &Function) -> (Vec<String>, usize) {
    let mut out = Vec::new();
    let mut skipped = 0usize;
    for req in &f.requires {
        if let Some(cond) = fmt_go_expr(checked, req) {
            let msg = cond.replace('\\', "\\\\").replace('"', "\\\"");
            out.push(format!("if !({}) {{ panic(\"Fang precondition violated: {}\") }}", cond, msg));
        } else {
            skipped += 1;
        }
    }
    if skipped > 0 {
        eprintln!("warning: skipped {} untranslated requires clause(s) in go wrapper for '{}'", skipped, f.name);
        out.push(format!("// warning: {} untranslated requires clause(s) skipped", skipped));
    }
    (out, skipped)
}

fn is_big_int(ty: &Type) -> bool {
    matches!(ty, Type::I64 | Type::U64)
}

fn fmt_py_expr(checked: &CheckedProgram, expr: &Expr, uses_dm: &mut bool) -> Option<String> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(n.to_string()),
        ExprKind::FloatLit(s) => Some(s.clone()),
        ExprKind::BoolLit(b) => Some(if *b { "True".into() } else { "False".into() }),
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::Len(inner) => Some(format!("len({})", fmt_py_expr(checked, inner, uses_dm)?)),
        ExprKind::FieldAccess { base, field } => {
            Some(format!("{}.{}", fmt_py_expr(checked, base, uses_dm)?, field))
        }
        ExprKind::Ref { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            fmt_py_expr(checked, inner, uses_dm)
        }
        ExprKind::Unary(UnOp::Not, inner) => {
            Some(format!("(not ({}))", fmt_py_expr(checked, inner, uses_dm)?))
        }
        ExprKind::Unary(UnOp::Neg, inner) => {
            Some(format!("(-({}))", fmt_py_expr(checked, inner, uses_dm)?))
        }
        ExprKind::Binary(op, lhs, rhs) => {
            let l = fmt_py_expr(checked, lhs, uses_dm)?;
            let r = fmt_py_expr(checked, rhs, uses_dm)?;
            let s = match op {
                BinOp::Add => format!("({} + {})", l, r),
                BinOp::Sub => format!("({} - {})", l, r),
                BinOp::Mul => format!("({} * {})", l, r),
                BinOp::Div => {
                    if *checked.expr_type(lhs) == Type::F64 {
                        format!("({} / {})", l, r)
                    } else {
                        *uses_dm = true;
                        format!("_fang_tdiv({}, {})", l, r)
                    }
                }
                BinOp::Mod => {
                    *uses_dm = true;
                    format!("_fang_trem({}, {})", l, r)
                }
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
            };
            Some(s)
        }
        _ => None,
    }
}

fn fmt_js_expr(checked: &CheckedProgram, expr: &Expr, uses_dm: &mut bool) -> Option<String> {
    let big = is_big_int(checked.expr_type(expr));
    fmt_js_expr_mode(checked, expr, big, uses_dm)
}

fn fmt_js_expr_mode(checked: &CheckedProgram, expr: &Expr, as_big: bool, uses_dm: &mut bool) -> Option<String> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(if as_big { format!("BigInt({})", n) } else { n.to_string() }),
        ExprKind::FloatLit(s) => Some(s.clone()),
        ExprKind::BoolLit(b) => Some(if *b { "true".into() } else { "false".into() }),
        ExprKind::Var(name) => {
            if as_big || is_big_int(checked.expr_type(expr)) {
                Some(format!("BigInt({})", name))
            } else {
                Some(name.clone())
            }
        }
        ExprKind::Len(inner) => {
            let base = fmt_js_expr_mode(checked, inner, false, uses_dm)?;
            Some(if as_big { format!("BigInt({}.length)", base) } else { format!("{}.length", base) })
        }
        ExprKind::FieldAccess { base, field } => {
            let b = fmt_js_expr_mode(checked, base, false, uses_dm)?;
            if as_big || is_big_int(checked.expr_type(expr)) {
                Some(format!("BigInt({}.{})", b, field))
            } else {
                Some(format!("{}.{}", b, field))
            }
        }
        ExprKind::Ref { expr: inner, .. } => fmt_js_expr_mode(checked, inner, as_big, uses_dm),
        ExprKind::Cast { expr: inner, ty } => fmt_js_expr_mode(checked, inner, as_big || is_big_int(ty), uses_dm),
        ExprKind::Unary(UnOp::Not, inner) => Some(format!("(!({}))", fmt_js_expr_mode(checked, inner, false, uses_dm)?)),
        ExprKind::Unary(UnOp::Neg, inner) => Some(format!("(-({}))", fmt_js_expr_mode(checked, inner, as_big, uses_dm)?)),
        ExprKind::Binary(op, lhs, rhs) => {
            let use_big = as_big || is_big_int(checked.expr_type(lhs)) || is_big_int(checked.expr_type(rhs));
            let op_big = match op {
                BinOp::And | BinOp::Or | BinOp::Implies => false,
                _ => use_big,
            };
            let l = fmt_js_expr_mode(checked, lhs, op_big, uses_dm)?;
            let r = fmt_js_expr_mode(checked, rhs, op_big, uses_dm)?;
            let s = match op {
                BinOp::Add => format!("({} + {})", l, r),
                BinOp::Sub => format!("({} - {})", l, r),
                BinOp::Mul => format!("({} * {})", l, r),
                BinOp::Div => {
                    if *checked.expr_type(lhs) == Type::F64 {
                        format!("({} / {})", l, r)
                    } else {
                        *uses_dm = true;
                        format!("_fang_tdiv({}, {})", l, r)
                    }
                }
                BinOp::Mod => {
                    *uses_dm = true;
                    format!("_fang_trem({}, {})", l, r)
                }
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
            };
            Some(s)
        }
        _ => None,
    }
}

fn fmt_go_expr(checked: &CheckedProgram, expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(n.to_string()),
        ExprKind::FloatLit(s) => Some(s.clone()),
        ExprKind::BoolLit(b) => Some(if *b { "true".into() } else { "false".into() }),
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::Len(inner) => Some(format!("len({})", fmt_go_expr(checked, inner)?)),
        ExprKind::FieldAccess { base, field } => {
            Some(format!("{}.{}", fmt_go_expr(checked, base)?, field))
        }
        ExprKind::Ref { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            fmt_go_expr(checked, inner)
        }
        ExprKind::Unary(UnOp::Not, inner) => Some(format!("(!({}))", fmt_go_expr(checked, inner)?)),
        ExprKind::Unary(UnOp::Neg, inner) => Some(format!("(-({}))", fmt_go_expr(checked, inner)?)),
        ExprKind::Binary(op, lhs, rhs) => {
            let l = fmt_go_expr(checked, lhs)?;
            let r = fmt_go_expr(checked, rhs)?;
            let s = match op {
                BinOp::Add => format!("({} + {})", l, r),
                BinOp::Sub => format!("({} - {})", l, r),
                BinOp::Mul => format!("({} * {})", l, r),
                BinOp::Div => format!("({} / {})", l, r),
                BinOp::Mod => format!("({} % {})", l, r),
                BinOp::Eq => format!("({} == {})", l, r),
                BinOp::Ne => format!("({} != {})", l, r),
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
            };
            Some(s)
        }
        _ => None,
    }
}
