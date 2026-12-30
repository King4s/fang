use crate::ast::{BinOp, CheckedProgram, Expr, ExprKind, Function, Type, UnOp};

pub(crate) const PY_PREAMBLE_HELPERS: &str = "_fang_len = len\n_fang_bytes = bytes\n_fang_bytearray = bytearray\n_fang_int = int\n_fang_bool = bool\n_fang_str = str\n_fang_abs = abs\n_fang_zip = zip\n_fang_iter = iter\n_fang_hasattr = hasattr\n_fang_isinstance = isinstance\n_fang_ValueError = ValueError\n_fang_TypeError = TypeError\n\ndef _fang_check_bytes(_b, _name):\n    if _fang_isinstance(_b, (_fang_bytes, _fang_bytearray)):\n        return _b\n    if _fang_isinstance(_b, (_fang_int, _fang_str)):\n        raise _fang_ValueError(f\"Fang argument '{_name}' must be bytes or sequence of u8\")\n    try:\n        _it = _fang_iter(_b)\n    except _fang_TypeError:\n        raise _fang_ValueError(f\"Fang argument '{_name}' must be bytes or sequence of u8\")\n    _out = _fang_bytearray()\n    for _e in _it:\n        if _fang_isinstance(_e, _fang_bool) or not _fang_isinstance(_e, _fang_int) or _e < 0 or _e > 255:\n            raise _fang_ValueError(f\"Fang argument '{_name}' element out of range for u8\")\n        _out.append(_e)\n    return _fang_bytes(_out)\n\n";

pub(crate) const PY_TDIV_HELPERS: &str = "def _fang_tdiv(a, b):\n    if b == 0:\n        raise _fang_ValueError(\"Fang precondition violated: division by zero\")\n    q = _fang_abs(a) // _fang_abs(b)\n    return -q if (a < 0) ^ (b < 0) else q\n\ndef _fang_trem(a, b):\n    return a - _fang_tdiv(a, b) * b\n\n";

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

/// Emit Python runtime argument range checks (`ValueError` on bool, invalid bytes, or out-of-range).
pub(crate) fn emit_python_arg_checks(checked: &CheckedProgram, f: &Function) -> Vec<String> {
    let mut out = Vec::new();
    for p in &f.params {
        if let Some((min, max)) = p.ty.int_bounds_for(64) {
            out.push(format!(
                "if _fang_isinstance({n}, _fang_bool) or not _fang_isinstance({n}, _fang_int) or {n} < {min} or {n} > {max}: raise _fang_ValueError(\"Fang argument '{n}' out of range for {ty}\")",
                n = p.name, min = min, max = max, ty = p.ty
            ));
        } else if p.ty.is_byte_slice() {
            out.push(format!("{n} = _fang_check_bytes({n}, \"{n}\")", n = p.name));
        } else if let Some(def) = crate::backend_wasm::is_ffi_flat_struct(checked, &p.ty) {
            out.push(format!(
                "if not _fang_isinstance({n}, {st}): raise _fang_ValueError(\"Fang argument '{n}' must be an instance of {st}\")",
                n = p.name, st = def.name
            ));
            for fld in &def.fields {
                if let Some((min, max)) = fld.ty.int_bounds_for(64) {
                    out.push(format!(
                        "if _fang_isinstance({n}.{fnm}, _fang_bool) or not _fang_isinstance({n}.{fnm}, _fang_int) or {n}.{fnm} < {min} or {n}.{fnm} > {max}: raise _fang_ValueError(\"Fang argument '{n}.{fnm}' out of range for {ty}\")",
                        n = p.name, fnm = fld.name, min = min, max = max, ty = fld.ty
                    ));
                }
            }
        }
    }
    out
}

fn emit_js_int_check(expr_js: &str, label: &str, ty: &Type) -> Option<String> {
    if matches!(ty, Type::I64 | Type::U64) {
        let (min, max) = ty.int_bounds_for(32).unwrap();
        Some(format!(
            "if (typeof {e} !== 'bigint' && !Number.isInteger({e})) throw new RangeError(\"Fang argument '{l}' must be an integer\"); {{ const __v = BigInt({e}); if (__v < {min}n || __v > {max}n) throw new RangeError(\"Fang argument '{l}' out of range for {ty}\"); }}",
            e = expr_js, l = label, min = min, max = max, ty = ty
        ))
    } else {
        let (min, max) = ty.int_bounds_for(32)?;
        Some(format!(
            "if (typeof {e} !== 'number' || !Number.isInteger({e}) || {e} < {min} || {e} > {max}) throw new RangeError(\"Fang argument '{l}' out of range for {ty}\");",
            e = expr_js, l = label, min = min, max = max, ty = ty
        ))
    }
}

/// Emit JS/TS runtime argument range checks (`RangeError` on invalid or out-of-range).
pub(crate) fn emit_js_arg_checks(checked: &CheckedProgram, f: &Function) -> Vec<String> {
    let mut out = Vec::new();
    for p in &f.params {
        if let Some(chk) = emit_js_int_check(&p.name, &p.name, &p.ty) {
            out.push(chk);
        } else if p.ty.is_byte_slice() {
            out.push(format!(
                "if (!({n} instanceof Uint8Array)) {{ if (!Array.isArray({n}) && !({n} && typeof {n}[Symbol.iterator] === 'function')) throw new RangeError(\"Fang argument '{n}' must be a Uint8Array or array of u8\"); for (const __e of {n}) {{ if (typeof __e !== 'number' || !Number.isInteger(__e) || __e < 0 || __e > 255) throw new RangeError(\"Fang argument '{n}' element out of range for u8\"); }} }}",
                n = p.name
            ));
        } else if let Some(def) = crate::backend_wasm::is_ffi_flat_struct(checked, &p.ty) {
            out.push(format!(
                "if ({n} === null || typeof {n} !== 'object') throw new RangeError(\"Fang argument '{n}' must be an object of {st}\");",
                n = p.name, st = def.name
            ));
            for fld in &def.fields {
                let expr_js = format!("{}.{}", p.name, fld.name);
                if let Some(chk) = emit_js_int_check(&expr_js, &expr_js, &fld.ty) {
                    out.push(chk);
                }
            }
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
            out.push(format!("if not ({}): raise _fang_ValueError(\"Fang precondition violated: {}\")", cond, msg));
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
        ExprKind::Len(inner) => Some(format!("_fang_len({})", fmt_py_expr(checked, inner, uses_dm)?)),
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
        ExprKind::IntLit(n) => Some(if as_big { format!("{}n", n) } else { n.to_string() }),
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
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl => {
                    let sym = match op {
                        BinOp::BitAnd => "&",
                        BinOp::BitOr => "|",
                        BinOp::BitXor => "^",
                        BinOp::Shl => "<<",
                        _ => unreachable!(),
                    };
                    let raw = format!("({} {} {})", l, sym, r);
                    let res_ty = checked.expr_type(expr);
                    if op_big {
                        if matches!(op, BinOp::Shl) {
                            if matches!(res_ty, Type::U64) {
                                format!("BigInt.asUintN(64, {})", raw)
                            } else {
                                format!("BigInt.asIntN(64, {})", raw)
                            }
                        } else {
                            raw
                        }
                    } else {
                        match res_ty {
                            Type::U32 | Type::Usize => format!("({} >>> 0)", raw),
                            Type::U8 => format!("({} & 0xff)", raw),
                            Type::U16 => format!("({} & 0xffff)", raw),
                            Type::I16 => format!("(({} << 16) >> 16)", raw),
                            _ => raw,
                        }
                    }
                }
                BinOp::Shr => {
                    let res_ty = checked.expr_type(expr);
                    if !op_big && res_ty.is_unsigned() {
                        format!("({} >>> {})", l, r)
                    } else {
                        format!("({} >> {})", l, r)
                    }
                }
            };
            Some(s)
        }
        _ => None,
    }
}

fn fmt_go_expr(_checked: &CheckedProgram, expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(n.to_string()),
        ExprKind::FloatLit(s) => Some(s.clone()),
        ExprKind::BoolLit(b) => Some(if *b { "true".into() } else { "false".into() }),
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::Len(inner) => Some(format!("len({})", fmt_go_expr(_checked, inner)?)),
        ExprKind::FieldAccess { base, field } => {
            Some(format!("{}.{}", fmt_go_expr(_checked, base)?, field))
        }
        ExprKind::Ref { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            fmt_go_expr(_checked, inner)
        }
        ExprKind::Unary(UnOp::Not, inner) => Some(format!("(!({}))", fmt_go_expr(_checked, inner)?)),
        ExprKind::Unary(UnOp::Neg, inner) => Some(format!("(-({}))", fmt_go_expr(_checked, inner)?)),
        ExprKind::Binary(op, lhs, rhs) => {
            let l = fmt_go_expr(_checked, lhs)?;
            let r = fmt_go_expr(_checked, rhs)?;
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
