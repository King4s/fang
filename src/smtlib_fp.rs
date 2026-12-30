use std::collections::BTreeSet;

use crate::smtlib::{sanitize_sym, vc_uses_int_div_mod, TDIV_TREM_DEFS};
use crate::vcgen::{Formula, Term, VerificationCondition};

#[derive(Default)]
struct FpSorts {
    float_vars: BTreeSet<String>,
    int_vars: BTreeSet<String>,
    eq_vars: BTreeSet<String>,
    bool_vars: BTreeSet<String>,
    uses_rem: bool,
    to_int_fns: BTreeSet<String>,
}

/// Emit an IEEE-754 `Float64` (`(_ FloatingPoint 11 53)`) SMT-LIB2 script when the VC contains
/// `__f64_` terms/atoms and sorts can be inferred without conflicts. Returns `None` to fall back
/// to the default `QF_NIA` encoding when there are no `f64` symbols or on a sort conflict.
pub(crate) fn try_vc_to_smtlib2_fp(vc: &VerificationCondition) -> Option<String> {
    if !vc_mentions_f64(vc) {
        return None;
    }

    let mut sorts = FpSorts::default();
    for p in &vc.premises {
        collect_formula_sorts(p, &mut sorts);
    }
    collect_formula_sorts(&vc.goal, &mut sorts);

    // Fixed-point propagation across `Formula::Eq` and `Term::Ite` so `const TAB_MIN: f64 = 76.0`
    // and branch merges inherit `Float64` cleanly.
    for _ in 0..8 {
        let before = sorts.float_vars.len();
        for p in &vc.premises {
            propagate_formula_eqs(p, &mut sorts);
        }
        propagate_formula_eqs(&vc.goal, &mut sorts);
        if sorts.float_vars.len() == before {
            break;
        }
    }

    // Abort and fall back to QF_NIA on any variable strictly used as both Int and Float64.
    if sorts.float_vars.iter().any(|v| sorts.int_vars.contains(v)) {
        return None;
    }
    for v in &sorts.eq_vars {
        if !sorts.float_vars.contains(v) {
            sorts.int_vars.insert(v.clone());
        }
    }
    for v in &sorts.float_vars {
        sorts.int_vars.remove(v);
    }

    let mut out = String::new();
    out.push_str(&format!("; Fang VC #{} [{}] in {}\n", vc.id, vc.kind, vc.function));
    out.push_str(&format!("; {}\n", vc.description));
    out.push_str("(set-logic ALL)\n");
    out.push_str("(set-option :produce-models true)\n");

    for v in &sorts.float_vars {
        out.push_str(&format!("(declare-const {} Float64)\n", sanitize_sym(v)));
    }
    for v in &sorts.int_vars {
        out.push_str(&format!("(declare-const {} Int)\n", sanitize_sym(v)));
    }
    for v in &sorts.bool_vars {
        out.push_str(&format!("(declare-const {} Bool)\n", sanitize_sym(v)));
    }
    if sorts.uses_rem {
        out.push_str("(declare-fun __f64_rem (Float64 Float64) Float64)\n");
    }
    for name in &sorts.to_int_fns {
        out.push_str(&format!("(declare-fun {} (Float64) Int)\n", sanitize_sym(name)));
    }
    if vc_uses_int_div_mod(vc) {
        out.push_str(TDIV_TREM_DEFS);
    }
    for p in &vc.premises {
        out.push_str(&format!("(assert {})\n", fmt_fp_formula(p, &sorts)));
    }
    out.push_str(&format!("(assert (not {}))\n", fmt_fp_formula(&vc.goal, &sorts)));
    out.push_str("(check-sat)\n");
    out.push_str("(get-model)\n");
    Some(out)
}

fn vc_mentions_f64(vc: &VerificationCondition) -> bool {
    vc.premises.iter().any(formula_mentions_f64) || formula_mentions_f64(&vc.goal)
}

fn formula_mentions_f64(f: &Formula) -> bool {
    match f {
        Formula::Bool(_) => false,
        Formula::Atom(a) => a.contains("__f64_"),
        Formula::Eq(a, b)
        | Formula::Ne(a, b)
        | Formula::Lt(a, b)
        | Formula::Le(a, b)
        | Formula::Gt(a, b)
        | Formula::Ge(a, b) => term_mentions_f64(a) || term_mentions_f64(b),
        Formula::Not(a) => formula_mentions_f64(a),
        Formula::And(vs) | Formula::Or(vs) => vs.iter().any(formula_mentions_f64),
        Formula::Implies(a, b) => formula_mentions_f64(a) || formula_mentions_f64(b),
        Formula::Forall { lo, hi, body, .. } => {
            term_mentions_f64(lo) || term_mentions_f64(hi) || formula_mentions_f64(body)
        }
    }
}

fn term_mentions_f64(t: &Term) -> bool {
    match t {
        Term::Int(_) => false,
        Term::Var(v) => v.starts_with("__f64_c_"),
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            term_mentions_f64(a) || term_mentions_f64(b)
        }
        Term::Neg(a) | Term::Len(a) | Term::Field(a, _) | Term::Tag(a) | Term::Payload(a) => {
            term_mentions_f64(a)
        }
        Term::Select(a, b) => term_mentions_f64(a) || term_mentions_f64(b),
        Term::Store(a, b, c) => term_mentions_f64(a) || term_mentions_f64(b) || term_mentions_f64(c),
        Term::Ite(c, th, el) => formula_mentions_f64(c) || term_mentions_f64(th) || term_mentions_f64(el),
        Term::App(name, args) => name.starts_with("__f64_") || args.iter().any(term_mentions_f64),
    }
}

fn is_f64_const(s: &str) -> bool {
    s.strip_prefix("__f64_c_")
        .is_some_and(|h| h.len() == 16 && h.bytes().all(|b| b.is_ascii_hexdigit()))
}

fn term_is_float(t: &Term, sorts: &FpSorts) -> bool {
    match t {
        Term::Var(v) => is_f64_const(v) || sorts.float_vars.contains(v),
        Term::App(name, _) => {
            matches!(
                name.as_str(),
                "__f64_add" | "__f64_sub" | "__f64_mul" | "__f64_div" | "__f64_rem" | "__f64_neg" | "__f64_from_int"
            )
        }
        Term::Ite(_, th, el) => term_is_float(th, sorts) || term_is_float(el, sorts),
        _ => false,
    }
}

fn collect_formula_sorts(f: &Formula, sorts: &mut FpSorts) {
    match f {
        Formula::Bool(_) => {}
        Formula::Atom(a) => {
            if let Some((op, args)) = parse_fp_atom(a) {
                if matches!(op, "__f64_lt" | "__f64_eq") && args.len() == 2 {
                    collect_raw_fp_sorts(&args[0], sorts);
                    collect_raw_fp_sorts(&args[1], sorts);
                    return;
                }
            }
            sorts.bool_vars.insert(a.clone());
        }
        Formula::Eq(a, b) | Formula::Ne(a, b) => {
            collect_term_sorts(a, false, sorts);
            collect_term_sorts(b, false, sorts);
        }
        Formula::Lt(a, b) | Formula::Le(a, b) | Formula::Gt(a, b) | Formula::Ge(a, b) => {
            collect_term_sorts(a, true, sorts);
            collect_term_sorts(b, true, sorts);
        }
        Formula::Not(a) => collect_formula_sorts(a, sorts),
        Formula::And(vs) | Formula::Or(vs) => {
            for v in vs {
                collect_formula_sorts(v, sorts);
            }
        }
        Formula::Implies(a, b) => {
            collect_formula_sorts(a, sorts);
            collect_formula_sorts(b, sorts);
        }
        Formula::Forall { var, lo, hi, body } => {
            collect_term_sorts(lo, true, sorts);
            collect_term_sorts(hi, true, sorts);
            let had = sorts.int_vars.contains(var);
            collect_formula_sorts(body, sorts);
            if !had {
                sorts.int_vars.remove(var);
            }
        }
    }
}

fn collect_term_sorts(t: &Term, force_int: bool, sorts: &mut FpSorts) {
    match t {
        Term::Int(_) => {}
        Term::Var(v) => {
            if is_f64_const(v) {
                return;
            }
            if force_int {
                sorts.int_vars.insert(v.clone());
            } else if !sorts.float_vars.contains(v) {
                sorts.eq_vars.insert(v.clone());
            }
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            collect_term_sorts(a, true, sorts);
            collect_term_sorts(b, true, sorts);
        }
        Term::Neg(a) => collect_term_sorts(a, true, sorts),
        Term::Ite(c, th, el) => {
            collect_formula_sorts(c, sorts);
            collect_term_sorts(th, force_int, sorts);
            collect_term_sorts(el, force_int, sorts);
        }
        Term::App(name, args) => match name.as_str() {
            "__f64_add" | "__f64_sub" | "__f64_mul" | "__f64_div" | "__f64_neg" => {
                for a in args {
                    mark_term_float(a, sorts);
                }
            }
            "__f64_rem" => {
                sorts.uses_rem = true;
                for a in args {
                    mark_term_float(a, sorts);
                }
            }
            "__f64_from_int" => {
                for a in args {
                    collect_term_sorts(a, true, sorts);
                }
            }
            other if other.starts_with("__f64_to_") => {
                sorts.to_int_fns.insert(other.to_string());
                for a in args {
                    mark_term_float(a, sorts);
                }
            }
            _ => {
                sorts.int_vars.insert(t.to_string());
            }
        },
        other => {
            sorts.int_vars.insert(other.to_string());
        }
    }
}

fn mark_term_float(t: &Term, sorts: &mut FpSorts) {
    match t {
        Term::Var(v) => {
            if !is_f64_const(v) {
                sorts.float_vars.insert(v.clone());
            }
        }
        Term::Ite(c, th, el) => {
            collect_formula_sorts(c, sorts);
            mark_term_float(th, sorts);
            mark_term_float(el, sorts);
        }
        _ => collect_term_sorts(t, false, sorts),
    }
}

fn collect_raw_fp_sorts(raw: &str, sorts: &mut FpSorts) {
    let s = raw.trim();
    if is_f64_const(s) {
        return;
    }
    if let Some((op, args)) = parse_fp_atom(s) {
        match op {
            "__f64_add" | "__f64_sub" | "__f64_mul" | "__f64_div" | "__f64_neg" => {
                for a in args {
                    collect_raw_fp_sorts(&a, sorts);
                }
            }
            "__f64_rem" => {
                sorts.uses_rem = true;
                for a in args {
                    collect_raw_fp_sorts(&a, sorts);
                }
            }
            "__f64_from_int" => {
                if let Some(arg) = args.first() {
                    let trimmed = arg.trim();
                    if is_simple_ident(trimmed) {
                        sorts.int_vars.insert(trimmed.to_string());
                    }
                }
            }
            _ => {}
        }
        return;
    }
    if is_simple_ident(s) {
        sorts.float_vars.insert(s.to_string());
    }
}

fn propagate_formula_eqs(f: &Formula, sorts: &mut FpSorts) {
    match f {
        Formula::Eq(a, b) | Formula::Ne(a, b) => {
            if term_is_float(a, sorts) {
                mark_term_float(b, sorts);
            } else if term_is_float(b, sorts) {
                mark_term_float(a, sorts);
            }
        }
        Formula::Not(a) => propagate_formula_eqs(a, sorts),
        Formula::And(vs) | Formula::Or(vs) => {
            for v in vs {
                propagate_formula_eqs(v, sorts);
            }
        }
        Formula::Implies(a, b) => {
            propagate_formula_eqs(a, sorts);
            propagate_formula_eqs(b, sorts);
        }
        _ => {}
    }
}

fn fmt_fp_formula(f: &Formula, sorts: &FpSorts) -> String {
    match f {
        Formula::Bool(b) => b.to_string(),
        Formula::Atom(a) => {
            if let Some((op, args)) = parse_fp_atom(a) {
                if args.len() == 2 {
                    match op {
                        "__f64_lt" => {
                            return format!(
                                "(fp.lt {} {})",
                                fmt_raw_fp_term(&args[0], sorts),
                                fmt_raw_fp_term(&args[1], sorts)
                            );
                        }
                        "__f64_eq" => {
                            return format!(
                                "(fp.eq {} {})",
                                fmt_raw_fp_term(&args[0], sorts),
                                fmt_raw_fp_term(&args[1], sorts)
                            );
                        }
                        _ => {}
                    }
                }
            }
            sanitize_sym(a)
        }
        Formula::Eq(a, b) => format!("(= {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Formula::Ne(a, b) => format!("(distinct {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Formula::Lt(a, b) => format!("(< {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Formula::Le(a, b) => format!("(<= {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Formula::Gt(a, b) => format!("(> {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Formula::Ge(a, b) => format!("(>= {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Formula::Not(a) => format!("(not {})", fmt_fp_formula(a, sorts)),
        Formula::And(vs) => {
            if vs.is_empty() {
                "true".into()
            } else {
                let s: Vec<String> = vs.iter().map(|x| fmt_fp_formula(x, sorts)).collect();
                format!("(and {})", s.join(" "))
            }
        }
        Formula::Or(vs) => {
            if vs.is_empty() {
                "false".into()
            } else {
                let s: Vec<String> = vs.iter().map(|x| fmt_fp_formula(x, sorts)).collect();
                format!("(or {})", s.join(" "))
            }
        }
        Formula::Implies(a, b) => {
            format!("(=> {} {})", fmt_fp_formula(a, sorts), fmt_fp_formula(b, sorts))
        }
        Formula::Forall { var, lo, hi, body } => format!(
            "(forall (({v} Int)) (=> (and (<= {lo} {v}) (< {v} {hi})) {body}))",
            v = sanitize_sym(var),
            lo = fmt_fp_term(lo, sorts),
            hi = fmt_fp_term(hi, sorts),
            body = fmt_fp_formula(body, sorts)
        ),
    }
}

fn fmt_fp_term(t: &Term, sorts: &FpSorts) -> String {
    match t {
        Term::Int(n) => {
            if *n < 0 {
                format!("(- {})", n.unsigned_abs())
            } else {
                n.to_string()
            }
        }
        Term::Var(v) => {
            if let Some(hex) = v.strip_prefix("__f64_c_") {
                if hex.len() == 16 && hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                    return format!("((_ to_fp 11 53) #x{})", hex);
                }
            }
            sanitize_sym(v)
        }
        Term::Add(a, b) => format!("(+ {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Term::Sub(a, b) => format!("(- {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Term::Mul(a, b) => format!("(* {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Term::Div(a, b) => format!("(__fang_tdiv {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Term::Mod(a, b) => format!("(__fang_trem {} {})", fmt_fp_term(a, sorts), fmt_fp_term(b, sorts)),
        Term::Neg(a) => format!("(- {})", fmt_fp_term(a, sorts)),
        Term::Ite(c, th, el) => format!(
            "(ite {} {} {})",
            fmt_fp_formula(c, sorts),
            fmt_fp_term(th, sorts),
            fmt_fp_term(el, sorts)
        ),
        Term::App(name, args) => match name.as_str() {
            "__f64_add" if args.len() == 2 => {
                format!("(fp.add RNE {} {})", fmt_fp_term(&args[0], sorts), fmt_fp_term(&args[1], sorts))
            }
            "__f64_sub" if args.len() == 2 => {
                format!("(fp.sub RNE {} {})", fmt_fp_term(&args[0], sorts), fmt_fp_term(&args[1], sorts))
            }
            "__f64_mul" if args.len() == 2 => {
                format!("(fp.mul RNE {} {})", fmt_fp_term(&args[0], sorts), fmt_fp_term(&args[1], sorts))
            }
            "__f64_div" if args.len() == 2 => {
                format!("(fp.div RNE {} {})", fmt_fp_term(&args[0], sorts), fmt_fp_term(&args[1], sorts))
            }
            "__f64_rem" if args.len() == 2 => {
                format!("(__f64_rem {} {})", fmt_fp_term(&args[0], sorts), fmt_fp_term(&args[1], sorts))
            }
            "__f64_neg" if args.len() == 1 => format!("(fp.neg {})", fmt_fp_term(&args[0], sorts)),
            "__f64_from_int" if args.len() == 1 => {
                format!("((_ to_fp 11 53) RNE (to_real {}))", fmt_fp_term(&args[0], sorts))
            }
            other if other.starts_with("__f64_to_") && args.len() == 1 => {
                format!("({} {})", sanitize_sym(other), fmt_fp_term(&args[0], sorts))
            }
            _ => sanitize_sym(&t.to_string()),
        },
        other => sanitize_sym(&other.to_string()),
    }
}

fn fmt_raw_fp_term(raw: &str, _sorts: &FpSorts) -> String {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("__f64_c_") {
        if hex.len() == 16 && hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return format!("((_ to_fp 11 53) #x{})", hex);
        }
    }
    if let Some((op, args)) = parse_fp_atom(s) {
        match op {
            "__f64_add" if args.len() == 2 => {
                return format!("(fp.add RNE {} {})", fmt_raw_fp_term(&args[0], _sorts), fmt_raw_fp_term(&args[1], _sorts));
            }
            "__f64_sub" if args.len() == 2 => {
                return format!("(fp.sub RNE {} {})", fmt_raw_fp_term(&args[0], _sorts), fmt_raw_fp_term(&args[1], _sorts));
            }
            "__f64_mul" if args.len() == 2 => {
                return format!("(fp.mul RNE {} {})", fmt_raw_fp_term(&args[0], _sorts), fmt_raw_fp_term(&args[1], _sorts));
            }
            "__f64_div" if args.len() == 2 => {
                return format!("(fp.div RNE {} {})", fmt_raw_fp_term(&args[0], _sorts), fmt_raw_fp_term(&args[1], _sorts));
            }
            "__f64_rem" if args.len() == 2 => {
                return format!("(__f64_rem {} {})", fmt_raw_fp_term(&args[0], _sorts), fmt_raw_fp_term(&args[1], _sorts));
            }
            "__f64_neg" if args.len() == 1 => {
                return format!("(fp.neg {})", fmt_raw_fp_term(&args[0], _sorts));
            }
            "__f64_from_int" if args.len() == 1 => {
                return format!("((_ to_fp 11 53) RNE (to_real {}))", fmt_raw_int_term(&args[0]));
            }
            _ => {}
        }
    }
    sanitize_sym(s)
}

fn fmt_raw_int_term(raw: &str) -> String {
    let s = raw.trim();
    if let Ok(n) = s.parse::<i128>() {
        if n < 0 {
            return format!("(- {})", n.unsigned_abs());
        }
        return n.to_string();
    }
    sanitize_sym(s)
}

fn parse_fp_atom(s: &str) -> Option<(&str, Vec<String>)> {
    let trimmed = s.trim();
    let lparen = trimmed.find('(')?;
    if !trimmed.ends_with(')') {
        return None;
    }
    let op = &trimmed[..lparen];
    if !op.starts_with("__f64_") || !op.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return None;
    }
    let inner = &trimmed[lparen + 1..trimmed.len() - 1];
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, b) in inner.bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
            }
            b',' if depth == 0 => {
                args.push(inner[start..idx].trim().to_string());
                start = idx + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    if !inner[start..].trim().is_empty() {
        args.push(inner[start..].trim().to_string());
    }
    Some((op, args))
}

fn is_simple_ident(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !s.as_bytes()[0].is_ascii_digit()
}
