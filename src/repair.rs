use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    BinOp, CheckedProgram, Diagnostic, Expr, ExprKind, Function, Type, UnOp,
};
use crate::formula::{VcKind, VerificationCondition};
use crate::json::{diags_to_json, JsonValue};
use crate::prover::SolverMode;
use crate::repair_syn::{
    find_expr_by_span_in_block, find_fn_body_brace_offset, formula_to_fang_expr, isqrt_u128,
    repair_missing_decreases, repair_missing_loop_invariants,
};
use crate::{check_source, verify_program};

#[derive(Debug, Clone)]
pub struct RepairPatch {
    pub function: String,
    pub added_requires: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct RepairResult {
    pub repaired: bool,
    pub already_verified: bool,
    pub patched_source: String,
    pub patches: Vec<RepairPatch>,
    pub before_failed: usize,
    pub before_unknown: usize,
    pub after_proved: usize,
    pub after_failed: usize,
    pub after_unknown: usize,
    pub diagnostics: Vec<Diagnostic>,
}

/// Automatically synthesize minimal `requires { ... }` preconditions and missing loop
/// `decreases { ... }` measures (iteratively up to 3 rounds), splice them in, and re-verify.
pub fn repair_source(source: &str, solver: SolverMode) -> RepairResult {
    let mut cur_src = source.to_string();
    let mut all_patches: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    let initial_checked = match check_source(&cur_src) {
        Ok(c) => c,
        Err(diags) => {
            if !diags.is_empty() && diags.iter().all(|d| d.code == "E0210") {
                if let Some((patched, dec_patches)) = repair_missing_decreases(&cur_src) {
                    cur_src = patched;
                    for (fname, clause) in dec_patches {
                        all_patches.entry(fname).or_default().insert(clause);
                    }
                    match check_source(&cur_src) {
                        Ok(c) => c,
                        Err(d2) => return fail_diags(cur_src, d2, all_patches),
                    }
                } else {
                    return fail_diags(cur_src, diags, all_patches);
                }
            } else {
                return fail_diags(cur_src, diags, all_patches);
            }
        }
    };

    let initial_report = verify_program(&initial_checked, solver);
    if initial_report.is_ok() && all_patches.is_empty() {
        return RepairResult {
            repaired: true,
            already_verified: true,
            patched_source: cur_src,
            patches: Vec::new(),
            before_failed: 0,
            before_unknown: 0,
            after_proved: initial_report.proved,
            after_failed: 0,
            after_unknown: 0,
            diagnostics: Vec::new(),
        };
    }

    let mut cur_checked = initial_checked;
    let mut cur_report = initial_report.clone();

    for _round in 0..3 {
        if cur_report.is_ok() {
            break;
        }
        // Try synthesizing missing loop-counter invariants on failing `while` loops first.
        if let Some((patched, inv_patches)) =
            repair_missing_loop_invariants(&cur_src, &cur_checked, &cur_report)
        {
            if let Ok(next_checked) = check_source(&patched) {
                let next_report = verify_program(&next_checked, solver);
                let before_bad = cur_report.failed + cur_report.unknown;
                let after_bad = next_report.failed + next_report.unknown;
                if next_report.is_ok() || after_bad < before_bad {
                    cur_src = patched;
                    cur_checked = next_checked;
                    cur_report = next_report;
                    for (fname, clause) in inv_patches {
                        all_patches.entry(fname).or_default().insert(clause);
                    }
                    continue;
                }
            }
        }
        let mut per_fn: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for failure in &cur_report.failures {
            let vc = &failure.vc;
            let Some(func) = cur_checked.fn_map.get(&vc.function) else {
                continue;
            };
            let params: BTreeMap<&str, &Type> = func
                .params
                .iter()
                .map(|p| (p.name.as_str(), &p.ty))
                .collect();
            let reqs = synthesize_for_vc(&cur_checked, func, &params, vc);
            if !reqs.is_empty() {
                let entry = per_fn.entry(func.name.clone()).or_default();
                let seen = all_patches.get(&func.name);
                for r in reqs {
                    if !seen.is_some_and(|s| s.contains(&r)) {
                        entry.insert(r);
                    }
                }
            }
        }
        per_fn.retain(|_, v| !v.is_empty());
        if per_fn.is_empty() {
            break;
        }

        let mut edits: Vec<(usize, String)> = Vec::new();
        for (fname, clauses) in &per_fn {
            let Some(func) = cur_checked.fn_map.get(fname) else {
                continue;
            };
            let Some(insert_at) = find_fn_body_brace_offset(&cur_src, func.span) else {
                continue;
            };
            let list: Vec<String> = clauses.iter().cloned().collect();
            edits.push((insert_at, format!("requires {{ {} }}\n", list.join(" && "))));
            let acc = all_patches.entry(fname.clone()).or_default();
            for c in list {
                acc.insert(c);
            }
        }
        if edits.is_empty() {
            break;
        }
        edits.sort_by_key(|a| std::cmp::Reverse(a.0));
        for (offset, text) in edits {
            cur_src.insert_str(offset, &text);
        }

        match check_source(&cur_src) {
            Ok(c) => {
                cur_report = verify_program(&c, solver);
                cur_checked = c;
            }
            Err(diags) => {
                let patches = collect_patches(all_patches);
                return RepairResult {
                    repaired: false,
                    already_verified: false,
                    patched_source: cur_src,
                    patches,
                    before_failed: initial_report.failed,
                    before_unknown: initial_report.unknown,
                    after_proved: 0,
                    after_failed: initial_report.failed,
                    after_unknown: initial_report.unknown,
                    diagnostics: diags,
                };
            }
        }
    }

    RepairResult {
        repaired: cur_report.is_ok(),
        already_verified: false,
        patched_source: cur_src,
        patches: collect_patches(all_patches),
        before_failed: initial_report.failed,
        before_unknown: initial_report.unknown,
        after_proved: cur_report.proved,
        after_failed: cur_report.failed,
        after_unknown: cur_report.unknown,
        diagnostics: Vec::new(),
    }
}

fn collect_patches(map: BTreeMap<String, BTreeSet<String>>) -> Vec<RepairPatch> {
    map.into_iter()
        .map(|(function, s)| RepairPatch {
            function,
            added_requires: s.into_iter().collect(),
        })
        .collect()
}

fn fail_diags(
    patched_source: String,
    diagnostics: Vec<Diagnostic>,
    all_patches: BTreeMap<String, BTreeSet<String>>,
) -> RepairResult {
    RepairResult {
        repaired: false,
        already_verified: false,
        patched_source,
        patches: collect_patches(all_patches),
        before_failed: 0,
        before_unknown: 0,
        after_proved: 0,
        after_failed: 0,
        after_unknown: 0,
        diagnostics,
    }
}

pub fn repair_result_to_json(source: &str, res: &RepairResult) -> JsonValue {
    let files = vec![("<source>".to_string(), source.to_string())];
    let patches = res
        .patches
        .iter()
        .map(|p| {
            JsonValue::obj(vec![
                ("function", JsonValue::Str(p.function.clone())),
                (
                    "added_requires",
                    JsonValue::Array(p.added_requires.iter().cloned().map(JsonValue::Str).collect()),
                ),
            ])
        })
        .collect();
    JsonValue::obj(vec![
        ("repaired", JsonValue::Bool(res.repaired)),
        ("already_verified", JsonValue::Bool(res.already_verified)),
        ("before_failed", JsonValue::Int(res.before_failed as i64)),
        ("before_unknown", JsonValue::Int(res.before_unknown as i64)),
        ("after_proved", JsonValue::Int(res.after_proved as i64)),
        ("after_failed", JsonValue::Int(res.after_failed as i64)),
        ("after_unknown", JsonValue::Int(res.after_unknown as i64)),
        ("patches", JsonValue::Array(patches)),
        ("patched_source", JsonValue::Str(res.patched_source.clone())),
        ("diagnostics", diags_to_json(&files, &res.diagnostics)),
    ])
}

fn synthesize_for_vc(
    checked: &CheckedProgram,
    func: &Function,
    params: &BTreeMap<&str, &Type>,
    vc: &VerificationCondition,
) -> Vec<String> {
    let want_sqrt = vc.kind == VcKind::Assertion && vc.description.contains("sqrt_f64");
    let pred = |e: &Expr| match vc.kind {
        VcKind::DivByZero => matches!(e.kind, ExprKind::Binary(BinOp::Div | BinOp::Mod, _, _)),
        VcKind::BoundsCheck => matches!(e.kind, ExprKind::Index { .. }),
        VcKind::ShiftBounds => matches!(e.kind, ExprKind::Binary(BinOp::Shl | BinOp::Shr, _, _)),
        VcKind::Overflow => {
            matches!(
                e.kind,
                ExprKind::Binary(_, _, _) | ExprKind::Unary(UnOp::Neg, _) | ExprKind::Cast { .. }
            )
        }
        VcKind::Assertion if want_sqrt => {
            matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "sqrt_f64")
        }
        _ => true,
    };
    let Some(expr) = find_expr_by_span_in_block(&func.body, vc.span, &pred) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    match vc.kind {
        VcKind::DivByZero => {
            if let ExprKind::Binary(BinOp::Div | BinOp::Mod, lhs, rhs) = &expr.kind {
                if let ExprKind::Var(d) = &rhs.kind {
                    if let Some(ty) = params.get(d.as_str()) {
                        if ty.is_float() {
                            out.push(format!("{} != 0.0", d));
                        } else {
                            out.push(format!("{} != 0", d));
                            if ty.is_signed() {
                                out.push(format!("{} != -1", d));
                                if let ExprKind::Var(l) = &lhs.kind {
                                    if let Some(lty) = params.get(l.as_str()) {
                                        if let Some((lo, _)) = lty.int_bounds() {
                                            out.push(format!("{} > {}", l, lo + 1));
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if let Some(s) = formula_to_fang_expr(&vc.goal, params) {
                    out.push(s);
                }
            }
        }
        VcKind::BoundsCheck => {
            if let ExprKind::Index { base, index } = &expr.kind {
                if let ExprKind::Var(arr) = &base.kind {
                    if params.contains_key(arr.as_str()) {
                        match &index.kind {
                            ExprKind::Var(idx) => {
                                if let Some(ity) = params.get(idx.as_str()) {
                                    if ity.is_signed() {
                                        out.push(format!("{} >= 0", idx));
                                    }
                                    out.push(format!("{} < {}.len()", idx, arr));
                                }
                            }
                            ExprKind::IntLit(k) if *k >= 0 => {
                                out.push(format!("{}.len() > {}", arr, k));
                            }
                            _ => {
                                if let Some(s) = formula_to_fang_expr(&vc.goal, params) {
                                    out.push(s);
                                }
                            }
                        }
                    }
                }
            }
        }
        VcKind::ShiftBounds => {
            if let ExprKind::Binary(BinOp::Shl | BinOp::Shr, lhs, rhs) = &expr.kind {
                if let ExprKind::Var(sh) = &rhs.kind {
                    if let Some(sty) = params.get(sh.as_str()) {
                        let width = checked.expr_type(lhs).bit_width().unwrap_or(64);
                        if sty.is_signed() {
                            out.push(format!("{} >= 0", sh));
                        }
                        out.push(format!("{} < {}", sh, width));
                    }
                }
            }
        }
        VcKind::Overflow => match &expr.kind {
            ExprKind::Unary(UnOp::Neg, inner) => {
                if let ExprKind::Var(v) = &inner.kind {
                    if let Some(ty) = params.get(v.as_str()) {
                        if let Some((lo, _)) = ty.int_bounds() {
                            if ty.is_signed() {
                                out.push(format!("{} > {}", v, lo + 1));
                            }
                        }
                    }
                }
            }
            ExprKind::Binary(BinOp::Div | BinOp::Mod, lhs, rhs)
                if vc.description.contains("/-1") =>
            {
                if let ExprKind::Var(a) = &lhs.kind {
                    if let Some(lty) = params.get(a.as_str()) {
                        if let Some((lo, _)) = lty.int_bounds() {
                            if lty.is_signed() {
                                out.push(format!("{} > {}", a, lo + 1));
                            }
                        }
                    }
                }
                if let ExprKind::Var(b) = &rhs.kind {
                    if let Some(rty) = params.get(b.as_str()) {
                        if rty.is_signed() {
                            out.push(format!("{} != -1", b));
                        }
                    }
                }
            }
            ExprKind::Binary(op, lhs, rhs) => {
                let ty = checked.expr_type(expr);
                let Some((lo, hi)) = ty.int_bounds() else {
                    return out;
                };
                match (&lhs.kind, &rhs.kind) {
                    (ExprKind::Var(a), ExprKind::IntLit(k)) if params.contains_key(a.as_str()) => {
                        push_const_overflow_guard(&mut out, *op, a, *k, ty, lo, hi);
                    }
                    (ExprKind::IntLit(k), ExprKind::Var(b))
                        if params.contains_key(b.as_str())
                            && matches!(op, BinOp::Add | BinOp::Mul | BinOp::Sub) =>
                    {
                        if *op == BinOp::Sub {
                            if ty.is_unsigned() && *k >= 0 {
                                out.push(format!("{} <= {}", b, k));
                            } else if ty.is_signed() {
                                if let Some(l) = k.checked_sub(hi) {
                                    out.push(format!("{} >= {}", b, l.max(lo + 1)));
                                }
                                if let Some(u) = k.checked_sub(lo) {
                                    out.push(format!("{} <= {}", b, u.min(hi)));
                                }
                            }
                        } else {
                            push_const_overflow_guard(&mut out, *op, b, *k, ty, lo, hi);
                        }
                    }
                    (ExprKind::Var(a), ExprKind::Var(b))
                        if params.contains_key(a.as_str()) && params.contains_key(b.as_str()) =>
                    {
                        push_pair_overflow_guard(&mut out, *op, a, b, ty, hi);
                    }
                    _ => {}
                }
            }
            ExprKind::Cast { expr: inner, ty: target } => {
                if let ExprKind::Var(v) = &inner.kind {
                    if let (Some(src_ty), Some((tlo, thi))) =
                        (params.get(v.as_str()), target.int_bounds())
                    {
                        if let Some((slo, shi)) = src_ty.int_bounds() {
                            if tlo > slo {
                                out.push(format!("{} >= {}", v, tlo));
                            }
                            if thi < shi {
                                out.push(format!("{} <= {}", v, thi));
                            }
                        }
                    }
                }
            }
            _ => {}
        },
        VcKind::Precondition => {
            if let Some(s) = formula_to_fang_expr(&vc.goal, params) {
                out.push(s);
            }
        }
        VcKind::Assertion if vc.description.contains("sqrt_f64") => {
            if let ExprKind::Call { callee, args } = &expr.kind {
                if callee == "sqrt_f64" {
                    if let Some(ExprKind::Var(x)) = args.first().map(|a| &a.kind) {
                        if params.contains_key(x.as_str()) {
                            out.push(format!("{} >= 0.0", x));
                        }
                    }
                }
            }
        }
        _ => {}
    }
    out
}

fn push_const_overflow_guard(
    out: &mut Vec<String>,
    op: BinOp,
    var: &str,
    k: i128,
    ty: &Type,
    lo: i128,
    hi: i128,
) {
    match op {
        BinOp::Add if k > 0 => out.push(format!("{} <= {}", var, hi - k)),
        BinOp::Add if k < 0 => out.push(format!("{} >= {}", var, lo.saturating_sub(k).max(lo + 1))),
        BinOp::Sub if k > 0 => out.push(format!("{} >= {}", var, lo + k)),
        BinOp::Sub if k < 0 => out.push(format!("{} <= {}", var, hi.saturating_add(k))),
        BinOp::Mul if k > 1 => {
            out.push(format!("{} <= {}", var, hi / k));
            if ty.is_signed() {
                out.push(format!("{} >= {}", var, (lo / k).max(lo + 1)));
            }
        }
        BinOp::Div if k == -1 && ty.is_signed() => {
            out.push(format!("{} > {}", var, lo + 1));
        }
        _ => {}
    }
}

fn push_pair_overflow_guard(
    out: &mut Vec<String>,
    op: BinOp,
    a: &str,
    b: &str,
    ty: &Type,
    hi: i128,
) {
    let half = hi / 2;
    match op {
        BinOp::Add => {
            if ty.is_signed() {
                out.push(format!("{} >= {} && {} <= {}", a, -half, a, half));
                out.push(format!("{} >= {} && {} <= {}", b, -half, b, half));
            } else {
                out.push(format!("{} <= {} - {}", a, hi, b));
            }
        }
        BinOp::Sub => {
            if ty.is_unsigned() {
                out.push(format!("{} >= {}", a, b));
            } else {
                out.push(format!("{} >= {} && {} <= {}", a, -half, a, half));
                out.push(format!("{} >= {} && {} <= {}", b, -half, b, half));
            }
        }
        BinOp::Mul => {
            let lim = isqrt_u128(hi as u128) as i128;
            if ty.is_signed() {
                out.push(format!("{} >= {} && {} <= {}", a, -lim, a, lim));
                out.push(format!("{} >= {} && {} <= {}", b, -lim, b, lim));
            } else {
                out.push(format!("{} <= {}", a, lim));
                out.push(format!("{} <= {}", b, lim));
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repairs_u8_div_bounds_and_sqrt() {
        let src = r#"
pub fn add_one(x: u8) -> u8 { x + 1 }
pub fn safe_div(a: i64, b: i64) -> i64 { a / b }
pub fn at(buf: &[i64], k: usize) -> i64 { buf[k] }
pub fn root(x: f64) -> f64 { sqrt_f64(x) }
"#;
        let res = repair_source(src, SolverMode::Builtin);
        assert!(res.repaired, "failed repair: {:?}", res.patched_source);
        assert_eq!(res.patches.len(), 4);
        assert_eq!(res.after_failed, 0);
        assert_eq!(res.after_unknown, 0);
    }
}
