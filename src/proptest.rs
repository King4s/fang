use std::collections::HashMap;

use crate::ast::{BinOp, CheckedProgram, Expr, ExprKind, Function, Type, UnOp};
use crate::interp::{eval_call, eval_requires, Value};
use crate::json::JsonValue;

const DEFAULT_CASES: usize = 200;
const DEFAULT_SEED: u64 = 0x9E37_79B9_7F4A_7C15;
const MAX_SHRINK_ROUNDS: usize = 64;

/// Result of running a single `#[prop_test]` function with automatic shrinking.
#[derive(Debug, Clone)]
pub struct PropTestResult {
    pub name: String,
    pub passed: bool,
    pub cases_run: usize,
    pub shrink_steps: usize,
    pub counterexample: Vec<(String, String)>,
    pub error: Option<String>,
}

impl PropTestResult {
    pub fn to_json(&self) -> JsonValue {
        let mut fields = vec![
            ("name", JsonValue::Str(self.name.clone())),
            ("status", JsonValue::Str(if self.passed { "passed" } else { "failed" }.into())),
            ("kind", JsonValue::Str("prop_test".into())),
            ("cases_run", JsonValue::Int(self.cases_run as i64)),
            ("shrink_steps", JsonValue::Int(self.shrink_steps as i64)),
        ];
        if let Some(err) = &self.error {
            fields.push(("error", JsonValue::Str(err.clone())));
        }
        if !self.counterexample.is_empty() {
            let ce: Vec<(&str, JsonValue)> = self
                .counterexample
                .iter()
                .map(|(k, v)| (k.as_str(), JsonValue::Str(v.clone())))
                .collect();
            fields.push(("counterexample", JsonValue::obj(ce)));
        }
        JsonValue::obj(fields)
    }

    pub fn format_summary(&self) -> String {
        if self.passed {
            format!("{} ({} cases)", self.name, self.cases_run)
        } else {
            let ce = self
                .counterexample
                .iter()
                .map(|(k, v)| format!("{} = {}", k, v))
                .collect::<Vec<_>>()
                .join(", ");
            let err = self.error.as_deref().unwrap_or("property failed");
            format!(
                "{}: {} after {} case(s) [shrunk {} step(s): {}]",
                self.name, err, self.cases_run, self.shrink_steps, ce
            )
        }
    }
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn gen_usize(&mut self, max_inclusive: usize) -> usize {
        if max_inclusive == 0 {
            0
        } else {
            (self.next_u64() % (max_inclusive as u64 + 1)) as usize
        }
    }

    fn gen_i128_range(&mut self, lo: i128, hi: i128) -> i128 {
        if lo >= hi {
            return lo;
        }
        let span = (hi as i128).saturating_sub(lo);
        if span == i128::MAX || span >= u64::MAX as i128 {
            return lo + (self.next_u64() as i128 % (span.min(u64::MAX as i128 - 1) + 1));
        }
        let offset = (self.next_u64() as u128) % ((span as u128) + 1);
        lo + (offset as i128)
    }
}

/// Run all `#[prop_test]` functions using deterministic defaults (200 cases per property).
pub fn run_prop_tests(checked: &CheckedProgram) -> Vec<PropTestResult> {
    run_prop_tests_with_config(checked, DEFAULT_CASES, DEFAULT_SEED)
}

/// Run all `#[prop_test]` functions with a custom case count and seed.
pub fn run_prop_tests_with_config(
    checked: &CheckedProgram,
    cases: usize,
    seed: u64,
) -> Vec<PropTestResult> {
    let mut results = Vec::new();
    for (idx, f) in checked
        .program
        .functions
        .iter()
        .filter(|f| f.attrs.prop_test)
        .enumerate()
    {
        let fn_seed = seed.wrapping_add((idx as u64).wrapping_mul(0xD6E8_FEB8_6659_FD93));
        results.push(run_single_prop_test(checked, f, cases, fn_seed));
    }
    results
}

fn run_single_prop_test(
    checked: &CheckedProgram,
    f: &Function,
    target_cases: usize,
    seed: u64,
) -> PropTestResult {
    let bounds = extract_param_bounds(&f.requires);
    let mut rng = Rng(seed);
    let max_attempts = target_cases.saturating_mul(25).max(50);
    let mut cases_run = 0usize;
    let mut attempts = 0usize;

    while cases_run < target_cases && attempts < max_attempts {
        let args: Vec<Value> = f
            .params
            .iter()
            .map(|p| gen_value(&p.ty, bounds.get(&p.name).copied().unwrap_or((None, None)), attempts, &mut rng))
            .collect();
        attempts += 1;

        match eval_requires(checked, &f.name, &args) {
            Ok(true) => {}
            Ok(false) => continue,
            Err(_) => continue,
        }

        cases_run += 1;
        if let Some(err) = check_case_failure(checked, &f.name, &args) {
            let (shrunk_args, steps, shrunk_err) =
                shrink_args(checked, f, &bounds, args, err);
            let ce = f
                .params
                .iter()
                .zip(shrunk_args.iter())
                .map(|(p, v)| (p.name.clone(), fmt_value(v)))
                .collect();
            return PropTestResult {
                name: f.name.clone(),
                passed: false,
                cases_run,
                shrink_steps: steps,
                counterexample: ce,
                error: Some(shrunk_err),
            };
        }
    }

    if cases_run == 0 {
        return PropTestResult {
            name: f.name.clone(),
            passed: false,
            cases_run: 0,
            shrink_steps: 0,
            counterexample: Vec::new(),
            error: Some("could not generate any inputs satisfying `requires`".into()),
        };
    }

    PropTestResult {
        name: f.name.clone(),
        passed: true,
        cases_run,
        shrink_steps: 0,
        counterexample: Vec::new(),
        error: None,
    }
}

fn check_case_failure(checked: &CheckedProgram, fn_name: &str, args: &[Value]) -> Option<String> {
    match eval_call(checked, fn_name, args.to_vec()) {
        Ok(Value::Unit) | Ok(Value::Bool(true)) => None,
        Ok(Value::Bool(false)) => Some("property returned false".into()),
        Ok(other) => Some(format!("unexpected property result {:?}", other)),
        Err(msg) => Some(msg),
    }
}

fn shrink_args(
    checked: &CheckedProgram,
    f: &Function,
    bounds: &HashMap<String, (Option<i128>, Option<i128>)>,
    mut best: Vec<Value>,
    mut best_err: String,
) -> (Vec<Value>, usize, String) {
    let mut steps = 0usize;
    for _ in 0..MAX_SHRINK_ROUNDS {
        let mut improved = false;
        for i in 0..best.len() {
            let ty = &f.params[i].ty;
            let b = bounds.get(&f.params[i].name).copied().unwrap_or((None, None));
            for cand in shrink_candidates(&best[i], ty, b) {
                let mut trial = best.clone();
                trial[i] = cand;
                if eval_requires(checked, &f.name, &trial) != Ok(true) {
                    continue;
                }
                if let Some(err) = check_case_failure(checked, &f.name, &trial) {
                    best = trial;
                    best_err = err;
                    steps += 1;
                    improved = true;
                    break;
                }
            }
            if improved {
                break;
            }
        }
        if !improved {
            break;
        }
    }
    (best, steps, best_err)
}

fn shrink_candidates(
    val: &Value,
    ty: &Type,
    bounds: (Option<i128>, Option<i128>),
) -> Vec<Value> {
    match (val, ty) {
        (Value::Int(n), _) if ty.is_int() => {
            let (tmin, tmax) = ty.int_bounds().unwrap_or((i64::MIN as i128, i64::MAX as i128));
            let lo = bounds.0.unwrap_or(tmin).max(tmin);
            let mut cands = Vec::new();
            for c in [0i128, lo, n.abs(), n / 2, n - n.signum()] {
                if c >= tmin && c <= tmax && is_simpler_int(c, *n) && !cands.contains(&c) {
                    cands.push(c);
                }
            }
            cands.into_iter().map(Value::Int).collect()
        }
        (Value::Float(x), Type::F64) => {
            let mut cands = Vec::new();
            for c in [0.0f64, 1.0, -1.0, x.trunc(), x / 2.0] {
                if c.is_finite() && is_simpler_f64(c, *x) {
                    cands.push(Value::Float(c));
                }
            }
            cands
        }
        (Value::Bool(true), Type::Bool) => vec![Value::Bool(false)],
        (Value::Array(elems), Type::Slice(inner)) => {
            let mut out = Vec::new();
            if !elems.is_empty() {
                for idx in 0..elems.len() {
                    let mut dropped = elems.clone();
                    dropped.remove(idx);
                    out.push(Value::Array(dropped));
                }
            }
            for idx in 0..elems.len() {
                for sc in shrink_candidates(&elems[idx], inner, (None, None)) {
                    let mut trial = elems.clone();
                    trial[idx] = sc;
                    out.push(Value::Array(trial));
                }
            }
            out
        }
        (Value::Array(elems), Type::Array(inner, _)) => {
            let mut out = Vec::new();
            for idx in 0..elems.len() {
                for sc in shrink_candidates(&elems[idx], inner, (None, None)) {
                    let mut trial = elems.clone();
                    trial[idx] = sc;
                    out.push(Value::Array(trial));
                }
            }
            out
        }
        _ => Vec::new(),
    }
}

fn is_simpler_int(cand: i128, orig: i128) -> bool {
    let ac = cand.unsigned_abs();
    let ao = orig.unsigned_abs();
    ac < ao || (ac == ao && cand >= 0 && orig < 0)
}

fn is_simpler_f64(cand: f64, orig: f64) -> bool {
    let ac = cand.abs();
    let ao = orig.abs();
    ac < ao || (ac == ao && cand >= 0.0 && orig < 0.0)
}

fn gen_value(
    ty: &Type,
    bounds: (Option<i128>, Option<i128>),
    attempt: usize,
    rng: &mut Rng,
) -> Value {
    match ty {
        Type::Bool => Value::Bool(if attempt == 0 { false } else if attempt == 1 { true } else { rng.gen_bool() }),
        Type::F64 => {
            let edges = [0.0, 1.0, -1.0, 0.5, -0.5, 2.0, 100.0, -100.0, 1e6, -1e6];
            if attempt < edges.len() {
                Value::Float(edges[attempt])
            } else {
                let raw = rng.gen_i128_range(-10_000, 10_000) as f64;
                Value::Float(if rng.gen_bool() { raw / 10.0 } else { raw })
            }
        }
        Type::Array(inner, n) => {
            let elems = (0..*n)
                .map(|j| gen_value(inner, (None, None), attempt.wrapping_add(j), rng))
                .collect();
            Value::Array(elems)
        }
        Type::Slice(inner) => {
            let len = if attempt == 0 { 0 } else if attempt == 1 { 1 } else { rng.gen_usize(6) };
            let elems = (0..len)
                .map(|j| gen_value(inner, (None, None), attempt.wrapping_add(j), rng))
                .collect();
            Value::Array(elems)
        }
        _ if ty.is_int() => {
            let (tmin, tmax) = ty.int_bounds().unwrap_or((i64::MIN as i128, i64::MAX as i128));
            let lo = bounds.0.unwrap_or(tmin).max(tmin);
            let hi = bounds.1.unwrap_or(tmax).min(tmax);
            if lo > hi {
                return Value::Int(tmin);
            }
            let edge_pool = [0i128, 1, -1, 2, lo, hi, lo.saturating_add(1), hi.saturating_sub(1)];
            if attempt < edge_pool.len() {
                let v = edge_pool[attempt];
                if v >= lo && v <= hi {
                    return Value::Int(v);
                }
            }
            // Bias most cases toward small numbers so bugs shrink fast and trigger frequently.
            if (rng.next_u64() % 4) != 0 {
                let s_lo = lo.max(-1000);
                let s_hi = hi.min(1000);
                if s_lo <= s_hi {
                    return Value::Int(rng.gen_i128_range(s_lo, s_hi));
                }
            }
            Value::Int(rng.gen_i128_range(lo, hi))
        }
        _ => Value::Unit,
    }
}

/// Deterministically sample up to `count` valid input vectors satisfying `f.requires`.
/// Returns an empty `Vec` if any parameter type is not supported by the generator.
pub(crate) fn sample_valid_inputs(
    checked: &CheckedProgram,
    f: &Function,
    count: usize,
) -> Vec<Vec<Value>> {
    let supported = f.params.iter().all(|p| {
        p.ty.is_int()
            || matches!(p.ty, Type::Bool | Type::F64)
            || matches!(&p.ty, Type::Slice(inner) | Type::Array(inner, _) if inner.is_int() || matches!(**inner, Type::Bool | Type::F64))
    });
    if !supported || count == 0 {
        return Vec::new();
    }
    let bounds = extract_param_bounds(&f.requires);
    let mut rng = Rng(DEFAULT_SEED ^ (f.name.len() as u64).wrapping_mul(0x9E37));
    let mut samples = Vec::new();
    let max_attempts = count.saturating_mul(12);
    let mut attempt = 0usize;
    while samples.len() < count && attempt < max_attempts {
        let args: Vec<Value> = f
            .params
            .iter()
            .map(|p| {
                let pb = bounds.get(&p.name).copied().unwrap_or((None, None));
                gen_value(&p.ty, pb, attempt, &mut rng)
            })
            .collect();
        attempt += 1;
        if let Ok(true) = eval_requires(checked, &f.name, &args) {
            samples.push(args);
        }
    }
    samples
}

pub(crate) fn fmt_value(v: &Value) -> String {
    match v {
        Value::Int(n) => n.to_string(),
        Value::Float(x) => format!("{}", x),
        Value::Bool(b) => b.to_string(),
        Value::Str(s) => format!("\"{}\"", s),
        Value::Unit => "()".into(),
        Value::Array(es) => {
            let inner = es.iter().map(fmt_value).collect::<Vec<_>>().join(", ");
            format!("[{}]", inner)
        }
        other => format!("{:?}", other),
    }
}

fn extract_param_bounds(reqs: &[Expr]) -> HashMap<String, (Option<i128>, Option<i128>)> {
    let mut out = HashMap::new();
    for r in reqs {
        collect_bounds(r, &mut out);
    }
    out
}

fn collect_bounds(expr: &Expr, out: &mut HashMap<String, (Option<i128>, Option<i128>)>) {
    let ExprKind::Binary(op, lhs, rhs) = &expr.kind else {
        return;
    };
    if *op == BinOp::And {
        collect_bounds(lhs, out);
        collect_bounds(rhs, out);
        return;
    }
    let Some((var, bound_op, c)) = (match (&lhs.kind, extract_int_const(rhs)) {
        (ExprKind::Var(v), Some(c)) => Some((v.as_str(), *op, c)),
        _ => match (extract_int_const(lhs), &rhs.kind) {
            (Some(c), ExprKind::Var(v)) => flip_cmp(*op).map(|fop| (v.as_str(), fop, c)),
            _ => None,
        },
    }) else {
        return;
    };
    let entry = out.entry(var.to_string()).or_insert((None, None));
    match bound_op {
        BinOp::Ge => entry.0 = Some(entry.0.map_or(c, |p| p.max(c))),
        BinOp::Gt => {
            let c1 = c.saturating_add(1);
            entry.0 = Some(entry.0.map_or(c1, |p| p.max(c1)));
        }
        BinOp::Le => entry.1 = Some(entry.1.map_or(c, |p| p.min(c))),
        BinOp::Lt => {
            let c1 = c.saturating_sub(1);
            entry.1 = Some(entry.1.map_or(c1, |p| p.min(c1)));
        }
        BinOp::Eq => {
            entry.0 = Some(c);
            entry.1 = Some(c);
        }
        _ => {}
    }
}

fn extract_int_const(expr: &Expr) -> Option<i128> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(*n),
        ExprKind::Unary(UnOp::Neg, inner) => extract_int_const(inner).map(|n| -n),
        _ => None,
    }
}

fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        BinOp::Eq => Some(BinOp::Eq),
        _ => None,
    }
}
