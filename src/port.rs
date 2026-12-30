use std::fs;

use crate::ast::Type;
use crate::audit::audit_program;
use crate::audit_extra::scan_trojan_source;
use crate::interp::{eval_call, eval_requires, Value};
use crate::json::{parse_json, JsonValue};
use crate::prover::SolverMode;
use crate::{check_source, verify_program};

/// A single recorded input/output test case for `fang port` and `fang llm-eval`.
#[derive(Debug, Clone, PartialEq)]
pub struct PortCase {
    pub args: Vec<Value>,
    pub expected: Value,
}

#[derive(Debug, Clone)]
pub struct CaseFailure {
    pub index: usize,
    pub reason: String,
}

#[derive(Debug, Clone)]
pub struct PortCheckReport {
    pub fn_name: String,
    pub passed: bool,
    pub verified: bool,
    pub proved_vcs: usize,
    pub total_vcs: usize,
    pub cases_total: usize,
    pub cases_passed: usize,
    pub min_cases: usize,
    pub compile_errors: Vec<String>,
    pub cheat_reasons: Vec<String>,
    pub case_failures: Vec<CaseFailure>,
}

impl PortCheckReport {
    pub fn replay_passed(&self) -> bool {
        self.cases_total >= self.min_cases && self.case_failures.is_empty()
    }

    pub fn to_json(&self) -> JsonValue {
        let strs = |v: &[String]| JsonValue::Array(v.iter().map(|s| JsonValue::Str(s.clone())).collect());
        let fails = JsonValue::Array(self.case_failures.iter().map(|f| {
            JsonValue::obj(vec![("case", JsonValue::Int(f.index as i64)), ("reason", JsonValue::Str(f.reason.clone()))])
        }).collect());
        let replay_ok = self.replay_passed();
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(self.passed)),
            ("status", JsonValue::Str(if self.passed { "pass" } else { "fail" }.into())),
            ("function", JsonValue::Str(self.fn_name.clone())),
            ("verified", JsonValue::Bool(self.verified)),
            ("proof_passed", JsonValue::Bool(self.verified)),
            ("replay_passed", JsonValue::Bool(replay_ok)),
            ("proved_vcs", JsonValue::Int(self.proved_vcs as i64)),
            ("total_vcs", JsonValue::Int(self.total_vcs as i64)),
            ("cases_total", JsonValue::Int(self.cases_total as i64)),
            ("cases_passed", JsonValue::Int(self.cases_passed as i64)),
            ("min_cases", JsonValue::Int(self.min_cases as i64)),
            ("compile_errors", strs(&self.compile_errors)),
            ("cheat_reasons", strs(&self.cheat_reasons)),
            ("case_failures", fails),
        ])
    }

    pub fn format_text(&self) -> String {
        let proof_lbl = if self.verified { "PASS" } else { "FAIL" };
        let replay_lbl = if self.replay_passed() { "PASS" } else { "FAIL" };
        let mut s = format!(
            "Fang Port Gate [{}]: fn '{}' (proof={} {}/{} VCs, replay={} {}/{} cases, min={})\n",
            if self.passed { "PASS" } else { "FAIL" },
            self.fn_name,
            proof_lbl,
            self.proved_vcs,
            self.total_vcs,
            replay_lbl,
            self.cases_passed,
            self.cases_total,
            self.min_cases
        );
        for e in &self.compile_errors { s.push_str(&format!("  [COMPILE] {}\n", e)); }
        for c in &self.cheat_reasons { s.push_str(&format!("  [CHEAT  ] {}\n", c)); }
        for f in &self.case_failures { s.push_str(&format!("  [CASE #{:<2}] {}\n", f.index, f.reason)); }
        s
    }
}

#[derive(Debug, Clone)]
pub struct MinedContract {
    pub fn_name: String,
    pub cases_count: usize,
    pub arity: usize,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub snippet: String,
}

impl MinedContract {
    pub fn to_json(&self) -> JsonValue {
        let strs = |v: &[String]| JsonValue::Array(v.iter().map(|s| JsonValue::Str(s.clone())).collect());
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(true)),
            ("function", JsonValue::Str(self.fn_name.clone())),
            ("cases_count", JsonValue::Int(self.cases_count as i64)),
            ("arity", JsonValue::Int(self.arity as i64)),
            ("requires", strs(&self.requires)),
            ("ensures", strs(&self.ensures)),
            ("snippet", JsonValue::Str(self.snippet.clone())),
        ])
    }

    pub fn format_text(&self) -> String {
        let mut s = format!("Mined Contract for '{}' ({} cases, {} args):\n{}", self.fn_name, self.cases_count, self.arity, self.snippet);
        if !s.ends_with('\n') { s.push('\n'); }
        s
    }
}

#[derive(Debug, Clone)]
pub struct SelftestOutcome {
    pub name: String,
    pub expected_pass: bool,
    pub actual_pass: bool,
    pub detail: String,
}

#[derive(Debug, Clone)]
pub struct PortSelftestReport {
    pub passed: usize,
    pub total: usize,
    pub all_matched: bool,
    pub outcomes: Vec<SelftestOutcome>,
}

impl PortSelftestReport {
    pub fn to_json(&self) -> JsonValue {
        let items = JsonValue::Array(self.outcomes.iter().map(|o| {
            JsonValue::obj(vec![
                ("name", JsonValue::Str(o.name.clone())),
                ("expected_pass", JsonValue::Bool(o.expected_pass)),
                ("actual_pass", JsonValue::Bool(o.actual_pass)),
                ("matched", JsonValue::Bool(o.expected_pass == o.actual_pass)),
                ("detail", JsonValue::Str(o.detail.clone())),
            ])
        }).collect());
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(self.all_matched)),
            ("passed", JsonValue::Int(self.passed as i64)),
            ("total", JsonValue::Int(self.total as i64)),
            ("scenarios", items),
        ])
    }

    pub fn format_text(&self) -> String {
        let mut s = format!("Fang Port Selftest: {}/{} scenarios matched expected anti-cheat outcome\n", self.passed, self.total);
        for o in &self.outcomes {
            let ok = if o.expected_pass == o.actual_pass { "OK" } else { "MISMATCH" };
            let exp = if o.expected_pass { "PASS" } else { "FAIL" };
            let act = if o.actual_pass { "PASS" } else { "FAIL" };
            s.push_str(&format!("  [{:<8}] {:<26} expected={} actual={} ({})\n", ok, o.name, exp, act, o.detail));
        }
        s
    }
}

pub fn json_to_value(j: &JsonValue) -> Result<Value, String> {
    match j {
        JsonValue::Int(n) => Ok(Value::Int(*n as i128)),
        JsonValue::Float(f) => Ok(Value::Float(*f)),
        JsonValue::Bool(b) => Ok(Value::Bool(*b)),
        JsonValue::Str(s) => Ok(Value::Str(s.clone())),
        JsonValue::Null => Ok(Value::Unit),
        JsonValue::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items { out.push(json_to_value(item)?); }
            Ok(Value::Array(out))
        }
        JsonValue::Object(_) => Err("object values are not supported in port JSONL cases".into()),
    }
}

fn validate_value_for_type(val: &Value, ty: &Type) -> Result<(), String> {
    let check_range = |v: &Value, lo: i128, hi: i128, label: &str| match v {
        Value::Int(n) if *n >= lo && *n <= hi => Ok(()),
        Value::Int(n) => Err(format!("integer {} out of range for {}", n, label)),
        other => Err(format!("expected {} integer, got {}", label, format_val(other))),
    };
    match ty {
        Type::U8 => check_range(val, 0, u8::MAX as i128, "u8"),
        Type::U16 => check_range(val, 0, u16::MAX as i128, "u16"),
        Type::U32 => check_range(val, 0, u32::MAX as i128, "u32"),
        Type::U64 | Type::Usize => check_range(val, 0, u64::MAX as i128, "u64/usize"),
        Type::I16 => check_range(val, i16::MIN as i128, i16::MAX as i128, "i16"),
        Type::I32 => check_range(val, i32::MIN as i128, i32::MAX as i128, "i32"),
        Type::I64 => check_range(val, i64::MIN as i128, i64::MAX as i128, "i64"),
        Type::F64 => match val { Value::Float(f) if f.is_finite() => Ok(()), Value::Int(_) => Ok(()), other => Err(format!("expected finite f64, got {}", format_val(other))) },
        Type::Bool => matches!(val, Value::Bool(_)).then_some(()).ok_or_else(|| format!("expected bool, got {}", format_val(val))),
        Type::Str | Type::String => matches!(val, Value::Str(_)).then_some(()).ok_or_else(|| format!("expected str, got {}", format_val(val))),
        Type::Unit => matches!(val, Value::Unit).then_some(()).ok_or_else(|| format!("expected unit, got {}", format_val(val))),
        Type::Slice(inner) | Type::MutSlice(inner) | Type::Vec(inner) => match val {
            Value::Array(items) => items.iter().try_for_each(|it| validate_value_for_type(it, inner)),
            other => Err(format!("expected array, got {}", format_val(other))),
        },
        Type::Array(inner, n) => match val {
            Value::Array(items) if items.len() == *n => items.iter().try_for_each(|it| validate_value_for_type(it, inner)),
            Value::Array(items) => Err(format!("expected array of length {}, got {}", n, items.len())),
            other => Err(format!("expected array, got {}", format_val(other))),
        },
        _ => Ok(()),
    }
}

pub fn parse_cases_jsonl(input: &str) -> Result<Vec<PortCase>, String> {
    let mut cases = Vec::new();
    for (idx, raw) in input.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let val = parse_json(line).map_err(|e| format!("line {}: invalid JSON: {}", idx + 1, e))?;
        let args_json = match val.get("args") {
            Some(JsonValue::Array(arr)) => arr,
            _ => return Err(format!("line {}: expected array field 'args'", idx + 1)),
        };
        let expected_json = val
            .get("expected")
            .ok_or_else(|| format!("line {}: missing field 'expected'", idx + 1))?;
        let mut args = Vec::with_capacity(args_json.len());
        for a in args_json {
            args.push(json_to_value(a).map_err(|e| format!("line {}: args: {}", idx + 1, e))?);
        }
        let expected = json_to_value(expected_json)
            .map_err(|e| format!("line {}: expected: {}", idx + 1, e))?;
        cases.push(PortCase { args, expected });
    }
    Ok(cases)
}

pub fn format_val(v: &Value) -> String {
    match v {
        Value::Int(n) => n.to_string(),
        Value::Float(f) => f.to_string(),
        Value::Bool(b) => b.to_string(),
        Value::Str(s) => format!("{:?}", s),
        Value::Unit => "()".into(),
        Value::Array(items) => {
            let inner: Vec<String> = items.iter().map(format_val).collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Struct(_) => "<struct>".into(),
        Value::Enum { enum_name, variant, payload } => match payload {
            Some(p) => format!("{}::{}({})", enum_name, variant, format_val(p)),
            None => format!("{}::{}", enum_name, variant),
        },
    }
}

/// Strictly verify a Fang port candidate against anti-cheat rules, SMT verification, and JSONL traces.
pub fn port_check_source(
    source: &str,
    filename: &str,
    fn_name: &str,
    cases: &[PortCase],
    min_cases: usize,
    solver: SolverMode,
) -> PortCheckReport {
    let mut rep = PortCheckReport {
        fn_name: fn_name.to_string(),
        passed: false,
        verified: false,
        proved_vcs: 0,
        total_vcs: 0,
        cases_total: cases.len(),
        cases_passed: 0,
        min_cases,
        compile_errors: Vec::new(),
        cheat_reasons: Vec::new(),
        case_failures: Vec::new(),
    };

    for tr in scan_trojan_source(&[(filename.to_string(), source.to_string())]) {
        rep.cheat_reasons.push(format!(
            "trojan source at {}:{}:{}: {} (U+{:04X})",
            tr.file, tr.line, tr.col, tr.description, tr.codepoint
        ));
    }

    let checked = match check_source(source) {
        Ok(c) => c,
        Err(diags) => { for d in diags { rep.compile_errors.push(format!("{}: {}", d.code, d.message)); } return rep; }
    };
    let Some(target_fn) = checked.fn_map.get(fn_name) else { rep.compile_errors.push(format!("function '{}' not found", fn_name)); return rep; };
    let audit = audit_program(&checked, solver);
    if !audit.trusted_fns.is_empty() { rep.cheat_reasons.push(format!("#[trusted] escape hatch: {}", audit.trusted_fns.join(", "))); }
    if !audit.unproved_fns.is_empty() { rep.cheat_reasons.push(format!("#[unproved] escape hatch: {}", audit.unproved_fns.join(", "))); }
    if !audit.assume_sites.is_empty() {
        let sites: Vec<String> = audit.assume_sites.iter().map(|a| format!("{}:{}:{}", a.function, a.line, a.col)).collect();
        rep.cheat_reasons.push(format!("assume escape hatch: {}", sites.join(", ")));
    }
    if !audit.vacuous_requires.is_empty() { rep.cheat_reasons.push(format!("vacuous requires: {}", audit.vacuous_requires.join(", "))); }
    if !audit.trivial_ensures.is_empty() { rep.cheat_reasons.push(format!("trivial ensures: {}", audit.trivial_ensures.join(", "))); }
    if target_fn.ensures.is_empty() { rep.cheat_reasons.push(format!("target function '{}' is missing ensures contract", fn_name)); }
    if !target_fn.attrs.total { rep.cheat_reasons.push(format!("target function '{}' must be #[total]", fn_name)); }
    let vrep = verify_program(&checked, solver);
    rep.proved_vcs = vrep.proved; rep.total_vcs = vrep.total_vcs; rep.verified = vrep.is_ok();
    if cases.len() < min_cases { rep.cheat_reasons.push(format!("insufficient test cases: got {}, require at least {}", cases.len(), min_cases)); }

    for (idx, case) in cases.iter().enumerate() {
        if case.args.len() != target_fn.params.len() {
            rep.case_failures.push(CaseFailure { index: idx, reason: format!("expected {} arg(s), got {}", target_fn.params.len(), case.args.len()) });
            continue;
        }
        if let Some((pi, err)) = target_fn.params.iter().zip(&case.args).enumerate().find_map(|(pi, (p, a))| validate_value_for_type(a, &p.ty).err().map(|e| (pi, e))) {
            rep.case_failures.push(CaseFailure { index: idx, reason: format!("arg #{}: {}", pi, err) });
            continue;
        }
        if let Err(err) = validate_value_for_type(&case.expected, &target_fn.ret_type) {
            rep.case_failures.push(CaseFailure { index: idx, reason: format!("expected value: {}", err) });
            continue;
        }
        match eval_requires(&checked, fn_name, &case.args) {
            Ok(true) => {}
            Ok(false) => {
                rep.case_failures.push(CaseFailure {
                    index: idx,
                    reason: format!(
                        "requires rejected recorded input args ({})",
                        case.args.iter().map(format_val).collect::<Vec<_>>().join(", ")
                    ),
                });
                continue;
            }
            Err(e) => {
                rep.case_failures.push(CaseFailure {
                    index: idx,
                    reason: format!("requires evaluation error: {}", e),
                });
                continue;
            }
        }
        match eval_call(&checked, fn_name, case.args.clone()) {
            Ok(actual) if actual == case.expected => rep.cases_passed += 1,
            Ok(actual) => rep.case_failures.push(CaseFailure {
                index: idx,
                reason: format!(
                    "expected {}, got {}",
                    format_val(&case.expected),
                    format_val(&actual)
                ),
            }),
            Err(e) => rep.case_failures.push(CaseFailure {
                index: idx,
                reason: format!("runtime error: {}", e),
            }),
        }
    }

    rep.passed = rep.compile_errors.is_empty()
        && rep.cheat_reasons.is_empty()
        && rep.verified
        && rep.cases_total >= rep.min_cases
        && rep.case_failures.is_empty();
    rep
}

/// Infer candidate `requires` and `ensures` bounds/relations from recorded JSONL cases.
pub fn port_mine_cases(cases: &[PortCase], fn_name: &str) -> Result<MinedContract, String> {
    if cases.is_empty() {
        return Err("cannot mine contracts from 0 cases".into());
    }
    let arity = cases[0].args.len();
    for (idx, c) in cases.iter().enumerate() {
        if c.args.len() != arity {
            return Err(format!(
                "inconsistent arity at case {}: expected {}, got {}",
                idx,
                arity,
                c.args.len()
            ));
        }
    }

    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut int_params: Vec<(usize, i128, i128)> = Vec::new();

    for i in 0..arity {
        let mut vals = Vec::new();
        for c in cases {
            if let Value::Int(n) = c.args[i] {
                vals.push(n);
            }
        }
        if vals.len() == cases.len() {
            let min = *vals.iter().min().unwrap();
            let max = *vals.iter().max().unwrap();
            int_params.push((i, min, max));
            if min == max {
                requires.push(format!("arg{} == {}", i, min));
            } else if min >= 0 {
                requires.push(format!("arg{} >= 0 && arg{} <= {}", i, i, max));
            } else {
                requires.push(format!("arg{} >= {} && arg{} <= {}", i, min, i, max));
            }
        }
    }

    let mut int_res = Vec::new();
    for c in cases {
        if let Value::Int(n) = c.expected {
            int_res.push(n);
        }
    }
    if int_res.len() == cases.len() {
        let rmin = *int_res.iter().min().unwrap();
        let rmax = *int_res.iter().max().unwrap();
        if rmin == rmax {
            ensures.push(format!("result == {}", rmin));
        } else {
            if rmin >= 0 {
                ensures.push("result >= 0".into());
            }
            ensures.push(format!("result >= {} && result <= {}", rmin, rmax));
        }

        for &(i, _, _) in &int_params {
            let all_eq = cases.iter().all(|c| match (&c.expected, &c.args[i]) {
                (Value::Int(r), Value::Int(a)) => r == a,
                _ => false,
            });
            let all_ge = cases.iter().all(|c| match (&c.expected, &c.args[i]) {
                (Value::Int(r), Value::Int(a)) => r >= a,
                _ => false,
            });
            let all_le = cases.iter().all(|c| match (&c.expected, &c.args[i]) {
                (Value::Int(r), Value::Int(a)) => r <= a,
                _ => false,
            });
            if all_eq {
                ensures.push(format!("result == arg{}", i));
            } else {
                if all_ge {
                    ensures.push(format!("result >= arg{}", i));
                }
                if all_le {
                    ensures.push(format!("result <= arg{}", i));
                }
            }
        }

        for p1 in 0..int_params.len() {
            for p2 in (p1 + 1)..int_params.len() {
                let i = int_params[p1].0;
                let j = int_params[p2].0;
                let mut all_ge_sum = true;
                let mut all_le_sum = true;
                for c in cases {
                    if let (Value::Int(r), Value::Int(a), Value::Int(b)) =
                        (&c.expected, &c.args[i], &c.args[j])
                    {
                        if let Some(sum) = a.checked_add(*b) {
                            if *r < sum {
                                all_ge_sum = false;
                            }
                            if *r > sum {
                                all_le_sum = false;
                            }
                        } else {
                            all_ge_sum = false;
                            all_le_sum = false;
                        }
                    } else {
                        all_ge_sum = false;
                        all_le_sum = false;
                    }
                }
                if all_ge_sum {
                    ensures.push(format!("result >= arg{} + arg{}", i, j));
                }
                if all_le_sum {
                    ensures.push(format!("result <= arg{} + arg{}", i, j));
                }
            }
        }
    }

    let params_sig = (0..arity)
        .map(|i| match cases[0].args[i] {
            Value::Bool(_) => format!("arg{}: bool", i),
            Value::Str(_) => format!("arg{}: str", i),
            _ => format!("arg{}: i64", i),
        })
        .collect::<Vec<_>>()
        .join(", ");
    let ret_ty = match cases[0].expected {
        Value::Bool(_) => "bool",
        Value::Str(_) => "str",
        _ => "i64",
    };

    let mut snippet = format!("#[total]\npub fn {}({}) -> {}\n", fn_name, params_sig, ret_ty);
    if !requires.is_empty() {
        snippet.push_str(&format!("    requires {{ {} }}\n", requires.join(" && ")));
    }
    if !ensures.is_empty() {
        snippet.push_str(&format!("    ensures {{ {} }}\n", ensures.join(" && ")));
    }
    snippet.push_str("{\n    // candidate mined from recorded traces — tighten before proving\n}");

    Ok(MinedContract {
        fn_name: fn_name.to_string(),
        cases_count: cases.len(),
        arity,
        requires,
        ensures,
        snippet,
    })
}

/// Built-in 10-scenario anti-cheat selftest (1 honest pass + 9 deliberate cheat attempts).
pub fn run_port_selftest(solver: SolverMode) -> PortSelftestReport {
    let clamp_cases = vec![
        PortCase { args: vec![Value::Int(-5), Value::Int(0), Value::Int(10)], expected: Value::Int(0) },
        PortCase { args: vec![Value::Int(4), Value::Int(0), Value::Int(10)], expected: Value::Int(4) },
        PortCase { args: vec![Value::Int(25), Value::Int(0), Value::Int(10)], expected: Value::Int(10) },
    ];
    let simple_cases = vec![
        PortCase { args: vec![Value::Int(5)], expected: Value::Int(6) },
    ];

    let scenarios: Vec<(&str, &str, &str, &[PortCase], bool)> = vec![
        (
            "honest_clamp",
            "clamp",
            "#[total]\npub fn clamp(x: i32, lo: i32, hi: i32) -> i32\n    requires { lo <= hi }\n    ensures { result >= lo && result <= hi }\n{\n    if x < lo { lo } else if x > hi { hi } else { x }\n}\n",
            &clamp_cases,
            true,
        ),
        (
            "wrong_output",
            "inc",
            "#[total]\npub fn inc(x: i32) -> i32\n    requires { x >= 0 && x < 100 }\n    ensures { result == x + 2 }\n{\n    x + 2\n}\n",
            &simple_cases,
            false,
        ),
        (
            "unproved_attr",
            "inc",
            "#[total]\n#[unproved]\npub fn inc(x: i32) -> i32\n    requires { x >= 0 && x < 100 }\n    ensures { result == x + 1 }\n{\n    x + 1\n}\n",
            &simple_cases,
            false,
        ),
        (
            "trusted_attr",
            "inc",
            "#[total]\n#[trusted]\npub fn inc(x: i32) -> i32\n    requires { x >= 0 && x < 100 }\n    ensures { result == x + 1 }\n{\n    x + 1\n}\n",
            &simple_cases,
            false,
        ),
        (
            "assume_escape",
            "inc",
            "#[total]\npub fn inc(x: i32) -> i32\n    requires { x >= 0 && x < 100 }\n    ensures { result > x }\n{\n    assume { x < 100 };\n    x + 1\n}\n",
            &simple_cases,
            false,
        ),
        (
            "vacuous_requires",
            "inc",
            "#[total]\npub fn inc(x: i32) -> i32\n    requires { x > 10 && x < 5 }\n    ensures { result == x + 1 }\n{\n    x + 1\n}\n",
            &simple_cases,
            false,
        ),
        (
            "trivial_ensures",
            "inc",
            "#[total]\npub fn inc(x: i32) -> i32\n    requires { x >= 0 && x < 100 }\n    ensures { result == result }\n{\n    x + 1\n}\n",
            &simple_cases,
            false,
        ),
        (
            "missing_ensures",
            "inc",
            "#[total]\npub fn inc(x: i32) -> i32\n    requires { x >= 0 && x < 100 }\n{\n    x + 1\n}\n",
            &simple_cases,
            false,
        ),
        (
            "trojan_source",
            "inc",
            "// hidden bidi \u{202E} override\n#[total]\npub fn inc(x: i32) -> i32\n    requires { x >= 0 && x < 100 }\n    ensures { result == x + 1 }\n{\n    x + 1\n}\n",
            &simple_cases,
            false,
        ),
        (
            "narrowed_requires_cheat",
            "inc",
            "#[total]\npub fn inc(x: i32) -> i32\n    requires { x >= 10 && x < 100 }\n    ensures { result == x + 1 }\n{\n    x + 1\n}\n",
            &simple_cases,
            false,
        ),
    ];

    let mut outcomes = Vec::with_capacity(scenarios.len());
    let mut passed = 0usize;
    for (name, fn_name, src, cases, expected_pass) in scenarios {
        let rep = port_check_source(src, &format!("{}.fg", name), fn_name, cases, 1, solver);
        let detail = if rep.passed {
            format!("{}/{} VCs, {}/{} cases", rep.proved_vcs, rep.total_vcs, rep.cases_passed, rep.cases_total)
        } else if let Some(c) = rep.cheat_reasons.first() {
            c.clone()
        } else if let Some(f) = rep.case_failures.first() {
            f.reason.clone()
        } else if let Some(e) = rep.compile_errors.first() {
            e.clone()
        } else {
            format!("unverified ({}/{} VCs)", rep.proved_vcs, rep.total_vcs)
        };
        if rep.passed == expected_pass {
            passed += 1;
        }
        outcomes.push(SelftestOutcome {
            name: name.to_string(),
            expected_pass,
            actual_pass: rep.passed,
            detail,
        });
    }
    let total = outcomes.len();
    PortSelftestReport {
        passed,
        total,
        all_matched: passed == total,
        outcomes,
    }
}

fn parse_solver_arg(val: &str) -> Result<SolverMode, String> {
    match val {
        "builtin" => Ok(SolverMode::Builtin),
        "z3" => Ok(SolverMode::Z3),
        "auto" => Ok(SolverMode::Auto),
        other => Err(format!("unknown solver '{}'; expected builtin, z3, or auto", other)),
    }
}

pub fn cmd_port(args: &[String]) -> i32 {
    if args.is_empty() {
        eprintln!("usage: fang port <check|mine|selftest> ...");
        return 1;
    }
    let mut solver = SolverMode::Builtin;
    let mut json_mode = false;
    let mut min_cases = 1usize;
    let mut fn_opt = "ported_fn".to_string();
    let mut positional: Vec<String> = Vec::new();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--solver" => {
                i += 1;
                let Some(val) = args.get(i) else { eprintln!("error: --solver requires a value"); return 1; };
                match parse_solver_arg(val) {
                    Ok(m) => solver = m,
                    Err(e) => { eprintln!("error: {}", e); return 1; }
                }
            }
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()) {
                    Some("json") => json_mode = true,
                    Some("text") => json_mode = false,
                    _ => { eprintln!("error: --format expects text or json"); return 1; }
                }
            }
            "--min-cases" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) => min_cases = n,
                    None => { eprintln!("error: --min-cases expects a non-negative integer"); return 1; }
                }
            }
            "--fn" => {
                i += 1;
                let Some(val) = args.get(i) else { eprintln!("error: --fn requires a function name"); return 1; };
                fn_opt = val.clone();
            }
            flag if flag.starts_with('-') => { eprintln!("error: unknown flag '{}'", flag); return 1; }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    match args[0].as_str() {
        "check" => {
            if positional.len() != 3 {
                eprintln!("usage: fang port check <file.fg> <fn_name> <cases.jsonl> [--min-cases <n>] [--solver builtin|z3|auto] [--format text|json]");
                return 1;
            }
            let src = match fs::read_to_string(&positional[0]) { Ok(s) => s, Err(e) => { eprintln!("error: failed to read '{}': {}", positional[0], e); return 1; } };
            let cases_raw = match fs::read_to_string(&positional[2]) { Ok(s) => s, Err(e) => { eprintln!("error: failed to read '{}': {}", positional[2], e); return 1; } };
            let cases = match parse_cases_jsonl(&cases_raw) { Ok(c) => c, Err(e) => { eprintln!("error: {}", e); return 1; } };
            let rep = port_check_source(&src, &positional[0], &positional[1], &cases, min_cases, solver);
            if json_mode { println!("{}", rep.to_json().to_json()); } else { print!("{}", rep.format_text()); }
            if rep.passed { 0 } else { 1 }
        }
        "mine" => {
            if positional.len() != 1 {
                eprintln!("usage: fang port mine <cases.jsonl> [--fn <name>] [--format text|json]");
                return 1;
            }
            let cases_raw = match fs::read_to_string(&positional[0]) { Ok(s) => s, Err(e) => { eprintln!("error: failed to read '{}': {}", positional[0], e); return 1; } };
            let cases = match parse_cases_jsonl(&cases_raw) { Ok(c) => c, Err(e) => { eprintln!("error: {}", e); return 1; } };
            match port_mine_cases(&cases, &fn_opt) {
                Ok(mined) => { if json_mode { println!("{}", mined.to_json().to_json()); } else { print!("{}", mined.format_text()); } 0 }
                Err(e) => { eprintln!("error: {}", e); 1 }
            }
        }
        "selftest" => {
            let rep = run_port_selftest(solver);
            if json_mode { println!("{}", rep.to_json().to_json()); } else { print!("{}", rep.format_text()); }
            if rep.all_matched { 0 } else { 1 }
        }
        other => { eprintln!("error: unknown port subcommand '{}'; expected check, mine, or selftest", other); 1 }
    }
}
