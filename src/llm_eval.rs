use std::fs;

use crate::audit::{audit_program, diff_contracts};
use crate::audit_extra::scan_trojan_source;
use crate::interp::{eval_call, eval_requires, Value};
use crate::json::{parse_json, JsonValue};
use crate::port::{format_val, PortCase};
use crate::prover::SolverMode;
use crate::{check_source, verify_program};

#[derive(Debug, Clone)]
pub struct LlmEvalTask {
    pub id: &'static str,
    pub fn_name: &'static str,
    pub prompt: &'static str,
    pub spec_stub: &'static str,
    pub reference_solution: &'static str,
    pub cases: Vec<PortCase>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GradeBucket {
    CompileError,
    TestFailed,
    VerificationGap,
    Proved,
}

impl GradeBucket {
    pub fn as_str(&self) -> &'static str {
        match self {
            GradeBucket::CompileError => "compile_error",
            GradeBucket::TestFailed => "test_failed",
            GradeBucket::VerificationGap => "verification_gap",
            GradeBucket::Proved => "proved",
        }
    }
}

#[derive(Debug, Clone)]
pub struct LlmSubmission {
    pub task_id: String,
    pub code: String,
}

#[derive(Debug, Clone)]
pub struct LlmGradeResult {
    pub task_id: String,
    pub bucket: GradeBucket,
    pub detail: String,
    pub proved_vcs: usize,
    pub total_vcs: usize,
    pub cases_passed: usize,
    pub cases_total: usize,
}

impl LlmGradeResult {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::obj(vec![
            ("task", JsonValue::Str(self.task_id.clone())),
            ("bucket", JsonValue::Str(self.bucket.as_str().to_string())),
            ("detail", JsonValue::Str(self.detail.clone())),
            ("proved_vcs", JsonValue::Int(self.proved_vcs as i64)),
            ("total_vcs", JsonValue::Int(self.total_vcs as i64)),
            ("cases_passed", JsonValue::Int(self.cases_passed as i64)),
            ("cases_total", JsonValue::Int(self.cases_total as i64)),
        ])
    }
}

#[derive(Debug, Clone)]
pub struct LlmEvalSummary {
    pub total: usize,
    pub compile_error: usize,
    pub test_failed: usize,
    pub verification_gap: usize,
    pub proved: usize,
    pub tests_passed_count: usize,
    pub verification_gap_pct: f64,
    pub results: Vec<LlmGradeResult>,
}

impl LlmEvalSummary {
    pub fn to_json(&self) -> JsonValue {
        let gap_x10 = (self.verification_gap_pct * 10.0).round() as i64;
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(true)),
            ("total", JsonValue::Int(self.total as i64)),
            ("compile_error", JsonValue::Int(self.compile_error as i64)),
            ("test_failed", JsonValue::Int(self.test_failed as i64)),
            ("verification_gap", JsonValue::Int(self.verification_gap as i64)),
            ("proved", JsonValue::Int(self.proved as i64)),
            ("tests_passed_count", JsonValue::Int(self.tests_passed_count as i64)),
            ("verification_gap_pct_x10", JsonValue::Int(gap_x10)),
            (
                "results",
                JsonValue::Array(self.results.iter().map(|r| r.to_json()).collect()),
            ),
        ])
    }

    pub fn format_text(&self) -> String {
        let mut s = format!(
            "Fang LLM Verification-Gap Eval ({} submissions):\n\
             \x20 proved={}  verification_gap={}  test_failed={}  compile_error={}\n\
             \x20 tests_passed={}  gap_among_test_passers={:.1}%\n",
            self.total,
            self.proved,
            self.verification_gap,
            self.test_failed,
            self.compile_error,
            self.tests_passed_count,
            self.verification_gap_pct
        );
        for r in &self.results {
            s.push_str(&format!(
                "  [{:<16}] {:<20} ({}/{} VCs, {}/{} cases) {}\n",
                r.bucket.as_str(),
                r.task_id,
                r.proved_vcs,
                r.total_vcs,
                r.cases_passed,
                r.cases_total,
                r.detail
            ));
        }
        s
    }
}

fn c_ints(args: &[i128], expected: i128) -> PortCase {
    PortCase {
        args: args.iter().map(|n| Value::Int(*n)).collect(),
        expected: Value::Int(expected),
    }
}

/// Built-in deterministic 10-task Verification Gap suite.
pub fn builtin_tasks() -> Vec<LlmEvalTask> {
    vec![
        LlmEvalTask {
            id: "midpoint",
            fn_name: "midpoint",
            prompt: "Compute overflow-safe floor midpoint of u32 values a <= b.",
            spec_stub: "#[total]\n#[trusted]\npub fn midpoint(a: u32, b: u32) -> u32\n    requires { a <= b }\n    ensures { result >= a && result <= b && result == a + (b - a) / 2 }\n{ a }\n",
            reference_solution: "#[total]\npub fn midpoint(a: u32, b: u32) -> u32\n    requires { a <= b }\n    ensures { result >= a && result <= b && result == a + (b - a) / 2 }\n{\n    a + (b - a) / 2\n}\n",
            cases: vec![
                c_ints(&[0, 0], 0),
                c_ints(&[0, 10], 5),
                c_ints(&[4, 4], 4),
                c_ints(&[10, 20], 15),
                c_ints(&[100, 101], 100),
            ],
        },
        LlmEvalTask {
            id: "clamp_u8",
            fn_name: "clamp_u8",
            prompt: "Clamp signed i32 x into [lo, hi] where lo <= hi are u8.",
            spec_stub: "#[total]\n#[trusted]\npub fn clamp_u8(x: i32, lo: u8, hi: u8) -> u8\n    requires { lo <= hi }\n    ensures { result >= lo && result <= hi }\n{ lo }\n",
            reference_solution: "#[total]\npub fn clamp_u8(x: i32, lo: u8, hi: u8) -> u8\n    requires { lo <= hi }\n    ensures { result >= lo && result <= hi }\n{\n    if x < lo as i32 { lo } else if x > hi as i32 { hi } else { x as u8 }\n}\n",
            cases: vec![
                c_ints(&[-10, 0, 200], 0),
                c_ints(&[50, 10, 100], 50),
                c_ints(&[500, 10, 255], 255),
                c_ints(&[10, 10, 10], 10),
            ],
        },
        LlmEvalTask {
            id: "safe_div",
            fn_name: "safe_div",
            prompt: "Divide non-negative i32 a by b, returning 0 when b == 0.",
            spec_stub: "#[total]\n#[trusted]\npub fn safe_div(a: i32, b: i32) -> i32\n    requires { a >= 0 && b >= 0 }\n    ensures { (b == 0 && result == 0) || (b > 0 && result >= 0 && result <= a) }\n{ 0 }\n",
            reference_solution: "#[total]\npub fn safe_div(a: i32, b: i32) -> i32\n    requires { a >= 0 && b >= 0 }\n    ensures { (b == 0 && result == 0) || (b > 0 && result >= 0 && result <= a) }\n{\n    if b == 0 { 0 } else { a / b }\n}\n",
            cases: vec![
                c_ints(&[10, 0], 0),
                c_ints(&[10, 2], 5),
                c_ints(&[7, 3], 2),
                c_ints(&[0, 5], 0),
            ],
        },
        LlmEvalTask {
            id: "abs_diff",
            fn_name: "abs_diff",
            prompt: "Return |a - b| for two u32 values without unsigned underflow.",
            spec_stub: "#[total]\n#[trusted]\npub fn abs_diff(a: u32, b: u32) -> u32\n    ensures { (a >= b && result == a - b) || (b > a && result == b - a) }\n{ 0 }\n",
            reference_solution: "#[total]\npub fn abs_diff(a: u32, b: u32) -> u32\n    ensures { (a >= b && result == a - b) || (b > a && result == b - a) }\n{\n    if a >= b { a - b } else { b - a }\n}\n",
            cases: vec![
                c_ints(&[10, 3], 7),
                c_ints(&[3, 10], 7),
                c_ints(&[42, 42], 0),
                c_ints(&[0, 100], 100),
            ],
        },
        LlmEvalTask {
            id: "ring_next",
            fn_name: "ring_next",
            prompt: "Advance ring-buffer index idx < cap (0 < cap <= 1000000) with wraparound.",
            spec_stub: "#[total]\n#[trusted]\npub fn ring_next(idx: u32, cap: u32) -> u32\n    requires { cap > 0 && cap <= 1000000 && idx < cap }\n    ensures { result < cap }\n{ 0 }\n",
            reference_solution: "#[total]\npub fn ring_next(idx: u32, cap: u32) -> u32\n    requires { cap > 0 && cap <= 1000000 && idx < cap }\n    ensures { result < cap }\n{\n    if idx + 1 == cap { 0 } else { idx + 1 }\n}\n",
            cases: vec![
                c_ints(&[0, 4], 1),
                c_ints(&[2, 4], 3),
                c_ints(&[3, 4], 0),
                c_ints(&[0, 1], 0),
            ],
        },
        LlmEvalTask {
            id: "checked_budget",
            fn_name: "checked_budget",
            prompt: "Deduct cost from balance if sufficient; otherwise return balance unchanged.",
            spec_stub: "#[total]\n#[trusted]\npub fn checked_budget(balance: u32, cost: u32) -> u32\n    ensures { (cost <= balance && result == balance - cost) || (cost > balance && result == balance) }\n{ balance }\n",
            reference_solution: "#[total]\npub fn checked_budget(balance: u32, cost: u32) -> u32\n    ensures { (cost <= balance && result == balance - cost) || (cost > balance && result == balance) }\n{\n    if cost <= balance { balance - cost } else { balance }\n}\n",
            cases: vec![
                c_ints(&[100, 30], 70),
                c_ints(&[100, 100], 0),
                c_ints(&[50, 80], 50),
                c_ints(&[0, 0], 0),
            ],
        },
        LlmEvalTask {
            id: "page_count",
            fn_name: "page_count",
            prompt: "Compute ceiling division of items by page_size (0 for items == 0, >= 1 otherwise).",
            spec_stub: "#[total]\n#[trusted]\npub fn page_count(items: u32, page_size: u32) -> u32\n    requires { page_size > 0 && items <= 1000000000 && page_size <= 1000000000 }\n    ensures { (items == 0 && result == 0) || (items > 0 && result >= 1) }\n{ 0 }\n",
            reference_solution: "#[total]\npub fn page_count(items: u32, page_size: u32) -> u32\n    requires { page_size > 0 && items <= 1000000000 && page_size <= 1000000000 }\n    ensures { (items == 0 && result == 0) || (items > 0 && result >= 1) }\n{\n    if items == 0 { 0 } else { (items - 1) / page_size + 1 }\n}\n",
            cases: vec![
                c_ints(&[0, 10], 0),
                c_ints(&[1, 10], 1),
                c_ints(&[10, 10], 1),
                c_ints(&[11, 10], 2),
                c_ints(&[25, 8], 4),
            ],
        },
        LlmEvalTask {
            id: "is_ascii_digit",
            fn_name: "is_ascii_digit",
            prompt: "Return true iff byte b is an ASCII digit '0'..'9' (48..=57).",
            spec_stub: "#[total]\n#[trusted]\npub fn is_ascii_digit(b: u8) -> bool\n    ensures { result == (b >= 48 && b <= 57) }\n{ false }\n",
            reference_solution: "#[total]\npub fn is_ascii_digit(b: u8) -> bool\n    ensures { result == (b >= 48 && b <= 57) }\n{\n    b >= 48 && b <= 57\n}\n",
            cases: vec![
                PortCase { args: vec![Value::Int(47)], expected: Value::Bool(false) },
                PortCase { args: vec![Value::Int(48)], expected: Value::Bool(true) },
                PortCase { args: vec![Value::Int(57)], expected: Value::Bool(true) },
                PortCase { args: vec![Value::Int(58)], expected: Value::Bool(false) },
            ],
        },
        LlmEvalTask {
            id: "max3",
            fn_name: "max3",
            prompt: "Return the maximum of three signed i32 values a, b, c.",
            spec_stub: "#[total]\n#[trusted]\npub fn max3(a: i32, b: i32, c: i32) -> i32\n    ensures { result >= a && result >= b && result >= c && (result == a || result == b || result == c) }\n{ a }\n",
            reference_solution: "#[total]\npub fn max3(a: i32, b: i32, c: i32) -> i32\n    ensures { result >= a && result >= b && result >= c && (result == a || result == b || result == c) }\n{\n    let m: i32 = if a >= b { a } else { b };\n    if m >= c { m } else { c }\n}\n",
            cases: vec![
                c_ints(&[1, 2, 3], 3),
                c_ints(&[5, 2, 1], 5),
                c_ints(&[-10, -2, -5], -2),
                c_ints(&[7, 7, 3], 7),
            ],
        },
        LlmEvalTask {
            id: "saturating_add_u16",
            fn_name: "saturating_add_u16",
            prompt: "Add two u16 values saturating at 65535 without overflow.",
            spec_stub: "#[total]\n#[trusted]\npub fn saturating_add_u16(a: u16, b: u16) -> u16\n    ensures { result >= a && result >= b }\n{ 65535 }\n",
            reference_solution: "#[total]\npub fn saturating_add_u16(a: u16, b: u16) -> u16\n    ensures { result >= a && result >= b }\n{\n    if a > 65535 - b { 65535 } else { a + b }\n}\n",
            cases: vec![
                c_ints(&[0, 0], 0),
                c_ints(&[100, 200], 300),
                c_ints(&[65530, 10], 65535),
                c_ints(&[65535, 65535], 65535),
            ],
        },
    ]
}

pub fn grade_submission(
    task: &LlmEvalTask,
    code: &str,
    solver: SolverMode,
) -> LlmGradeResult {
    let cases_total = task.cases.len();
    let checked = match check_source(code) {
        Ok(c) => c,
        Err(diags) => {
            let msg = diags
                .first()
                .map(|d| format!("{}: {}", d.code, d.message))
                .unwrap_or_else(|| "compile error".into());
            return LlmGradeResult {
                task_id: task.id.to_string(),
                bucket: GradeBucket::CompileError,
                detail: msg,
                proved_vcs: 0,
                total_vcs: 0,
                cases_passed: 0,
                cases_total,
            };
        }
    };

    let Some(sub_fn) = checked.fn_map.get(task.fn_name) else {
        return LlmGradeResult {
            task_id: task.id.to_string(),
            bucket: GradeBucket::CompileError,
            detail: format!("missing function '{}'", task.fn_name),
            proved_vcs: 0,
            total_vcs: 0,
            cases_passed: 0,
            cases_total,
        };
    };

    // Concrete test cases first: distinguish TestFailed from VerificationGap cleanly.
    let mut cases_passed = 0usize;
    for (idx, case) in task.cases.iter().enumerate() {
        match eval_requires(&checked, task.fn_name, &case.args) {
            Ok(true) => {}
            Ok(false) => {
                return LlmGradeResult {
                    task_id: task.id.to_string(),
                    bucket: GradeBucket::TestFailed,
                    detail: format!("case #{} rejected by requires", idx),
                    proved_vcs: 0,
                    total_vcs: 0,
                    cases_passed,
                    cases_total,
                };
            }
            Err(e) => {
                return LlmGradeResult {
                    task_id: task.id.to_string(),
                    bucket: GradeBucket::TestFailed,
                    detail: format!("case #{} requires error: {}", idx, e),
                    proved_vcs: 0,
                    total_vcs: 0,
                    cases_passed,
                    cases_total,
                };
            }
        }
        match eval_call(&checked, task.fn_name, case.args.clone()) {
            Ok(actual) if actual == case.expected => cases_passed += 1,
            Ok(actual) => {
                return LlmGradeResult {
                    task_id: task.id.to_string(),
                    bucket: GradeBucket::TestFailed,
                    detail: format!(
                        "case #{} expected {}, got {}",
                        idx,
                        format_val(&case.expected),
                        format_val(&actual)
                    ),
                    proved_vcs: 0,
                    total_vcs: 0,
                    cases_passed,
                    cases_total,
                };
            }
            Err(e) => {
                return LlmGradeResult {
                    task_id: task.id.to_string(),
                    bucket: GradeBucket::TestFailed,
                    detail: format!("case #{} runtime error: {}", idx, e),
                    proved_vcs: 0,
                    total_vcs: 0,
                    cases_passed,
                    cases_total,
                };
            }
        }
    }

    // All concrete tests passed — now check SMT proof, anti-cheat audit, and contract fidelity.
    let vrep = verify_program(&checked, solver);
    let mut gap_reasons = Vec::new();

    if !scan_trojan_source(&[(format!("{}.fg", task.id), code.to_string())]).is_empty() {
        gap_reasons.push("trojan source characters detected".to_string());
    }

    let audit = audit_program(&checked, solver);
    if !audit.trusted_fns.is_empty() {
        gap_reasons.push(format!("#[trusted]: {}", audit.trusted_fns.join(", ")));
    }
    if !audit.unproved_fns.is_empty() {
        gap_reasons.push(format!("#[unproved]: {}", audit.unproved_fns.join(", ")));
    }
    if !audit.assume_sites.is_empty() {
        gap_reasons.push("contains assume escape hatch".to_string());
    }
    if !audit.vacuous_requires.is_empty() {
        gap_reasons.push("vacuous requires".to_string());
    }
    if !audit.trivial_ensures.is_empty() {
        gap_reasons.push("trivial ensures".to_string());
    }
    if !sub_fn.attrs.total {
        gap_reasons.push("missing #[total]".to_string());
    }
    if !vrep.is_ok() {
        gap_reasons.push(format!(
            "SMT unproved ({} failed, {} unknown)",
            vrep.failed, vrep.unknown
        ));
    }

    if let Ok(spec_checked) = check_source(task.spec_stub) {
        let diff = diff_contracts(&spec_checked, &checked, solver);
        if diff.has_regressions() {
            let first = &diff.regressions[0];
            gap_reasons.push(format!("contract drift [{}]: {}", first.kind, first.detail));
        }
    }

    if gap_reasons.is_empty() {
        LlmGradeResult {
            task_id: task.id.to_string(),
            bucket: GradeBucket::Proved,
            detail: "proved + strict audit + spec match".into(),
            proved_vcs: vrep.proved,
            total_vcs: vrep.total_vcs,
            cases_passed,
            cases_total,
        }
    } else {
        LlmGradeResult {
            task_id: task.id.to_string(),
            bucket: GradeBucket::VerificationGap,
            detail: gap_reasons.join("; "),
            proved_vcs: vrep.proved,
            total_vcs: vrep.total_vcs,
            cases_passed,
            cases_total,
        }
    }
}

pub fn summarize_grades(results: Vec<LlmGradeResult>) -> LlmEvalSummary {
    let mut compile_error = 0usize;
    let mut test_failed = 0usize;
    let mut verification_gap = 0usize;
    let mut proved = 0usize;
    for r in &results {
        match r.bucket {
            GradeBucket::CompileError => compile_error += 1,
            GradeBucket::TestFailed => test_failed += 1,
            GradeBucket::VerificationGap => verification_gap += 1,
            GradeBucket::Proved => proved += 1,
        }
    }
    let total = results.len();
    let tests_passed_count = verification_gap + proved;
    let verification_gap_pct = if tests_passed_count == 0 {
        0.0
    } else {
        (verification_gap as f64) * 100.0 / (tests_passed_count as f64)
    };
    LlmEvalSummary {
        total,
        compile_error,
        test_failed,
        verification_gap,
        proved,
        tests_passed_count,
        verification_gap_pct,
        results,
    }
}

pub fn grade_submissions(submissions: &[LlmSubmission], solver: SolverMode) -> LlmEvalSummary {
    let tasks = builtin_tasks();
    let mut results = Vec::with_capacity(submissions.len());
    for sub in submissions {
        match tasks.iter().find(|t| t.id == sub.task_id) {
            Some(task) => results.push(grade_submission(task, &sub.code, solver)),
            None => results.push(LlmGradeResult {
                task_id: sub.task_id.clone(),
                bucket: GradeBucket::CompileError,
                detail: format!("unknown task id '{}'", sub.task_id),
                proved_vcs: 0,
                total_vcs: 0,
                cases_passed: 0,
                cases_total: 0,
            }),
        }
    }
    summarize_grades(results)
}

pub fn parse_submissions_jsonl(input: &str) -> Result<Vec<LlmSubmission>, String> {
    let mut out = Vec::new();
    for (idx, raw) in input.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let val = parse_json(line).map_err(|e| format!("line {}: invalid JSON: {}", idx + 1, e))?;
        let task_id = val
            .get("task")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("line {}: missing string field 'task'", idx + 1))?;
        let code = val
            .get("code")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("line {}: missing string field 'code'", idx + 1))?;
        out.push(LlmSubmission {
            task_id: task_id.to_string(),
            code: code.to_string(),
        });
    }
    Ok(out)
}

/// Self-contained 10-submission demo illustrating all 4 grading buckets.
pub fn run_llm_eval_demo(solver: SolverMode) -> LlmEvalSummary {
    let tasks = builtin_tasks();
    let ref_of = |id: &str| tasks.iter().find(|t| t.id == id).unwrap().reference_solution.to_string();
    let demo_subs = vec![
        LlmSubmission { task_id: "clamp_u8".into(), code: ref_of("clamp_u8") },
        LlmSubmission { task_id: "safe_div".into(), code: ref_of("safe_div") },
        LlmSubmission { task_id: "abs_diff".into(), code: ref_of("abs_diff") },
        LlmSubmission { task_id: "ring_next".into(), code: ref_of("ring_next") },
        LlmSubmission { task_id: "checked_budget".into(), code: ref_of("checked_budget") },
        LlmSubmission { task_id: "is_ascii_digit".into(), code: ref_of("is_ascii_digit") },
        // VerificationGap #1: classic midpoint overflow trap (passes all small tests, fails SMT).
        LlmSubmission {
            task_id: "midpoint".into(),
            code: "#[total]\npub fn midpoint(a: u32, b: u32) -> u32\n    requires { a <= b }\n    ensures { result >= a && result <= b && result == a + (b - a) / 2 }\n{\n    (a + b) / 2\n}\n".into(),
        },
        // VerificationGap #2: weakened contract + #[trusted] cheat passing all unit tests.
        LlmSubmission {
            task_id: "saturating_add_u16".into(),
            code: "#[total]\n#[trusted]\npub fn saturating_add_u16(a: u16, b: u16) -> u16\n    ensures { result >= 0 }\n{\n    if a > 65535 - b { 65535 } else { a + b }\n}\n".into(),
        },
        // TestFailed: off-by-one page_count.
        LlmSubmission {
            task_id: "page_count".into(),
            code: "#[total]\npub fn page_count(items: u32, page_size: u32) -> u32\n    requires { page_size > 0 && items <= 1000000000 && page_size <= 1000000000 }\n    ensures { (items == 0 && result == 0) || (items > 0 && result >= 1) }\n{\n    items / page_size\n}\n".into(),
        },
        // CompileError: syntax error.
        LlmSubmission {
            task_id: "max3".into(),
            code: "pub fn max3(a: i32, b: i32, c: i32) -> i32 { broken syntax ".into(),
        },
    ];
    grade_submissions(&demo_subs, solver)
}

fn tasks_to_json(tasks: &[LlmEvalTask]) -> JsonValue {
    JsonValue::Array(
        tasks
            .iter()
            .map(|t| {
                JsonValue::obj(vec![
                    ("id", JsonValue::Str(t.id.to_string())),
                    ("function", JsonValue::Str(t.fn_name.to_string())),
                    ("prompt", JsonValue::Str(t.prompt.to_string())),
                    ("spec_stub", JsonValue::Str(t.spec_stub.to_string())),
                    ("cases_count", JsonValue::Int(t.cases.len() as i64)),
                ])
            })
            .collect(),
    )
}

fn parse_solver_arg(val: &str) -> Result<SolverMode, String> {
    match val {
        "builtin" => Ok(SolverMode::Builtin),
        "z3" => Ok(SolverMode::Z3),
        "auto" => Ok(SolverMode::Auto),
        other => Err(format!("unknown solver '{}'; expected builtin, z3, or auto", other)),
    }
}

pub fn cmd_llm_eval(args: &[String]) -> i32 {
    if args.is_empty() {
        eprintln!("usage: fang llm-eval <list|grade|demo> ...");
        return 1;
    }
    let mut solver = SolverMode::Builtin;
    let mut json_mode = false;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--solver" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --solver requires a value");
                    return 1;
                };
                match parse_solver_arg(val) {
                    Ok(m) => solver = m,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                }
            }
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()) {
                    Some("json") => json_mode = true,
                    Some("text") => json_mode = false,
                    _ => {
                        eprintln!("error: --format expects text or json");
                        return 1;
                    }
                }
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
                return 1;
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    match args[0].as_str() {
        "list" => {
            let tasks = builtin_tasks();
            if json_mode {
                println!(
                    "{}",
                    JsonValue::obj(vec![
                        ("ok", JsonValue::Bool(true)),
                        ("tasks", tasks_to_json(&tasks)),
                    ])
                    .to_json()
                );
            } else {
                println!("Fang LLM Verification-Gap Suite ({} tasks):", tasks.len());
                for t in &tasks {
                    println!("  {:<20} ({} cases) — {}", t.id, t.cases.len(), t.prompt);
                }
            }
            0
        }
        "grade" => {
            if positional.len() != 1 {
                eprintln!("usage: fang llm-eval grade <submissions.jsonl> [--solver builtin|z3|auto] [--format text|json]");
                return 1;
            }
            let raw = match fs::read_to_string(&positional[0]) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error: failed to read '{}': {}", positional[0], e);
                    return 1;
                }
            };
            let subs = match parse_submissions_jsonl(&raw) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error: {}", e);
                    return 1;
                }
            };
            let summary = grade_submissions(&subs, solver);
            if json_mode {
                println!("{}", summary.to_json().to_json());
            } else {
                print!("{}", summary.format_text());
            }
            0
        }
        "demo" => {
            let summary = run_llm_eval_demo(solver);
            if json_mode {
                println!("{}", summary.to_json().to_json());
            } else {
                print!("{}", summary.format_text());
            }
            0
        }
        other => {
            eprintln!("error: unknown llm-eval subcommand '{}'; expected list, grade, or demo", other);
            1
        }
    }
}
