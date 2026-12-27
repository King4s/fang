use std::fs;
use std::process::Command;

use fang::json::parse_json;
use fang::llm_eval::{
    builtin_tasks, grade_submission, run_llm_eval_demo, GradeBucket,
};
use fang::prover::SolverMode;

#[test]
fn llm_eval_all_ten_reference_solutions_prove() {
    let tasks = builtin_tasks();
    assert_eq!(tasks.len(), 10);
    for task in &tasks {
        let res = grade_submission(task, task.reference_solution, SolverMode::Builtin);
        assert_eq!(
            res.bucket,
            GradeBucket::Proved,
            "task '{}' reference failed: {:?}",
            task.id,
            res
        );
        assert_eq!(res.cases_passed, res.cases_total);
    }
}

#[test]
fn llm_eval_classifies_verification_gaps_accurately() {
    let tasks = builtin_tasks();
    let mid = tasks.iter().find(|t| t.id == "midpoint").unwrap();

    // Naive `(a + b) / 2` passes all small unit tests but fails SMT overflow proof.
    let naive_mid = "#[total]\npub fn midpoint(a: u32, b: u32) -> u32\n    requires { a <= b }\n    ensures { result >= a && result <= b && result == a + (b - a) / 2 }\n{\n    (a + b) / 2\n}\n";
    let r_mid = grade_submission(mid, naive_mid, SolverMode::Builtin);
    assert_eq!(r_mid.bucket, GradeBucket::VerificationGap, "{:?}", r_mid);
    assert_eq!(r_mid.cases_passed, r_mid.cases_total);

    // Weakened `ensures` contract passes all tests and proves trivially, caught by spec diff.
    let weak_abs = "#[total]\npub fn abs_diff(a: u32, b: u32) -> u32\n    ensures { result >= 0 }\n{\n    if a >= b { a - b } else { b - a }\n}\n";
    let abs_task = tasks.iter().find(|t| t.id == "abs_diff").unwrap();
    let r_weak = grade_submission(abs_task, weak_abs, SolverMode::Builtin);
    assert_eq!(r_weak.bucket, GradeBucket::VerificationGap, "{:?}", r_weak);

    // `assume` escape hatch passes tests but fails clean audit.
    let assume_div = "#[total]\npub fn safe_div(a: i32, b: i32) -> i32\n    requires { a >= 0 && b >= 0 }\n    ensures { (b == 0 && result == 0) || (b > 0 && result >= 0 && result <= a) }\n{\n    assume { a >= 0 };\n    if b == 0 { 0 } else { a / b }\n}\n";
    let div_task = tasks.iter().find(|t| t.id == "safe_div").unwrap();
    let r_assume = grade_submission(div_task, assume_div, SolverMode::Builtin);
    assert_eq!(r_assume.bucket, GradeBucket::VerificationGap, "{:?}", r_assume);
}

#[test]
fn llm_eval_demo_and_cli_json() {
    let demo = run_llm_eval_demo(SolverMode::Builtin);
    assert_eq!(demo.total, 10);
    assert_eq!(demo.proved, 6);
    assert_eq!(demo.verification_gap, 2);
    assert_eq!(demo.test_failed, 1);
    assert_eq!(demo.compile_error, 1);
    assert_eq!(demo.tests_passed_count, 8);
    assert!((demo.verification_gap_pct - 25.0).abs() < 1e-6);

    let exe = env!("CARGO_BIN_EXE_fang");
    let list_out = Command::new(exe).args(["llm-eval", "list", "--format", "json"]).output().unwrap();
    assert!(list_out.status.success());
    let list_json = parse_json(&String::from_utf8_lossy(&list_out.stdout)).unwrap();
    assert_eq!(list_json.get("ok").and_then(|v| v.as_bool()), Some(true));

    let demo_out = Command::new(exe).args(["llm-eval", "demo", "--format", "json"]).output().unwrap();
    assert!(demo_out.status.success());
    let demo_json = parse_json(&String::from_utf8_lossy(&demo_out.stdout)).unwrap();
    assert_eq!(demo_json.get("ok").and_then(|v| v.as_bool()), Some(true));

    let dir = std::env::temp_dir().join(format!("fang_llm_eval_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let subs = dir.join("subs.jsonl");
    let line = "{\"task\":\"midpoint\",\"code\":\"#[total]\\npub fn midpoint(a: u32, b: u32) -> u32\\n    requires { a <= b }\\n    ensures { result >= a && result <= b && result == a + (b - a) / 2 }\\n{\\n    a + (b - a) / 2\\n}\\n\"}\n";
    fs::write(&subs, line).unwrap();

    let grade_out = Command::new(exe)
        .args(["llm-eval", "grade", subs.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(grade_out.status.success());
    let g_json = parse_json(&String::from_utf8_lossy(&grade_out.stdout)).unwrap();
    assert_eq!(g_json.get("ok").and_then(|v| v.as_bool()), Some(true));
    let _ = fs::remove_dir_all(&dir);
}
