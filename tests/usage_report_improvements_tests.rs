use std::path::PathBuf;
use std::process::Command;

use fang::interp::{eval_call, Value};
use fang::json::parse_json;
use fang::port::{parse_cases_jsonl, port_check_source};
use fang::prover::SolverMode;
use fang::{check_source, verify_program};

fn fang_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fang"))
}

fn example_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel)
}

#[test]
fn port_check_json_separates_proof_and_replay_status() {
    let fg = std::fs::read_to_string(example_path("examples/grid_snap_js_py/grid_snap.fg"))
        .expect("read grid_snap.fg");
    let cases_ok = parse_cases_jsonl(
        &std::fs::read_to_string(example_path("examples/grid_snap_js_py/cases.jsonl")).unwrap(),
    )
    .unwrap();
    let ok_rep = port_check_source(&fg, "grid_snap.fg", "snap_248", &cases_ok, 15, SolverMode::Builtin);
    let ok_json = ok_rep.to_json();
    assert_eq!(ok_json.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(ok_json.get("status").and_then(|v| v.as_str()), Some("pass"));
    assert_eq!(ok_json.get("verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(ok_json.get("proof_passed").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(ok_json.get("replay_passed").and_then(|v| v.as_bool()), Some(true));
    assert!(ok_rep.format_text().contains("proof=PASS") && ok_rep.format_text().contains("replay=PASS"));

    let cases_bad = parse_cases_jsonl(
        &std::fs::read_to_string(example_path("examples/grid_snap_js_py/cases_bad_float.jsonl")).unwrap(),
    )
    .unwrap();
    let bad_rep = port_check_source(&fg, "grid_snap.fg", "snap_248", &cases_bad, 1, SolverMode::Builtin);
    let bad_json = bad_rep.to_json();
    assert_eq!(bad_json.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(bad_json.get("status").and_then(|v| v.as_str()), Some("fail"));
    assert_eq!(bad_json.get("verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(bad_json.get("proof_passed").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(bad_json.get("replay_passed").and_then(|v| v.as_bool()), Some(false));
    assert!(bad_rep.format_text().contains("proof=PASS") && bad_rep.format_text().contains("replay=FAIL"));
}

#[test]
fn doctor_json_lists_executed_and_skipped_targets_explicitly() {
    let out = Command::new(fang_bin())
        .args(["doctor", "--format", "json"])
        .output()
        .expect("run fang doctor --format json");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let j = parse_json(&String::from_utf8_lossy(&out.stdout)).expect("valid doctor JSON");
    assert!(j.get("executed_targets").is_some());
    assert!(j.get("skipped_targets").is_some());
    assert!(j.get("tools").is_some());
    let s = j.to_json();
    assert!(s.contains("\"builtin_smt\""));
    assert!(s.contains("\"direct_wasm\""));
    assert!(s.contains("\"interp\""));
}

#[test]
fn grid_snap_example_proves_catches_bug_and_matches_4003_values() {
    let good_src = std::fs::read_to_string(example_path("examples/grid_snap_js_py/grid_snap.fg")).unwrap();
    let checked = check_source(&good_src).expect("grid_snap.fg typechecks");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "grid_snap.fg failed proof: {:?}", vrep.failures);

    for x in [-1_000_000i128, 1_000_000i128].into_iter().chain(-2000..=2000) {
        let got = eval_call(&checked, "snap_248", vec![Value::Int(x)]).unwrap();
        let expected = (x + 124).div_euclid(248) * 248;
        assert_eq!(got, Value::Int(expected), "mismatch at x={}", x);
    }

    let bug_src = std::fs::read_to_string(example_path("examples/grid_snap_js_py/grid_snap_bug.fg")).unwrap();
    let bug_checked = check_source(&bug_src).expect("grid_snap_bug.fg typechecks");
    let bug_vrep = verify_program(&bug_checked, SolverMode::Builtin);
    assert!(!bug_vrep.is_ok(), "grid_snap_bug.fg must be rejected by SMT prover");
}

#[test]
fn grid_snap_js_and_python_integration_scripts_run() {
    let bin = fang_bin();
    let dir = example_path("examples/grid_snap_js_py");

    let has_tool = |cmd: &str| {
        Command::new(cmd)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    };

    if has_tool("node") {
        let out = Command::new("node")
            .arg(dir.join("check_js.mjs"))
            .env("FANG_BIN", &bin)
            .output()
            .expect("run check_js.mjs");
        assert!(
            out.status.success(),
            "check_js.mjs failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains("4003/4003"));
    } else {
        if std::env::var_os("FANG_REQUIRE_ALL_TARGETS").is_some() {
            panic!("FANG_REQUIRE_ALL_TARGETS is set, but node is not available");
        }
        eprintln!("[FANG-SKIP] grid_snap_js_and_python_integration_scripts_run: node not found");
    }

    let py = ["python3", "python"].into_iter().find(|t| has_tool(t));
    if let Some(py_cmd) = py {
        let out = Command::new(py_cmd)
            .arg(dir.join("check_py.py"))
            .env("FANG_BIN", &bin)
            .output()
            .expect("run check_py.py");
        assert!(
            out.status.success(),
            "check_py.py failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    } else {
        if std::env::var_os("FANG_REQUIRE_ALL_TARGETS").is_some() {
            panic!("FANG_REQUIRE_ALL_TARGETS is set, but python3/python is not available");
        }
        eprintln!("[FANG-SKIP] grid_snap_js_and_python_integration_scripts_run: python not found");
    }
}
