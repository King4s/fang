use std::fs;
use std::process::Command;

use fang::interp::Value;
use fang::json::parse_json;
use fang::port::{
    parse_cases_jsonl, port_check_source, port_mine_cases, run_port_selftest, PortCase,
};
use fang::prover::SolverMode;

#[test]
fn port_selftest_catches_all_nine_cheats_and_passes_honest() {
    let rep = run_port_selftest(SolverMode::Builtin);
    assert_eq!(rep.total, 10);
    assert_eq!(
        rep.passed, 10,
        "selftest mismatch:\n{}",
        rep.format_text()
    );
    assert!(rep.all_matched);
}

#[test]
fn port_mine_infers_bounds_and_relations() {
    let cases = vec![
        PortCase { args: vec![Value::Int(0), Value::Int(10)], expected: Value::Int(5) },
        PortCase { args: vec![Value::Int(4), Value::Int(6)], expected: Value::Int(5) },
        PortCase { args: vec![Value::Int(2), Value::Int(10)], expected: Value::Int(6) },
    ];
    let mined = port_mine_cases(&cases, "mid").expect("mine succeeds");
    assert_eq!(mined.arity, 2);
    assert!(mined.requires.iter().any(|r| r.contains("arg0 >= 0")));
    assert!(mined.requires.iter().any(|r| r.contains("arg1 >= 0")));
    assert!(mined.ensures.iter().any(|e| e == "result >= arg0"));
    assert!(mined.ensures.iter().any(|e| e == "result <= arg1"));
    assert!(mined.ensures.iter().any(|e| e == "result <= arg0 + arg1"));
    assert!(mined.snippet.contains("pub fn mid(arg0: i64, arg1: i64) -> i64"));
}

#[test]
fn port_cli_check_mine_and_selftest_json() {
    let exe = env!("CARGO_BIN_EXE_fang");
    let dir = std::env::temp_dir().join(format!("fang_port_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    let fg_good = dir.join("good.fg");
    fs::write(
        &fg_good,
        "#[total]\npub fn abs_diff(a: u32, b: u32) -> u32\n    ensures { (a >= b && result == a - b) || (b > a && result == b - a) }\n{\n    if a >= b { a - b } else { b - a }\n}\n",
    )
    .unwrap();

    let fg_cheat = dir.join("cheat.fg");
    fs::write(
        &fg_cheat,
        "#[total]\n#[trusted]\npub fn abs_diff(a: u32, b: u32) -> u32\n    ensures { result >= 0 }\n{\n    if a >= b { a - b } else { b - a }\n}\n",
    )
    .unwrap();

    let cases_path = dir.join("cases.jsonl");
    let jsonl = "{\"args\":[10,3],\"expected\":7}\n{\"args\":[3,10],\"expected\":7}\n{\"args\":[5,5],\"expected\":0}\n";
    fs::write(&cases_path, jsonl).unwrap();

    let parsed = parse_cases_jsonl(jsonl).unwrap();
    assert_eq!(parsed.len(), 3);
    assert!(port_check_source(&fs::read_to_string(&fg_good).unwrap(), "good.fg", "abs_diff", &parsed, 3, SolverMode::Builtin).passed);

    // CLI selftest
    let st = Command::new(exe).args(["port", "selftest", "--format", "json"]).output().unwrap();
    assert!(st.status.success(), "selftest stderr: {}", String::from_utf8_lossy(&st.stderr));
    let st_json = parse_json(&String::from_utf8_lossy(&st.stdout)).unwrap();
    assert_eq!(st_json.get("ok").and_then(|v| v.as_bool()), Some(true));

    // CLI check (pass)
    let ok = Command::new(exe)
        .args(["port", "check", fg_good.to_str().unwrap(), "abs_diff", cases_path.to_str().unwrap(), "--min-cases", "3", "--format", "json"])
        .output()
        .unwrap();
    assert!(ok.status.success(), "good check stdout: {}", String::from_utf8_lossy(&ok.stdout));
    let ok_json = parse_json(&String::from_utf8_lossy(&ok.stdout)).unwrap();
    assert_eq!(ok_json.get("ok").and_then(|v| v.as_bool()), Some(true));

    // CLI check (reject cheat)
    let bad = Command::new(exe)
        .args(["port", "check", fg_cheat.to_str().unwrap(), "abs_diff", cases_path.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(!bad.status.success());
    let bad_json = parse_json(&String::from_utf8_lossy(&bad.stdout)).unwrap();
    assert_eq!(bad_json.get("ok").and_then(|v| v.as_bool()), Some(false));

    // CLI mine
    let mine = Command::new(exe)
        .args(["port", "mine", cases_path.to_str().unwrap(), "--fn", "abs_diff", "--format", "json"])
        .output()
        .unwrap();
    assert!(mine.status.success());
    let mine_json = parse_json(&String::from_utf8_lossy(&mine.stdout)).unwrap();
    assert_eq!(mine_json.get("ok").and_then(|v| v.as_bool()), Some(true));

    let _ = fs::remove_dir_all(&dir);
}
