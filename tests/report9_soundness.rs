use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

use fang::check_source;
use fang::json::{parse_json, JsonValue};
use fang::port::{parse_cases_jsonl, port_check_source};
use fang::prover::SolverMode;

#[test]
fn report9_port_check_rejects_fractional_args_and_expectations() {
    let fg = "#[total]\n\
              pub fn identity(a: i64) -> i64\n\
                  ensures { result == a }\n\
              { a }\n";

    let bad_lines = [
        r#"{"args":[7],"expected":7.9}"#,
        r#"{"args":[7],"expected":-7.9}"#,
        r#"{"args":[-7],"expected":-7.9}"#,
        r#"{"args":[7.9],"expected":7}"#,
        r#"{"args":[-7.9],"expected":-7}"#,
        r#"{"args":[7.9],"expected":7.9}"#,
        r#"{"args":[7],"expected":7.0}"#,
    ];
    for line in bad_lines {
        let cases = parse_cases_jsonl(line).unwrap_or_else(|e| panic!("failed parsing {}: {}", line, e));
        let rep = port_check_source(fg, "identity.fg", "identity", &cases, 1, SolverMode::Builtin);
        assert!(!rep.passed, "expected failure for {}, got {:?}", line, rep);
        assert_eq!(rep.cases_passed, 0, "case should not pass for {}", line);
    }

    let ok_cases = parse_cases_jsonl("{\"args\":[7],\"expected\":7}\n{\"args\":[-7],\"expected\":-7}\n").unwrap();
    let ok_rep = port_check_source(fg, "identity.fg", "identity", &ok_cases, 2, SolverMode::Builtin);
    assert!(ok_rep.passed, "expected integer cases to pass: {:?}", ok_rep);

    // Malformed JSON numbers must fail to parse rather than truncating.
    assert!(parse_json("7.").is_err());
    assert!(parse_json("1e").is_err());

    // Exact CLI repro from Issue #8 (Report 9).
    let dir = std::env::temp_dir().join(format!("fang_report9_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let fg_path = dir.join("identity.fg");
    let dec_path = dir.join("decimal.jsonl");
    fs::write(&fg_path, fg).unwrap();
    fs::write(&dec_path, "{\"args\":[7],\"expected\":7.9}\n").unwrap();

    let exe = env!("CARGO_BIN_EXE_fang");
    let out = Command::new(exe)
        .args(["port", "check", fg_path.to_str().unwrap(), "identity", dec_path.to_str().unwrap(), "--min-cases", "1", "--format", "json"])
        .output()
        .unwrap();
    assert!(!out.status.success(), "CLI must exit non-zero for 7.9 expectation");
    let j = parse_json(&String::from_utf8_lossy(&out.stdout)).unwrap();
    assert_eq!(j.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(j.get("cases_passed").and_then(|v| match v { JsonValue::Int(n) => Some(*n), _ => None }), Some(0));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn report9_json_and_mcp_preserve_escaped_unicode_surrogate_pairs() {
    let parsed = parse_json(r#""A\ud83d\ude00B""#).expect("valid surrogate pair");
    assert_eq!(parsed, JsonValue::Str("A😀B".into()));
    let roundtrip = parse_json(&parsed.to_json()).expect("roundtrip parses");
    assert_eq!(roundtrip, JsonValue::Str("A😀B".into()));

    // Unpaired surrogates must be rejected, not silently dropped.
    assert!(parse_json(r#""A\ud83dB""#).is_err());
    assert!(parse_json(r#""A\ude00B""#).is_err());
    assert!(parse_json(r#""A\ud83d\u0041B""#).is_err());

    // Exact two ping requests from Issue #8 sent to `fang mcp`.
    let exe = env!("CARGO_BIN_EXE_fang");
    let mut child = Command::new(exe)
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn fang mcp");

    {
        let stdin = child.stdin.as_mut().unwrap();
        writeln!(stdin, r#"{{"jsonrpc":"2.0","id":"A\ud83d\ude00B","method":"ping"}}"#).unwrap();
        writeln!(stdin, "{{\"jsonrpc\":\"2.0\",\"id\":\"A😀B\",\"method\":\"ping\"}}").unwrap();
        stdin.flush().unwrap();
    }
    drop(child.stdin.take());

    let reader = BufReader::new(child.stdout.take().unwrap());
    let lines: Vec<String> = reader.lines().map(|l| l.unwrap()).collect();
    assert_eq!(lines.len(), 2, "expected 2 MCP responses, got {:?}", lines);

    let r1 = parse_json(&lines[0]).unwrap();
    let r2 = parse_json(&lines[1]).unwrap();
    assert_eq!(r1.get("id").and_then(|v| v.as_str()), Some("A😀B"));
    assert_eq!(r2.get("id").and_then(|v| v.as_str()), Some("A😀B"));

    let _ = child.wait();
}

#[test]
fn report9_borrow_if_branch_termination_semantics() {
    let src = "fn consume(v: Vec<i64>) -> usize { v.len() }\n\
               pub fn test_move(flag: bool) -> usize {\n\
                   let v: Vec<i64> = vec_new();\n\
                   if flag {\n\
                       return consume(v);\n\
                   }\n\
                   consume(v)\n\
               }\n";
    let _checked = check_source(src).expect("early-return branch must not poison else/after move");

    let bad = "fn consume(v: Vec<i64>) -> usize { v.len() }\n\
               pub fn test_double_move(flag: bool) -> usize {\n\
                   let v: Vec<i64> = vec_new();\n\
                   if flag {\n\
                       let _n = consume(v);\n\
                   }\n\
                   consume(v)\n\
               }\n";
    let errs = check_source(bad).expect_err("non-returning move branch must flag use-after-move");
    assert!(
        errs.iter().any(|d| d.code == "E0260"),
        "expected E0260 use-after-move, got {:?}",
        errs
    );
}
