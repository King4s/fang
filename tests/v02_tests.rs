use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::json::parse_json;
use fang::prover::SolverMode;
use fang::{check_file, check_source, verify_program};

fn example_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(rel)
}

fn fang_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fang"))
}

#[test]
fn buffer_clamp_verifies_and_emits_get_unchecked_mut() {
    let src = fs::read_to_string(example_path("buffer_clamp.fg")).unwrap();
    let checked = check_source(&src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "buffer_clamp.fg failed: {:?}",
        report
            .failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );

    let rs = RustNativeBackend.emit_source(
        &checked,
        &CodegenOptions {
            target: TargetSpec::Native,
            release: false,
            verified: true,
            emit_rs: None,
            output_path: PathBuf::from("out.exe"),
        },
    );
    assert!(rs.contains("get_unchecked_mut"));
    assert!(rs.contains("get_unchecked"));
}

#[test]
fn checksum_verifies_and_rejects_unsafe_shift() {
    let src = fs::read_to_string(example_path("checksum.fg")).unwrap();
    let checked = check_source(&src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "checksum.fg failed: {:?}",
        report
            .failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );

    let bad_u8 = "pub fn bad_shift(b: u8) -> u8 { b << 8 }";
    let bad_checked = check_source(bad_u8).unwrap();
    let bad_report = verify_program(&bad_checked, SolverMode::Builtin);
    assert!(!bad_report.is_ok());
    assert!(bad_report
        .failures
        .iter()
        .any(|f| f.vc.kind.to_string() == "shift-bounds"));

    let bad_u64 = "pub fn bad_shift64(x: u64) -> u64 { x << 64 }";
    let bad64_checked = check_source(bad_u64).unwrap();
    let bad64_report = verify_program(&bad64_checked, SolverMode::Builtin);
    assert!(!bad64_report.is_ok());
    assert!(bad64_report
        .failures
        .iter()
        .any(|f| f.vc.kind.to_string() == "shift-bounds"));
}

#[test]
fn multi_file_import_verifies_and_runs() {
    let entry = example_path("multi_file/src/main.fg");
    let (files, checked) = check_file(&entry).unwrap();
    assert_eq!(files.len(), 2, "expected main.fg and math.fg loaded");
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok(), "multi_file failed: {:?}", report.failures);

    let out = fang::interp::run_main(&checked).unwrap();
    assert_eq!(out, vec!["Multi-file Fang result:", "42", "42"]);
}

#[test]
fn cli_check_json_returns_counterexample_and_fix_hint() {
    let out = Command::new(fang_bin())
        .args([
            "check",
            example_path("failing_demo.fg").to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json = parse_json(stdout.trim()).unwrap_or_else(|e| panic!("bad JSON: {}\n{}", e, stdout));
    assert_eq!(json.get("ok").and_then(|v| v.as_bool()), Some(false));
    let failures = match json.get("failures") {
        Some(fang::json::JsonValue::Array(a)) => a,
        other => panic!("expected failures array, got {:?}", other),
    };
    assert!(failures.len() >= 2);
    for f in failures {
        let hint = f.get("fix_hint").and_then(|v| v.as_str()).unwrap_or("");
        assert!(!hint.is_empty(), "expected non-empty fix_hint in {:?}", f);
    }
}

#[test]
fn cli_test_runner_native_and_interp() {
    for rel in ["buffer_clamp.fg", "checksum.fg", "multi_file/src/main.fg"] {
        let path = example_path(rel);
        let interp_out = Command::new(fang_bin())
            .args(["test", path.to_str().unwrap(), "--interp"])
            .output()
            .unwrap();
        assert!(
            interp_out.status.success(),
            "interp test failed for {}: {}",
            rel,
            String::from_utf8_lossy(&interp_out.stderr)
        );

        let native_out = Command::new(fang_bin())
            .args(["test", path.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            native_out.status.success(),
            "native test failed for {}: {}",
            rel,
            String::from_utf8_lossy(&native_out.stderr)
        );
    }
}

#[test]
fn mcp_stdio_end_to_end() {
    let mut child = Command::new(fang_bin())
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn fang mcp");

    let mut stdin = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());

    let mut rpc = |line: &str| -> fang::json::JsonValue {
        writeln!(stdin, "{}", line).unwrap();
        stdin.flush().unwrap();
        let mut resp = String::new();
        let n = reader.read_line(&mut resp).unwrap();
        assert!(n > 0, "unexpected EOF from fang mcp");
        parse_json(resp.trim()).unwrap_or_else(|e| panic!("invalid MCP JSON: {}\n{}", e, resp))
    };

    // 1. initialize
    let init = rpc(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"test","version":"1.0"}}}"#,
    );
    assert_eq!(
        init.get("result")
            .and_then(|r| r.get("serverInfo"))
            .and_then(|s| s.get("name"))
            .and_then(|v| v.as_str()),
        Some("fang")
    );

    // 2. tools/list
    let tools = rpc(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#);
    let tool_arr = match tools.get("result").and_then(|r| r.get("tools")) {
        Some(fang::json::JsonValue::Array(a)) => a,
        other => panic!("expected tools array, got {:?}", other),
    };
    assert_eq!(tool_arr.len(), 13);

    // 3. fang_check on valid source
    let ok_call = rpc(
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"fang_check","arguments":{"source":"pub fn inc(x: u8) -> u8 requires { x < 255 } { x + 1 }"}}}"#,
    );
    assert_eq!(
        ok_call
            .get("result")
            .and_then(|r| r.get("isError"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    // 4. fang_check on buggy source (must set isError: true + fix_hint)
    let bad_call = rpc(
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"fang_check","arguments":{"source":"pub fn inc(x: u8) -> u8 { x + 1 }"}}}"#,
    );
    assert_eq!(
        bad_call
            .get("result")
            .and_then(|r| r.get("isError"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );
    let text = match bad_call.get("result").and_then(|r| r.get("content")) {
        Some(fang::json::JsonValue::Array(a)) => a[0].get("text").and_then(|v| v.as_str()).unwrap(),
        other => panic!("expected content array, got {:?}", other),
    };
    assert!(text.contains("fix_hint"), "expected fix_hint in {}", text);

    // 5. fang_test on source with #[test]
    let test_call = rpc(
        r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"fang_test","arguments":{"source":"pub fn inc(x: u8) -> u8 requires { x < 255 } ensures { result == x + 1 } { x + 1 }\n#[test] fn t() { let y = inc(1); assert { y == 2 }; }"}}}"#,
    );
    assert_eq!(
        test_call
            .get("result")
            .and_then(|r| r.get("isError"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    // 6. fang_explain
    let explain_call = rpc(
        r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"fang_explain","arguments":{"source":"enum E { A, B }\npub fn f(x: i64) -> i64 { x }"}}}"#,
    );
    assert_eq!(
        explain_call
            .get("result")
            .and_then(|r| r.get("isError"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    // 7. fang_verify_fn
    let vfn_call = rpc(
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"fang_verify_fn","arguments":{"source":"pub fn ok_fn(x: u8) -> u8 requires { x < 255 } { x + 1 }\npub fn bad_fn(x: u8) -> u8 { x + 1 }","function":"ok_fn"}}}"#,
    );
    assert_eq!(
        vfn_call
            .get("result")
            .and_then(|r| r.get("isError"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    // 8. fang_stdlib_docs
    let std_call = rpc(
        r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"fang_stdlib_docs","arguments":{"module":"std/core.fg"}}}"#,
    );
    assert_eq!(
        std_call
            .get("result")
            .and_then(|r| r.get("isError"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );

    drop(stdin);
    let status = child.wait().unwrap();
    assert!(status.success());
}
