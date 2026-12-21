use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use fang::bindgen::generate_bindings;
use fang::cert::{generate_certificate, verify_certificate};
use fang::json::parse_json;
use fang::prover::SolverMode;
use fang::repair::repair_source;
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
fn auto_repair_synthesizes_and_proves_preconditions() {
    let broken = r#"
pub fn bump(x: u8) -> u8 { x + 5 }
pub fn safe_ratio(a: f64, b: f64) -> f64 { a / b }
pub fn peek(buf: &[i64], idx: usize) -> i64 { buf[idx] }
pub fn root(x: f64) -> f64 { sqrt_f64(x) }
"#;
    let res = repair_source(broken, SolverMode::Builtin);
    assert!(res.repaired, "patched:\n{}", res.patched_source);
    assert_eq!(res.patches.len(), 4);
    assert_eq!(res.after_failed, 0);
    assert_eq!(res.after_unknown, 0);

    let tmp = std::env::temp_dir().join(format!("fang_repair_cli_{}.fg", std::process::id()));
    fs::write(&tmp, "pub fn add_ten(x: u8) -> u8 { x + 10 }\n").unwrap();

    let out = Command::new(fang_bin())
        .args(["repair", tmp.to_str().unwrap(), "--apply", "--format", "json"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(json.get("repaired").and_then(|v| v.as_bool()), Some(true));

    // Re-checking the applied file must now pass cleanly.
    let chk = Command::new(fang_bin())
        .args(["check", tmp.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(chk.status.success(), "{}", String::from_utf8_lossy(&chk.stderr));
    let _ = fs::remove_file(&tmp);
}

#[test]
fn proof_certificate_generates_verifies_and_detects_tampering() {
    let tmp_dir = std::env::temp_dir().join(format!("fang_cert_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    let fg_path = tmp_dir.join("mod.fg");
    let cert_path = tmp_dir.join("mod.cert.json");
    let original = "pub fn safe_inc(x: u8) -> u8 requires { x < 255 } { x + 1 }\n";
    fs::write(&fg_path, original).unwrap();

    let (files, checked) = check_file(&fg_path).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok());

    let cert_val = generate_certificate(
        fg_path.to_str().unwrap(),
        &files,
        &checked,
        &report,
        SolverMode::Builtin,
    );
    let cert_json = cert_val.to_json();
    fs::write(&cert_path, &cert_json).unwrap();

    // 1. Valid certificate verifies cleanly via lib and CLI.
    let v1 = verify_certificate(&cert_json).unwrap();
    assert_eq!(v1.get("valid").and_then(|v| v.as_bool()), Some(true));
    let cli_ok = Command::new(fang_bin())
        .args(["cert", "--verify", cert_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(cli_ok.status.success(), "{}", String::from_utf8_lossy(&cli_ok.stdout));

    // 2. Tampering `proved_vcs` in JSON must fail bundle_sha256 check.
    let tampered_json = cert_json.replace("\"proved_vcs\":1", "\"proved_vcs\":99");
    let v2 = verify_certificate(&tampered_json).unwrap();
    assert_eq!(v2.get("valid").and_then(|v| v.as_bool()), Some(false));

    // 3. Modifying 1 byte of the source file must fail file sha256 check.
    fs::write(&fg_path, original.replace("255", "254")).unwrap();
    let v3 = verify_certificate(&cert_json).unwrap();
    assert_eq!(v3.get("valid").and_then(|v| v.as_bool()), Some(false));

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn bindgen_exports_js_go_and_llm_tool_schema() {
    let entry = example_path("clamp.fg");
    let checked = check_source(&fs::read_to_string(&entry).unwrap()).unwrap();
    let out_dir = std::env::temp_dir().join(format!("fang_bindgen_v11_{}", std::process::id()));
    let _ = fs::remove_dir_all(&out_dir);

    for (lang, expected_ext) in [
        ("js", ".mjs"),
        ("js", ".d.ts"),
        ("js", ".wasm"),
        ("go", ".go"),
        ("go", ".h"),
        ("go", ".c"),
        ("schema", ".tools.json"),
    ] {
        let files = generate_bindings(&checked, &entry, lang, &out_dir)
            .unwrap_or_else(|e| panic!("bindgen {} failed: {}", lang, e));
        assert!(
            files.iter().any(|p| p.to_string_lossy().ends_with(expected_ext)),
            "bindgen {} missing {} in {:?}",
            lang,
            expected_ext,
            files
        );
    }

    let schema_raw = fs::read_to_string(out_dir.join("clamp.tools.json")).unwrap();
    let schema_json = parse_json(&schema_raw).unwrap();
    assert_eq!(
        schema_json.get("schema").and_then(|v| v.as_str()),
        Some("fang.tool-schema/v1")
    );
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn batch_ndjson_worker_handles_50_requests_fast() {
    let mut child = Command::new(fang_bin())
        .arg("batch")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn fang batch");

    let mut stdin = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());

    for i in 0..50 {
        let req = match i % 5 {
            0 => format!(r#"{{"id":{},"op":"ping"}}"#, i),
            1 => format!(
                r#"{{"id":{},"op":"check","source":"pub fn f(x: u8) -> u8 requires {{ x < 200 }} {{ x + 1 }}"}}"#,
                i
            ),
            2 => format!(
                r#"{{"id":{},"op":"repair","source":"pub fn f(x: u8) -> u8 {{ x + 2 }}"}}"#,
                i
            ),
            3 => format!(
                r#"{{"id":{},"op":"run","source":"fn main() {{ println(42); }}"}}"#,
                i
            ),
            _ => format!(
                r#"{{"id":{},"op":"cert","source":"pub fn f(x: i64, y: i64) -> i64 requires {{ y != 0 && y != -1 }} {{ x / y }}"}}"#,
                i
            ),
        };
        writeln!(stdin, "{}", req).unwrap();
        stdin.flush().unwrap();

        let mut line = String::new();
        let n = reader.read_line(&mut line).unwrap();
        assert!(n > 0, "unexpected EOF on batch request {}", i);
        let resp = parse_json(line.trim()).unwrap();
        assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "req {} failed: {}", i, line);
    }

    drop(stdin);
    let _ = child.wait();
}

#[test]
fn mcp_v3_10_tools_repair_cert_bindgen() {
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
        parse_json(resp.trim()).unwrap()
    };

    let _ = rpc(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"test","version":"1.1"}}}"#);

    let tools = rpc(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#);
    assert!(matches!(tools.get("result").and_then(|r| r.get("tools")), Some(fang::json::JsonValue::Array(a)) if a.len() == 11));

    let rep = rpc(r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"fang_repair","arguments":{"source":"pub fn inc(x: u8) -> u8 { x + 1 }"}}}"#);
    assert_eq!(rep.get("result").and_then(|r| r.get("isError")).and_then(|v| v.as_bool()), Some(false));

    let cert = rpc(r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"fang_cert","arguments":{"source":"pub fn inc(x: u8) -> u8 requires { x < 255 } { x + 1 }"}}}"#);
    assert_eq!(cert.get("result").and_then(|r| r.get("isError")).and_then(|v| v.as_bool()), Some(false));

    let out_dir = std::env::temp_dir().join(format!("fang_mcp_bg_{}", std::process::id()));
    let _ = fs::remove_dir_all(&out_dir);
    let bg_req = format!(
        r#"{{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{{"name":"fang_bindgen","arguments":{{"file":"{}","lang":"schema","output_dir":"{}"}}}}}}"#,
        example_path("clamp.fg").display().to_string().replace('\\', "\\\\"),
        out_dir.display().to_string().replace('\\', "\\\\")
    );
    let bg = rpc(&bg_req);
    assert_eq!(bg.get("result").and_then(|r| r.get("isError")).and_then(|v| v.as_bool()), Some(false));

    let _ = fs::remove_dir_all(&out_dir);
    drop(stdin);
    let _ = child.wait();
}
