use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use fang::backend::{Backend, CodegenOptions, TargetSpec};
use fang::backend_c::CBackend;
use fang::bindgen::generate_bindings;
use fang::cache::verify_program_cached;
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
fn v1_showcase_verifies_tests_and_runs_natively() {
    let entry = example_path("v1_showcase.fg");
    let (_, checked) = check_file(&entry).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "v1_showcase.fg failed: {:?}",
        report
            .failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );

    let out = Command::new(fang_bin())
        .args(["run", entry.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    assert!(stdout.contains("Fang v1.0.0 Showcase"), "stdout: {}", stdout);
    assert!(stdout.contains("2.5"), "stdout: {}", stdout);
    assert!(stdout.contains("42"), "stdout: {}", stdout);
}

#[test]
fn vec_and_f64_safety_proofs() {
    // pop() on empty Vec must be rejected
    let bad_pop = r#"
        pub fn bad() -> i64 {
            let mut v: Vec<i64> = vec_new();
            v.pop()
        }
    "#;
    let rep = verify_program(&check_source(bad_pop).unwrap(), SolverMode::Builtin);
    assert!(!rep.is_ok(), "pop on empty Vec must fail verification");

    // v[0] after push must be proved safe
    let good_vec = r#"
        pub fn good() -> i64 {
            let mut v: Vec<i64> = vec_new();
            v.push(7);
            v[0]
        }
    "#;
    let rep = verify_program(&check_source(good_vec).unwrap(), SolverMode::Builtin);
    assert!(rep.is_ok(), "v[0] after push failed: {:?}", rep.failures);

    // f64 div-by-zero must be rejected
    let bad_fdiv = "pub fn bad(a: f64, b: f64) -> f64 { a / b }";
    let rep = verify_program(&check_source(bad_fdiv).unwrap(), SolverMode::Builtin);
    assert!(!rep.is_ok(), "unguarded f64 division must fail");

    // sqrt_f64 on negative literal must be rejected
    let bad_sqrt = "pub fn bad() -> f64 { sqrt_f64(-1.0) }";
    let rep = verify_program(&check_source(bad_sqrt).unwrap(), SolverMode::Builtin);
    assert!(!rep.is_ok(), "negative sqrt_f64 must fail");
}

#[test]
fn borrow_checker_catches_move_and_mut_alias() {
    let uaf = r#"
        fn take(v: Vec<i64>) -> usize { v.len() }
        pub fn bad() -> usize {
            let v: Vec<i64> = vec_new();
            let a = take(v);
            let b = take(v);
            a + b
        }
    "#;
    let errs = check_source(uaf).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0260"), "expected E0260, got {:?}", errs);

    let alias = r#"
        fn swap_bufs(a: &mut [i64], b: &mut [i64]) {}
        pub fn bad() {
            let mut x: [i64; 2] = [1, 2];
            swap_bufs(x, x);
        }
    "#;
    let errs = check_source(alias).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0261"), "expected E0261, got {:?}", errs);
}

#[test]
fn incremental_cache_hits_on_second_run() {
    let checked = check_source(&fs::read_to_string(example_path("clamp.fg")).unwrap()).unwrap();
    let cache_file = std::env::temp_dir().join(format!("fang_cache_test_{}.cache", std::process::id()));
    let _ = fs::remove_file(&cache_file);

    let (r1, h1) = verify_program_cached(&checked, SolverMode::Builtin, &cache_file);
    assert!(r1.is_ok());
    assert_eq!(h1, 0);

    let (r2, h2) = verify_program_cached(&checked, SolverMode::Builtin, &cache_file);
    assert!(r2.is_ok());
    assert!(h2 >= 1, "expected cache hits on second run");
    let _ = fs::remove_file(&cache_file);
}

#[test]
fn c11_backend_and_bindgen_all_languages() {
    let entry = example_path("clamp.fg");
    let checked = check_source(&fs::read_to_string(&entry).unwrap()).unwrap();
    let c_src = CBackend.emit_source(
        &checked,
        &CodegenOptions {
            target: TargetSpec::Native,
            release: true,
            verified: true,
            emit_rs: None,
            output_path: PathBuf::from("clamp"),
        },
    );
    assert!(c_src.contains("#include <stdint.h>"));
    assert!(c_src.contains("int64_t __fang_fn_clamp("));

    let out_dir = std::env::temp_dir().join(format!("fang_bindgen_{}", std::process::id()));
    let _ = fs::remove_dir_all(&out_dir);
    for lang in ["c", "rust", "ts", "python"] {
        let files = generate_bindings(&checked, &entry, lang, &out_dir)
            .unwrap_or_else(|e| panic!("bindgen {} failed: {}", lang, e));
        assert!(!files.is_empty(), "bindgen {} produced no files", lang);
        for f in files {
            assert!(f.exists(), "missing bindgen artifact {}", f.display());
        }
    }
    let h_src = fs::read_to_string(out_dir.join("clamp.h")).unwrap();
    let bc_src = fs::read_to_string(out_dir.join("clamp.c")).unwrap();
    assert!(h_src.contains("int64_t clamp("), "header:\n{}", h_src);
    assert!(bc_src.contains("int64_t clamp("), "bindgen c:\n{}", bc_src);
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn lsp_stdio_diagnostics_and_symbols() {
    let mut child = Command::new(fang_bin())
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn fang lsp");

    let mut stdin = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());

    let send = |w: &mut std::process::ChildStdin, body: &str| {
        write!(w, "Content-Length: {}\r\n\r\n{}", body.len(), body).unwrap();
        w.flush().unwrap();
    };
    let recv = |r: &mut BufReader<std::process::ChildStdout>| -> fang::json::JsonValue {
        let mut len = 0usize;
        loop {
            let mut h = String::new();
            let n = r.read_line(&mut h).unwrap();
            assert!(n > 0, "unexpected EOF from fang lsp");
            let t = h.trim();
            if t.is_empty() {
                break;
            }
            if let Some(rest) = t.strip_prefix("Content-Length:") {
                len = rest.trim().parse().unwrap();
            }
        }
        let mut buf = vec![0u8; len];
        r.read_exact(&mut buf).unwrap();
        parse_json(&String::from_utf8(buf).unwrap()).unwrap()
    };

    send(&mut stdin, r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#);
    let init = recv(&mut reader);
    assert_eq!(
        init.get("result")
            .and_then(|r| r.get("serverInfo"))
            .and_then(|s| s.get("name"))
            .and_then(|v| v.as_str()),
        Some("fang-lsp")
    );

    send(
        &mut stdin,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///test.fg","text":"pub fn inc(x: u8) -> u8 { x + 1 }"}}}"#,
    );
    let diag = recv(&mut reader);
    assert_eq!(diag.get("method").and_then(|v| v.as_str()), Some("textDocument/publishDiagnostics"));

    send(
        &mut stdin,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/documentSymbol","params":{"textDocument":{"uri":"file:///test.fg"}}}"#,
    );
    let syms = recv(&mut reader);
    assert!(matches!(syms.get("result"), Some(fang::json::JsonValue::Array(a)) if a.len() == 1));

    send(&mut stdin, r#"{"jsonrpc":"2.0","id":3,"method":"shutdown"}"#);
    let _ = recv(&mut reader);
    send(&mut stdin, r#"{"jsonrpc":"2.0","method":"exit"}"#);
    drop(stdin);
    let _ = child.wait();
}

#[test]
fn cli_doctor_succeeds() {
    let out = Command::new(fang_bin()).arg("doctor").output().unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("rustc"));
    assert!(stdout.contains("stdlib"));
    assert!(stdout.contains("13 modules embedded"), "stdout: {}", stdout);
}

#[test]
fn cli_agent_setup_generates_universal_ai_files() {
    let tmp = std::env::temp_dir().join(format!("fang_agent_setup_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let out = Command::new(fang_bin())
        .args(["agent-setup", tmp.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));

    for rel in [
        "AGENTS.md",
        "CLAUDE.md",
        "GEMINI.md",
        ".mcp.json",
        "skills/fang/SKILL.md",
    ] {
        let p = tmp.join(rel);
        assert!(p.exists(), "missing generated file: {}", p.display());
    }
    let mcp_raw = fs::read_to_string(tmp.join(".mcp.json")).unwrap();
    let mcp_json = parse_json(&mcp_raw).unwrap();
    assert_eq!(
        mcp_json
            .get("mcpServers")
            .and_then(|s| s.get("fang"))
            .and_then(|f| f.get("command"))
            .and_then(|v| v.as_str()),
        Some("fang")
    );
    let _ = fs::remove_dir_all(&tmp);
}
