use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use fang::audit::audit_program;
use fang::audit_extra::{check_uniqueness, run_contract_mutations, UniquenessStatus};
use fang::bindgen::generate_bindings;
use fang::interp::{eval_call, Value};
use fang::json::{parse_json, JsonValue};
use fang::prover::SolverMode;
use fang::{check_file, verify_program};

fn fang_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fang"))
}

fn tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "fang_next_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn lsp_frame(json: &str) -> String {
    format!("Content-Length: {}\r\n\r\n{}", json.len(), json)
}

#[test]
fn lsp_codelens_and_enriched_hover_end_to_end() {
    let src = "\
#[total]
#[pure]
#[no_alloc]
#[no_recursion]
pub fn ok_add(x: u8) -> u8
    requires { x < 200 }
    ensures { result == x + 1 }
{
    x + 1
}

pub fn bad_fn(x: i64) -> i64
    ensures { result > 0 }
{
    x
}
";
    let init = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#;
    let did_open = JsonValue::obj(vec![
        ("jsonrpc", JsonValue::Str("2.0".into())),
        ("method", JsonValue::Str("textDocument/didOpen".into())),
        (
            "params",
            JsonValue::obj(vec![(
                "textDocument",
                JsonValue::obj(vec![
                    ("uri", JsonValue::Str("file:///test.fg".into())),
                    ("languageId", JsonValue::Str("fang".into())),
                    ("version", JsonValue::Int(1)),
                    ("text", JsonValue::Str(src.into())),
                ]),
            )]),
        ),
    ])
    .to_json();
    let codelens = r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/codeLens","params":{"textDocument":{"uri":"file:///test.fg"}}}"#;
    let hover = r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///test.fg"},"position":{"line":4,"character":0}}}"#;
    let shutdown = r#"{"jsonrpc":"2.0","id":4,"method":"shutdown"}"#;
    let exit = r#"{"jsonrpc":"2.0","method":"exit"}"#;

    let mut payload = String::new();
    for m in [init, &did_open, codelens, hover, shutdown, exit] {
        payload.push_str(&lsp_frame(m));
    }

    let mut child = Command::new(fang_bin())
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(payload.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);

    assert!(stdout.contains("\"codeLensProvider\""), "missing codeLensProvider:\n{}", stdout);
    assert!(stdout.contains("✓"), "missing verified CodeLens checkmark:\n{}", stdout);
    assert!(stdout.contains("✗"), "missing failed CodeLens cross:\n{}", stdout);
    assert!(stdout.contains("[total, pure, no_alloc, no_recursion]"), "missing attrs in CodeLens:\n{}", stdout);
    assert!(stdout.contains("**Effects**: pure"), "missing effects in hover:\n{}", stdout);
    assert!(stdout.contains("1 requires, 1 ensures"), "missing contract counts in hover:\n{}", stdout);
}

#[test]
fn bench_per_function_and_compare_regression_detection() {
    let dir = tmp_dir("bench_cmp");
    let base_fg = dir.join("base.fg");
    let head_fg = dir.join("head.fg");
    let base_json = dir.join("base.json");
    let head_json = dir.join("head.json");

    let ok_src = "\
#[total]
pub fn clamp_u8(x: u8) -> u8
    ensures { result <= 100 }
{
    if x > 100 { 100 } else { x }
}
";
    let bad_src = "\
#[total]
pub fn clamp_u8(x: u8) -> u8
    ensures { result <= 100 }
{
    x
}
";
    std::fs::write(&base_fg, ok_src).unwrap();
    std::fs::write(&head_fg, bad_src).unwrap();

    let b_out = Command::new(fang_bin())
        .args(["bench", base_fg.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(b_out.status.success());
    let b_str = String::from_utf8_lossy(&b_out.stdout).to_string();
    let b_doc = parse_json(&b_str).unwrap();
    match b_doc.get("functions") {
        Some(JsonValue::Array(arr)) => assert_eq!(arr.len(), 1),
        other => panic!("expected functions array in bench JSON, got {:?}", other),
    }
    std::fs::write(&base_json, &b_str).unwrap();

    // Same report vs itself -> OK (exit 0)
    let eq_out = Command::new(fang_bin())
        .args(["bench", "--compare", base_json.to_str().unwrap(), base_json.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(eq_out.status.success());
    let eq_doc = parse_json(&String::from_utf8_lossy(&eq_out.stdout)).unwrap();
    assert_eq!(eq_doc.get("has_proof_regression").and_then(|v| v.as_bool()), Some(false));

    // Regressed proof -> exit 1
    let h_out = Command::new(fang_bin())
        .args(["bench", head_fg.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(h_out.status.success());
    std::fs::write(&head_json, &h_out.stdout).unwrap();

    let regr_out = Command::new(fang_bin())
        .args(["bench", "--compare", base_json.to_str().unwrap(), head_json.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(!regr_out.status.success(), "proof regression must exit 1");
    let regr_doc = parse_json(&String::from_utf8_lossy(&regr_out.stdout)).unwrap();
    assert_eq!(regr_doc.get("has_proof_regression").and_then(|v| v.as_bool()), Some(true));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn agent_policy_gate_proves_one_liners_zero_survivors_and_exports_schema() {
    let path = Path::new("examples/agent_policy_gate.fg");
    let (_, checked) = check_file(path).expect("agent_policy_gate.fg should check");
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(rep.is_ok(), "agent_policy_gate.fg failed: {:?}", rep.failures);

    let audit = audit_program(&checked, SolverMode::Builtin);
    assert!(audit.is_strict_clean(), "agent_policy_gate.fg must be strict clean");
    assert_eq!(audit.pure_pub_count, 5);

    let uniq = check_uniqueness(&checked, SolverMode::Builtin);
    assert_eq!(uniq.len(), 5);
    for u in &uniq {
        assert!(
            matches!(u.status, UniquenessStatus::OneLiner),
            "expected OneLiner for {}, got {:?}",
            u.function,
            u.status
        );
    }

    let mrep = run_contract_mutations(&checked, SolverMode::Builtin);
    assert!(
        mrep.survived.is_empty(),
        "expected 0 surviving mutants on agent_policy_gate.fg, got {:?}",
        mrep.survived
    );

    // Runtime checks
    assert_eq!(
        eval_call(&checked, "can_write_file", vec![Value::Bool(false), Value::Bool(true), Value::Bool(false)]).unwrap(),
        Value::Bool(false)
    );
    assert_eq!(
        eval_call(&checked, "can_write_file", vec![Value::Bool(true), Value::Bool(true), Value::Bool(false)]).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        eval_call(
            &checked,
            "can_spend_step",
            vec![Value::Int(450), Value::Int(100), Value::Int(500), Value::Int(2), Value::Int(10)]
        )
        .unwrap(),
        Value::Bool(false)
    );
    assert_eq!(
        eval_call(
            &checked,
            "can_spend_step",
            vec![Value::Int(400), Value::Int(100), Value::Int(500), Value::Int(9), Value::Int(10)]
        )
        .unwrap(),
        Value::Bool(true)
    );

    // Export LLM tool JSON schema
    let dir = tmp_dir("policy_schema");
    let files = generate_bindings(&checked, path, "schema", &dir).expect("bindgen schema");
    assert!(!files.is_empty());
    let _ = std::fs::remove_dir_all(&dir);
}
