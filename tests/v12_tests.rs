use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use fang::json::parse_json;
use fang::prover::SolverMode;
use fang::repair::repair_source;
use fang::stdlib;
use fang::witness::generate_witnesses;
use fang::{check_source, verify_program};

fn fang_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fang"))
}

#[test]
fn prover_ring_buffer_modulo_and_div_bounds() {
    // Ring-buffer indexing via `i % 16` should prove automatically with zero manual asserts!
    let src = r#"
pub fn ring_get(buf: &[i64], i: usize) -> i64
    requires { buf.len() == 16 }
{
    buf[i % 16]
}

pub fn div_bound(x: u8) -> u8
    ensures { result <= 25 }
{
    x / 10
}

pub fn mod_range(x: i64) -> i64
    requires { x >= 0 }
    ensures { 0 <= result && result < 8 }
{
    x % 8
}
"#;
    let checked = check_source(src).unwrap();
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "expected ring-buffer/div/mod bounds to prove, got: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );
}

#[test]
fn witness_confirms_runtime_crashes_and_emits_repro_test() {
    let src = r#"
pub fn bad_div(a: i64, b: i64) -> i64 { a / b }
pub fn bad_u8(x: u8) -> u8 { x + 1 }
"#;
    let entries = generate_witnesses(src, SolverMode::Builtin).unwrap();
    assert!(!entries.is_empty(), "expected counterexample witnesses");
    assert!(
        entries.iter().any(|w| w.confirmed_runtime_bug && w.repro_test.is_some()),
        "expected at least one confirmed runtime bug with repro_test: {:?}",
        entries
    );

    let tmp = std::env::temp_dir().join(format!("fang_witness_cli_{}.fg", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let out = Command::new(fang_bin())
        .args(["witness", tmp.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert!(
        matches!(json.get("confirmed_bugs"), Some(fang::json::JsonValue::Int(n)) if *n >= 1),
        "unexpected witness JSON: {}",
        String::from_utf8_lossy(&out.stdout)
    );
}

#[test]
fn repair_v2_fixes_cast_reverse_sub_and_caller_precondition() {
    let src = r#"
pub fn narrow(x: i64) -> u8 { x as u8 }
pub fn countdown(x: u8) -> u8 { 100 - x }
pub fn helper(d: i64) -> i64 requires { d != 0 && d != -1 } { 100 / d }
pub fn caller(d: i64) -> i64 { helper(d) }
"#;
    let res = repair_source(src, SolverMode::Builtin);
    assert!(
        res.repaired,
        "repair v2 failed ({} failed, {} unknown):\n{}",
        res.after_failed, res.after_unknown, res.patched_source
    );
    let checked = check_source(&res.patched_source).unwrap();
    assert!(verify_program(&checked, SolverMode::Builtin).is_ok());
}

#[test]
fn all_8_stdlib_modules_verify_cleanly() {
    let mods = stdlib::list_modules();
    assert_eq!(mods.len(), 13, "expected 13 embedded stdlib modules, got {:?}", mods);
    for name in mods {
        let src = stdlib::lookup(name).unwrap_or_else(|| panic!("missing stdlib {}", name));
        let checked =
            check_source(src).unwrap_or_else(|e| panic!("stdlib {} typecheck failed: {:?}", name, e));
        let rep = verify_program(&checked, SolverMode::Builtin);
        assert!(
            rep.is_ok(),
            "stdlib {} failed verification: {:?}",
            name,
            rep.failures
                .iter()
                .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn parallel_vc_verification_and_cli_bench_succeed() {
    // 20+ VCs triggers `std::thread::scope` parallel proving path.
    let mut src = String::new();
    for i in 0..20 {
        src.push_str(&format!(
            "pub fn f{i}(x: u8) -> u8 requires {{ x < 240 }} {{ x + {k} }}\n",
            i = i,
            k = (i % 10) + 1
        ));
    }
    let checked = check_source(&src).unwrap();
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(rep.is_ok());
    assert_eq!(rep.proved, 20);

    let out = Command::new(fang_bin())
        .args(["bench", "--format", "json"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let json = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert!(json.get("prove_ms").is_some());
    assert!(json.get("cached_prove_ms").is_some());
}

#[test]
fn mcp_11_tools_and_batch_witness_work() {
    // Batch witness op
    let mut batch = Command::new(fang_bin())
        .arg("batch")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut b_in = batch.stdin.take().unwrap();
    let mut b_out = BufReader::new(batch.stdout.take().unwrap());
    writeln!(
        b_in,
        r#"{{"id":1,"op":"witness","source":"pub fn bad(x: u8) -> u8 {{ x + 5 }}"}}"#
    )
    .unwrap();
    b_in.flush().unwrap();
    let mut line = String::new();
    b_out.read_line(&mut line).unwrap();
    let b_json = parse_json(line.trim()).unwrap();
    assert_eq!(b_json.get("ok").and_then(|v| v.as_bool()), Some(true));
    drop(b_in);
    let _ = batch.wait();

    // MCP fang_witness tool
    let mut mcp = Command::new(fang_bin())
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut m_in = mcp.stdin.take().unwrap();
    let mut m_out = BufReader::new(mcp.stdout.take().unwrap());
    let mut rpc = |msg: &str| {
        writeln!(m_in, "{}", msg).unwrap();
        m_in.flush().unwrap();
        let mut s = String::new();
        m_out.read_line(&mut s).unwrap();
        parse_json(s.trim()).unwrap()
    };
    let _ = rpc(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#);
    let list = rpc(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#);
    assert!(matches!(
        list.get("result").and_then(|r| r.get("tools")),
        Some(fang::json::JsonValue::Array(a)) if a.len() == 13
    ));
    let w = rpc(r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"fang_witness","arguments":{"source":"pub fn bad(a: i64, b: i64) -> i64 { a / b }"}}}"#);
    assert_eq!(w.get("result").and_then(|r| r.get("isError")).and_then(|v| v.as_bool()), Some(false));
    drop(m_in);
    let _ = mcp.wait();
}

#[test]
fn result_f64_compiles_natively() {
    let src = r#"import "std/core.fg";

#[total]
pub fn safe_div(a: f64, b: f64) -> Result<f64, i64> {
    if b == 0.0 {
        return Result::<f64, i64>::Err(1);
    }
    Result::<f64, i64>::Ok(a / b)
}

fn main() {
    match safe_div(10.0, 4.0) {
        Result::Ok(v) => { println(v); }
        Result::Err(e) => { println(e); }
    }
}
"#;
    let tmp = std::env::temp_dir().join(format!("fang_res_f64_{}.fg", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let out = Command::new(fang_bin())
        .args(["run", tmp.to_str().unwrap()])
        .output()
        .unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "fang run failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("2.5"), "unexpected stdout: {}", stdout);
}

#[test]
fn eval_scorecard_is_deterministic_and_diffs_cleanly() {
    let sc1 = fang::eval::run_scorecard();
    let sc2 = fang::eval::run_scorecard();
    assert_eq!(sc1.proof_passed, sc2.proof_passed);
    assert_eq!(sc1.proof_total, 20);
    assert_eq!(sc1.repair_passed, sc2.repair_passed);
    assert_eq!(sc1.repair_total, 15);
    assert_eq!(sc1.witness_confirmed, sc2.witness_confirmed);
    assert_eq!(sc1.witness_total, 5);
    assert_eq!(sc1.fuzz_proved, sc2.fuzz_proved);
    assert_eq!(sc1.fuzz_rejected, sc2.fuzz_rejected);
    assert_eq!(sc1.soundness_bugs, 0);
    assert_eq!(sc2.soundness_bugs, 0);

    let tmp_hist = std::env::temp_dir().join(format!("fang_eval_hist_{}.jsonl", std::process::id()));
    let _ = std::fs::remove_file(&tmp_hist);
    let rec = Command::new(fang_bin())
        .args(["eval", "--record", tmp_hist.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(rec.status.success(), "{}", String::from_utf8_lossy(&rec.stderr));
    let j = parse_json(String::from_utf8_lossy(&rec.stdout).trim()).unwrap();
    assert_eq!(j.get("schema").and_then(|v| v.as_str()), Some("fang.scorecard/v1"));

    let cmp = Command::new(fang_bin())
        .args(["eval", "--compare", tmp_hist.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(cmp.status.success(), "{}", String::from_utf8_lossy(&cmp.stderr));
    let text = String::from_utf8_lossy(&cmp.stdout);
    assert!(text.contains("vs."), "expected comparison header, got:\n{}", text);
    let _ = std::fs::remove_file(&tmp_hist);
}

#[test]
fn short_circuit_and_square_nonneg_prove() {
    let src = r#"
pub fn has_match(buf: &[i64], i: usize, target: i64) -> bool {
    i < buf.len() && buf[i] == target
}
pub fn div_guard(a: i64, b: i64) -> bool
    requires { a > -9223372036854775807 }
{
    b != 0 && b != -1 && (a / b) > 0
}
pub fn or_guard(b: i64, a: i64) -> bool
    requires { a > -9223372036854775807 }
{
    b == 0 || b == -1 || (a / b) >= 0
}
pub fn pow2(x: u64) -> bool {
    x > 0 && (x & (x - 1)) == 0
}
pub fn sq_nonneg(x: i64) -> i64
    requires { x >= -1000 && x <= 1000 }
    ensures { result >= 0 }
{
    x * x
}
"#;
    let checked = check_source(src).unwrap();
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(rep.is_ok(), "failures: {:?}", rep.failures);
}

#[test]
fn repair_v3_fixes_offset_expr_divisor_and_missing_decreases() {
    let cases = [
        "pub fn f(buf: &[i64], i: usize) -> i64 { buf[i + 1] }",
        "pub fn f(a: i64, b: i64) -> i64 { a / (b + 1) }",
        "#[total]\npub fn f(n: i64) -> i64 requires { n >= 0 } { let mut i: i64 = 0; while i < n invariant { i >= 0 && i <= n } { i = i + 1; } i }",
    ];
    for src in cases {
        let res = repair_source(src, SolverMode::Builtin);
        assert!(
            res.repaired,
            "repair v3 failed:\nsrc:\n{}\npatched:\n{}\ndiags:{:?}",
            src, res.patched_source, res.diagnostics
        );
    }
}

#[test]
fn stdlib_encoding_and_fixed_verify_and_run() {
    let src = r#"import "std/encoding.fg";
import "std/fixed.fg";

fn main() {
    let packed = pack_be_u16(0x12, 0x34);
    let nib = hex_nibble_to_ascii(10);
    let d = is_ascii_digit(53);
    let h = is_ascii_hex(70);
    let a = q16_from_int(3);
    let b = q16_from_int(4);
    let prod = q16_mul(a, b);
    let sum_i = q16_to_int(q16_add(a, b));
    let cl = q16_clamp(200, 0, 100);
    println(packed);
    println(nib);
    println(d);
    println(h);
    println(prod);
    println(sum_i);
    println(cl);
}
"#;
    let tmp = std::env::temp_dir().join(format!("fang_std_ef_{}.fg", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let (files, checked) = fang::check_file(&tmp).unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert_eq!(files.len(), 3);
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(rep.is_ok(), "failures: {:?}", rep.failures);
    let out = fang::interp::run_main(&checked).unwrap();
    assert_eq!(out, vec!["4660", "97", "true", "true", "786432", "7", "100"]);
}
