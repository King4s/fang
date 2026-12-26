use std::path::PathBuf;
use std::process::Command;

use fang::audit::audit_program;
use fang::backend::{CodegenOptions, RustNativeBackend, TargetSpec};
use fang::backend_c::CBackend;
use fang::json::parse_json;
use fang::proptest::run_prop_tests_with_config;
use fang::prover::{ProofOutcome, SolverMode};
use fang::{check_file, check_source, collect_hybrid_unproved_spans, verify_program};

fn fang_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fang"))
}

fn tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "fang_blood_{}_{}_{}",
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

#[test]
fn hybrid_fallback_keeps_only_unknown_checks_and_rejects_refuted() {
    // 1. Real Unknown VC from the built-in solver (variable Div + Mod + Mul identity).
    let src = "\
pub fn div_bound(x: i64, y: i64) -> i64
    requires { x >= 0 && x <= 100 && y >= 1 && y <= 100 }
    ensures { (x / y) * y + (x % y) == x }
{
    x / y
}
";
    let checked = check_source(src).unwrap_or_else(|e| panic!("check failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        !rep.failures.is_empty()
            && rep.failures.iter().all(|f| matches!(f.outcome, ProofOutcome::Unknown { .. })),
        "expected Unknown-only VCs for non-constant division, got {:?}",
        rep.failures
    );

    let spans = collect_hybrid_unproved_spans(&rep).expect("Unknown-only failures must succeed in hybrid mode");
    assert!(!spans.is_empty());

    // Also test per-op codegen with a specific Unknown span on a slice index + arithmetic op.
    let op_src = "\
pub fn mixed(b: &[i64], idx: usize) -> i64
    requires { b.len() >= 2 }
{
    let x = b[0];
    let y = b[idx];
    x + y
}
";
    let op_checked = check_source(op_src).unwrap();
    let op_rep = verify_program(&op_checked, SolverMode::Builtin);
    let y_fail = op_rep
        .failures
        .iter()
        .find(|f| f.vc.description.contains("index"))
        .expect("b[idx] should fail bounds check");
    let mut one_span = std::collections::HashSet::new();
    one_span.insert(y_fail.vc.span);

    let opts = CodegenOptions {
        target: TargetSpec::Native,
        release: false,
        verified: true,
        emit_rs: None,
        output_path: PathBuf::from("mixed.out"),
    };
    let rs = RustNativeBackend.emit_source_hybrid(&op_checked, &opts, &one_span);
    assert!(rs.contains("--hybrid: 1 unproved check(s) retained at runtime"), "rs:\n{}", rs);
    assert!(rs.contains("get_unchecked(0usize)"), "proved b[0] must stay unchecked:\n{}", rs);
    assert!(rs.contains("(b)[idx]"), "unproved b[idx] must keep runtime bounds check:\n{}", rs);

    let c_src = CBackend::try_emit_source_hybrid(&op_checked, false, false, one_span).unwrap();
    assert!(c_src.contains("(--hybrid: runtime checks retained on unproved ops)"), "c:\n{}", c_src);
    assert!(
        c_src.matches("index out of bounds").count() == 1,
        "only the single unproved b[idx] should emit a C11 bounds check:\n{}",
        c_src
    );

    // 2. Fail-closed: any Refuted VC must be rejected by hybrid mode.
    let bad_src = "pub fn bad(x: i64) -> i64 ensures { result > 0 } { x }";
    let bad_checked = check_source(bad_src).unwrap();
    let bad_rep = verify_program(&bad_checked, SolverMode::Builtin);
    assert!(
        collect_hybrid_unproved_spans(&bad_rep).is_err(),
        "Refuted VC must fail closed in hybrid mode"
    );

    let dir = tmp_dir("hybrid_cli");
    let bad_fg = dir.join("bad.fg");
    std::fs::write(&bad_fg, bad_src).unwrap();
    let out = Command::new(fang_bin())
        .args(["build", bad_fg.to_str().unwrap(), "--hybrid", "-o"])
        .arg(dir.join("bad.exe"))
        .output()
        .unwrap();
    assert!(!out.status.success(), "fang build --hybrid must abort on Refuted VC");

    // Verify CLI --hybrid succeeds on Unknown-only program.
    let unk_fg = dir.join("unk.fg");
    let unk_rs = dir.join("unk.exe");
    std::fs::write(&unk_fg, format!("{}\nfn main() {{ println(div_bound(12, 3)); }}\n", src)).unwrap();
    let ok_out = Command::new(fang_bin())
        .args(["build", unk_fg.to_str().unwrap(), "--hybrid", "--emit-rs", "-o"])
        .arg(&unk_rs)
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "fang build --hybrid failed on Unknown-only program:\n{}\n{}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let emitted_rs = dir.join("unk.generated.rs");
    assert!(
        emitted_rs.exists(),
        "expected emitted Rust file at {}",
        emitted_rs.display()
    );
    let emitted_src = std::fs::read_to_string(&emitted_rs).unwrap();
    assert!(
        emitted_src.contains("--hybrid: 1 unproved check(s) retained at runtime"),
        "emitted Rust missing hybrid marker:\n{}",
        emitted_src
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn prop_test_passes_valid_and_shrinks_pagination_bug() {
    let src = r#"
fn page_count_buggy(rows: i64, per_page: i64) -> i64 {
    rows / per_page
}

#[prop_test]
fn prop_mul_comm(a: i64, b: i64) -> bool
    requires { a >= -500 && a <= 500 && b >= -500 && b <= 500 }
{
    a * b == b * a
}

#[prop_test]
fn prop_slice_len_nonneg(xs: &[i64]) -> bool {
    xs.len() >= 0
}

#[prop_test]
fn prop_page_count_covers_all_rows(rows: i64, per_page: i64) -> bool
    requires { rows >= 0 && rows <= 1000 && per_page >= 1 && per_page <= 50 }
{
    page_count_buggy(rows, per_page) * per_page >= rows
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("check failed: {:?}", e));
    let results = run_prop_tests_with_config(&checked, 200, 42);
    assert_eq!(results.len(), 3);

    let comm = results.iter().find(|r| r.name == "prop_mul_comm").unwrap();
    assert!(comm.passed, "expected prop_mul_comm to pass: {:?}", comm);
    assert_eq!(comm.cases_run, 200);

    let sl = results.iter().find(|r| r.name == "prop_slice_len_nonneg").unwrap();
    assert!(sl.passed, "expected prop_slice_len_nonneg to pass: {:?}", sl);

    let pag = results.iter().find(|r| r.name == "prop_page_count_covers_all_rows").unwrap();
    assert!(!pag.passed, "pagination bug must be falsified");
    let rows_val: i64 = pag
        .counterexample
        .iter()
        .find(|(k, _)| k == "rows")
        .unwrap()
        .1
        .parse()
        .unwrap();
    let per_val: i64 = pag
        .counterexample
        .iter()
        .find(|(k, _)| k == "per_page")
        .unwrap()
        .1
        .parse()
        .unwrap();
    assert!(
        rows_val == 1 && per_val == 2,
        "expected shrunk minimal counterexample (rows=1, per_page=2), got rows={}, per_page={} (steps={})",
        rows_val, per_val, pag.shrink_steps
    );

    // Invalid #[prop_test] signatures must fail typecheck with E0265.
    let bad = "#[prop_test] fn bad() -> bool { true }";
    let errs = check_source(bad).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0265"), "errs: {:?}", errs);

    // Verify CLI `fang test --interp --format json` runs both #[test] and #[prop_test].
    let dir = tmp_dir("proptest_cli");
    let fg = dir.join("pt.fg");
    std::fs::write(
        &fg,
        "#[test]\nfn t1() { assert_eq!(2 + 2, 4); }\n\
         #[prop_test]\nfn p_add(a: i64, b: i64) -> bool requires { a >= -100 && a <= 100 && b >= -100 && b <= 100 } { a + b == b + a }\n",
    )
    .unwrap();
    let out = Command::new(fang_bin())
        .args(["test", fg.to_str().unwrap(), "--interp", "--format", "json"])
        .output()
        .unwrap();
    assert!(out.status.success(), "fang test failed: {}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&String::from_utf8_lossy(&out.stdout)).unwrap();
    assert_eq!(json.get("ok").and_then(|v| v.as_bool()), Some(true));
    let tests = match json.get("tests") {
        Some(fang::json::JsonValue::Array(a)) => a,
        other => panic!("expected tests array, got {:?}", other),
    };
    assert_eq!(tests.len(), 2);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn effects_pure_needs_and_audit_integration() {
    // 1. Valid #[pure], needs {}, needs { io }, needs { io, fs }, and legacy unannotated.
    let ok_src = r#"
#[pure]
pub fn add_pure(a: i64, b: i64) -> i64
    requires { a >= 0 && a < 100 && b >= 0 && b < 100 }
    ensures { result == a + b }
{
    a + b
}

pub fn sub_pure(a: i64, b: i64) -> i64
    needs {}
{
    a - b
}

fn log_msg(x: i64) needs { io } {
    println(x);
}

pub fn do_io(x: i64) needs { io } {
    log_msg(x);
}

pub fn do_both() needs { io, fs } {
    let s = fs_read("test.txt");
    println(s);
}

pub fn legacy_helper(x: i64) {
    println(x);
}
"#;
    let checked = check_source(ok_src).unwrap_or_else(|e| panic!("expected ok: {:?}", e));
    let rep = audit_program(&checked, SolverMode::Builtin);
    assert_eq!(rep.pure_pub_count, 2, "add_pure and sub_pure should be pure");
    assert!(
        rep.undeclared_effect_pub.iter().any(|n| n == "legacy_helper"),
        "legacy_helper should be flagged in strict audit as undeclared effect"
    );
    assert!(
        !rep.undeclared_effect_pub.iter().any(|n| n == "do_io"),
        "do_io declared needs {{ io }}"
    );

    // 2. Reject direct effect in #[pure] with E0271.
    let errs = check_source("#[pure]\nfn bad() { println(1); }").unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0271"), "errs: {:?}", errs);

    // 3. Reject transitive effect in #[pure] and needs {} with E0271.
    let errs = check_source("fn helper() { println(1); }\n#[pure]\nfn caller() { helper(); }").unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0271" && e.message.contains("helper")), "errs: {:?}", errs);

    let errs = check_source("fn rd() { let _ = fs_read(\"a\"); }\nfn caller() needs { io } { rd(); }").unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0271" && e.message.contains("fs")), "errs: {:?}", errs);

    // 4. Reject unknown capability & #[pure] + non-empty needs with E0270.
    let errs = check_source("fn bad() needs { net } {}").unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0270"), "errs: {:?}", errs);

    let errs = check_source("#[pure]\nfn bad() needs { io } {}").unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0270"), "errs: {:?}", errs);

    // 5. Self-hosted kernels are 100% pure in fang audit.
    let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("fang_core")
        .join("self_hosted.fg");
    let (_, sh_checked) = check_file(&entry).unwrap();
    let sh_rep = audit_program(&sh_checked, SolverMode::Builtin);
    assert_eq!(sh_rep.pure_pub_count, sh_rep.pub_fn_count);
    assert!(sh_rep.impure_pub_fns.is_empty());
}
