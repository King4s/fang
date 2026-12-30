use std::fs;
use std::path::PathBuf;
use std::process::Command;

use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::prover::SolverMode;
use fang::{check_source, emit_all_smtlib2, run_interpreted, verify_program};

fn read_example(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("failed to read {}: {}", path.display(), e))
}

#[test]
fn positive_examples_verify() {
    for name in ["clamp.fg", "safe_slice.fg", "binary_search.fg"] {
        let src = read_example(name);
        let checked = check_source(&src).unwrap_or_else(|errs| {
            panic!("{} failed typecheck: {:?}", name, errs);
        });
        let report = verify_program(&checked, SolverMode::Builtin);
        assert!(
            report.is_ok(),
            "{} failed verification: {} failed, {} unknown: {:?}",
            name,
            report.failed,
            report.unknown,
            report
                .failures
                .iter()
                .map(|f| format!("{}: {:?} (goal: {})", f.vc.kind, f.outcome, f.vc.goal))
                .collect::<Vec<_>>()
        );
        assert!(report.total_vcs > 0, "{} should generate VCs", name);
    }
}

#[test]
fn failing_demo_is_rejected() {
    let src = read_example("failing_demo.fg");
    let checked = check_source(&src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(!report.is_ok());
    assert!(report.failed >= 2, "expected at least 2 failures, got {}", report.failed);
}

#[test]
fn rejects_u8_overflow() {
    let src = "pub fn inc(x: u8) -> u8 { x + 1 }";
    let checked = check_source(src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(!report.is_ok());
    assert!(report.failures.iter().any(|f| format!("{}", f.vc.kind) == "overflow-free"));
}

#[test]
fn rejects_div_by_zero() {
    let src = "pub fn div(a: i64, b: i64) -> i64 { a / b }";
    let checked = check_source(src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(!report.is_ok());
    assert!(report.failures.iter().any(|f| format!("{}", f.vc.kind) == "div-by-zero"));
}

#[test]
fn rejects_out_of_bounds_index() {
    let src = "pub fn get(buf: &[i64], i: usize) -> i64 { buf[i] }";
    let checked = check_source(src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(!report.is_ok());
    assert!(report.failures.iter().any(|f| format!("{}", f.vc.kind) == "bounds-check"));
}

#[test]
fn rejects_postcondition_violation_with_counterexample() {
    let src = r#"
        pub fn id(x: i64) -> i64
            requires { 0 <= x && x <= 10 }
            ensures { result > x }
        {
            x
        }
    "#;
    let checked = check_source(src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(!report.is_ok());
    assert!(matches!(
        &report.failures[0].outcome,
        fang::prover::ProofOutcome::Refuted { counterexample } if !counterexample.is_empty()
    ));
}

#[test]
fn total_fn_requires_decreases_clause() {
    let src = r#"
        #[total]
        pub fn loop_no_dec(n: i64) -> i64
            requires { n >= 0 }
        {
            let mut i: i64 = 0;
            while i < n
                invariant { i <= n }
            {
                i = i + 1;
            }
            i
        }
    "#;
    let errs = check_source(src).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0210"));
}

#[test]
fn rejects_non_decreasing_measure() {
    let src = r#"
        #[total]
        pub fn bad_dec(n: i64) -> i64
            requires { 0 <= n && n <= 100 }
        {
            let mut i: i64 = 0;
            while i < n
                invariant { 0 <= i && i <= n }
                decreases { n }
            {
                i = i + 1;
            }
            i
        }
    "#;
    let checked = check_source(src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(!report.is_ok());
    assert!(
        report
            .failures
            .iter()
            .any(|f| format!("{}", f.vc.kind) == "decreases-strictly")
    );
}

#[test]
fn verified_fn_cannot_call_unproved_fn() {
    let src = r#"
        #[unproved]
        fn helper(x: i64) -> i64 { x }

        pub fn caller(x: i64) -> i64 {
            helper(x)
        }
    "#;
    let errs = check_source(src).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0235"));
}

#[test]
fn interpreter_matches_expected_outputs() {
    let clamp_out = run_interpreted(&read_example("clamp.fg")).unwrap();
    assert_eq!(clamp_out, vec!["42", "10", "0", "75", "100"]);

    let slice_out = run_interpreted(&read_example("safe_slice.fg")).unwrap();
    assert_eq!(slice_out, vec!["10", "40", "45"]);

    let bsearch_out = run_interpreted(&read_example("binary_search.fg")).unwrap();
    assert_eq!(bsearch_out, vec!["15", "5"]);
}

#[test]
fn verified_vs_unproved_codegen_differs() {
    let src = read_example("safe_slice.fg");
    let checked = check_source(&src).unwrap();
    let backend = RustNativeBackend;

    let verified_rs = backend.emit_source(
        &checked,
        &CodegenOptions {
            target: TargetSpec::Native,
            release: false,
            verified: true,
            emit_rs: None,
            output_path: PathBuf::from("out.exe"),
        },
    );
    assert!(verified_rs.contains("get_unchecked"));
    assert!(verified_rs.contains("unchecked_add"));

    let unproved_rs = backend.emit_source(
        &checked,
        &CodegenOptions {
            target: TargetSpec::Native,
            release: false,
            verified: false,
            emit_rs: None,
            output_path: PathBuf::from("out.exe"),
        },
    );
    assert!(!unproved_rs.contains("get_unchecked"));
    assert!(!unproved_rs.contains("unchecked_add"));
}

#[test]
fn native_windows_exe_build_and_run() {
    let backend = RustNativeBackend;
    for (name, expected) in [
        ("clamp.fg", "42\n10\n0\n75\n100\n"),
        ("safe_slice.fg", "10\n40\n45\n"),
    ] {
        let src = read_example(name);
        let checked = check_source(&src).unwrap();
        let report = verify_program(&checked, SolverMode::Builtin);
        assert!(report.is_ok(), "{} must verify before native build", name);

        let ext = TargetSpec::Native.default_extension();
        let exe_name = if ext.is_empty() {
            format!("fang_it_{}_{}", name.replace('.', "_"), std::process::id())
        } else {
            format!("fang_it_{}_{}.{}", name.replace('.', "_"), std::process::id(), ext)
        };
        let out_path = std::env::temp_dir().join(exe_name);
        let art = backend
            .build(
                &checked,
                &CodegenOptions {
                    target: TargetSpec::Native,
                    release: false,
                    verified: true,
                    emit_rs: None,
                    output_path: out_path.clone(),
                },
            )
            .expect("native exe build should succeed");

        let run = Command::new(&art.output_path)
            .output()
            .expect("compiled binary should run");
        let _ = fs::remove_file(&art.output_path);

        assert!(run.status.success(), "{} exited with {}", name, run.status);
        let stdout = String::from_utf8_lossy(&run.stdout).replace("\r\n", "\n");
        assert_eq!(stdout, expected, "unexpected stdout for {}", name);
    }
}

#[test]
fn wasm32_cross_compile_produces_valid_module() {
    if !fang::backend::detect_installed_targets()
        .iter()
        .any(|t| t == "wasm32-unknown-unknown")
    {
        if std::env::var_os("CI").is_some()
            || std::env::var_os("FANG_REQUIRE_Z3").is_some()
            || std::env::var_os("FANG_REQUIRE_ALL_TARGETS").is_some()
        {
            panic!("wasm32-unknown-unknown target must be installed in CI or when FANG_REQUIRE_ALL_TARGETS is set");
        }
        eprintln!("[FANG-SKIP] wasm32_cross_compile_produces_valid_module: rustc target wasm32-unknown-unknown not installed (direct --backend wasm still tested separately; set FANG_REQUIRE_ALL_TARGETS=1 to fail)");
        return;
    }
    let src = read_example("clamp.fg");
    let checked = check_source(&src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok());

    let out_path = std::env::temp_dir().join(format!("fang_it_clamp_{}.wasm", std::process::id()));
    let backend = RustNativeBackend;
    let art = backend
        .build(
            &checked,
            &CodegenOptions {
                target: TargetSpec::Wasm32,
                release: true,
                verified: true,
                emit_rs: None,
                output_path: out_path.clone(),
            },
        )
        .expect("wasm32 build should succeed");

    let bytes = fs::read(&art.output_path).expect("wasm output should be readable");
    let _ = fs::remove_file(&art.output_path);
    assert!(bytes.len() > 8, "wasm module should be non-empty");
    assert_eq!(&bytes[0..4], b"\0asm", "wasm magic header mismatch");
}

#[test]
fn smtlib2_export_is_valid_structure() {
    let src = read_example("clamp.fg");
    let checked = check_source(&src).unwrap();
    let smt = emit_all_smtlib2(&checked);
    assert!(smt.contains("(set-logic QF_NIA)"));
    assert!(smt.contains("(check-sat)"));
    assert!(smt.contains("(declare-const "));
}
