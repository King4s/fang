use std::fs;
use std::path::PathBuf;
use std::process::Command;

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
fn buffer_clamp_proves_full_forall_postcondition() {
    let src = fs::read_to_string(example_path("buffer_clamp.fg")).unwrap();
    let checked = check_source(&src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "buffer_clamp.fg forall proof failed: {:?}",
        report
            .failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );

    let out = Command::new(fang_bin())
        .args(["run", example_path("buffer_clamp.fg").to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    assert_eq!(stdout, "Clamped buffer:\n0\n50\n100\n");
}

#[test]
fn option_search_verifies_stdlib_enum_match_mul_and_struct_mut() {
    let entry = example_path("option_search.fg");
    let (files, checked) = check_file(&entry).unwrap();
    assert!(files.len() >= 3, "expected option_search.fg + std/option + std/math");
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "option_search.fg failed: {:?}",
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
    assert_eq!(
        stdout,
        "Rectangle area 120x40:\n4800\nIndex of 42:\n2\nIndex of 777 (missing -> 999):\n999\nBumped counter (5, limit 10):\n6\n"
    );

    let test_out = Command::new(fang_bin())
        .args(["test", entry.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        test_out.status.success(),
        "{}",
        String::from_utf8_lossy(&test_out.stderr)
    );
}

#[test]
fn stdlib_slice_verifies_cleanly() {
    let src = r#"
        import "std/slice.fg";
        fn main() {
            let mut a: [i64; 3] = [1, 2, 3];
            slice_fill_i64(a, 7);
            println(slice_at_i64(a, 1));
        }
    "#;
    let tmp = std::env::temp_dir().join(format!("fang_std_slice_{}.fg", std::process::id()));
    fs::write(&tmp, src).unwrap();
    let res = check_file(&tmp);
    let _ = fs::remove_file(&tmp);
    let (_, checked) = res.unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "std/slice.fg failed: {:?}",
        report
            .failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );
}

#[test]
fn mccarthy_array_read_after_write_proves() {
    let src = r#"
        pub fn test_raw() {
            let mut buf: [i64; 3] = [0, 0, 0];
            buf[0] = 10;
            buf[1] = 20;
            assert { buf[0] == 10 && buf[1] == 20 };
        }
    "#;
    let checked = check_source(src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "McCarthy array test failed: {:?}",
        report
            .failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );
}

#[test]
fn rejects_unbounded_nonlinear_mul() {
    let src = "pub fn bad_mul(a: u32, b: u32) -> u32 { a * b }";
    let checked = check_source(src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(!report.is_ok());
}

#[test]
fn rejects_broken_forall_postcondition() {
    let src = r#"
        #[total]
        pub fn bad_fill(buf: &mut [i64])
            ensures { forall k in 0..buf.len() { buf[k] == 42 } }
        {
            for i in 0..buf.len()
                invariant { forall k in 0..i { buf[k] == 0 } }
            {
                buf[i] = 0;
            }
        }
    "#;
    let checked = check_source(src).unwrap();
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(!report.is_ok());
}

#[test]
fn rejects_non_exhaustive_match() {
    let src = r#"
        enum Color { Red, Green, Blue }
        fn code(c: Color) -> i64 {
            match c {
                Color::Red => 1,
                Color::Green => 2,
            }
        }
    "#;
    let errs = check_source(src).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0244"), "got {:?}", errs);
}

#[test]
fn rejects_mutual_recursion_in_total_fn() {
    let src = r#"
        #[total]
        fn even(n: i64) -> bool { if n == 0 { true } else { odd(n - 1) } }
        #[total]
        fn odd(n: i64) -> bool { if n == 0 { false } else { even(n - 1) } }
    "#;
    let errs = check_source(src).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0234"), "got {:?}", errs);
}

#[test]
fn cli_explain_json_works() {
    let out = Command::new(fang_bin())
        .args([
            "explain",
            example_path("option_search.fg").to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json = parse_json(stdout.trim()).unwrap();
    assert_eq!(json.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert!(json.get("structs").is_some());
    assert!(json.get("enums").is_some());
    assert!(json.get("functions").is_some());
}

#[test]
fn calculator_verifies_and_passes_tests() {
    let entry = example_path("calculator/src/main.fg");
    let (files, checked) = check_file(&entry).unwrap();
    assert!(files.len() >= 4, "expected calculator modules + std/math.fg");
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "calculator failed verification: {:?}",
        report
            .failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );
    assert!(report.proved >= 90);

    let test_out = Command::new(fang_bin())
        .args(["test", entry.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        test_out.status.success(),
        "{}",
        String::from_utf8_lossy(&test_out.stderr)
    );
}
