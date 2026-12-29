use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::interp::eval_call;
use fang::interp::Value;
use fang::prover::SolverMode;
use fang::{check_source, verify_program};
use std::fs;
use std::process::Command;

#[test]
fn issue2_idea6_old_in_ensures_and_caller_propagation() {
    let good = "\
        #[total]\n\
        pub fn inc_first(a: &mut [i64])\n\
            requires { a.len() >= 1 && a[0] < 1000 }\n\
            ensures { a[0] == old(a[0]) + 1 }\n\
        {\n\
            a[0] = a[0] + 1;\n\
        }\n\n\
        #[total]\n\
        pub fn caller() -> i64\n\
            ensures { result == 11 }\n\
        {\n\
            let mut buf: [i64; 2] = [10, 20];\n\
            inc_first(&mut buf);\n\
            buf[0]\n\
        }\n";
    let checked = check_source(good).expect("old(a[0]) must typecheck");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "old(a[0]) failed proof: {:?}", vrep.failures);
    assert_eq!(eval_call(&checked, "caller", vec![]).unwrap(), Value::Int(11));

    // False postcondition using old(...) must fail proof.
    let bad = "\
        #[total]\n\
        pub fn bad_inc(a: &mut [i64])\n\
            requires { a.len() >= 1 && a[0] < 1000 }\n\
            ensures { a[0] == old(a[0]) + 2 }\n\
        {\n\
            a[0] = a[0] + 1;\n\
        }\n";
    let bad_checked = check_source(bad).expect("parses");
    assert!(!verify_program(&bad_checked, SolverMode::Builtin).is_ok());

    // old(...) outside ensures must be rejected by typechecker (E0248).
    let illegal = "pub fn f(x: i64) -> i64 requires { old(x) == x } { x }";
    let errs = check_source(illegal).expect_err("old outside ensures must fail");
    assert!(errs.iter().any(|d| d.code == "E0248"), "{:?}", errs);
}

#[test]
fn issue2_idea7_function_decreases_verified_recursion() {
    let good = "\
        #[total]\n\
        pub fn sum_to(n: u32) -> u32\n\
            requires { n <= 100 }\n\
            ensures { result <= n * 100 }\n\
            decreases { n }\n\
        {\n\
            if n == 0 { 0 } else { n + sum_to(n - 1) }\n\
        }\n\n\
        #[total]\n\
        pub fn gcd(a: u32, b: u32) -> u32\n\
            decreases { b }\n\
        {\n\
            if b == 0 { a } else { gcd(b, a % b) }\n\
        }\n\n\
        pub fn main() {\n\
            println(sum_to(10));\n\
            println(gcd(48, 18));\n\
        }\n";
    let checked = check_source(good).expect("recursive fn with decreases must typecheck");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "recursive fn failed proof: {:?}", vrep.failures);
    assert_eq!(eval_call(&checked, "sum_to", vec![Value::Int(10)]).unwrap(), Value::Int(55));
    assert_eq!(eval_call(&checked, "gcd", vec![Value::Int(48), Value::Int(18)]).unwrap(), Value::Int(6));

    // Native Rust execution check.
    let dir = std::env::temp_dir().join(format!("fang_rec_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let ext = TargetSpec::Native.default_extension();
    let exe = dir.join(if ext.is_empty() { "rec".into() } else { format!("rec.{}", ext) });
    let art = RustNativeBackend
        .build(
            &checked,
            &CodegenOptions { target: TargetSpec::Native, release: false, verified: true, emit_rs: None, output_path: exe },
        )
        .expect("build recursive native binary");
    let out = Command::new(&art.output_path).output().expect("run recursive binary");
    assert!(out.status.success());
    let nums: Vec<&str> = std::str::from_utf8(&out.stdout).unwrap().lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    assert_eq!(nums, vec!["55", "6"]);
    let _ = fs::remove_dir_all(&dir);

    // Non-decreasing measure must fail proof.
    let non_dec = "\
        #[total]\n\
        pub fn spin(n: u32) -> u32\n\
            decreases { n }\n\
        {\n\
            if n == 0 { 0 } else { spin(n) }\n\
        }\n";
    assert!(!verify_program(&check_source(non_dec).unwrap(), SolverMode::Builtin).is_ok());

    // Negative measure at entry must fail proof.
    let neg_dec = "\
        #[total]\n\
        pub fn bad_neg(n: i32) -> i32\n\
            decreases { n }\n\
        {\n\
            if n <= 0 { 0 } else { bad_neg(n - 1) }\n\
        }\n";
    assert!(!verify_program(&check_source(neg_dec).unwrap(), SolverMode::Builtin).is_ok());

    // Unmeasured recursion in #[total] must still be rejected (E0234).
    let unmeasured = "#[total] pub fn boom(n: u32) -> u32 { if n == 0 { 0 } else { boom(n - 1) } }";
    let errs = check_source(unmeasured).expect_err("unmeasured recursion must fail");
    assert!(errs.iter().any(|d| d.code == "E0234"), "{:?}", errs);
}

#[test]
fn issue2_idea8_exists_quantifier() {
    let good = "\
        #[total]\n\
        pub fn contains_check(a: &[i64], target: i64) -> bool\n\
            requires { a.len() == 3 }\n\
            ensures { !result || (exists i in 0..a.len() { a[i] == target }) }\n\
        {\n\
            if a[0] == target { return true; }\n\
            if a[1] == target { return true; }\n\
            if a[2] == target { return true; }\n\
            false\n\
        }\n\n\
        #[total]\n\
        pub fn witness_from_exists(a: &[i64]) -> i64\n\
            requires { a.len() >= 1 && (exists i in 0..a.len() { a[i] == 42 }) }\n\
            ensures { !(forall j in 0..a.len() { a[j] != 42 }) }\n\
        {\n\
            a[0]\n\
        }\n";
    let checked = check_source(good).expect("exists must typecheck");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "exists failed proof: {:?}", vrep.failures);

    // False existential postcondition must be rejected.
    let bad = "\
        #[total]\n\
        pub fn lie(a: &[i64]) -> bool\n\
            requires { a.len() == 2 && a[0] == 1 && a[1] == 2 }\n\
            ensures { exists i in 0..a.len() { a[i] == 99 } }\n\
        {\n\
            true\n\
        }\n";
    assert!(!verify_program(&check_source(bad).unwrap(), SolverMode::Builtin).is_ok());

    // exists outside contract/spec must be rejected (E0247).
    let illegal = "pub fn f(a: &[i64]) -> bool { exists i in 0..a.len() { a[i] == 0 } }";
    let errs = check_source(illegal).expect_err("exists outside spec must fail");
    assert!(errs.iter().any(|d| d.code == "E0247"), "{:?}", errs);
}
