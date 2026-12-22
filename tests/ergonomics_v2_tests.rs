use std::fs;
use std::path::Path;
use std::process::Command;

use fang::bindgen::generate_bindings;
use fang::interp::run_tests;
use fang::prover::SolverMode;
use fang::{check_file, check_source, run_interpreted, verify_program};

#[test]
fn fix1_and_fix2_byte_strings_and_references() {
    let src = r#"
#[total]
pub fn starts_with_get(buf: &[u8]) -> bool
    requires { buf.len() <= 4096 }
{
    if buf.len() < 4 {
        return false;
    }
    buf[0] == b'G' && buf[1] == b'E' && buf[2] == b'T' && buf[3] == b' '
}

#[total]
pub fn bump_first(buf: &mut [u8])
    requires { buf.len() >= 1 && buf.len() <= 64 && buf[0] < 250 }
{
    buf[0] = buf[0] + 1;
}

#[total]
pub fn check_escape() -> u8 {
    let esc: [u8; 4] = b"\n\r\t\x7F";
    esc[3]
}

fn main() {
    let req: [u8; 6] = b"GET /\n";
    let bad: [u8; 5] = b"POST ";
    println(starts_with_get(&req));
    println(starts_with_get(&b"GET /ok"));
    println(starts_with_get(&bad));
    println(check_escape());

    let mut local: [u8; 3] = [10, 20, 30];
    bump_first(&mut local);
    println(local[0]);
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "fix1/fix2 verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["true", "true", "false", "127", "11"]);

    // Verify &mut on an immutable variable is rejected with E0207
    let bad_mut = r#"
pub fn bump(buf: &mut [u8]) requires { buf.len() >= 1 } { buf[0] = 1; }
fn main() {
    let im: [u8; 2] = [0, 0];
    bump(&mut im);
}
"#;
    let errs = check_source(bad_mut).unwrap_err();
    assert!(errs.iter().any(|d| d.code == "E0207"), "expected E0207, got {:?}", errs);
}

#[test]
fn fix3_and_fix6_runtime_assertions_and_clean_rustc_tests() {
    let src = r#"
#[total]
pub fn classify_thermal_zone(temp_c: i32, hysteresis: i32) -> u8
    requires { temp_c >= -50 && temp_c <= 150 && hysteresis >= 0 && hysteresis <= 10 }
{
    if temp_c < 45 - hysteresis {
        0
    } else if temp_c < 75 - hysteresis {
        1
    } else {
        2
    }
}

#[test]
fn test_thermal_zones() {
    let z = classify_thermal_zone(35, 0);
    let unused_val: u8 = 7;
    assert_eq!(classify_thermal_zone(35, 0), 0);
    assert_eq(classify_thermal_zone(60, 0), 1);
    assert!(classify_thermal_zone(90, 0) == 2);
    test_assert(classify_thermal_zone(40, 0) == 0);
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "fix3 verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );

    // 1. Interpreter runs runtime assert!/assert_eq!/test_assert cleanly
    let results = run_tests(&checked);
    assert_eq!(results.len(), 1);
    assert!(results[0].1.is_ok(), "interp test failed: {:?}", results[0].1);

    // 2. Failing assert_eq! actually fails interp::run_tests
    let fail_src = r#"
#[total]
pub fn add1(x: u8) -> u8 requires { x < 250 } { x + 1 }
#[test]
fn test_bad() {
    assert_eq!(add1(1), 99);
}
"#;
    let fail_checked = check_source(fail_src).unwrap();
    let fail_res = run_tests(&fail_checked);
    assert!(fail_res[0].1.is_err(), "expected failing assert_eq! to fail test");

    // 3. Drop-in Rust compiles cleanly under `-D warnings` for BOTH lib AND --test (even with unused locals!)
    let dir = std::env::temp_dir().join(format!("fang_ergo_v2_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let rs_files = generate_bindings(&checked, Path::new("thermal.fg"), "rust", &dir).unwrap();
    let rs_path = &rs_files[0];

    let lib_out = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=lib", "-D", "warnings", "-o"])
        .arg(dir.join("libthermal.rlib"))
        .arg(rs_path)
        .output()
        .unwrap();
    assert!(
        lib_out.status.success(),
        "lib `-D warnings` failed:\n{}",
        String::from_utf8_lossy(&lib_out.stderr)
    );

    let test_exe = dir.join(if cfg!(windows) { "thermal_test.exe" } else { "thermal_test" });
    let test_build = Command::new("rustc")
        .args(["--edition=2021", "--test", "-D", "warnings", "-o"])
        .arg(&test_exe)
        .arg(rs_path)
        .output()
        .unwrap();
    assert!(
        test_build.status.success(),
        "--test `-D warnings` failed:\n{}",
        String::from_utf8_lossy(&test_build.stderr)
    );
    let test_run = Command::new(&test_exe).output().unwrap();
    assert!(test_run.status.success(), "compiled test exe failed");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn fix4_stdlib_crc32_ieee_matches_standard_vector() {
    let tmp = std::env::temp_dir().join(format!("fang_crc32_test_{}.fg", std::process::id()));
    let src = r#"
import "std/crc.fg";

#[test]
fn test_crc32_vector() {
    let data: [u8; 9] = b"123456789";
    assert_eq!(crc32_ieee(&data), 0xCBF43926);
    assert_eq!(crc32_ieee(&b""), 0);
}
"#;
    fs::write(&tmp, src).unwrap();
    let (_, checked) = check_file(&tmp).unwrap_or_else(|(_, e)| panic!("typecheck failed: {:?}", e));
    let _ = fs::remove_file(&tmp);
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "std/crc.fg verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let res = run_tests(&checked);
    assert_eq!(res.len(), 1);
    assert!(res[0].1.is_ok(), "crc32_ieee vector failed: {:?}", res[0].1);
}

#[test]
fn fix5_mixed_int_types_in_contract_invariants() {
    let src = r#"
#[total]
pub fn sum_bytes(buf: &[u8]) -> u32
    requires { buf.len() <= 1000 }
    ensures { result <= buf.len() * 255 }
{
    let mut sum: u32 = 0;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() && buf.len() <= 1000 && sum <= i * 255 }
        decreases { buf.len() - i }
    {
        sum = sum + (buf[i] as u32);
        i = i + 1;
    }
    sum
}

#[test]
fn test_sum_bytes() {
    assert_eq!(sum_bytes(&b"\x01\x02\x03\xFF"), 261);
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "fix5 mixed-int invariant failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let res = run_tests(&checked);
    assert_eq!(res.len(), 1);
    assert!(res[0].1.is_ok(), "sum_bytes test failed: {:?}", res[0].1);
}
