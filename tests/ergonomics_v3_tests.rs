use std::fs;
use std::time::{SystemTime, UNIX_EPOCH};

use fang::prover::SolverMode;
use fang::repair::repair_source;
use fang::{check_file, check_source, interp, verify_program};

#[test]
fn for_in_slice_and_stdlib_slice_helpers() {
    let src = r#"
import "std/slice.fg";

#[total]
pub fn sum_bytes(buf: &[u8]) -> u32
    requires { buf.len() <= 1000 }
    ensures { result <= 255000 }
{
    let mut total: u32 = 0;
    for b in buf
        invariant { total <= 255000 }
    {
        if total <= 254745 {
            total = total + (b as u32);
        }
    }
    total
}

#[test]
fn test_for_and_slice_helpers() {
    let data = b"fang-hello-fang";
    let pref = b"fang-";
    let other = b"nope";
    assert_eq!(slice_starts_with(&data, &pref), true);
    assert_eq!(slice_starts_with(&data, &other), false);
    assert_eq!(slice_eq(&pref, &pref), true);
    assert_eq!(slice_eq(&pref, &other), false);
    assert_eq!(count_byte(&data, b'f'), 2);
    assert_eq!(sum_bytes(&pref), 457);
}
"#;
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let path = std::env::temp_dir().join(format!("fang_erg_v3_{}.fg", nanos));
    fs::write(&path, src).expect("write temp fg");
    let (_, checked) = check_file(&path).expect("typecheck for-in-slice + std/slice");
    let _ = fs::remove_file(&path);
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok(), "verification failed: {:?}", report.failures);
    let results = interp::run_tests(&checked);
    assert_eq!(results.len(), 1);
    assert!(results[0].1.is_ok(), "test failed: {:?}", results[0].1);
}

#[test]
fn auto_repair_synthesizes_missing_while_loop_invariant() {
    let buggy = r#"
#[total]
pub fn scan_bytes(buf: &[u8]) -> usize
    ensures { result <= buf.len() }
{
    let mut i: usize = 0;
    while i < buf.len()
        decreases { buf.len() - i }
    {
        if buf[i] == 0 {
            return i;
        }
        i = i + 1;
    }
    i
}
"#;
    let before_checked = check_source(buggy).expect("parse & typecheck buggy");
    assert!(!verify_program(&before_checked, SolverMode::Builtin).is_ok());

    let res = repair_source(buggy, SolverMode::Builtin);
    assert!(
        res.repaired,
        "repair should synthesize loop invariant, patched:\n{}",
        res.patched_source
    );
    assert!(res.patched_source.contains("invariant {"));
    let after_checked = check_source(&res.patched_source).expect("re-check repaired");
    assert!(verify_program(&after_checked, SolverMode::Builtin).is_ok());
}

#[test]
fn unsigned_shr_and_bitand_bounds_prove_cleanly() {
    let src = r#"
#[total]
pub fn high_byte_u32(x: u32) -> u8 {
    (x >> 24) as u8
}

#[total]
pub fn low_nibble_i32(x: i32) -> u8 {
    (15 & x) as u8
}

#[total]
pub fn shift_pair(x: u32) -> u32
    ensures { result <= 255 }
{
    (x >> 24) & 255
}
"#;
    let checked = check_source(src).expect("typecheck bitwise");
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok(), "bitwise bounds failed: {:?}", report.failures);
}
