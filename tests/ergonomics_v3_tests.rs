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

#[test]
fn rust_bindgen_nested_while_in_if_and_bare_unsafe_tail_expr() {
    use std::path::Path;
    use std::process::Command;
    use fang::bindgen::generate_bindings;

    let src = r#"
#[total]
pub fn is_slash_first(buf: &[u8]) -> bool
    requires { buf.len() >= 1 }
{
    buf[0] == 47
}

#[total]
pub fn first_plus_one_is_48(buf: &[u8]) -> bool
    requires { buf.len() >= 1 && buf[0] < 255 }
{
    buf[0] + 1 == 48
}

#[total]
pub fn count_in_if(enable: bool, n: u32) -> u32
    requires { n <= 20 }
{
    let mut acc: u32 = 0;
    if enable {
        let mut i: u32 = 0;
        while i < n
            invariant { i <= n && acc == i }
            decreases { n - i }
        {
            acc = acc + 1;
            i = i + 1;
        }
        for _k in 0..n
            invariant { acc <= 40 }
        {
            if acc < 40 {
                acc = acc + 1;
            }
        }
    }
    acc
}

#[test]
fn test_nested_and_tail_expr() {
    let slash = b"/ok";
    let nope = b"x";
    assert_eq!(is_slash_first(&slash), true);
    assert_eq!(is_slash_first(&nope), false);
    assert_eq!(first_plus_one_is_48(&slash), true);
    assert_eq!(first_plus_one_is_48(&nope), false);
    assert_eq!(count_in_if(false, 5), 0);
    assert_eq!(count_in_if(true, 5), 10);
}
"#;
    let checked = check_source(src).expect("typecheck rust bindgen regressions");
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok(), "verify failed: {:?}", report.failures);

    let interp_res = interp::run_tests(&checked);
    assert_eq!(interp_res.len(), 1);
    assert!(interp_res[0].1.is_ok(), "interp test failed: {:?}", interp_res[0].1);

    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("fang_rust_reg_{}", nanos));
    let files = generate_bindings(&checked, Path::new("reg.fg"), "rust", &dir).expect("bindgen rust");
    let rs_path = &files[0];

    let lib_out = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=lib", "-D", "warnings", "-o"])
        .arg(dir.join("libreg.rlib"))
        .arg(rs_path)
        .output()
        .expect("rustc lib");
    assert!(
        lib_out.status.success(),
        "rustc lib -D warnings failed:\n{}\nsource:\n{}",
        String::from_utf8_lossy(&lib_out.stderr),
        fs::read_to_string(rs_path).unwrap_or_default()
    );

    let test_bin = dir.join(if cfg!(windows) { "reg_test.exe" } else { "reg_test" });
    let test_out = Command::new("rustc")
        .args(["--edition=2021", "--test", "-D", "warnings", "-o"])
        .arg(&test_bin)
        .arg(rs_path)
        .output()
        .expect("rustc test");
    assert!(
        test_out.status.success(),
        "rustc --test -D warnings failed:\n{}\nsource:\n{}",
        String::from_utf8_lossy(&test_out.stderr),
        fs::read_to_string(rs_path).unwrap_or_default()
    );

    let run_out = Command::new(&test_bin).output().expect("run compiled rust test");
    assert!(
        run_out.status.success(),
        "compiled test binary failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rust_bindgen_is_safe_forbid_unsafe_by_default_and_supports_unchecked_opt_in() {
    use fang::bindgen::generate_bindings;
    use std::fs;
    use std::path::Path;
    use std::process::Command;
    use std::time::{SystemTime, UNIX_EPOCH};

    let src = "\
#[total]
pub fn safe_add_and_pick(buf: &[u8], a: u32, b: u32) -> u32
    requires { buf.len() >= 1 && a <= 1000 && b <= 1000 }
    ensures { result <= 2255 }
{
    (buf[0] as u32) + (a + b)
}

fn main() {
    let data = b\"A\";
    println(safe_add_and_pick(&data, 10, 20));
}
";
    let checked = check_source(src).expect("typecheck safe bindgen sample");
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok(), "verify failed: {:?}", report.failures);

    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("fang_safe_bindgen_{}", nanos));
    fs::create_dir_all(&dir).unwrap();

    // 1. Default `generate_bindings(..., "rust", ...)` emits 100% safe Rust (0 unsafe blocks).
    let safe_dir = dir.join("safe");
    let safe_files =
        generate_bindings(&checked, Path::new("safe_mod.fg"), "rust", &safe_dir).expect("bindgen safe");
    let safe_rs = fs::read_to_string(&safe_files[0]).unwrap();
    assert!(!safe_rs.contains("unsafe {"), "default Rust bindgen must not emit unsafe:\n{}", safe_rs);
    assert!(!safe_rs.contains("unused_unsafe"), "safe Rust bindgen should not allow unused_unsafe:\n{}", safe_rs);

    let forbid_rs = dir.join("forbid_mod.rs");
    fs::write(&forbid_rs, format!("#![forbid(unsafe_code)]\n{}", safe_rs)).unwrap();
    let lib_out = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=lib", "-D", "warnings", "-o"])
        .arg(dir.join("libforbid_mod.rlib"))
        .arg(&forbid_rs)
        .output()
        .expect("rustc forbid(unsafe_code)");
    assert!(
        lib_out.status.success(),
        "rustc #![forbid(unsafe_code)] -D warnings failed:\n{}\nsource:\n{}",
        String::from_utf8_lossy(&lib_out.stderr),
        safe_rs
    );

    // 2. Explicit `--unchecked` opt-in keeps check-eliminated unsafe Rust.
    let unchk_dir = dir.join("unchecked");
    let unchk_files = fang::bindgen::generate_bindings_with_options(
        &checked,
        Path::new("safe_mod.fg"),
        "rust",
        &unchk_dir,
        true,
    )
    .expect("bindgen unchecked");
    let unchk_rs = fs::read_to_string(&unchk_files[0]).unwrap();
    assert!(unchk_rs.contains("unchecked_add"), "unchecked opt-in should emit unchecked_add:\n{}", unchk_rs);
    assert!(unchk_rs.contains("get_unchecked"), "unchecked opt-in should emit get_unchecked:\n{}", unchk_rs);

    // 3. CLI `fang bindgen --lang rust --unchecked` and `fang build --safe --emit-rs`.
    let fg_path = dir.join("cli_safe.fg");
    fs::write(&fg_path, src).unwrap();
    let fang_exe = env!("CARGO_BIN_EXE_fang");

    let cli_out_dir = dir.join("cli_unchk");
    let cli_unchk = Command::new(fang_exe)
        .args(["bindgen", fg_path.to_str().unwrap(), "--lang", "rust", "--unchecked", "-o", cli_out_dir.to_str().unwrap()])
        .output()
        .expect("cli bindgen --unchecked");
    assert!(cli_unchk.status.success(), "cli bindgen --unchecked failed: {}", String::from_utf8_lossy(&cli_unchk.stderr));
    let cli_rs = fs::read_to_string(cli_out_dir.join("cli_safe.rs")).unwrap();
    assert!(cli_rs.contains("unchecked_add"));

    let exe_out = dir.join(if cfg!(windows) { "cli_safe.exe" } else { "cli_safe" });
    let build_safe = Command::new(fang_exe)
        .args(["build", fg_path.to_str().unwrap(), "--safe", "--emit-rs", "-o", exe_out.to_str().unwrap()])
        .output()
        .expect("cli build --safe");
    assert!(build_safe.status.success(), "cli build --safe failed:\n{}\n{}", String::from_utf8_lossy(&build_safe.stdout), String::from_utf8_lossy(&build_safe.stderr));
    let emitted = fs::read_to_string(dir.join("cli_safe.generated.rs")).unwrap();
    assert!(!emitted.contains("unsafe {"), "fang build --safe must emit 0 unsafe blocks:\n{}", emitted);

    let _ = fs::remove_dir_all(&dir);
}
