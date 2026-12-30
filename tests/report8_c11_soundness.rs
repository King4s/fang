use std::path::PathBuf;
use std::process::Command;

use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::backend_c::CBackend;
use fang::bindgen::generate_bindings;
use fang::interp::run_main;
use fang::prover::SolverMode;
use fang::{check_source, verify_program};

fn find_cc() -> Option<&'static str> {
    let cc = ["gcc", "clang"]
        .iter()
        .find(|tool| {
            Command::new(tool)
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        })
        .copied();
    if cc.is_none()
        && (std::env::var_os("FANG_REQUIRE_Z3").is_some()
            || std::env::var_os("FANG_REQUIRE_ALL_TARGETS").is_some())
    {
        panic!("FANG_REQUIRE_Z3/FANG_REQUIRE_ALL_TARGETS is set, but no C compiler (gcc/clang) is available on PATH");
    }
    if cc.is_none() {
        eprintln!("[FANG-SKIP] report8_c11_soundness: no C compiler (gcc/clang) on PATH; set FANG_REQUIRE_ALL_TARGETS=1 to fail");
    }
    cc
}

fn has_z3() -> bool {
    let ok = Command::new("z3")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !ok && std::env::var_os("FANG_REQUIRE_Z3").is_some() {
        panic!("FANG_REQUIRE_Z3 is set, but `z3` is not available on PATH");
    }
    ok
}

fn tmp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "fang_r8_{}_{}_{}",
        label.replace(|c: char| !c.is_alphanumeric(), "_"),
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

fn verify_and_compare_all(label: &str, src: &str, verify: bool, expected: &str) {
    let checked = check_source(src).unwrap_or_else(|e| panic!("{} check failed: {:?}", label, e));
    if verify {
        let rep = verify_program(&checked, SolverMode::Builtin);
        assert!(rep.is_ok(), "{} builtin verify failed: {:?}", label, rep);
        if has_z3() {
            let zrep = verify_program(&checked, SolverMode::Z3);
            assert!(zrep.is_ok(), "{} Z3 verify failed: {:?}", label, zrep);
        }
    }
    let interp_out = run_main(&checked)
        .unwrap_or_else(|e| panic!("{} interp failed: {}", label, e))
        .join("\n");
    assert_eq!(interp_out, expected, "{} interp mismatch", label);

    let dir = tmp_dir(label);
    let rs_bin = dir.join(if cfg!(windows) { "rs.exe" } else { "rs" });
    RustNativeBackend
        .build(
            &checked,
            &CodegenOptions {
                target: TargetSpec::Native,
                release: false,
                verified: verify,
                emit_rs: Some(dir.join("prog.rs")),
                output_path: rs_bin.clone(),
            },
        )
        .unwrap_or_else(|e| panic!("{} rust build failed: {}", label, e));
    let rs_run = Command::new(&rs_bin).output().unwrap();
    assert!(
        rs_run.status.success(),
        "{} rust binary failed: {}",
        label,
        String::from_utf8_lossy(&rs_run.stderr)
    );
    let rs_out = String::from_utf8_lossy(&rs_run.stdout)
        .trim_end_matches(&['\r', '\n'][..])
        .replace("\r\n", "\n");
    assert_eq!(rs_out, expected, "{} rust mismatch", label);

    let c_src = CBackend::try_emit_source_checked(&checked, false, !verify)
        .unwrap_or_else(|e| panic!("{} C11 emit failed: {}", label, e));
    if let Some(cc) = find_cc() {
        let c_path = dir.join("prog.c");
        let c_bin = dir.join(if cfg!(windows) { "c.exe" } else { "c" });
        std::fs::write(&c_path, &c_src).unwrap();
        let comp = Command::new(cc)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-o"])
            .arg(&c_bin)
            .arg(&c_path)
            .arg("-lm")
            .output()
            .unwrap();
        assert!(
            comp.status.success(),
            "{} C11 compile failed ({}):\nstderr:\n{}\n--- source ---\n{}",
            label,
            cc,
            String::from_utf8_lossy(&comp.stderr),
            c_src
        );
        let c_run = Command::new(&c_bin).output().unwrap();
        assert!(
            c_run.status.success(),
            "{} C11 binary exited with {:?}\nstderr: {}",
            label,
            c_run.status.code(),
            String::from_utf8_lossy(&c_run.stderr)
        );
        let c_out = String::from_utf8_lossy(&c_run.stdout)
            .trim_end_matches(&['\r', '\n'][..])
            .replace("\r\n", "\n");
        assert_eq!(c_out, expected, "{} C11 mismatch", label);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn report8_operand_evaluation_order_proved_and_unproved() {
    let cases: &[(&str, &str, bool, &str)] = &[
        (
            "w1_and_order",
            "fn set(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v && a[1] == v } { a[1] = v; v }\n\
             fn f() -> bool ensures { result } { let mut a = [4, 5, 6]; (set(&mut a, 9) == 9) == (a[1] == 9 && a[1] > 0) }\n\
             fn main() { println(f()); }",
            true,
            "true",
        ),
        (
            "w2_argument_order",
            "fn set(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v && a[1] == v } { a[1] = v; v }\n\
             fn pick(x: i64, b: bool) -> i64 { if b { x } else { 0 } }\n\
             fn f() -> i64 { let mut a = [4, 5, 6]; pick(set(&mut a, 9), a[1] == 5 || a[1] == 6) }\n\
             fn main() { println(f()); }",
            true,
            "0",
        ),
        (
            "w3_array_eq_order",
            "fn set(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v && a[1] == v } { a[1] = v; v }\n\
             fn f() -> bool { let mut a = [4, 5, 6]; (set(&mut a, 9) == 9) == (a == [4, 9, 6]) }\n\
             fn main() { println(f()); }",
            true,
            "true",
        ),
        (
            "w4_struct_order",
            "struct P { x: i64, b: bool }\n\
             fn set(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v && a[1] == v } { a[1] = v; v }\n\
             fn f() -> bool { let mut a = [4, 5, 6]; let p = P { x: set(&mut a, 9), b: a[1] == 9 && a[0] == 4 }; p.b }\n\
             fn main() { println(f()); }",
            true,
            "true",
        ),
        (
            "w5_pure_rhs_add",
            "fn set(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v && a[1] == v } { a[1] = v; v }\n\
             fn f() -> i64 { let mut a = [4, 5, 6]; set(&mut a, 9) + a[1] }\n\
             fn main() { println(f()); }",
            true,
            "18",
        ),
        (
            "w6_array_lit_order",
            "fn set(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v && a[1] == v } { a[1] = v; v }\n\
             fn f() -> i64 { let mut a = [4, 5, 6]; let b = [set(&mut a, 9), a[1]]; b[1] }\n\
             fn main() { println(f()); }",
            true,
            "9",
        ),
        (
            "w7_assert_eq_order",
            "fn set(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v && a[1] == v } { a[1] = v; v }\n\
             fn main() { let mut a = [4, 5, 6]; assert_eq!(set(&mut a, 9), a[1]); println(a[1]); }",
            true,
            "9",
        ),
        (
            "u1_mod_order",
            "fn set(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v && a[1] == v } { a[1] = v; v }\n\
             fn f() -> i64 { let mut a = [4, 5, 6]; set(&mut a, 9) - a[1] % 7 }\n\
             fn main() { println(f()); }",
            false,
            "7",
        ),
    ];

    for (label, src, verify, expected) in cases {
        verify_and_compare_all(label, src, *verify, expected);
    }
}

#[test]
fn report8_unproved_c11_integer_overflow_checks() {
    let cc = find_cc();
    let dir = tmp_dir("overflow");

    let run_unproved_c = |label: &str, src: &str| -> Option<(std::process::ExitStatus, String)> {
        let checked = check_source(src).unwrap_or_else(|e| panic!("{} check failed: {:?}", label, e));
        let c_src = CBackend::try_emit_source_checked(&checked, false, true).unwrap();
        let cc = cc?;
        let c_path = dir.join(format!("{}.c", label));
        let bin_path = dir.join(if cfg!(windows) {
            format!("{}.exe", label)
        } else {
            label.to_string()
        });
        std::fs::write(&c_path, &c_src).unwrap();
        let comp = Command::new(cc)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-o"])
            .arg(&bin_path)
            .arg(&c_path)
            .arg("-lm")
            .output()
            .unwrap();
        assert!(
            comp.status.success(),
            "{} C11 compile failed:\n{}\n--- source ---\n{}",
            label,
            String::from_utf8_lossy(&comp.stderr),
            c_src
        );
        let out = Command::new(&bin_path).output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
        Some((out.status, stdout))
    };

    let traps: &[(&str, &str)] = &[
        ("u2_overflow", "fn f(x: u32, y: u32) -> u32 { x - y }\nfn main() { println(f(1, 31)); }"),
        ("u8_add", "fn f(x: u8, y: u8) -> u8 { x + y }\nfn main() { println(f(250, 10)); }"),
        ("u8_mul", "fn f(x: u8, y: u8) -> u8 { x * y }\nfn main() { println(f(20, 20)); }"),
        ("u64_add", "fn f(x: u64, y: u64) -> u64 { x + y }\nfn main() { println(f(18446744073709551615, 1)); }"),
        ("u64_mul", "fn f(x: u64, y: u64) -> u64 { x * y }\nfn main() { println(f(10000000000, 10000000000)); }"),
        ("i16_add", "fn f(x: i16, y: i16) -> i16 { x + y }\nfn main() { println(f(32767, 1)); }"),
        ("i16_neg_min", "fn f(x: i16) -> i16 { 0 - x }\nfn main() { println(f((0 - 32767) - 1)); }"),
        ("i32_sub", "fn f(x: i32, y: i32) -> i32 { x - y }\nfn main() { println(f((0 - 2147483647) - 1, 1)); }"),
        ("i32_mul", "fn f(x: i32, y: i32) -> i32 { x * y }\nfn main() { println(f(100000, 100000)); }"),
        ("i64_add", "fn f(x: i64, y: i64) -> i64 { x + y }\nfn main() { println(f(9223372036854775807, 1)); }"),
        ("i64_sub", "fn f(x: i64, y: i64) -> i64 { x - y }\nfn main() { println(f((0 - 9223372036854775807) - 1, 1)); }"),
        ("i64_mul", "fn f(x: i64, y: i64) -> i64 { x * y }\nfn main() { println(f(5000000000, 5000000000)); }"),
        ("i64_neg_min", "fn f(x: i64) -> i64 { -x }\nfn main() { println(f((0 - 9223372036854775807) - 1)); }"),
    ];
    for (label, src) in traps {
        if let Some((st, _)) = run_unproved_c(label, src) {
            assert!(!st.success(), "{} should have trapped on integer overflow in --unproved C11", label);
        }
    }

    let ok_cases: &[(&str, &str, &str)] = &[
        ("ok_u8", "fn f(x: u8, y: u8) -> u8 { x + y }\nfn main() { println(f(250, 5)); }", "255"),
        ("ok_i64_min", "fn f(x: i64, y: i64) -> i64 { x - y }\nfn main() { println(f(-1, (0 - 9223372036854775807) - 1)); }", "9223372036854775807"),
        ("ok_i64_neg_mul", "fn f(x: i64, y: i64) -> i64 { x * y }\nfn main() { println(f(-1, -1)); }", "1"),
    ];
    for (label, src, expected) in ok_cases {
        if let Some((st, out)) = run_unproved_c(label, src) {
            assert!(st.success(), "{} valid boundary op unexpectedly trapped", label);
            assert_eq!(out, *expected, "{} output mismatch", label);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn report8_c11_name_prefixing_and_bindgen_validation() {
    let c_cases: &[(&str, &str, &str)] = &[
        (
            "k1_field_keyword",
            "struct P { int: i64, double: i64 }\nfn main() { let p = P { int: 1, double: 2 }; println(p.int + p.double); }",
            "3",
        ),
        (
            "k2_const_macro",
            "const EOF: i64 = 7;\nconst RAND_MAX: i64 = 11;\nfn main() { println(EOF + RAND_MAX); }",
            "18",
        ),
        (
            "k3_pub_libm_name",
            "pub fn hypot(a: i64, b: i64) -> i64 requires { a >= 0 && a < 100 && b >= 0 && b < 100 } { a + b }\n\
             pub fn cbrt(a: i64) -> i64 { a }\n\
             pub fn y1(a: i64) -> i64 { a }\n\
             fn main() { println(hypot(3, 4)); println(cbrt(3)); println(y1(9)); }",
            "7\n3\n9",
        ),
        (
            "k4_struct_name",
            "struct FILE { v: i64 }\nfn main() { let f = FILE { v: 3 }; println(f.v); }",
            "3",
        ),
        (
            "k5_enum_keyword_variant",
            "enum K { double(i64), int }\nfn main() { let k = K::double(5); let r = match k { K::double(x) => x, K::int => 0 }; println(r); }",
            "5",
        ),
    ];
    for (label, src, expected) in c_cases {
        verify_and_compare_all(label, src, true, expected);
    }

    let dir = tmp_dir("bindgen_names");
    let rejected: &[(&str, &str)] = &[
        (
            "bindgen_names_all",
            "pub fn abs(x: i64) -> i64 requires { x > 0 - 100 } ensures { result >= 0 } { if x < 0 { 0 - x } else { x } }\n\
             pub fn double(x: i64) -> i64 requires { x > 0 && x < 100 } { x + x }\n\
             pub fn add(int: i64) -> i64 { int }",
        ),
        ("bindgen_abs", "pub fn abs(x: i64) -> i64 { x }"),
        ("bindgen_double", "pub fn double(x: i64) -> i64 { x }"),
        ("bindgen_file_struct", "struct FILE { v: i64 }\npub fn get(f: FILE) -> i64 { f.v }"),
        ("bindgen_kw_field", "struct P { int: i64 }\npub fn get(p: P) -> i64 { p.int }"),
    ];
    for (label, src) in rejected {
        let checked = check_source(src).unwrap();
        let err = generate_bindings(&checked, &PathBuf::from(format!("{}.fg", label)), "c", &dir.join(label))
            .expect_err(&format!("{} should be rejected by bindgen --lang c", label));
        assert!(err.contains("cannot export"), "{} unexpected error: {}", label, err);
    }

    let kw_param_src = "pub fn add(int: i64) -> i64 { int }";
    let kw_checked = check_source(kw_param_src).unwrap();
    let out_dir = dir.join("kw_param");
    let files = generate_bindings(&kw_checked, &PathBuf::from("kw_param.fg"), "c", &out_dir).unwrap();
    let h_src = std::fs::read_to_string(out_dir.join("kw_param.h")).unwrap();
    assert!(h_src.contains("int64_t add(int64_t fang_p_int);"), "header:\n{}", h_src);
    if let Some(cc) = find_cc() {
        let c_path = files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("c")).unwrap();
        let obj = out_dir.join("kw_param.o");
        let comp = Command::new(cc)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-c", "-o"])
            .arg(&obj)
            .arg(c_path)
            .output()
            .unwrap();
        assert!(comp.status.success(), "kw_param.c failed:\n{}", String::from_utf8_lossy(&comp.stderr));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn report8_str_field_in_struct_and_enum() {
    let src = "\
struct N { s: &str, k: i64 }\n\
enum E { Msg(&str), None }\n\
fn main() { let n = N { s: \"ab\", k: 1 }; let e = E::Msg(\"hi\"); println(n.k); println(n.s); let m = match e { E::Msg(s) => s, E::None => \"none\" }; println(m); }\n";
    verify_and_compare_all("r1_str_field", src, true, "1\nab\nhi");
}
