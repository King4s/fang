use std::process::Command;

use fang::backend::{Backend, CodegenOptions, TargetSpec};
use fang::backend_c::CBackend;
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
        eprintln!("[FANG-SKIP] report7_c11_soundness: no C compiler (gcc/clang) on PATH; set FANG_REQUIRE_ALL_TARGETS=1 to fail");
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

fn compile_and_run_c(label: &str, src: &str, verify: bool) -> (String, Option<String>) {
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
    let c_src = CBackend::try_emit_source(&checked, false)
        .unwrap_or_else(|e| panic!("{} C11 emit failed: {}", label, e));

    let Some(cc) = find_cc() else {
        return (interp_out, None);
    };
    let dir = std::env::temp_dir().join(format!(
        "fang_r7_{}_{}_{}",
        label.replace(|c: char| !c.is_alphanumeric(), "_"),
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let c_path = dir.join("prog.c");
    let bin_path = dir.join(if cfg!(windows) { "prog.exe" } else { "prog" });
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
        "{} C11 compile failed ({}):\nstderr:\n{}\n--- source ---\n{}",
        label,
        cc,
        String::from_utf8_lossy(&comp.stderr),
        c_src
    );
    let run = Command::new(&bin_path).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        run.status.success(),
        "{} C11 binary exited with {:?}\nstderr: {}",
        label,
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    let c_out = String::from_utf8_lossy(&run.stdout)
        .trim_end_matches(&['\r', '\n'][..])
        .replace("\r\n", "\n");
    (interp_out, Some(c_out))
}

#[test]
fn report7_wrong_output_cases_fixed() {
    let w1_src = "\
fn f(lo: u64) -> i64 requires { lo == 9223372036854775806 } ensures { result >= 0 } {\n\
    let mut c = 0;\n\
    for i in lo..lo + 4 invariant { c >= 0 && c <= 1 } { c = 1; }\n\
    c\n\
}\n\
fn main() { println(f(9223372036854775806)); }\n";
    let (interp_out, c_out) = compile_and_run_c("w1_u64_range", w1_src, true);
    assert_eq!(interp_out, "1");
    if let Some(co) = c_out {
        assert_eq!(co, "1", "w1_u64_range C11 mismatch");
    }

    let w2_src = "fn main() { println(0.0000001); println(0.1 + 0.2); }\n";
    let (_, c_out2) = compile_and_run_c("w2_f64_print", w2_src, true);
    if let Some(co) = c_out2 {
        let lines: Vec<&str> = co.lines().collect();
        assert_eq!(lines.len(), 2, "expected 2 lines, got {:?}", lines);
        let v0: f64 = lines[0].parse().expect("parse line 0 as f64");
        let v1: f64 = lines[1].parse().expect("parse line 1 as f64");
        assert_eq!(v0, 1e-7_f64, "w2_f64_print lost precision: {}", lines[0]);
        assert_eq!(v1, 0.1_f64 + 0.2_f64, "w2_f64_print lost precision: {}", lines[1]);
    }
}

#[test]
fn report7_unproved_c11_retains_runtime_checks() {
    if find_cc().is_none() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("fang_r7_unproved_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let run_unproved = |name: &str, src: &str| -> std::process::ExitStatus {
        let chk = check_source(src).unwrap();
        let bin = dir.join(if cfg!(windows) {
            format!("{}.exe", name)
        } else {
            name.to_string()
        });
        let c_path = dir.join(format!("{}.c", name));
        let opts = CodegenOptions {
            target: TargetSpec::Native,
            release: false,
            verified: false,
            emit_rs: Some(c_path),
            output_path: bin.clone(),
        };
        CBackend.build(&chk, &opts).unwrap_or_else(|e| panic!("{} build failed: {}", name, e));
        Command::new(&bin).output().unwrap().status
    };

    let oob_src = "\
fn f(a: &[i64], idx: usize) -> i64 { a[idx] }\n\
fn main() { let a = [1, 2]; println(f(&a, 60)); }\n";
    let st_oob = run_unproved("oob", oob_src);
    assert!(!st_oob.success(), "expected OOB slice read to trap in --unproved C11 build");

    let div_src = "\
fn d(x: i64, y: i64) -> i64 { x / y }\n\
fn main() { println(d(10, 0)); }\n";
    let st_div = run_unproved("div0", div_src);
    assert!(!st_div.success(), "expected div-by-zero to trap in --unproved C11 build");

    let ok_src = "\
fn f(a: &[i64], idx: usize) -> i64 { a[idx] }\n\
fn main() { let a = [10, 20]; println(f(&a, 1)); }\n";
    let ok_chk = check_source(ok_src).unwrap();
    let ok_bin = dir.join(if cfg!(windows) { "ok.exe" } else { "ok" });
    CBackend
        .build(
            &ok_chk,
            &CodegenOptions {
                target: TargetSpec::Native,
                release: false,
                verified: false,
                emit_rs: Some(dir.join("ok.c")),
                output_path: ok_bin.clone(),
            },
        )
        .unwrap();
    let out = Command::new(&ok_bin).output().unwrap();
    assert!(out.status.success(), "valid --unproved call trapped");
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "20");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn report7_all_7_compile_failure_cases_fixed() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "k1_slice_index_call",
            "fn id(i: usize) -> usize ensures { result == i } { i }\nfn f(a: &[i64]) -> i64 requires { a.len() == 3 } { a[id(1)] }\nfn main() { println(f([4, 5, 6])); }",
            "5",
        ),
        (
            "k2_abs_name",
            "fn abs(x: i64) -> i64 requires { x > 0 - 100 && x < 100 } ensures { result >= 0 } { if x < 0 { 0 - x } else { x } }\nfn main() { println(abs(0 - 5)); }",
            "5",
        ),
        (
            "k3_keyword",
            "fn double(int: i64) -> i64 requires { int > 0 && int < 100 } { int + int }\nfn main() { println(double(4)); }",
            "8",
        ),
        (
            "k4_struct_eq",
            "struct P { x: i64, y: i64 }\nstruct Wrap { p: P, arr: [i64; 2] }\nfn main() { let a = Wrap { p: P { x: 1, y: 2 }, arr: [3, 4] }; let b = Wrap { p: P { x: 1, y: 2 }, arr: [3, 4] }; let c = Wrap { p: P { x: 1, y: 9 }, arr: [3, 4] }; println(a == b); println(a == c); }",
            "true\nfalse",
        ),
        (
            "k5_enum_eq",
            "enum O { Some(i64), None }\nfn main() { let a = O::Some(3); let b = O::Some(3); let c = O::Some(4); let d = O::None; println(a == b); println(a == c); println(a == d); }",
            "true\nfalse\nfalse",
        ),
        (
            "k6_struct_order",
            "struct Outer { i: Inner, m: Holder, n: i64 }\nenum Holder { Box(Inner), Empty }\nstruct Inner { v: i64 }\nfn main() { let o = Outer { i: Inner { v: 3 }, m: Holder::Box(Inner { v: 7 }), n: 1 }; println(o.i.v); }",
            "3",
        ),
        (
            "k7_len_param",
            "fn f(a: &[i64], a_len: i64) -> i64 requires { a.len() == 2 } { a_len }\nfn main() { println(f([1, 2], 7)); }",
            "7",
        ),
    ];

    for (label, src, expected) in cases {
        let (interp_out, c_out) = compile_and_run_c(label, src, true);
        assert_eq!(interp_out, *expected, "{} interp mismatch", label);
        if let Some(co) = c_out {
            assert_eq!(co, *expected, "{} C11 mismatch", label);
        }
    }
}
