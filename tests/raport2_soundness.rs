use std::process::Command;

use fang::bindgen::generate_bindings;
use fang::prover::SolverMode;
use fang::smtlib::vc_to_smtlib2;
use fang::vcgen::generate_vcs;
use fang::{check_source, run_interpreted, verify_program};

fn has_tool(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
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

fn assert_soundly_rejected(label: &str, src: &str) {
    let checked = match check_source(src) {
        Ok(c) => c,
        Err(_) => return, // Rejecting at borrow/typecheck time is strictly sound.
    };
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        !rep.is_ok(),
        "SOUNDNESS BUG: '{}' MUST be rejected by builtin solver, but proved {}/{}",
        label,
        rep.proved,
        rep.total_vcs
    );
    if has_z3() {
        let zrep = verify_program(&checked, SolverMode::Z3);
        assert!(
            !zrep.is_ok(),
            "SOUNDNESS BUG: '{}' MUST be rejected by Z3 solver, but proved {}/{}",
            label,
            zrep.proved,
            zrep.total_vcs
        );
    }
}

#[test]
fn raport2_all_16_false_proofs_rejected() {
    let cases: &[(&str, &str)] = &[
        (
            "a_break",
            r#"
fn f() -> i64 ensures { result == 0 } {
    let mut x = 0;
    let mut i = 0;
    while i < 10 invariant { x == 0 } invariant { 0 <= i && i <= 10 } decreases { 10 - i } {
        i = i + 1;
        if i == 5 { x = 7; break; }
    }
    x
}
"#,
        ),
        (
            "b_forbreak",
            r#"
fn f(a: i64, b: i64) -> i64 requires { 0 <= a && a <= 10 && 0 <= b && b <= 10 } ensures { a <= b } {
    for i in a..b invariant { a <= i && i <= b } {
        if i == 3 { break; }
    }
    0
}
"#,
        ),
        (
            "c_loopmut",
            r#"
fn setit(a: &mut [i64], v: i64) requires { a.len() > 0 } { a[0] = v; }
fn f() -> i64 ensures { result == 1 } {
    let mut a = [1, 2, 3];
    for i in 0..3 { setit(&mut a, 9); }
    a[0]
}
"#,
        ),
        (
            "d_shadow",
            r#"
fn f() -> i64 ensures { result == 100 } {
    let x = 1;
    if true { let x = 100; println(x); }
    x
}
"#,
        ),
        (
            "e_try",
            r#"
enum R { Ok(i64), Err(i64) }
fn g(x: i64) -> R { if x > 0 { return R::Ok(x); } R::Err(0) }
fn f(x: i64, out: &mut [i64]) -> R requires { out.len() > 0 } ensures { out[0] == 5 } {
    let v = g(x)?;
    out[0] = 5;
    R::Ok(v)
}
"#,
        ),
        (
            "i_shadowparam",
            "fn f(x: i64) -> i64 ensures { result == x } { let x = 5; x }",
        ),
        (
            "i2_mutslice",
            r#"
fn setit(a: &mut [i64]) requires { a.len() > 0 } ensures { a[0] == 5 } { a[0] = 5; }
fn f() -> i64 ensures { result == 42 } {
    let mut a = [1, 2, 3];
    setit(&mut a);
    a[0]
}
"#,
        ),
        (
            "j_andpop",
            r#"
fn g(x: i64) -> i64 { x }
fn f(x: i64) -> i64 ensures { result > 0 } {
    let b = x > 0 && g(x) == 3;
    x
}
"#,
        ),
        (
            "j2_orpop",
            r#"
fn g(x: i64) -> i64 { x }
fn f(x: i64) -> i64 ensures { result != 0 } {
    let b = x == 0 || g(x) == 3;
    x
}
"#,
        ),
        (
            "l_divneg",
            "fn f(a: i64) -> i64 requires { 0 - 10 <= a && a <= 0 - 1 } ensures { result * 2 <= a } { a / 2 }",
        ),
        (
            "m_letbreak",
            r#"
fn f() -> i64 ensures { result == 10 } {
    let mut i = 0;
    while i < 10 invariant { 0 <= i && i <= 10 } decreases { 10 - i } {
        let z = if i == 3 { break; 0 } else { 1 };
        i = i + z;
    }
    i
}
"#,
        ),
        (
            "n_ifcond",
            r#"
fn inc(a: &mut [i64]) -> i64 requires { a.len() > 0 } { a[0] = 9; 1 }
fn f() -> i64 ensures { result == 1 } {
    let mut a = [1, 2];
    let mut i = 0;
    while i < 2 invariant { 0 <= i && i <= 2 } decreases { 2 - i } { i = i + inc(&mut a) * 0 + 1; }
    a[0]
}
"#,
        ),
        (
            "q_oob_native",
            r#"
fn setit(a: &mut [i64]) requires { a.len() > 0 } { a[0] = 1000000; }
fn f() -> i64 {
    let mut a = [1, 2, 3];
    for i in 0..3 { setit(&mut a); }
    let k = a[0] as usize;
    a[k]
}
"#,
        ),
        (
            "s_alias",
            r#"
fn f() -> i64 ensures { result == 1 } {
    let mut a = [1, 2, 3];
    let r = &mut a;
    r[0] = 9;
    a[0]
}
"#,
        ),
        (
            "x_binpop",
            r#"
fn f() -> i64 ensures { result == 2 } {
    let mut v: Vec<i64> = vec_new();
    v.push(1); v.push(2); v.push(3);
    let mut i = 0;
    while i < 2 invariant { 0 <= i && i <= 2 } invariant { v.len() >= 1 } decreases { 2 - i } {
        i = i + 1;
        let y = 0 + v.pop();
    }
    v.len() as i64 - 1
}
"#,
        ),
        (
            "z_neg",
            "fn f() -> i64 ensures { result == 2 } { let a = 0 - 7; a % 3 }",
        ),
    ];

    for (label, src) in cases {
        assert_soundly_rejected(label, src);
    }
}

#[test]
fn raport2_smtlib_uses_truncating_div_and_mod() {
    for src in [
        "fn f() -> i64 ensures { result == 2 } { let a = 0 - 7; a % 3 }",
        "fn f(a: i64) -> i64 requires { 0 - 10 <= a && a <= 0 - 1 } ensures { result * 2 <= a } { a / 2 }",
    ] {
        let checked = check_source(src).unwrap();
        let vcs = generate_vcs(&checked);
        let has_tdiv = vcs.iter().any(|vc| {
            let smt = vc_to_smtlib2(vc);
            smt.contains("(define-fun __fang_tdiv") && smt.contains("(define-fun __fang_trem")
        });
        assert!(has_tdiv, "expected __fang_tdiv/__fang_trem in SMT-LIB2 for: {}", src);
    }
}

#[test]
fn raport2_interpreter_restores_shadowed_let() {
    let src = r#"
fn f() -> i64 {
    let x = 1;
    if true { let x = 100; println(x); }
    x
}
fn main() { println(f()); }
"#;
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["100", "1"]);
}

#[test]
fn raport2_c_export_rejects_unsupported_and_borrow_checks_loops() {
    let c_bad = r#"
struct P { x: i64, y: i64 }
pub fn vecs(a: i64) -> i64 ensures { result == a } { let mut v: Vec<i64> = vec_new(); v.push(a); v.pop() }
"#;
    let chk = check_source(c_bad).unwrap();
    let dir = std::env::temp_dir().join(format!("fang_r2_c_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let res = generate_bindings(&chk, std::path::Path::new("c_export_zero.fg"), "c", &dir);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(res.is_err(), "expected C bindgen to fail on unsupported Vec, got {:?}", res);

    let vec_loop = r#"
fn take(v: Vec<i64>) -> i64 { 0 }
fn f() -> usize {
    let mut v: Vec<i64> = vec_new();
    let mut i = 0;
    while i < 3 invariant { 0 <= i && i <= 3 } decreases { 3 - i } { i = i + 1; take(v); }
    v.len()
}
"#;
    let errs = check_source(vec_loop).unwrap_err();
    assert!(
        errs.iter().any(|d| d.code == "E0260"),
        "expected E0260 for Vec moved inside loop, got {:?}",
        errs
    );
}

#[test]
fn raport2_js_wasm_shifts_unsigned_and_f64_mod() {
    let dir = std::env::temp_dir().join(format!("fang_r2_js_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // 1. u8 shifts + unsigned u32/u64 returns
    let shift_src = r#"
pub fn shl_u8(a: u8, b: u8) -> u8 requires { b < 8 } ensures { result <= 255 } { a << b }
pub fn shl4(a: u8) -> u8 { a << 4 }
pub fn neg_u32() -> u32 { 0xFFFF_FFF0 }
pub fn neg_u64() -> u64 { 0xFFFF_FFFF_FFFF_FFFE }
"#;
    let shift_chk = check_source(shift_src).unwrap();
    let shift_dir = dir.join("shift");
    generate_bindings(&shift_chk, std::path::Path::new("shifts.fg"), "js", &shift_dir).unwrap();

    // 2. f64 % f64 exact IEEE-754 fmod via fallback
    let rem_src = "pub fn r(a: f64, b: f64) -> f64 requires { b > 0.0 } { a % b }";
    let rem_chk = check_source(rem_src).unwrap();
    let rem_dir = dir.join("rem");
    let rem_res = generate_bindings(&rem_chk, std::path::Path::new("rem.fg"), "js", &rem_dir);

    if has_tool("node") {
        let s_out = Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                "import fs from 'fs'; import { pathToFileURL } from 'url';\n\
                 const { loadShifts } = await import(pathToFileURL(process.argv[1]).href);\n\
                 const wasm = fs.readFileSync(process.argv[2]);\n\
                 const lib = await loadShifts(wasm);\n\
                 if (lib.shl_u8(255, 4) !== 240) throw new Error('shl_u8=' + lib.shl_u8(255, 4));\n\
                 if (lib.shl4(255) !== 240) throw new Error('shl4=' + lib.shl4(255));\n\
                 if (lib.neg_u32() !== 4294967280) throw new Error('u32=' + lib.neg_u32());\n\
                 if (lib.neg_u64() !== 18446744073709551614n) throw new Error('u64=' + lib.neg_u64());\n\
                 console.log('SHIFT_OK');",
            ])
            .arg(shift_dir.join("shifts.mjs"))
            .arg(shift_dir.join("shifts.wasm"))
            .output()
            .unwrap();
        assert!(
            s_out.status.success() && String::from_utf8_lossy(&s_out.stdout).contains("SHIFT_OK"),
            "node shift check failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&s_out.stdout),
            String::from_utf8_lossy(&s_out.stderr)
        );

        if rem_res.is_ok() {
            let r_out = Command::new("node")
                .args([
                    "--input-type=module",
                    "-e",
                    "import fs from 'fs'; import { pathToFileURL } from 'url';\n\
                     const { loadRem } = await import(pathToFileURL(process.argv[1]).href);\n\
                     const wasm = fs.readFileSync(process.argv[2]);\n\
                     const lib = await loadRem(wasm);\n\
                     if (lib.r(1.0, 0.1) !== 0.09999999999999995) throw new Error('r1=' + lib.r(1.0, 0.1));\n\
                     if (lib.r(1e20, 3.0) !== 1) throw new Error('r2=' + lib.r(1e20, 3.0));\n\
                     if (lib.r(5.5, 2.0) !== 1.5) throw new Error('r3=' + lib.r(5.5, 2.0));\n\
                     console.log('REM_OK');",
                ])
                .arg(rem_dir.join("rem.mjs"))
                .arg(rem_dir.join("rem.wasm"))
                .output()
                .unwrap();
            assert!(
                r_out.status.success() && String::from_utf8_lossy(&r_out.stdout).contains("REM_OK"),
                "node f64 rem check failed:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&r_out.stdout),
                String::from_utf8_lossy(&r_out.stderr)
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn raport2_parser_depth_limit_prevents_stack_overflow() {
    let mut deep = String::from("fn f() -> i64 { ");
    for _ in 0..500 {
        deep.push('(');
    }
    deep.push('1');
    for _ in 0..500 {
        deep.push(')');
    }
    deep.push_str(" }");
    let errs = check_source(&deep).unwrap_err();
    assert!(
        errs.iter().any(|d| d.code == "E0115"),
        "expected E0115 nesting depth error, got {:?}",
        errs
    );
}
