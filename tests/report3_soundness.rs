use std::path::Path;
use std::process::Command;

use fang::bindgen::generate_bindings;
use fang::prover::SolverMode;
use fang::{check_source, verify_program};

fn has_tool(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn has_z3() -> bool {
    let ok = has_tool("z3");
    if !ok && std::env::var_os("FANG_REQUIRE_Z3").is_some() {
        panic!("FANG_REQUIRE_Z3 is set, but `z3` is not available on PATH");
    }
    ok
}

fn assert_soundly_rejected(label: &str, src: &str) {
    let checked = match check_source(src) {
        Ok(c) => c,
        Err(_) => return, // Rejecting at type/borrow check time is strictly sound.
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
fn report3_all_9_false_proofs_rejected() {
    let cases: &[(&str, &str)] = &[
        (
            "a1_break_shadow",
            r#"
fn f() -> i64 ensures { result == 0 } {
    let mut x = 0;
    let mut i = 0;
    while i < 10 invariant { x == 0 } invariant { 0 <= i && i <= 10 } decreases { 10 - i } {
        i = i + 1;
        if i == 5 { x = 7; let x = 0; break; }
    }
    x
}
"#,
        ),
        (
            "a2_continue_shadow",
            r#"
fn f() -> i64 ensures { result == 0 } {
    let mut x = 0;
    let mut i = 0;
    while i < 10 invariant { x == 0 } invariant { 0 <= i && i <= 10 } decreases { 10 - i } {
        i = i + 1;
        x = 7;
        let x = 0;
        continue;
    }
    x
}
"#,
        ),
        (
            "c1_capture",
            r#"
fn f(k: i64, a: &[i64]) -> bool requires { a.len() == 3 && a[0] == 0 && a[1] == 1 && a[2] == 2 } ensures { result } {
    let j = k;
    assert { forall k in 0..3 { k == j } };
    true
}
"#,
        ),
        (
            "d1_andpop",
            r#"
fn f(c: bool) -> usize ensures { result == 1 } {
    let mut v: Vec<i64> = vec_new();
    v.push(1); v.push(2);
    let b = c && v.pop() == 2;
    v.len()
}
"#,
        ),
        (
            "d2_andassign",
            r#"
fn f(c: bool) -> i64 ensures { result == 5 } {
    let mut x = 1;
    let b = c && if true { x = 5; true } else { false };
    x
}
"#,
        ),
        (
            "d3_orassign",
            r#"
fn f(c: bool) -> i64 ensures { result == 5 } {
    let mut x = 1;
    let b = c || if true { x = 5; true } else { false };
    x
}
"#,
        ),
        (
            "e1_whilepop",
            r#"
fn f() -> usize ensures { result == 3 } {
    let mut v: Vec<i64> = vec_new();
    v.push(1); v.push(9); v.push(9); v.push(9);
    while v.len() > 1 && v.pop() > 3 invariant { v.len() >= 1 } { }
    v.len()
}
"#,
        ),
        (
            "f1_fieldmut",
            r#"
struct S { arr: [i64; 3], n: i64 }
fn setit(a: &mut [i64]) requires { a.len() > 0 } ensures { a[0] == 9 } { a[0] = 9; }
fn f() -> i64 ensures { result == 42 } {
    let mut s = S { arr: [1, 2, 3], n: 0 };
    assert { s.arr[0] == s.arr[0] };
    let q = s.arr[0];
    setit(&mut s.arr);
    if q != 9 { return s.arr[0] * 0 + 1; }
    42
}
"#,
        ),
        (
            "h2_total",
            r#"
fn spin(x: i64) -> i64 ensures { result == 1 && result == 2 } { spin(x) }
#[total]
fn f() -> i64 ensures { result == 7 } { let a = spin(1); 3 }
"#,
        ),
    ];

    for (label, src) in cases {
        assert_soundly_rejected(label, src);
    }
}

#[test]
fn report3_wasm_32bit_usize_and_aliasing_and_const_shadow() {
    let dir = std::env::temp_dir().join(format!("fang_r3_wasm_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // 1. 32-bit usize overflow MUST be rejected by WASM bindgen, even though 64-bit passes.
    let bad_usize = "pub fn dbl(a: usize) -> usize requires { a <= 4000000000 } { a + a }";
    let bad_chk = check_source(bad_usize).unwrap();
    assert!(verify_program(&bad_chk, SolverMode::Builtin).is_ok());
    let res = generate_bindings(&bad_chk, Path::new("dbl.fg"), "js", &dir.join("bad"));
    assert!(res.is_err(), "expected WASM bindgen to reject 32-bit usize overflow: {:?}", res);

    // Safe 32-bit usize MUST still succeed.
    let ok_usize = "pub fn dbl(a: usize) -> usize requires { a <= 1000000 } { a + a }";
    let ok_chk = check_source(ok_usize).unwrap();
    generate_bindings(&ok_chk, Path::new("dbl.fg"), "js", &dir.join("ok")).unwrap();
    let _ = std::fs::remove_dir_all(&dir);

    // 2. `two(&mut a, &a)` MUST be rejected with E0261.
    let alias_src = r#"
fn two(x: &mut [i64], y: &[i64]) -> i64 { 0 }
fn f() -> i64 {
    let mut a: [i64; 3] = [1, 2, 3];
    two(&mut a, &a)
}
"#;
    let alias_errs = check_source(alias_src).unwrap_err();
    assert!(
        alias_errs.iter().any(|d| d.code == "E0261"),
        "expected E0261 for two(&mut a, &a), got {:?}",
        alias_errs
    );

    // 3. `let`, param, `for` var, and `match` binding shadowing an existing `const` MUST be rejected with E0244.
    let const_shadow_cases = [
        "const LIMIT: i64 = 10;\nfn f() -> i64 { let LIMIT: i64 = 20; LIMIT }",
        "const LIMIT: i64 = 10;\nfn f(LIMIT: i64) -> i64 ensures { result == 10 } { LIMIT }",
        "const LIMIT: i64 = 10;\nfn f() -> i64 { for LIMIT in 0..3 { println(LIMIT); } 0 }",
        "const LIMIT: i64 = 10;\nenum O { Some(i64), None }\nfn f(o: O) -> i64 { match o { O::Some(LIMIT) => LIMIT, O::None => 0 } }",
    ];
    for src in const_shadow_cases {
        let cs_errs = check_source(src).unwrap_err();
        assert!(
            cs_errs.iter().any(|d| d.code == "E0244"),
            "expected E0244 for const shadow in:\n{}\ngot {:?}",
            src,
            cs_errs
        );
    }
}

#[test]
fn report3_ffi_requires_enforced_in_python_and_js() {
    let src = "pub fn sdiv(a: i64, b: i64) -> i64 requires { b > 0 && a > -1000 && a < 1000 } { a / b }";
    let checked = check_source(src).unwrap();
    let dir = std::env::temp_dir().join(format!("fang_r3_req_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // 1. JS/WASM RangeError enforcement
    let js_dir = dir.join("js");
    generate_bindings(&checked, Path::new("guard.fg"), "js", &js_dir).unwrap();
    if has_tool("node") {
        let out = Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                "import fs from 'fs'; import { pathToFileURL } from 'url';\n\
                 const { loadGuard } = await import(pathToFileURL(process.argv[1]).href);\n\
                 const lib = await loadGuard(fs.readFileSync(process.argv[2]));\n\
                 if (lib.sdiv(10n, 2n) !== 5n) throw new Error('expected 5n');\n\
                 let threw = false;\n\
                 try { lib.sdiv(10n, 0n); } catch (e) { threw = e instanceof RangeError; }\n\
                 if (!threw) throw new Error('expected RangeError on b=0');\n\
                 console.log('JS_REQ_OK');",
            ])
            .arg(js_dir.join("guard.mjs"))
            .arg(js_dir.join("guard.wasm"))
            .output()
            .unwrap();
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("JS_REQ_OK"),
            "JS requires test failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Python ValueError enforcement
    let py_dir = dir.join("py");
    generate_bindings(&checked, Path::new("guard.fg"), "python", &py_dir).unwrap();
    let py_cmd = ["python3", "python"].iter().find(|t| has_tool(t)).copied();
    if let Some(py) = py_cmd {
        let out = Command::new(py)
            .args([
                "-c",
                "import sys; sys.path.insert(0, sys.argv[1]); import guard\nassert guard.sdiv(10, 2) == 5\ntry:\n    guard.sdiv(10, 0)\n    raise AssertionError('expected ValueError')\nexcept ValueError:\n    print('PY_REQ_OK')",
            ])
            .arg(&py_dir)
            .output()
            .unwrap();
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("PY_REQ_OK"),
            "Python requires test failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn report3_cert_relative_reprove_and_subcommand_help() {
    let bin = env!("CARGO_BIN_EXE_fang");

    // 1. Per-command --help exits 0 with usage text.
    let help = Command::new(bin).args(["check", "--help"]).output().unwrap();
    assert!(help.status.success(), "fang check --help failed");
    assert!(
        String::from_utf8_lossy(&help.stdout).contains("usage: fang check"),
        "unexpected help output: {}",
        String::from_utf8_lossy(&help.stdout)
    );

    // 2. Relative cert paths + --verify --reprove
    let dir = std::env::temp_dir().join(format!("fang_r3_cert_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let fg = dir.join("ok.fg");
    let cert = dir.join("ok.cert.json");
    std::fs::write(&fg, "pub fn inc(x: i64) -> i64 requires { x < 10 } { x + 1 }\n").unwrap();

    let gen = Command::new(bin)
        .current_dir(&dir)
        .args(["cert", "ok.fg", "-o", "ok.cert.json"])
        .output()
        .unwrap();
    assert!(gen.status.success(), "cert gen failed: {}", String::from_utf8_lossy(&gen.stderr));

    let raw = std::fs::read_to_string(&cert).unwrap();
    assert!(
        raw.contains("\"entry\":\"ok.fg\""),
        "expected relative entry path in cert, got: {}",
        raw
    );

    let ver = Command::new(bin)
        .current_dir(&dir)
        .args(["cert", "--verify", "--reprove", "ok.cert.json"])
        .output()
        .unwrap();
    assert!(
        ver.status.success() && String::from_utf8_lossy(&ver.stdout).contains("\"reproved\":true"),
        "cert --verify --reprove failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ver.stdout),
        String::from_utf8_lossy(&ver.stderr)
    );

    let _ = std::fs::remove_dir_all(&dir);
}
