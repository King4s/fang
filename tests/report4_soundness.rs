use std::path::Path;
use std::process::Command;

use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::bindgen::generate_bindings;
use fang::interp::{eval_call, Value};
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
        Err(_) => return,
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
fn report4_all_8_false_proofs_rejected() {
    let cases: &[(&str, &str)] = &[
        (
            "a1_index_self",
            "fn f() -> i64 ensures { result == 2 } { let mut a = [1, 2]; a[0] = if true { a[1] = 9; 1 } else { 0 }; a[1] }",
        ),
        (
            "a2_index_call",
            "fn setit(a: &mut [i64]) -> i64 requires { a.len() > 1 } ensures { result == 3 && a[1] == 9 } { a[1] = 9; 3 }\nfn f() -> i64 ensures { result == 2 } { let mut a = [1, 2]; a[0] = setit(&mut a); a[1] }",
        ),
        (
            "a3_field_self",
            "struct S { a: i64, b: i64 }\nfn f() -> i64 ensures { result == 2 } { let mut s = S { a: 1, b: 2 }; s.a = if true { s.b = 9; 1 } else { 0 }; s.b }",
        ),
        (
            "a4_vec_pop",
            "fn f() -> usize ensures { result == 2 } { let mut v: Vec<i64> = vec_new(); v.push(1); v.push(2); v[0] = v.pop(); v.len() }",
        ),
        (
            "a5_index_order",
            "fn f() -> i64 ensures { result == 2 } { let mut a = [1, 2]; let mut i: usize = 0; a[i] = if true { i = 1; 7 } else { 0 }; a[1] }",
        ),
        (
            "b1_vec_pop_oob",
            "fn f() -> usize { let mut v: Vec<i64> = vec_new(); v.push(1); v.push(2); v[1] = v.pop(); v.len() }",
        ),
        (
            "b2_index_oob",
            "fn f() -> i64 { let mut a = [1, 2]; let mut i: usize = 0; a[i] = if true { i = 900000000; 7 } else { 0 }; a[1] }",
        ),
        (
            "c1_str_len",
            "fn f() -> i64 ensures { result == 1 } { let mut x = 1; let s = str_from(\"abc\"); let n = str_len(if true { x = 5; s } else { s }); x }",
        ),
    ];

    for (label, src) in cases {
        assert_soundly_rejected(label, src);
    }

    // Interpreter must match Rust's RHS-before-index order for `a5_index_order` (returns 7).
    let a5 = "fn f() -> i64 { let mut a = [1, 2]; let mut i: usize = 0; a[i] = if true { i = 1; 7 } else { 0 }; a[1] }";
    let chk = check_source(a5).unwrap();
    assert_eq!(eval_call(&chk, "f", vec![]).unwrap(), Value::Int(7));
}

#[test]
fn report4_vec_field_push_rejected_and_non_copy_struct_compiles() {
    let bad = "struct S { v: Vec<i64> }\nfn f() { let mut s = S { v: vec_new() }; s.v.push(2); }";
    let errs = check_source(bad).unwrap_err();
    assert!(
        errs.iter().any(|d| d.code == "E0245"),
        "expected E0245 for s.v.push(2), got {:?}",
        errs
    );

    let ok = "struct S { v: Vec<i64> }\nfn main() { let s = S { v: vec_new() }; println(s.v.len()); }";
    let chk = check_source(ok).unwrap();
    let dir = std::env::temp_dir().join(format!("fang_r4_copy_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let opts = CodegenOptions {
        target: TargetSpec::Native,
        release: false,
        verified: true,
        emit_rs: None,
        output_path: dir.join("non_copy_bin"),
    };
    let res = RustNativeBackend.build(&chk, &opts);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(res.is_ok(), "non-Copy struct with Vec failed rustc: {:?}", res);
}

#[test]
fn report4_ffi_mod_requires_arg_ranges_and_go_checks() {
    let src = "\
pub fn half(n: i64) -> i64 requires { n % 2 == 0 && n > -1000 && n < 1000 } { n / 2 }\n\
pub fn id_u8(x: u8) -> u8 { x }\n";
    let chk = check_source(src).unwrap();
    let dir = std::env::temp_dir().join(format!("fang_r4_ffi_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // 1. JS/WASM: mod requires + u8 range check
    let js_dir = dir.join("js");
    generate_bindings(&chk, Path::new("r4.fg"), "js", &js_dir).unwrap();
    if has_tool("node") {
        let out = Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                "import fs from 'fs'; import { pathToFileURL } from 'url';\n\
                 const { loadR4 } = await import(pathToFileURL(process.argv[1]).href);\n\
                 const lib = await loadR4(fs.readFileSync(process.argv[2]));\n\
                 if (lib.half(4n) !== 2n) throw new Error('half(4)');\n\
                 if (lib.id_u8(255) !== 255) throw new Error('id_u8(255)');\n\
                 let t1 = false; try { lib.half(3n); } catch (e) { t1 = e instanceof RangeError; }\n\
                 let t2 = false; try { lib.id_u8(300); } catch (e) { t2 = e instanceof RangeError; }\n\
                 if (!t1 || !t2) throw new Error('missing RangeError: ' + t1 + ',' + t2);\n\
                 console.log('JS_R4_OK');",
            ])
            .arg(js_dir.join("r4.mjs"))
            .arg(js_dir.join("r4.wasm"))
            .output()
            .unwrap();
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("JS_R4_OK"),
            "JS R4 check failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Python: mod requires + u8 range check
    let py_dir = dir.join("py");
    generate_bindings(&chk, Path::new("r4.fg"), "python", &py_dir).unwrap();
    let py_cmd = ["python3", "python"].iter().find(|t| has_tool(t)).copied();
    if let Some(py) = py_cmd {
        let out = Command::new(py)
            .args([
                "-c",
                "import sys; sys.path.insert(0, sys.argv[1]); import r4\nassert r4.half(4) == 2\nassert r4.id_u8(255) == 255\ntry:\n    r4.half(3)\n    raise AssertionError('half(3)')\nexcept ValueError:\n    pass\ntry:\n    r4.id_u8(300)\n    raise AssertionError('id_u8(300)')\nexcept ValueError:\n    pass\nprint('PY_R4_OK')",
            ])
            .arg(&py_dir)
            .output()
            .unwrap();
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("PY_R4_OK"),
            "Python R4 check failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 3. Go wrapper emits precondition checks
    let go_dir = dir.join("go");
    generate_bindings(&chk, Path::new("r4.fg"), "go", &go_dir).unwrap();
    let go_src = std::fs::read_to_string(go_dir.join("r4.go")).unwrap();
    assert!(
        go_src.contains("if !(") && go_src.contains("panic(\"Fang precondition violated:"),
        "expected Go precondition check, got:\n{}",
        go_src
    );

    let _ = std::fs::remove_dir_all(&dir);
}
