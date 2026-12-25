use std::path::Path;
use std::process::Command;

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

#[test]
fn report5_interp_break_continue_return() {
    let cases: &[(&str, &str, i128)] = &[
        (
            "i1_break_ignored",
            "fn f() -> i64 { let mut x = 1; let mut i = 0; while i < 3 decreases { 3 - i } { i = i + 1; if x == 2 { x = 3; } else { if i == 2 { break; } } } i }",
            2,
        ),
        (
            "i2_continue_leaks",
            "fn f() -> i64 { let mut y = 5; for i in 0..3 { if y == 5 { continue; } } if y == 9 { y = 1; } y }",
            5,
        ),
        (
            "i3_return_in_condition",
            "fn f() -> i64 { let mut x = 1; if (if true { if x == 1 { return 8; } 3 } else { 0 }) == 3 { x = 2; } x }",
            8,
        ),
        (
            "while_cond_return",
            "fn f() -> i64 { let mut x = 1; while (if true { if x == 1 { return 11; } true } else { false }) decreases { x } { x = 0; } x }",
            11,
        ),
        (
            "for_tail_break_no_leak",
            "fn f() -> i64 { let mut acc = 0; for i in 0..5 { acc = acc + 1; if i == 2 { break; } else { acc = acc + 0; } } acc }",
            3,
        ),
    ];

    for (label, src, expected) in cases {
        let chk = check_source(src).unwrap_or_else(|e| panic!("{} failed check: {:?}", label, e));
        let got = eval_call(&chk, "f", vec![])
            .unwrap_or_else(|e| panic!("{} interpreter error: {}", label, e));
        assert_eq!(got, Value::Int(*expected), "mismatch for {}", label);
    }
}

#[test]
fn report5_ffi_js_and_python_edge_cases() {
    let src = "\
struct P { x: u8, y: i64 }\n\
pub fn high_bit(a: u32) -> u32 requires { (a & 2147483648) == 2147483648 } { a }\n\
pub fn not_big(a: i64) -> i64 requires { a != 9007199254740993 } { a }\n\
pub fn field(p: P) -> i64 { p.x as i64 }\n\
pub fn first(b: &[u8]) -> u8 requires { b.len() > 0 } { b[0] }\n\
pub fn len_param(len: usize, b: &[u8]) -> usize requires { len < b.len() } { len }\n";
    let chk = check_source(src).unwrap();
    let dir = std::env::temp_dir().join(format!("fang_r5_ffi_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // 1. JS/WASM
    let js_dir = dir.join("js");
    generate_bindings(&chk, Path::new("w.fg"), "js", &js_dir).unwrap();
    if has_tool("node") {
        let out = Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                "import fs from 'fs'; import { pathToFileURL } from 'url';\n\
                 const { loadW } = await import(pathToFileURL(process.argv[1]).href);\n\
                 const lib = await loadW(fs.readFileSync(process.argv[2]));\n\
                 const mustThrow = (fn, name) => { let ok = false; try { fn(); } catch (e) { ok = e instanceof RangeError; } if (!ok) throw new Error('expected RangeError: ' + name); };\n\
                 if (lib.high_bit(2147483648) !== 2147483648) throw new Error('high_bit');\n\
                 mustThrow(() => lib.high_bit(0), 'high_bit(0)');\n\
                 if (lib.not_big(9007199254740992n) !== 9007199254740992n) throw new Error('not_big(2^53)');\n\
                 mustThrow(() => lib.not_big(9007199254740993n), 'not_big(2^53+1)');\n\
                 if (lib.field({ x: 42, y: 0 }) !== 42n) throw new Error('field(42)');\n\
                 mustThrow(() => lib.field({ x: 300, y: 0 }), 'field(300)');\n\
                 if (lib.first([7, 8]) !== 7) throw new Error('first([7,8])');\n\
                 if (lib.first(new Uint8Array([9])) !== 9) throw new Error('first(u8)');\n\
                 mustThrow(() => lib.first([300]), 'first([300])');\n\
                 if (lib.len_param(1, [7, 8]) !== 1) throw new Error('len_param(1)');\n\
                 mustThrow(() => lib.len_param(2, [7, 8]), 'len_param(2)');\n\
                 console.log('JS_R5_OK');",
            ])
            .arg(js_dir.join("w.mjs"))
            .arg(js_dir.join("w.wasm"))
            .output()
            .unwrap();
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("JS_R5_OK"),
            "JS R5 check failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Python
    let py_dir = dir.join("py");
    generate_bindings(&chk, Path::new("w.fg"), "python", &py_dir).unwrap();
    let py_cmd = ["python3", "python"].iter().find(|t| has_tool(t)).copied();
    if let Some(py) = py_cmd {
        let out = Command::new(py)
            .args([
                "-c",
                "import sys; sys.path.insert(0, sys.argv[1]); import w\n\
def must_valerr(fn, name):\n    try:\n        fn()\n    except ValueError:\n        return\n    raise AssertionError('expected ValueError: ' + name)\n\
assert w.high_bit(2147483648) == 2147483648\n\
must_valerr(lambda: w.high_bit(0), 'high_bit(0)')\n\
assert w.not_big(9007199254740992) == 9007199254740992\n\
must_valerr(lambda: w.not_big(9007199254740993), 'not_big(2^53+1)')\n\
assert w.field(w.P(x=42, y=0)) == 42\n\
must_valerr(lambda: w.P(x=300, y=0), 'P(x=300)')\n\
p = w.P(1, 0)\n\
def set_bad(): p.x = 300\n\
must_valerr(set_bad, 'p.x = 300')\n\
assert w.first(b'\\x07\\x08') == 7\n\
must_valerr(lambda: w.first([300]), 'first([300])')\n\
assert w.len_param(1, b'ab') == 1\n\
must_valerr(lambda: w.len_param(2, b'ab'), 'len_param(2)')\n\
print('PY_R5_OK')",
            ])
            .arg(&py_dir)
            .output()
            .unwrap();
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("PY_R5_OK"),
            "Python R5 check failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn report5_borrow_checker_rustc_parity() {
    let r1 = "struct S { v: Vec<i64>, n: i64 }\nfn f() -> i64 { let mut v: Vec<i64> = vec_new(); let s = S { v: v, n: 1 }; let t = s; let u = s; u.n + t.n }";
    let e1 = check_source(r1).unwrap_err();
    assert!(
        e1.iter().any(|d| d.code == "E0260"),
        "expected E0260 for r1_struct_moved_twice, got {:?}",
        e1
    );

    let r2 = "fn f() -> i64 { let mut v: Vec<i64> = vec_new(); v.push(5); v.push(1); v[v.pop() as usize] }";
    let e2 = check_source(r2).unwrap_err();
    assert!(
        e2.iter().any(|d| d.code == "E0261"),
        "expected E0261 for r2_pop_in_index, got {:?}",
        e2
    );

    let r3 = "fn setm(a: &mut [i64], v: i64) -> i64 requires { a.len() == 3 } ensures { result == v } { a[1] = v; v }\nfn main() { let mut a = [4, 5, 6]; println(setm(&mut a, a[0])); }";
    let e3 = check_source(r3).unwrap_err();
    assert!(
        e3.iter().any(|d| d.code == "E0261"),
        "expected E0261 for r3_read_while_borrowed, got {:?}",
        e3
    );

    // Valid code: Copy struct moved twice, and reading a[0] before &mut a
    let ok = "\
struct C { x: i64, y: i64 }\n\
fn copy_twice() -> i64 ensures { result == 6 } { let c = C { x: 1, y: 2 }; let t = c; let u = c; t.x + t.y + u.x + u.y }\n\
fn setm_rev(v: i64, a: &mut [i64]) -> i64 requires { a.len() == 3 } ensures { result == v } { a[1] = v; v }\n\
fn call_rev() -> i64 ensures { result == 4 } { let mut a = [4, 5, 6]; setm_rev(a[0], &mut a) }\n";
    let chk = check_source(ok).unwrap_or_else(|e| panic!("valid code rejected: {:?}", e));
    let rep = verify_program(&chk, SolverMode::Builtin);
    assert!(rep.is_ok(), "builtin failed valid report5 parity program: {:?}", rep);
    if has_z3() {
        let zrep = verify_program(&chk, SolverMode::Z3);
        assert!(zrep.is_ok(), "z3 failed valid report5 parity program: {:?}", zrep);
    }
}
