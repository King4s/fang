use std::fs;
use std::process::Command;

use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::backend_c::CBackend;
use fang::backend_wasm::WasmDirectBackend;
use fang::interp::eval_call;
use fang::prover::SolverMode;
use fang::{check_source, verify_program};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn range(&mut self, max: u64) -> u64 {
        self.next() % max
    }
}

fn has_tool(cmd: &str) -> bool {
    Command::new(cmd)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn gen_case_body(idx: usize, rng: &mut Rng) -> String {
    let kind = idx % 10;
    let a = (rng.range(900) as i64) + 1;
    let b = (rng.range(400) as i64) + 1;
    let c = (rng.range(50) as i64) + 1;
    let sh = (rng.range(12) as i64) + 1;
    match kind {
        0 => format!(
            "    let x: i64 = {a};\n    let y: i64 = {b};\n    (x + y) - (x / {c}) + (y % {c})\n"
        ),
        1 => format!(
            "    let x: i32 = {a};\n    let y: i32 = {b};\n    let z: i32 = if x > y {{ x - y }} else {{ y - x }};\n    (z * {c}) as i64\n"
        ),
        2 => format!(
            "    let x: u32 = {a};\n    let y: u32 = {b};\n    let m: u32 = (x & y) ^ (x | y);\n    ((m >> {sh}) + (x & 255)) as i64\n"
        ),
        3 => format!(
            "    let x: u64 = {a};\n    let y: u64 = {b};\n    let s: u64 = (x << {sh}) | (y & 63);\n    (s / {c}) as i64\n"
        ),
        4 => {
            let n = (rng.range(12) as i64) + 1;
            let step_max = n + c;
            format!(
                "    let mut i: i64 = 0;\n    let mut acc: i64 = {a};\n    while i < {n}\n        invariant {{ i >= 0 && i <= {n} && acc >= 0 && acc <= {a} + i * {step_max} }}\n        decreases {{ {n} - i }}\n    {{\n        acc = acc + i + {c};\n        i = i + 1;\n    }}\n    acc\n"
            )
        }
        5 => format!(
            "    let x: i64 = -{a};\n    let y: i64 = {b};\n    let q: i64 = x / {c};\n    let r: i64 = x % {c};\n    q * 100 + r + (y - {c})\n"
        ),
        6 => format!(
            "    let p: i64 = {a};\n    let q: i64 = {b};\n    let cond: bool = (p > q) && (p % {c} >= 0);\n    if cond {{ p + {c} }} else {{ q - {c} }}\n"
        ),
        7 => format!(
            "    let x: i64 = helper_mix({a}, {b});\n    let y: i64 = if x >= 0 {{ x % 97 }} else {{ 0 - (x % 97) }};\n    y + {c}\n"
        ),
        8 => {
            let d = if rng.range(2) == 0 { 0 } else { c };
            format!(
                "    let x: i64 = {a};\n    let y: i64 = {b};\n    let d: i64 = {d};\n    if d != 0 && (x / d) > 10 {{ x + y }} else {{ y - x }}\n"
            )
        }
        _ => format!(
            "    let x: i32 = {a};\n    let y: i32 = {b};\n    let lo: i32 = if x < y {{ x }} else {{ y }};\n    let hi: i32 = if x > y {{ x }} else {{ y }};\n    ((hi - lo) + (lo & 127)) as i64\n"
        ),
    }
}

#[test]
fn specgap_4way_backend_differential_250() {
    let mut rng = Rng(0x5EEC_6A90_C0FF_EE01);
    let mut src = String::from(
        "#[total]\nfn helper_mix(a: i64, b: i64) -> i64\n    requires { a >= -10000 && a <= 10000 && b >= -10000 && b <= 10000 }\n    ensures { result >= -50000 && result <= 50000 }\n{\n    let m: i64 = if a >= 0 && b >= 0 { a & b } else { 0 };\n    let masked: i64 = if a >= 0 && b >= 0 { m & 255 } else { 0 };\n    (a * 2) - b + masked\n}\n\n",
    );
    let mut main_body = String::from("pub fn main() {\n");
    for i in 0..250 {
        let body = gen_case_body(i, &mut rng);
        src.push_str(&format!("#[total]\npub fn eval_case_{}() -> i64 {{\n{}}}\n\n", i, body));
        main_body.push_str(&format!("    println(eval_case_{}());\n", i));
    }
    main_body.push_str("}\n");
    src.push_str(&main_body);

    let checked = check_source(&src).expect("250-program specgap batch must typecheck");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        vrep.is_ok(),
        "250-program specgap batch failed verification: {}/{} ({:?})",
        vrep.proved,
        vrep.total_vcs,
        vrep.failures.first()
    );

    // Way 1: Interpreter
    let mut interp_vals = Vec::with_capacity(250);
    for i in 0..250 {
        let v = eval_call(&checked, &format!("eval_case_{}", i), vec![])
            .unwrap_or_else(|e| panic!("interp failed on eval_case_{}: {}", i, e));
        let n = match v {
            fang::interp::Value::Int(n) => n,
            other => panic!("expected int for eval_case_{}, got {:?}", i, other),
        };
        interp_vals.push(n);
    }

    let dir = std::env::temp_dir().join(format!("fang_specgap_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    // Way 2: Native Rust (single batched verified binary)
    let rs_exe = dir.join(format!("batch_rs{}", TargetSpec::Native.default_extension_with_dot()));
    let rs_opts = CodegenOptions {
        target: TargetSpec::Native,
        release: false,
        verified: true,
        emit_rs: None,
        output_path: rs_exe.clone(),
    };
    let rs_art = RustNativeBackend.build(&checked, &rs_opts).expect("Rust batch build");
    let rs_out = Command::new(&rs_art.output_path).output().expect("Rust batch run");
    assert!(rs_out.status.success(), "Rust stderr: {}", String::from_utf8_lossy(&rs_out.stderr));
    let rs_vals: Vec<i128> = String::from_utf8_lossy(&rs_out.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.trim().parse::<i128>().unwrap())
        .collect();
    assert_eq!(rs_vals.len(), 250);
    for i in 0..250 {
        assert_eq!(rs_vals[i], interp_vals[i], "Interp vs Rust mismatch on eval_case_{}", i);
    }

    // Way 3: Portable C11 (always check emit; execute when gcc/clang present)
    let c_src = CBackend::try_emit_source(&checked, false).expect("C11 emit for 250 cases");
    assert!(c_src.contains("eval_case_249"));
    if has_tool("gcc") || has_tool("clang") {
        let c_exe = dir.join(format!("batch_c{}", TargetSpec::Native.default_extension_with_dot()));
        let c_opts = CodegenOptions {
            target: TargetSpec::Native,
            release: false,
            verified: true,
            emit_rs: None,
            output_path: c_exe,
        };
        let c_art = CBackend.build(&checked, &c_opts).expect("C11 batch build");
        let c_out = Command::new(&c_art.output_path).output().expect("C11 batch run");
        assert!(c_out.status.success(), "C11 stderr: {}", String::from_utf8_lossy(&c_out.stderr));
        let c_vals: Vec<i128> = String::from_utf8_lossy(&c_out.stdout)
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| l.trim().parse::<i128>().unwrap())
            .collect();
        assert_eq!(c_vals.len(), 250);
        for i in 0..250 {
            assert_eq!(c_vals[i], interp_vals[i], "Interp vs C11 mismatch on eval_case_{}", i);
        }
    } else {
        if std::env::var_os("FANG_REQUIRE_ALL_TARGETS").is_some() {
            panic!("FANG_REQUIRE_ALL_TARGETS is set, but gcc/clang is not available on PATH");
        }
        eprintln!("[FANG-SKIP] specgap_4way_fuzz: gcc/clang not found; C11 emission verified for 250/250 cases (execution skipped)");
    }

    // Way 4: Direct WASM (50-program scalar subset)
    let mut w_src = String::from(
        "#[total]\nfn helper_mix(a: i64, b: i64) -> i64\n    requires { a >= -10000 && a <= 10000 && b >= -10000 && b <= 10000 }\n    ensures { result >= -50000 && result <= 50000 }\n{\n    let m: i64 = if a >= 0 && b >= 0 { a & b } else { 0 };\n    let masked: i64 = if a >= 0 && b >= 0 { m & 255 } else { 0 };\n    (a * 2) - b + masked\n}\n\n",
    );
    let mut wrng = Rng(0x0A5A_5EED_1234_5678);
    for i in 0..50 {
        let body = gen_case_body(i, &mut wrng);
        w_src.push_str(&format!("#[total]\npub fn w_{}() -> i64 {{\n{}}}\n\n", i, body));
    }
    let w_checked = check_source(&w_src).expect("WASM 50-case subset must typecheck");
    assert!(verify_program(&w_checked, SolverMode::Builtin).is_ok());
    let w_path = dir.join("batch50.wasm");
    let w_opts = CodegenOptions {
        target: TargetSpec::Wasm32,
        release: false,
        verified: true,
        emit_rs: None,
        output_path: w_path.clone(),
    };
    WasmDirectBackend.build(&w_checked, &w_opts).expect("WASM direct build");
    let w_bytes = fs::read(&w_path).unwrap();
    assert!(w_bytes.len() > 8 && &w_bytes[0..8] == b"\0asm\x01\0\0\0");

    if has_tool("node") {
        let script = format!(
            "const fs=require('fs');const bytes=fs.readFileSync({});WebAssembly.instantiate(bytes,{{}}).then(({{instance}})=>{{const out=[];for(let i=0;i<50;i++)out.push(instance.exports['w_'+i]().toString());console.log(out.join('\\n'));}});",
            serde_path_literal(&w_path.to_string_lossy())
        );
        let n_out = Command::new("node").args(["-e", &script]).output().expect("node run wasm");
        assert!(n_out.status.success(), "node stderr: {}", String::from_utf8_lossy(&n_out.stderr));
        let w_vals: Vec<i128> = String::from_utf8_lossy(&n_out.stdout)
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| l.trim().parse::<i128>().unwrap())
            .collect();
        assert_eq!(w_vals.len(), 50);
        for (i, &w_val) in w_vals.iter().enumerate().take(50) {
            let expected = match eval_call(&w_checked, &format!("w_{}", i), vec![]).unwrap() {
                fang::interp::Value::Int(n) => n,
                other => panic!("unexpected {:?}", other),
            };
            assert_eq!(w_val, expected, "Interp vs WASM mismatch on w_{}", i);
        }
    } else {
        if std::env::var_os("FANG_REQUIRE_ALL_TARGETS").is_some() {
            panic!("FANG_REQUIRE_ALL_TARGETS is set, but node is not available on PATH");
        }
        eprintln!("[FANG-SKIP] specgap_4way_fuzz: node not found; WASM binary header verified for 50-case module (execution skipped)");
    }

    let _ = fs::remove_dir_all(&dir);
}

fn serde_path_literal(p: &str) -> String {
    format!("\"{}\"", p.replace('\\', "\\\\").replace('"', "\\\""))
}

trait TargetExt {
    fn default_extension_with_dot(&self) -> String;
}
impl TargetExt for TargetSpec {
    fn default_extension_with_dot(&self) -> String {
        let ext = self.default_extension();
        if ext.is_empty() { String::new() } else { format!(".{}", ext) }
    }
}

#[test]
fn specgap_grammar_edge_cases() {
    let cases: Vec<(&str, &str, i128)> = vec![
        ("unary_minus_prec", "-(3 + 4) + 10", 3),
        ("signed_div_trunc", "-7 / 3", -2),
        ("signed_mod_sign", "-7 % 3", -1),
        ("short_circuit_and_div0", "let d: i64 = 0; if d != 0 && (10 / d) > 1 { 1 } else { 42 }", 42),
        ("short_circuit_or_div0", "let d: i64 = 0; if d == 0 || (10 / d) > 1 { 7 } else { 0 }", 7),
        ("shift_edge_31", "(1 as i64) << 31", 2147483648),
        ("shift_edge_40", "(1 as i64) << 40", 1099511627776),
        ("signed_neg_cmp", "let a: i32 = -1; let b: i32 = 1; if a < b { 99 } else { 0 }", 99),
        ("if_else_chain", "let x: i64 = 5; if x < 0 { -1 } else if x == 0 { 0 } else { 1 }", 1),
        ("while_break", "let mut i: i64 = 0; while i < 10 invariant { i >= 0 && i <= 10 } decreases { 10 - i } { if i == 4 { break; } i = i + 1; } i", 4),
        ("while_continue", "let mut i: i64 = 0; let mut s: i64 = 0; while i < 6 invariant { i >= 0 && i <= 6 && s >= 0 && s <= i * 6 } decreases { 6 - i } { i = i + 1; if i % 2 == 0 { continue; } s = s + i; } s", 9),
        ("nested_while", "let mut i: i64 = 0; let mut s: i64 = 0; while i < 4 invariant { i >= 0 && i <= 4 && s >= 0 && s <= i * 3 } decreases { 4 - i } { let mut j: i64 = 0; while j < 3 invariant { j >= 0 && j <= 3 && s >= 0 && s <= i * 3 + j } decreases { 3 - j } { s = s + 1; j = j + 1; } i = i + 1; } s", 12),
        ("narrow_widen_cast", "let u: u8 = 255; let n: i32 = -1; (u as i64) + (n as i64)", 254),
        ("mul_prec", "2 + 3 * 4", 14),
        ("sub_left_assoc", "10 - 3 - 2", 5),
    ];

    let mut src = String::new();
    let mut main_body = String::from("pub fn main() {\n");
    for (idx, (_name, expr, _expected)) in cases.iter().enumerate() {
        src.push_str(&format!("#[total]\npub fn edge_{}() -> i64 {{\n    {}\n}}\n\n", idx, expr));
        main_body.push_str(&format!("    println(edge_{}());\n", idx));
    }
    main_body.push_str("}\n");
    src.push_str(&main_body);

    let checked = check_source(&src).expect("edge cases typecheck");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "edge cases unproved: {:?}", vrep.failures);

    for (idx, (name, _expr, expected)) in cases.iter().enumerate() {
        let v = eval_call(&checked, &format!("edge_{}", idx), vec![]).unwrap();
        assert_eq!(v, fang::interp::Value::Int(*expected), "interp edge {}", name);
    }

    let dir = std::env::temp_dir().join(format!("fang_edge_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let exe = dir.join(format!("edge_rs{}", TargetSpec::Native.default_extension_with_dot()));
    let opts = CodegenOptions {
        target: TargetSpec::Native,
        release: false,
        verified: true,
        emit_rs: None,
        output_path: exe,
    };
    let art = RustNativeBackend.build(&checked, &opts).expect("edge rust build");
    let out = Command::new(&art.output_path).output().expect("edge rust run");
    assert!(out.status.success());
    let vals: Vec<i128> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.trim().parse::<i128>().unwrap())
        .collect();
    for (idx, (name, _expr, expected)) in cases.iter().enumerate() {
        assert_eq!(vals[idx], *expected, "rust edge {}", name);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn specgap_builtin_vs_z3_soundness() {
    let z3_available = has_tool("z3");
    let programs: Vec<(&str, &str, bool)> = vec![
        // (name, source, known_refutable)
        ("ok_add_bound", "#[total] pub fn f(x: u32) -> u32 requires { x < 100 } ensures { result == x + 1 } { x + 1 }", false),
        ("ok_midpoint", "#[total] pub fn f(a: u32, b: u32) -> u32 requires { a <= b } ensures { result >= a && result <= b } { a + (b - a) / 2 }", false),
        ("ok_abs_diff", "#[total] pub fn f(a: u32, b: u32) -> u32 ensures { (a >= b && result == a - b) || (b > a && result == b - a) } { if a >= b { a - b } else { b - a } }", false),
        ("ok_clamp", "#[total] pub fn f(x: i32, lo: i32, hi: i32) -> i32 requires { lo <= hi } ensures { result >= lo && result <= hi } { if x < lo { lo } else if x > hi { hi } else { x } }", false),
        ("ok_div_guard", "#[total] pub fn f(a: i32, b: i32) -> i32 requires { a >= 0 && b > 0 } ensures { result >= 0 && result <= a } { a / b }", false),
        ("ok_sat_add", "#[total] pub fn f(a: u16, b: u16) -> u16 ensures { result >= a && result >= b } { if a > 65535 - b { 65535 } else { a + b } }", false),
        ("ok_bit_mask", "#[total] pub fn f(x: u32) -> u32 ensures { result <= 255 } { x & 255 }", false),
        ("ok_min2", "#[total] pub fn f(a: i32, b: i32) -> i32 ensures { result <= a && result <= b } { if a <= b { a } else { b } }", false),
        ("ok_max3", "#[total] pub fn f(a: i32, b: i32, c: i32) -> i32 ensures { result >= a && result >= b && result >= c } { let m: i32 = if a >= b { a } else { b }; if m >= c { m } else { c } }", false),
        ("ok_ring", "#[total] pub fn f(i: u32, n: u32) -> u32 requires { n > 0 && n <= 1000 && i < n } ensures { result < n } { if i + 1 == n { 0 } else { i + 1 } }", false),
        ("ok_mod_bound", "#[total] pub fn f(x: u32, n: u32) -> u32 requires { n > 0 } ensures { result < n } { x % n }", false),
        ("ok_digit", "#[total] pub fn f(b: u8) -> bool ensures { result == (b >= 48 && b <= 57) } { b >= 48 && b <= 57 }", false),
        ("ok_neg_safe", "#[total] pub fn f(x: i32) -> i32 requires { x > -1000 && x < 1000 } ensures { result > -1000 && result < 1000 } { -x }", false),
        ("ok_sub_nonneg", "#[total] pub fn f(a: i32, b: i32) -> i32 requires { a >= b && a <= 1000 && b >= -1000 } ensures { result >= 0 } { a - b }", false),
        ("ok_branch_eq", "#[total] pub fn f(x: i32) -> i32 requires { x >= 0 && x <= 100 } ensures { result >= 0 && result <= 200 } { if x < 50 { x * 2 } else { x + 50 } }", false),
        ("ok_double_half", "#[total] pub fn f(x: u32) -> u32 requires { x <= 1000 } ensures { result == x } { (x * 2) / 2 }", false),
        ("ok_u8_add", "#[total] pub fn f(a: u8, b: u8) -> u16 ensures { result <= 510 } { (a as u16) + (b as u16) }", false),
        ("ok_bool_and", "#[total] pub fn f(a: bool, b: bool) -> bool ensures { !result || a } { a && b }", false),
        ("ok_bool_or", "#[total] pub fn f(a: bool, b: bool) -> bool ensures { result || !a } { a || b }", false),
        ("ok_id_i64", "#[total] pub fn f(x: i64) -> i64 ensures { result == x } { x }", false),
        // Known-refutable / buggy cases: Builtin MUST NEVER report is_ok() == true!
        ("bad_mid_overflow", "#[total] pub fn f(a: u32, b: u32) -> u32 requires { a <= b } ensures { result >= a && result <= b } { (a + b) / 2 }", true),
        ("bad_u8_overflow", "#[total] pub fn f(a: u8, b: u8) -> u8 ensures { result >= a } { a + b }", true),
        ("bad_u32_underflow", "#[total] pub fn f(a: u32, b: u32) -> u32 ensures { result <= a } { a - b }", true),
        ("bad_div_zero", "#[total] pub fn f(a: i32, b: i32) -> i32 ensures { result <= a } { a / b }", true),
        ("bad_mod_zero", "#[total] pub fn f(a: u32, b: u32) -> u32 ensures { result <= a } { a % b }", true),
        ("bad_false_ens", "#[total] pub fn f(x: i32) -> i32 requires { x >= 0 && x < 100 } ensures { result > x + 1 } { x + 1 }", true),
        ("bad_wrong_clamp", "#[total] pub fn f(x: i32, lo: i32, hi: i32) -> i32 requires { lo <= hi } ensures { result >= lo && result <= hi } { x }", true),
        ("bad_i32_min_neg", "#[total] pub fn f(x: i32) -> i32 ensures { result != x } { -x }", true),
        ("bad_shift_oob", "#[total] pub fn f(x: u32, s: u32) -> u32 ensures { result >= 0 } { x << s }", true),
        ("bad_off_by_one", "#[total] pub fn f(i: u32, n: u32) -> u32 requires { n > 0 && n <= 100 && i < n } ensures { result < n } { i + 1 }", true),
        ("bad_unsat_post", "#[total] pub fn f(a: i32) -> i32 requires { a >= 0 && a <= 10 } ensures { result < 0 } { a }", true),
        ("bad_wrong_abs", "#[total] pub fn f(a: u32, b: u32) -> u32 ensures { result >= 0 && (a >= b && result == a - b || b > a && result == b - a) } { a - b }", true),
        ("bad_budget_neg", "#[total] pub fn f(bal: u32, cost: u32) -> u32 ensures { result <= bal } { bal - cost }", true),
        ("bad_sat_wrap", "#[total] pub fn f(a: u16, b: u16) -> u16 ensures { result >= a && result >= b } { a + b }", true),
        ("bad_ring_oob", "#[total] pub fn f(i: u32, n: u32) -> u32 requires { n > 0 && n <= 100 && i <= n } ensures { result < n } { if i + 1 == n { 0 } else { i + 1 } }", true),
        ("bad_max2", "#[total] pub fn f(a: i32, b: i32) -> i32 ensures { result >= a && result >= b } { a }", true),
        ("bad_min2", "#[total] pub fn f(a: i32, b: i32) -> i32 ensures { result <= a && result <= b } { a }", true),
        ("bad_branch_gap", "#[total] pub fn f(x: i32) -> i32 requires { x >= 0 && x <= 100 } ensures { result >= 50 } { if x > 50 { x } else { x } }", true),
        ("bad_digit_range", "#[total] pub fn f(b: u8) -> bool ensures { result == (b >= 48 && b <= 57) } { b >= 48 && b <= 58 }", true),
        ("bad_assert_false", "#[total] pub fn f(x: i32) -> i32 requires { x >= 0 } { assert { x > 0 }; x }", true),
    ];

    for (name, src, known_bad) in programs {
        let checked = check_source(src).unwrap_or_else(|e| panic!("{}: {:?}", name, e));
        let b_rep = verify_program(&checked, SolverMode::Builtin);
        if known_bad {
            assert!(!b_rep.is_ok(), "SOUNDNESS BUG: Builtin proved known-bad case '{}'!", name);
        }
        if z3_available && b_rep.is_ok() {
            let z_rep = verify_program(&checked, SolverMode::Z3);
            assert!(
                z_rep.failed == 0,
                "SOUNDNESS INVERSION: Builtin proved '{}' but Z3 refuted it! {:?}",
                name,
                z_rep.failures
            );
        }
    }
}
