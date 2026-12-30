use std::path::Path;
use std::process::Command;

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
        eprintln!("[FANG-SKIP] report6_c11_soundness: no C compiler (gcc/clang) on PATH; set FANG_REQUIRE_ALL_TARGETS=1 to fail");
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
        "fang_r6_{}_{}_{}",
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
fn report6_all_6_wrong_result_cases_fixed() {
    let cases: &[(&str, &str, &str, bool)] = &[
        (
            "w1_block_dropped",
            "fn f() -> i64 ensures { result == 7 } { let mut x = 1; let y = if true { x = 5; 2 } else { 3 }; x + y }\nfn main() { println(f()); }",
            "7",
            true,
        ),
        (
            "w2_return_dropped",
            "fn f(c: bool) -> i64 ensures { result == 9 || !c } { let y = if c { return 9; } else { 3 }; y }\nfn main() { println(f(true)); println(f(false)); }",
            "9\n3",
            true,
        ),
        (
            "w3_condition_dropped",
            "fn f() -> i64 ensures { result == 4 } { let mut x = 1; if if true { x = 4; true } else { false } { return x; } x + 100 }\nfn main() { println(f()); }",
            "4",
            true,
        ),
        (
            "w4_index_order",
            "fn f() -> i64 ensures { result == 7 } { let mut a = [1, 2]; let mut i: usize = 0; a[i] = if true { i = 1; 7 } else { 0 }; a[1] }\nfn main() { println(f()); }",
            "7",
            // Builtin proves via McCarthy read-over-write; checked below without Z3 because
            // smtlib.rs currently serializes Store/Select as uninterpreted Int symbols.
            false,
        ),
        (
            "w5_u8_shift",
            "fn f(a: u8) -> i64 ensures { result <= 255 } { (a << 4) as i64 }\nfn main() { println(f(255)); }",
            "240",
            true,
        ),
        (
            "w6_inner_shadow",
            "fn f() -> i64 ensures { result == 6 } { let x = 1; let mut r = 0; if x == 1 { let x = x + 5; r = x; } r }\nfn main() { println(f()); }",
            "6",
            true,
        ),
        (
            "match_stmts_return",
            "enum E { A(i64), B }\nfn f(e: E) -> i64 { let mut x = 2; let y = match e { E::A(v) => if v > 0 && v < 1000 { x = 10; v } else { return 5; }, E::B => 3 }; x + y }\nfn main() { println(f(E::A(2))); println(f(E::A(0))); println(f(E::B)); }",
            "12\n5\n5",
            false,
        ),
        (
            "while_cond_stmts",
            "fn f() -> i64 { let mut c = 0; while if c < 3 { c = c + 1; true } else { false } invariant { 0 <= c && c <= 3 } decreases { 3 - c } { let _k = c; } c }\nfn main() { println(f()); }",
            "3",
            false,
        ),
        (
            "short_circuit_side_effects",
            "fn f() -> i64 ensures { result == 1 } { let mut x = 1; let _a = false && (if true { x = 9; true } else { false }); let _b = true || (if true { x = 8; false } else { true }); x }\nfn main() { println(f()); }",
            "1",
            true,
        ),
        (
            "u16_i16_narrowing",
            "fn f(a: u16, b: i16) -> i64 requires { b >= 0 && b < 32767 } ensures { result >= 0 } { ((a << 8) as i64) + (((b + 1) & 127) as i64) }\nfn main() { println(f(65535, 10)); }",
            "65291",
            true,
        ),
        (
            "ltr_binary_order",
            "fn f() -> i64 ensures { result == 2 } { let mut x = 1; x + (if true { x = 5; 1 } else { 0 }) }\nfn main() { println(f()); }",
            "2",
            true,
        ),
    ];

    for (label, src, expected, verify) in cases {
        let (interp_out, c_out) = compile_and_run_c(label, src, *verify);
        assert_eq!(interp_out, *expected, "{} interp mismatch", label);
        if let Some(co) = c_out {
            assert_eq!(co, *expected, "{} C11 mismatch", label);
        }
    }

    let w4 = check_source("fn f() -> i64 ensures { result == 7 } { let mut a = [1, 2]; let mut i: usize = 0; a[i] = if true { i = 1; 7 } else { 0 }; a[1] }").unwrap();
    assert!(verify_program(&w4, SolverMode::Builtin).is_ok(), "w4_index_order builtin verify failed");
}

#[test]
fn report6_all_4_compile_failure_cases_fixed() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "k1_shadow",
            "fn f() -> i64 { let x = 1; let x = x + 1; x }\nfn main() { println(f()); }",
            "2",
        ),
        (
            "k2_mut_slice",
            "fn setm(a: &mut [i64], v: i64) requires { a.len() == 3 } { a[1] = v; }\nfn main() { let mut a = [4, 5, 6]; setm(&mut a, 9); println(a[1]); }",
            "9",
        ),
        (
            "k3_array_copy",
            "fn f() -> i64 { let mut a = [1, 2]; let b = a; a[0] = 9; b[0] }\nfn main() { println(f()); }",
            "1",
        ),
        (
            "k4_enum_payload",
            "enum O { Some(i64), None }\nfn f(c: bool) -> i64 { let o = if c { O::Some(3) } else { O::None }; match o { O::Some(v) => v, O::None => 0 } }\nfn main() { println(f(true)); println(f(false)); }",
            "3\n0",
        ),
    ];

    for (label, src, expected) in cases {
        let (interp_out, c_out) = compile_and_run_c(label, src, true);
        assert_eq!(interp_out, *expected, "{} interp mismatch", label);
        if let Some(co) = c_out {
            assert_eq!(co, *expected, "{} C11 mismatch", label);
        }
    }

    // Bindgen --lang c and --lang go emit C11 that compiles cleanly with -Wall -Wextra -Werror.
    let bg_src = "\
pub fn shift_stmt(a: u8, c: bool) -> i64 ensures { result <= 255 } {\n\
    let mut x: u8 = a;\n\
    let y = if c { x = a << 4; x as i64 } else { (a >> 2) as i64 };\n\
    y\n\
}\n";
    let chk = check_source(bg_src).unwrap();
    let dir = std::env::temp_dir().join(format!("fang_r6_bg_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for lang in ["c", "go"] {
        let sub = dir.join(lang);
        let files = generate_bindings(&chk, Path::new("r6bg.fg"), lang, &sub).unwrap();
        assert!(files.iter().any(|p| p.extension().is_some_and(|e| e == "c")));
        if let Some(cc) = find_cc() {
            let out = Command::new(cc)
                .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-c", "-o"])
                .arg(sub.join("r6bg.o"))
                .arg(sub.join("r6bg.c"))
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "bindgen --lang {} C compile failed:\n{}",
                lang,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
}

#[test]
fn report6_c11_differential_fuzz_200_programs() {
    let mut rng = Rng(0xC11F_2026_1225_0006);
    let mut src = String::from(
        "enum Opt { Some(i64), None }\n\
         fn set_idx(a: &mut [i64], idx: usize, v: i64) requires { idx < a.len() } { a[idx] = v; }\n",
    );
    let mut main_body = String::new();

    for i in 0..200usize {
        let a = rng.range(1, 20);
        let b = rng.range(1, 20);
        let c = rng.range(0, 1) == 1;
        let u8v = rng.range(0, 255);
        let u8s = rng.range(0, 7);
        let u16v = rng.range(0, 65535);
        let u16s = rng.range(0, 15);
        let body = match i % 10 {
            0 => format!(
                "let mut x: i64 = {a}; let y = if {c} {{ x = {b}; {a} }} else {{ x = x + 1; {b} }}; x + y"
            ),
            1 => format!(
                "let x: i64 = {a}; let y = if {c} {{ return {b}; }} else {{ x + 2 }}; y"
            ),
            2 => format!(
                "let mut x: i64 = {a}; if if {c} {{ x = {b}; true }} else {{ x = x + 3; false }} {{ return x; }} x + 100"
            ),
            3 => format!(
                "let mut arr = [{a}, {b}, 5]; let mut idx: usize = 0; arr[idx] = if {c} {{ idx = 1; {b} + 7 }} else {{ idx = 2; {a} + 3 }}; arr[0] + arr[1] * 2 + arr[2] * 3"
            ),
            4 => format!(
                "let v: u8 = {u8v}; let w: u16 = {u16v}; ((v << {u8s}) as i64) + ((w << {u16s}) as i64)"
            ),
            5 => format!(
                "let x: i64 = {a}; let mut r: i64 = 0; if x >= 0 {{ let x = x + {b}; let x = x * 2; r = x; }} r + x"
            ),
            6 => format!(
                "let mut arr = [{a}, {b}, 9]; let copy = arr; set_idx(&mut arr, 1, 77); copy[1] + arr[1]"
            ),
            7 => format!(
                "let o = if {c} {{ Opt::Some({a}) }} else {{ Opt::None }}; let mut z: i64 = 1; let r = match o {{ Opt::Some(v) => if v > 10 {{ z = {b}; v }} else {{ return v + 50; }}, Opt::None => 7 }}; r + z"
            ),
            8 => format!(
                "let mut x: i64 = {a}; let _p = {c} && (if true {{ x = {b}; true }} else {{ false }}); let _q = (!{c}) || (if true {{ x = x + 5; false }} else {{ true }}); x"
            ),
            _ => format!(
                "let mut s: i64 = 0; let mut k: i64 = 0; while if k < 4 {{ s = s + k; true }} else {{ false }} decreases {{ 4 - k }} {{ k = k + 1; if k == {} {{ break; }} }} s + k",
                (i % 4) + 1
            ),
        };
        src.push_str(&format!("fn f{i}() -> i64 {{ {body} }}\n"));
        main_body.push_str(&format!("println(f{i}());\n"));
    }
    src.push_str(&format!("fn main() {{\n{main_body}}}\n"));

    let (interp_out, c_out) = compile_and_run_c("fuzz200", &src, false);
    let interp_lines: Vec<&str> = interp_out.lines().collect();
    assert_eq!(interp_lines.len(), 200, "expected 200 interpreter output lines");
    if let Some(co) = c_out {
        let c_lines: Vec<&str> = co.lines().collect();
        assert_eq!(c_lines.len(), 200, "expected 200 C11 output lines");
        for i in 0..200 {
            assert_eq!(
                c_lines[i], interp_lines[i],
                "C11 vs interp mismatch in f{}: c={} vs interp={}",
                i, c_lines[i], interp_lines[i]
            );
        }
    }
}
