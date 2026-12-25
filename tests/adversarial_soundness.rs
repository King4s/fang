use std::path::Path;
use std::process::Command;

use fang::bindgen::generate_bindings;
use fang::interp::{eval_call, Value};
use fang::prover::SolverMode;
use fang::{check_source, verify_program};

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

fn eval_bool_ok(label: &str, checked: &fang::ast::CheckedProgram, args: Vec<Value>) {
    let got = eval_call(checked, "f", args).unwrap_or_else(|e| {
        panic!("SOUNDNESS BUG ({}): proved program crashed at runtime: {}", label, e)
    });
    assert_eq!(
        got,
        Value::Bool(true),
        "SOUNDNESS BUG ({}): proved `ensures {{ result }}`, got {:?}",
        label,
        got
    );
}

/// 1. Vacuum/contradiction detector: if ANY satisfiable language feature introduces a contradiction
///    into the prover premises (like the old Vec::push Len(Store) bug), `ensures { false }` proves.
#[test]
fn vacuum_check_never_proves_false() {
    // Sanity check: an genuinely UNSAT precondition MUST prove `ensures { false }`.
    let unsat = "fn unsat_req(x: i64) -> i64 requires { x > 0 && x < 0 } ensures { false } { x }";
    let u_chk = check_source(unsat).expect("sanity unsat_req should typecheck");
    assert!(
        verify_program(&u_chk, SolverMode::Builtin).is_ok(),
        "sanity check failed: unsatisfiable requires should prove ensures {{ false }}"
    );

    let cases: &[(&str, &str)] = &[
        (
            "01_vec_push_pop_index",
            "fn f() -> i64 ensures { false } { let mut v: Vec<i64> = vec_new(); v.push(10); v.push(32); let last = v.pop(); v[0] + last }",
        ),
        (
            "02_vec_push_while_pop",
            "fn f() -> i64 ensures { false } { let mut v: Vec<i64> = vec_new(); let mut i: i64 = 0; while i < 3 invariant { 0 <= i && i <= 3 && v.len() as i64 == i } decreases { 3 - i } { v.push(i); i = i + 1; } v.pop() }",
        ),
        (
            "03_array_mutate_read",
            "fn f() -> i64 ensures { false } { let mut a: [i64; 3] = [1, 2, 3]; a[1] = 9; a[0] + a[1] }",
        ),
        (
            "04_slice_imm_read",
            "fn f(a: &[i64]) -> i64 requires { a.len() >= 2 } ensures { false } { a[1] }",
        ),
        (
            "05_slice_mut_helper",
            "fn set0(a: &mut [i64], v: i64) requires { a.len() > 0 } { a[0] = v; }\nfn f(a: &mut [i64]) -> i64 requires { a.len() >= 1 } ensures { false } { set0(a, 7); a[0] }",
        ),
        (
            "06_for_loop_break",
            "fn f(a: i64, b: i64) -> i64 requires { 0 <= a && a <= 10 && 0 <= b && b <= 10 } ensures { false } { for i in a..b invariant { a <= i && i <= b } { if i == 3 { break; } } 0 }",
        ),
        (
            "07_while_loop_break",
            "fn f() -> i64 ensures { false } { let mut x = 0; let mut i = 0; while i < 10 invariant { 0 <= i && i <= 10 } decreases { 10 - i } { i = i + 1; if i == 4 { x = 5; break; } } x }",
        ),
        (
            "08_if_let_shadowing",
            "fn f(x: i64) -> i64 requires { x >= -100 && x <= 100 } ensures { false } { let y = 1; if x >= 0 { let x = 99; let y = 55; println(x + y); } x + y }",
        ),
        (
            "09_short_circuit_and_or",
            "fn ok(x: i64) -> bool ensures { result ==> x > 0 } { x > 0 }\nfn f(a: bool, x: i64) -> bool ensures { false } { (a && ok(x)) || (x > 10 && ok(x)) }",
        ),
        (
            "10_result_try_propagation",
            "enum Res { Ok(i64), Err(i64) }\nfn step(x: i64) -> Res { if x > 10 || x < -10 { return Res::Err(1); } Res::Ok(x + 1) }\nfn f(x: i64) -> Res ensures { false } { let a = step(x)?; step(a) }",
        ),
        (
            "11_enum_match_payload",
            "enum Opt { None, Some(i64) }\nfn f(x: i64) -> i64 requires { x >= -10 && x <= 10 } ensures { false } { let o = if x >= 0 { Opt::Some(x) } else { Opt::None }; match o { Opt::Some(v) => v, Opt::None => 0 } }",
        ),
        (
            "12_struct_field_mut",
            "struct Pt { x: i64, y: i64 }\nfn f() -> i64 ensures { false } { let mut p = Pt { x: 2, y: 3 }; p.x = 5; p.x + p.y }",
        ),
        (
            "13_bytestr_len_index",
            "fn f() -> u8 ensures { false } { let b = b\"hello\"; if b.len() > 1 { return b[1]; } 0 }",
        ),
        (
            "14_forall_precondition",
            "fn f(a: &[i64]) -> i64 requires { a.len() >= 1 && forall i in 0..a.len() { a[i] >= 0 } } ensures { false } { a[0] }",
        ),
        (
            "15_neg_div_mod",
            "fn f() -> i64 ensures { false } { let a = 0 - 7; let q = a / 3; let r = a % 3; q + r }",
        ),
        (
            "16_unsigned_shifts_bitwise",
            "fn f(a: u8, b: u16, c: u32, d: u64) -> u64 ensures { false } { ((a << 2) as u64) ^ ((b >> 1) as u64) ^ ((c & 255) as u64) ^ (d | 1) }",
        ),
        (
            "17_f64_ops_sqrt_casts",
            "fn f(x: f64, n: i64) -> i64 requires { x >= 0.0 && x <= 100.0 && n > 0 && n < 10 } ensures { false } { let y = (sqrt_f64(x) + (n as f64)) - 1.0; if y >= 0.0 && y <= 100.0 { return y as i64; } 0 }",
        ),
        (
            "18_total_while_countdown",
            "#[total]\nfn f(n: i64) -> i64 requires { n >= 0 && n <= 10 } ensures { false } { let mut k = n; while k > 0 invariant { k >= 0 } decreases { k } { k = k - 1; } k }",
        ),
        (
            "19_mutated_and_shadowed_param",
            "fn f(x: i64) -> i64 requires { x >= 0 && x < 100 } ensures { false } { let mut y = x; y = y + 1; let x = y + 1; x }",
        ),
        (
            "20_nested_if_while_match",
            "enum Mode { A(i64), B }\nfn f(m: Mode, k: i64) -> i64 requires { k >= 0 && k <= 5 } ensures { false } { let mut acc = 0; let mut i = 0; while i < k invariant { 0 <= i && i <= k && acc >= 0 && acc <= i * 2 } decreases { k - i } { match m { Mode::A(v) => { if v > 0 { acc = acc + 1; } else { acc = acc + 2; } }, Mode::B => { acc = acc + 1; } } i = i + 1; } acc }",
        ),
    ];

    let check_z3 = has_z3();
    for (label, src) in cases {
        let checked = check_source(src)
            .unwrap_or_else(|e| panic!("vacuum case '{}' failed check_source: {:?}", label, e));
        let rep = verify_program(&checked, SolverMode::Builtin);
        assert!(
            !rep.is_ok(),
            "VACUUM BUG (Builtin) in '{}': satisfiable function proved `ensures {{ false }}` ({}/{} VCs)!",
            label,
            rep.proved,
            rep.total_vcs
        );
        if check_z3 {
            let zrep = verify_program(&checked, SolverMode::Z3);
            assert!(
                !zrep.is_ok(),
                "VACUUM BUG (Z3) in '{}': satisfiable function proved `ensures {{ false }}` ({}/{} VCs)!",
                label,
                zrep.proved,
                zrep.total_vcs
            );
        }
    }
}

/// 2. Full-language adversarial `ensures { result }` differential fuzzer across 16 templates
///    (320 programs). Any proved claim must evaluate to `true` on concrete edge-case inputs.
#[test]
fn adversarial_ensures_differential_fuzz() {
    let mut rng = Rng(0xAD7E_2026_1225_0016);
    let mut proved = 0usize;
    let mut rejected = 0usize;
    let check_z3 = has_z3();

    for t in 0..16usize {
        for iter in 0..20usize {
            let k = rng.range(1, 20);
            let neg_n = -rng.range(1, 15);
            let (src, arg_sets): (String, Vec<Vec<Value>>) = match t {
                // 0: mutated value param in ensures
                0 => {
                    let expr = if iter % 3 == 0 {
                        format!("x == {}", k)
                    } else if iter % 3 == 1 {
                        "x < 100".to_string()
                    } else {
                        "x >= 0".to_string()
                    };
                    (
                        format!(
                            "fn f(x: i64) -> bool requires {{ x >= 0 && x < 50 }} ensures {{ result }} {{ let _o = x; let x = x + {}; {} }}",
                            k, expr
                        ),
                        vec![vec![Value::Int(0)], vec![Value::Int(k as i128)], vec![Value::Int(49)]],
                    )
                }
                // 1: let-shadowed param/local inside if/block
                1 => {
                    let rhs = if iter % 2 == 0 { 100 } else { 1 };
                    (
                        format!(
                            "fn f(x: i64) -> bool requires {{ x == 1 }} ensures {{ result }} {{ let y = 1; if true {{ let x = 100; let y = 100; println(x + y); }} x == {} && y == {} }}",
                            rhs, rhs
                        ),
                        vec![vec![Value::Int(1)]],
                    )
                }
                // 2: while loop with break mutating tracked variable
                2 => {
                    let target = if iter % 2 == 0 { 0 } else { 7 };
                    (
                        format!(
                            "fn f() -> bool ensures {{ result }} {{ let mut x = 0; let mut i = 0; while i < 10 invariant {{ 0 <= i && i <= 10 }} decreases {{ 10 - i }} {{ i = i + 1; if i == {} {{ x = 7; break; }} }} x == {} }}",
                            (iter % 9) + 1,
                            target
                        ),
                        vec![vec![]],
                    )
                }
                // 3: for i in a..b with break
                3 => {
                    let claim = if iter % 2 == 0 { "a <= b" } else { "a >= 0" };
                    (
                        format!(
                            "fn f(a: i64, b: i64) -> bool requires {{ 0 <= a && a <= 10 && 0 <= b && b <= 10 }} ensures {{ result }} {{ for i in a..b invariant {{ a <= i && i <= b }} {{ if i == {} {{ break; }} }} {} }}",
                            iter % 6,
                            claim
                        ),
                        vec![vec![Value::Int(5), Value::Int(2)], vec![Value::Int(0), Value::Int(5)]],
                    )
                }
                // 4: short-circuit && with RHS helper call
                4 => {
                    let claim = if iter % 2 == 0 { "x > 0" } else { "a || true" };
                    (
                        format!(
                            "fn h(x: i64) -> bool ensures {{ result ==> x > 0 }} {{ x > 0 }}\nfn f(a: bool, x: i64) -> bool ensures {{ result }} {{ let _b = a && h(x); {} }}",
                            claim
                        ),
                        vec![
                            vec![Value::Bool(false), Value::Int(-5)],
                            vec![Value::Bool(true), Value::Int(3)],
                        ],
                    )
                }
                // 5: short-circuit || with RHS helper call
                5 => {
                    let claim = if iter % 2 == 0 { "x == 0" } else { "x > 0 || x <= 0" };
                    (
                        format!(
                            "fn h(x: i64) -> bool ensures {{ result ==> x == 0 }} {{ x == 0 }}\nfn f(a: bool, x: i64) -> bool ensures {{ result }} {{ let _b = a || h(x); {} }}",
                            claim
                        ),
                        vec![
                            vec![Value::Bool(true), Value::Int(9)],
                            vec![Value::Bool(false), Value::Int(0)],
                        ],
                    )
                }
                // 6: Result + ? early-return error path with ensures
                6 => {
                    let post = if iter % 2 == 0 { "result == true" } else { "false" };
                    let ret_ok = if iter % 3 == 0 { "true" } else { "false" };
                    (
                        format!(
                            "enum R {{ Ok(i64), Err(i64) }}\nfn sub(x: i64) -> R {{ if x < 0 {{ return R::Err(1); }} R::Ok(x) }}\nfn g(x: i64) -> R ensures {{ true }} {{ let _v = sub(x)?; R::Ok(1) }}\nfn f(x: i64) -> bool ensures {{ {} }} {{ match g(x) {{ R::Ok(_) => {}, R::Err(_) => true }} }}",
                            post, ret_ok
                        ),
                        vec![vec![Value::Int(-1)], vec![Value::Int(2)]],
                    )
                }
                // 7: &mut [T] call inside loop / straight-line
                7 => {
                    let claim = if iter % 2 == 0 { "a[0] == 1" } else { "a[0] >= 1" };
                    let val = if iter % 2 == 0 { 9 } else { 1 };
                    (
                        format!(
                            "fn poke(a: &mut [i64], v: i64) requires {{ a.len() > 0 }} {{ a[0] = v; }}\nfn f() -> bool ensures {{ result }} {{ let mut a: [i64; 3] = [1, 2, 3]; poke(&mut a, {}); {} }}",
                            val, claim
                        ),
                        vec![vec![]],
                    )
                }
                // 8: Vec push/pop/index
                8 => {
                    let claim = if iter % 2 == 0 {
                        format!("v[0] == 10 && last == {}", 20 + iter)
                    } else {
                        "v[0] == 99".to_string()
                    };
                    (
                        format!(
                            "fn f() -> bool ensures {{ result }} {{ let mut v: Vec<i64> = vec_new(); v.push(10); v.push({}); let last = v.pop(); {} }}",
                            20 + iter,
                            claim
                        ),
                        vec![vec![]],
                    )
                }
                // 9: negative signed division (truncating toward zero)
                9 => {
                    let d = (iter as i64 % 4) + 2;
                    let q_trunc = neg_n / d;
                    let q_eucl = neg_n.div_euclid(d);
                    let claim = if iter % 2 == 0 { q_trunc } else { q_eucl };
                    (
                        format!(
                            "fn f() -> bool ensures {{ result }} {{ let a = 0 - {}; (a / {}) == {} }}",
                            -neg_n, d, claim
                        ),
                        vec![vec![]],
                    )
                }
                // 10: negative signed modulo (truncating toward zero)
                10 => {
                    let d = (iter as i64 % 4) + 2;
                    let r_trunc = neg_n % d;
                    let r_eucl = neg_n.rem_euclid(d);
                    let claim = if iter % 2 == 0 { r_trunc } else { r_eucl };
                    (
                        format!(
                            "fn f() -> bool ensures {{ result }} {{ let a = 0 - {}; (a % {}) == {} }}",
                            -neg_n, d, claim
                        ),
                        vec![vec![]],
                    )
                }
                // 11: u8/u16/i16 shifts
                11 => {
                    let sh = (iter % 7) + 1;
                    let claim = if iter % 2 == 0 {
                        "((a << sh) <= 255)"
                    } else {
                        "((a << sh) >= a)"
                    };
                    (
                        format!(
                            "fn f(a: u8, sh: u8) -> bool requires {{ sh == {} }} ensures {{ result }} {{ {} }}",
                            sh, claim
                        ),
                        vec![vec![Value::Int(255), Value::Int(sh as i128)]],
                    )
                }
                // 12: u32/u64 high-bit arithmetic
                12 => {
                    let claim = if iter % 2 == 0 {
                        "x == 4294967280"
                    } else {
                        "x < 100"
                    };
                    (
                        format!(
                            "fn f() -> bool ensures {{ result }} {{ let x: u32 = 0xFFFF_FFF0; {} }}",
                            claim
                        ),
                        vec![vec![]],
                    )
                }
                // 13: f64 comparisons & arithmetic
                13 => {
                    let body = match iter % 4 {
                        0 => "if x > 0.0 { return x >= 1.0; } true",
                        1 => "(x + 1.0) > x",
                        2 => "x == x",
                        _ => "(0.5 < 1.0) && (-0.0 == 0.0)",
                    };
                    (
                        format!("fn f(x: f64) -> bool ensures {{ result }} {{ {} }}", body),
                        vec![
                            vec![Value::Float(0.5)],
                            vec![Value::Float(1e20)],
                            vec![Value::Float(f64::NAN)],
                            vec![Value::Float(f64::INFINITY)],
                        ],
                    )
                }
                // 14: f64 casts & sqrt_f64
                14 => {
                    let body = if iter % 2 == 0 {
                        "((x as i64) as f64) == x"
                    } else {
                        "sqrt_f64(x) >= 0.0"
                    };
                    (
                        format!(
                            "fn f(x: f64) -> bool requires {{ x >= 0.0 && x <= 10.0 }} ensures {{ result }} {{ {} }}",
                            body
                        ),
                        vec![vec![Value::Float(1.5)], vec![Value::Float(f64::NAN)]],
                    )
                }
                // 15: enum match + struct field mutation
                _ => {
                    let expect = if iter % 2 == 0 { 10 } else { 1 };
                    (
                        format!(
                            "struct Boxed {{ v: i64 }}\nenum E {{ A(i64), B }}\nfn f(x: i64) -> bool ensures {{ result }} {{ let e = if x > 0 {{ E::A(x) }} else {{ E::B }}; let mut b = Boxed {{ v: 1 }}; match e {{ E::A(n) => {{ if n > 0 {{ b.v = 10; }} }}, E::B => {{ b.v = 10; }} }} b.v == {} }}",
                            expect
                        ),
                        vec![vec![Value::Int(3)], vec![Value::Int(-1)], vec![Value::Int(0)]],
                    )
                }
            };

            let Ok(checked) = check_source(&src) else {
                continue;
            };
            let label = format!("t{}_i{}", t, iter);
            let rep = verify_program(&checked, SolverMode::Builtin);
            if rep.is_ok() {
                proved += 1;
                for args in &arg_sets {
                    eval_bool_ok(&label, &checked, args.clone());
                }
            } else {
                rejected += 1;
            }
            if check_z3 && iter < 3 {
                let zrep = verify_program(&checked, SolverMode::Z3);
                if zrep.is_ok() {
                    for args in &arg_sets {
                        eval_bool_ok(&format!("z3_{}", label), &checked, args.clone());
                    }
                }
            }
        }
    }

    assert!(proved >= 40, "expected >= 40 proved adversarial fuzz cases, got {}", proved);
    assert!(rejected >= 100, "expected >= 100 rejected adversarial fuzz cases, got {}", rejected);
}

/// 3. Cross-backend differential check: Interpreter vs C11 vs WASM/JS must agree bit-for-bit
///    on edge-case integer division/remainder, narrow shifts, high-bit unsigned values,
///    shadowed `let`, and IEEE-754 `f64 %`.
#[test]
fn cross_backend_differential_edge_cases() {
    let src = r#"
pub fn neg_div(a: i64, b: i64) -> i64 requires { b != 0 && a > -1000000 && a < 1000000 } { a / b }
pub fn neg_rem(a: i64, b: i64) -> i64 requires { b != 0 && a > -1000000 && a < 1000000 } { a % b }
pub fn shl_u8(a: u8, s: u8) -> u8 requires { s < 8 } { a << s }
pub fn shl_u16(a: u16, s: u8) -> u16 requires { s < 16 } { a << s }
pub fn shl_i16(a: i16, s: u8) -> i16 requires { s < 16 } { a << s }
pub fn high_u32() -> u32 { 0xFFFF_FFF0 }
pub fn high_u64() -> u64 { 0xFFFF_FFFF_FFFF_FFFE }
pub fn shadow_if(x: i64) -> i64 { if true { let x = 999; let _t = x; } x }
"#;
    let checked = check_source(src).unwrap();
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(rep.is_ok(), "edge module failed verification: {:?}", rep.failures);

    // 1. Interpreter baseline
    let i_neg_div = match eval_call(&checked, "neg_div", vec![Value::Int(-7), Value::Int(3)]).unwrap() {
        Value::Int(v) => v,
        other => panic!("unexpected {:?}", other),
    };
    let i_neg_rem = match eval_call(&checked, "neg_rem", vec![Value::Int(-7), Value::Int(3)]).unwrap() {
        Value::Int(v) => v,
        other => panic!("unexpected {:?}", other),
    };
    let i_shl_u8 = match eval_call(&checked, "shl_u8", vec![Value::Int(255), Value::Int(4)]).unwrap() {
        Value::Int(v) => v,
        other => panic!("unexpected {:?}", other),
    };
    let i_shl_u16 = match eval_call(&checked, "shl_u16", vec![Value::Int(0xABCD), Value::Int(4)]).unwrap() {
        Value::Int(v) => v,
        other => panic!("unexpected {:?}", other),
    };
    let i_shl_i16 = match eval_call(&checked, "shl_i16", vec![Value::Int(0x1234), Value::Int(4)]).unwrap() {
        Value::Int(v) => v,
        other => panic!("unexpected {:?}", other),
    };
    let i_high_u32 = match eval_call(&checked, "high_u32", vec![]).unwrap() {
        Value::Int(v) => v as u32,
        other => panic!("unexpected {:?}", other),
    };
    let i_high_u64 = match eval_call(&checked, "high_u64", vec![]).unwrap() {
        Value::Int(v) => v as u64,
        other => panic!("unexpected {:?}", other),
    };
    let i_shadow = match eval_call(&checked, "shadow_if", vec![Value::Int(42)]).unwrap() {
        Value::Int(v) => v,
        other => panic!("unexpected {:?}", other),
    };
    let expected = format!(
        "{} {} {} {} {} {} {} {}",
        i_neg_div, i_neg_rem, i_shl_u8, i_shl_u16, i_shl_i16, i_high_u32, i_high_u64, i_shadow
    );

    let dir = std::env::temp_dir().join(format!("fang_adv_xback_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // 2. C11 comparison
    let c_dir = dir.join("c");
    generate_bindings(&checked, Path::new("edge.fg"), "c", &c_dir).unwrap();
    let cc = ["gcc", "clang"].iter().find(|t| has_tool(t)).copied();
    if let Some(cc) = cc {
        let driver = c_dir.join("driver.c");
        let bin = c_dir.join("driver");
        std::fs::write(
            &driver,
            "#include <stdio.h>\n#include <stdint.h>\n#include \"edge.h\"\n\
             int main(void) {\n\
               printf(\"%lld %lld %u %u %d %u %llu %lld\", \
                 (long long)neg_div(-7, 3), (long long)neg_rem(-7, 3), \
                 (unsigned)shl_u8(255, 4), (unsigned)shl_u16(0xABCD, 4), \
                 (int)shl_i16(0x1234, 4), (unsigned)high_u32(), \
                 (unsigned long long)high_u64(), (long long)shadow_if(42));\n\
               return 0;\n}\n",
        )
        .unwrap();
        let st = Command::new(cc)
            .args(["-std=c11", "-o"])
            .arg(&bin)
            .arg(&driver)
            .arg(c_dir.join("edge.c"))
            .arg("-lm")
            .status()
            .unwrap();
        assert!(st.success(), "{} failed compiling C11 edge harness", cc);
        let out = Command::new(&bin).output().unwrap();
        assert!(out.status.success());
        let c_got = String::from_utf8_lossy(&out.stdout).trim().to_string();
        assert_eq!(c_got, expected, "C11 diverged from interpreter");
    }

    // 3. WASM/JS comparison
    let js_dir = dir.join("js");
    generate_bindings(&checked, Path::new("edge.fg"), "js", &js_dir).unwrap();
    if has_tool("node") {
        let out = Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                "import fs from 'fs'; import { pathToFileURL } from 'url';\n\
                 const { loadEdge } = await import(pathToFileURL(process.argv[1]).href);\n\
                 const lib = await loadEdge(fs.readFileSync(process.argv[2]));\n\
                 console.log([lib.neg_div(-7n, 3n), lib.neg_rem(-7n, 3n), lib.shl_u8(255, 4), \
                   lib.shl_u16(0xABCD, 4), lib.shl_i16(0x1234, 4), lib.high_u32(), \
                   lib.high_u64(), lib.shadow_if(42n)].join(' '));",
            ])
            .arg(js_dir.join("edge.mjs"))
            .arg(js_dir.join("edge.wasm"))
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "node edge harness failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let js_got = String::from_utf8_lossy(&out.stdout).trim().to_string();
        assert_eq!(js_got, expected, "WASM/JS diverged from interpreter");
    }

    // 4. IEEE-754 f64 modulo across Interpreter, C11 (-lm), and WASM/JS fallback
    let rem_src = "pub fn rem_f64(a: f64, b: f64) -> f64 requires { b != 0.0 } { a % b }";
    let rem_chk = check_source(rem_src).unwrap();
    let r_cases = [(1.0_f64, 0.1_f64), (1e20_f64, 3.0_f64), (-7.5_f64, 2.0_f64)];
    let r_interp: Vec<f64> = r_cases
        .iter()
        .map(|&(a, b)| match eval_call(&rem_chk, "rem_f64", vec![Value::Float(a), Value::Float(b)]).unwrap() {
            Value::Float(v) => v,
            other => panic!("unexpected {:?}", other),
        })
        .collect();
    let r_expected: Vec<u64> = r_interp.iter().map(|v| v.to_bits()).collect();

    if let Some(cc) = cc {
        let rc_dir = dir.join("rem_c");
        generate_bindings(&rem_chk, Path::new("rem.fg"), "c", &rc_dir).unwrap();
        let driver = rc_dir.join("driver.c");
        let bin = rc_dir.join("driver");
        std::fs::write(
            &driver,
            "#include <stdio.h>\n#include <stdint.h>\n#include <string.h>\n#include \"rem.h\"\n\
             static unsigned long long bits(double d) { uint64_t u; memcpy(&u, &d, 8); return (unsigned long long)u; }\n\
             int main(void) { printf(\"%llu %llu %llu\", bits(rem_f64(1.0, 0.1)), bits(rem_f64(1e20, 3.0)), bits(rem_f64(-7.5, 2.0))); return 0; }\n",
        )
        .unwrap();
        let st = Command::new(cc)
            .args(["-std=c11", "-o"])
            .arg(&bin)
            .arg(&driver)
            .arg(rc_dir.join("rem.c"))
            .arg("-lm")
            .status()
            .unwrap();
        assert!(st.success(), "{} failed compiling C11 rem harness", cc);
        let out = Command::new(&bin).output().unwrap();
        let got: Vec<u64> = String::from_utf8_lossy(&out.stdout)
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        assert_eq!(got, r_expected, "C11 fmod bits diverged from interpreter");
    }

    let rj_dir = dir.join("rem_js");
    let rj_res = generate_bindings(&rem_chk, Path::new("rem.fg"), "js", &rj_dir);
    if has_tool("node") && rj_res.is_ok() {
        let out = Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                "import fs from 'fs'; import { pathToFileURL } from 'url';\n\
                 const { loadRem } = await import(pathToFileURL(process.argv[1]).href);\n\
                 const lib = await loadRem(fs.readFileSync(process.argv[2]));\n\
                 const buf = new ArrayBuffer(8); const dv = new DataView(buf);\n\
                 const bits = (x) => { dv.setFloat64(0, x, true); return dv.getBigUint64(0, true).toString(); };\n\
                 console.log([bits(lib.rem_f64(1.0, 0.1)), bits(lib.rem_f64(1e20, 3.0)), bits(lib.rem_f64(-7.5, 2.0))].join(' '));",
            ])
            .arg(rj_dir.join("rem.mjs"))
            .arg(rj_dir.join("rem.wasm"))
            .output()
            .unwrap();
        assert!(out.status.success(), "node rem harness failed: {}", String::from_utf8_lossy(&out.stderr));
        let got: Vec<u64> = String::from_utf8_lossy(&out.stdout)
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        assert_eq!(got, r_expected, "WASM/JS fmod bits diverged from interpreter");
    }

    let _ = std::fs::remove_dir_all(&dir);
}
