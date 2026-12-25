use fang::prover::SolverMode;
use fang::repair::repair_source;
use fang::{check_source, run_interpreted, verify_program};

/// Simple deterministic xorshift64 PRNG so fuzzing is 100% reproducible.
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

/// Differential soundness fuzzer: generates 500 diverse Fang programs and guarantees:
/// 1) The prover never panics on extreme boundaries.
/// 2) Every program Fang proves safe runs in the checked interpreter with ZERO safety errors.
#[test]
fn differential_soundness_fuzz_500_programs() {
    let mut rng = Rng(0xF4A6_2026_1221_0001);
    let mut proved_and_ran = 0usize;
    let mut rejected = 0usize;

    for i in 0..500 {
        let kind = i % 8;
        let a = rng.range(-500, 500);
        let b = rng.range(-500, 500);
        let src = match kind {
            // 0: signed/unsigned arithmetic with/without guards
            0 => {
                let op = ["+", "-", "*"][i % 3];
                if i % 2 == 0 {
                    format!(
                        "pub fn f(x: i64, y: i64) -> i64 requires {{ x >= -1000 && x <= 1000 && y >= -1000 && y <= 1000 }} {{ x {} y }}\nfn main() {{ println(f({}, {})); }}",
                        op, a, b
                    )
                } else {
                    format!(
                        "pub fn f(x: u8) -> u8 {{ x + {} }}\nfn main() {{ println(f(250)); }}",
                        (i % 20) + 1
                    )
                }
            }
            // 1: division & modulo safety
            1 => {
                if b != 0 && i % 2 == 0 {
                    format!(
                        "pub fn f(x: i64, y: i64) -> i64 requires {{ y > 0 && x >= -10000 && x <= 10000 }} {{ x / y }}\nfn main() {{ println(f({}, {})); }}",
                        a,
                        b.abs().max(1)
                    )
                } else {
                    "pub fn f(x: i64, y: i64) -> i64 { x / y }\nfn main() { println(f(10, 0)); }".into()
                }
            }
            // 2: shift bounds safety
            2 => {
                let sh = (rng.next() % 12) as i64;
                format!(
                    "pub fn f(x: u8) -> u8 {{ x << {} }}\nfn main() {{ println(f(3)); }}",
                    sh
                )
            }
            // 3: slice indexing with/without bounds guard
            3 => {
                let idx = rng.next() % 6;
                if i % 2 == 0 {
                    format!(
                        "pub fn f(buf: &[i64], k: usize) -> i64 requires {{ k < buf.len() }} {{ buf[k] }}\nfn main() {{ let d: [i64; 4] = [1, 2, 3, 4]; println(f(d, {})); }}",
                        idx % 4
                    )
                } else {
                    format!(
                        "pub fn f(buf: &[i64], k: usize) -> i64 {{ buf[k] }}\nfn main() {{ let d: [i64; 4] = [1, 2, 3, 4]; println(f(d, {})); }}",
                        idx
                    )
                }
            }
            // 4: Vec push/pop/index
            4 => {
                let n = (rng.next() % 5) as usize;
                let mut pushes = String::new();
                for j in 0..n {
                    pushes.push_str(&format!("v.push({}); ", j as i64));
                }
                format!(
                    "pub fn f() -> i64 {{ let mut v: Vec<i64> = vec_new(); {}v.pop() }}\nfn main() {{ println(f()); }}",
                    pushes
                )
            }
            // 5: f64 division & sqrt_f64 safety
            5 => {
                if i % 2 == 0 {
                    format!(
                        "pub fn f(x: f64, y: f64) -> f64 requires {{ x >= 0.0 && y != 0.0 }} {{ sqrt_f64(x) / y }}\nfn main() {{ println(f({}.0, {}.0)); }}",
                        a.abs() + 1,
                        (b.abs() % 50) + 1
                    )
                } else {
                    "pub fn f(x: f64) -> f64 { sqrt_f64(x) }\nfn main() { println(f(-4.0)); }".into()
                }
            }
            // 6: for loops with invariants
            6 => {
                let lim = (rng.next() % 10) as i64 + 1;
                format!(
                    "pub fn f() -> i64 {{ let mut s: i64 = 0; for i in 0..{} invariant {{ s >= 0 && s <= i }} {{ s = s + 1; }} s }}\nfn main() {{ println(f()); }}",
                    lim
                )
            }
            // 7: enum + exhaustive match
            _ => {
                let v = (rng.next() % 3) as i64;
                format!(
                    "enum Tag {{ A(i64), B }}\npub fn f(x: i64) -> i64 requires {{ x >= -100 && x <= 100 }} {{ let t = if x >= 0 {{ Tag::A(x) }} else {{ Tag::B }}; match t {{ Tag::A(n) => n + 1, Tag::B => 0 }} }}\nfn main() {{ println(f({})); }}",
                    v - 1
                )
            }
        };

        let Ok(checked) = check_source(&src) else {
            continue;
        };
        let report = verify_program(&checked, SolverMode::Builtin);
        if report.is_ok() {
            let run = run_interpreted(&src);
            assert!(
                run.is_ok(),
                "SOUNDNESS BUG on case {}: Fang proved safe, but runtime failed!\nsource:\n{}\nerror: {:?}",
                i,
                src,
                run.err()
            );
            proved_and_ran += 1;
        } else {
            rejected += 1;
        }
    }

    assert!(proved_and_ran >= 150, "expected >= 150 proved programs, got {}", proved_and_ran);
    assert!(rejected >= 100, "expected >= 100 rejected unsafe programs, got {}", rejected);
}

/// Auto-repair fuzz test: generates 100 unguarded functions across overflow, div-by-zero,
/// bounds, shift, and f64 sqrt; confirms EVERY repaired program independently verifies cleanly.
#[test]
fn auto_repair_soundness_fuzz_100_programs() {
    let mut rng = Rng(0xAEAD_9911_2026_1221);
    let mut repaired_ok = 0usize;

    for i in 0..100 {
        let src = match i % 6 {
            0 => format!("pub fn f(x: u8) -> u8 {{ x + {} }}\n", (rng.next() % 40) + 1),
            1 => {
                let op = if i % 2 == 0 { "/" } else { "%" };
                format!("pub fn f(a: i64, b: i64) -> i64 {{ a {} b }}\n", op)
            }
            2 => "pub fn f(buf: &[i64], k: usize) -> i64 { buf[k] }\n".into(),
            3 => {
                let ty = if i % 2 == 0 { "u8" } else { "u32" };
                format!("pub fn f(x: {t}, s: usize) -> {t} {{ x << s }}\n", t = ty)
            }
            4 => "pub fn f(a: u32, b: u32) -> u32 { a * b }\n".into(),
            _ => "pub fn f(x: f64, y: f64) -> f64 { sqrt_f64(x) / y }\n".into(),
        };

        let res = repair_source(&src, SolverMode::Builtin);
        assert!(
            res.repaired,
            "auto-repair failed on case {}:\nsource:\n{}\npatched:\n{}",
            i, src, res.patched_source
        );
        let checked = check_source(&res.patched_source).unwrap();
        let rep = verify_program(&checked, SolverMode::Builtin);
        assert!(
            rep.is_ok(),
            "repaired case {} failed independent verification: {:?}",
            i,
            rep.failures
        );
        repaired_ok += 1;
    }

    assert_eq!(repaired_ok, 100);
}

/// f64 differential soundness fuzz: ensures proved f64 comparison/arithmetic contracts never
/// evaluate to false on concrete edge-case values (including 0.5, 0.1/0.2/0.3, 1e20, -0.0, NaN, Inf).
#[test]
fn f64_ensures_soundness_fuzz() {
    use fang::interp::{eval_call, Value};

    let cases: &[(&str, Vec<f64>)] = &[
        (
            "pub fn f(x: f64) -> bool ensures { result } { if x > 0.0 { return x >= 1.0; } true }",
            vec![0.5],
        ),
        (
            "pub fn f(a: f64, b: f64, c: f64) -> bool ensures { result } { (a + b) + c == a + (b + c) }",
            vec![0.1, 0.2, 0.3],
        ),
        (
            "pub fn f(x: f64) -> bool ensures { result } { x + 1.0 > x }",
            vec![1e20],
        ),
        (
            "pub fn f(x: f64) -> bool ensures { result } { x == x }",
            vec![f64::NAN],
        ),
        (
            "pub fn f(r: f64) -> bool ensures { result } { r >= 0.0 || r < 0.0 }",
            vec![f64::NAN],
        ),
        (
            "pub fn f(a: f64, b: f64) -> bool requires { !(b < a) } ensures { result } { a <= b }",
            vec![f64::NAN, 0.0],
        ),
        (
            "pub fn f(x: f64) -> bool ensures { result } { -x == 0.0 - x }",
            vec![f64::NAN],
        ),
        (
            "pub fn f(x: f64) -> bool requires { x != 0.0 } ensures { result } { (x / x) == 1.0 }",
            vec![f64::INFINITY],
        ),
        (
            "pub fn f(x: f64) -> bool ensures { result } { (-0.0 == x) || (x != 0.0) }",
            vec![f64::NAN],
        ),
        (
            "pub fn f(x: f64) -> bool ensures { result } { (0.5 < 1.0) && (-0.0 == 0.0) && ((1.0 / 2.0) == 0.5) }",
            vec![0.0],
        ),
    ];

    for (idx, (src, raw_args)) in cases.iter().enumerate() {
        let checked = check_source(src).unwrap();
        let rep = verify_program(&checked, SolverMode::Builtin);
        if rep.is_ok() {
            let args: Vec<Value> = raw_args.iter().copied().map(Value::Float).collect();
            let got = eval_call(&checked, "f", args).unwrap_or_else(|e| {
                panic!("SOUNDNESS BUG: proved f64 case {} crashed at runtime: {}", idx, e)
            });
            assert_eq!(
                got,
                Value::Bool(true),
                "SOUNDNESS BUG: proved f64 case {} returned {:?} for {:?}",
                idx,
                got,
                raw_args
            );
        }
    }
}
