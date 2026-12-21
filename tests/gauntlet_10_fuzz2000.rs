use fang::prover::SolverMode;
use fang::{check_source, run_interpreted, verify_program};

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

/// Stage 10A: 2,000-program differential soundness fuzzer covering u8/u32/u64/i64/usize/f64,
/// div/mod, shifts, bitwise (&/|/^), repeat arrays, slices, Vec, if/else, while, structs,
/// Result + ?, and integer casts.
#[test]
fn stage10_differential_soundness_fuzz_2000_programs() {
    let mut rng = Rng(0xF4A6_2026_1221_2000);
    let mut proved_and_ran = 0usize;
    let mut rejected = 0usize;
    let mut type_skipped = 0usize;

    for i in 0..2000 {
        let kind = i % 16;
        let a = rng.range(-1000, 1000);
        let b = rng.range(-1000, 1000);
        let u1 = rng.next() % 200;
        let u2 = rng.next() % 50;

        let src = match kind {
            // 0: u8 arithmetic
            0 => {
                let op = ["+", "-", "*"][i % 3];
                if i % 3 == 0 {
                    format!(
                        "pub fn f(x: u8, y: u8) -> u8 requires {{ x <= 10 && y <= 10 && x >= y }} {{ x {} y }}\nfn main() {{ println(f({}, {})); }}",
                        op,
                        (u1 % 5) + 5,
                        u2 % 5
                    )
                } else {
                    format!(
                        "pub fn f(x: u8) -> u8 {{ x {} {} }}\nfn main() {{ println(f(200)); }}",
                        op,
                        (u2 % 20) + 1
                    )
                }
            }
            // 1: u32 arithmetic
            1 => {
                let op = ["+", "-", "*"][i % 3];
                if i % 2 == 0 {
                    format!(
                        "pub fn f(x: u32, y: u32) -> u32 requires {{ x <= 50000 && y <= 50000 && x >= y }} {{ x {} y }}\nfn main() {{ println(f({}, {})); }}",
                        op,
                        (u1 % 100) + 100,
                        u2 % 100
                    )
                } else {
                    format!(
                        "pub fn f(x: u32, y: u32) -> u32 {{ x {} y }}\nfn main() {{ println(f(10, 20)); }}",
                        op
                    )
                }
            }
            // 2: u64 arithmetic
            2 => {
                let op = ["+", "-", "*"][i % 3];
                if i % 2 == 0 {
                    format!(
                        "pub fn f(x: u64, y: u64) -> u64 requires {{ x <= 1000000 && y <= 1000000 && x >= y }} {{ x {} y }}\nfn main() {{ println(f({}, {})); }}",
                        op,
                        (u1 % 50) + 50,
                        u2 % 50
                    )
                } else {
                    format!(
                        "pub fn f(x: u64, y: u64) -> u64 {{ x {} y }}\nfn main() {{ println(f(5, 9)); }}",
                        op
                    )
                }
            }
            // 3: i64 arithmetic + negation
            3 => {
                if i % 3 == 0 {
                    let op = ["+", "-", "*"][i % 3];
                    format!(
                        "pub fn f(x: i64, y: i64) -> i64 requires {{ x >= -10000 && x <= 10000 && y >= -10000 && y <= 10000 }} {{ x {} y }}\nfn main() {{ println(f({}, {})); }}",
                        op, a, b
                    )
                } else if i % 3 == 1 {
                    "pub fn f(x: i64) -> i64 requires { x > -1000000 && x < 1000000 } { -x }\nfn main() { println(f(-42)); }".into()
                } else {
                    "pub fn f(x: i64) -> i64 { -x }\nfn main() { println(f(1)); }".into()
                }
            }
            // 4: div & rem (signed and unsigned)
            4 => {
                let op = if i % 2 == 0 { "/" } else { "%" };
                if i % 4 == 0 {
                    format!(
                        "pub fn f(x: u32, y: u32) -> u32 requires {{ y > 0 }} {{ x {} y }}\nfn main() {{ println(f({}, {})); }}",
                        op,
                        u1 + 1,
                        (u2 % 17) + 1
                    )
                } else if i % 4 == 1 {
                    format!(
                        "pub fn f(x: i64, y: i64) -> i64 requires {{ y > 0 && x >= -10000 && x <= 10000 }} {{ x {} y }}\nfn main() {{ println(f({}, {})); }}",
                        op,
                        a,
                        (b.abs() % 19) + 1
                    )
                } else {
                    format!(
                        "pub fn f(x: i64, y: i64) -> i64 {{ x {} y }}\nfn main() {{ println(f(10, 0)); }}",
                        op
                    )
                }
            }
            // 5: shifts << and >> on u8/u32/u64
            5 => {
                let ty = ["u8", "u32", "u64"][i % 3];
                let sh_op = if i % 2 == 0 { ">>" } else { "<<" };
                let max_bits = [8, 32, 64][i % 3];
                let sh = rng.next() % (max_bits + 4);
                format!(
                    "pub fn f(x: {t}) -> {t} {{ x {op} {sh} }}\nfn main() {{ println(f(7)); }}",
                    t = ty,
                    op = sh_op,
                    sh = sh
                )
            }
            // 6: bitwise &, |, ^ on u8/u32/u64
            6 => {
                let ty = ["u8", "u32", "u64"][i % 3];
                let op = ["&", "|", "^"][(i / 3) % 3];
                format!(
                    "pub fn f(x: {t}, y: {t}) -> {t} {{ x {op} y }}\nfn main() {{ println(f({}, {})); }}",
                    u1,
                    u2,
                    t = ty,
                    op = op
                )
            }
            // 7: repeat array literal + indexing
            7 => {
                let idx = rng.next() % 12;
                let init = (u1 % 99) as i64;
                if i % 2 == 0 {
                    format!(
                        "pub fn f(k: usize) -> u8 requires {{ k < 8 }} {{ let a: [u8; 8] = [{init}; 8]; a[k] }}\nfn main() {{ println(f({})); }}",
                        idx % 8,
                        init = init
                    )
                } else {
                    format!(
                        "pub fn f(k: usize) -> u8 {{ let a: [u8; 8] = [{init}; 8]; a[k] }}\nfn main() {{ println(f({})); }}",
                        idx,
                        init = init
                    )
                }
            }
            // 8: slices &[u8] / &[i64]
            8 => {
                let idx = rng.next() % 6;
                if i % 2 == 0 {
                    format!(
                        "pub fn f(buf: &[u8], k: usize) -> u8 requires {{ k < buf.len() }} {{ buf[k] }}\nfn main() {{ let d: [u8; 4] = [3, 6, 9, 12]; println(f(d, {})); }}",
                        idx % 4
                    )
                } else {
                    format!(
                        "pub fn f(buf: &[u8], k: usize) -> u8 {{ buf[k] }}\nfn main() {{ let d: [u8; 4] = [3, 6, 9, 12]; println(f(d, {})); }}",
                        idx
                    )
                }
            }
            // 9: Vec<i64> push/pop/len
            9 => {
                let n = (rng.next() % 5) as usize;
                let mut pushes = String::new();
                for j in 0..n {
                    pushes.push_str(&format!("v.push({}); ", j as i64 + 1));
                }
                if i % 2 == 0 {
                    format!(
                        "pub fn f() -> usize {{ let mut v: Vec<i64> = vec_new(); {}v.len() }}\nfn main() {{ println(f()); }}",
                        pushes
                    )
                } else {
                    format!(
                        "pub fn f() -> i64 {{ let mut v: Vec<i64> = vec_new(); {}v.pop() }}\nfn main() {{ println(f()); }}",
                        pushes
                    )
                }
            }
            // 10: f64 div & sqrt_f64
            10 => {
                if i % 2 == 0 {
                    format!(
                        "pub fn f(x: f64, y: f64) -> f64 requires {{ x >= 0.0 && y != 0.0 }} {{ sqrt_f64(x) / y }}\nfn main() {{ println(f({}.0, {}.0)); }}",
                        (a.abs() % 100) + 1,
                        (b.abs() % 10) + 1
                    )
                } else {
                    "pub fn f(x: f64) -> f64 { sqrt_f64(x) }\nfn main() { println(f(-1.0)); }".into()
                }
            }
            // 11: if / else if / else chains with guard refinement
            11 => {
                let v = rng.range(-50, 50);
                format!(
                    "pub fn f(x: i64) -> i64 requires {{ x >= -100 && x <= 100 }} {{ if x < 0 {{ -x }} else if x == 0 {{ 1 }} else {{ x + 1 }} }}\nfn main() {{ println(f({})); }}",
                    v
                )
            }
            // 12: #[total] while loop
            12 => {
                let lim = (rng.next() % 12) as i64 + 1;
                if i % 2 == 0 {
                    format!(
                        "#[total]\npub fn f(n: usize) -> usize requires {{ n <= 100 }} {{ let mut i: usize = 0; while i < n invariant {{ i <= n }} decreases {{ n - i }} {{ i = i + 1; }} i }}\nfn main() {{ println(f({})); }}",
                        lim
                    )
                } else {
                    format!(
                        "#[total]\npub fn f(n: usize) -> usize requires {{ n <= 100 }} {{ let mut i: usize = 0; while i < n invariant {{ i <= n }} decreases {{ i }} {{ i = i + 1; }} i }}\nfn main() {{ println(f({})); }}",
                        lim
                    )
                }
            }
            // 13: struct construction + sequence length congruence
            13 => {
                let v = (rng.next() % 20) as i64;
                format!(
                    "struct Pair {{ a: i64, b: usize }}\npub fn f(buf: &[u8]) -> usize requires {{ buf.len() <= 100 }} {{ let p = Pair {{ a: {v}, b: buf.len() }}; p.b }}\nfn main() {{ let d: [u8; 3] = [1, 2, 3]; println(f(d)); }}",
                    v = v
                )
            }
            // 14: Result enum + ? early return
            14 => {
                let v = rng.range(0, 10);
                format!(
                    "enum Res {{ Ok(u8), Err(u8) }}\npub fn step(x: u8) -> Res {{ if x > 5 {{ return Res::Err(1); }} Res::Ok(x) }}\npub fn f(x: u8) -> Res {{ let y = step(x)?; Res::Ok(y + 1) }}\nfn main() {{ let r = match f({}) {{ Res::Ok(v) => v, Res::Err(e) => e }}; println(r); }}",
                    v
                )
            }
            // 15: integer casts
            _ => {
                if i % 2 == 0 {
                    format!(
                        "pub fn f(x: u8) -> u64 {{ (x as u32) as u64 }}\nfn main() {{ println(f({})); }}",
                        u1 % 250
                    )
                } else {
                    format!(
                        "pub fn f(x: i64) -> u32 {{ x as u32 }}\nfn main() {{ println(f({})); }}",
                        a
                    )
                }
            }
        };

        let Ok(checked) = check_source(&src) else {
            type_skipped += 1;
            continue;
        };
        let report = verify_program(&checked, SolverMode::Builtin);
        if report.is_ok() {
            let run = run_interpreted(&src);
            assert!(
                run.is_ok(),
                "SOUNDNESS BUG on fuzz case {} (kind {}): Fang proved safe, but runtime failed!\nsource:\n{}\nerror: {:?}",
                i,
                kind,
                src,
                run.err()
            );
            proved_and_ran += 1;
        } else {
            rejected += 1;
        }
    }

    assert!(
        proved_and_ran >= 700,
        "expected >= 700 proved & executed programs, got {} (rejected={}, skipped={})",
        proved_and_ran,
        rejected,
        type_skipped
    );
    assert!(
        rejected >= 400,
        "expected >= 400 rejected unsafe programs, got {} (proved={}, skipped={})",
        rejected,
        proved_and_ran,
        type_skipped
    );
    assert_eq!(
        type_skipped, 0,
        "unexpected typecheck skips in fuzz generator: {}",
        type_skipped
    );
}
