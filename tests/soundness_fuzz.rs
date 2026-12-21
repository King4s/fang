use fang::prover::SolverMode;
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

/// Differential soundness fuzzer: generates 200+ random Fang programs and guarantees:
/// 1) The prover never panics on extreme boundaries.
/// 2) Every program Fang proves safe runs in the checked interpreter with ZERO safety errors.
#[test]
fn differential_soundness_fuzz_200_programs() {
    let mut rng = Rng(0xF4A6_2026_1221_0001);
    let mut proved_and_ran = 0usize;
    let mut rejected = 0usize;

    for i in 0..220 {
        let kind = i % 5;
        let a = rng.range(-500, 500);
        let b = rng.range(-500, 500);
        let src = match kind {
            // 0: arithmetic with/without guards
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
            _ => {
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

    assert!(proved_and_ran >= 50, "expected >= 50 proved programs, got {}", proved_and_ran);
    assert!(rejected >= 50, "expected >= 50 rejected unsafe programs, got {}", rejected);
}
