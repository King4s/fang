use fang::prover::SolverMode;
use fang::repair::repair_source;
use fang::witness::generate_witnesses;
use fang::{check_file, check_source, run_interpreted, verify_program};

fn verify_and_run(src: &str, expected: &[&str]) {
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap_or_else(|e| panic!("interp failed: {}", e));
    assert_eq!(out, expected);
}

#[test]
fn stage3_utf8_byte_sequence_validator() {
    let src = r#"
#[total]
pub fn validate_utf8_prefix(buf: &[u8]) -> bool
    requires { buf.len() <= 4096 }
{
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() }
        decreases { buf.len() - i }
    {
        let b0 = buf[i];
        if (b0 >> 7) == 0 {
            i = i + 1;
        } else if (b0 >> 5) == 6 {
            if buf.len() - i < 2 {
                return false;
            }
            if (buf[i + 1] >> 6) != 2 {
                return false;
            }
            i = i + 2;
        } else if (b0 >> 4) == 14 {
            if buf.len() - i < 3 {
                return false;
            }
            if (buf[i + 1] >> 6) != 2 || (buf[i + 2] >> 6) != 2 {
                return false;
            }
            i = i + 3;
        } else {
            return false;
        }
    }
    true
}

fn main() {
    let ok_ascii_utf8: [u8; 6] = [0x41, 0xC3, 0xA6, 0xE2, 0x82, 0xAC];
    let bad_utf8: [u8; 2] = [0xC3, 0x20];
    println(validate_utf8_prefix(ok_ascii_utf8));
    println(validate_utf8_prefix(bad_utf8));
}
"#;
    verify_and_run(src, &["true", "false"]);
}

#[test]
fn stage3_token_bucket_rate_limiter() {
    let src = r#"
struct Bucket {
    tokens: u64,
    cap: u64,
}

#[total]
pub fn refill(b: Bucket, add: u64) -> Bucket
    requires { b.tokens <= b.cap && b.cap <= 1000000000 && add <= 1000000000 }
    ensures { result.tokens <= result.cap }
{
    if add >= b.cap - b.tokens {
        Bucket { tokens: b.cap, cap: b.cap }
    } else {
        Bucket { tokens: b.tokens + add, cap: b.cap }
    }
}

#[total]
pub fn consume(b: Bucket, cost: u64) -> Bucket
    requires { b.tokens <= b.cap }
    ensures { result.tokens <= result.cap }
{
    if cost > b.tokens {
        b
    } else {
        Bucket { tokens: b.tokens - cost, cap: b.cap }
    }
}

fn main() {
    let b0 = Bucket { tokens: 5, cap: 10 };
    let b1 = refill(b0, 8);
    let b2 = consume(b1, 4);
    let b3 = consume(b2, 9);
    println(b1.tokens);
    println(b2.tokens);
    println(b3.tokens);
}
"#;
    verify_and_run(src, &["10", "6", "6"]);
}

#[test]
fn stage3_kv_scanner_and_crc_framing() {
    let src = r#"
import "std/crc.fg";

#[total]
pub fn count_kv_pairs(buf: &[u8]) -> usize
    requires { buf.len() <= 4096 }
{
    let mut pairs: usize = 0;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() && pairs <= i }
        decreases { buf.len() - i }
    {
        let i_start = i;
        let mut saw_eq = false;
        while i < buf.len() && buf[i] != 59
            invariant { i >= i_start && i <= buf.len() && pairs <= i }
            decreases { buf.len() - i }
        {
            if buf[i] == 61 {
                saw_eq = true;
            }
            i = i + 1;
        }
        if saw_eq && pairs < buf.len() {
            pairs = pairs + 1;
        }
        if i < buf.len() {
            i = i + 1;
        }
    }
    pairs
}

fn main() {
    // "a=1;b=2;"
    let kv: [u8; 8] = [97, 61, 49, 59, 98, 61, 50, 59];
    let c = fletcher16(kv);
    let n = count_kv_pairs(kv);
    let crc = crc8_slice(kv);
    println(n);
    println(c > 0);
    println(crc > 0);
}
"#;
    let tmp = std::env::temp_dir().join(format!("fang_stage3_kv_{}.fg", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let (_, checked) = check_file(&tmp).unwrap_or_else(|(_, e)| panic!("typecheck failed: {:?}", e));
    let _ = std::fs::remove_file(&tmp);
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = fang::interp::run_main(&checked).unwrap();
    assert_eq!(out, vec!["2", "true", "true"]);
}

#[test]
fn stage3_witness_and_repair_hard_cases() {
    // Witness must confirm runtime bugs on unsigned underflow and shift overflow.
    for buggy in [
        "pub fn f(a: u64, b: u64) -> u64 { a - b }",
        "pub fn f(x: u8, s: usize) -> u8 { x << s }",
    ] {
        let ws = generate_witnesses(buggy, SolverMode::Builtin).unwrap();
        assert!(
            ws.iter().any(|w| w.confirmed_runtime_bug),
            "expected confirmed witness for `{}`: {:?}",
            buggy,
            ws
        );
    }

    // Multi-bug repair: missing preconditions on both a helper and its caller.
    let multi = r#"
pub fn scale_byte(x: u8, s: usize) -> u8 {
    x << s
}
pub fn diff_pair(a: usize, b: usize) -> usize {
    a - b
}
pub fn safe_mod(a: u64, b: u64) -> u64 {
    a % b
}
"#;
    let res = repair_source(multi, SolverMode::Builtin);
    assert!(
        res.repaired,
        "multi-bug repair failed:\n{}\ndiags:{:?}",
        res.patched_source, res.diagnostics
    );
    let checked = check_source(&res.patched_source).unwrap();
    assert!(verify_program(&checked, SolverMode::Builtin).is_ok());
}
