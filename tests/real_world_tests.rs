use std::fs;
use std::path::PathBuf;
use std::process::Command;

use fang::prover::SolverMode;
use fang::{check_file, verify_program};

fn fang_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fang"))
}

fn verify_and_run(name: &str, src: &str, expected: &[&str]) {
    let path = std::env::temp_dir().join(format!("fang_rw_{}_{}.fg", name, std::process::id()));
    fs::write(&path, src).unwrap();

    let (_, checked) = check_file(&path)
        .unwrap_or_else(|(_, diags)| panic!("{} typecheck failed: {:?}", name, diags));
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(
        report.is_ok(),
        "{} verification failed: {:?}",
        name,
        report
            .failures
            .iter()
            .map(|f| format!("{}: {:?} ({})", f.vc.kind, f.outcome, f.vc.goal))
            .collect::<Vec<_>>()
    );

    let out = Command::new(fang_bin())
        .args(["run", path.to_str().unwrap()])
        .output()
        .unwrap();
    let _ = fs::remove_file(&path);
    assert!(
        out.status.success(),
        "{} run failed: {}",
        name,
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    for needle in expected {
        assert!(
            stdout.contains(needle),
            "{} missing '{}' in stdout:\n{}",
            name,
            needle,
            stdout
        );
    }
}

#[test]
fn real_world_binary_packet_parser() {
    let src = r#"import "std/core.fg";

pub struct PacketHeader {
    version: u8,
    kind: u8,
    payload_len: usize,
    checksum: u32,
}

#[total]
pub fn parse_packet(buf: &[u8]) -> Result<PacketHeader, u8> {
    if buf.len() < 6 {
        return Result::<PacketHeader, u8>::Err(1);
    }
    if buf[0] != 0xFA || buf[1] != 0x47 {
        return Result::<PacketHeader, u8>::Err(2);
    }
    let version = buf[2];
    let kind = buf[3];
    let hi = buf[4] as usize;
    let lo = buf[5] as usize;
    let payload_len = hi * 256 + lo;
    if payload_len > 65535 || 6 + payload_len > buf.len() {
        return Result::<PacketHeader, u8>::Err(3);
    }
    let mut sum: u32 = 0;
    let mut i: usize = 0;
    while i < payload_len
        invariant { i <= payload_len && 6 + payload_len <= buf.len() && sum <= 65535 }
        decreases { payload_len - i }
    {
        let b = buf[6 + i] as u32;
        sum = (sum + b) & 0xFFFF;
        i = i + 1;
    }
    Result::<PacketHeader, u8>::Ok(PacketHeader {
        version: version,
        kind: kind,
        payload_len: payload_len,
        checksum: sum,
    })
}

fn main() {
    let pkt: [u8; 9] = [0xFA, 0x47, 1, 7, 0, 3, 10, 20, 30];
    match parse_packet(pkt) {
        Result::Ok(h) => { println(h.checksum); }
        Result::Err(e) => { println(e); }
    }
}
"#;
    verify_and_run("packet", src, &["60"]);
}

#[test]
fn real_world_rle_compressor() {
    let src = r#"#[total]
pub fn rle_encode(src: &[u8]) -> Vec<u8>
    requires { src.len() <= 10000 }
{
    let mut out: Vec<u8> = vec_new();
    let mut i: usize = 0;
    while i < src.len()
        invariant { i <= src.len() }
        decreases { src.len() - i }
    {
        let val = src[i];
        let mut run: usize = 1;
        while i + run < src.len() && run < 255 && src[i + run] == val
            invariant { run >= 1 && run <= 255 && i + run <= src.len() }
            decreases { 255 - run }
        {
            run = run + 1;
        }
        out.push(run as u8);
        out.push(val);
        i = i + run;
    }
    out
}

fn main() {
    let data: [u8; 6] = [5, 5, 5, 9, 9, 1];
    let enc = rle_encode(data);
    println(enc.len());
}
"#;
    verify_and_run("rle", src, &["6"]);
}

#[test]
fn real_world_double_entry_ledger() {
    let src = r#"import "std/core.fg";

pub struct Ledger {
    bal_a: i64,
    bal_b: i64,
    tx_count: u64,
}

#[total]
pub fn transfer_a_to_b(l: Ledger, amount: i64) -> Result<Ledger, i64>
    requires { l.bal_a >= 0 && l.bal_a <= 1000000000 && l.bal_b >= 0 && l.bal_b <= 1000000000 && l.tx_count < 1000000000 }
{
    if amount <= 0 {
        return Result::<Ledger, i64>::Err(1);
    }
    if amount > l.bal_a {
        return Result::<Ledger, i64>::Err(2);
    }
    let next = Ledger {
        bal_a: l.bal_a - amount,
        bal_b: l.bal_b + amount,
        tx_count: l.tx_count + 1,
    };
    assert { next.bal_a + next.bal_b == l.bal_a + l.bal_b };
    Result::<Ledger, i64>::Ok(next)
}

fn main() {
    let l = Ledger { bal_a: 500, bal_b: 100, tx_count: 0 };
    match transfer_a_to_b(l, 150) {
        Result::Ok(n) => { println(n.bal_a); println(n.bal_b); }
        Result::Err(e) => { println(e); }
    }
}
"#;
    verify_and_run("ledger", src, &["350", "250"]);
}

#[test]
fn real_world_ascii_parser_and_insertion_sort() {
    let src = r#"import "std/core.fg";

#[total]
pub fn parse_u64_ascii(buf: &[u8], start: usize, end: usize) -> Result<u64, u8>
    requires { start <= end && end <= buf.len() }
{
    if start == end {
        return Result::<u64, u8>::Err(1);
    }
    let mut acc: u64 = 0;
    let mut i: usize = start;
    while i < end
        invariant { i >= start && i <= end && end <= buf.len() }
        decreases { end - i }
    {
        let ch = buf[i];
        if ch < 48 || ch > 57 {
            return Result::<u64, u8>::Err(2);
        }
        let digit = (ch - 48) as u64;
        if acc > (18446744073709551615 - digit) / 10 {
            return Result::<u64, u8>::Err(3);
        }
        acc = acc * 10 + digit;
        i = i + 1;
    }
    Result::<u64, u8>::Ok(acc)
}

#[total]
pub fn insertion_sort(buf: &mut [i64])
    requires { buf.len() <= 10000 }
{
    if buf.len() < 2 {
        return;
    }
    let mut i: usize = 1;
    while i < buf.len()
        invariant { i >= 1 && i <= buf.len() }
        decreases { buf.len() - i }
    {
        let key = buf[i];
        let mut j: usize = i;
        while j > 0 && buf[j - 1] > key
            invariant { j <= i && i < buf.len() }
            decreases { j }
        {
            buf[j] = buf[j - 1];
            j = j - 1;
        }
        buf[j] = key;
        i = i + 1;
    }
}

fn main() {
    let digits: [u8; 4] = [50, 48, 50, 54];
    match parse_u64_ascii(digits, 0, 4) {
        Result::Ok(n) => { println(n); }
        Result::Err(e) => { println(e); }
    }
    let mut arr: [i64; 5] = [42, 7, 19, 3, 25];
    insertion_sort(arr);
    println(arr[0]);
    println(arr[4]);
}
"#;
    verify_and_run("parse_sort", src, &["2026", "3", "42"]);
}
