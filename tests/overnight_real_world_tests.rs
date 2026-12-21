use fang::prover::SolverMode;
use fang::{check_file, check_source, run_interpreted, verify_program};

fn verify_and_run_file(src: &str, expected: &[&str]) {
    let tmp = std::env::temp_dir().join(format!("fang_rw2_{}_{}.fg", std::process::id(), expected.join("_")));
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
    let out = fang::interp::run_main(&checked).unwrap_or_else(|e| panic!("interp failed: {}", e));
    assert_eq!(out, expected);
}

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
fn rw2_hex_encoder_with_shr_and_bitand() {
    let src = r#"
#[total]
pub fn encode_hex(src: &[u8]) -> Vec<u8>
    requires { src.len() <= 1024 }
    ensures { result.len() == src.len() * 2 }
{
    let lut: [u8; 16] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102];
    let mut out: Vec<u8> = vec_new();
    let mut i: usize = 0;
    while i < src.len()
        invariant { i <= src.len() && out.len() == i * 2 }
        decreases { src.len() - i }
    {
        let b = src[i];
        let hi = (b >> 4) as usize;
        let lo = (b & 15) as usize;
        out.push(lut[hi]);
        out.push(lut[lo]);
        i = i + 1;
    }
    out
}

fn main() {
    let data: [u8; 2] = [0x0A, 0xF5];
    let enc = encode_hex(data);
    println(enc[0]);
    println(enc[1]);
    println(enc[2]);
    println(enc[3]);
}
"#;
    // "0af5" -> [48, 97, 102, 53]
    verify_and_run(src, &["48", "97", "102", "53"]);
}

#[test]
fn rw2_result_try_binary_frame_reader() {
    let src = r#"
import "std/core.fg";

#[total]
fn read_byte(buf: &[u8], off: usize) -> Result<u8, u8> {
    if off >= buf.len() {
        return Result::<u8, u8>::Err(1);
    }
    Result::<u8, u8>::Ok(buf[off])
}

#[total]
fn read_u16_be(buf: &[u8], off: usize) -> Result<u64, u8> {
    if off >= buf.len() || buf.len() - off < 2 {
        return Result::<u64, u8>::Err(2);
    }
    let hi = (buf[off] as u64) * 256;
    let lo = buf[off + 1] as u64;
    Result::<u64, u8>::Ok(hi + lo)
}

#[total]
pub fn parse_frame_sum(buf: &[u8]) -> Result<u64, u8> {
    let ver = read_byte(buf, 0)?;
    let flags = read_byte(buf, 1)?;
    let plen = read_u16_be(buf, 2)?;
    Result::<u64, u8>::Ok((ver as u64) + (flags as u64) + (plen & 65535))
}

fn main() {
    let frame: [u8; 4] = [2, 5, 0x01, 0x04];
    match parse_frame_sum(frame) {
        Result::Ok(v) => { println(v); }
        Result::Err(e) => { println(e); }
    }
}
"#;
    // 2 + 5 + 260 = 267
    verify_and_run_file(src, &["267"]);
}

#[test]
fn rw2_dynamic_capacity_ring_buffer() {
    let src = r#"
#[total]
fn ring_advance(idx: usize, cap: usize) -> usize
    requires { cap > 0 && idx < cap }
    ensures { result < cap }
{
    if idx + 1 == cap { 0 } else { idx + 1 }
}

#[total]
pub fn ring_sum_window(buf: &[u64], start: usize, steps: usize) -> u64
    requires { buf.len() > 0 && start < buf.len() && steps <= 1000 }
{
    let cap = buf.len();
    let mut idx = start;
    let mut acc: u64 = 0;
    let mut k: usize = 0;
    while k < steps
        invariant { k <= steps && idx < cap && cap == buf.len() && cap > 0 }
        decreases { steps - k }
    {
        let elem = buf[idx % cap];
        if acc <= 1000000000 && elem <= 1000000 {
            acc = acc + elem;
        }
        idx = ring_advance(idx, cap);
        k = k + 1;
    }
    acc
}

fn main() {
    let data: [u64; 3] = [10, 20, 30];
    println(ring_sum_window(data, 1, 4));
}
"#;
    // indices 1,2,0,1 -> 20 + 30 + 10 + 20 = 80
    verify_and_run(src, &["80"]);
}

#[test]
fn rw2_crc8_xor_checksum_loop() {
    let src = r#"
#[total]
pub fn crc8_simple(buf: &[u8]) -> u8
    requires { buf.len() <= 4096 }
{
    let mut crc: u8 = 0;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() }
        decreases { buf.len() - i }
    {
        let x = crc ^ buf[i];
        let mut bit: u8 = x;
        let mut j: usize = 0;
        while j < 4
            invariant { j <= 4 }
            decreases { 4 - j }
        {
            if (bit & 128) != 0 {
                bit = ((bit & 127) << 1) ^ 0x07;
            } else {
                bit = (bit & 127) << 1;
            }
            j = j + 1;
        }
        crc = bit ^ (x >> 4);
        i = i + 1;
    }
    crc
}

fn main() {
    let msg: [u8; 3] = [0xFA, 0x47, 0x01];
    println(crc8_simple(msg));
}
"#;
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
    let out = run_interpreted(src).unwrap();
    assert_eq!(out.len(), 1);
    let parsed: u8 = out[0].parse().unwrap();
    assert_ne!(parsed, 0);
}

#[test]
fn rw2_csv_scanner_and_order_state_machine() {
    let src = r#"
struct OrderState {
    status: u8,
    items: usize,
    total_cents: u64,
}

#[total]
pub fn count_csv_fields(buf: &[u8]) -> usize
    requires { buf.len() <= 10000 }
{
    if buf.len() == 0 {
        return 0;
    }
    let mut fields: usize = 1;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() && fields >= 1 && fields <= i + 1 }
        decreases { buf.len() - i }
    {
        if buf[i] == 44 {
            fields = fields + 1;
        }
        i = i + 1;
    }
    fields
}

#[total]
pub fn drain_order_prices(input: Vec<u64>) -> OrderState
    requires { input.len() <= 1000 }
{
    let mut prices = input;
    let mut st = OrderState { status: 0, items: 0, total_cents: 0 };
    while prices.len() > 0
        decreases { prices.len() }
    {
        let p = prices.pop();
        if st.total_cents <= 1000000000 && p <= 1000000 && st.items < 10000 {
            st.total_cents = st.total_cents + p;
            st.items = st.items + 1;
            st.status = 1;
        }
    }
    if st.items > 0 {
        st.status = 2;
    }
    st
}

fn main() {
    let line: [u8; 7] = [97, 44, 98, 44, 99, 44, 100];
    println(count_csv_fields(line));
    let mut v: Vec<u64> = vec_new();
    v.push(150);
    v.push(250);
    v.push(100);
    let st = drain_order_prices(v);
    println(st.status);
    println(st.items);
    println(st.total_cents);
}
"#;
    verify_and_run(src, &["4", "2", "3", "500"]);
}

#[test]
fn repair_v4_compound_while_unsigned_add_sub_and_rem() {
    use fang::repair::repair_source;

    let cases = [
        "#[total]\npub fn f(buf: &[i64]) -> usize { let mut i: usize = 0; while i < buf.len() && buf[i] > 0 invariant { i <= buf.len() } { i = i + 1; } i }",
        "pub fn f(a: usize, b: usize) -> usize { a - b }",
        "pub fn f(a: u8, b: u8) -> u8 { a + b }",
        "pub fn f(a: u64, b: u64) -> u64 { a % b }",
    ];
    for src in cases {
        let res = repair_source(src, SolverMode::Builtin);
        assert!(
            res.repaired,
            "repair v4 failed:\nsrc:\n{}\npatched:\n{}\ndiags:{:?}",
            src, res.patched_source, res.diagnostics
        );
        let checked = check_source(&res.patched_source).unwrap();
        assert!(verify_program(&checked, SolverMode::Builtin).is_ok());
    }
    // Verify unsigned add uses exact weakest precondition (allows a=250, b=5)
    let add_res = repair_source("pub fn f(a: u8, b: u8) -> u8 { a + b }", SolverMode::Builtin);
    assert!(
        add_res.patched_source.contains("a <= 255 - b"),
        "expected exact precondition in:\n{}",
        add_res.patched_source
    );
}
