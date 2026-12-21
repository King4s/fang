use std::fs;
use std::path::PathBuf;
use std::process::Command;

use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::prover::SolverMode;
use fang::{check_source, run_interpreted, verify_program};

#[test]
fn stage4_sha256_pure_fang_matches_nist_abc_interp_and_native() {
    let src = r#"
#[total]
fn add32(a: u32, b: u32) -> u32 {
    (((a as u64) + (b as u64)) & 4294967295) as u32
}

#[total]
fn rotr32(x: u32, n: u32) -> u32
    requires { n > 0 && n < 32 }
{
    (x >> n) | (x << (32 - n))
}

#[total]
fn ch32(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ ((x ^ 4294967295) & z)
}

#[total]
fn maj32(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

#[total]
fn big_sigma0(x: u32) -> u32 {
    rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22)
}

#[total]
fn big_sigma1(x: u32) -> u32 {
    rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25)
}

#[total]
fn small_sigma0(x: u32) -> u32 {
    rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3)
}

#[total]
fn small_sigma1(x: u32) -> u32 {
    rotr32(x, 17) ^ rotr32(x, 19) ^ (x >> 10)
}

#[total]
pub fn sha256_single_block(msg: &[u8]) -> [u32; 8]
    requires { msg.len() <= 55 }
{
    let k: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
    ];
    let mut block: [u8; 64] = [0; 64];
    let mut p: usize = 0;
    while p < msg.len()
        invariant { p <= msg.len() && msg.len() <= 55 }
        decreases { msg.len() - p }
    {
        block[p] = msg[p];
        p = p + 1;
    }
    block[msg.len()] = 0x80;
    let bit_len = (msg.len() as u64) * 8;
    block[60] = ((bit_len >> 24) & 255) as u8;
    block[61] = ((bit_len >> 16) & 255) as u8;
    block[62] = ((bit_len >> 8) & 255) as u8;
    block[63] = (bit_len & 255) as u8;

    let mut w: [u32; 64] = [0; 64];
    let mut i: usize = 0;
    while i < 16
        invariant { i <= 16 }
        decreases { 16 - i }
    {
        let off = i * 4;
        w[i] = ((block[off] as u32) << 24)
            | ((block[off + 1] as u32) << 16)
            | ((block[off + 2] as u32) << 8)
            | (block[off + 3] as u32);
        i = i + 1;
    }
    while i < 64
        invariant { i >= 16 && i <= 64 }
        decreases { 64 - i }
    {
        let s0 = small_sigma0(w[i - 15]);
        let s1 = small_sigma1(w[i - 2]);
        w[i] = add32(add32(w[i - 16], s0), add32(w[i - 7], s1));
        i = i + 1;
    }

    let mut a: u32 = 0x6a09e667;
    let mut b: u32 = 0xbb67ae85;
    let mut c: u32 = 0x3c6ef372;
    let mut d: u32 = 0xa54ff53a;
    let mut e: u32 = 0x510e527f;
    let mut f: u32 = 0x9b05688c;
    let mut g: u32 = 0x1f83d9ab;
    let mut h: u32 = 0x5be0cd19;

    let mut r: usize = 0;
    while r < 64
        invariant { r <= 64 }
        decreases { 64 - r }
    {
        let t1 = add32(add32(add32(h, big_sigma1(e)), add32(ch32(e, f, g), k[r])), w[r]);
        let t2 = add32(big_sigma0(a), maj32(a, b, c));
        h = g;
        g = f;
        f = e;
        e = add32(d, t1);
        d = c;
        c = b;
        b = a;
        a = add32(t1, t2);
        r = r + 1;
    }

    let out: [u32; 8] = [
        add32(0x6a09e667, a),
        add32(0xbb67ae85, b),
        add32(0x3c6ef372, c),
        add32(0xa54ff53a, d),
        add32(0x510e527f, e),
        add32(0x9b05688c, f),
        add32(0x1f83d9ab, g),
        add32(0x5be0cd19, h)
    ];
    out
}

fn main() {
    let abc: [u8; 3] = [97, 98, 99];
    let digest = sha256_single_block(abc);
    let mut idx: usize = 0;
    while idx < 8
        invariant { idx <= 8 }
        decreases { 8 - idx }
    {
        println(digest[idx]);
        idx = idx + 1;
    }
}
"#;
    // NIST SHA-256("abc") = ba7816bf 8f01cfea 414140de 5dae2223 b00361a3 96177a9c b410ff61 f20015ad
    let expected: Vec<String> = [
        0xba7816bfu32,
        0x8f01cfeau32,
        0x414140deu32,
        0x5dae2223u32,
        0xb00361a3u32,
        0x96177a9cu32,
        0xb410ff61u32,
        0xf20015adu32,
    ]
    .into_iter()
    .map(|w| w.to_string())
    .collect();
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "SHA-256 verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, expected);

    // Also compile & run natively via RustNativeBackend and assert exact match.
    let exe_path = std::env::temp_dir().join(format!(
        "fang_g04_sha256_{}{}",
        std::process::id(),
        if cfg!(windows) { ".exe" } else { "" }
    ));
    let _ = fs::remove_file(&exe_path);
    let opts = CodegenOptions {
        target: TargetSpec::Native,
        release: false,
        verified: true,
        emit_rs: None,
        output_path: PathBuf::from(&exe_path),
    };
    let art = RustNativeBackend.build(&checked, &opts).unwrap();
    let run = Command::new(&art.output_path).output().unwrap();
    let _ = fs::remove_file(&art.output_path);
    assert!(run.status.success(), "native run failed: {}", String::from_utf8_lossy(&run.stderr));
    let native_lines: Vec<String> = String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(|s| s.trim().to_string())
        .collect();
    assert_eq!(native_lines, expected);
}
