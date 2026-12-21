use fang::prover::SolverMode;
use fang::{check_file, verify_program};

#[test]
fn stage5_lz77_compress_decompress_roundtrip() {
    let src = r#"
import "std/core.fg";

// Triple framing: (dist: u8, len: u8, next: u8).
// If len == 0, emit literal `next`. Else copy `len` bytes from `out.len() - dist`, then emit `next`.
#[total]
pub fn lz77_compress(src: &[u8]) -> Vec<u8>
    requires { src.len() <= 4096 }
{
    let mut out: Vec<u8> = vec_new();
    let mut i: usize = 0;
    while i < src.len()
        invariant { i <= src.len() }
        decreases { src.len() - i }
    {
        let mut best_dist: usize = 0;
        let mut best_len: usize = 0;
        let max_win: usize = if i < 255 { i } else { 255 };
        let mut d: usize = 1;
        while d <= max_win
            invariant { d >= 1 && d <= max_win + 1 && max_win <= i && i < src.len() && best_len <= 255 && best_dist <= 255 }
            decreases { (max_win + 1) - d }
        {
            let mut mlen: usize = 0;
            while mlen < 255 && i + mlen + 1 < src.len() && src[(i - d) + mlen] == src[i + mlen]
                invariant { mlen <= 255 && d >= 1 && d <= i && i < src.len() }
                decreases { 255 - mlen }
            {
                mlen = mlen + 1;
            }
            if mlen > best_len && mlen >= 3 {
                best_len = mlen;
                best_dist = d;
            }
            d = d + 1;
        }
        if best_len >= 3 && i + best_len < src.len() {
            out.push(best_dist as u8);
            out.push(best_len as u8);
            out.push(src[i + best_len]);
            i = i + best_len + 1;
        } else {
            out.push(0);
            out.push(0);
            out.push(src[i]);
            i = i + 1;
        }
    }
    out
}

#[total]
pub fn lz77_decompress(enc: &[u8]) -> Result<Vec<u8>, u8>
    requires { enc.len() <= 12288 }
{
    if enc.len() % 3 != 0 {
        return Result::<Vec<u8>, u8>::Err(1);
    }
    let mut out: Vec<u8> = vec_new();
    let mut i: usize = 0;
    while i < enc.len()
        invariant { i <= enc.len() }
        decreases { enc.len() - i }
    {
        if enc.len() - i < 3 {
            return Result::<Vec<u8>, u8>::Err(2);
        }
        let dist = enc[i] as usize;
        let mlen = enc[i + 1] as usize;
        let next = enc[i + 2];
        if mlen > 0 {
            if dist == 0 || dist > out.len() {
                return Result::<Vec<u8>, u8>::Err(3);
            }
            let mut k: usize = 0;
            while k < mlen
                invariant { k <= mlen && dist >= 1 && dist <= out.len() }
                decreases { mlen - k }
            {
                let b = out[out.len() - dist];
                out.push(b);
                k = k + 1;
            }
        }
        out.push(next);
        i = i + 3;
    }
    Result::<Vec<u8>, u8>::Ok(out)
}

fn main() {
    // "abracadabra!" * 4 = 48 bytes -> compresses heavily via sliding-window back-ref!
    let msg: [u8; 48] = [
        97, 98, 114, 97, 99, 97, 100, 97, 98, 114, 97, 33,
        97, 98, 114, 97, 99, 97, 100, 97, 98, 114, 97, 33,
        97, 98, 114, 97, 99, 97, 100, 97, 98, 114, 97, 33,
        97, 98, 114, 97, 99, 97, 100, 97, 98, 114, 97, 33
    ];
    let comp = lz77_compress(msg);
    println(comp.len() < msg.len());
    if comp.len() <= 12288 {
        match lz77_decompress(comp) {
            Result::Ok(dec) => {
                let mut ok = dec.len() == msg.len();
                if ok {
                    let mut j: usize = 0;
                    while j < msg.len()
                        invariant { j <= msg.len() && dec.len() == msg.len() }
                        decreases { msg.len() - j }
                    {
                        if dec[j] != msg[j] {
                            ok = false;
                        }
                        j = j + 1;
                    }
                }
                println(ok);
            }
            Result::Err(_) => { println(false); }
        }
    } else {
        println(false);
    }

    // Corrupted stream: dist = 5 > out.len() (0)
    let bad: [u8; 3] = [5, 3, 65];
    match lz77_decompress(bad) {
        Result::Ok(_) => { println(false); }
        Result::Err(_) => { println(true); }
    }
}
"#;
    let tmp = std::env::temp_dir().join(format!("fang_g05_lz77_{}.fg", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let (_, checked) = check_file(&tmp).unwrap_or_else(|(_, e)| panic!("typecheck failed: {:?}", e));
    let _ = std::fs::remove_file(&tmp);
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "LZ77 verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = fang::interp::run_main(&checked).unwrap();
    assert_eq!(out, vec!["true", "true", "true"]);
}
