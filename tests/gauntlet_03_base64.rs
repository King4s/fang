use fang::prover::SolverMode;
use fang::{check_file, verify_program};

#[test]
fn stage3_base64_encode_decode_roundtrip() {
    let src = r#"
import "std/core.fg";

#[total]
fn b64_char(idx: u8) -> u8
    requires { idx < 64 }
{
    if idx < 26 {
        65 + idx
    } else if idx < 52 {
        97 + (idx - 26)
    } else if idx < 62 {
        48 + (idx - 52)
    } else if idx == 62 {
        43
    } else {
        47
    }
}

#[total]
fn b64_val(ch: u8) -> Result<u8, u8>
    ensures { true }
{
    if ch >= 65 && ch <= 90 {
        return Result::<u8, u8>::Ok(ch - 65);
    }
    if ch >= 97 && ch <= 122 {
        return Result::<u8, u8>::Ok((ch - 97) + 26);
    }
    if ch >= 48 && ch <= 57 {
        return Result::<u8, u8>::Ok((ch - 48) + 52);
    }
    if ch == 43 {
        return Result::<u8, u8>::Ok(62);
    }
    if ch == 47 {
        return Result::<u8, u8>::Ok(63);
    }
    Result::<u8, u8>::Err(1)
}

#[total]
pub fn base64_encode(src: &[u8]) -> Vec<u8>
    requires { src.len() <= 3000 }
{
    let mut out: Vec<u8> = vec_new();
    let mut i: usize = 0;
    while i < src.len()
        invariant { i <= src.len() }
        decreases { src.len() - i }
    {
        let rem = src.len() - i;
        let b0 = src[i];
        let c0 = b0 >> 2;
        out.push(b64_char(c0 & 63));
        if rem == 1 {
            let c1 = ((b0 & 3) << 4) & 63;
            out.push(b64_char(c1));
            out.push(61);
            out.push(61);
            i = i + 1;
        } else if rem == 2 {
            let b1 = src[i + 1];
            let c1 = (((b0 & 3) << 4) | (b1 >> 4)) & 63;
            let c2 = ((b1 & 15) << 2) & 63;
            out.push(b64_char(c1));
            out.push(b64_char(c2));
            out.push(61);
            i = i + 2;
        } else {
            let b1 = src[i + 1];
            let b2 = src[i + 2];
            let c1 = (((b0 & 3) << 4) | (b1 >> 4)) & 63;
            let c2 = (((b1 & 15) << 2) | (b2 >> 6)) & 63;
            let c3 = b2 & 63;
            out.push(b64_char(c1));
            out.push(b64_char(c2));
            out.push(b64_char(c3));
            i = i + 3;
        }
    }
    out
}

#[total]
pub fn base64_decode(src: &[u8]) -> Result<Vec<u8>, u8>
    requires { src.len() <= 4096 }
{
    if src.len() % 4 != 0 {
        return Result::<Vec<u8>, u8>::Err(1);
    }
    let mut out: Vec<u8> = vec_new();
    let mut i: usize = 0;
    while i < src.len()
        invariant { i <= src.len() }
        decreases { src.len() - i }
    {
        if src.len() - i < 4 {
            return Result::<Vec<u8>, u8>::Err(2);
        }
        let s0 = src[i];
        let s1 = src[i + 1];
        let s2 = src[i + 2];
        let s3 = src[i + 3];
        let v0 = b64_val(s0)?;
        let v1 = b64_val(s1)?;
        let o0 = ((v0 & 63) << 2) | ((v1 & 63) >> 4);
        out.push(o0);
        if s2 == 61 {
            if s3 != 61 || i + 4 != src.len() {
                return Result::<Vec<u8>, u8>::Err(3);
            }
        } else {
            let v2 = b64_val(s2)?;
            let o1 = ((v1 & 15) << 4) | ((v2 & 63) >> 2);
            out.push(o1);
            if s3 == 61 {
                if i + 4 != src.len() {
                    return Result::<Vec<u8>, u8>::Err(4);
                }
            } else {
                let v3 = b64_val(s3)?;
                let o2 = ((v2 & 3) << 6) | (v3 & 63);
                out.push(o2);
            }
        }
        i = i + 4;
    }
    Result::<Vec<u8>, u8>::Ok(out)
}

fn check_roundtrip(src: &[u8]) -> bool
    requires { src.len() <= 3000 }
{
    let enc = base64_encode(src);
    if enc.len() > 4096 {
        return false;
    }
    match base64_decode(enc) {
        Result::Ok(dec) => {
            if dec.len() != src.len() {
                return false;
            }
            let mut k: usize = 0;
            while k < src.len()
                invariant { k <= src.len() && dec.len() == src.len() }
                decreases { src.len() - k }
            {
                if dec[k] != src[k] {
                    return false;
                }
                k = k + 1;
            }
            true
        }
        Result::Err(_) => false,
    }
}

fn main() {
    // "Man" -> "TWFu"
    let m3: [u8; 3] = [77, 97, 110];
    // "Ma" -> "TWE="
    let m2: [u8; 2] = [77, 97];
    // "M" -> "TQ=="
    let m1: [u8; 1] = [77];
    // "Hello!" -> "SGVsbG8h"
    let hello: [u8; 6] = [72, 101, 108, 108, 111, 33];
    let enc_h = base64_encode(hello);
    println(enc_h.len());
    println(check_roundtrip(m3));
    println(check_roundtrip(m2));
    println(check_roundtrip(m1));
    println(check_roundtrip(hello));
    // Verify exact "SGVsbG8h" bytes: 83, 71, 86, 115, 98, 71, 56, 104
    let mut eq_h = enc_h.len() == 8;
    if eq_h {
        let exp: [u8; 8] = [83, 71, 86, 115, 98, 71, 56, 104];
        let mut j: usize = 0;
        while j < 8
            invariant { j <= 8 && enc_h.len() == 8 }
            decreases { 8 - j }
        {
            if enc_h[j] != exp[j] {
                eq_h = false;
            }
            j = j + 1;
        }
    }
    println(eq_h);
    // Invalid char must fail decode
    let bad: [u8; 4] = [33, 33, 33, 33];
    match base64_decode(bad) {
        Result::Ok(_) => { println(false); }
        Result::Err(_) => { println(true); }
    }
}
"#;
    let tmp = std::env::temp_dir().join(format!("fang_g03_b64_{}.fg", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let (_, checked) = check_file(&tmp).unwrap_or_else(|(_, e)| panic!("typecheck failed: {:?}", e));
    let _ = std::fs::remove_file(&tmp);
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "Base64 verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = fang::interp::run_main(&checked).unwrap();
    assert_eq!(out, vec!["8", "true", "true", "true", "true", "true", "true"]);
}
