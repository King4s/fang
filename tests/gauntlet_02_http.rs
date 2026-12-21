use fang::prover::SolverMode;
use fang::{check_source, run_interpreted, verify_program};

#[test]
fn stage2_http11_request_parser() {
    let src = r#"
struct HttpReq {
    method: u8,
    path_start: usize,
    path_len: usize,
    minor_ver: u8,
    content_length: u64,
    body_offset: usize,
}

enum HttpRes {
    Ok(HttpReq),
    Err(u8),
}

#[total]
fn match_bytes3(buf: &[u8], off: usize, a: u8, b: u8, c: u8) -> bool
    requires { off <= buf.len() }
{
    buf.len() - off >= 3 && buf[off] == a && buf[off + 1] == b && buf[off + 2] == c
}

#[total]
fn match_bytes4(buf: &[u8], off: usize, a: u8, b: u8, c: u8, d: u8) -> bool
    requires { off <= buf.len() }
{
    buf.len() - off >= 4 && buf[off] == a && buf[off + 1] == b && buf[off + 2] == c && buf[off + 3] == d
}

#[total]
fn is_content_length_key(buf: &[u8], off: usize) -> bool
    requires { off <= buf.len() }
{
    // "Content-Length:" = 15 bytes
    if buf.len() - off < 15 {
        return false;
    }
    buf[off] == 67 && buf[off + 1] == 111 && buf[off + 2] == 110 && buf[off + 3] == 116
        && buf[off + 4] == 101 && buf[off + 5] == 110 && buf[off + 6] == 116 && buf[off + 7] == 45
        && buf[off + 8] == 76 && buf[off + 9] == 101 && buf[off + 10] == 110 && buf[off + 11] == 103
        && buf[off + 12] == 116 && buf[off + 13] == 104 && buf[off + 14] == 58
}

#[total]
pub fn parse_http_request(buf: &[u8]) -> HttpRes
    requires { buf.len() <= 8192 }
{
    let mut i: usize = 0;
    let mut method: u8 = 0;

    if match_bytes4(buf, 0, 71, 69, 84, 32) {
        method = 1;
        i = 4;
    } else if buf.len() >= 5 && match_bytes4(buf, 0, 80, 79, 83, 84) && buf[4] == 32 {
        method = 2;
        i = 5;
    } else if match_bytes4(buf, 0, 80, 85, 84, 32) {
        method = 3;
        i = 4;
    } else if buf.len() >= 7 && match_bytes3(buf, 0, 68, 69, 76) && match_bytes4(buf, 3, 69, 84, 69, 32) {
        method = 4;
        i = 7;
    } else {
        return HttpRes::Err(1);
    }

    if i >= buf.len() || buf[i] != 47 {
        return HttpRes::Err(2);
    }
    let path_start = i;
    while i < buf.len() && buf[i] != 32 && buf[i] != 13
        invariant { i >= path_start && i <= buf.len() }
        decreases { buf.len() - i }
    {
        i = i + 1;
    }
    let path_len = i - path_start;
    if path_len == 0 || i >= buf.len() || buf[i] != 32 {
        return HttpRes::Err(3);
    }
    i = i + 1;

    // Expect "HTTP/1.0\r\n" or "HTTP/1.1\r\n" (10 bytes)
    if buf.len() - i < 10 {
        return HttpRes::Err(4);
    }
    if buf[i] != 72 || buf[i + 1] != 84 || buf[i + 2] != 84 || buf[i + 3] != 80
        || buf[i + 4] != 47 || buf[i + 5] != 49 || buf[i + 6] != 46
        || buf[i + 8] != 13 || buf[i + 9] != 10
    {
        return HttpRes::Err(5);
    }
    let ver_b = buf[i + 7];
    let mut minor_ver: u8 = 0;
    if ver_b == 48 {
        minor_ver = 0;
    } else if ver_b == 49 {
        minor_ver = 1;
    } else {
        return HttpRes::Err(6);
    }
    i = i + 10;

    let mut content_length: u64 = 0;
    while i < buf.len()
        invariant { i <= buf.len() }
        decreases { buf.len() - i }
    {
        if buf.len() - i >= 2 && buf[i] == 13 && buf[i + 1] == 10 {
            let body_offset = i + 2;
            return HttpRes::Ok(HttpReq {
                method: method,
                path_start: path_start,
                path_len: path_len,
                minor_ver: minor_ver,
                content_length: content_length,
                body_offset: body_offset,
            });
        }
        let line_start = i;
        while i < buf.len() && buf[i] != 13
            invariant { i >= line_start && i <= buf.len() }
            decreases { buf.len() - i }
        {
            i = i + 1;
        }
        if buf.len() - i < 2 || buf[i + 1] != 10 {
            return HttpRes::Err(7);
        }
        let line_end = i;
        if line_end - line_start >= 15 && is_content_length_key(buf, line_start) {
            let mut k = line_start + 15;
            while k < line_end && (buf[k] == 32 || buf[k] == 9)
                invariant { k >= line_start && k <= line_end && line_end <= buf.len() }
                decreases { line_end - k }
            {
                k = k + 1;
            }
            if k >= line_end {
                return HttpRes::Err(8);
            }
            let mut val: u64 = 0;
            while k < line_end
                invariant { k <= line_end && line_end <= buf.len() }
                decreases { line_end - k }
            {
                let ch = buf[k];
                if ch < 48 || ch > 57 {
                    return HttpRes::Err(9);
                }
                let d = (ch - 48) as u64;
                if val > (18446744073709551615 - d) / 10 {
                    return HttpRes::Err(10);
                }
                val = val * 10 + d;
                k = k + 1;
            }
            content_length = val;
        }
        i = line_end + 2;
    }
    HttpRes::Err(11)
}

fn main() {
    // "GET /index.html HTTP/1.1\r\nHost: x\r\n\r\n" (37 bytes)
    let req1: [u8; 37] = [
        71, 69, 84, 32, 47, 105, 110, 100, 101, 120, 46, 104, 116, 109, 108, 32,
        72, 84, 84, 80, 47, 49, 46, 49, 13, 10,
        72, 111, 115, 116, 58, 32, 120, 13, 10, 13, 10
    ];
    match parse_http_request(req1) {
        HttpRes::Ok(r) => {
            println(r.method);
            println(r.path_len);
            println(r.minor_ver);
            println(r.body_offset);
        }
        HttpRes::Err(e) => { println(e); }
    }

    // "POST /api HTTP/1.1\r\nContent-Length: 42\r\n\r\nhi" (44 bytes)
    let req2: [u8; 44] = [
        80, 79, 83, 84, 32, 47, 97, 112, 105, 32,
        72, 84, 84, 80, 47, 49, 46, 49, 13, 10,
        67, 111, 110, 116, 101, 110, 116, 45, 76, 101, 110, 103, 116, 104, 58, 32, 52, 50, 13, 10,
        13, 10, 104, 105
    ];
    match parse_http_request(req2) {
        HttpRes::Ok(r) => {
            println(r.method);
            println(r.path_len);
            println(r.content_length);
            println(r.body_offset);
        }
        HttpRes::Err(e) => { println(e); }
    }

    // Truncated bad request: "GET / HTTP/1.1\r\n"
    let bad: [u8; 16] = [71, 69, 84, 32, 47, 32, 72, 84, 84, 80, 47, 49, 46, 49, 13, 10];
    match parse_http_request(bad) {
        HttpRes::Ok(_) => { println(0); }
        HttpRes::Err(e) => { println(e); }
    }
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "HTTP verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["1", "11", "1", "37", "2", "4", "42", "42", "11"]);
}
