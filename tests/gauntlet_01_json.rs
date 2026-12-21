use fang::prover::SolverMode;
use fang::{check_file, verify_program};

#[test]
fn stage1_json_parser_verifies_and_validates() {
    let src = r#"
import "std/core.fg";

// Iterative JSON parser/validator using Result<usize, u8> + `?`.
// Stack entries: 1 = array, 2 = object.
// Expect modes: 0 = value, 1 = obj-key-or-end, 2 = obj-colon, 3 = after-value, 4 = arr-val-or-end.
#[total]
fn skip_ws(buf: &[u8], start: usize) -> usize
    requires { start <= buf.len() }
    ensures { result >= start && result <= buf.len() }
{
    let mut i = start;
    while i < buf.len() && (buf[i] == 32 || buf[i] == 9 || buf[i] == 10 || buf[i] == 13)
        invariant { i >= start && i <= buf.len() }
        decreases { buf.len() - i }
    {
        i = i + 1;
    }
    i
}

#[total]
fn parse_string(buf: &[u8], start: usize) -> Result<usize, u8>
    requires { start < buf.len() && buf[start] == 34 }
    ensures { true }
{
    let mut i = start + 1;
    while i < buf.len()
        invariant { i > start && i <= buf.len() }
        decreases { buf.len() - i }
    {
        let c = buf[i];
        if c == 34 {
            return Result::<usize, u8>::Ok(i + 1);
        }
        if c == 92 {
            if buf.len() - i < 2 {
                return Result::<usize, u8>::Err(10);
            }
            i = i + 2;
        } else if c < 32 {
            return Result::<usize, u8>::Err(11);
        } else {
            i = i + 1;
        }
    }
    Result::<usize, u8>::Err(12)
}

#[total]
fn parse_number(buf: &[u8], start: usize) -> Result<usize, u8>
    requires { start < buf.len() }
{
    let mut i = start;
    if buf[i] == 45 {
        i = i + 1;
        if i >= buf.len() {
            return Result::<usize, u8>::Err(20);
        }
    }
    let digit_start = i;
    while i < buf.len() && buf[i] >= 48 && buf[i] <= 57
        invariant { i >= digit_start && i <= buf.len() }
        decreases { buf.len() - i }
    {
        i = i + 1;
    }
    if i == digit_start {
        return Result::<usize, u8>::Err(21);
    }
    Result::<usize, u8>::Ok(i)
}

#[total]
fn match_lit4(buf: &[u8], start: usize, c0: u8, c1: u8, c2: u8, c3: u8) -> Result<usize, u8>
    requires { start <= buf.len() }
{
    if buf.len() - start < 4 {
        return Result::<usize, u8>::Err(30);
    }
    if buf[start] == c0 && buf[start + 1] == c1 && buf[start + 2] == c2 && buf[start + 3] == c3 {
        return Result::<usize, u8>::Ok(start + 4);
    }
    Result::<usize, u8>::Err(31)
}

#[total]
pub fn validate_json(buf: &[u8]) -> Result<usize, u8>
    requires { buf.len() <= 4096 }
{
    let mut stack: [u8; 64] = [0; 64];
    let mut sp: usize = 0;
    let mut i: usize = 0;
    let mut mode: u8 = 0;
    let mut fuel: usize = buf.len() * 3 + 4;

    while fuel > 0
        invariant { i <= buf.len() && sp <= 64 }
        decreases { fuel }
    {
        fuel = fuel - 1;
        i = skip_ws(buf, i);
        if mode == 1 {
            if i >= buf.len() { return Result::<usize, u8>::Err(40); }
            if buf[i] == 125 {
                if sp == 0 || stack[sp - 1] != 2 { return Result::<usize, u8>::Err(41); }
                sp = sp - 1;
                i = i + 1;
                mode = 3;
            } else if buf[i] == 34 {
                let next = parse_string(buf, i)?;
                if next > buf.len() { return Result::<usize, u8>::Err(42); }
                i = next;
                mode = 2;
            } else {
                return Result::<usize, u8>::Err(43);
            }
        } else if mode == 2 {
            if i >= buf.len() || buf[i] != 58 { return Result::<usize, u8>::Err(44); }
            i = i + 1;
            mode = 0;
        } else if mode == 3 {
            if sp == 0 {
                if i == buf.len() {
                    return Result::<usize, u8>::Ok(i);
                }
                return Result::<usize, u8>::Err(45);
            }
            if i >= buf.len() { return Result::<usize, u8>::Err(46); }
            let top = stack[sp - 1];
            let ch = buf[i];
            if ch == 44 {
                i = i + 1;
                if top == 2 {
                    i = skip_ws(buf, i);
                    if i >= buf.len() || buf[i] != 34 { return Result::<usize, u8>::Err(47); }
                    let next = parse_string(buf, i)?;
                    if next > buf.len() { return Result::<usize, u8>::Err(48); }
                    i = next;
                    mode = 2;
                } else {
                    mode = 0;
                }
            } else if ch == 93 && top == 1 {
                sp = sp - 1;
                i = i + 1;
                mode = 3;
            } else if ch == 125 && top == 2 {
                sp = sp - 1;
                i = i + 1;
                mode = 3;
            } else {
                return Result::<usize, u8>::Err(49);
            }
        } else if mode == 4 {
            if i >= buf.len() { return Result::<usize, u8>::Err(50); }
            if buf[i] == 93 {
                if sp == 0 || stack[sp - 1] != 1 { return Result::<usize, u8>::Err(51); }
                sp = sp - 1;
                i = i + 1;
                mode = 3;
            } else {
                mode = 0;
            }
        } else {
            if i >= buf.len() { return Result::<usize, u8>::Err(60); }
            let ch = buf[i];
            if ch == 123 {
                if sp >= 64 { return Result::<usize, u8>::Err(61); }
                stack[sp] = 2;
                sp = sp + 1;
                i = i + 1;
                mode = 1;
            } else if ch == 91 {
                if sp >= 64 { return Result::<usize, u8>::Err(62); }
                stack[sp] = 1;
                sp = sp + 1;
                i = i + 1;
                mode = 4;
            } else if ch == 34 {
                let next = parse_string(buf, i)?;
                if next > buf.len() { return Result::<usize, u8>::Err(63); }
                i = next;
                mode = 3;
            } else if ch == 116 {
                let next = match_lit4(buf, i, 116, 114, 117, 101)?;
                if next > buf.len() { return Result::<usize, u8>::Err(64); }
                i = next;
                mode = 3;
            } else if ch == 110 {
                let next = match_lit4(buf, i, 110, 117, 108, 108)?;
                if next > buf.len() { return Result::<usize, u8>::Err(65); }
                i = next;
                mode = 3;
            } else if ch == 102 {
                if buf.len() - i < 5 { return Result::<usize, u8>::Err(66); }
                if buf[i + 1] != 97 || buf[i + 2] != 108 || buf[i + 3] != 115 || buf[i + 4] != 101 {
                    return Result::<usize, u8>::Err(67);
                }
                i = i + 5;
                mode = 3;
            } else if ch == 45 || (ch >= 48 && ch <= 57) {
                let next = parse_number(buf, i)?;
                if next > buf.len() { return Result::<usize, u8>::Err(68); }
                i = next;
                mode = 3;
            } else {
                return Result::<usize, u8>::Err(69);
            }
        }
    }
    Result::<usize, u8>::Err(99)
}

fn check_case(buf: &[u8]) -> bool
    requires { buf.len() <= 4096 }
{
    match validate_json(buf) {
        Result::Ok(_) => true,
        Result::Err(_) => false,
    }
}

fn main() {
    // {"a":123,"ok":true,"arr":[1,"hi\"x",null]}
    let valid: [u8; 42] = [
        123, 34, 97, 34, 58, 49, 50, 51, 44, 34, 111, 107, 34, 58, 116, 114, 117, 101, 44,
        34, 97, 114, 114, 34, 58, 91, 49, 44, 34, 104, 105, 92, 34, 120, 34, 44, 110, 117, 108, 108, 93, 125
    ];
    // {"a":"unterm
    let bad_str: [u8; 12] = [123, 34, 97, 34, 58, 34, 117, 110, 116, 101, 114, 109];
    // [1,]
    let bad_comma: [u8; 4] = [91, 49, 44, 93];
    // [1}
    let bad_brack: [u8; 3] = [91, 49, 125];
    println(check_case(valid));
    println(check_case(bad_str));
    println(check_case(bad_comma));
    println(check_case(bad_brack));
}
"#;
    let tmp = std::env::temp_dir().join(format!("fang_g01_json_{}.fg", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let (_, checked) = check_file(&tmp).unwrap_or_else(|(_, e)| panic!("typecheck failed: {:?}", e));
    let _ = std::fs::remove_file(&tmp);
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "JSON verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = fang::interp::run_main(&checked).unwrap();
    assert_eq!(out, vec!["true", "false", "false", "false"]);
}
