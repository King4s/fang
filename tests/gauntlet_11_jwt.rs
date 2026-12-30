use std::collections::{BTreeMap, HashSet};
use std::path::Path;

use fang::audit::audit_program;
use fang::audit_extra::{check_uniqueness, run_contract_mutations, UniquenessStatus};
use fang::cert::sha256_hex;
use fang::interp::{eval_call, Value};
use fang::json::{parse_json, JsonValue};
use fang::prover::SolverMode;
use fang::{check_file, verify_program};

const CORPUS_TOKENS: &str = "tests/fixtures/provenjwt/tokens.jsonl";
const CORPUS_KEYSETS: &str = "tests/fixtures/provenjwt/keysets.jsonl";

fn checked_jwt_core() -> fang::ast::CheckedProgram {
    let (_, checked) =
        check_file(Path::new("examples/jwt_hs256_core.fg")).expect("jwt_hs256_core.fg checks");
    checked
}

#[test]
fn gauntlet_11_jwt_core_proves_and_passes_strict_audit() {
    let checked = checked_jwt_core();
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(rep.is_ok(), "jwt_hs256_core.fg failed: {:?}", rep.failures);
    assert_eq!(rep.total_vcs, 58);

    let audit = audit_program(&checked, SolverMode::Builtin);
    assert!(audit.is_clean(), "jwt_hs256_core.fg audit issues");
    assert_eq!(audit.pure_pub_count, 7);

    let uniq = check_uniqueness(&checked, SolverMode::Builtin);
    let scalar_fns = [
        "jwt_check_time_claims",
        "jwt_check_size_bounds",
        "jwt_check_alg_and_key_policy",
        "jwt_b64url_val",
    ];
    for name in scalar_fns {
        let u = uniq.iter().find(|x| x.function == name).expect("missing uniqueness entry");
        assert!(
            matches!(u.status, UniquenessStatus::OneLiner),
            "expected OneLiner for {}, got {:?}",
            name,
            u.status
        );
    }

    let mrep = run_contract_mutations(&checked, SolverMode::Builtin);
    for name in scalar_fns {
        assert!(
            !mrep.survived.iter().any(|s| s.function == name),
            "unexpected surviving mutant in {}: {:?}",
            name,
            mrep.survived
        );
    }
}

// --- Verified Fang kernel bridges ---

fn fang_bool(res: Result<Value, String>, name: &str) -> bool {
    match res.unwrap_or_else(|e| panic!("{} interp error: {}", name, e)) {
        Value::Bool(b) => b,
        other => panic!("{} returned non-bool: {:?}", name, other),
    }
}

fn fang_check_size(checked: &fang::ast::CheckedProgram, tok_len: usize, hdr_len: usize, depth: usize) -> bool {
    fang_bool(
        eval_call(
            checked,
            "jwt_check_size_bounds",
            vec![
                Value::Int(tok_len as i128),
                Value::Int(hdr_len as i128),
                Value::Int(depth as i128),
            ],
        ),
        "jwt_check_size_bounds",
    )
}

#[allow(clippy::too_many_arguments)]
fn fang_check_time(
    checked: &fang::ast::CheckedProgram,
    has_exp: bool,
    exp: u64,
    require_exp: bool,
    has_nbf: bool,
    nbf: u64,
    now: u64,
    leeway: u64,
) -> bool {
    fang_bool(
        eval_call(
            checked,
            "jwt_check_time_claims",
            vec![
                Value::Bool(has_exp),
                Value::Int(exp as i128),
                Value::Bool(require_exp),
                Value::Bool(has_nbf),
                Value::Int(nbf as i128),
                Value::Int(now as i128),
                Value::Int(leeway as i128),
            ],
        ),
        "jwt_check_time_claims",
    )
}

fn fang_check_policy(
    checked: &fang::ast::CheckedProgram,
    alg_is_hs256: bool,
    allow_hs256: bool,
    key_is_oct: bool,
    key_len: usize,
    sig_ok: bool,
) -> bool {
    fang_bool(
        eval_call(
            checked,
            "jwt_check_alg_and_key_policy",
            vec![
                Value::Bool(alg_is_hs256),
                Value::Bool(allow_hs256),
                Value::Bool(key_is_oct),
                Value::Int(key_len as i128),
                Value::Int(32),
                Value::Bool(sig_ok),
            ],
        ),
        "jwt_check_alg_and_key_policy",
    )
}

fn b64url_val(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'-' => Some(62),
        b'_' => Some(63),
        _ => None,
    }
}

/// Strict canonical unpadded base64url decode (RFC 4648 §5 + RFC 7515 §2).
/// Rejects padding, whitespace, wrong alphabet, len%4==1, and non-zero trailing bits.
fn decode_b64url_strict(src: &[u8]) -> Option<Vec<u8>> {
    let n = src.len();
    let rem = n % 4;
    if rem == 1 {
        return None;
    }
    let mut vals = Vec::with_capacity(n);
    for &b in src {
        vals.push(b64url_val(b)?);
    }
    if rem == 2 && (vals[n - 1] & 15) != 0 {
        return None;
    }
    if rem == 3 && (vals[n - 1] & 3) != 0 {
        return None;
    }
    let mut out = Vec::with_capacity((n * 3) / 4);
    let mut i = 0;
    while i + 4 <= n {
        let a = vals[i] as u32;
        let b = vals[i + 1] as u32;
        let c = vals[i + 2] as u32;
        let d = vals[i + 3] as u32;
        out.push(((a << 2) | (b >> 4)) as u8);
        out.push((((b & 15) << 4) | (c >> 2)) as u8);
        out.push((((c & 3) << 6) | d) as u8);
        i += 4;
    }
    if rem == 2 {
        let a = vals[i] as u32;
        let b = vals[i + 1] as u32;
        out.push(((a << 2) | (b >> 4)) as u8);
    } else if rem == 3 {
        let a = vals[i] as u32;
        let b = vals[i + 1] as u32;
        let c = vals[i + 2] as u32;
        out.push(((a << 2) | (b >> 4)) as u8);
        out.push((((b & 15) << 4) | (c >> 2)) as u8);
    }
    Some(out)
}

fn hex_decode(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len() / 2);
    let val = |c: u8| -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            b'A'..=b'F' => c - b'A' + 10,
            _ => panic!("bad hex byte"),
        }
    };
    let mut i = 0;
    while i + 1 < b.len() {
        out.push((val(b[i]) << 4) | val(b[i + 1]));
        i += 2;
    }
    out
}

fn sha256(data: &[u8]) -> [u8; 32] {
    hex_decode(&sha256_hex(data)).try_into().unwrap()
}

fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut block = [0u8; 64];
    if key.len() > 64 {
        let hk = sha256(key);
        block[..32].copy_from_slice(&hk);
    } else {
        block[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= block[i];
        opad[i] ^= block[i];
    }
    let mut inner = Vec::with_capacity(64 + msg.len());
    inner.extend_from_slice(&ipad);
    inner.extend_from_slice(msg);
    let inner_hash = sha256(&inner);
    let mut outer = [0u8; 96];
    outer[..64].copy_from_slice(&opad);
    outer[64..].copy_from_slice(&inner_hash);
    sha256(&outer)
}

fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

// --- Strict RFC 8259 JSON parser (rejects duplicate keys, lone surrogates, bad numbers, depth > 32, trailing data) ---

#[derive(Debug, Clone)]
enum JVal {
    Null,
    Bool,
    UInt(u64),
    NegInt,
    FloatOrBigNum,
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

struct StrictJson<'a> {
    s: &'a [u8],
    i: usize,
    max_depth: usize,
}

impl<'a> StrictJson<'a> {
    fn parse(bytes: &'a [u8]) -> Result<(JVal, usize), &'static str> {
        // Must be valid UTF-8 and no leading BOM
        if std::str::from_utf8(bytes).is_err() {
            return Err("invalid utf8");
        }
        if bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
            return Err("bom");
        }
        let mut p = Self { s: bytes, i: 0, max_depth: 0 };
        p.skip_ws();
        let v = p.parse_val(0)?;
        p.skip_ws();
        if p.i != p.s.len() {
            return Err("trailing bytes");
        }
        Ok((v, p.max_depth))
    }

    fn skip_ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }

    fn parse_val(&mut self, depth: usize) -> Result<JVal, &'static str> {
        let Some(&b) = self.s.get(self.i) else { return Err("eof"); };
        match b {
            b'{' => self.parse_obj(depth + 1),
            b'[' => self.parse_arr(depth + 1),
            b'"' => Ok(JVal::Str(self.parse_str()?)),
            b't' => self.parse_lit(b"true", JVal::Bool),
            b'f' => self.parse_lit(b"false", JVal::Bool),
            b'n' => self.parse_lit(b"null", JVal::Null),
            b'-' | b'0'..=b'9' => self.parse_num(),
            _ => Err("bad value"),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: JVal) -> Result<JVal, &'static str> {
        if self.s[self.i..].starts_with(lit) {
            self.i += lit.len();
            Ok(val)
        } else {
            Err("bad literal")
        }
    }

    fn parse_obj(&mut self, depth: usize) -> Result<JVal, &'static str> {
        if depth > 32 {
            return Err("depth limit");
        }
        self.max_depth = self.max_depth.max(depth);
        self.i += 1; // '{'
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.s.get(self.i) == Some(&b'}') {
            self.i += 1;
            return Ok(JVal::Obj(map));
        }
        loop {
            self.skip_ws();
            if self.s.get(self.i) != Some(&b'"') {
                return Err("expected key string");
            }
            let key = self.parse_str()?;
            if map.contains_key(&key) {
                return Err("duplicate key");
            }
            self.skip_ws();
            if self.s.get(self.i) != Some(&b':') {
                return Err("expected colon");
            }
            self.i += 1;
            self.skip_ws();
            let val = self.parse_val(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.s.get(self.i) {
                Some(b',') => { self.i += 1; }
                Some(b'}') => { self.i += 1; return Ok(JVal::Obj(map)); }
                _ => return Err("expected comma or }"),
            }
        }
    }

    fn parse_arr(&mut self, depth: usize) -> Result<JVal, &'static str> {
        if depth > 32 {
            return Err("depth limit");
        }
        self.max_depth = self.max_depth.max(depth);
        self.i += 1; // '['
        self.skip_ws();
        let mut arr = Vec::new();
        if self.s.get(self.i) == Some(&b']') {
            self.i += 1;
            return Ok(JVal::Arr(arr));
        }
        loop {
            self.skip_ws();
            arr.push(self.parse_val(depth)?);
            self.skip_ws();
            match self.s.get(self.i) {
                Some(b',') => { self.i += 1; }
                Some(b']') => { self.i += 1; return Ok(JVal::Arr(arr)); }
                _ => return Err("expected comma or ]"),
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, &'static str> {
        if self.i + 4 > self.s.len() {
            return Err("short unicode escape");
        }
        let mut v = 0u16;
        for k in 0..4 {
            let d = match self.s[self.i + k] {
                b'0'..=b'9' => (self.s[self.i + k] - b'0') as u16,
                b'a'..=b'f' => (self.s[self.i + k] - b'a' + 10) as u16,
                b'A'..=b'F' => (self.s[self.i + k] - b'A' + 10) as u16,
                _ => return Err("bad hex escape"),
            };
            v = (v << 4) | d;
        }
        self.i += 4;
        Ok(v)
    }

    fn parse_str(&mut self) -> Result<String, &'static str> {
        self.i += 1; // '"'
        let mut out = String::new();
        while let Some(&b) = self.s.get(self.i) {
            if b == b'"' {
                self.i += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err("unescaped control char");
            }
            if b == b'\\' {
                self.i += 1;
                let Some(&esc) = self.s.get(self.i) else { return Err("eof escape"); };
                self.i += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let u1 = self.parse_hex4()?;
                        if u1 == 0 {
                            return Err("embedded nul");
                        }
                        if (0xD800..=0xDBFF).contains(&u1) {
                            if !self.s[self.i..].starts_with(b"\\u") {
                                return Err("lone high surrogate");
                            }
                            self.i += 2;
                            let u2 = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&u2) {
                                return Err("bad low surrogate");
                            }
                            let cp = 0x10000 + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00));
                            let ch = char::from_u32(cp).ok_or("bad codepoint")?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&u1) {
                            return Err("lone low surrogate");
                        } else {
                            let ch = char::from_u32(u1 as u32).ok_or("bad codepoint")?;
                            out.push(ch);
                        }
                    }
                    _ => return Err("bad escape"),
                }
            } else if b < 0x80 {
                out.push(b as char);
                self.i += 1;
            } else {
                let tail = std::str::from_utf8(&self.s[self.i..]).map_err(|_| "bad utf8")?;
                let ch = tail.chars().next().ok_or("eof utf8")?;
                out.push(ch);
                self.i += ch.len_utf8();
            }
        }
        Err("unterminated string")
    }

    fn parse_num(&mut self) -> Result<JVal, &'static str> {
        let start = self.i;
        let neg = if self.s.get(self.i) == Some(&b'-') { self.i += 1; true } else { false };
        match self.s.get(self.i) {
            Some(b'0') => {
                self.i += 1;
                if matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                    return Err("leading zero");
                }
            }
            Some(b'1'..=b'9') => {
                self.i += 1;
                while matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                    self.i += 1;
                }
            }
            _ => return Err("bad number"),
        }
        let mut is_float = false;
        if self.s.get(self.i) == Some(&b'.') {
            is_float = true;
            self.i += 1;
            if !matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                return Err("bad fraction");
            }
            while matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                self.i += 1;
            }
        }
        if matches!(self.s.get(self.i), Some(b'e' | b'E')) {
            is_float = true;
            self.i += 1;
            if matches!(self.s.get(self.i), Some(b'+' | b'-')) {
                self.i += 1;
            }
            if !matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                return Err("bad exponent");
            }
            while matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                self.i += 1;
            }
        }
        if is_float {
            return Ok(JVal::FloatOrBigNum);
        }
        if neg {
            return Ok(JVal::NegInt);
        }
        let digits = std::str::from_utf8(&self.s[start..self.i]).map_err(|_| "bad int")?;
        match digits.parse::<u64>() {
            Ok(v) => Ok(JVal::UInt(v)),
            Err(_) => Ok(JVal::FloatOrBigNum),
        }
    }
}

#[derive(Clone)]
struct Hs256Key {
    kid: Option<String>,
    bytes: Vec<u8>,
}

fn parse_jwk_hs256(jwk_text: &str) -> Result<Hs256Key, &'static str> {
    let (val, _) = StrictJson::parse(jwk_text.as_bytes())?;
    let JVal::Obj(obj) = val else { return Err("jwk not object"); };
    match obj.get("kty") {
        Some(JVal::Str(s)) if s == "oct" => {}
        _ => return Err("kty != oct"),
    }
    match obj.get("alg") {
        Some(JVal::Str(s)) if s == "HS256" => {}
        _ => return Err("jwk alg missing or != HS256"),
    }
    if let Some(use_v) = obj.get("use") {
        match use_v {
            JVal::Str(s) if s == "sig" => {}
            _ => return Err("jwk use != sig"),
        }
    }
    if let Some(ops) = obj.get("key_ops") {
        let JVal::Arr(arr) = ops else { return Err("key_ops not array"); };
        let mut seen = HashSet::new();
        let mut has_verify = false;
        for item in arr {
            let JVal::Str(op) = item else { return Err("key_ops non-string"); };
            if !seen.insert(op.as_str()) {
                return Err("duplicate key_op");
            }
            if !matches!(op.as_str(), "sign" | "verify") {
                return Err("disallowed key_op");
            }
            if op == "verify" {
                has_verify = true;
            }
        }
        if !has_verify {
            return Err("key_ops missing verify");
        }
    }
    if obj.contains_key("n") || obj.contains_key("e") || obj.contains_key("crv") || obj.contains_key("x") || obj.contains_key("y") || obj.contains_key("d") {
        return Err("asymmetric key params present");
    }
    let kid = match obj.get("kid") {
        Some(JVal::Str(s)) => Some(s.clone()),
        Some(_) => return Err("kid not string"),
        None => None,
    };
    let k_str = match obj.get("k") {
        Some(JVal::Str(s)) => s,
        _ => return Err("missing k"),
    };
    let k_bytes = decode_b64url_strict(k_str.as_bytes()).ok_or("bad k base64url")?;
    if k_bytes.len() < 32 {
        return Err("key too short");
    }
    Ok(Hs256Key { kid, bytes: k_bytes })
}

struct VerifyCfg<'a> {
    allowed_algs: &'a [String],
    keys: &'a [Hs256Key],
    expected_iss: Option<&'a str>,
    expected_aud: Option<&'a str>,
    require_exp: bool,
    leeway: u64,
    now: u64,
}

fn verify_jwt_hs256(
    checked: &fang::ast::CheckedProgram,
    token: &str,
    cfg: &VerifyCfg<'_>,
) -> Result<(), &'static str> {
    let tok_bytes = token.as_bytes();
    if !fang_check_size(checked, tok_bytes.len(), 0, 0) {
        return Err("token too large");
    }
    let mut dot_pos = [0usize; 2];
    let mut dots = 0usize;
    for (idx, &b) in tok_bytes.iter().enumerate() {
        if b == b'.' {
            if dots >= 2 {
                return Err("too many dots");
            }
            dot_pos[dots] = idx;
            dots += 1;
        }
    }
    if dots != 2 {
        return Err("expected 3 segments");
    }
    let (hdr_b64, pay_b64, sig_b64) = (
        &tok_bytes[..dot_pos[0]],
        &tok_bytes[dot_pos[0] + 1..dot_pos[1]],
        &tok_bytes[dot_pos[1] + 1..],
    );
    if hdr_b64.is_empty() || pay_b64.is_empty() || sig_b64.is_empty() {
        return Err("empty segment");
    }
    if !fang_check_size(checked, tok_bytes.len(), hdr_b64.len(), 0) {
        return Err("header too large");
    }

    let hdr_raw = decode_b64url_strict(hdr_b64).ok_or("bad header b64url")?;
    let pay_raw = decode_b64url_strict(pay_b64).ok_or("bad payload b64url")?;
    let sig_raw = decode_b64url_strict(sig_b64).ok_or("bad sig b64url")?;
    if sig_raw.len() != 32 {
        return Err("bad sig len");
    }
    let sig_arr: [u8; 32] = sig_raw.try_into().unwrap();

    let (hdr_val, hdr_depth) = StrictJson::parse(&hdr_raw)?;
    let (pay_val, pay_depth) = StrictJson::parse(&pay_raw)?;
    if !fang_check_size(checked, tok_bytes.len(), hdr_b64.len(), hdr_depth.max(pay_depth)) {
        return Err("json too deep");
    }
    let JVal::Obj(hdr) = hdr_val else { return Err("header not object"); };
    let JVal::Obj(pay) = pay_val else { return Err("payload not object"); };

    // Header checks (RFC 7515 §4.1)
    let alg_is_hs256 = matches!(hdr.get("alg"), Some(JVal::Str(s)) if s == "HS256");
    let allow_hs256 = cfg.allowed_algs.iter().any(|a| a == "HS256");
    if !alg_is_hs256 || !allow_hs256 {
        return Err("alg rejected");
    }
    if hdr.contains_key("crit")
        || hdr.contains_key("jwk")
        || hdr.contains_key("jku")
        || hdr.contains_key("x5u")
        || hdr.contains_key("x5c")
        || hdr.contains_key("x5t")
        || hdr.contains_key("x5t#S256")
        || hdr.contains_key("b64")
        || hdr.contains_key("zip")
    {
        return Err("unsupported/forbidden header param");
    }
    if let Some(typ) = hdr.get("typ") {
        let JVal::Str(s) = typ else { return Err("typ not string"); };
        if !s.eq_ignore_ascii_case("JWT") {
            return Err("typ != JWT");
        }
    }
    if let Some(cty) = hdr.get("cty") {
        let JVal::Str(s) = cty else { return Err("cty not string"); };
        if !s.eq_ignore_ascii_case("JSON") {
            return Err("nested JWT / unsupported cty");
        }
    }
    let tok_kid = match hdr.get("kid") {
        Some(JVal::Str(s)) => Some(s.as_str()),
        Some(_) => return Err("kid not string"),
        None => None,
    };

    // Strict key selection (must match uniquely when kid present; single key when absent)
    if cfg.keys.is_empty() {
        return Err("no keys");
    }
    let chosen_key = match tok_kid {
        Some(kid) => {
            let matches: Vec<&Hs256Key> = cfg
                .keys
                .iter()
                .filter(|k| k.kid.as_deref() == Some(kid))
                .collect();
            if matches.len() == 1 {
                matches[0]
            } else if matches.is_empty() && cfg.keys.len() == 1 && cfg.keys[0].kid.is_none() {
                &cfg.keys[0]
            } else {
                return Err("kid mismatch or ambiguous");
            }
        }
        None => {
            if cfg.keys.len() == 1 {
                &cfg.keys[0]
            } else {
                return Err("missing kid with multiple keys");
            }
        }
    };

    // HMAC-SHA256 verification + verified Fang policy kernel
    let signing_input = &tok_bytes[..dot_pos[1]];
    let mac = hmac_sha256(&chosen_key.bytes, signing_input);
    let sig_ok = ct_eq_32(&mac, &sig_arr);
    if !fang_check_policy(checked, alg_is_hs256, allow_hs256, true, chosen_key.bytes.len(), sig_ok) {
        return Err("policy/signature rejected");
    }

    // Claims checks (RFC 7519 §4.1)
    let (has_exp, exp) = match pay.get("exp") {
        Some(JVal::UInt(v)) => (true, *v),
        Some(_) => return Err("exp not non-negative integer"),
        None => (false, 0),
    };
    let (has_nbf, nbf) = match pay.get("nbf") {
        Some(JVal::UInt(v)) => (true, *v),
        Some(_) => return Err("nbf not non-negative integer"),
        None => (false, 0),
    };
    if let Some(iat) = pay.get("iat") {
        if !matches!(iat, JVal::UInt(_)) {
            return Err("iat not non-negative integer");
        }
    }
    if !fang_check_time(checked, has_exp, exp, cfg.require_exp, has_nbf, nbf, cfg.now, cfg.leeway) {
        return Err("time claim rejected");
    }
    if let Some(want_iss) = cfg.expected_iss {
        match pay.get("iss") {
            Some(JVal::Str(got)) if got == want_iss => {}
            _ => return Err("iss mismatch"),
        }
    } else if let Some(iss) = pay.get("iss") {
        if !matches!(iss, JVal::Str(_)) {
            return Err("iss not string");
        }
    }
    if let Some(want_aud) = cfg.expected_aud {
        match pay.get("aud") {
            Some(JVal::Str(got)) if got == want_aud => {}
            Some(JVal::Arr(items)) => {
                let mut ok = false;
                for it in items {
                    let JVal::Str(s) = it else { return Err("aud element not string"); };
                    if s == want_aud {
                        ok = true;
                    }
                }
                if !ok {
                    return Err("aud mismatch");
                }
            }
            _ => return Err("aud missing or invalid"),
        }
    }
    Ok(())
}

fn json_opt_str(v: &JsonValue, k: &str) -> Option<String> {
    v.get(k).and_then(|x| x.as_str()).map(|s| s.to_string())
}

fn json_str_vec(v: &JsonValue, k: &str) -> Vec<String> {
    match v.get(k) {
        Some(JsonValue::Array(arr)) => arr.iter().filter_map(|x| x.as_str().map(str::to_string)).collect(),
        _ => Vec::new(),
    }
}

fn json_u64(v: &JsonValue, k: &str) -> u64 {
    match v.get(k) {
        Some(JsonValue::Int(n)) if *n >= 0 => *n as u64,
        _ => 0,
    }
}

#[test]
fn gauntlet_11_provenjwt_165_tokens_and_59_keysets() {
    let checked = checked_jwt_core();

    // 1. Token corpus (163 inline + 2 oversize synthetic = 165 total)
    let tok_raw = std::fs::read_to_string(CORPUS_TOKENS).expect("read tokens.jsonl");
    let mut tok_total = 0usize;
    let mut tok_mismatches = Vec::new();
    for line in tok_raw.lines() {
        if line.trim().is_empty() {
            continue;
        }
        tok_total += 1;
        let obj = parse_json(line).expect("parse token line");
        let id = json_opt_str(&obj, "id").unwrap_or_default();
        let expected = json_opt_str(&obj, "expected").unwrap_or_default();
        let profile = json_opt_str(&obj, "profile").unwrap_or_default();
        let cfg_j = obj.get("config").expect("config");

        let token_owned;
        let token = if let Some(t) = obj.get("token").and_then(|v| v.as_str()) {
            t
        } else {
            // External large-file case (>65536 bytes): generate oversized placeholder
            token_owned = format!("a.{}.c", "A".repeat(70000));
            &token_owned
        };
        let allowed_algs = json_str_vec(cfg_j, "allowed_algs");
        let key_bytes = hex_decode(&json_opt_str(cfg_j, "key_hex").unwrap_or_default());
        let keys = vec![Hs256Key { kid: None, bytes: key_bytes }];
        let expected_iss = json_opt_str(cfg_j, "expected_iss");
        let expected_aud = json_opt_str(cfg_j, "expected_aud");
        let require_exp = cfg_j.get("require_exp").and_then(|v| v.as_bool()).unwrap_or(false);
        let leeway = json_u64(cfg_j, "leeway");
        let now = json_u64(cfg_j, "now");
        let cfg = VerifyCfg {
            allowed_algs: &allowed_algs,
            keys: &keys,
            expected_iss: expected_iss.as_deref(),
            expected_aud: expected_aud.as_deref(),
            require_exp,
            leeway,
            now,
        };
        let got = if verify_jwt_hs256(&checked, token, &cfg).is_ok() { "accept" } else { "reject" };
        if got != expected {
            let reason = verify_jwt_hs256(&checked, token, &cfg).err().unwrap_or("ok");
            tok_mismatches.push(format!("{} [{}]: exp={} got={} ({})", id, profile, expected, got, reason));
        }
    }

    // 2. Keyset corpus (59 cases)
    let ks_raw = std::fs::read_to_string(CORPUS_KEYSETS).expect("read keysets.jsonl");
    let mut ks_total = 0usize;
    let mut ks_mismatches = Vec::new();
    for line in ks_raw.lines() {
        if line.trim().is_empty() {
            continue;
        }
        ks_total += 1;
        let obj = parse_json(line).expect("parse keyset line");
        let id = json_opt_str(&obj, "id").unwrap_or_default();
        let expected = json_opt_str(&obj, "expected").unwrap_or_default();
        let profile = json_opt_str(&obj, "profile").unwrap_or_default();
        let jwks = json_str_vec(&obj, "jwks");
        let token = json_opt_str(&obj, "token").unwrap_or_default();
        let allowed_algs = json_str_vec(&obj, "allowed_algs");
        let now = json_u64(&obj, "now");

        let mut parsed_keys = Vec::new();
        let mut keyset_ok = true;
        let mut seen_kids = HashSet::new();
        for j in &jwks {
            match parse_jwk_hs256(j) {
                Ok(k) => {
                    if let Some(ref kid) = k.kid {
                        if !seen_kids.insert(kid.clone()) {
                            keyset_ok = false;
                            break;
                        }
                    }
                    parsed_keys.push(k);
                }
                Err(_) => {
                    keyset_ok = false;
                    break;
                }
            }
        }
        let res = if !keyset_ok {
            Err("invalid keyset")
        } else {
            let cfg = VerifyCfg {
                allowed_algs: &allowed_algs,
                keys: &parsed_keys,
                expected_iss: None,
                expected_aud: None,
                require_exp: false,
                leeway: 0,
                now,
            };
            verify_jwt_hs256(&checked, &token, &cfg)
        };
        let got = if res.is_ok() { "accept" } else { "reject" };
        if got != expected {
            ks_mismatches.push(format!("{} [{}]: exp={} got={} ({})", id, profile, expected, got, res.err().unwrap_or("ok")));
        }
    }

    assert_eq!(tok_total, 165);
    assert_eq!(ks_total, 59);
    assert!(
        tok_mismatches.is_empty() && ks_mismatches.is_empty(),
        "provenjwt mismatches:\nTokens ({}):\n{}\nKeysets ({}):\n{}",
        tok_mismatches.len(),
        tok_mismatches.join("\n"),
        ks_mismatches.len(),
        ks_mismatches.join("\n")
    );
}
