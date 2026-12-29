use crate::ast::Diagnostic;
use crate::formula::{VcKind, VerificationCondition};
use crate::prover::ProofOutcome;
use crate::{FnStatus, VerificationReport};

/// Minimal zero-dependency JSON value type for `--format json` and `fang mcp`.
#[derive(Debug, Clone, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>),
}

impl JsonValue {
    pub fn obj(fields: Vec<(&str, JsonValue)>) -> Self {
        JsonValue::Object(
            fields
                .into_iter()
                .map(|(k, v)| (k.to_string(), v))
                .collect(),
        )
    }

    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        match self {
            JsonValue::Object(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_f64(&self) -> Option<f64> {
        match self {
            JsonValue::Float(f) => Some(*f),
            JsonValue::Int(n) => Some(*n as f64),
            _ => None,
        }
    }

    pub fn to_json(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out);
        out
    }

    fn write_json(&self, out: &mut String) {
        match self {
            JsonValue::Null => out.push_str("null"),
            JsonValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            JsonValue::Int(n) => out.push_str(&n.to_string()),
            JsonValue::Float(f) => {
                if f.is_finite() {
                    out.push_str(&format!("{:?}", f));
                } else {
                    out.push_str("null");
                }
            }
            JsonValue::Str(s) => write_json_str(s, out),
            JsonValue::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_json(out);
                }
                out.push(']');
            }
            JsonValue::Object(entries) => {
                out.push('{');
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_json_str(k, out);
                    out.push(':');
                    v.write_json(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Parse a JSON value from a string.
pub fn parse_json(input: &str) -> Result<JsonValue, String> {
    let mut p = JsonParser {
        bytes: input.as_bytes(),
        pos: 0,
    };
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing characters at byte {}", p.pos));
    }
    Ok(val)
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn parse_value(&mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonValue::Str),
            Some(b't') => self.expect_lit(b"true", JsonValue::Bool(true)),
            Some(b'f') => self.expect_lit(b"false", JsonValue::Bool(false)),
            Some(b'n') => self.expect_lit(b"null", JsonValue::Null),
            Some(b'-') | Some(b'0'..=b'9') => self.parse_number(),
            Some(c) => Err(format!("unexpected byte '{}' at {}", c as char, self.pos)),
            None => Err("unexpected EOF in JSON".into()),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid literal at byte {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            let frac_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            if self.pos == frac_start {
                return Err("expected digit after decimal point in JSON number".into());
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err("expected digit in exponent of JSON number".into());
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid utf-8 in number".to_string())?;
        if is_float {
            let f = s
                .parse::<f64>()
                .map_err(|_| format!("invalid number '{}'", s))?;
            if !f.is_finite() {
                return Err(format!("non-finite number '{}'", s));
            }
            return Ok(JsonValue::Float(f));
        }
        let n = s
            .parse::<i64>()
            .map_err(|_| format!("invalid integer '{}'", s))?;
        Ok(JsonValue::Int(n))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.next() != Some(b'"') {
            return Err("expected '\"'".into());
        }
        let mut buf: Vec<u8> = Vec::new();
        while let Some(b) = self.next() {
            match b {
                b'"' => {
                    return String::from_utf8(buf)
                        .map_err(|_| "invalid utf-8 in JSON string".into());
                }
                b'\\' => {
                    let esc = self.next().ok_or("unterminated escape")?;
                    match esc {
                        b'"' => buf.push(b'"'),
                        b'\\' => buf.push(b'\\'),
                        b'/' => buf.push(b'/'),
                        b'b' => buf.push(0x08),
                        b'f' => buf.push(0x0c),
                        b'n' => buf.push(b'\n'),
                        b'r' => buf.push(b'\r'),
                        b't' => buf.push(b'\t'),
                        b'u' => {
                            if self.pos + 4 > self.bytes.len() {
                                return Err("short \\u escape".into());
                            }
                            let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                                .map_err(|_| "invalid \\u escape")?;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| "invalid \\u hex")?;
                            self.pos += 4;
                            let ch = if (0xD800..=0xDBFF).contains(&code) {
                                if self.pos + 6 > self.bytes.len()
                                    || self.bytes[self.pos] != b'\\'
                                    || self.bytes[self.pos + 1] != b'u'
                                {
                                    return Err("unpaired UTF-16 high surrogate in JSON string".into());
                                }
                                let lo_hex = std::str::from_utf8(&self.bytes[self.pos + 2..self.pos + 6])
                                    .map_err(|_| "invalid \\u escape")?;
                                let lo = u32::from_str_radix(lo_hex, 16)
                                    .map_err(|_| "invalid \\u hex")?;
                                if !(0xDC00..=0xDFFF).contains(&lo) {
                                    return Err("invalid UTF-16 low surrogate in JSON string".into());
                                }
                                self.pos += 6;
                                let cp = 0x10000 + (((code - 0xD800) << 10) | (lo - 0xDC00));
                                char::from_u32(cp)
                                    .ok_or_else(|| "invalid Unicode scalar value in surrogate pair".to_string())?
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err("unpaired UTF-16 low surrogate in JSON string".into());
                            } else {
                                char::from_u32(code)
                                    .ok_or_else(|| format!("invalid Unicode scalar value U+{:04X}", code))?
                            };
                            let mut enc = [0u8; 4];
                            buf.extend_from_slice(ch.encode_utf8(&mut enc).as_bytes());
                        }
                        other => return Err(format!("unknown JSON escape '\\{}'", other as char)),
                    }
                }
                other => buf.push(other),
            }
        }
        Err("unterminated JSON string".into())
    }

    fn parse_array(&mut self) -> Result<JsonValue, String> {
        self.next();
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.next();
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.next() {
                Some(b',') => continue,
                Some(b']') => return Ok(JsonValue::Array(items)),
                _ => return Err("expected ',' or ']' in array".into()),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, String> {
        self.next();
        let mut entries = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.next();
            return Ok(JsonValue::Object(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.next() != Some(b':') {
                return Err("expected ':' after object key".into());
            }
            let val = self.parse_value()?;
            entries.push((key, val));
            self.skip_ws();
            match self.next() {
                Some(b',') => continue,
                Some(b'}') => return Ok(JsonValue::Object(entries)),
                _ => return Err("expected ',' or '}' in object".into()),
            }
        }
    }
}

/// Produce a concrete, actionable fix hint for any failed VC (ideal for AI agents).
pub fn fix_hint(vc: &VerificationCondition) -> String {
    match vc.kind {
        VcKind::Overflow => {
            "Add a `requires { ... }` bound on the inputs, widen the integer type (e.g. `u8` -> `u32` or `i64`), or rewrite arithmetic to avoid intermediate overflow (e.g. `lo + (hi - lo) / 2`).".into()
        }
        VcKind::DivByZero => {
            "Add a `requires { divisor != 0 }` precondition or guard the division with `if divisor != 0 { ... }`.".into()
        }
        VcKind::ShiftBounds => {
            "Add a `requires { shift < bitwidth }` precondition (e.g. `< 8` for `u8`, `< 32` for `u32`/`i32`, `< 64` for `u64`/`i64`/`usize`) or guard the shift.".into()
        }
        VcKind::BoundsCheck => {
            "Add `requires { index < buf.len() }` on the function or strengthen the loop `invariant { i < buf.len() }` / `while i < buf.len()`.".into()
        }
        VcKind::Precondition => {
            "Prove the callee's `requires { ... }` precondition before calling it (add a guard or propagate the requirement into the caller's `requires`).".into()
        }
        VcKind::Postcondition => {
            "Strengthen the function body logic, add stronger loop invariants, or verify that the `ensures { ... }` contract matches the intended specification.".into()
        }
        VcKind::Assertion => {
            "Ensure the asserted fact follows from the current `requires`, branch conditions, or loop invariants.".into()
        }
        VcKind::LoopInvariantInit => {
            "Initialize loop variables so the `invariant { ... }` holds before the first iteration, or add a `requires` precondition.".into()
        }
        VcKind::LoopInvariantPreserved => {
            "Strengthen the loop `invariant { ... }` to relate all mutated loop variables so the invariant holds after the body executes.".into()
        }
        VcKind::LoopTerminationNonNeg => {
            "Ensure the `decreases { ... }` expression is always `>= 0` when the loop condition holds (add a loop invariant like `i <= n`).".into()
        }
        VcKind::LoopTerminationDecreases => {
            "Replace the `decreases { ... }` measure with an expression that strictly decreases on every loop iteration (e.g. `n - i`).".into()
        }
    }
}

pub fn report_to_json(files: &[(String, String)], report: &VerificationReport) -> JsonValue {
    let fns: Vec<JsonValue> = report
        .functions
        .iter()
        .map(|f| {
            let status = match f.status {
                FnStatus::Verified => "verified",
                FnStatus::Failed => "failed",
                FnStatus::Trusted => "trusted",
                FnStatus::Unproved => "unproved",
            };
            JsonValue::obj(vec![
                ("name", JsonValue::Str(f.name.clone())),
                ("status", JsonValue::Str(status.into())),
                ("proved", JsonValue::Int(f.proved as i64)),
                ("failed", JsonValue::Int(f.failed as i64)),
                ("unknown", JsonValue::Int(f.unknown as i64)),
                (
                    "axioms",
                    JsonValue::Array(
                        f.axiom_deps
                            .iter()
                            .map(|a| JsonValue::Str(a.clone()))
                            .collect(),
                    ),
                ),
            ])
        })
        .collect();

    let failures: Vec<JsonValue> = report
        .failures
        .iter()
        .map(|fail| {
            let file_name = files
                .get(fail.vc.span.file_id)
                .map(|(n, _)| n.clone())
                .unwrap_or_else(|| "<source>".into());
            let (kind_str, ce, reason) = match &fail.outcome {
                ProofOutcome::Refuted { counterexample } => (
                    "refuted",
                    JsonValue::Object(
                        counterexample
                            .iter()
                            .map(|(k, v)| (crate::vcgen_float::pretty_f64_text(k), JsonValue::Str(v.clone())))
                            .collect(),
                    ),
                    JsonValue::Null,
                ),
                ProofOutcome::Unknown { reason } => (
                    "unknown",
                    JsonValue::Object(Vec::new()),
                    JsonValue::Str(reason.clone()),
                ),
                ProofOutcome::Proved => ("proved", JsonValue::Object(Vec::new()), JsonValue::Null),
            };
            JsonValue::obj(vec![
                ("function", JsonValue::Str(fail.vc.function.clone())),
                ("kind", JsonValue::Str(fail.vc.kind.to_string())),
                ("status", JsonValue::Str(kind_str.into())),
                ("message", JsonValue::Str(fail.vc.description.clone())),
                ("goal", JsonValue::Str(crate::vcgen_float::pretty_f64_text(&fail.vc.goal.to_string()))),
                ("file", JsonValue::Str(file_name)),
                ("line", JsonValue::Int(fail.vc.span.line as i64)),
                ("col", JsonValue::Int(fail.vc.span.col as i64)),
                ("counterexample", ce),
                ("reason", reason),
                ("fix_hint", JsonValue::Str(fix_hint(&fail.vc))),
            ])
        })
        .collect();

    JsonValue::obj(vec![
        ("ok", JsonValue::Bool(report.is_ok())),
        ("total_vcs", JsonValue::Int(report.total_vcs as i64)),
        ("proved", JsonValue::Int(report.proved as i64)),
        ("failed", JsonValue::Int(report.failed as i64)),
        ("unknown", JsonValue::Int(report.unknown as i64)),
        ("elapsed_ms", JsonValue::Int(report.elapsed_ms as i64)),
        ("functions", JsonValue::Array(fns)),
        ("failures", JsonValue::Array(failures)),
    ])
}

pub fn diags_to_json(files: &[(String, String)], diags: &[Diagnostic]) -> JsonValue {
    let items: Vec<JsonValue> = diags
        .iter()
        .map(|d| {
            let file_name = files
                .get(d.span.file_id)
                .map(|(n, _)| n.clone())
                .unwrap_or_else(|| "<source>".into());
            JsonValue::obj(vec![
                ("code", JsonValue::Str(d.code.into())),
                ("severity", JsonValue::Str(d.severity.to_string())),
                ("message", JsonValue::Str(d.message.clone())),
                ("file", JsonValue::Str(file_name)),
                ("line", JsonValue::Int(d.span.line as i64)),
                ("col", JsonValue::Int(d.span.col as i64)),
            ])
        })
        .collect();
    JsonValue::obj(vec![
        ("ok", JsonValue::Bool(false)),
        ("diagnostics", JsonValue::Array(items)),
    ])
}
