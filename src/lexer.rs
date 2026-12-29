use crate::ast::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Literals & identifiers
    Int(i128),
    Float(String),
    Str(String),
    ByteStr(Vec<u8>),
    Ident(String),

    // Keywords
    Fn,
    Pub,
    Const,
    Spec,
    Struct,
    Enum,
    Match,
    For,
    In,
    Forall,
    Exists,
    Import,
    Let,
    Mut,
    If,
    Else,
    While,
    Break,
    Continue,
    Return,
    Requires,
    Ensures,
    Invariant,
    Decreases,
    Assert,
    Assume,
    True,
    False,
    ResultKw,
    Print,
    Println,
    As,

    // Operators
    Implies,    // ==>
    FatArrow,   // =>
    ColonColon, // ::
    DotDot,     // ..
    EqEq,       // ==
    BangEq,  // !=
    LtEq,    // <=
    GtEq,    // >=
    AndAnd,  // &&
    OrOr,    // ||
    Shl,     // <<
    Shr,     // >>
    Arrow,   // ->
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Lt,
    Gt,
    Eq,
    Bang,
    Amp,
    Pipe,
    Caret,

    // Punctuation
    Hash,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semi,
    Dot,
    Question,

    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn tokenize(source: &str) -> Result<Vec<Token>, Diagnostic> {
    tokenize_with_file(source, 0)
}

pub fn tokenize_with_file(source: &str, file_id: usize) -> Result<Vec<Token>, Diagnostic> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut pos = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::with_capacity((len / 4).max(16));

    let mk_span = |l: usize, c: usize, span_len: usize| Span::with_file(file_id, l, c, span_len);

    while pos < len {
        let b = bytes[pos];

        // Fast ASCII whitespace
        if b == b' ' || b == b'\t' || b == b'\r' || b == b'\n' {
            if b == b'\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            pos += 1;
            continue;
        }
        // Unicode whitespace fallback
        if b >= 0x80 {
            let ch = source[pos..].chars().next().unwrap();
            if ch.is_whitespace() {
                col += 1;
                pos += ch.len_utf8();
                continue;
            }
            return Err(Diagnostic::error(
                "E0004",
                format!("unexpected character '{}'", ch),
                mk_span(line, col, 1),
            ));
        }

        // Line comment //
        if b == b'/' && bytes.get(pos + 1) == Some(&b'/') {
            pos += 2;
            col += 2;
            while pos < len && bytes[pos] != b'\n' {
                if bytes[pos] < 0x80 {
                    pos += 1;
                } else {
                    pos += source[pos..].chars().next().unwrap().len_utf8();
                }
                col += 1;
            }
            continue;
        }

        // Block comment /* ... */
        if b == b'/' && bytes.get(pos + 1) == Some(&b'*') {
            let start_line = line;
            let start_col = col;
            pos += 2;
            col += 2;
            let mut closed = false;
            while pos < len {
                let cb = bytes[pos];
                if cb == b'*' && bytes.get(pos + 1) == Some(&b'/') {
                    pos += 2;
                    col += 2;
                    closed = true;
                    break;
                }
                if cb == b'\n' {
                    line += 1;
                    col = 1;
                    pos += 1;
                } else if cb < 0x80 {
                    col += 1;
                    pos += 1;
                } else {
                    col += 1;
                    pos += source[pos..].chars().next().unwrap().len_utf8();
                }
            }
            if !closed {
                return Err(Diagnostic::error(
                    "E0001",
                    "unterminated block comment",
                    mk_span(start_line, start_col, 2),
                ));
            }
            continue;
        }

        let start_line = line;
        let start_col = col;

        // Byte-string literal b"..." and byte-char literal b'x'
        if b == b'b' && matches!(bytes.get(pos + 1), Some(b'"') | Some(b'\'')) {
            let quote = bytes[pos + 1];
            pos += 2;
            col += 2;
            let mut out = Vec::new();
            let mut closed = false;
            while pos < len {
                let cb = bytes[pos];
                if cb == quote {
                    pos += 1;
                    col += 1;
                    closed = true;
                    break;
                }
                if cb == b'\n' {
                    break;
                }
                if cb == b'\\' {
                    pos += 1;
                    col += 1;
                    let esc = bytes.get(pos).copied().ok_or_else(|| {
                        Diagnostic::error(
                            "E0005",
                            "unterminated escape sequence in byte literal",
                            mk_span(start_line, start_col, out.len() + 2),
                        )
                    })?;
                    let decoded = match esc {
                        b'"' => b'"',
                        b'\'' => b'\'',
                        b'\\' => b'\\',
                        b'n' => b'\n',
                        b't' => b'\t',
                        b'r' => b'\r',
                        b'0' => 0,
                        b'x' => {
                            let h1 = bytes.get(pos + 1).copied();
                            let h2 = bytes.get(pos + 2).copied();
                            let hex_val = |c: u8| match c {
                                b'0'..=b'9' => Some(c - b'0'),
                                b'a'..=b'f' => Some(c - b'a' + 10),
                                b'A'..=b'F' => Some(c - b'A' + 10),
                                _ => None,
                            };
                            match (h1.and_then(hex_val), h2.and_then(hex_val)) {
                                (Some(a), Some(c)) => {
                                    pos += 2;
                                    col += 2;
                                    (a << 4) | c
                                }
                                _ => {
                                    return Err(Diagnostic::error(
                                        "E0006",
                                        "invalid \\xHH escape in byte literal",
                                        mk_span(line, col.saturating_sub(1), 4),
                                    ));
                                }
                            }
                        }
                        other => {
                            return Err(Diagnostic::error(
                                "E0006",
                                format!("unknown escape sequence '\\{}'", other as char),
                                mk_span(line, col.saturating_sub(1), 2),
                            ));
                        }
                    };
                    out.push(decoded);
                    pos += 1;
                    col += 1;
                } else {
                    out.push(cb);
                    pos += 1;
                    col += 1;
                }
            }
            if !closed {
                return Err(Diagnostic::error(
                    "E0005",
                    "unterminated byte literal",
                    mk_span(start_line, start_col, out.len() + 2),
                ));
            }
            if quote == b'\'' {
                if out.len() != 1 {
                    return Err(Diagnostic::error(
                        "E0006",
                        "byte char literal must contain exactly 1 byte",
                        mk_span(start_line, start_col, out.len() + 3),
                    ));
                }
                tokens.push(Token {
                    kind: TokenKind::Int(out[0] as i128),
                    span: mk_span(start_line, start_col, 4),
                });
            } else {
                let span_len = out.len() + 3;
                tokens.push(Token {
                    kind: TokenKind::ByteStr(out),
                    span: mk_span(start_line, start_col, span_len),
                });
            }
            continue;
        }

        // String literal "..."
        if b == b'"' {
            pos += 1;
            col += 1;
            let mut buf = String::new();
            let mut closed = false;
            while pos < len {
                let cb = bytes[pos];
                if cb == b'"' {
                    pos += 1;
                    col += 1;
                    closed = true;
                    break;
                }
                if cb == b'\n' {
                    return Err(Diagnostic::error(
                        "E0005",
                        "unterminated string literal",
                        mk_span(start_line, start_col, buf.len() + 1),
                    ));
                }
                if cb == b'\\' {
                    pos += 1;
                    col += 1;
                    let esc = bytes.get(pos).copied().ok_or_else(|| {
                        Diagnostic::error(
                            "E0005",
                            "unterminated escape sequence in string literal",
                            mk_span(start_line, start_col, buf.len() + 1),
                        )
                    })?;
                    let decoded = match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        _ => {
                            let ch = source[pos..].chars().next().unwrap();
                            return Err(Diagnostic::error(
                                "E0006",
                                format!("unknown escape sequence '\\{}'", ch),
                                mk_span(line, col.saturating_sub(1), 2),
                            ));
                        }
                    };
                    buf.push(decoded);
                    pos += 1;
                    col += 1;
                } else if cb < 0x80 {
                    buf.push(cb as char);
                    pos += 1;
                    col += 1;
                } else {
                    let ch = source[pos..].chars().next().unwrap();
                    buf.push(ch);
                    pos += ch.len_utf8();
                    col += 1;
                }
            }
            if !closed {
                return Err(Diagnostic::error(
                    "E0005",
                    "unterminated string literal",
                    mk_span(start_line, start_col, buf.len() + 1),
                ));
            }
            let span_len = buf.len() + 2;
            tokens.push(Token {
                kind: TokenKind::Str(buf),
                span: mk_span(start_line, start_col, span_len),
            });
            continue;
        }

        // Integer/float literal (decimal or 0x hex, supports `_`) — zero-alloc integer parsing.
        if b.is_ascii_digit() {
            let start_pos = pos;
            if b == b'0' && matches!(bytes.get(pos + 1), Some(b'x') | Some(b'X')) {
                pos += 2;
                col += 2;
                let hex_start = pos;
                let mut val: i128 = 0;
                let mut has_digit = false;
                let mut overflow = false;
                while pos < len && (bytes[pos].is_ascii_hexdigit() || bytes[pos] == b'_') {
                    let hb = bytes[pos];
                    if hb != b'_' {
                        has_digit = true;
                        let d = match hb {
                            b'0'..=b'9' => (hb - b'0') as i128,
                            b'a'..=b'f' => (hb - b'a' + 10) as i128,
                            _ => (hb - b'A' + 10) as i128,
                        };
                        match val.checked_mul(16).and_then(|v| v.checked_add(d)) {
                            Some(nv) => val = nv,
                            None => overflow = true,
                        }
                    }
                    pos += 1;
                    col += 1;
                }
                if !has_digit {
                    return Err(Diagnostic::error(
                        "E0002",
                        "expected hex digits after '0x'",
                        mk_span(start_line, start_col, pos - start_pos),
                    ));
                }
                if overflow {
                    return Err(Diagnostic::error(
                        "E0003",
                        format!("integer literal overflow: 0x{}", &source[hex_start..pos]),
                        mk_span(start_line, start_col, pos - start_pos),
                    ));
                }
                tokens.push(Token {
                    kind: TokenKind::Int(val),
                    span: mk_span(start_line, start_col, pos - start_pos),
                });
            } else {
                let mut val: i128 = 0;
                let mut overflow = false;
                while pos < len && (bytes[pos].is_ascii_digit() || bytes[pos] == b'_') {
                    let db = bytes[pos];
                    if db != b'_' {
                        let d = (db - b'0') as i128;
                        match val.checked_mul(10).and_then(|v| v.checked_add(d)) {
                            Some(nv) => val = nv,
                            None => overflow = true,
                        }
                    }
                    pos += 1;
                    col += 1;
                }
                // Float literal: only when followed by `.` and an ASCII digit (never break `0..n` or `x.len()`).
                if bytes.get(pos) == Some(&b'.')
                    && bytes.get(pos + 1).is_some_and(|c| c.is_ascii_digit())
                {
                    pos += 1;
                    col += 1;
                    while pos < len && (bytes[pos].is_ascii_digit() || bytes[pos] == b'_') {
                        pos += 1;
                        col += 1;
                    }
                    let slice = &source[start_pos..pos];
                    let raw = if slice.contains('_') {
                        slice.replace('_', "")
                    } else {
                        slice.to_string()
                    };
                    tokens.push(Token {
                        kind: TokenKind::Float(raw),
                        span: mk_span(start_line, start_col, pos - start_pos),
                    });
                } else if overflow {
                    return Err(Diagnostic::error(
                        "E0003",
                        format!("integer literal overflow: {}", &source[start_pos..pos]),
                        mk_span(start_line, start_col, pos - start_pos),
                    ));
                } else {
                    tokens.push(Token {
                        kind: TokenKind::Int(val),
                        span: mk_span(start_line, start_col, pos - start_pos),
                    });
                }
            }
            continue;
        }

        // Identifiers & keywords (zero-alloc keyword match on `&str` slice)
        if b.is_ascii_alphabetic() || b == b'_' {
            let start_pos = pos;
            pos += 1;
            col += 1;
            while pos < len && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_') {
                pos += 1;
                col += 1;
            }
            let word = &source[start_pos..pos];
            let kind = match word {
                "fn" => TokenKind::Fn,
                "pub" => TokenKind::Pub,
                "const" => TokenKind::Const,
                "spec" => TokenKind::Spec,
                "struct" => TokenKind::Struct,
                "enum" => TokenKind::Enum,
                "match" => TokenKind::Match,
                "for" => TokenKind::For,
                "in" => TokenKind::In,
                "forall" => TokenKind::Forall,
                "exists" => TokenKind::Exists,
                "import" => TokenKind::Import,
                "let" => TokenKind::Let,
                "mut" => TokenKind::Mut,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "while" => TokenKind::While,
                "break" => TokenKind::Break,
                "continue" => TokenKind::Continue,
                "return" => TokenKind::Return,
                "requires" => TokenKind::Requires,
                "ensures" => TokenKind::Ensures,
                "invariant" => TokenKind::Invariant,
                "decreases" => TokenKind::Decreases,
                "assert" => TokenKind::Assert,
                "assume" => TokenKind::Assume,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                "result" => TokenKind::ResultKw,
                "print" => TokenKind::Print,
                "println" => TokenKind::Println,
                "as" => TokenKind::As,
                _ => TokenKind::Ident(word.to_string()),
            };
            tokens.push(Token {
                kind,
                span: mk_span(start_line, start_col, pos - start_pos),
            });
            continue;
        }

        // 3-char operator
        if b == b'=' && bytes.get(pos + 1) == Some(&b'=') && bytes.get(pos + 2) == Some(&b'>') {
            tokens.push(Token {
                kind: TokenKind::Implies,
                span: mk_span(start_line, start_col, 3),
            });
            pos += 3;
            col += 3;
            continue;
        }

        // 2-char operators
        let two = match (b, bytes.get(pos + 1).copied()) {
            (b'=', Some(b'>')) => Some(TokenKind::FatArrow),
            (b':', Some(b':')) => Some(TokenKind::ColonColon),
            (b'.', Some(b'.')) => Some(TokenKind::DotDot),
            (b'=', Some(b'=')) => Some(TokenKind::EqEq),
            (b'!', Some(b'=')) => Some(TokenKind::BangEq),
            (b'<', Some(b'=')) => Some(TokenKind::LtEq),
            (b'>', Some(b'=')) => Some(TokenKind::GtEq),
            (b'<', Some(b'<')) => Some(TokenKind::Shl),
            (b'>', Some(b'>')) => Some(TokenKind::Shr),
            (b'&', Some(b'&')) => Some(TokenKind::AndAnd),
            (b'|', Some(b'|')) => Some(TokenKind::OrOr),
            (b'-', Some(b'>')) => Some(TokenKind::Arrow),
            _ => None,
        };
        if let Some(kind) = two {
            tokens.push(Token {
                kind,
                span: mk_span(start_line, start_col, 2),
            });
            pos += 2;
            col += 2;
            continue;
        }

        // 1-char tokens
        let one = match b {
            b'+' => Some(TokenKind::Plus),
            b'-' => Some(TokenKind::Minus),
            b'*' => Some(TokenKind::Star),
            b'/' => Some(TokenKind::Slash),
            b'%' => Some(TokenKind::Percent),
            b'<' => Some(TokenKind::Lt),
            b'>' => Some(TokenKind::Gt),
            b'=' => Some(TokenKind::Eq),
            b'!' => Some(TokenKind::Bang),
            b'&' => Some(TokenKind::Amp),
            b'|' => Some(TokenKind::Pipe),
            b'^' => Some(TokenKind::Caret),
            b'#' => Some(TokenKind::Hash),
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'{' => Some(TokenKind::LBrace),
            b'}' => Some(TokenKind::RBrace),
            b'[' => Some(TokenKind::LBracket),
            b']' => Some(TokenKind::RBracket),
            b',' => Some(TokenKind::Comma),
            b':' => Some(TokenKind::Colon),
            b';' => Some(TokenKind::Semi),
            b'.' => Some(TokenKind::Dot),
            b'?' => Some(TokenKind::Question),
            _ => None,
        };
        if let Some(kind) = one {
            tokens.push(Token {
                kind,
                span: mk_span(start_line, start_col, 1),
            });
            pos += 1;
            col += 1;
            continue;
        }

        return Err(Diagnostic::error(
            "E0004",
            format!("unexpected character '{}'", b as char),
            mk_span(start_line, start_col, 1),
        ));
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: mk_span(line, col, 1),
    });
    Ok(tokens)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lex_contracts_and_ops() {
        let src = r#"
            // line comment
            /* block
               comment */
            import "math.fg";
            #[total]
            pub fn f(x: u8) -> u8
                requires { x < 255 ==> x != 0xff }
            { println("ok\n"); (x << 1) | (x >> 1) ^ (x & 3) }
        "#;
        let toks = tokenize(src).unwrap();
        assert!(toks.iter().any(|t| t.kind == TokenKind::Implies));
        assert!(toks.iter().any(|t| t.kind == TokenKind::Import));
        assert!(toks.iter().any(|t| t.kind == TokenKind::Shl));
        assert!(toks.iter().any(|t| t.kind == TokenKind::Shr));
        assert!(toks.iter().any(|t| t.kind == TokenKind::Pipe));
        assert!(toks.iter().any(|t| t.kind == TokenKind::Caret));
        assert!(toks.iter().any(|t| t.kind == TokenKind::Str("ok\n".into())));
    }

    #[test]
    fn lex_error_span() {
        let err = tokenize("let x = @;").unwrap_err();
        assert_eq!(err.code, "E0004");
        assert_eq!(err.span.line, 1);
        assert_eq!(err.span.col, 9);
    }
}
