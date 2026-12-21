use crate::ast::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Literals & identifiers
    Int(i128),
    Float(String),
    Str(String),
    Ident(String),

    // Keywords
    Fn,
    Pub,
    Spec,
    Struct,
    Enum,
    Match,
    For,
    In,
    Forall,
    Import,
    Let,
    Mut,
    If,
    Else,
    While,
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
    let chars: Vec<char> = source.chars().collect();
    let mut pos = 0;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::with_capacity((source.len() / 4).max(16));

    let peek = |p: usize| chars.get(p).copied();
    let mk_span = |l: usize, c: usize, len: usize| Span::with_file(file_id, l, c, len);

    while pos < chars.len() {
        let ch = chars[pos];

        // Whitespace
        if ch.is_whitespace() {
            if ch == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            pos += 1;
            continue;
        }

        // Line comment //
        if ch == '/' && peek(pos + 1) == Some('/') {
            while pos < chars.len() && chars[pos] != '\n' {
                pos += 1;
                col += 1;
            }
            continue;
        }

        // Block comment /* ... */
        if ch == '/' && peek(pos + 1) == Some('*') {
            let start_line = line;
            let start_col = col;
            pos += 2;
            col += 2;
            let mut closed = false;
            while pos < chars.len() {
                if chars[pos] == '*' && peek(pos + 1) == Some('/') {
                    pos += 2;
                    col += 2;
                    closed = true;
                    break;
                }
                if chars[pos] == '\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
                pos += 1;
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

        // String literal "..."
        if ch == '"' {
            pos += 1;
            col += 1;
            let mut buf = String::new();
            let mut closed = false;
            while pos < chars.len() {
                let c = chars[pos];
                if c == '"' {
                    pos += 1;
                    col += 1;
                    closed = true;
                    break;
                }
                if c == '\n' {
                    return Err(Diagnostic::error(
                        "E0005",
                        "unterminated string literal",
                        mk_span(start_line, start_col, buf.len() + 1),
                    ));
                }
                if c == '\\' {
                    pos += 1;
                    col += 1;
                    let esc = chars.get(pos).copied().ok_or_else(|| {
                        Diagnostic::error(
                            "E0005",
                            "unterminated escape sequence in string literal",
                            mk_span(start_line, start_col, buf.len() + 1),
                        )
                    })?;
                    let decoded = match esc {
                        '"' => '"',
                        '\\' => '\\',
                        'n' => '\n',
                        't' => '\t',
                        'r' => '\r',
                        other => {
                            return Err(Diagnostic::error(
                                "E0006",
                                format!("unknown escape sequence '\\{}'", other),
                                mk_span(line, col.saturating_sub(1), 2),
                            ));
                        }
                    };
                    buf.push(decoded);
                    pos += 1;
                    col += 1;
                } else {
                    buf.push(c);
                    pos += 1;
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
            let len = buf.len() + 2;
            tokens.push(Token {
                kind: TokenKind::Str(buf),
                span: mk_span(start_line, start_col, len),
            });
            continue;
        }

        // Integer literal (decimal or 0x hex, supports `_`)
        if ch.is_ascii_digit() {
            let start_pos = pos;
            if ch == '0' && matches!(peek(pos + 1), Some('x') | Some('X')) {
                pos += 2;
                col += 2;
                let hex_start = pos;
                while pos < chars.len() && (chars[pos].is_ascii_hexdigit() || chars[pos] == '_') {
                    pos += 1;
                    col += 1;
                }
                let raw: String = chars[hex_start..pos].iter().filter(|&&c| c != '_').collect();
                if raw.is_empty() {
                    return Err(Diagnostic::error(
                        "E0002",
                        "expected hex digits after '0x'",
                        mk_span(start_line, start_col, pos - start_pos),
                    ));
                }
                let val = i128::from_str_radix(&raw, 16).map_err(|_| {
                    Diagnostic::error(
                        "E0003",
                        format!("integer literal overflow: 0x{}", raw),
                        mk_span(start_line, start_col, pos - start_pos),
                    )
                })?;
                tokens.push(Token {
                    kind: TokenKind::Int(val),
                    span: mk_span(start_line, start_col, pos - start_pos),
                });
            } else {
                while pos < chars.len() && (chars[pos].is_ascii_digit() || chars[pos] == '_') {
                    pos += 1;
                    col += 1;
                }
                // Float literal: only when followed by `.` and an ASCII digit (never break `0..n` or `x.len()`).
                if peek(pos) == Some('.') && peek(pos + 1).is_some_and(|c| c.is_ascii_digit()) {
                    pos += 1;
                    col += 1;
                    while pos < chars.len() && (chars[pos].is_ascii_digit() || chars[pos] == '_') {
                        pos += 1;
                        col += 1;
                    }
                    let raw: String = chars[start_pos..pos].iter().filter(|&&c| c != '_').collect();
                    tokens.push(Token {
                        kind: TokenKind::Float(raw),
                        span: mk_span(start_line, start_col, pos - start_pos),
                    });
                } else {
                    let raw: String = chars[start_pos..pos].iter().filter(|&&c| c != '_').collect();
                    let val = raw.parse::<i128>().map_err(|_| {
                        Diagnostic::error(
                            "E0003",
                            format!("integer literal overflow: {}", raw),
                            mk_span(start_line, start_col, pos - start_pos),
                        )
                    })?;
                    tokens.push(Token {
                        kind: TokenKind::Int(val),
                        span: mk_span(start_line, start_col, pos - start_pos),
                    });
                }
            }
            continue;
        }

        // Identifiers & keywords
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start_pos = pos;
            while pos < chars.len() && (chars[pos].is_ascii_alphanumeric() || chars[pos] == '_') {
                pos += 1;
                col += 1;
            }
            let word: String = chars[start_pos..pos].iter().collect();
            let kind = match word.as_str() {
                "fn" => TokenKind::Fn,
                "pub" => TokenKind::Pub,
                "spec" => TokenKind::Spec,
                "struct" => TokenKind::Struct,
                "enum" => TokenKind::Enum,
                "match" => TokenKind::Match,
                "for" => TokenKind::For,
                "in" => TokenKind::In,
                "forall" => TokenKind::Forall,
                "import" => TokenKind::Import,
                "let" => TokenKind::Let,
                "mut" => TokenKind::Mut,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "while" => TokenKind::While,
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
                _ => TokenKind::Ident(word),
            };
            tokens.push(Token {
                kind,
                span: mk_span(start_line, start_col, pos - start_pos),
            });
            continue;
        }

        // 3-char operator
        if ch == '=' && peek(pos + 1) == Some('=') && peek(pos + 2) == Some('>') {
            tokens.push(Token {
                kind: TokenKind::Implies,
                span: mk_span(start_line, start_col, 3),
            });
            pos += 3;
            col += 3;
            continue;
        }

        // 2-char operators
        let two = match (ch, peek(pos + 1)) {
            ('=', Some('>')) => Some(TokenKind::FatArrow),
            (':', Some(':')) => Some(TokenKind::ColonColon),
            ('.', Some('.')) => Some(TokenKind::DotDot),
            ('=', Some('=')) => Some(TokenKind::EqEq),
            ('!', Some('=')) => Some(TokenKind::BangEq),
            ('<', Some('=')) => Some(TokenKind::LtEq),
            ('>', Some('=')) => Some(TokenKind::GtEq),
            ('<', Some('<')) => Some(TokenKind::Shl),
            ('>', Some('>')) => Some(TokenKind::Shr),
            ('&', Some('&')) => Some(TokenKind::AndAnd),
            ('|', Some('|')) => Some(TokenKind::OrOr),
            ('-', Some('>')) => Some(TokenKind::Arrow),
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
        let one = match ch {
            '+' => Some(TokenKind::Plus),
            '-' => Some(TokenKind::Minus),
            '*' => Some(TokenKind::Star),
            '/' => Some(TokenKind::Slash),
            '%' => Some(TokenKind::Percent),
            '<' => Some(TokenKind::Lt),
            '>' => Some(TokenKind::Gt),
            '=' => Some(TokenKind::Eq),
            '!' => Some(TokenKind::Bang),
            '&' => Some(TokenKind::Amp),
            '|' => Some(TokenKind::Pipe),
            '^' => Some(TokenKind::Caret),
            '#' => Some(TokenKind::Hash),
            '(' => Some(TokenKind::LParen),
            ')' => Some(TokenKind::RParen),
            '{' => Some(TokenKind::LBrace),
            '}' => Some(TokenKind::RBrace),
            '[' => Some(TokenKind::LBracket),
            ']' => Some(TokenKind::RBracket),
            ',' => Some(TokenKind::Comma),
            ':' => Some(TokenKind::Colon),
            ';' => Some(TokenKind::Semi),
            '.' => Some(TokenKind::Dot),
            '?' => Some(TokenKind::Question),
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
            format!("unexpected character '{}'", ch),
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
