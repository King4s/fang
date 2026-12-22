use crate::ast::{BinOp, Block, Diagnostic, Expr, ExprKind, MatchArm, MatchPattern, Span, Type, UnOp};
use crate::lexer::TokenKind;
use crate::parser::Parser;

impl Parser {
    pub(crate) fn parse_expr_with_struct(&mut self, allow: bool) -> Result<Expr, Diagnostic> {
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = allow;
        let res = self.parse_implies();
        self.allow_struct_lit = prev;
        res
    }

    fn mk_expr(&mut self, kind: ExprKind, span: Span) -> Expr {
        Expr {
            id: self.fresh_id(),
            kind,
            span,
        }
    }

    // Right-associative `==>`
    fn parse_implies(&mut self) -> Result<Expr, Diagnostic> {
        let lhs = self.parse_or()?;
        if self.eat(&TokenKind::Implies) {
            let rhs = self.parse_implies()?;
            let span = lhs.span;
            Ok(self.mk_expr(
                ExprKind::Binary(BinOp::Implies, Box::new(lhs), Box::new(rhs)),
                span,
            ))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_and()?;
        while self.eat(&TokenKind::OrOr) {
            let rhs = self.parse_and()?;
            let span = lhs.span;
            lhs = self.mk_expr(
                ExprKind::Binary(BinOp::Or, Box::new(lhs), Box::new(rhs)),
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_cmp()?;
        while self.eat(&TokenKind::AndAnd) {
            let rhs = self.parse_cmp()?;
            let span = lhs.span;
            lhs = self.mk_expr(
                ExprKind::Binary(BinOp::And, Box::new(lhs), Box::new(rhs)),
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, Diagnostic> {
        let lhs = self.parse_bitor()?;
        let op = match self.peek_kind() {
            TokenKind::EqEq => Some(BinOp::Eq),
            TokenKind::BangEq => Some(BinOp::Ne),
            TokenKind::Lt => Some(BinOp::Lt),
            TokenKind::LtEq => Some(BinOp::Le),
            TokenKind::Gt => Some(BinOp::Gt),
            TokenKind::GtEq => Some(BinOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            self.advance();
            let rhs = self.parse_bitor()?;
            let span = lhs.span;
            Ok(self.mk_expr(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span))
        } else {
            Ok(lhs)
        }
    }

    fn parse_bitor(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_bitxor()?;
        while self.eat(&TokenKind::Pipe) {
            let rhs = self.parse_bitxor()?;
            let span = lhs.span;
            lhs = self.mk_expr(
                ExprKind::Binary(BinOp::BitOr, Box::new(lhs), Box::new(rhs)),
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_bitand()?;
        while self.eat(&TokenKind::Caret) {
            let rhs = self.parse_bitand()?;
            let span = lhs.span;
            lhs = self.mk_expr(
                ExprKind::Binary(BinOp::BitXor, Box::new(lhs), Box::new(rhs)),
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_shift()?;
        while self.eat(&TokenKind::Amp) {
            let rhs = self.parse_shift()?;
            let span = lhs.span;
            lhs = self.mk_expr(
                ExprKind::Binary(BinOp::BitAnd, Box::new(lhs), Box::new(rhs)),
                span,
            );
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Shl => Some(BinOp::Shl),
                TokenKind::Shr => Some(BinOp::Shr),
                _ => None,
            };
            if let Some(op) = op {
                self.advance();
                let rhs = self.parse_add()?;
                let span = lhs.span;
                lhs = self.mk_expr(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    pub(crate) fn parse_add(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Plus => Some(BinOp::Add),
                TokenKind::Minus => Some(BinOp::Sub),
                _ => None,
            };
            if let Some(op) = op {
                self.advance();
                let rhs = self.parse_mul()?;
                let span = lhs.span;
                lhs = self.mk_expr(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_cast()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Star => Some(BinOp::Mul),
                TokenKind::Slash => Some(BinOp::Div),
                TokenKind::Percent => Some(BinOp::Mod),
                _ => None,
            };
            if let Some(op) = op {
                self.advance();
                let rhs = self.parse_cast()?;
                let span = lhs.span;
                lhs = self.mk_expr(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<Expr, Diagnostic> {
        let mut expr = self.parse_unary()?;
        while self.eat(&TokenKind::As) {
            let ty = self.parse_type()?;
            let span = expr.span;
            expr = self.mk_expr(
                ExprKind::Cast {
                    expr: Box::new(expr),
                    ty,
                },
                span,
            );
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, Diagnostic> {
        match self.peek_kind() {
            TokenKind::Minus => {
                let tok = self.advance();
                let inner = self.parse_unary()?;
                Ok(self.mk_expr(ExprKind::Unary(UnOp::Neg, Box::new(inner)), tok.span))
            }
            TokenKind::Bang => {
                let tok = self.advance();
                let inner = self.parse_unary()?;
                Ok(self.mk_expr(ExprKind::Unary(UnOp::Not, Box::new(inner)), tok.span))
            }
            TokenKind::Amp => {
                let tok = self.advance();
                let mutable = self.eat(&TokenKind::Mut);
                let inner = self.parse_unary()?;
                Ok(self.mk_expr(
                    ExprKind::Ref {
                        mutable,
                        expr: Box::new(inner),
                    },
                    tok.span,
                ))
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, Diagnostic> {
        let mut expr = self.parse_primary()?;
        loop {
            match self.peek_kind() {
                TokenKind::LBracket => {
                    self.advance();
                    let index = self.parse_expr_with_struct(true)?;
                    self.expect(TokenKind::RBracket, "']'")?;
                    let span = expr.span;
                    expr = self.mk_expr(
                        ExprKind::Index {
                            base: Box::new(expr),
                            index: Box::new(index),
                        },
                        span,
                    );
                }
                TokenKind::Dot => {
                    self.advance();
                    let (field, fspan) = self.expect_ident("field or method name")?;
                    if self.eat(&TokenKind::LParen) {
                        if field == "len" && *self.peek_kind() == TokenKind::RParen {
                            self.advance();
                            let span = expr.span;
                            expr = self.mk_expr(ExprKind::Len(Box::new(expr)), span);
                        } else {
                            let mut args = Vec::new();
                            while *self.peek_kind() != TokenKind::RParen
                                && *self.peek_kind() != TokenKind::Eof
                            {
                                args.push(self.parse_expr_with_struct(true)?);
                                if !self.eat(&TokenKind::Comma) {
                                    break;
                                }
                            }
                            self.expect(TokenKind::RParen, "')'")?;
                            let span = expr.span;
                            expr = self.mk_expr(
                                ExprKind::MethodCall {
                                    receiver: Box::new(expr),
                                    method: field,
                                    args,
                                },
                                span,
                            );
                        }
                    } else {
                        expr = self.mk_expr(
                            ExprKind::FieldAccess {
                                base: Box::new(expr),
                                field,
                            },
                            fspan,
                        );
                    }
                }
                TokenKind::Question => {
                    self.advance();
                    let span = expr.span;
                    expr = self.mk_expr(ExprKind::Try(Box::new(expr)), span);
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(v) => {
                self.advance();
                Ok(self.mk_expr(ExprKind::IntLit(v), tok.span))
            }
            TokenKind::Float(s) => {
                self.advance();
                Ok(self.mk_expr(ExprKind::FloatLit(s), tok.span))
            }
            TokenKind::Str(s) => {
                self.advance();
                Ok(self.mk_expr(ExprKind::StrLit(s), tok.span))
            }
            TokenKind::ByteStr(bytes) => {
                self.advance();
                Ok(self.mk_expr(ExprKind::ByteStr(bytes), tok.span))
            }
            TokenKind::True => {
                self.advance();
                Ok(self.mk_expr(ExprKind::BoolLit(true), tok.span))
            }
            TokenKind::False => {
                self.advance();
                Ok(self.mk_expr(ExprKind::BoolLit(false), tok.span))
            }
            TokenKind::ResultKw => {
                self.advance();
                Ok(self.mk_expr(ExprKind::Result, tok.span))
            }
            TokenKind::Forall => {
                self.advance();
                let (var, _) = self.expect_ident("quantifier variable")?;
                self.expect(TokenKind::In, "'in'")?;
                let lo = self.parse_add()?;
                self.expect(TokenKind::DotDot, "'..'")?;
                let hi = self.parse_expr_with_struct(false)?;
                self.expect(TokenKind::LBrace, "'{'")?;
                let body = self.parse_expr_with_struct(true)?;
                self.expect(TokenKind::RBrace, "'}'")?;
                Ok(self.mk_expr(
                    ExprKind::Forall {
                        var,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(body),
                    },
                    tok.span,
                ))
            }
            TokenKind::Match => {
                self.advance();
                let scrutinee = self.parse_expr_with_struct(false)?;
                self.expect(TokenKind::LBrace, "'{'")?;
                let mut arms = Vec::new();
                while *self.peek_kind() != TokenKind::RBrace
                    && *self.peek_kind() != TokenKind::Eof
                {
                    let arm_span = self.peek().span;
                    let pattern = match self.peek_kind().clone() {
                        TokenKind::Ident(name) if name == "_" => {
                            self.advance();
                            MatchPattern::Wildcard
                        }
                        TokenKind::Ident(enum_name) => {
                            self.advance();
                            self.expect(TokenKind::ColonColon, "'::'")?;
                            let (variant, _) = self.expect_ident("variant name")?;
                            let binding = if self.eat(&TokenKind::LParen) {
                                let (b, _) = self.expect_ident("binding name")?;
                                self.expect(TokenKind::RParen, "')'")?;
                                Some(b)
                            } else {
                                None
                            };
                            MatchPattern::Variant {
                                enum_name,
                                variant,
                                binding,
                            }
                        }
                        other => {
                            return Err(Diagnostic::error(
                                "E0114",
                                format!("expected match pattern, found {:?}", other),
                                arm_span,
                            ));
                        }
                    };
                    self.expect(TokenKind::FatArrow, "'=>'")?;
                    let body = if *self.peek_kind() == TokenKind::LBrace {
                        let blk = self.parse_block()?;
                        let bspan = blk.span;
                        let cond = self.mk_expr(ExprKind::BoolLit(true), bspan);
                        self.mk_expr(
                            ExprKind::If {
                                cond: Box::new(cond),
                                then_branch: blk,
                                else_branch: None,
                            },
                            bspan,
                        )
                    } else {
                        self.parse_expr_with_struct(true)?
                    };
                    arms.push(MatchArm {
                        pattern,
                        body,
                        span: arm_span,
                    });
                    self.eat(&TokenKind::Comma);
                }
                self.expect(TokenKind::RBrace, "'}'")?;
                Ok(self.mk_expr(
                    ExprKind::Match {
                        scrutinee: Box::new(scrutinee),
                        arms,
                    },
                    tok.span,
                ))
            }
            TokenKind::If => {
                self.advance();
                let cond = self.parse_expr_with_struct(false)?;
                let then_branch = self.parse_block()?;
                let else_branch = if self.eat(&TokenKind::Else) {
                    if *self.peek_kind() == TokenKind::If {
                        let nested = self.parse_primary()?;
                        let span = nested.span;
                        Some(Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(nested)),
                            span,
                        })
                    } else {
                        Some(self.parse_block()?)
                    }
                } else {
                    None
                };
                Ok(self.mk_expr(
                    ExprKind::If {
                        cond: Box::new(cond),
                        then_branch,
                        else_branch,
                    },
                    tok.span,
                ))
            }
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_expr_with_struct(true)?;
                self.expect(TokenKind::RParen, "')'")?;
                Ok(inner)
            }
            TokenKind::LBracket => {
                self.advance();
                let mut elems = Vec::new();
                if *self.peek_kind() != TokenKind::RBracket
                    && *self.peek_kind() != TokenKind::Eof
                {
                    let first = self.parse_expr_with_struct(true)?;
                    if self.eat(&TokenKind::Semi) {
                        let len_tok = self.advance();
                        let count = match len_tok.kind {
                            TokenKind::Int(n) if (0..=4096).contains(&n) => n as usize,
                            other => {
                                return Err(Diagnostic::error(
                                    "E0115",
                                    format!("expected array repeat length (0..=4096), found {:?}", other),
                                    len_tok.span,
                                ));
                            }
                        };
                        self.expect(TokenKind::RBracket, "']'")?;
                        elems.reserve(count);
                        for _ in 0..count {
                            elems.push(self.mk_expr(first.kind.clone(), first.span));
                        }
                        return Ok(self.mk_expr(ExprKind::ArrayLit(elems), tok.span));
                    }
                    elems.push(first);
                    while self.eat(&TokenKind::Comma)
                        && *self.peek_kind() != TokenKind::RBracket
                        && *self.peek_kind() != TokenKind::Eof
                    {
                        elems.push(self.parse_expr_with_struct(true)?);
                    }
                }
                self.expect(TokenKind::RBracket, "']'")?;
                Ok(self.mk_expr(ExprKind::ArrayLit(elems), tok.span))
            }
            TokenKind::Ident(name) => {
                self.advance();
                if self.eat(&TokenKind::ColonColon) {
                    let mut type_args = Vec::new();
                    if self.eat(&TokenKind::Lt) {
                        while *self.peek_kind() != TokenKind::Gt
                            && *self.peek_kind() != TokenKind::Eof
                        {
                            type_args.push(self.parse_type()?);
                            if !self.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                        self.expect(TokenKind::Gt, "'>'")?;
                        self.expect(TokenKind::ColonColon, "'::'")?;
                    }
                    let (variant, _) = self.expect_ident("variant name")?;
                    let payload = if self.eat(&TokenKind::LParen) {
                        let e = self.parse_expr_with_struct(true)?;
                        self.expect(TokenKind::RParen, "')'")?;
                        Some(Box::new(e))
                    } else {
                        None
                    };
                    Ok(self.mk_expr(
                        ExprKind::EnumLit {
                            enum_name: name,
                            type_args,
                            variant,
                            payload,
                        },
                        tok.span,
                    ))
                } else if (name == "assert_eq" || name == "test_assert")
                    && *self.peek_kind() == TokenKind::Bang
                    && *self.peek_at(1) == TokenKind::LParen
                {
                    self.advance(); // consume '!'
                    self.advance(); // consume '('
                    let mut args = Vec::new();
                    while *self.peek_kind() != TokenKind::RParen
                        && *self.peek_kind() != TokenKind::Eof
                    {
                        args.push(self.parse_expr_with_struct(true)?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen, "')'")?;
                    Ok(self.mk_expr(ExprKind::Call { callee: name, args }, tok.span))
                } else if self.eat(&TokenKind::LParen) {
                    let mut args = Vec::new();
                    while *self.peek_kind() != TokenKind::RParen
                        && *self.peek_kind() != TokenKind::Eof
                    {
                        args.push(self.parse_expr_with_struct(true)?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen, "')'")?;
                    Ok(self.mk_expr(ExprKind::Call { callee: name, args }, tok.span))
                } else if self.allow_struct_lit && self.eat(&TokenKind::LBrace) {
                    let mut fields = Vec::new();
                    while *self.peek_kind() != TokenKind::RBrace
                        && *self.peek_kind() != TokenKind::Eof
                    {
                        let (fname, _) = self.expect_ident("field name")?;
                        self.expect(TokenKind::Colon, "':'")?;
                        let val = self.parse_expr_with_struct(true)?;
                        fields.push((fname, val));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::RBrace, "'}'")?;
                    Ok(self.mk_expr(ExprKind::StructLit { name, fields }, tok.span))
                } else {
                    Ok(self.mk_expr(ExprKind::Var(name), tok.span))
                }
            }
            _ => Err(Diagnostic::error(
                "E0110",
                format!("unexpected token {:?} in expression", tok.kind),
                tok.span,
            )),
        }
    }

    pub(crate) fn parse_type(&mut self) -> Result<Type, Diagnostic> {
        match self.peek_kind().clone() {
            TokenKind::Amp => {
                self.advance();
                if self.eat(&TokenKind::Mut) {
                    self.expect(TokenKind::LBracket, "'['")?;
                    let inner = self.parse_type()?;
                    self.expect(TokenKind::RBracket, "']'")?;
                    Ok(Type::MutSlice(Box::new(inner)))
                } else if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "str") {
                    self.advance();
                    Ok(Type::Str)
                } else {
                    self.expect(TokenKind::LBracket, "'[' or 'str'")?;
                    let inner = self.parse_type()?;
                    self.expect(TokenKind::RBracket, "']'")?;
                    Ok(Type::Slice(Box::new(inner)))
                }
            }
            TokenKind::LBracket => {
                self.advance();
                let inner = self.parse_type()?;
                self.expect(TokenKind::Semi, "';'")?;
                let n = match self.advance().kind {
                    TokenKind::Int(v) if v >= 0 => v as usize,
                    other => {
                        return Err(Diagnostic::error(
                            "E0106",
                            format!("expected non-negative array length, found {:?}", other),
                            self.peek().span,
                        ));
                    }
                };
                self.expect(TokenKind::RBracket, "']'")?;
                Ok(Type::Array(Box::new(inner), n))
            }
            TokenKind::LParen => {
                self.advance();
                self.expect(TokenKind::RParen, "')'")?;
                Ok(Type::Unit)
            }
            TokenKind::Ident(name) => {
                self.advance();
                if self.eat(&TokenKind::Lt) {
                    let mut type_args = Vec::new();
                    while *self.peek_kind() != TokenKind::Gt && *self.peek_kind() != TokenKind::Eof {
                        type_args.push(self.parse_type()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::Gt, "'>'")?;
                    if name == "Vec" && type_args.len() == 1 {
                        Ok(Type::Vec(Box::new(type_args.remove(0))))
                    } else {
                        Ok(Type::Generic(name, type_args))
                    }
                } else {
                    Ok(Type::from_name(&name).unwrap_or(Type::Struct(name)))
                }
            }
            _ => Err(Diagnostic::error(
                "E0107",
                format!("expected type, found {:?}", self.peek_kind()),
                self.peek().span,
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::parser::parse_source;

    #[test]
    fn parse_struct_spec_and_while() {
        let src = r#"
            struct Pair { a: i64, b: i64 }
            spec fn larger(x: i64, y: i64) -> i64 { if x < y { y } else { x } }
            #[total]
            pub fn demo(buf: &mut [i64], n: usize) -> usize
                requires { n <= buf.len() }
                ensures { result <= n }
            {
                let mut i: usize = 0;
                while i < n
                    invariant { i <= n }
                    decreases { n - i }
                {
                    buf[i] = 0;
                    i = i + 1;
                }
                i
            }
        "#;
        let prog = parse_source(src).unwrap();
        assert_eq!(prog.structs.len(), 1);
        assert_eq!(prog.specs.len(), 1);
        assert_eq!(prog.functions.len(), 1);
        assert!(prog.functions[0].attrs.total);
    }

    #[test]
    fn parse_if_without_struct_lit_ambiguity() {
        let src = "fn f(a: i64) -> i64 { if a > 0 { a } else { 0 } }";
        let prog = parse_source(src).unwrap();
        assert_eq!(prog.functions.len(), 1);
    }
}
