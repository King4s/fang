use crate::ast::{Diagnostic, ExprKind, Stmt};
use crate::lexer::TokenKind;
use crate::parser::Parser;

impl Parser {
    pub(crate) fn parse_let(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(TokenKind::Let, "'let'")?;
        let mutable = self.eat(&TokenKind::Mut);
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(TokenKind::Eq, "'='")?;
        let value = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::Semi, "';'")?;
        Ok(Stmt::Let {
            name,
            mutable,
            ty,
            value,
            span: start.span,
        })
    }

    pub(crate) fn parse_assign(&mut self) -> Result<Stmt, Diagnostic> {
        let (name, span) = self.expect_ident("variable name")?;
        self.expect(TokenKind::Eq, "'='")?;
        let value = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::Semi, "';'")?;
        Ok(Stmt::Assign { name, value, span })
    }

    pub(crate) fn parse_for(&mut self) -> Result<Stmt, Diagnostic> {
        let start_tok = self.expect(TokenKind::For, "'for'")?;
        let (var, var_span) = self.expect_ident("loop variable name")?;
        self.expect(TokenKind::In, "'in'")?;
        let first = self.parse_add()?;
        let is_range = self.eat(&TokenKind::DotDot);
        let (start, end, elem_seq) = if is_range {
            let end = self.parse_expr_with_struct(false)?;
            (first, end, None)
        } else {
            let zero = crate::ast::Expr {
                id: self.fresh_id(),
                kind: ExprKind::IntLit(0),
                span: first.span,
            };
            let len_base = first.clone();
            let mut seq_expr = first;
            seq_expr.id = self.fresh_id();
            let len = crate::ast::Expr {
                id: self.fresh_id(),
                kind: ExprKind::Len(Box::new(len_base)),
                span: seq_expr.span,
            };
            (zero, len, Some(seq_expr))
        };
        let mut invariants = Vec::new();
        while *self.peek_kind() == TokenKind::Invariant {
            self.advance();
            self.expect(TokenKind::LBrace, "'{'")?;
            invariants.push(self.parse_expr_with_struct(true)?);
            self.expect(TokenKind::RBrace, "'}'")?;
        }
        let mut body = self.parse_block()?;
        let loop_var = if let Some(seq_expr) = elem_seq {
            let idx_var = format!("__for_idx_{}", self.fresh_id());
            let bind_stmt = Stmt::Let {
                name: var,
                mutable: false,
                ty: None,
                value: crate::ast::Expr {
                    id: self.fresh_id(),
                    kind: ExprKind::Index {
                        base: Box::new(seq_expr),
                        index: Box::new(crate::ast::Expr {
                            id: self.fresh_id(),
                            kind: ExprKind::Var(idx_var.clone()),
                            span: var_span,
                        }),
                    },
                    span: var_span,
                },
                span: var_span,
            };
            body.stmts.insert(0, bind_stmt);
            idx_var
        } else {
            var
        };
        Ok(Stmt::For {
            var: loop_var,
            start,
            end,
            invariants,
            body,
            span: start_tok.span,
        })
    }

    pub(crate) fn parse_while(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(TokenKind::While, "'while'")?;
        let cond = self.parse_expr_with_struct(false)?;
        let mut invariants = Vec::new();
        let mut decreases = None;
        loop {
            match self.peek_kind() {
                TokenKind::Invariant => {
                    self.advance();
                    self.expect(TokenKind::LBrace, "'{'")?;
                    invariants.push(self.parse_expr_with_struct(true)?);
                    self.expect(TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Decreases => {
                    self.advance();
                    if decreases.is_some() {
                        return Err(Diagnostic::error(
                            "E0109",
                            "duplicate 'decreases' clause on while loop",
                            self.peek().span,
                        ));
                    }
                    self.expect(TokenKind::LBrace, "'{'")?;
                    decreases = Some(self.parse_expr_with_struct(true)?);
                    self.expect(TokenKind::RBrace, "'}'")?;
                }
                _ => break,
            }
        }
        let body = self.parse_block()?;
        Ok(Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            span: start.span,
        })
    }

    pub(crate) fn parse_assert(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(TokenKind::Assert, "'assert'")?;
        if matches!(self.peek_kind(), TokenKind::Bang | TokenKind::LParen) {
            self.eat(&TokenKind::Bang);
            self.expect(TokenKind::LParen, "'('")?;
            let expr = self.parse_expr_with_struct(true)?;
            self.expect(TokenKind::RParen, "')'")?;
            self.expect(TokenKind::Semi, "';'")?;
            let call = crate::ast::Expr {
                id: self.fresh_id(),
                kind: ExprKind::Call {
                    callee: "test_assert".into(),
                    args: vec![expr],
                },
                span: start.span,
            };
            return Ok(Stmt::Expr(call));
        }
        self.expect(TokenKind::LBrace, "'{'")?;
        let expr = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::RBrace, "'}'")?;
        self.eat(&TokenKind::Semi);
        Ok(Stmt::Assert {
            expr,
            span: start.span,
        })
    }

    pub(crate) fn parse_assume(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(TokenKind::Assume, "'assume'")?;
        self.expect(TokenKind::LBrace, "'{'")?;
        let expr = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::RBrace, "'}'")?;
        self.eat(&TokenKind::Semi);
        Ok(Stmt::Assume {
            expr,
            span: start.span,
        })
    }

    pub(crate) fn parse_return(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(TokenKind::Return, "'return'")?;
        let value = if *self.peek_kind() == TokenKind::Semi {
            None
        } else {
            Some(self.parse_expr_with_struct(true)?)
        };
        self.expect(TokenKind::Semi, "';'")?;
        Ok(Stmt::Return {
            value,
            span: start.span,
        })
    }

    pub(crate) fn parse_print(&mut self) -> Result<Stmt, Diagnostic> {
        let tok = self.advance();
        let newline = tok.kind == TokenKind::Println;
        self.expect(TokenKind::LParen, "'('")?;
        let expr = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::RParen, "')'")?;
        self.expect(TokenKind::Semi, "';'")?;
        Ok(Stmt::Print {
            expr,
            newline,
            span: tok.span,
        })
    }
}
