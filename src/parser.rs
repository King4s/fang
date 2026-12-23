use crate::ast::{
    Block, ConstDef, Diagnostic, EnumDef, EnumVariant, ExprKind, FieldDef, FnAttrs, Function,
    Param, Program, Span, SpecFn, Stmt, StructDef, Type,
};
use crate::lexer::{tokenize_with_file, Token, TokenKind};

pub fn parse_source(source: &str) -> Result<Program, Diagnostic> {
    parse_source_with_file(source, 0)
}

pub fn parse_source_with_file(source: &str, file_id: usize) -> Result<Program, Diagnostic> {
    let tokens = tokenize_with_file(source, file_id)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        next_id: 1,
        allow_struct_lit: true,
    };
    parser.parse_program()
}

pub fn parse_source_with_ids(
    source: &str,
    file_id: usize,
    next_id: &mut usize,
) -> Result<Program, Diagnostic> {
    let tokens = tokenize_with_file(source, file_id)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        next_id: *next_id,
        allow_struct_lit: true,
    };
    let prog = parser.parse_program()?;
    *next_id = parser.next_id;
    Ok(prog)
}

pub(crate) struct Parser {
    pub(crate) tokens: Vec<Token>,
    pub(crate) pos: usize,
    pub(crate) next_id: usize,
    pub(crate) allow_struct_lit: bool,
}

impl Parser {
    pub(crate) fn fresh_id(&mut self) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    pub(crate) fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    pub(crate) fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    pub(crate) fn peek_at(&self, offset: usize) -> &TokenKind {
        self.tokens
            .get(self.pos + offset)
            .map(|t| &t.kind)
            .unwrap_or(&TokenKind::Eof)
    }

    pub(crate) fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub(crate) fn eat(&mut self, expected: &TokenKind) -> bool {
        if self.peek_kind() == expected {
            if self.pos + 1 < self.tokens.len() {
                self.pos += 1;
            }
            true
        } else {
            false
        }
    }

    pub(crate) fn expect(&mut self, expected: TokenKind, desc: &str) -> Result<Token, Diagnostic> {
        if *self.peek_kind() == expected {
            Ok(self.advance())
        } else {
            Err(Diagnostic::error(
                "E0101",
                format!("expected {}, found {:?}", desc, self.peek_kind()),
                self.peek().span,
            ))
        }
    }

    pub(crate) fn expect_ident(&mut self, desc: &str) -> Result<(String, Span), Diagnostic> {
        if matches!(self.peek_kind(), TokenKind::Ident(_)) {
            let idx = self.pos;
            let span = self.tokens[idx].span;
            let kind = std::mem::replace(&mut self.tokens[idx].kind, TokenKind::Eof);
            if self.pos + 1 < self.tokens.len() {
                self.pos += 1;
            }
            let TokenKind::Ident(name) = kind else {
                unreachable!();
            };
            Ok((name, span))
        } else {
            Err(Diagnostic::error(
                "E0102",
                format!("expected {}, found {:?}", desc, self.peek_kind()),
                self.peek().span,
            ))
        }
    }

    fn parse_program(&mut self) -> Result<Program, Diagnostic> {
        let mut imports = Vec::new();
        let mut consts = Vec::new();
        let mut structs = Vec::new();
        let mut enums = Vec::new();
        let mut specs = Vec::new();
        let mut functions = Vec::new();

        while *self.peek_kind() != TokenKind::Eof {
            if *self.peek_kind() == TokenKind::Import {
                let start = self.advance();
                let path = match self.advance().kind {
                    TokenKind::Str(s) => s,
                    other => {
                        return Err(Diagnostic::error(
                            "E0111",
                            format!("expected string path after 'import', found {:?}", other),
                            start.span,
                        ));
                    }
                };
                self.expect(TokenKind::Semi, "';'")?;
                imports.push((path, start.span));
                continue;
            }

            let attrs = self.parse_attrs()?;
            let is_pub = self.eat(&TokenKind::Pub);
            match self.peek_kind() {
                TokenKind::Const => {
                    if attrs != FnAttrs::default() {
                        return Err(Diagnostic::error(
                            "E0103",
                            "attributes are only supported on functions",
                            self.peek().span,
                        ));
                    }
                    consts.push(self.parse_const(is_pub)?);
                }
                TokenKind::Struct => {
                    if attrs != FnAttrs::default() {
                        return Err(Diagnostic::error(
                            "E0103",
                            "attributes are only supported on functions",
                            self.peek().span,
                        ));
                    }
                    structs.push(self.parse_struct(is_pub)?);
                }
                TokenKind::Enum => {
                    if attrs != FnAttrs::default() {
                        return Err(Diagnostic::error(
                            "E0103",
                            "attributes are only supported on functions",
                            self.peek().span,
                        ));
                    }
                    enums.push(self.parse_enum(is_pub)?);
                }
                TokenKind::Spec => {
                    if attrs != FnAttrs::default() {
                        return Err(Diagnostic::error(
                            "E0103",
                            "attributes are only supported on runtime functions",
                            self.peek().span,
                        ));
                    }
                    specs.push(self.parse_spec_fn(is_pub)?);
                }
                TokenKind::Fn => {
                    functions.push(self.parse_fn(is_pub, attrs)?);
                }
                _ => {
                    return Err(Diagnostic::error(
                        "E0104",
                        format!(
                            "expected 'import', 'struct', 'enum', 'spec', or 'fn', found {:?}",
                            self.peek_kind()
                        ),
                        self.peek().span,
                    ));
                }
            }
        }

        Ok(Program {
            imports,
            consts,
            structs,
            enums,
            specs,
            functions,
        })
    }

    fn parse_const(&mut self, is_pub: bool) -> Result<ConstDef, Diagnostic> {
        let start = self.expect(TokenKind::Const, "'const'")?;
        let (name, _) = self.expect_ident("constant name")?;
        self.expect(TokenKind::Colon, "':'")?;
        let ty = self.parse_type()?;
        self.expect(TokenKind::Eq, "'='")?;
        let value = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::Semi, "';'")?;
        Ok(ConstDef {
            is_pub,
            name,
            ty,
            value,
            span: start.span,
        })
    }

    fn parse_attrs(&mut self) -> Result<FnAttrs, Diagnostic> {
        let mut attrs = FnAttrs::default();
        while *self.peek_kind() == TokenKind::Hash {
            let hash_tok = self.advance();
            self.expect(TokenKind::LBracket, "'['")?;
            let (name, span) = self.expect_ident("attribute name")?;
            self.expect(TokenKind::RBracket, "']'")?;
            match name.as_str() {
                "total" => attrs.total = true,
                "trusted" => attrs.trusted = true,
                "unproved" => attrs.unproved = true,
                "test" => attrs.test = true,
                _ => {
                    return Err(Diagnostic::error(
                        "E0105",
                        format!("unknown attribute '#[{}]'", name),
                        Span::with_file(
                            hash_tok.span.file_id,
                            hash_tok.span.line,
                            hash_tok.span.col,
                            span.len + 3,
                        ),
                    ));
                }
            }
        }
        Ok(attrs)
    }

    fn parse_type_params(&mut self) -> Result<Vec<String>, Diagnostic> {
        let mut params = Vec::new();
        if self.eat(&TokenKind::Lt) {
            while *self.peek_kind() != TokenKind::Gt && *self.peek_kind() != TokenKind::Eof {
                let (name, _) = self.expect_ident("type parameter name")?;
                params.push(name);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::Gt, "'>'")?;
        }
        Ok(params)
    }

    fn parse_struct(&mut self, is_pub: bool) -> Result<StructDef, Diagnostic> {
        let start = self.expect(TokenKind::Struct, "'struct'")?;
        let (name, _) = self.expect_ident("struct name")?;
        let type_params = self.parse_type_params()?;
        self.expect(TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let (fname, fspan) = self.expect_ident("field name")?;
            self.expect(TokenKind::Colon, "':'")?;
            let ty = self.parse_type()?;
            fields.push(FieldDef {
                name: fname,
                ty,
                span: fspan,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::RBrace, "'}'")?;
        Ok(StructDef {
            name,
            is_pub,
            type_params,
            fields,
            span: start.span,
        })
    }

    fn parse_enum(&mut self, is_pub: bool) -> Result<EnumDef, Diagnostic> {
        let start = self.expect(TokenKind::Enum, "'enum'")?;
        let (name, _) = self.expect_ident("enum name")?;
        let type_params = self.parse_type_params()?;
        self.expect(TokenKind::LBrace, "'{'")?;
        let mut variants = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let (vname, vspan) = self.expect_ident("variant name")?;
            let payload = if self.eat(&TokenKind::LParen) {
                let ty = self.parse_type()?;
                self.expect(TokenKind::RParen, "')'")?;
                Some(ty)
            } else {
                None
            };
            variants.push(EnumVariant {
                name: vname,
                payload,
                span: vspan,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::RBrace, "'}'")?;
        Ok(EnumDef {
            name,
            is_pub,
            type_params,
            variants,
            span: start.span,
        })
    }

    fn parse_spec_fn(&mut self, is_pub: bool) -> Result<SpecFn, Diagnostic> {
        let start = self.expect(TokenKind::Spec, "'spec'")?;
        self.expect(TokenKind::Fn, "'fn'")?;
        let (name, _) = self.expect_ident("spec function name")?;
        let params = self.parse_params()?;
        let ret_type = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            Type::Unit
        };
        self.expect(TokenKind::LBrace, "'{'")?;
        let body = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::RBrace, "'}'")?;
        Ok(SpecFn {
            name,
            is_pub,
            params,
            ret_type,
            body,
            span: start.span,
        })
    }

    fn parse_fn(&mut self, is_pub: bool, attrs: FnAttrs) -> Result<Function, Diagnostic> {
        let start = self.expect(TokenKind::Fn, "'fn'")?;
        let (name, _) = self.expect_ident("function name")?;
        let type_params = self.parse_type_params()?;
        let params = self.parse_params()?;
        let ret_type = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            Type::Unit
        };

        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        loop {
            match self.peek_kind() {
                TokenKind::Requires => {
                    self.advance();
                    self.expect(TokenKind::LBrace, "'{'")?;
                    requires.push(self.parse_expr_with_struct(true)?);
                    self.expect(TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Ensures => {
                    self.advance();
                    self.expect(TokenKind::LBrace, "'{'")?;
                    ensures.push(self.parse_expr_with_struct(true)?);
                    self.expect(TokenKind::RBrace, "'}'")?;
                }
                _ => break,
            }
        }

        let body = self.parse_block()?;
        Ok(Function {
            name,
            is_pub,
            attrs,
            type_params,
            params,
            ret_type,
            requires,
            ensures,
            body,
            span: start.span,
        })
    }

    fn parse_params(&mut self) -> Result<Vec<Param>, Diagnostic> {
        self.expect(TokenKind::LParen, "'('")?;
        let mut params = Vec::new();
        while *self.peek_kind() != TokenKind::RParen && *self.peek_kind() != TokenKind::Eof {
            let (name, span) = self.expect_ident("parameter name")?;
            self.expect(TokenKind::Colon, "':'")?;
            let ty = self.parse_type()?;
            params.push(Param { name, ty, span });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::RParen, "')'")?;
        Ok(params)
    }

    pub(crate) fn parse_block(&mut self) -> Result<Block, Diagnostic> {
        let open = self.expect(TokenKind::LBrace, "'{'")?;
        let mut stmts = Vec::new();
        let mut tail = None;

        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            match self.peek_kind() {
                TokenKind::Let => stmts.push(self.parse_let()?),
                TokenKind::For => stmts.push(self.parse_for()?),
                TokenKind::While => stmts.push(self.parse_while()?),
                TokenKind::Assert => stmts.push(self.parse_assert()?),
                TokenKind::Assume => stmts.push(self.parse_assume()?),
                TokenKind::Break => {
                    let tok = self.advance();
                    self.expect(TokenKind::Semi, "';'")?;
                    stmts.push(Stmt::Break(tok.span));
                }
                TokenKind::Continue => {
                    let tok = self.advance();
                    self.expect(TokenKind::Semi, "';'")?;
                    stmts.push(Stmt::Continue(tok.span));
                }
                TokenKind::Return => stmts.push(self.parse_return()?),
                TokenKind::Print | TokenKind::Println => stmts.push(self.parse_print()?),
                TokenKind::Ident(_) if *self.peek_at(1) == TokenKind::Eq => {
                    stmts.push(self.parse_assign()?);
                }
                _ => {
                    let expr = self.parse_expr_with_struct(true)?;
                    if self.eat(&TokenKind::Eq) {
                        let span = expr.span;
                        let value = self.parse_expr_with_struct(true)?;
                        self.expect(TokenKind::Semi, "';'")?;
                        match expr.kind {
                            ExprKind::Var(name) => {
                                stmts.push(Stmt::Assign { name, value, span });
                            }
                            ExprKind::Index { base, index } => match base.kind {
                                ExprKind::Var(target) => {
                                    stmts.push(Stmt::IndexAssign {
                                        target,
                                        index: *index,
                                        value,
                                        span,
                                    });
                                }
                                _ => {
                                    return Err(Diagnostic::error(
                                        "E0112",
                                        "indexed assignment requires a variable target like `buf[i] = val;`",
                                        span,
                                    ));
                                }
                            },
                            ExprKind::FieldAccess { base, field } => match base.kind {
                                ExprKind::Var(target) => {
                                    stmts.push(Stmt::FieldAssign {
                                        target,
                                        field,
                                        value,
                                        span,
                                    });
                                }
                                _ => {
                                    return Err(Diagnostic::error(
                                        "E0112",
                                        "field assignment requires a variable target like `s.field = val;`",
                                        span,
                                    ));
                                }
                            },
                            _ => {
                                return Err(Diagnostic::error(
                                    "E0113",
                                    "invalid assignment target",
                                    span,
                                ));
                            }
                        }
                    } else if self.eat(&TokenKind::Semi) {
                        stmts.push(Stmt::Expr(expr));
                    } else if matches!(expr.kind, ExprKind::If { .. } | ExprKind::Match { .. })
                        && *self.peek_kind() != TokenKind::RBrace
                    {
                        stmts.push(Stmt::Expr(expr));
                    } else if *self.peek_kind() == TokenKind::RBrace {
                        tail = Some(Box::new(expr));
                        break;
                    } else {
                        return Err(Diagnostic::error(
                            "E0108",
                            "expected ';' or '}' after expression",
                            self.peek().span,
                        ));
                    }
                }
            }
        }

        self.expect(TokenKind::RBrace, "'}'")?;
        Ok(Block {
            stmts,
            tail,
            span: open.span,
        })
    }

    fn parse_let(&mut self) -> Result<Stmt, Diagnostic> {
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

    fn parse_assign(&mut self) -> Result<Stmt, Diagnostic> {
        let (name, span) = self.expect_ident("variable name")?;
        self.expect(TokenKind::Eq, "'='")?;
        let value = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::Semi, "';'")?;
        Ok(Stmt::Assign { name, value, span })
    }

    fn parse_for(&mut self) -> Result<Stmt, Diagnostic> {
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

    fn parse_while(&mut self) -> Result<Stmt, Diagnostic> {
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

    fn parse_assert(&mut self) -> Result<Stmt, Diagnostic> {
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

    fn parse_assume(&mut self) -> Result<Stmt, Diagnostic> {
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

    fn parse_return(&mut self) -> Result<Stmt, Diagnostic> {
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

    fn parse_print(&mut self) -> Result<Stmt, Diagnostic> {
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
