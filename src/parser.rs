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
        depth: 0,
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
        depth: 0,
    };
    let prog = parser.parse_program()?;
    *next_id = parser.next_id;
    Ok(prog)
}

pub(crate) const MAX_PARSE_DEPTH: usize = 48;

pub(crate) struct Parser {
    pub(crate) tokens: Vec<Token>,
    pub(crate) pos: usize,
    pub(crate) next_id: usize,
    pub(crate) allow_struct_lit: bool,
    pub(crate) depth: usize,
}

impl Parser {
    pub(crate) fn enter_depth(&mut self, span: Span) -> Result<(), Diagnostic> {
        self.depth += 1;
        if self.depth > MAX_PARSE_DEPTH {
            return Err(Diagnostic::error(
                "E0115",
                format!("expression/block nesting exceeds maximum depth ({})", MAX_PARSE_DEPTH),
                span,
            ));
        }
        Ok(())
    }

    pub(crate) fn exit_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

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
                "prop_test" => attrs.prop_test = true,
                "pure" => attrs.pure = true,
                "no_alloc" => attrs.no_alloc = true,
                "no_recursion" => attrs.no_recursion = true,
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
        let mut decreases: Option<crate::ast::Expr> = None;
        let mut needs: Option<Vec<(String, Span)>> = None;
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
                TokenKind::Decreases => {
                    let dtok = self.advance();
                    if decreases.is_some() {
                        return Err(Diagnostic::error(
                            "E0109",
                            "duplicate 'decreases' clause on function",
                            dtok.span,
                        ));
                    }
                    self.expect(TokenKind::LBrace, "'{'")?;
                    decreases = Some(self.parse_expr_with_struct(true)?);
                    self.expect(TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Ident(s) if s == "needs" => {
                    self.advance();
                    self.expect(TokenKind::LBrace, "'{'")?;
                    let mut caps = needs.unwrap_or_default();
                    while *self.peek_kind() != TokenKind::RBrace
                        && *self.peek_kind() != TokenKind::Eof
                    {
                        let (cap, cspan) = self.expect_ident("capability name")?;
                        caps.push((cap, cspan));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::RBrace, "'}'")?;
                    needs = Some(caps);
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
            decreases,
            needs,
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
        self.enter_depth(open.span)?;
        let res = self.parse_block_inner(open);
        self.exit_depth();
        res
    }

    fn parse_block_inner(&mut self, open: Token) -> Result<Block, Diagnostic> {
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
                            ExprKind::Deref(inner) => match inner.kind {
                                ExprKind::Var(target) => {
                                    stmts.push(Stmt::DerefAssign {
                                        target,
                                        value,
                                        span,
                                    });
                                }
                                _ => {
                                    return Err(Diagnostic::error(
                                        "E0112",
                                        "deref assignment requires a variable target like `*p = val;`",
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
}
