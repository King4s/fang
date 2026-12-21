use crate::ast::{
    BinOp, Block, Diagnostic, Expr, ExprKind, FieldDef, FnAttrs, Function, Param, Program, Span,
    SpecFn, Stmt, StructDef, Type, UnOp,
};
use crate::lexer::{tokenize, Token, TokenKind};

pub fn parse_source(source: &str) -> Result<Program, Diagnostic> {
    let tokens = tokenize(source)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        next_id: 1,
        allow_struct_lit: true,
    };
    parser.parse_program()
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    next_id: usize,
    allow_struct_lit: bool,
}

impl Parser {
    fn fresh_id(&mut self) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn peek(&self) -> &Token {
        self.tokens.get(self.pos).unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    fn peek_at(&self, offset: usize) -> &TokenKind {
        self.tokens
            .get(self.pos + offset)
            .map(|t| &t.kind)
            .unwrap_or(&TokenKind::Eof)
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn eat(&mut self, expected: &TokenKind) -> bool {
        if self.peek_kind() == expected {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: TokenKind, desc: &str) -> Result<Token, Diagnostic> {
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

    fn expect_ident(&mut self, desc: &str) -> Result<(String, Span), Diagnostic> {
        match self.peek_kind().clone() {
            TokenKind::Ident(name) => {
                let tok = self.advance();
                Ok((name, tok.span))
            }
            _ => Err(Diagnostic::error(
                "E0102",
                format!("expected {}, found {:?}", desc, self.peek_kind()),
                self.peek().span,
            )),
        }
    }

    fn parse_program(&mut self) -> Result<Program, Diagnostic> {
        let mut structs = Vec::new();
        let mut specs = Vec::new();
        let mut functions = Vec::new();

        while *self.peek_kind() != TokenKind::Eof {
            let attrs = self.parse_attrs()?;
            let is_pub = self.eat(&TokenKind::Pub);
            match self.peek_kind() {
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
                        format!("expected 'struct', 'spec', or 'fn', found {:?}", self.peek_kind()),
                        self.peek().span,
                    ));
                }
            }
        }

        Ok(Program { structs, specs, functions })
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
                _ => {
                    return Err(Diagnostic::error(
                        "E0105",
                        format!("unknown attribute '#[{}]'", name),
                        Span::new(hash_tok.span.line, hash_tok.span.col, span.len + 3),
                    ));
                }
            }
        }
        Ok(attrs)
    }

    fn parse_struct(&mut self, is_pub: bool) -> Result<StructDef, Diagnostic> {
        let start = self.expect(TokenKind::Struct, "'struct'")?;
        let (name, _) = self.expect_ident("struct name")?;
        self.expect(TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let (fname, fspan) = self.expect_ident("field name")?;
            self.expect(TokenKind::Colon, "':'")?;
            let ty = self.parse_type()?;
            fields.push(FieldDef { name: fname, ty, span: fspan });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::RBrace, "'}'")?;
        Ok(StructDef { name, is_pub, fields, span: start.span })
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
        Ok(SpecFn { name, is_pub, params, ret_type, body, span: start.span })
    }

    fn parse_fn(&mut self, is_pub: bool, attrs: FnAttrs) -> Result<Function, Diagnostic> {
        let start = self.expect(TokenKind::Fn, "'fn'")?;
        let (name, _) = self.expect_ident("function name")?;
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

    fn parse_type(&mut self) -> Result<Type, Diagnostic> {
        match self.peek_kind().clone() {
            TokenKind::Amp => {
                self.advance();
                self.expect(TokenKind::LBracket, "'['")?;
                let inner = self.parse_type()?;
                self.expect(TokenKind::RBracket, "']'")?;
                Ok(Type::Slice(Box::new(inner)))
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
                Ok(Type::from_name(&name).unwrap_or(Type::Struct(name)))
            }
            _ => Err(Diagnostic::error(
                "E0107",
                format!("expected type, found {:?}", self.peek_kind()),
                self.peek().span,
            )),
        }
    }

    fn parse_block(&mut self) -> Result<Block, Diagnostic> {
        let open = self.expect(TokenKind::LBrace, "'{'")?;
        let mut stmts = Vec::new();
        let mut tail = None;

        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            match self.peek_kind() {
                TokenKind::Let => stmts.push(self.parse_let()?),
                TokenKind::While => stmts.push(self.parse_while()?),
                TokenKind::Assert => stmts.push(self.parse_assert()?),
                TokenKind::Assume => stmts.push(self.parse_assume()?),
                TokenKind::Return => stmts.push(self.parse_return()?),
                TokenKind::Print | TokenKind::Println => stmts.push(self.parse_print()?),
                TokenKind::Ident(_) if *self.peek_at(1) == TokenKind::Eq => {
                    stmts.push(self.parse_assign()?);
                }
                _ => {
                    let expr = self.parse_expr_with_struct(true)?;
                    if self.eat(&TokenKind::Semi) {
                        stmts.push(Stmt::Expr(expr));
                    } else if matches!(expr.kind, ExprKind::If { .. })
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
        Ok(Block { stmts, tail, span: open.span })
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
        Ok(Stmt::Let { name, mutable, ty, value, span: start.span })
    }

    fn parse_assign(&mut self) -> Result<Stmt, Diagnostic> {
        let (name, span) = self.expect_ident("variable name")?;
        self.expect(TokenKind::Eq, "'='")?;
        let value = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::Semi, "';'")?;
        Ok(Stmt::Assign { name, value, span })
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
        Ok(Stmt::While { cond, invariants, decreases, body, span: start.span })
    }

    fn parse_assert(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(TokenKind::Assert, "'assert'")?;
        self.expect(TokenKind::LBrace, "'{'")?;
        let expr = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::RBrace, "'}'")?;
        self.eat(&TokenKind::Semi);
        Ok(Stmt::Assert { expr, span: start.span })
    }

    fn parse_assume(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(TokenKind::Assume, "'assume'")?;
        self.expect(TokenKind::LBrace, "'{'")?;
        let expr = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::RBrace, "'}'")?;
        self.eat(&TokenKind::Semi);
        Ok(Stmt::Assume { expr, span: start.span })
    }

    fn parse_return(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(TokenKind::Return, "'return'")?;
        let value = if *self.peek_kind() == TokenKind::Semi {
            None
        } else {
            Some(self.parse_expr_with_struct(true)?)
        };
        self.expect(TokenKind::Semi, "';'")?;
        Ok(Stmt::Return { value, span: start.span })
    }

    fn parse_print(&mut self) -> Result<Stmt, Diagnostic> {
        let tok = self.advance();
        let newline = tok.kind == TokenKind::Println;
        self.expect(TokenKind::LParen, "'('")?;
        let expr = self.parse_expr_with_struct(true)?;
        self.expect(TokenKind::RParen, "')'")?;
        self.expect(TokenKind::Semi, "';'")?;
        Ok(Stmt::Print { expr, newline, span: tok.span })
    }

    fn parse_expr_with_struct(&mut self, allow: bool) -> Result<Expr, Diagnostic> {
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = allow;
        let res = self.parse_implies();
        self.allow_struct_lit = prev;
        res
    }

    fn mk_expr(&mut self, kind: ExprKind, span: Span) -> Expr {
        Expr { id: self.fresh_id(), kind, span }
    }

    // Right-associative `==>`
    fn parse_implies(&mut self) -> Result<Expr, Diagnostic> {
        let lhs = self.parse_or()?;
        if self.eat(&TokenKind::Implies) {
            let rhs = self.parse_implies()?;
            let span = lhs.span;
            Ok(self.mk_expr(ExprKind::Binary(BinOp::Implies, Box::new(lhs), Box::new(rhs)), span))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_and()?;
        while self.eat(&TokenKind::OrOr) {
            let rhs = self.parse_and()?;
            let span = lhs.span;
            lhs = self.mk_expr(ExprKind::Binary(BinOp::Or, Box::new(lhs), Box::new(rhs)), span);
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_cmp()?;
        while self.eat(&TokenKind::AndAnd) {
            let rhs = self.parse_cmp()?;
            let span = lhs.span;
            lhs = self.mk_expr(ExprKind::Binary(BinOp::And, Box::new(lhs), Box::new(rhs)), span);
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, Diagnostic> {
        let lhs = self.parse_add()?;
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
            let rhs = self.parse_add()?;
            let span = lhs.span;
            Ok(self.mk_expr(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span))
        } else {
            Ok(lhs)
        }
    }

    fn parse_add(&mut self) -> Result<Expr, Diagnostic> {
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
            expr = self.mk_expr(ExprKind::Cast { expr: Box::new(expr), ty }, span);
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
                        ExprKind::Index { base: Box::new(expr), index: Box::new(index) },
                        span,
                    );
                }
                TokenKind::Dot => {
                    self.advance();
                    let (field, fspan) = self.expect_ident("field or method name")?;
                    if field == "len" && self.eat(&TokenKind::LParen) {
                        self.expect(TokenKind::RParen, "')'")?;
                        let span = expr.span;
                        expr = self.mk_expr(ExprKind::Len(Box::new(expr)), span);
                    } else {
                        let span = fspan;
                        expr = self.mk_expr(
                            ExprKind::FieldAccess { base: Box::new(expr), field },
                            span,
                        );
                    }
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
            TokenKind::If => {
                self.advance();
                let cond = self.parse_expr_with_struct(false)?;
                let then_branch = self.parse_block()?;
                let else_branch = if self.eat(&TokenKind::Else) {
                    if *self.peek_kind() == TokenKind::If {
                        let nested = self.parse_primary()?;
                        let span = nested.span;
                        Some(Block { stmts: Vec::new(), tail: Some(Box::new(nested)), span })
                    } else {
                        Some(self.parse_block()?)
                    }
                } else {
                    None
                };
                Ok(self.mk_expr(
                    ExprKind::If { cond: Box::new(cond), then_branch, else_branch },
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
                while *self.peek_kind() != TokenKind::RBracket && *self.peek_kind() != TokenKind::Eof
                {
                    elems.push(self.parse_expr_with_struct(true)?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(TokenKind::RBracket, "']'")?;
                Ok(self.mk_expr(ExprKind::ArrayLit(elems), tok.span))
            }
            TokenKind::Ident(name) => {
                self.advance();
                if self.eat(&TokenKind::LParen) {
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
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_struct_spec_and_while() {
        let src = r#"
            struct Pair { a: i64, b: i64 }
            spec fn larger(x: i64, y: i64) -> i64 { if x < y { y } else { x } }
            #[total]
            pub fn demo(buf: &[i64], n: usize) -> usize
                requires { n <= buf.len() }
                ensures { result <= n }
            {
                let mut i: usize = 0;
                while i < n
                    invariant { i <= n }
                    decreases { n - i }
                {
                    let _ = buf[i];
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
