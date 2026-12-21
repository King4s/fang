use std::collections::{HashMap, HashSet};

use crate::ast::{
    BinOp, Block, CheckedProgram, Diagnostic, Expr, ExprKind, Function, Program, Span, SpecFn,
    Stmt, StructDef, Type, UnOp,
};

pub fn typecheck(program: Program) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let mut tc = TypeChecker {
        expr_types: HashMap::new(),
        struct_map: HashMap::new(),
        spec_map: HashMap::new(),
        fn_map: HashMap::new(),
        axiom_deps: HashMap::new(),
        errors: Vec::new(),
        warnings: Vec::new(),
        scopes: Vec::new(),
        current_fn: None,
        current_ret: None,
        in_ensures: false,
        in_spec: false,
    };
    tc.run(&program);
    if tc.errors.is_empty() {
        Ok(CheckedProgram {
            program,
            expr_types: tc.expr_types,
            struct_map: tc.struct_map,
            spec_map: tc.spec_map,
            fn_map: tc.fn_map,
            axiom_deps: tc.axiom_deps,
            warnings: tc.warnings,
        })
    } else {
        Err(tc.errors)
    }
}

#[derive(Debug, Clone)]
struct Binding {
    ty: Type,
    mutable: bool,
}

struct TypeChecker {
    expr_types: HashMap<usize, Type>,
    struct_map: HashMap<String, StructDef>,
    spec_map: HashMap<String, SpecFn>,
    fn_map: HashMap<String, Function>,
    axiom_deps: HashMap<String, Vec<String>>,
    errors: Vec<Diagnostic>,
    warnings: Vec<Diagnostic>,
    scopes: Vec<HashMap<String, Binding>>,
    current_fn: Option<Function>,
    current_ret: Option<Type>,
    in_ensures: bool,
    in_spec: bool,
}

impl TypeChecker {
    fn run(&mut self, program: &Program) {
        // 1. Collect definitions
        for s in &program.structs {
            if self.struct_map.contains_key(&s.name) {
                self.errors.push(Diagnostic::error(
                    "E0201",
                    format!("duplicate struct '{}'", s.name),
                    s.span,
                ));
            } else {
                self.struct_map.insert(s.name.clone(), s.clone());
            }
        }
        for sp in &program.specs {
            if self.spec_map.contains_key(&sp.name) {
                self.errors.push(Diagnostic::error(
                    "E0202",
                    format!("duplicate spec function '{}'", sp.name),
                    sp.span,
                ));
            } else {
                self.spec_map.insert(sp.name.clone(), sp.clone());
            }
        }
        for f in &program.functions {
            if self.fn_map.contains_key(&f.name) || self.spec_map.contains_key(&f.name) {
                self.errors.push(Diagnostic::error(
                    "E0203",
                    format!("duplicate function '{}'", f.name),
                    f.span,
                ));
            } else {
                self.fn_map.insert(f.name.clone(), f.clone());
            }
        }

        // Validate struct field types
        for s in &program.structs {
            let mut seen = HashSet::new();
            for field in &s.fields {
                if !seen.insert(&field.name) {
                    self.errors.push(Diagnostic::error(
                        "E0204",
                        format!("duplicate field '{}' in struct '{}'", field.name, s.name),
                        field.span,
                    ));
                }
                self.validate_type(&field.ty, field.span);
            }
        }

        // 2. Check spec functions
        for sp in &program.specs {
            self.check_spec_fn(sp);
        }

        // 3. Check runtime functions
        for f in &program.functions {
            self.check_fn(f);
        }
    }

    fn validate_type(&mut self, ty: &Type, span: Span) {
        match ty {
            Type::Slice(inner) | Type::Array(inner, _) => self.validate_type(inner, span),
            Type::Struct(name) => {
                if !self.struct_map.contains_key(name) {
                    self.errors.push(Diagnostic::error(
                        "E0205",
                        format!("unknown type '{}'", name),
                        span,
                    ));
                }
            }
            _ => {}
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn define(&mut self, name: String, ty: Type, mutable: bool) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, Binding { ty, mutable });
        }
    }

    fn lookup(&self, name: &str) -> Option<&Binding> {
        for scope in self.scopes.iter().rev() {
            if let Some(b) = scope.get(name) {
                return Some(b);
            }
        }
        None
    }

    fn check_spec_fn(&mut self, sp: &SpecFn) {
        self.scopes.clear();
        self.push_scope();
        self.in_spec = true;
        self.in_ensures = false;
        self.current_fn = None;
        self.current_ret = Some(sp.ret_type.clone());

        for p in &sp.params {
            self.validate_type(&p.ty, p.span);
            self.define(p.name.clone(), p.ty.clone(), false);
        }
        self.validate_type(&sp.ret_type, sp.span);

        let body_ty = self.check_expr(&sp.body, Some(&sp.ret_type));
        self.expect_type(&body_ty, &sp.ret_type, sp.body.span, "spec function body");
        self.in_spec = false;
        self.pop_scope();
    }

    fn check_fn(&mut self, f: &Function) {
        if f.attrs.trusted && f.attrs.unproved {
            self.errors.push(Diagnostic::error(
                "E0206",
                format!("function '{}' cannot be both #[trusted] and #[unproved]", f.name),
                f.span,
            ));
        }

        self.scopes.clear();
        self.push_scope();
        self.current_fn = Some(f.clone());
        self.current_ret = Some(f.ret_type.clone());
        self.in_ensures = false;
        self.in_spec = false;

        for p in &f.params {
            self.validate_type(&p.ty, p.span);
            self.define(p.name.clone(), p.ty.clone(), false);
        }
        self.validate_type(&f.ret_type, f.span);

        // Contracts are pure spec contexts
        self.in_spec = true;
        for req in &f.requires {
            let ty = self.check_expr(req, Some(&Type::Bool));
            self.expect_type(&ty, &Type::Bool, req.span, "requires clause");
        }
        self.in_ensures = true;
        for ens in &f.ensures {
            let ty = self.check_expr(ens, Some(&Type::Bool));
            self.expect_type(&ty, &Type::Bool, ens.span, "ensures clause");
        }
        self.in_ensures = false;
        self.in_spec = false;

        let body_ty = self.check_block(&f.body, Some(&f.ret_type));
        if f.ret_type != Type::Unit && !block_always_returns(&f.body) {
            self.expect_type(&body_ty, &f.ret_type, f.body.span, "function return value");
        } else if f.ret_type == Type::Unit && f.body.tail.is_some() {
            self.expect_type(&body_ty, &Type::Unit, f.body.span, "function return value");
        }

        self.pop_scope();
        self.current_fn = None;
        self.current_ret = None;
    }

    fn check_block(&mut self, block: &Block, expected: Option<&Type>) -> Type {
        self.push_scope();
        for stmt in &block.stmts {
            self.check_stmt(stmt);
        }
        let ty = if let Some(tail) = &block.tail {
            self.check_expr(tail, expected)
        } else {
            Type::Unit
        };
        self.pop_scope();
        ty
    }

    fn check_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, mutable, ty, value, span } => {
                if let Some(annotated) = ty {
                    self.validate_type(annotated, *span);
                    let val_ty = self.check_expr(value, Some(annotated));
                    self.expect_type(&val_ty, annotated, value.span, "let binding");
                    self.define(name.clone(), annotated.clone(), *mutable);
                } else {
                    let val_ty = self.check_expr(value, None);
                    self.define(name.clone(), val_ty, *mutable);
                }
            }
            Stmt::Assign { name, value, span } => {
                if let Some(binding) = self.lookup(name).cloned() {
                    if !binding.mutable {
                        self.errors.push(Diagnostic::error(
                            "E0207",
                            format!("cannot assign to immutable variable '{}'", name),
                            *span,
                        ));
                    }
                    let val_ty = self.check_expr(value, Some(&binding.ty));
                    self.expect_type(&val_ty, &binding.ty, value.span, "assignment");
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0208",
                        format!("unknown variable '{}'", name),
                        *span,
                    ));
                    self.check_expr(value, None);
                }
            }
            Stmt::While { cond, invariants, decreases, body, span } => {
                let cond_ty = self.check_expr(cond, Some(&Type::Bool));
                self.expect_type(&cond_ty, &Type::Bool, cond.span, "while condition");

                let prev_spec = self.in_spec;
                self.in_spec = true;
                for inv in invariants {
                    let ty = self.check_expr(inv, Some(&Type::Bool));
                    self.expect_type(&ty, &Type::Bool, inv.span, "loop invariant");
                }
                if let Some(dec) = decreases {
                    let ty = self.check_expr(dec, None);
                    if !ty.is_int() {
                        self.errors.push(Diagnostic::error(
                            "E0209",
                            format!("decreases expression must have integer type, found {}", ty),
                            dec.span,
                        ));
                    }
                } else if self.current_fn.as_ref().is_some_and(|f| f.attrs.total && !f.attrs.trusted && !f.attrs.unproved) {
                    self.errors.push(Diagnostic::error(
                        "E0210",
                        "while loop in #[total] function must declare a 'decreases { ... }' clause",
                        *span,
                    ));
                }
                self.in_spec = prev_spec;

                self.check_block(body, Some(&Type::Unit));
            }
            Stmt::Assert { expr, .. } => {
                let prev_spec = self.in_spec;
                self.in_spec = true;
                let ty = self.check_expr(expr, Some(&Type::Bool));
                self.expect_type(&ty, &Type::Bool, expr.span, "assert condition");
                self.in_spec = prev_spec;
            }
            Stmt::Assume { expr, span } => {
                let prev_spec = self.in_spec;
                self.in_spec = true;
                let ty = self.check_expr(expr, Some(&Type::Bool));
                self.expect_type(&ty, &Type::Bool, expr.span, "assume condition");
                self.in_spec = prev_spec;
                if self.current_fn.as_ref().is_some_and(|f| !f.attrs.trusted && !f.attrs.unproved) {
                    self.warnings.push(Diagnostic::warning(
                        "W0201",
                        "assume introduces an unproved axiom into a verified function",
                        *span,
                    ));
                }
            }
            Stmt::Return { value, span } => {
                let ret = self.current_ret.clone().unwrap_or(Type::Unit);
                match value {
                    Some(expr) => {
                        let ty = self.check_expr(expr, Some(&ret));
                        self.expect_type(&ty, &ret, expr.span, "return value");
                    }
                    None => {
                        if ret != Type::Unit {
                            self.errors.push(Diagnostic::error(
                                "E0211",
                                format!("missing return value of type {}", ret),
                                *span,
                            ));
                        }
                    }
                }
            }
            Stmt::Print { expr, .. } => {
                let ty = self.check_expr(expr, None);
                if !ty.is_int() && ty != Type::Bool {
                    self.errors.push(Diagnostic::error(
                        "E0212",
                        format!("print supports integer and bool values, found {}", ty),
                        expr.span,
                    ));
                }
            }
            Stmt::Expr(expr) => {
                self.check_expr(expr, None);
            }
        }
    }

    fn check_expr(&mut self, expr: &Expr, expected: Option<&Type>) -> Type {
        let ty = match &expr.kind {
            ExprKind::IntLit(v) => {
                if let Some(exp) = expected {
                    if let Some((min, max)) = exp.int_bounds() {
                        if *v < min || *v > max {
                            self.errors.push(Diagnostic::error(
                                "E0213",
                                format!("integer literal {} out of range for {}", v, exp),
                                expr.span,
                            ));
                        }
                        exp.clone()
                    } else {
                        Type::I64
                    }
                } else {
                    Type::I64
                }
            }
            ExprKind::BoolLit(_) => Type::Bool,
            ExprKind::Var(name) => {
                if let Some(b) = self.lookup(name) {
                    b.ty.clone()
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0214",
                        format!("unknown variable '{}'", name),
                        expr.span,
                    ));
                    Type::I64
                }
            }
            ExprKind::Result => {
                if !self.in_ensures {
                    self.errors.push(Diagnostic::error(
                        "E0215",
                        "'result' is only valid inside 'ensures' clauses",
                        expr.span,
                    ));
                }
                self.current_ret.clone().unwrap_or(Type::I64)
            }
            ExprKind::Unary(op, inner) => match op {
                UnOp::Neg => {
                    let t = self.check_expr(inner, expected);
                    if !t.is_int() {
                        self.errors.push(Diagnostic::error(
                            "E0216",
                            format!("unary '-' requires integer type, found {}", t),
                            expr.span,
                        ));
                    }
                    t
                }
                UnOp::Not => {
                    let t = self.check_expr(inner, Some(&Type::Bool));
                    self.expect_type(&t, &Type::Bool, inner.span, "unary '!' operand");
                    Type::Bool
                }
            },
            ExprKind::Binary(op, lhs, rhs) => self.check_binary(*op, lhs, rhs, expected, expr.span),
            ExprKind::If { cond, then_branch, else_branch } => {
                let cty = self.check_expr(cond, Some(&Type::Bool));
                self.expect_type(&cty, &Type::Bool, cond.span, "if condition");
                let tty = self.check_block(then_branch, expected);
                if let Some(eb) = else_branch {
                    let ety = self.check_block(eb, expected.or(Some(&tty)));
                    if tty != ety && !block_always_returns(then_branch) && !block_always_returns(eb) {
                        self.errors.push(Diagnostic::error(
                            "E0217",
                            format!("if branches have incompatible types: {} vs {}", tty, ety),
                            expr.span,
                        ));
                    }
                    if block_always_returns(then_branch) { ety } else { tty }
                } else {
                    if tty != Type::Unit && !block_always_returns(then_branch) {
                        self.errors.push(Diagnostic::error(
                            "E0218",
                            format!("if without else must have unit body, found {}", tty),
                            then_branch.span,
                        ));
                    }
                    Type::Unit
                }
            }
            ExprKind::Call { callee, args } => self.check_call(callee, args, expr.span),
            ExprKind::Index { base, index } => {
                let bty = self.check_expr(base, None);
                let ity = self.check_expr(index, Some(&Type::Usize));
                if ity != Type::Usize {
                    self.errors.push(Diagnostic::error(
                        "E0219",
                        format!("index must have type usize, found {}", ity),
                        index.span,
                    ));
                }
                if let Some(elem) = bty.elem_type() {
                    elem.clone()
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0220",
                        format!("cannot index into non-sequence type {}", bty),
                        base.span,
                    ));
                    Type::I64
                }
            }
            ExprKind::Len(base) => {
                let bty = self.check_expr(base, None);
                if !bty.is_seq() {
                    self.errors.push(Diagnostic::error(
                        "E0221",
                        format!(".len() requires slice or array, found {}", bty),
                        base.span,
                    ));
                }
                Type::Usize
            }
            ExprKind::ArrayLit(elems) => {
                let exp_elem = expected.and_then(|t| t.elem_type());
                if elems.is_empty() {
                    let elem = exp_elem.cloned().unwrap_or(Type::I64);
                    Type::Array(Box::new(elem), 0)
                } else {
                    let first_ty = self.check_expr(&elems[0], exp_elem);
                    for e in &elems[1..] {
                        let t = self.check_expr(e, Some(&first_ty));
                        self.expect_type(&t, &first_ty, e.span, "array literal element");
                    }
                    Type::Array(Box::new(first_ty), elems.len())
                }
            }
            ExprKind::StructLit { name, fields } => {
                if let Some(def) = self.struct_map.get(name).cloned() {
                    if fields.len() != def.fields.len() {
                        self.errors.push(Diagnostic::error(
                            "E0222",
                            format!(
                                "struct '{}' expects {} fields, got {}",
                                name,
                                def.fields.len(),
                                fields.len()
                            ),
                            expr.span,
                        ));
                    }
                    for (fname, fexpr) in fields {
                        if let Some(fdef) = def.fields.iter().find(|f| f.name == *fname) {
                            let fty = self.check_expr(fexpr, Some(&fdef.ty));
                            self.expect_type(&fty, &fdef.ty, fexpr.span, "struct field");
                        } else {
                            self.errors.push(Diagnostic::error(
                                "E0223",
                                format!("struct '{}' has no field '{}'", name, fname),
                                fexpr.span,
                            ));
                            self.check_expr(fexpr, None);
                        }
                    }
                    Type::Struct(name.clone())
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0224",
                        format!("unknown struct '{}'", name),
                        expr.span,
                    ));
                    for (_, fexpr) in fields {
                        self.check_expr(fexpr, None);
                    }
                    Type::Struct(name.clone())
                }
            }
            ExprKind::FieldAccess { base, field } => {
                let bty = self.check_expr(base, None);
                if let Type::Struct(sname) = bty {
                    if let Some(def) = self.struct_map.get(&sname) {
                        if let Some(fdef) = def.fields.iter().find(|f| f.name == *field) {
                            fdef.ty.clone()
                        } else {
                            self.errors.push(Diagnostic::error(
                                "E0225",
                                format!("struct '{}' has no field '{}'", sname, field),
                                expr.span,
                            ));
                            Type::I64
                        }
                    } else {
                        Type::I64
                    }
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0226",
                        format!("cannot access field '{}' on non-struct type {}", field, bty),
                        expr.span,
                    ));
                    Type::I64
                }
            }
            ExprKind::Cast { expr: inner, ty } => {
                self.validate_type(ty, expr.span);
                let src_ty = self.check_expr(inner, None);
                if !src_ty.is_int() || !ty.is_int() {
                    self.errors.push(Diagnostic::error(
                        "E0227",
                        format!("cannot cast {} to {}", src_ty, ty),
                        expr.span,
                    ));
                }
                ty.clone()
            }
        };
        self.expr_types.insert(expr.id, ty.clone());
        ty
    }

    fn check_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&Type>,
        span: Span,
    ) -> Type {
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                let hint = expected.filter(|t| t.is_int());
                let lt = self.check_expr(lhs, hint);
                let rt = self.check_expr(rhs, Some(&lt));
                if !lt.is_int() {
                    self.errors.push(Diagnostic::error(
                        "E0228",
                        format!("operator '{}' requires integer operands, found {}", op, lt),
                        span,
                    ));
                }
                if lt != rt {
                    self.errors.push(Diagnostic::error(
                        "E0229",
                        format!("mismatched operand types for '{}': {} vs {}", op, lt, rt),
                        span,
                    ));
                }
                lt
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let lt = self.check_expr(lhs, None);
                let rhs_hint = if lt.is_int() { Some(&lt) } else { None };
                let rt = self.check_expr(rhs, rhs_hint);
                let lt = if matches!(lhs.kind, ExprKind::IntLit(_)) && rt.is_int() {
                    self.expr_types.insert(lhs.id, rt.clone());
                    rt.clone()
                } else {
                    lt
                };
                if !lt.is_int() || lt != rt {
                    self.errors.push(Diagnostic::error(
                        "E0230",
                        format!("comparison '{}' requires matching integer types, found {} and {}", op, lt, rt),
                        span,
                    ));
                }
                Type::Bool
            }
            BinOp::Eq | BinOp::Ne => {
                let lt = self.check_expr(lhs, None);
                let rt = self.check_expr(rhs, Some(&lt));
                let lt = if matches!(lhs.kind, ExprKind::IntLit(_)) && rt.is_int() {
                    self.expr_types.insert(lhs.id, rt.clone());
                    rt.clone()
                } else {
                    lt
                };
                if lt != rt {
                    self.errors.push(Diagnostic::error(
                        "E0231",
                        format!("equality '{}' requires matching types, found {} and {}", op, lt, rt),
                        span,
                    ));
                }
                Type::Bool
            }
            BinOp::And | BinOp::Or | BinOp::Implies => {
                let lt = self.check_expr(lhs, Some(&Type::Bool));
                let rt = self.check_expr(rhs, Some(&Type::Bool));
                self.expect_type(&lt, &Type::Bool, lhs.span, "boolean operator lhs");
                self.expect_type(&rt, &Type::Bool, rhs.span, "boolean operator rhs");
                Type::Bool
            }
        }
    }

    fn check_call(&mut self, callee: &str, args: &[Expr], span: Span) -> Type {
        if let Some(sp) = self.spec_map.get(callee).cloned() {
            if !self.in_spec {
                self.errors.push(Diagnostic::error(
                    "E0232",
                    format!("spec function '{}' can only be called inside contracts/specs", callee),
                    span,
                ));
            }
            self.check_args(&sp.params, args, callee, span);
            return sp.ret_type;
        }

        if let Some(f) = self.fn_map.get(callee).cloned() {
            if self.in_spec {
                self.errors.push(Diagnostic::error(
                    "E0233",
                    format!("runtime function '{}' cannot be called inside contracts/specs", callee),
                    span,
                ));
            }
            if let Some(cur) = &self.current_fn {
                if cur.name == f.name && cur.attrs.total && !cur.attrs.trusted && !cur.attrs.unproved {
                    self.errors.push(Diagnostic::error(
                        "E0234",
                        format!("direct recursion in #[total] function '{}' is not yet supported without a termination measure", cur.name),
                        span,
                    ));
                }
                let cur_verified = !cur.attrs.trusted && !cur.attrs.unproved;
                if cur_verified && f.attrs.unproved {
                    self.errors.push(Diagnostic::error(
                        "E0235",
                        format!("verified function '{}' cannot call #[unproved] function '{}'", cur.name, f.name),
                        span,
                    ));
                }
                if f.attrs.trusted {
                    self.axiom_deps.entry(cur.name.clone()).or_default().push(f.name.clone());
                }
            }
            self.check_args(&f.params, args, callee, span);
            return f.ret_type;
        }

        self.errors.push(Diagnostic::error(
            "E0236",
            format!("unknown function '{}'", callee),
            span,
        ));
        for a in args {
            self.check_expr(a, None);
        }
        Type::I64
    }

    fn check_args(&mut self, params: &[crate::ast::Param], args: &[Expr], callee: &str, span: Span) {
        if params.len() != args.len() {
            self.errors.push(Diagnostic::error(
                "E0237",
                format!("function '{}' expects {} arguments, got {}", callee, params.len(), args.len()),
                span,
            ));
        }
        for (p, a) in params.iter().zip(args.iter()) {
            let aty = self.check_expr(a, Some(&p.ty));
            // Allow passing fixed array [T; N] where slice &[T] is expected
            if matches!((&p.ty, &aty), (Type::Slice(pt), Type::Array(at, _)) if pt == at) {
                continue;
            }
            self.expect_type(&aty, &p.ty, a.span, "function argument");
        }
    }

    fn expect_type(&mut self, found: &Type, expected: &Type, span: Span, ctx: &str) {
        if found != expected {
            self.errors.push(Diagnostic::error(
                "E0238",
                format!("type mismatch in {}: expected {}, found {}", ctx, expected, found),
                span,
            ));
        }
    }
}

fn block_always_returns(block: &Block) -> bool {
    block.stmts.iter().any(|s| matches!(s, Stmt::Return { .. }))
}
