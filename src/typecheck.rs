use std::collections::{HashMap, HashSet};

use crate::ast::{
    Block, CheckedProgram, ConstDef, Diagnostic, EnumDef, Function, Program, Span, SpecFn, Stmt,
    StructDef, Type,
};
use crate::borrow::check_borrows;
use crate::mono::monomorphize;
use crate::typecheck_resolve::{check_mutual_recursion, resolve_program_types};

pub fn typecheck(mut program: Program) -> Result<CheckedProgram, Vec<Diagnostic>> {
    monomorphize(&mut program);
    if !program.enums.is_empty() {
        let enum_names: HashSet<String> = program.enums.iter().map(|e| e.name.clone()).collect();
        resolve_program_types(&mut program, &enum_names);
    }

    let mut tc = TypeChecker {
        expr_types: HashMap::new(),
        const_map: HashMap::new(),
        struct_map: HashMap::new(),
        enum_map: HashMap::new(),
        spec_map: HashMap::new(),
        fn_map: HashMap::new(),
        axiom_deps: HashMap::new(),
        call_graph: HashMap::new(),
        errors: Vec::new(),
        warnings: Vec::new(),
        scopes: Vec::new(),
        current_fn: None,
        current_ret: None,
        in_ensures: false,
        in_spec: false,
        loop_depth: 0,
    };
    tc.run(&program);
    if tc.errors.is_empty() {
        crate::alpha_rename::alpha_rename_program(&mut program);
        for f in &program.functions {
            tc.fn_map.insert(f.name.clone(), f.clone());
        }
        for sp in &program.specs {
            tc.spec_map.insert(sp.name.clone(), sp.clone());
        }
        let checked = CheckedProgram {
            program,
            expr_types: tc.expr_types,
            const_map: tc.const_map,
            struct_map: tc.struct_map,
            enum_map: tc.enum_map,
            spec_map: tc.spec_map,
            fn_map: tc.fn_map,
            axiom_deps: tc.axiom_deps,
            warnings: tc.warnings,
        };
        let mut errs = check_borrows(&checked);
        errs.extend(crate::effects::check_effects(&checked.program));
        if errs.is_empty() {
            Ok(checked)
        } else {
            Err(errs)
        }
    } else {
        Err(tc.errors)
    }
}

#[derive(Debug, Clone)]
pub(crate) struct Binding {
    pub(crate) ty: Type,
    pub(crate) mutable: bool,
}

pub(crate) struct TypeChecker {
    pub(crate) expr_types: HashMap<usize, Type>,
    pub(crate) const_map: HashMap<String, ConstDef>,
    pub(crate) struct_map: HashMap<String, StructDef>,
    pub(crate) enum_map: HashMap<String, EnumDef>,
    pub(crate) spec_map: HashMap<String, SpecFn>,
    pub(crate) fn_map: HashMap<String, Function>,
    pub(crate) axiom_deps: HashMap<String, Vec<String>>,
    pub(crate) call_graph: HashMap<String, HashSet<String>>,
    pub(crate) errors: Vec<Diagnostic>,
    pub(crate) warnings: Vec<Diagnostic>,
    pub(crate) scopes: Vec<HashMap<String, Binding>>,
    pub(crate) current_fn: Option<Function>,
    pub(crate) current_ret: Option<Type>,
    pub(crate) in_ensures: bool,
    pub(crate) in_spec: bool,
    pub(crate) loop_depth: usize,
}

impl TypeChecker {
    fn run(&mut self, program: &Program) {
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
        for e in &program.enums {
            if self.enum_map.contains_key(&e.name) || self.struct_map.contains_key(&e.name) {
                self.errors.push(Diagnostic::error(
                    "E0201",
                    format!("duplicate type '{}'", e.name),
                    e.span,
                ));
            } else {
                self.enum_map.insert(e.name.clone(), e.clone());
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

        for c in &program.consts {
            if self.const_map.contains_key(&c.name) {
                self.errors.push(Diagnostic::error(
                    "E0201",
                    format!("duplicate const '{}'", c.name),
                    c.span,
                ));
            } else {
                self.validate_type(&c.ty, c.span);
                self.scopes.clear();
                self.push_scope();
                let vty = self.check_expr(&c.value, Some(&c.ty));
                self.expect_type(&vty, &c.ty, c.value.span, "const initializer");
                self.pop_scope();
                self.const_map.insert(c.name.clone(), c.clone());
            }
        }
        for sp in &program.specs {
            self.check_spec_fn(sp);
        }
        for f in &program.functions {
            self.check_fn(f);
        }
        check_mutual_recursion(program, &self.call_graph, &mut self.errors);
    }

    pub(crate) fn validate_type(&mut self, ty: &Type, span: Span) {
        match ty {
            Type::Slice(inner) | Type::MutSlice(inner) | Type::MutRef(inner) | Type::Array(inner, _) => {
                self.validate_type(inner, span)
            }
            Type::Struct(name) => {
                if !self.struct_map.contains_key(name) {
                    self.errors.push(Diagnostic::error(
                        "E0205",
                        format!("unknown type '{}'", name),
                        span,
                    ));
                }
            }
            Type::Enum(name) => {
                if !self.enum_map.contains_key(name) {
                    self.errors.push(Diagnostic::error(
                        "E0205",
                        format!("unknown enum '{}'", name),
                        span,
                    ));
                }
            }
            _ => {}
        }
    }

    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    pub(crate) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    pub(crate) fn define(&mut self, name: String, ty: Type, mutable: bool) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, Binding { ty, mutable });
        }
    }

    pub(crate) fn lookup(&self, name: &str) -> Option<&Binding> {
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
            if self.const_map.contains_key(&p.name) {
                self.errors.push(Diagnostic::error(
                    "E0244",
                    format!("parameter '{}' cannot shadow constant '{}'", p.name, p.name),
                    p.span,
                ));
            }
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
                format!(
                    "function '{}' cannot be both #[trusted] and #[unproved]",
                    f.name
                ),
                f.span,
            ));
        }
        if f.attrs.test && (!f.params.is_empty() || f.ret_type != Type::Unit) {
            self.errors.push(Diagnostic::error(
                "E0239",
                format!(
                    "#[test] function '{}' must take no parameters and return ()",
                    f.name
                ),
                f.span,
            ));
        }
        if f.attrs.test && f.attrs.prop_test {
            self.errors.push(Diagnostic::error(
                "E0265",
                format!("function '{}' cannot be both #[test] and #[prop_test]", f.name),
                f.span,
            ));
        }
        if f.attrs.prop_test {
            if f.params.is_empty() || !matches!(f.ret_type, Type::Unit | Type::Bool) {
                self.errors.push(Diagnostic::error(
                    "E0265",
                    format!(
                        "#[prop_test] function '{}' must take at least one parameter and return bool or ()",
                        f.name
                    ),
                    f.span,
                ));
            }
            for p in &f.params {
                let ok = p.ty.is_int()
                    || matches!(p.ty, Type::F64 | Type::Bool)
                    || matches!(&p.ty, Type::Array(e, _) | Type::Slice(e) if e.is_int() || matches!(**e, Type::F64 | Type::Bool));
                if !ok {
                    self.errors.push(Diagnostic::error(
                        "E0265",
                        format!(
                            "unsupported parameter type '{}' in #[prop_test] '{}' (supported: ints, f64, bool, arrays/slices of scalars)",
                            p.ty, f.name
                        ),
                        p.span,
                    ));
                }
            }
        }

        self.scopes.clear();
        self.push_scope();
        self.current_fn = Some(f.clone());
        self.current_ret = Some(f.ret_type.clone());
        self.in_ensures = false;
        self.in_spec = false;

        for p in &f.params {
            if self.const_map.contains_key(&p.name) {
                self.errors.push(Diagnostic::error(
                    "E0244",
                    format!("parameter '{}' cannot shadow constant '{}'", p.name, p.name),
                    p.span,
                ));
            }
            self.validate_type(&p.ty, p.span);
            self.define(p.name.clone(), p.ty.clone(), false);
        }
        self.validate_type(&f.ret_type, f.span);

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
        if let Some(dec) = &f.decreases {
            let dty = self.check_expr(dec, None);
            if !dty.is_int() {
                self.errors.push(Diagnostic::error(
                    "E0228",
                    format!("function decreases measure must be an integer, found {}", dty),
                    dec.span,
                ));
            }
        }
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

    pub(crate) fn check_block(&mut self, block: &Block, expected: Option<&Type>) -> Type {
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
            Stmt::Let {
                name,
                mutable,
                ty,
                value,
                span,
            } => {
                if self.const_map.contains_key(name) {
                    self.errors.push(Diagnostic::error(
                        "E0244",
                        format!("let binding '{}' cannot shadow constant '{}'", name, name),
                        *span,
                    ));
                }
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
            Stmt::IndexAssign {
                target,
                index,
                value,
                span,
            } => {
                let elem_ty = if let Some(binding) = self.lookup(target).cloned() {
                    match &binding.ty {
                        Type::MutSlice(elem) => Some((**elem).clone()),
                        Type::Array(elem, _) | Type::Vec(elem) => {
                            if !binding.mutable {
                                self.errors.push(Diagnostic::error(
                                    "E0240",
                                    format!(
                                        "cannot mutate elements of immutable sequence '{}'",
                                        target
                                    ),
                                    *span,
                                ));
                            }
                            Some((**elem).clone())
                        }
                        other => {
                            self.errors.push(Diagnostic::error(
                                "E0241",
                                format!(
                                    "cannot assign by index to '{}' of type {} (expected &mut [T], mut [T; N], or mut Vec<T>)",
                                    target, other
                                ),
                                *span,
                            ));
                            None
                        }
                    }
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0208",
                        format!("unknown variable '{}'", target),
                        *span,
                    ));
                    None
                };
                let ity = self.check_expr(index, Some(&Type::Usize));
                if ity != Type::Usize {
                    self.errors.push(Diagnostic::error(
                        "E0219",
                        format!("index must have type usize, found {}", ity),
                        index.span,
                    ));
                }
                if let Some(et) = elem_ty {
                    let vty = self.check_expr(value, Some(&et));
                    self.expect_type(&vty, &et, value.span, "indexed assignment");
                } else {
                    self.check_expr(value, None);
                }
            }
            Stmt::FieldAssign { target, field, value, span } => {
                let fty = if let Some(binding) = self.lookup(target).cloned() {
                    let is_mut_ref = matches!(&binding.ty, Type::MutRef(i) if matches!(**i, Type::Struct(_)));
                    if !binding.mutable && !is_mut_ref {
                        self.errors.push(Diagnostic::error("E0207", format!("cannot mutate field of immutable variable '{}'", target), *span));
                    }
                    let sname_opt = match binding.ty {
                        Type::Struct(s) => Some(s),
                        Type::MutRef(i) => if let Type::Struct(s) = *i { Some(s) } else { None },
                        _ => None,
                    };
                    if let Some(sname) = sname_opt {
                        self.struct_map.get(&sname).and_then(|d| d.fields.iter().find(|f| f.name == *field)).map(|f| f.ty.clone()).or_else(|| {
                            self.errors.push(Diagnostic::error("E0225", format!("struct '{}' has no field '{}'", sname, field), *span));
                            None
                        })
                    } else {
                        self.errors.push(Diagnostic::error("E0226", format!("cannot assign field '{}' on non-struct '{}'", field, target), *span));
                        None
                    }
                } else {
                    self.errors.push(Diagnostic::error("E0208", format!("unknown variable '{}'", target), *span));
                    None
                };
                if let Some(expected) = fty {
                    let vty = self.check_expr(value, Some(&expected));
                    self.expect_type(&vty, &expected, value.span, "field assignment");
                } else {
                    self.check_expr(value, None);
                }
            }
            Stmt::DerefAssign { target, value, span } => {
                let inner_ty = match self.lookup(target).cloned() {
                    Some(b) => match b.ty {
                        Type::MutRef(inner) => Some(*inner),
                        other => { self.errors.push(Diagnostic::error("E0226", format!("cannot deref-assign '*{}' of non-&mut type {}", target, other), *span)); None }
                    },
                    None => { self.errors.push(Diagnostic::error("E0208", format!("unknown variable '{}'", target), *span)); None }
                };
                if let Some(expected) = inner_ty {
                    let vty = self.check_expr(value, Some(&expected));
                    self.expect_type(&vty, &expected, value.span, "deref assignment");
                } else {
                    self.check_expr(value, None);
                }
            }
            Stmt::For {
                var,
                start,
                end,
                invariants,
                body,
                span,
            } => {
                if self.const_map.contains_key(var) {
                    self.errors.push(Diagnostic::error(
                        "E0244",
                        format!("for loop variable '{}' cannot shadow constant '{}'", var, var),
                        *span,
                    ));
                }
                let st = self.check_expr(start, None);
                let et = self.check_expr(end, Some(&st));
                let iter_ty = if matches!(start.kind, crate::ast::ExprKind::IntLit(_)) && et.is_int() {
                    self.expr_types.insert(start.id, et.clone());
                    et.clone()
                } else {
                    st
                };
                if !iter_ty.is_int() || iter_ty != et {
                    self.errors.push(Diagnostic::error(
                        "E0246",
                        format!(
                            "for range requires matching integer bounds, found {} and {}",
                            iter_ty, et
                        ),
                        *span,
                    ));
                }
                self.push_scope();
                self.define(var.clone(), iter_ty, false);
                let prev_spec = self.in_spec;
                self.in_spec = true;
                for inv in invariants {
                    let ty = self.check_expr(inv, Some(&Type::Bool));
                    self.expect_type(&ty, &Type::Bool, inv.span, "for loop invariant");
                }
                self.in_spec = prev_spec;
                self.loop_depth += 1;
                self.check_block(body, Some(&Type::Unit));
                self.loop_depth -= 1;
                self.pop_scope();
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                span,
            } => {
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
                } else if self
                    .current_fn
                    .as_ref()
                    .is_some_and(|f| f.attrs.total && !f.attrs.trusted && !f.attrs.unproved)
                {
                    self.errors.push(Diagnostic::error(
                        "E0210",
                        "while loop in #[total] function must declare a 'decreases { ... }' clause",
                        *span,
                    ));
                }
                self.in_spec = prev_spec;

                self.loop_depth += 1;
                self.check_block(body, Some(&Type::Unit));
                self.loop_depth -= 1;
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
                if self
                    .current_fn
                    .as_ref()
                    .is_some_and(|f| !f.attrs.trusted && !f.attrs.unproved)
                {
                    self.warnings.push(Diagnostic::warning(
                        "W0201",
                        "assume introduces an unproved axiom into a verified function",
                        *span,
                    ));
                }
            }
            Stmt::Break(span) => {
                if self.loop_depth == 0 {
                    self.errors.push(Diagnostic::error(
                        "E0265",
                        "'break' can only be used inside a loop",
                        *span,
                    ));
                }
            }
            Stmt::Continue(span) => {
                if self.loop_depth == 0 {
                    self.errors.push(Diagnostic::error(
                        "E0265",
                        "'continue' can only be used inside a loop",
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
                if !ty.is_numeric()
                    && ty != Type::Bool
                    && ty != Type::Str
                    && ty != Type::String
                {
                    self.errors.push(Diagnostic::error(
                        "E0212",
                        format!(
                            "print supports numeric, bool, &str, and String values, found {}",
                            ty
                        ),
                        expr.span,
                    ));
                }
            }
            Stmt::Expr(expr) => {
                self.check_expr(expr, None);
            }
        }
    }

    pub(crate) fn expect_type(&mut self, found: &Type, expected: &Type, span: Span, ctx: &str) {
        if found != expected {
            self.errors.push(Diagnostic::error(
                "E0238",
                format!(
                    "type mismatch in {}: expected {}, found {}",
                    ctx, expected, found
                ),
                span,
            ));
        }
    }
}

pub(crate) fn block_always_returns(block: &Block) -> bool {
    block.stmts.iter().any(|s| matches!(s, Stmt::Return { .. }))
}
