use std::collections::{HashMap, HashSet};

use crate::ast::{Block, Diagnostic, Expr, ExprKind, Program, Stmt, Type};

pub(crate) fn resolve_type(ty: &mut Type, enums: &HashSet<String>) {
    match ty {
        Type::Slice(inner) | Type::MutSlice(inner) | Type::Array(inner, _) | Type::Vec(inner) => {
            resolve_type(inner, enums);
        }
        Type::Struct(name) if enums.contains(name) => {
            *ty = Type::Enum(name.clone());
        }
        _ => {}
    }
}

fn resolve_block_types(block: &mut Block, enums: &HashSet<String>) {
    for stmt in &mut block.stmts {
        match stmt {
            Stmt::Let { ty: Some(t), value, .. } => {
                resolve_type(t, enums);
                resolve_expr_types(value, enums);
            }
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::IndexAssign { value, .. }
            | Stmt::FieldAssign { value, .. } => {
                resolve_expr_types(value, enums);
            }
            Stmt::For { start, end, body, .. } => {
                resolve_expr_types(start, enums);
                resolve_expr_types(end, enums);
                resolve_block_types(body, enums);
            }
            Stmt::While { cond, body, .. } => {
                resolve_expr_types(cond, enums);
                resolve_block_types(body, enums);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Print { expr: v, .. } | Stmt::Expr(v) => {
                resolve_expr_types(v, enums);
            }
            _ => {}
        }
    }
    if let Some(tail) = &mut block.tail {
        resolve_expr_types(tail, enums);
    }
}

fn resolve_expr_types(expr: &mut Expr, enums: &HashSet<String>) {
    match &mut expr.kind {
        ExprKind::Cast { expr: inner, ty } => {
            resolve_type(ty, enums);
            resolve_expr_types(inner, enums);
        }
        ExprKind::Binary(_, a, b) => {
            resolve_expr_types(a, enums);
            resolve_expr_types(b, enums);
        }
        ExprKind::Unary(_, a)
        | ExprKind::Len(a)
        | ExprKind::Try(a)
        | ExprKind::Ref { expr: a, .. }
        | ExprKind::FieldAccess { base: a, .. } => {
            resolve_expr_types(a, enums);
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            resolve_expr_types(receiver, enums);
            for a in args {
                resolve_expr_types(a, enums);
            }
        }
        ExprKind::Index { base, index } => {
            resolve_expr_types(base, enums);
            resolve_expr_types(index, enums);
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            resolve_expr_types(cond, enums);
            resolve_block_types(then_branch, enums);
            if let Some(eb) = else_branch {
                resolve_block_types(eb, enums);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            resolve_expr_types(scrutinee, enums);
            for arm in arms {
                resolve_expr_types(&mut arm.body, enums);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                resolve_expr_types(a, enums);
            }
        }
        ExprKind::EnumLit { payload: Some(p), .. } => resolve_expr_types(p, enums),
        ExprKind::StructLit { fields, .. } => {
            for (_, e) in fields {
                resolve_expr_types(e, enums);
            }
        }
        _ => {}
    }
}

pub(crate) fn resolve_program_types(program: &mut Program, enums: &HashSet<String>) {
    if enums.is_empty() {
        return;
    }
    for s in &mut program.structs {
        for f in &mut s.fields {
            resolve_type(&mut f.ty, enums);
        }
    }
    for e in &mut program.enums {
        for v in &mut e.variants {
            if let Some(t) = &mut v.payload {
                resolve_type(t, enums);
            }
        }
    }
    for sp in &mut program.specs {
        for p in &mut sp.params {
            resolve_type(&mut p.ty, enums);
        }
        resolve_type(&mut sp.ret_type, enums);
        resolve_expr_types(&mut sp.body, enums);
    }
    for f in &mut program.functions {
        for p in &mut f.params {
            resolve_type(&mut p.ty, enums);
        }
        resolve_type(&mut f.ret_type, enums);
        resolve_block_types(&mut f.body, enums);
    }
}

pub(crate) fn check_mutual_recursion(
    program: &Program,
    call_graph: &HashMap<String, HashSet<String>>,
    errors: &mut Vec<Diagnostic>,
) {
    for f in &program.functions {
        if !f.attrs.total || f.attrs.trusted || f.attrs.unproved {
            continue;
        }
        let mut visited = HashSet::new();
        let mut stack = Vec::new();
        if let Some(callees) = call_graph.get(&f.name) {
            for callee in callees {
                if callee != &f.name && reaches_target(callee, &f.name, call_graph, &mut visited, &mut stack) {
                    errors.push(Diagnostic::error(
                        "E0234",
                        format!(
                            "mutual recursion cycle in #[total] function '{}': {} -> {} -> {}",
                            f.name,
                            f.name,
                            stack.join(" -> "),
                            f.name
                        ),
                        f.span,
                    ));
                    break;
                }
            }
        }
    }
}

fn reaches_target(
    cur: &str,
    target: &str,
    call_graph: &HashMap<String, HashSet<String>>,
    visited: &mut HashSet<String>,
    path: &mut Vec<String>,
) -> bool {
    if !visited.insert(cur.to_string()) {
        return false;
    }
    path.push(cur.to_string());
    if let Some(callees) = call_graph.get(cur) {
        for next in callees {
            if next == target || reaches_target(next, target, call_graph, visited, path) {
                return true;
            }
        }
    }
    path.pop();
    false
}

/// Typecheck built-in method calls (`vec.push`, `vec.pop`, `s.concat`) and `?` try expressions.
pub(crate) fn check_method_call(
    tc: &mut crate::typecheck::TypeChecker,
    receiver: &Expr,
    method: &str,
    args: &[Expr],
    span: crate::ast::Span,
) -> Type {
    let rty = tc.check_expr(receiver, None);
    let check_mut_var = |tc: &mut crate::typecheck::TypeChecker| {
        if let ExprKind::Var(name) = &receiver.kind {
            if let Some(b) = tc.lookup(name) {
                if !b.mutable {
                    tc.errors.push(Diagnostic::error(
                        "E0240",
                        format!("cannot call mutating method '{}' on immutable '{}'", method, name),
                        span,
                    ));
                }
            }
        }
    };
    match (&rty, method) {
        (Type::Vec(elem), "push") => {
            check_mut_var(tc);
            if args.len() != 1 {
                tc.errors.push(Diagnostic::error(
                    "E0237",
                    format!("Vec::push expects 1 argument, got {}", args.len()),
                    span,
                ));
            } else {
                let at = tc.check_expr(&args[0], Some(elem));
                tc.expect_type(&at, elem, args[0].span, "Vec::push argument");
            }
            Type::Unit
        }
        (Type::Vec(elem), "pop") => {
            check_mut_var(tc);
            if !args.is_empty() {
                tc.errors.push(Diagnostic::error(
                    "E0237",
                    format!("Vec::pop expects 0 arguments, got {}", args.len()),
                    span,
                ));
            }
            (**elem).clone()
        }
        (Type::String | Type::Str, "concat") => {
            if args.len() != 1 {
                tc.errors.push(Diagnostic::error(
                    "E0237",
                    format!("concat expects 1 argument, got {}", args.len()),
                    span,
                ));
            } else {
                let at = tc.check_expr(&args[0], Some(&Type::Str));
                if !matches!(at, Type::Str | Type::String) {
                    tc.errors.push(Diagnostic::error(
                        "E0238",
                        format!("concat expects &str or String, found {}", at),
                        args[0].span,
                    ));
                }
            }
            Type::String
        }
        _ => {
            tc.errors.push(Diagnostic::error(
                "E0236",
                format!("no method '{}' on type {}", method, rty),
                span,
            ));
            for a in args {
                tc.check_expr(a, None);
            }
            Type::Unit
        }
    }
}

pub(crate) fn check_builtin_call(
    tc: &mut crate::typecheck::TypeChecker,
    callee: &str,
    args: &[Expr],
    expected: Option<&Type>,
    span: crate::ast::Span,
) -> Option<Type> {
    let check_not_spec = |tc: &mut crate::typecheck::TypeChecker| {
        if tc.in_spec {
            tc.errors.push(Diagnostic::error(
                "E0233",
                format!("runtime built-in '{}' cannot be called inside contracts/specs", callee),
                span,
            ));
        }
    };
    match callee {
        "read_i64" => {
            check_not_spec(tc);
            if !args.is_empty() {
                tc.errors.push(Diagnostic::error("E0237", format!("read_i64 expects 0 args, got {}", args.len()), span));
            }
            Some(Type::I64)
        }
        "vec_new" => {
            check_not_spec(tc);
            if !args.is_empty() {
                tc.errors.push(Diagnostic::error("E0237", format!("vec_new expects 0 args, got {}", args.len()), span));
            }
            if let Some(Type::Vec(elem)) = expected {
                Some(Type::Vec(elem.clone()))
            } else {
                Some(Type::Vec(Box::new(Type::I64)))
            }
        }
        "sqrt_f64" => {
            if args.len() != 1 {
                tc.errors.push(Diagnostic::error("E0237", format!("sqrt_f64 expects 1 arg, got {}", args.len()), span));
            } else {
                let t = tc.check_expr(&args[0], Some(&Type::F64));
                tc.expect_type(&t, &Type::F64, args[0].span, "sqrt_f64 argument");
            }
            Some(Type::F64)
        }
        "str_from" => {
            check_not_spec(tc);
            if args.len() != 1 {
                tc.errors.push(Diagnostic::error("E0237", format!("str_from expects 1 arg, got {}", args.len()), span));
            } else {
                let t = tc.check_expr(&args[0], Some(&Type::Str));
                if !matches!(t, Type::Str | Type::String) {
                    tc.expect_type(&t, &Type::Str, args[0].span, "str_from argument");
                }
            }
            Some(Type::String)
        }
        "str_concat" => {
            check_not_spec(tc);
            if args.len() != 2 {
                tc.errors.push(Diagnostic::error("E0237", format!("str_concat expects 2 args, got {}", args.len()), span));
            } else {
                for a in args {
                    let t = tc.check_expr(a, Some(&Type::Str));
                    if !matches!(t, Type::Str | Type::String) {
                        tc.expect_type(&t, &Type::Str, a.span, "str_concat argument");
                    }
                }
            }
            Some(Type::String)
        }
        "str_len" => {
            check_not_spec(tc);
            if args.len() != 1 {
                tc.errors.push(Diagnostic::error("E0237", format!("str_len expects 1 arg, got {}", args.len()), span));
            } else {
                let t = tc.check_expr(&args[0], Some(&Type::Str));
                if !matches!(t, Type::Str | Type::String) {
                    tc.expect_type(&t, &Type::Str, args[0].span, "str_len argument");
                }
            }
            Some(Type::Usize)
        }
        "read_line" => {
            check_not_spec(tc);
            Some(Type::String)
        }
        "fs_read" => {
            check_not_spec(tc);
            if args.len() == 1 {
                let _ = tc.check_expr(&args[0], Some(&Type::Str));
            } else {
                tc.errors.push(Diagnostic::error("E0237", "fs_read expects 1 path arg", span));
            }
            Some(Type::String)
        }
        "fs_write" => {
            check_not_spec(tc);
            if args.len() == 2 {
                let _ = tc.check_expr(&args[0], Some(&Type::Str));
                let _ = tc.check_expr(&args[1], Some(&Type::Str));
            } else {
                tc.errors.push(Diagnostic::error("E0237", "fs_write expects 2 args (path, data)", span));
            }
            Some(Type::Bool)
        }
        "test_assert" => {
            check_not_spec(tc);
            if args.len() != 1 {
                tc.errors.push(Diagnostic::error("E0237", format!("test_assert/assert! expects 1 bool arg, got {}", args.len()), span));
            } else {
                let t = tc.check_expr(&args[0], Some(&Type::Bool));
                tc.expect_type(&t, &Type::Bool, args[0].span, "assert! argument");
            }
            Some(Type::Unit)
        }
        "assert_eq" => {
            check_not_spec(tc);
            if args.len() != 2 {
                tc.errors.push(Diagnostic::error("E0237", format!("assert_eq! expects 2 args, got {}", args.len()), span));
            } else {
                let lt = tc.check_expr(&args[0], None);
                let rt = tc.check_expr(&args[1], Some(&lt));
                let lt = if matches!(args[0].kind, ExprKind::IntLit(_)) && rt.is_int() {
                    tc.expr_types.insert(args[0].id, rt.clone());
                    rt.clone()
                } else {
                    lt
                };
                if lt != rt {
                    tc.errors.push(Diagnostic::error(
                        "E0238",
                        format!("assert_eq! operands have different types: {} vs {}", lt, rt),
                        span,
                    ));
                }
            }
            Some(Type::Unit)
        }
        _ => None,
    }
}

pub(crate) fn check_try_expr(
    tc: &mut crate::typecheck::TypeChecker,
    inner: &Expr,
    span: crate::ast::Span,
) -> Type {
    let ty = tc.check_expr(inner, None);
    let ename = match &ty {
        Type::Enum(n) => n.clone(),
        other => {
            tc.errors.push(Diagnostic::error(
                "E0251",
                format!("'?' operator requires an enum (Result/Option), found {}", other),
                span,
            ));
            return Type::Unit;
        }
    };
    if let Some(def) = tc.enum_map.get(&ename) {
        if let Some(ok_v) = def.variants.iter().find(|v| v.name == "Ok" || v.name == "Some") {
            return ok_v.payload.clone().unwrap_or(Type::Unit);
        }
    }
    tc.errors.push(Diagnostic::error(
        "E0251",
        format!("'?' operator requires enum '{}' to have an Ok(T) or Some(T) variant", ename),
        span,
    ));
    Type::Unit
}
