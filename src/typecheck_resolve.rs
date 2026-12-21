use std::collections::{HashMap, HashSet};

use crate::ast::{Block, Diagnostic, Expr, ExprKind, Program, Stmt, Type};

pub(crate) fn resolve_type(ty: &mut Type, enums: &HashSet<String>) {
    match ty {
        Type::Slice(inner) | Type::MutSlice(inner) | Type::Array(inner, _) => {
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
        ExprKind::Unary(_, a) | ExprKind::Len(a) | ExprKind::FieldAccess { base: a, .. } => {
            resolve_expr_types(a, enums);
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
