use crate::ast::{Block, Expr, ExprKind, Stmt};

/// Exhaustive immutable AST visitor (no `_ => {}` wildcard arms so new AST variants fail to compile
/// until handled everywhere).
pub fn walk_block(block: &Block, f: &mut impl FnMut(&Expr)) {
    for stmt in &block.stmts {
        walk_stmt(stmt, f);
    }
    if let Some(tail) = &block.tail {
        walk_expr(tail, f);
    }
}

pub fn walk_stmt(stmt: &Stmt, f: &mut impl FnMut(&Expr)) {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::Assign { value, .. }
        | Stmt::FieldAssign { value, .. }
        | Stmt::DerefAssign { value, .. } => walk_expr(value, f),
        Stmt::IndexAssign { index, value, .. } => {
            walk_expr(index, f);
            walk_expr(value, f);
        }
        Stmt::For { start, end, invariants, body, .. } => {
            walk_expr(start, f);
            walk_expr(end, f);
            for inv in invariants {
                walk_expr(inv, f);
            }
            walk_block(body, f);
        }
        Stmt::While { cond, invariants, decreases, body, .. } => {
            walk_expr(cond, f);
            for inv in invariants {
                walk_expr(inv, f);
            }
            if let Some(dec) = decreases {
                walk_expr(dec, f);
            }
            walk_block(body, f);
        }
        Stmt::Assert { expr, .. }
        | Stmt::Assume { expr, .. }
        | Stmt::Print { expr, .. }
        | Stmt::Expr(expr) => walk_expr(expr, f),
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                walk_expr(v, f);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

pub fn walk_expr(expr: &Expr, f: &mut impl FnMut(&Expr)) {
    f(expr);
    match &expr.kind {
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Var(_)
        | ExprKind::Result => {}
        ExprKind::Ref { expr: inner, .. }
        | ExprKind::Deref(inner)
        | ExprKind::Unary(_, inner)
        | ExprKind::Try(inner)
        | ExprKind::Len(inner)
        | ExprKind::Old(inner)
        | ExprKind::FieldAccess { base: inner, .. }
        | ExprKind::Cast { expr: inner, .. } => walk_expr(inner, f),
        ExprKind::Binary(_, lhs, rhs)
        | ExprKind::Index { base: lhs, index: rhs } => {
            walk_expr(lhs, f);
            walk_expr(rhs, f);
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            walk_expr(cond, f);
            walk_block(then_branch, f);
            if let Some(eb) = else_branch {
                walk_block(eb, f);
            }
        }
        ExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                walk_expr(p, f);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr(scrutinee, f);
            for arm in arms {
                walk_expr(&arm.body, f);
            }
        }
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            walk_expr(lo, f);
            walk_expr(hi, f);
            walk_expr(body, f);
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                walk_expr(a, f);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            walk_expr(receiver, f);
            for a in args {
                walk_expr(a, f);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, val) in fields {
                walk_expr(val, f);
            }
        }
    }
}

/// Exhaustive mutable AST visitor (no `_ => {}` wildcard arms).
pub fn walk_block_mut(block: &mut Block, f: &mut impl FnMut(&mut Expr)) {
    for stmt in &mut block.stmts {
        walk_stmt_mut(stmt, f);
    }
    if let Some(tail) = &mut block.tail {
        walk_expr_mut(tail, f);
    }
}

pub fn walk_stmt_mut(stmt: &mut Stmt, f: &mut impl FnMut(&mut Expr)) {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::Assign { value, .. }
        | Stmt::FieldAssign { value, .. }
        | Stmt::DerefAssign { value, .. } => walk_expr_mut(value, f),
        Stmt::IndexAssign { index, value, .. } => {
            walk_expr_mut(index, f);
            walk_expr_mut(value, f);
        }
        Stmt::For { start, end, invariants, body, .. } => {
            walk_expr_mut(start, f);
            walk_expr_mut(end, f);
            for inv in invariants {
                walk_expr_mut(inv, f);
            }
            walk_block_mut(body, f);
        }
        Stmt::While { cond, invariants, decreases, body, .. } => {
            walk_expr_mut(cond, f);
            for inv in invariants {
                walk_expr_mut(inv, f);
            }
            if let Some(dec) = decreases {
                walk_expr_mut(dec, f);
            }
            walk_block_mut(body, f);
        }
        Stmt::Assert { expr, .. }
        | Stmt::Assume { expr, .. }
        | Stmt::Print { expr, .. }
        | Stmt::Expr(expr) => walk_expr_mut(expr, f),
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                walk_expr_mut(v, f);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

pub fn walk_expr_mut(expr: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
    f(expr);
    match &mut expr.kind {
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Var(_)
        | ExprKind::Result => {}
        ExprKind::Ref { expr: inner, .. }
        | ExprKind::Deref(inner)
        | ExprKind::Unary(_, inner)
        | ExprKind::Try(inner)
        | ExprKind::Len(inner)
        | ExprKind::Old(inner)
        | ExprKind::FieldAccess { base: inner, .. }
        | ExprKind::Cast { expr: inner, .. } => walk_expr_mut(inner, f),
        ExprKind::Binary(_, lhs, rhs)
        | ExprKind::Index { base: lhs, index: rhs } => {
            walk_expr_mut(lhs, f);
            walk_expr_mut(rhs, f);
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            walk_expr_mut(cond, f);
            walk_block_mut(then_branch, f);
            if let Some(eb) = else_branch {
                walk_block_mut(eb, f);
            }
        }
        ExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                walk_expr_mut(p, f);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr_mut(scrutinee, f);
            for arm in arms {
                walk_expr_mut(&mut arm.body, f);
            }
        }
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            walk_expr_mut(lo, f);
            walk_expr_mut(hi, f);
            walk_expr_mut(body, f);
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                walk_expr_mut(a, f);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            walk_expr_mut(receiver, f);
            for a in args {
                walk_expr_mut(a, f);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, val) in fields {
                walk_expr_mut(val, f);
            }
        }
    }
}

/// Strictly O(N) mutable AST visitor invoking `on_stmt` before each `Stmt` and `on_expr` before each `Expr`.
pub fn walk_block_stmts_mut(
    block: &mut Block,
    on_stmt: &mut impl FnMut(&mut Stmt),
    on_expr: &mut impl FnMut(&mut Expr),
) {
    for stmt in &mut block.stmts {
        on_stmt(stmt);
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::DerefAssign { value, .. } => walk_expr_stmts_mut(value, on_stmt, on_expr),
            Stmt::IndexAssign { index, value, .. } => {
                walk_expr_stmts_mut(index, on_stmt, on_expr);
                walk_expr_stmts_mut(value, on_stmt, on_expr);
            }
            Stmt::For { start, end, invariants, body, .. } => {
                walk_expr_stmts_mut(start, on_stmt, on_expr);
                walk_expr_stmts_mut(end, on_stmt, on_expr);
                for inv in invariants { walk_expr_stmts_mut(inv, on_stmt, on_expr); }
                walk_block_stmts_mut(body, on_stmt, on_expr);
            }
            Stmt::While { cond, invariants, decreases, body, .. } => {
                walk_expr_stmts_mut(cond, on_stmt, on_expr);
                for inv in invariants { walk_expr_stmts_mut(inv, on_stmt, on_expr); }
                if let Some(dec) = decreases { walk_expr_stmts_mut(dec, on_stmt, on_expr); }
                walk_block_stmts_mut(body, on_stmt, on_expr);
            }
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } | Stmt::Print { expr, .. } | Stmt::Expr(expr) => {
                walk_expr_stmts_mut(expr, on_stmt, on_expr);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value { walk_expr_stmts_mut(v, on_stmt, on_expr); }
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
    if let Some(tail) = &mut block.tail {
        walk_expr_stmts_mut(tail, on_stmt, on_expr);
    }
}

fn walk_expr_stmts_mut(
    expr: &mut Expr,
    on_stmt: &mut impl FnMut(&mut Stmt),
    on_expr: &mut impl FnMut(&mut Expr),
) {
    on_expr(expr);
    match &mut expr.kind {
        ExprKind::IntLit(_) | ExprKind::FloatLit(_) | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_) | ExprKind::ByteStr(_) | ExprKind::Var(_) | ExprKind::Result => {}
        ExprKind::Ref { expr: i, .. } | ExprKind::Deref(i) | ExprKind::Unary(_, i) | ExprKind::Try(i)
        | ExprKind::Len(i) | ExprKind::Old(i) | ExprKind::FieldAccess { base: i, .. } | ExprKind::Cast { expr: i, .. } => {
            walk_expr_stmts_mut(i, on_stmt, on_expr);
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index { base: a, index: b } => {
            walk_expr_stmts_mut(a, on_stmt, on_expr);
            walk_expr_stmts_mut(b, on_stmt, on_expr);
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            walk_expr_stmts_mut(cond, on_stmt, on_expr);
            walk_block_stmts_mut(then_branch, on_stmt, on_expr);
            if let Some(eb) = else_branch { walk_block_stmts_mut(eb, on_stmt, on_expr); }
        }
        ExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload { walk_expr_stmts_mut(p, on_stmt, on_expr); }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr_stmts_mut(scrutinee, on_stmt, on_expr);
            for arm in arms { walk_expr_stmts_mut(&mut arm.body, on_stmt, on_expr); }
        }
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            walk_expr_stmts_mut(lo, on_stmt, on_expr);
            walk_expr_stmts_mut(hi, on_stmt, on_expr);
            walk_expr_stmts_mut(body, on_stmt, on_expr);
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args { walk_expr_stmts_mut(a, on_stmt, on_expr); }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            walk_expr_stmts_mut(receiver, on_stmt, on_expr);
            for a in args { walk_expr_stmts_mut(a, on_stmt, on_expr); }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields { walk_expr_stmts_mut(v, on_stmt, on_expr); }
        }
    }
}
