use std::collections::{HashMap, HashSet};

use crate::ast::{Block, CheckedProgram, Diagnostic, Expr, ExprKind, Function, Stmt, Type};

/// Lightweight ownership & borrow checker run after typechecking:
/// - Tracks move-only values (`Vec<T>`, `String`) and rejects use-after-move (`E0260`).
/// - Rejects mutable aliasing when passing the same variable twice as `&mut [T]` (`E0261`).
pub fn check_borrows(checked: &CheckedProgram) -> Vec<Diagnostic> {
    let mut checker = BorrowChecker {
        checked,
        errors: Vec::new(),
        var_types: HashMap::new(),
        moved: HashSet::new(),
        scopes: Vec::new(),
        terminated: false,
    };
    for f in &checked.program.functions {
        checker.check_fn(f);
    }
    checker.errors
}

struct BorrowChecker<'a> {
    checked: &'a CheckedProgram,
    errors: Vec<Diagnostic>,
    var_types: HashMap<String, Type>,
    moved: HashSet<String>,
    scopes: Vec<HashMap<String, (Option<Type>, bool)>>,
    terminated: bool,
}

impl<'a> BorrowChecker<'a> {
    fn check_fn(&mut self, f: &Function) {
        self.var_types.clear();
        self.moved.clear();
        self.scopes.clear();
        self.terminated = false;
        for p in &f.params {
            self.var_types.insert(p.name.clone(), p.ty.clone());
        }
        self.check_block(&f.body);
    }

    fn check_block(&mut self, block: &Block) {
        self.scopes.push(HashMap::new());
        for stmt in &block.stmts {
            if self.terminated {
                break;
            }
            self.check_stmt(stmt);
        }
        if !self.terminated {
            if let Some(tail) = &block.tail {
                self.check_expr(tail, false);
            }
        }
        if let Some(frame) = self.scopes.pop() {
            for (name, (old_ty, was_moved)) in frame {
                if let Some(t) = old_ty {
                    self.var_types.insert(name.clone(), t);
                } else {
                    self.var_types.remove(&name);
                }
                if was_moved {
                    self.moved.insert(name);
                } else {
                    self.moved.remove(&name);
                }
            }
        }
    }

    fn check_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, value, span, .. } => {
                if matches!(value.kind, ExprKind::Ref { mutable: true, .. }) {
                    self.errors.push(Diagnostic::error(
                        "E0262",
                        "storing a mutable reference '&mut' in a local variable is not supported; pass '&mut' directly to function calls",
                        *span,
                    ));
                }
                // Binding a move-only variable moves the RHS variable if it's a Var.
                let is_move = self.checked.expr_type(value).is_owned_move();
                self.check_expr(value, is_move);
                if let Some(frame) = self.scopes.last_mut() {
                    frame
                        .entry(name.clone())
                        .or_insert_with(|| (self.var_types.get(name).cloned(), self.moved.contains(name)));
                }
                self.var_types
                    .insert(name.clone(), self.checked.expr_type(value).clone());
                self.moved.remove(name);
            }
            Stmt::Assign { name, value, span } => {
                if matches!(value.kind, ExprKind::Ref { mutable: true, .. }) {
                    self.errors.push(Diagnostic::error(
                        "E0262",
                        "storing a mutable reference '&mut' in a local variable is not supported; pass '&mut' directly to function calls",
                        *span,
                    ));
                }
                let is_move = self.checked.expr_type(value).is_owned_move();
                self.check_expr(value, is_move);
                self.moved.remove(name);
            }
            Stmt::IndexAssign { target, index, value, span } => {
                if self.moved.contains(target) {
                    self.errors.push(Diagnostic::error(
                        "E0260",
                        format!("use of moved value '{}'", target),
                        *span,
                    ));
                }
                self.check_expr(index, false);
                self.check_expr(value, false);
            }
            Stmt::FieldAssign { target, value, span, .. } => {
                if self.moved.contains(target) {
                    self.errors.push(Diagnostic::error(
                        "E0260",
                        format!("use of moved value '{}'", target),
                        *span,
                    ));
                }
                self.check_expr(value, false);
            }
            Stmt::For { start, end, body, .. } => {
                self.check_expr(start, false);
                self.check_expr(end, false);
                let before = self.moved.clone();
                let saved_term = self.terminated;
                self.check_block(body);
                if !self.terminated && self.moved != before {
                    // Second pass detects use-after-move across loop iterations.
                    self.check_block(body);
                }
                self.terminated = saved_term;
            }
            Stmt::While { cond, body, .. } => {
                self.check_expr(cond, false);
                let before = self.moved.clone();
                let saved_term = self.terminated;
                self.check_block(body);
                if !self.terminated && self.moved != before {
                    // Second pass detects use-after-move across loop iterations.
                    self.check_block(body);
                }
                self.terminated = saved_term;
            }
            Stmt::Return { value: Some(v), .. } => {
                let is_move = self.checked.expr_type(v).is_owned_move();
                self.check_expr(v, is_move);
                self.terminated = true;
            }
            Stmt::Print { expr, .. } | Stmt::Expr(expr) => {
                self.check_expr(expr, false);
            }
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Return { value: None, .. } => {
                self.terminated = true;
            }
            Stmt::Assert { .. } | Stmt::Assume { .. } => {}
        }
    }

    fn check_expr(&mut self, expr: &Expr, move_var: bool) {
        match &expr.kind {
            ExprKind::Var(name) => {
                if self.moved.contains(name) {
                    self.errors.push(Diagnostic::error(
                        "E0260",
                        format!("use of moved value '{}'", name),
                        expr.span,
                    ));
                } else if move_var
                    && self.var_types.get(name).is_some_and(|t| t.is_owned_move())
                {
                    self.moved.insert(name.clone());
                }
            }
            ExprKind::Call { callee, args } => {
                let fn_def = self.checked.fn_map.get(callee).cloned();
                let mut mut_borrowed: HashSet<String> = HashSet::new();
                let mut shared_borrowed: HashSet<String> = HashSet::new();
                for (i, a) in args.iter().enumerate() {
                    let param_ty = fn_def.as_ref().and_then(|f| f.params.get(i)).map(|p| &p.ty);
                    let is_mut_slice = matches!(param_ty, Some(Type::MutSlice(_)));
                    let is_shared_borrow = matches!(param_ty, Some(Type::Slice(_)))
                        || matches!(&a.kind, ExprKind::Ref { mutable: false, .. });
                    let is_owned_param = param_ty.is_some_and(|t| t.is_owned_move());

                    if is_mut_slice {
                        if let Some(v) = crate::formula::extract_root_var(a) {
                            if !mut_borrowed.insert(v.clone()) || shared_borrowed.contains(&v) {
                                self.errors.push(Diagnostic::error(
                                    "E0261",
                                    format!(
                                        "cannot borrow '{}' as &mut while already borrowed in call to '{}'",
                                        v, callee
                                    ),
                                    a.span,
                                ));
                            }
                        }
                    } else if is_shared_borrow {
                        if let Some(v) = crate::formula::extract_root_var(a) {
                            if mut_borrowed.contains(&v) {
                                self.errors.push(Diagnostic::error(
                                    "E0261",
                                    format!(
                                        "cannot borrow '{}' as immutable while borrowed as &mut in call to '{}'",
                                        v, callee
                                    ),
                                    a.span,
                                ));
                            }
                            shared_borrowed.insert(v);
                        }
                    }
                    self.check_expr(a, is_owned_param);
                }
            }
            ExprKind::MethodCall { receiver, method, args } => {
                // `.push()`, `.pop()`, `.concat()` borrow receiver; don't move it.
                let _ = method;
                self.check_expr(receiver, false);
                for a in args {
                    self.check_expr(a, false);
                }
            }
            ExprKind::Binary(_, a, b) => {
                self.check_expr(a, false);
                self.check_expr(b, false);
            }
            ExprKind::Unary(_, a)
            | ExprKind::Len(a)
            | ExprKind::Try(a)
            | ExprKind::Ref { expr: a, .. }
            | ExprKind::Cast { expr: a, .. }
            | ExprKind::FieldAccess { base: a, .. } => {
                self.check_expr(a, false);
            }
            ExprKind::Index { base, index } => {
                self.check_expr(base, false);
                self.check_expr(index, false);
            }
            ExprKind::If { cond, then_branch, else_branch } => {
                self.check_expr(cond, false);
                let base = self.moved.clone();
                let base_term = self.terminated;

                self.terminated = base_term;
                self.check_block(then_branch);
                let then_moved = self.moved.clone();
                let then_term = self.terminated;

                self.moved = base.clone();
                self.terminated = base_term;
                if let Some(eb) = else_branch {
                    self.check_block(eb);
                }
                let else_moved = self.moved.clone();
                let else_term = self.terminated;

                match (then_term, else_term) {
                    (true, true) => {
                        self.moved = base;
                        self.terminated = true;
                    }
                    (true, false) => {
                        self.moved = else_moved;
                        self.terminated = false;
                    }
                    (false, true) => {
                        self.moved = then_moved;
                        self.terminated = false;
                    }
                    (false, false) => {
                        self.moved = then_moved;
                        for k in else_moved {
                            self.moved.insert(k);
                        }
                        self.terminated = false;
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.check_expr(scrutinee, false);
                let base = self.moved.clone();
                let base_term = self.terminated;
                let mut union: HashSet<String> = HashSet::new();
                let mut any_live = false;
                for arm in arms {
                    self.moved = base.clone();
                    self.terminated = base_term;
                    self.check_expr(&arm.body, false);
                    if !self.terminated {
                        any_live = true;
                        for k in &self.moved {
                            union.insert(k.clone());
                        }
                    }
                }
                if any_live {
                    self.moved = union;
                    self.terminated = false;
                } else {
                    self.moved = base;
                    self.terminated = true;
                }
            }
            ExprKind::ArrayLit(es) => {
                for e in es {
                    self.check_expr(e, false);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, e) in fields {
                    self.check_expr(e, false);
                }
            }
            ExprKind::EnumLit { payload: Some(p), .. } => {
                self.check_expr(p, false);
            }
            _ => {}
        }
    }
}
