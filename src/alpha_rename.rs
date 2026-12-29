use std::collections::{HashMap, HashSet};

use crate::ast::{Block, Expr, ExprKind, MatchPattern, Program, Stmt};

/// Assign unique names to shadowed local bindings (leaving parameters, top-level constants,
/// and the first binding of any local name unchanged so FFI/contracts/counterexamples stay readable).
pub fn alpha_rename_program(program: &mut Program) {
    let const_names: HashSet<String> = program.consts.iter().map(|c| c.name.clone()).collect();

    for sp in &mut program.specs {
        let mut r = Renamer::new(&const_names);
        for p in &sp.params {
            r.seed(&p.name);
        }
        r.rename_expr(&mut sp.body);
    }

    for f in &mut program.functions {
        let mut r = Renamer::new(&const_names);
        for p in &f.params {
            r.seed(&p.name);
        }
        for req in &mut f.requires {
            r.rename_expr(req);
        }
        for ens in &mut f.ensures {
            r.rename_expr(ens);
        }
        if let Some(dec) = &mut f.decreases {
            r.rename_expr(dec);
        }
        r.rename_block(&mut f.body);
    }
}

struct Renamer {
    used: HashSet<String>,
    scopes: Vec<HashMap<String, String>>,
    counter: usize,
}

impl Renamer {
    fn new(consts: &HashSet<String>) -> Self {
        Self {
            used: consts.clone(),
            scopes: vec![HashMap::new()],
            counter: 0,
        }
    }

    fn seed(&mut self, name: &str) {
        self.used.insert(name.to_string());
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name.to_string(), name.to_string());
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn lookup(&self, name: &str) -> String {
        for scope in self.scopes.iter().rev() {
            if let Some(mapped) = scope.get(name) {
                return mapped.clone();
            }
        }
        name.to_string()
    }

    fn bind(&mut self, name: &mut String) {
        let orig = name.clone();
        if self.used.contains(&orig) {
            let unique = loop {
                self.counter += 1;
                let cand = format!("{}__s{}", orig, self.counter);
                if !self.used.contains(&cand) {
                    break cand;
                }
            };
            self.used.insert(unique.clone());
            if let Some(top) = self.scopes.last_mut() {
                top.insert(orig, unique.clone());
            }
            *name = unique;
        } else {
            self.used.insert(orig.clone());
            if let Some(top) = self.scopes.last_mut() {
                top.insert(orig.clone(), orig);
            }
        }
    }

    fn rename_block(&mut self, block: &mut Block) {
        self.push_scope();
        for stmt in &mut block.stmts {
            self.rename_stmt(stmt);
        }
        if let Some(tail) = &mut block.tail {
            self.rename_expr(tail);
        }
        self.pop_scope();
    }

    fn rename_stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                // Evaluate RHS in outer scope before introducing the new binding.
                self.rename_expr(value);
                self.bind(name);
            }
            Stmt::Assign { name, value, .. } => {
                self.rename_expr(value);
                *name = self.lookup(name);
            }
            Stmt::IndexAssign { target, index, value, .. } => {
                self.rename_expr(index);
                self.rename_expr(value);
                *target = self.lookup(target);
            }
            Stmt::FieldAssign { target, value, .. } => {
                self.rename_expr(value);
                *target = self.lookup(target);
            }
            Stmt::DerefAssign { target, value, .. } => {
                self.rename_expr(value);
                *target = self.lookup(target);
            }
            Stmt::For { var, start, end, invariants, body, .. } => {
                self.rename_expr(start);
                self.rename_expr(end);
                self.push_scope();
                self.bind(var);
                for inv in invariants {
                    self.rename_expr(inv);
                }
                self.rename_block(body);
                self.pop_scope();
            }
            Stmt::While { cond, invariants, decreases, body, .. } => {
                self.rename_expr(cond);
                for inv in invariants {
                    self.rename_expr(inv);
                }
                if let Some(dec) = decreases {
                    self.rename_expr(dec);
                }
                self.rename_block(body);
            }
            Stmt::Assert { expr, .. }
            | Stmt::Assume { expr, .. }
            | Stmt::Print { expr, .. }
            | Stmt::Expr(expr) => self.rename_expr(expr),
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.rename_expr(v);
                }
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }

    fn rename_expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::IntLit(_)
            | ExprKind::FloatLit(_)
            | ExprKind::BoolLit(_)
            | ExprKind::StrLit(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Result => {}
            ExprKind::Var(name) => {
                *name = self.lookup(name);
            }
            ExprKind::Ref { expr: inner, .. }
            | ExprKind::Deref(inner)
            | ExprKind::Unary(_, inner)
            | ExprKind::Try(inner)
            | ExprKind::Len(inner)
            | ExprKind::Old(inner)
            | ExprKind::FieldAccess { base: inner, .. }
            | ExprKind::Cast { expr: inner, .. } => self.rename_expr(inner),
            ExprKind::Binary(_, lhs, rhs)
            | ExprKind::Index { base: lhs, index: rhs } => {
                self.rename_expr(lhs);
                self.rename_expr(rhs);
            }
            ExprKind::If { cond, then_branch, else_branch } => {
                self.rename_expr(cond);
                self.rename_block(then_branch);
                if let Some(eb) = else_branch {
                    self.rename_block(eb);
                }
            }
            ExprKind::EnumLit { payload, .. } => {
                if let Some(p) = payload {
                    self.rename_expr(p);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.rename_expr(scrutinee);
                for arm in arms {
                    self.push_scope();
                    if let MatchPattern::Variant { binding: Some(b), .. } = &mut arm.pattern {
                        self.bind(b);
                    }
                    self.rename_expr(&mut arm.body);
                    self.pop_scope();
                }
            }
            ExprKind::Forall { var, lo, hi, body } | ExprKind::Exists { var, lo, hi, body } => {
                self.rename_expr(lo);
                self.rename_expr(hi);
                self.push_scope();
                self.bind(var);
                self.rename_expr(body);
                self.pop_scope();
            }
            ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
                for a in args {
                    self.rename_expr(a);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.rename_expr(receiver);
                for a in args {
                    self.rename_expr(a);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, val) in fields {
                    self.rename_expr(val);
                }
            }
        }
    }
}
