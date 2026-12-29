use std::collections::BTreeSet;

use crate::ast::{Block, Expr, ExprKind, Span, Stmt};
use crate::formula::{collect_modified_in_expr, collect_modified_vars, Formula, SymVal, Term, VcKind};
use crate::vcgen::VcGen;

pub(crate) struct LoopCtx {
    pub(crate) invariants: Vec<Expr>,
    pub(crate) decreases: Option<Expr>,
    pub(crate) dec_before: Option<Term>,
    pub(crate) for_next: Option<(String, Term)>,
    pub(crate) loop_scope_depth: usize,
}

impl<'a> VcGen<'a> {
    pub(crate) fn exec_for(
        &mut self,
        var: &str,
        start: &Expr,
        end: &Expr,
        invariants: &[Expr],
        body: &Block,
    ) {
        let s = self.eval_term(start, true);
        let e = self.eval_term(end, true);
        let iter_ty = self.checked.expr_type(start).clone();

        // 1. Invariants hold on entry when s <= e
        let prev_var = self.env.insert(var.to_string(), SymVal::Int(s.clone()));
        let prev_ty = self.var_types.insert(var.to_string(), iter_ty.clone());
        let saved_pcs_init = self.path_conds.clone();
        self.path_conds.push(Formula::Le(s.clone(), e.clone()));
        for inv in invariants {
            let goal = self.eval_formula(inv, false);
            self.emit(
                VcKind::LoopInvariantInit,
                "for loop invariant holds on entry",
                inv.span,
                goal,
            );
        }
        self.path_conds = saved_pcs_init;

        let mut modified = BTreeSet::new();
        collect_modified_vars(self.checked, body, &mut modified);
        let modified: Vec<String> = modified
            .into_iter()
            .filter(|v| v != var && self.env.contains_key(v))
            .collect();

        // 2. Arbitrary iteration: s <= i < e, invariants hold
        let saved_env = self.env.clone();
        let saved_pcs = self.path_conds.clone();
        let saved_term = self.terminated;

        for mv in &modified {
            if let Some(ty) = self.var_types.get(mv).cloned() {
                self.havoc_preserving_seq_len("for", mv, &ty);
            }
        }
        let i_sym = self.fresh_sym(&format!("iter_{}", var), &iter_ty).into_term();
        self.path_conds.push(Formula::Ge(i_sym.clone(), s.clone()));
        self.path_conds.push(Formula::Lt(i_sym.clone(), e.clone()));
        self.env.insert(var.to_string(), SymVal::Int(i_sym.clone()));
        for inv in invariants {
            let f = self.eval_formula(inv, false);
            self.path_conds.push(f);
        }

        self.loop_stack.push(LoopCtx {
            invariants: invariants.to_vec(),
            decreases: None,
            dec_before: None,
            for_next: Some((var.to_string(), Term::add(i_sym.clone(), Term::Int(1)))),
            loop_scope_depth: self.scope_shadows.len(),
        });
        let _ = self.eval_block(body);
        self.loop_stack.pop();

        if !self.terminated {
            self.env
                .insert(var.to_string(), SymVal::Int(Term::add(i_sym, Term::Int(1))));
            for inv in invariants {
                let goal = self.eval_formula(inv, false);
                self.emit(
                    VcKind::LoopInvariantPreserved,
                    "for loop invariant is preserved",
                    inv.span,
                    goal,
                );
            }
        }

        // 3. Post-loop: restore, havoc modified vars, assume invariants at var = end if s <= e
        self.env = saved_env;
        self.path_conds = saved_pcs;
        self.terminated = saved_term;
        for mv in &modified {
            if let Some(ty) = self.var_types.get(mv).cloned() {
                self.havoc_preserving_seq_len("postfor", mv, &ty);
            }
        }
        let has_break = block_has_break(body);
        if has_break {
            let brk_sym = self.fresh_sym(&format!("break_{}", var), &iter_ty);
            self.env.insert(var.to_string(), brk_sym);
        } else {
            self.env.insert(var.to_string(), SymVal::Int(e.clone()));
        }
        let mut post_invs = Vec::new();
        for inv in invariants {
            post_invs.push(self.eval_formula(inv, false));
        }
        if !post_invs.is_empty() {
            self.path_conds.push(Formula::implies(
                Formula::Le(s, e),
                Formula::and_all(post_invs),
            ));
        }
        if let Some(old) = prev_var {
            self.env.insert(var.to_string(), old);
        } else {
            self.env.remove(var);
        }
        if let Some(old_t) = prev_ty {
            self.var_types.insert(var.to_string(), old_t);
        } else {
            self.var_types.remove(var);
        }
    }

    pub(crate) fn exec_while(
        &mut self,
        cond: &Expr,
        invariants: &[Expr],
        decreases: Option<&Expr>,
        body: &Block,
        _span: Span,
    ) {
        // 1. Invariants hold on entry
        for inv in invariants {
            let goal = self.eval_formula(inv, false);
            self.emit(
                VcKind::LoopInvariantInit,
                "loop invariant holds on entry",
                inv.span,
                goal,
            );
        }

        let mut modified = BTreeSet::new();
        let mut cond_mods = BTreeSet::new();
        collect_modified_in_expr(self.checked, cond, &mut cond_mods);
        collect_modified_vars(self.checked, body, &mut modified);
        modified.extend(cond_mods.iter().cloned());
        let modified: Vec<String> = modified
            .into_iter()
            .filter(|v| self.env.contains_key(v))
            .collect();
        let cond_mods: Vec<String> = cond_mods
            .into_iter()
            .filter(|v| self.env.contains_key(v))
            .collect();

        // 2. Arbitrary iteration state
        let saved_env = self.env.clone();
        let saved_pcs = self.path_conds.clone();
        let saved_term = self.terminated;

        for var in &modified {
            if let Some(ty) = self.var_types.get(var).cloned() {
                self.havoc_preserving_seq_len("loop", var, &ty);
            }
        }
        for inv in invariants {
            let f = self.eval_formula(inv, false);
            self.path_conds.push(f);
        }
        let cond_f = self.eval_formula(cond, true);
        self.path_conds.push(cond_f);

        let dec_before = decreases.map(|d| {
            let t = self.eval_term(d, false);
            self.emit(
                VcKind::LoopTerminationNonNeg,
                "decreases measure is non-negative",
                d.span,
                Formula::Ge(t.clone(), Term::Int(0)),
            );
            t
        });

        self.loop_stack.push(LoopCtx {
            invariants: invariants.to_vec(),
            decreases: decreases.cloned(),
            dec_before: dec_before.clone(),
            for_next: None,
            loop_scope_depth: self.scope_shadows.len(),
        });
        let _ = self.eval_block(body);
        self.loop_stack.pop();

        if !self.terminated {
            for inv in invariants {
                let goal = self.eval_formula(inv, false);
                self.emit(
                    VcKind::LoopInvariantPreserved,
                    "loop invariant is preserved",
                    inv.span,
                    goal,
                );
            }
            if let (Some(d), Some(before)) = (decreases, dec_before) {
                let after = self.eval_term(d, false);
                self.emit(
                    VcKind::LoopTerminationDecreases,
                    "decreases measure strictly decreases",
                    d.span,
                    Formula::Lt(after, before),
                );
            }
        }

        // 3. Post-loop state
        self.env = saved_env;
        self.path_conds = saved_pcs;
        self.terminated = saved_term;
        for var in &modified {
            if let Some(ty) = self.var_types.get(var).cloned() {
                self.havoc_preserving_seq_len("post", var, &ty);
            }
        }
        for inv in invariants {
            let f = self.eval_formula(inv, false);
            self.path_conds.push(f);
        }
        if !block_has_break(body) {
            let exit_cond = self.eval_formula(cond, false);
            self.path_conds.push(Formula::not(exit_cond));
        } else if !cond_mods.is_empty() {
            // Loop may exit via `break` or after a side-effecting `cond` (e.g. `v.pop()`).
            for var in &cond_mods {
                if let Some(ty) = self.var_types.get(var).cloned() {
                    let fresh = self.fresh_sym(&format!("exit_{}", var), &ty);
                    self.env.insert(var.clone(), fresh);
                }
            }
        }
    }
}

fn block_has_break(block: &Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Break(_) => return true,
            Stmt::Continue(_) => {}
            Stmt::Let { value, .. } | Stmt::Assign { value, .. } | Stmt::FieldAssign { value, .. } | Stmt::DerefAssign { value, .. } => {
                if expr_has_break(value) {
                    return true;
                }
            }
            Stmt::IndexAssign { index, value, .. } => {
                if expr_has_break(index) || expr_has_break(value) {
                    return true;
                }
            }
            Stmt::For { start, end, .. } => {
                // Do not recurse into inner loop body; its `break` only breaks the inner loop.
                if expr_has_break(start) || expr_has_break(end) {
                    return true;
                }
            }
            Stmt::While { cond, .. } => {
                if expr_has_break(cond) {
                    return true;
                }
            }
            Stmt::Return { value, .. } => {
                if value.as_ref().is_some_and(expr_has_break) {
                    return true;
                }
            }
            Stmt::Print { expr, .. }
            | Stmt::Assert { expr, .. }
            | Stmt::Assume { expr, .. }
            | Stmt::Expr(expr) => {
                if expr_has_break(expr) {
                    return true;
                }
            }
        }
    }
    block.tail.as_ref().is_some_and(|t| expr_has_break(t))
}

fn expr_has_break(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Var(_)
        | ExprKind::Result => false,
        ExprKind::Unary(_, inner)
        | ExprKind::Ref { expr: inner, .. }
        | ExprKind::Len(inner)
        | ExprKind::Try(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::FieldAccess { base: inner, .. } => expr_has_break(inner),
        ExprKind::Binary(_, lhs, rhs) => expr_has_break(lhs) || expr_has_break(rhs),
        ExprKind::Index { base, index } => expr_has_break(base) || expr_has_break(index),
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_has_break(cond)
                || block_has_break(then_branch)
                || else_branch.as_ref().is_some_and(block_has_break)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_has_break(scrutinee) || arms.iter().any(|a| expr_has_break(&a.body))
        }
        ExprKind::Call { args, .. } => args.iter().any(expr_has_break),
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_has_break(receiver) || args.iter().any(expr_has_break)
        }
        ExprKind::ArrayLit(elems) => elems.iter().any(expr_has_break),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_has_break(e)),
        ExprKind::EnumLit { payload, .. } => payload.as_ref().is_some_and(|p| expr_has_break(p)),
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            expr_has_break(lo) || expr_has_break(hi) || expr_has_break(body)
        }
        ExprKind::Old(inner) | ExprKind::Deref(inner) => expr_has_break(inner),
    }
}
