use std::collections::BTreeMap;

use crate::ast::{
    BinOp, Block, CheckedProgram, Expr, ExprKind, Function, Span, Stmt, Type,
};
use crate::formula::{Formula, Term, VcKind, VerificationCondition};
use crate::interp::{eval_call, Value};
use crate::proptest::{fmt_value, sample_valid_inputs};
use crate::prover::{prove_vc, ProofOutcome, SolverMode};
use crate::vcgen::{extract_fn_contract_formulas, generate_vcs};

#[derive(Debug, Clone)]
pub enum UniquenessStatus {
    OneLiner,
    Couplet { witness: Vec<(String, String)> },
    Unknown(String),
}

#[derive(Debug, Clone)]
pub struct UniquenessFinding {
    pub function: String,
    pub line: usize,
    pub col: usize,
    pub status: UniquenessStatus,
}

#[derive(Debug, Clone)]
pub struct SurvivingMutant {
    pub function: String,
    pub mutation_id: String,
    pub description: String,
    pub line: usize,
    pub col: usize,
    pub witness: Option<String>,
}

#[derive(Debug, Clone, Default)]
pub struct MutationReport {
    pub functions_tested: usize,
    pub total_mutants: usize,
    pub killed: usize,
    pub equivalent_skipped: usize,
    pub survived: Vec<SurvivingMutant>,
}

#[derive(Debug, Clone)]
pub struct TrojanFinding {
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub codepoint: u32,
    pub description: &'static str,
}

fn rename_var_in_term(t: &Term, from: &str, to: &str) -> Term {
    match t {
        Term::Int(n) => Term::Int(*n),
        Term::Var(v) => Term::Var(if v == from { to.to_string() } else { v.clone() }),
        Term::Add(a, b) => Term::add(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Term::Sub(a, b) => Term::sub(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Term::Mul(a, b) => Term::mul(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Term::Div(a, b) => Term::div(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Term::Mod(a, b) => Term::rem(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Term::Neg(a) => Term::neg(rename_var_in_term(a, from, to)),
        Term::Len(a) => Term::Len(Box::new(rename_var_in_term(a, from, to))),
        Term::Field(a, f) => Term::Field(Box::new(rename_var_in_term(a, from, to)), f.clone()),
        Term::Select(a, i) => Term::Select(
            Box::new(rename_var_in_term(a, from, to)),
            Box::new(rename_var_in_term(i, from, to)),
        ),
        Term::Store(a, i, v) => Term::Store(
            Box::new(rename_var_in_term(a, from, to)),
            Box::new(rename_var_in_term(i, from, to)),
            Box::new(rename_var_in_term(v, from, to)),
        ),
        Term::Tag(a) => Term::Tag(Box::new(rename_var_in_term(a, from, to))),
        Term::Payload(a) => Term::Payload(Box::new(rename_var_in_term(a, from, to))),
        Term::Ite(c, a, b) => Term::Ite(
            Box::new(rename_var_in_formula(c, from, to)),
            Box::new(rename_var_in_term(a, from, to)),
            Box::new(rename_var_in_term(b, from, to)),
        ),
        Term::App(n, args) => {
            Term::App(n.clone(), args.iter().map(|a| rename_var_in_term(a, from, to)).collect())
        }
    }
}

fn rename_var_in_formula(f: &Formula, from: &str, to: &str) -> Formula {
    match f {
        Formula::Bool(b) => Formula::Bool(*b),
        Formula::Atom(a) => Formula::Atom(if a == from { to.to_string() } else { a.clone() }),
        Formula::Eq(a, b) => Formula::Eq(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Formula::Ne(a, b) => Formula::Ne(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Formula::Lt(a, b) => Formula::Lt(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Formula::Le(a, b) => Formula::Le(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Formula::Gt(a, b) => Formula::Gt(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Formula::Ge(a, b) => Formula::Ge(rename_var_in_term(a, from, to), rename_var_in_term(b, from, to)),
        Formula::Not(a) => Formula::not(rename_var_in_formula(a, from, to)),
        Formula::And(vs) => Formula::And(vs.iter().map(|x| rename_var_in_formula(x, from, to)).collect()),
        Formula::Or(vs) => Formula::Or(vs.iter().map(|x| rename_var_in_formula(x, from, to)).collect()),
        Formula::Implies(a, b) => {
            Formula::implies(rename_var_in_formula(a, from, to), rename_var_in_formula(b, from, to))
        }
        Formula::Forall { var, lo, hi, body } => Formula::Forall {
            var: var.clone(),
            lo: rename_var_in_term(lo, from, to),
            hi: rename_var_in_term(hi, from, to),
            body: if var == from {
                body.clone()
            } else {
                Box::new(rename_var_in_formula(body, from, to))
            },
        },
    }
}

fn term_mentions_var(t: &Term, target: &str) -> bool {
    match t {
        Term::Var(v) => v == target,
        Term::Int(_) => false,
        Term::Neg(a) | Term::Len(a) | Term::Field(a, _) | Term::Tag(a) | Term::Payload(a) => {
            term_mentions_var(a, target)
        }
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Div(a, b)
        | Term::Mod(a, b)
        | Term::Select(a, b) => term_mentions_var(a, target) || term_mentions_var(b, target),
        Term::Store(a, i, v) => {
            term_mentions_var(a, target) || term_mentions_var(i, target) || term_mentions_var(v, target)
        }
        Term::Ite(c, a, b) => {
            formula_mentions_var(c, target) || term_mentions_var(a, target) || term_mentions_var(b, target)
        }
        Term::App(_, args) => args.iter().any(|a| term_mentions_var(a, target)),
    }
}

fn formula_mentions_var(f: &Formula, target: &str) -> bool {
    match f {
        Formula::Bool(_) => false,
        Formula::Atom(a) => a == target,
        Formula::Eq(a, b)
        | Formula::Ne(a, b)
        | Formula::Lt(a, b)
        | Formula::Le(a, b)
        | Formula::Gt(a, b)
        | Formula::Ge(a, b) => term_mentions_var(a, target) || term_mentions_var(b, target),
        Formula::Not(a) => formula_mentions_var(a, target),
        Formula::And(vs) | Formula::Or(vs) => vs.iter().any(|x| formula_mentions_var(x, target)),
        Formula::Implies(a, b) => formula_mentions_var(a, target) || formula_mentions_var(b, target),
        Formula::Forall { var, lo, hi, body } => {
            term_mentions_var(lo, target)
                || term_mentions_var(hi, target)
                || (var != target && formula_mentions_var(body, target))
        }
    }
}

fn is_auditable_pub_fn(f: &Function) -> bool {
    f.is_pub
        && f.name != "main"
        && !f.attrs.test
        && !f.attrs.prop_test
        && !f.attrs.trusted
        && !f.attrs.unproved
        && !f.ensures.is_empty()
        && f.ret_type != Type::Unit
}

/// Couplet-style contract uniqueness check: tests whether two distinct outputs (`result_1 != result_2`)
/// can both satisfy `ensures` for the same valid input satisfying `requires`.
pub fn check_uniqueness(checked: &CheckedProgram, solver: SolverMode) -> Vec<UniquenessFinding> {
    let mut findings = Vec::new();
    for f in &checked.program.functions {
        if !is_auditable_pub_fn(f) {
            continue;
        }
        let (bounds, reqs, ens) = extract_fn_contract_formulas(checked, f, None);
        if ens.is_empty() {
            continue;
        }

        let mut premises = Vec::new();
        for b in &bounds {
            if formula_mentions_var(b, "result") {
                premises.push(rename_var_in_formula(b, "result", "result_1"));
                premises.push(rename_var_in_formula(b, "result", "result_2"));
            } else {
                premises.push(b.clone());
            }
        }
        if let Some((min, max)) = f.ret_type.int_bounds() {
            premises.push(Formula::Ge(Term::Var("result_1".into()), Term::Int(min)));
            premises.push(Formula::Le(Term::Var("result_1".into()), Term::Int(max)));
            premises.push(Formula::Ge(Term::Var("result_2".into()), Term::Int(min)));
            premises.push(Formula::Le(Term::Var("result_2".into()), Term::Int(max)));
        }
        premises.extend(reqs);
        for e in &ens {
            premises.push(rename_var_in_formula(e, "result", "result_1"));
            premises.push(rename_var_in_formula(e, "result", "result_2"));
        }

        let goal = if f.ret_type == Type::Bool {
            Formula::And(vec![
                Formula::implies(Formula::Atom("result_1".into()), Formula::Atom("result_2".into())),
                Formula::implies(Formula::Atom("result_2".into()), Formula::Atom("result_1".into())),
            ])
        } else {
            Formula::Eq(Term::Var("result_1".into()), Term::Var("result_2".into()))
        };

        let vc = VerificationCondition {
            id: 0,
            function: f.name.clone(),
            kind: VcKind::Assertion,
            description: format!("contract uniqueness of '{}'", f.name),
            span: f.span,
            premises,
            goal,
        };
        let status = match prove_vc(&vc, solver) {
            ProofOutcome::Proved => UniquenessStatus::OneLiner,
            ProofOutcome::Refuted { counterexample } => {
                let mut witness: Vec<(String, String)> = counterexample;
                witness.sort_by(|a, b| a.0.cmp(&b.0));
                UniquenessStatus::Couplet { witness }
            }
            ProofOutcome::Unknown { reason } => UniquenessStatus::Unknown(reason),
        };
        findings.push(UniquenessFinding {
            function: f.name.clone(),
            line: f.span.line,
            col: f.span.col,
            status,
        });
    }
    findings
}

fn verify_fn_only(checked: &CheckedProgram, fn_name: &str, solver: SolverMode) -> bool {
    let vcs = generate_vcs(checked);
    let mut saw_any = false;
    for vc in vcs.iter().filter(|v| v.function == fn_name) {
        saw_any = true;
        if !matches!(prove_vc(vc, solver), ProofOutcome::Proved) {
            return false;
        }
    }
    saw_any
}

fn max_expr_id_block(b: &Block, max_id: &mut usize) {
    for s in &b.stmts {
        match s {
            Stmt::Let { value: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::FieldAssign { value: e, .. }
            | Stmt::Expr(e)
            | Stmt::Print { expr: e, .. }
            | Stmt::Assert { expr: e, .. }
            | Stmt::Assume { expr: e, .. }
            | Stmt::Return { value: Some(e), .. } => max_expr_id_expr(e, max_id),
            Stmt::IndexAssign { index, value, .. } => {
                max_expr_id_expr(index, max_id);
                max_expr_id_expr(value, max_id);
            }
            Stmt::For { start, end, body, .. } => {
                max_expr_id_expr(start, max_id);
                max_expr_id_expr(end, max_id);
                max_expr_id_block(body, max_id);
            }
            Stmt::While { cond, body, .. } => {
                max_expr_id_expr(cond, max_id);
                max_expr_id_block(body, max_id);
            }
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        max_expr_id_expr(t, max_id);
    }
}

fn max_expr_id_expr(e: &Expr, max_id: &mut usize) {
    *max_id = (*max_id).max(e.id);
    match &e.kind {
        ExprKind::Binary(_, a, b) | ExprKind::Index { base: a, index: b } => {
            max_expr_id_expr(a, max_id);
            max_expr_id_expr(b, max_id);
        }
        ExprKind::Unary(_, a)
        | ExprKind::Len(a)
        | ExprKind::Try(a)
        | ExprKind::Ref { expr: a, .. }
        | ExprKind::Cast { expr: a, .. }
        | ExprKind::FieldAccess { base: a, .. } => max_expr_id_expr(a, max_id),
        ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
            for a in args {
                max_expr_id_expr(a, max_id);
            }
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            max_expr_id_expr(cond, max_id);
            max_expr_id_block(then_branch, max_id);
            if let Some(eb) = else_branch {
                max_expr_id_block(eb, max_id);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            max_expr_id_expr(scrutinee, max_id);
            for arm in arms {
                max_expr_id_expr(&arm.body, max_id);
            }
        }
        _ => {}
    }
}

fn flip_binop(op: BinOp) -> Option<(BinOp, &'static str)> {
    match op {
        BinOp::Lt => Some((BinOp::Le, "flip '<' to '<='")),
        BinOp::Le => Some((BinOp::Lt, "flip '<=' to '<'")),
        BinOp::Gt => Some((BinOp::Ge, "flip '>' to '>='")),
        BinOp::Ge => Some((BinOp::Gt, "flip '>=' to '>'")),
        BinOp::Eq => Some((BinOp::Ne, "flip '==' to '!='")),
        BinOp::Ne => Some((BinOp::Eq, "flip '!=' to '=='")),
        BinOp::Add => Some((BinOp::Sub, "flip '+' to '-'")),
        BinOp::Sub => Some((BinOp::Add, "flip '-' to '+'")),
        BinOp::Mul => Some((BinOp::Add, "flip '*' to '+'")),
        BinOp::And => Some((BinOp::Or, "flip '&&' to '||'")),
        BinOp::Or => Some((BinOp::And, "flip '||' to '&&'")),
        _ => None,
    }
}

struct MutantSpec {
    id: String,
    description: String,
    span: Span,
    body: Block,
    extra_expr_type: Option<(usize, Type)>,
}

fn generate_mutants(f: &Function, fresh_id: usize) -> Vec<MutantSpec> {
    let mut out = Vec::new();
    let span = f.body.span;

    // 1. Constant return body replacements.
    if let Some((min, max)) = f.ret_type.int_bounds() {
        let mut consts: Vec<(&str, i128)> = Vec::new();
        if min <= 0 && 0 <= max {
            consts.push(("const_0", 0));
        }
        if min <= 1 && 1 <= max {
            consts.push(("const_1", 1));
        }
        let hi_val = if max <= 1000 { max } else { 100 };
        if hi_val > 1 && hi_val <= max {
            consts.push(("const_hi", hi_val));
        }
        for (cid, val) in consts {
            let expr = Expr { id: fresh_id, kind: ExprKind::IntLit(val), span };
            out.push(MutantSpec {
                id: cid.into(),
                description: format!("replace body with constant {}", val),
                span,
                body: Block { stmts: Vec::new(), tail: Some(Box::new(expr)), span },
                extra_expr_type: Some((fresh_id, f.ret_type.clone())),
            });
        }
    } else if f.ret_type == Type::Bool {
        for (cid, val) in [("const_true", true), ("const_false", false)] {
            let expr = Expr { id: fresh_id, kind: ExprKind::BoolLit(val), span };
            out.push(MutantSpec {
                id: cid.into(),
                description: format!("replace body with constant {}", val),
                span,
                body: Block { stmts: Vec::new(), tail: Some(Box::new(expr)), span },
                extra_expr_type: Some((fresh_id, Type::Bool)),
            });
        }
    }

    // 2. Top-level if-branch swap.
    if let Some(tail) = &f.body.tail {
        if let ExprKind::If { cond, then_branch, else_branch: Some(eb) } = &tail.kind {
            let swapped = Expr {
                id: tail.id,
                kind: ExprKind::If {
                    cond: cond.clone(),
                    then_branch: eb.clone(),
                    else_branch: Some(then_branch.clone()),
                },
                span: tail.span,
            };
            let mut b = f.body.clone();
            b.tail = Some(Box::new(swapped));
            out.push(MutantSpec {
                id: "swap_if".into(),
                description: "swap if/else branches".into(),
                span: tail.span,
                body: b,
                extra_expr_type: None,
            });
        }
    }

    // 3. Binary operator flips (first up to 6 sites inside body).
    let mut flips = Vec::new();
    collect_binop_flips_block(&f.body, &mut flips);
    for (idx, (target_id, new_op, desc, op_span)) in flips.into_iter().take(6).enumerate() {
        let mut b = f.body.clone();
        if apply_binop_flip_block(&mut b, target_id, new_op) {
            out.push(MutantSpec {
                id: format!("binop_{}", idx),
                description: desc.into(),
                span: op_span,
                body: b,
                extra_expr_type: None,
            });
        }
    }

    out.truncate(12);
    out
}

fn collect_binop_flips_block(b: &Block, out: &mut Vec<(usize, BinOp, &'static str, Span)>) {
    for s in &b.stmts {
        match s {
            Stmt::Let { value: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::FieldAssign { value: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return { value: Some(e), .. } => collect_binop_flips_expr(e, out),
            Stmt::While { cond, body, .. } => {
                collect_binop_flips_expr(cond, out);
                collect_binop_flips_block(body, out);
            }
            Stmt::For { body, .. } => collect_binop_flips_block(body, out),
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        collect_binop_flips_expr(t, out);
    }
}

fn collect_binop_flips_expr(e: &Expr, out: &mut Vec<(usize, BinOp, &'static str, Span)>) {
    match &e.kind {
        ExprKind::Binary(op, a, b) => {
            if let Some((nop, desc)) = flip_binop(*op) {
                out.push((e.id, nop, desc, e.span));
            }
            collect_binop_flips_expr(a, out);
            collect_binop_flips_expr(b, out);
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            collect_binop_flips_expr(cond, out);
            collect_binop_flips_block(then_branch, out);
            if let Some(eb) = else_branch {
                collect_binop_flips_block(eb, out);
            }
        }
        ExprKind::Unary(_, a) | ExprKind::Cast { expr: a, .. } => collect_binop_flips_expr(a, out),
        _ => {}
    }
}

fn apply_binop_flip_block(b: &mut Block, target_id: usize, new_op: BinOp) -> bool {
    for s in &mut b.stmts {
        let hit = match s {
            Stmt::Let { value: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::FieldAssign { value: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return { value: Some(e), .. } => apply_binop_flip_expr(e, target_id, new_op),
            Stmt::While { cond, body, .. } => {
                apply_binop_flip_expr(cond, target_id, new_op)
                    || apply_binop_flip_block(body, target_id, new_op)
            }
            Stmt::For { body, .. } => apply_binop_flip_block(body, target_id, new_op),
            _ => false,
        };
        if hit {
            return true;
        }
    }
    b.tail.as_mut().map_or(false, |t| apply_binop_flip_expr(t, target_id, new_op))
}

fn apply_binop_flip_expr(e: &mut Expr, target_id: usize, new_op: BinOp) -> bool {
    match &mut e.kind {
        ExprKind::Binary(op, a, b) => {
            if e.id == target_id {
                *op = new_op;
                return true;
            }
            apply_binop_flip_expr(a, target_id, new_op) || apply_binop_flip_expr(b, target_id, new_op)
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            apply_binop_flip_expr(cond, target_id, new_op)
                || apply_binop_flip_block(then_branch, target_id, new_op)
                || else_branch.as_mut().map_or(false, |eb| apply_binop_flip_block(eb, target_id, new_op))
        }
        ExprKind::Unary(_, a) | ExprKind::Cast { expr: a, .. } => {
            apply_binop_flip_expr(a, target_id, new_op)
        }
        _ => false,
    }
}

fn format_args_pair(f: &Function, args: &[Value]) -> String {
    f.params
        .iter()
        .zip(args.iter())
        .map(|(p, v)| format!("{}={}", p.name, fmt_value(v)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Run deterministic AST contract mutation testing on verified public functions.
pub fn run_contract_mutations(checked: &CheckedProgram, solver: SolverMode) -> MutationReport {
    let mut rep = MutationReport::default();
    let mut max_id = 0usize;
    for f in &checked.program.functions {
        max_expr_id_block(&f.body, &mut max_id);
    }
    let fresh_id = max_id + 1;

    for f in &checked.program.functions {
        if !is_auditable_pub_fn(f) {
            continue;
        }
        if !verify_fn_only(checked, &f.name, solver) {
            continue;
        }
        rep.functions_tested += 1;

        let samples = sample_valid_inputs(checked, f, 24);
        let orig_outputs: Vec<Result<Value, String>> = samples
            .iter()
            .map(|args| eval_call(checked, &f.name, args.clone()))
            .collect();

        let mutants = generate_mutants(f, fresh_id);
        for m in mutants {
            rep.total_mutants += 1;
            let mut mutated = checked.clone();
            if let Some(mf) = mutated.program.functions.iter_mut().find(|x| x.name == f.name) {
                mf.body = m.body;
            }
            if let Some(mf) = mutated.fn_map.get_mut(&f.name) {
                if let Some(src_f) = mutated.program.functions.iter().find(|x| x.name == f.name) {
                    *mf = src_f.clone();
                }
            }
            if let Some((eid, ty)) = m.extra_expr_type {
                mutated.expr_types.insert(eid, ty);
            }

            if !verify_fn_only(&mutated, &f.name, solver) {
                rep.killed += 1;
                continue;
            }

            if samples.is_empty() {
                rep.survived.push(SurvivingMutant {
                    function: f.name.clone(),
                    mutation_id: m.id,
                    description: m.description,
                    line: m.span.line,
                    col: m.span.col,
                    witness: None,
                });
                continue;
            }

            let mut diff_witness: Option<String> = None;
            for (args, orig_res) in samples.iter().zip(orig_outputs.iter()) {
                let mut_res = eval_call(&mutated, &f.name, args.clone());
                match (orig_res, mut_res) {
                    (Ok(ov), Ok(mv)) if ov != &mv => {
                        diff_witness = Some(format!(
                            "{}: orig={}, mutant={}",
                            format_args_pair(f, args),
                            fmt_value(ov),
                            fmt_value(&mv)
                        ));
                        break;
                    }
                    (Ok(_), Err(err)) => {
                        diff_witness = Some(format!(
                            "{}: mutant errored ({})",
                            format_args_pair(f, args),
                            err
                        ));
                        break;
                    }
                    _ => {}
                }
            }

            if let Some(w) = diff_witness {
                rep.survived.push(SurvivingMutant {
                    function: f.name.clone(),
                    mutation_id: m.id,
                    description: m.description,
                    line: m.span.line,
                    col: m.span.col,
                    witness: Some(w),
                });
            } else {
                rep.equivalent_skipped += 1;
            }
        }
    }
    rep
}

/// Scan source files for Trojan Source bidi control characters and hidden zero-width characters.
pub fn scan_trojan_source(files: &[(String, String)]) -> Vec<TrojanFinding> {
    let mut findings = Vec::new();
    for (path, content) in files {
        let mut line = 1usize;
        let mut col = 1usize;
        for (byte_idx, ch) in content.char_indices() {
            if ch == '\n' {
                line += 1;
                col = 1;
                continue;
            }
            let desc = match ch {
                '\u{202A}' => Some("bidi Left-to-Right Embedding (LRE)"),
                '\u{202B}' => Some("bidi Right-to-Left Embedding (RLE)"),
                '\u{202C}' => Some("bidi Pop Directional Formatting (PDF)"),
                '\u{202D}' => Some("bidi Left-to-Right Override (LRO)"),
                '\u{202E}' => Some("bidi Right-to-Left Override (RLO)"),
                '\u{2066}' => Some("bidi Left-to-Right Isolate (LRI)"),
                '\u{2067}' => Some("bidi Right-to-Left Isolate (RLI)"),
                '\u{2068}' => Some("bidi First Strong Isolate (FSI)"),
                '\u{2069}' => Some("bidi Pop Directional Isolate (PDI)"),
                '\u{200E}' => Some("bidi Left-to-Right Mark (LRM)"),
                '\u{200F}' => Some("bidi Right-to-Left Mark (RLM)"),
                '\u{061C}' => Some("bidi Arabic Letter Mark (ALM)"),
                '\u{200B}' => Some("hidden Zero-Width Space (ZWSP)"),
                '\u{200C}' => Some("hidden Zero-Width Non-Joiner (ZWNJ)"),
                '\u{200D}' => Some("hidden Zero-Width Joiner (ZWJ)"),
                '\u{2060}' => Some("hidden Word Joiner (WJ)"),
                '\u{FEFF}' if byte_idx > 0 => Some("hidden mid-file Byte Order Mark (BOM)"),
                _ => None,
            };
            if let Some(d) = desc {
                findings.push(TrojanFinding {
                    file: path.clone(),
                    line,
                    col,
                    codepoint: ch as u32,
                    description: d,
                });
            }
            col += 1;
        }
    }
    findings
}

/// Format a witness vector (from `UniquenessStatus::Couplet`) into readable `k=v` pairs.
pub fn format_witness(witness: &[(String, String)]) -> String {
    let mut map = BTreeMap::new();
    for (k, v) in witness {
        map.insert(k.as_str(), v.as_str());
    }
    map.into_iter()
        .map(|(k, v)| format!("{}={}", k, v))
        .collect::<Vec<_>>()
        .join(", ")
}
