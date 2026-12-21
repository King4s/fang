use crate::formula::{Formula, Term, VerificationCondition};
use crate::linear::{solve_conjunction, BranchRes};
use crate::prover_lift::{coi_prune, formula_has_forall, formula_needs_lift, term_needs_lift, LiftCtx};
use crate::quant::{collect_candidates, extract_and_skolemize, subst_formula};
use crate::smtlib;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverMode {
    Builtin,
    Z3,
    Auto,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofOutcome {
    Proved,
    Refuted { counterexample: Vec<(String, String)> },
    Unknown { reason: String },
}

pub fn prove_vc(vc: &VerificationCondition, mode: SolverMode) -> ProofOutcome {
    match mode {
        SolverMode::Builtin => prove_builtin(vc),
        SolverMode::Z3 => {
            let smt = smtlib::vc_to_smtlib2(vc);
            match smtlib::run_z3(&smt) {
                Ok(out) => out,
                Err(e) => ProofOutcome::Unknown { reason: format!("z3 failed: {}", e) },
            }
        }
        SolverMode::Auto => {
            let builtin = prove_builtin(vc);
            if matches!(builtin, ProofOutcome::Unknown { .. }) {
                let smt = smtlib::vc_to_smtlib2(vc);
                if let Ok(out) = smtlib::run_z3(&smt) {
                    return out;
                }
            }
            builtin
        }
    }
}

/// Refute `premises ∧ ¬goal`. If every disjunctive branch is UNSAT, the VC is proved.
pub fn prove_builtin(vc: &VerificationCondition) -> ProofOutcome {
    // 0. Instant O(1) syntactic fast-path for trivial VCs.
    if matches!(vc.goal, Formula::Bool(true))
        || vc.premises.iter().any(|p| matches!(p, Formula::Bool(false)) || p == &vc.goal)
        || matches!(&vc.goal, Formula::Eq(a, b) | Formula::Le(a, b) | Formula::Ge(a, b) if a == b)
    {
        return ProofOutcome::Proved;
    }

    // 0.25. Sound goal-conjunction splitting: `P => (A ∧ B)` iff `(P => A) ∧ (P => B)`.
    if let Formula::And(ref subgoals) = vc.goal {
        if subgoals.len() > 1 {
            let mut unknown: Option<String> = None;
            for sg in subgoals {
                let sub_vc = VerificationCondition {
                    id: vc.id,
                    function: vc.function.clone(),
                    kind: vc.kind,
                    description: vc.description.clone(),
                    span: vc.span,
                    premises: vc.premises.clone(),
                    goal: sg.clone(),
                };
                match prove_builtin(&sub_vc) {
                    ProofOutcome::Proved => continue,
                    ProofOutcome::Refuted { counterexample } => {
                        return ProofOutcome::Refuted { counterexample };
                    }
                    ProofOutcome::Unknown { reason } => {
                        if unknown.is_none() {
                            unknown = Some(reason);
                        }
                    }
                }
            }
            return match unknown {
                Some(reason) => ProofOutcome::Unknown { reason },
                None => ProofOutcome::Proved,
            };
        }
    }

    // 0.5. Direct flat-conjunction fast-path: bypass Skolemize/LiftCtx/NNF/DPLL for atomic
    //      and conjunctive-atomic goals (overflow, bounds, shift, postcondition conjunctions).
    if vc.premises.iter().all(is_flat_conj_no_lift) {
        let mut neg_subgoals = Vec::new();
        if collect_negated_atomic_subgoals(&vc.goal, &mut neg_subgoals) && !neg_subgoals.is_empty() {
            let mut lits = Vec::with_capacity(vc.premises.len() + 1);
            for p in &vc.premises {
                push_flat_lits(p, &mut lits);
            }
            let mut unknown: Option<String> = None;
            for ng in neg_subgoals {
                lits.push(ng);
                let res = solve_conjunction(&lits, false);
                lits.pop();
                match res {
                    BranchRes::Unsat => continue,
                    BranchRes::Sat(model) => {
                        return ProofOutcome::Refuted {
                            counterexample: model,
                        };
                    }
                    BranchRes::Unknown(r) => {
                        if unknown.is_none() {
                            unknown = Some(r);
                        }
                    }
                }
            }
            return match unknown {
                Some(reason) => ProofOutcome::Unknown { reason },
                None => ProofOutcome::Proved,
            };
        }
    }

    let base_premises = if vc.premises.len() > 24 && !has_forall_slice(&vc.premises) {
        let pruned = coi_prune(&vc.premises, &vc.goal);
        if pruned.len() < vc.premises.len() {
            let pruned_vc = VerificationCondition {
                id: vc.id,
                function: vc.function.clone(),
                kind: vc.kind,
                description: vc.description.clone(),
                span: vc.span,
                premises: pruned,
                goal: vc.goal.clone(),
            };
            if matches!(prove_builtin_inner(&pruned_vc), ProofOutcome::Proved) {
                return ProofOutcome::Proved;
            }
        }
        &vc.premises
    } else {
        &vc.premises
    };
    prove_builtin_inner_with(base_premises, &vc.goal)
}

fn has_forall_slice(fs: &[Formula]) -> bool {
    fs.iter().any(formula_has_forall)
}

fn prove_builtin_inner(vc: &VerificationCondition) -> ProofOutcome {
    prove_builtin_inner_with(&vc.premises, &vc.goal)
}

fn prove_builtin_inner_with(premises: &[Formula], goal: &Formula) -> ProofOutcome {
    let mut raw_conjuncts = premises.to_vec();
    raw_conjuncts.push(Formula::not(goal.clone()));

    // 1. Fast-skip Skolemization and lifting when the VC contains no `Forall`, `Ite`, `Div`,
    //    `Mod`, `Store`, `Select`, `Tag`, or `Payload` terms (vast majority of VCs).
    let has_forall = raw_conjuncts.iter().any(formula_has_forall);
    let mut sk_counter = 0usize;
    let mut skolem_vars = Vec::new();
    let mut pos_foralls = Vec::new();
    let skolemized_raw = if has_forall {
        extract_and_skolemize(
            Formula::And(raw_conjuncts),
            false,
            &mut sk_counter,
            &mut skolem_vars,
            &mut pos_foralls,
        )
    } else {
        Formula::And(raw_conjuncts)
    };

    if pos_foralls.is_empty() {
        let base_lifted = if formula_needs_lift(&skolemized_raw) {
            let mut ctx = LiftCtx::default();
            let mut lifted = vec![ctx.lift_formula(&skolemized_raw)];
            lifted.extend(ctx.extra);
            (lifted, ctx.has_approx)
        } else {
            (vec![skolemized_raw], false)
        };
        let base_nnf = simplify(to_nnf(Formula::And(base_lifted.0), false));
        let mut fast_solver = DpllSolver {
            branches: 0,
            max_branches: 16384,
            has_approx: base_lifted.1,
        };
        return match fast_solver.check(base_nnf) {
            BranchRes::Unsat => ProofOutcome::Proved,
            BranchRes::Sat(model) => ProofOutcome::Refuted {
                counterexample: model,
            },
            BranchRes::Unknown(reason) => ProofOutcome::Unknown { reason },
        };
    }

    let (base_lifted, has_approx_lift) = if formula_needs_lift(&skolemized_raw) {
        let mut ctx = LiftCtx::default();
        let mut lifted = vec![ctx.lift_formula(&skolemized_raw)];
        lifted.extend(ctx.extra);
        (lifted, ctx.has_approx)
    } else {
        (vec![skolemized_raw.clone()], false)
    };

    // 2. Fast path: try proving without instantiating any positive `forall` axioms.
    let base_nnf = simplify(to_nnf(Formula::And(base_lifted.clone()), false));
    let mut fast_solver = DpllSolver {
        branches: 0,
        max_branches: 16384,
        has_approx: true,
    };
    let fast_res = fast_solver.check(base_nnf);
    if matches!(fast_res, BranchRes::Unsat) {
        return ProofOutcome::Proved;
    }

    // 3. Targeted quantifier instantiation: try Skolem constants first (avoids branch explosion).
    let try_with_terms = |cands: &[Term]| -> BranchRes {
        let mut all = base_lifted.clone();
        let mut has_approx = has_approx_lift;
        for (var, lo, hi, body) in &pos_foralls {
            let finite_range = match (lo, hi) {
                (Term::Int(a), Term::Int(b)) if *b >= *a && (*b - *a) <= 16 => Some((*a, *b)),
                _ => None,
            };
            if let Some((a, b)) = finite_range {
                for k in a..b {
                    let mut lctx = LiftCtx::default();
                    let inst = subst_formula(body, var, &Term::Int(k));
                    all.push(lctx.lift_formula(&inst));
                    all.extend(lctx.extra);
                    if lctx.has_approx {
                        has_approx = true;
                    }
                }
            } else {
                has_approx = true;
            }
            for cand in cands {
                let mut lctx = LiftCtx::default();
                let inst = Formula::implies(
                    Formula::And(vec![
                        Formula::Le(lo.clone(), cand.clone()),
                        Formula::Lt(cand.clone(), hi.clone()),
                    ]),
                    subst_formula(body, var, cand),
                );
                all.push(lctx.lift_formula(&inst));
                all.extend(lctx.extra);
                if lctx.has_approx {
                    has_approx = true;
                }
            }
        }
        let nnf = simplify(to_nnf(Formula::And(all), false));
        let mut solver = DpllSolver {
            branches: 0,
            max_branches: 4096,
            has_approx,
        };
        solver.check(nnf)
    };

    if !skolem_vars.is_empty() {
        let sk_res = try_with_terms(&skolem_vars);
        if matches!(sk_res, BranchRes::Unsat) {
            return ProofOutcome::Proved;
        }
    }

    // 4. Fallback: instantiate at all collected candidate terms.
    let mut seen = std::collections::BTreeSet::new();
    let mut candidates = Vec::new();
    for sk in &skolem_vars {
        if seen.insert(sk.to_string()) {
            candidates.push(sk.clone());
        }
    }
    collect_candidates(&skolemized_raw, &mut seen, &mut candidates);
    if seen.insert("0".into()) {
        candidates.push(Term::Int(0));
    }

    match try_with_terms(&candidates) {
        BranchRes::Unsat => ProofOutcome::Proved,
        BranchRes::Sat(model) => ProofOutcome::Refuted {
            counterexample: model,
        },
        BranchRes::Unknown(reason) => ProofOutcome::Unknown { reason },
    }
}

fn negate_atomic_goal(goal: &Formula) -> Option<Formula> {
    match goal {
        Formula::Le(a, b) => Some(Formula::Gt(a.clone(), b.clone())),
        Formula::Lt(a, b) => Some(Formula::Ge(a.clone(), b.clone())),
        Formula::Ge(a, b) => Some(Formula::Lt(a.clone(), b.clone())),
        Formula::Gt(a, b) => Some(Formula::Le(a.clone(), b.clone())),
        Formula::Ne(a, b) => Some(Formula::Eq(a.clone(), b.clone())),
        Formula::Atom(s) => Some(Formula::Not(Box::new(Formula::Atom(s.clone())))),
        Formula::Not(inner) if matches!(inner.as_ref(), Formula::Atom(_)) => Some((**inner).clone()),
        _ => None,
    }
}

fn is_flat_conj_no_lift(f: &Formula) -> bool {
    match f {
        Formula::Bool(_) | Formula::Atom(_) => true,
        Formula::Not(inner) => matches!(inner.as_ref(), Formula::Atom(_)),
        Formula::Eq(a, b)
        | Formula::Le(a, b)
        | Formula::Lt(a, b)
        | Formula::Ge(a, b)
        | Formula::Gt(a, b) => !term_needs_lift(a) && !term_needs_lift(b),
        Formula::And(vs) => vs.iter().all(is_flat_conj_no_lift),
        _ => false,
    }
}

fn collect_negated_atomic_subgoals(goal: &Formula, out: &mut Vec<Formula>) -> bool {
    match goal {
        Formula::And(vs) => {
            if vs.is_empty() {
                return false;
            }
            vs.iter().all(|v| collect_negated_atomic_subgoals(v, out))
        }
        leaf => {
            let Some(neg) = negate_atomic_goal(leaf) else {
                return false;
            };
            if formula_needs_lift(&neg) {
                return false;
            }
            out.push(neg);
            true
        }
    }
}

fn push_flat_lits(f: &Formula, out: &mut Vec<Formula>) {
    match f {
        Formula::And(vs) => {
            for v in vs {
                push_flat_lits(v, out);
            }
        }
        other => out.push(other.clone()),
    }
}

fn to_nnf(f: Formula, neg: bool) -> Formula {
    match (f, neg) {
        (Formula::Bool(b), false) => Formula::Bool(b),
        (Formula::Bool(b), true) => Formula::Bool(!b),
        (Formula::Not(a), n) => to_nnf(*a, !n),
        (Formula::Implies(a, b), false) => {
            Formula::Or(vec![to_nnf(*a, true), to_nnf(*b, false)])
        }
        (Formula::Implies(a, b), true) => {
            Formula::And(vec![to_nnf(*a, false), to_nnf(*b, true)])
        }
        (Formula::And(vs), false) => Formula::And(vs.into_iter().map(|x| to_nnf(x, false)).collect()),
        (Formula::And(vs), true) => Formula::Or(vs.into_iter().map(|x| to_nnf(x, true)).collect()),
        (Formula::Or(vs), false) => Formula::Or(vs.into_iter().map(|x| to_nnf(x, false)).collect()),
        (Formula::Or(vs), true) => Formula::And(vs.into_iter().map(|x| to_nnf(x, true)).collect()),
        (Formula::Eq(a, b), true) => Formula::Ne(a, b),
        (Formula::Ne(a, b), true) => Formula::Eq(a, b),
        (Formula::Lt(a, b), true) => Formula::Ge(a, b),
        (Formula::Le(a, b), true) => Formula::Gt(a, b),
        (Formula::Gt(a, b), true) => Formula::Le(a, b),
        (Formula::Ge(a, b), true) => Formula::Lt(a, b),
        (Formula::Atom(s), true) => Formula::not(Formula::Atom(s)),
        (other @ Formula::Forall { .. }, true) => Formula::not(other),
        (other, false) => other,
    }
}

fn simplify(f: Formula) -> Formula {
    match f {
        Formula::And(vs) => {
            let mut out = Vec::new();
            for x in vs {
                match simplify(x) {
                    Formula::Bool(false) => return Formula::Bool(false),
                    Formula::Bool(true) => {}
                    Formula::And(inner) => out.extend(inner),
                    other => out.push(other),
                }
            }
            match out.len() {
                0 => Formula::Bool(true),
                1 => out.pop().unwrap(),
                _ => Formula::And(out),
            }
        }
        Formula::Or(vs) => {
            let mut out = Vec::new();
            for x in vs {
                match simplify(x) {
                    Formula::Bool(true) => return Formula::Bool(true),
                    Formula::Bool(false) => {}
                    Formula::Or(inner) => out.extend(inner),
                    other => out.push(other),
                }
            }
            match out.len() {
                0 => Formula::Bool(false),
                1 => out.pop().unwrap(),
                _ => Formula::Or(out),
            }
        }
        Formula::Eq(Term::Int(a), Term::Int(b)) => Formula::Bool(a == b),
        Formula::Ne(Term::Int(a), Term::Int(b)) => Formula::Bool(a != b),
        Formula::Le(Term::Int(a), Term::Int(b)) => Formula::Bool(a <= b),
        Formula::Ge(Term::Int(a), Term::Int(b)) => Formula::Bool(a >= b),
        Formula::Lt(Term::Int(a), Term::Int(b)) => Formula::Bool(a < b),
        Formula::Gt(Term::Int(a), Term::Int(b)) => Formula::Bool(a > b),
        Formula::Eq(a, b) if a == b => Formula::Bool(true),
        Formula::Ne(a, b) if a == b => Formula::Bool(false),
        Formula::Le(a, b) if a == b => Formula::Bool(true),
        Formula::Ge(a, b) if a == b => Formula::Bool(true),
        Formula::Lt(a, b) if a == b => Formula::Bool(false),
        Formula::Gt(a, b) if a == b => Formula::Bool(false),
        other => other,
    }
}

struct DpllSolver {
    branches: usize,
    max_branches: usize,
    has_approx: bool,
}

impl DpllSolver {
    fn check(&mut self, f: Formula) -> BranchRes {
        self.branches += 1;
        if self.branches > self.max_branches {
            return BranchRes::Unknown("branch limit exceeded".into());
        }
        let mut lits = Vec::new();
        let mut disjuncts = Vec::new();
        flatten_conj(f, &mut lits, &mut disjuncts);

        let res = solve_conjunction(&lits, self.has_approx);
        if matches!(res, BranchRes::Unsat)
            || (disjuncts.is_empty() && !lits.iter().any(|l| matches!(l, Formula::Ne(_, _))))
        {
            return res;
        }

        // Drop any disjunction already satisfied by a literal in `lits`.
        disjuncts.retain(|or_clause| !or_clause.iter().any(|d| lits.contains(d)));

        if !disjuncts.is_empty() {
            let min_idx = disjuncts
                .iter()
                .enumerate()
                .min_by_key(|(_, d)| d.len())
                .map(|(i, _)| i)
                .unwrap();
            let first_or = disjuncts.swap_remove(min_idx);
            let mut unknown = None;
            let rest = Formula::And(disjuncts.into_iter().map(Formula::Or).collect());
            for branch in first_or {
                let mut next = lits.clone();
                next.push(branch);
                next.push(rest.clone());
                match self.check(simplify(Formula::And(next))) {
                    BranchRes::Unsat => continue,
                    BranchRes::Sat(m) => return BranchRes::Sat(m),
                    BranchRes::Unknown(r) => {
                        if unknown.is_none() {
                            unknown = Some(r);
                        }
                    }
                }
            }
            return match unknown {
                Some(r) => BranchRes::Unknown(r),
                None => BranchRes::Unsat,
            };
        }

        if let Some(pos) = lits.iter().position(|l| matches!(l, Formula::Ne(_, _))) {
            let ne = lits.remove(pos);
            if let Formula::Ne(a, b) = ne {
                let mut unknown = None;
                for alt in [Formula::Lt(a.clone(), b.clone()), Formula::Gt(a, b)] {
                    let mut next = lits.clone();
                    next.push(alt);
                    match self.check(Formula::And(next)) {
                        BranchRes::Unsat => continue,
                        BranchRes::Sat(m) => return BranchRes::Sat(m),
                        BranchRes::Unknown(r) => {
                            if unknown.is_none() {
                                unknown = Some(r);
                            }
                        }
                    }
                }
                return match unknown {
                    Some(r) => BranchRes::Unknown(r),
                    None => BranchRes::Unsat,
                };
            }
        }

        solve_conjunction(&lits, self.has_approx)
    }
}

fn flatten_conj(f: Formula, lits: &mut Vec<Formula>, disjuncts: &mut Vec<Vec<Formula>>) {
    match f {
        Formula::And(vs) => {
            for v in vs {
                flatten_conj(v, lits, disjuncts);
            }
        }
        Formula::Or(vs) => disjuncts.push(vs),
        other => lits.push(other),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Span;
    use crate::formula::VcKind;

    #[test]
    fn proves_midpoint_bounds() {
        let lo = Term::Var("lo".into());
        let hi = Term::Var("hi".into());
        let mid = Term::add(
            lo.clone(),
            Term::div(Term::sub(hi.clone(), lo.clone()), Term::Int(2)),
        );
        let vc = VerificationCondition {
            id: 1,
            function: "midpoint".into(),
            kind: VcKind::Postcondition,
            description: "midpoint in range".into(),
            span: Span::default(),
            premises: vec![
                Formula::Ge(lo.clone(), Term::Int(0)),
                Formula::Lt(lo.clone(), hi.clone()),
            ],
            goal: Formula::And(vec![Formula::Le(lo, mid.clone()), Formula::Lt(mid, hi)]),
        };
        assert_eq!(prove_builtin(&vc), ProofOutcome::Proved);
    }

    #[test]
    fn refutes_bad_bound_with_counterexample() {
        let x = Term::Var("x".into());
        let vc = VerificationCondition {
            id: 2,
            function: "bad".into(),
            kind: VcKind::Postcondition,
            description: "x + 1 <= 255".into(),
            span: Span::default(),
            premises: vec![
                Formula::Ge(x.clone(), Term::Int(0)),
                Formula::Le(x.clone(), Term::Int(255)),
            ],
            goal: Formula::Le(Term::add(x, Term::Int(1)), Term::Int(255)),
        };
        match prove_builtin(&vc) {
            ProofOutcome::Refuted { counterexample } => {
                assert!(counterexample.iter().any(|(k, v)| k == "x" && v == "255"));
            }
            other => panic!("expected Refuted, got {:?}", other),
        }
    }
}
