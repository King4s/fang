use std::collections::HashMap;

use crate::formula::{Formula, Term, VerificationCondition};
use crate::linear::{solve_conjunction, BranchRes};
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

    // 0.5. Direct flat-conjunction fast-path: bypass Skolemize/LiftCtx/NNF/DPLL for atomic goals.
    if let Some(neg_goal) = negate_atomic_goal(&vc.goal) {
        if !formula_needs_lift(&neg_goal) && vc.premises.iter().all(is_flat_conj_no_lift) {
            let mut lits = Vec::with_capacity(vc.premises.len() + 1);
            for p in &vc.premises {
                push_flat_lits(p, &mut lits);
            }
            lits.push(neg_goal);
            return match solve_conjunction(&lits, false) {
                BranchRes::Unsat => ProofOutcome::Proved,
                BranchRes::Sat(model) => ProofOutcome::Refuted {
                    counterexample: model,
                },
                BranchRes::Unknown(reason) => ProofOutcome::Unknown { reason },
            };
        }
    }

    let mut raw_conjuncts = vc.premises.clone();
    raw_conjuncts.push(Formula::not(vc.goal.clone()));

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
            max_branches: 4096,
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
        max_branches: 4096,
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

fn formula_has_forall(f: &Formula) -> bool {
    match f {
        Formula::Forall { .. } => true,
        Formula::Not(a) => formula_has_forall(a),
        Formula::And(vs) | Formula::Or(vs) => vs.iter().any(formula_has_forall),
        Formula::Implies(a, b) => formula_has_forall(a) || formula_has_forall(b),
        _ => false,
    }
}

fn formula_needs_lift(f: &Formula) -> bool {
    match f {
        Formula::Eq(a, b)
        | Formula::Ne(a, b)
        | Formula::Lt(a, b)
        | Formula::Le(a, b)
        | Formula::Gt(a, b)
        | Formula::Ge(a, b) => term_needs_lift(a) || term_needs_lift(b),
        Formula::Not(a) => formula_needs_lift(a),
        Formula::And(vs) | Formula::Or(vs) => vs.iter().any(formula_needs_lift),
        Formula::Implies(a, b) => formula_needs_lift(a) || formula_needs_lift(b),
        Formula::Forall { .. } => true,
        _ => false,
    }
}

fn term_needs_lift(t: &Term) -> bool {
    match t {
        Term::Ite(_, _, _)
        | Term::Div(_, _)
        | Term::Mod(_, _)
        | Term::Store(_, _, _)
        | Term::Select(_, _)
        | Term::Tag(_)
        | Term::Payload(_) => true,
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            term_needs_lift(a) || term_needs_lift(b)
        }
        Term::Neg(a) | Term::Len(a) | Term::Field(a, _) => term_needs_lift(a),
        Term::App(_, args) => args.iter().any(term_needs_lift),
        Term::Int(_) | Term::Var(_) => false,
    }
}

#[derive(Default)]
struct LiftCtx {
    next_id: usize,
    extra: Vec<Formula>,
    div_cache: HashMap<(Term, Term), (Term, Term)>,
    ite_cache: HashMap<(Formula, Term, Term), Term>,
    has_approx: bool,
}

impl LiftCtx {
    fn fresh_var(&mut self, prefix: &str) -> Term {
        let id = self.next_id;
        self.next_id += 1;
        Term::Var(format!("__smt_{}_{}", prefix, id))
    }

    fn lift_formula(&mut self, f: &Formula) -> Formula {
        match f {
            Formula::Bool(b) => Formula::Bool(*b),
            Formula::Atom(a) => Formula::Atom(a.clone()),
            Formula::Eq(a, b) => Formula::Eq(self.lift_term(a), self.lift_term(b)),
            Formula::Ne(a, b) => Formula::Ne(self.lift_term(a), self.lift_term(b)),
            Formula::Lt(a, b) => Formula::Lt(self.lift_term(a), self.lift_term(b)),
            Formula::Le(a, b) => Formula::Le(self.lift_term(a), self.lift_term(b)),
            Formula::Gt(a, b) => Formula::Gt(self.lift_term(a), self.lift_term(b)),
            Formula::Ge(a, b) => Formula::Ge(self.lift_term(a), self.lift_term(b)),
            Formula::Not(a) => Formula::not(self.lift_formula(a)),
            Formula::And(vs) => Formula::And(vs.iter().map(|x| self.lift_formula(x)).collect()),
            Formula::Or(vs) => Formula::Or(vs.iter().map(|x| self.lift_formula(x)).collect()),
            Formula::Implies(a, b) => {
                Formula::implies(self.lift_formula(a), self.lift_formula(b))
            }
            Formula::Forall { var, lo, hi, body } => Formula::Forall {
                var: var.clone(),
                lo: self.lift_term(lo),
                hi: self.lift_term(hi),
                body: Box::new(self.lift_formula(body)),
            },
        }
    }

    fn lift_term(&mut self, t: &Term) -> Term {
        match t {
            Term::Int(_) | Term::Var(_) => t.clone(),
            Term::Add(a, b) => Term::add(self.lift_term(a), self.lift_term(b)),
            Term::Sub(a, b) => Term::sub(self.lift_term(a), self.lift_term(b)),
            Term::Mul(a, b) => Term::mul(self.lift_term(a), self.lift_term(b)),
            Term::Neg(a) => Term::neg(self.lift_term(a)),
            Term::Len(a) => match a.as_ref() {
                Term::Store(base, _, _) => self.lift_term(&Term::Len(base.clone())),
                Term::Ite(c, th, el) => {
                    let lifted_ite = Term::Ite(
                        c.clone(),
                        Box::new(Term::Len(th.clone())),
                        Box::new(Term::Len(el.clone())),
                    );
                    self.lift_term(&lifted_ite)
                }
                _ => Term::Len(Box::new(self.lift_term(a))),
            },
            Term::Field(a, fld) => match a.as_ref() {
                Term::Ite(c, th, el) => {
                    let rw = Term::Ite(
                        c.clone(),
                        Box::new(Term::Field(th.clone(), fld.clone())),
                        Box::new(Term::Field(el.clone(), fld.clone())),
                    );
                    self.lift_term(&rw)
                }
                _ => Term::Field(Box::new(self.lift_term(a)), fld.clone()),
            },
            Term::Select(a, j) => match a.as_ref() {
                Term::Store(base, i, v) => {
                    let rw = Term::Ite(
                        Box::new(Formula::Eq(i.as_ref().clone(), j.as_ref().clone())),
                        v.clone(),
                        Box::new(Term::Select(base.clone(), j.clone())),
                    );
                    self.lift_term(&rw)
                }
                Term::Ite(c, th, el) => {
                    let rw = Term::Ite(
                        c.clone(),
                        Box::new(Term::Select(th.clone(), j.clone())),
                        Box::new(Term::Select(el.clone(), j.clone())),
                    );
                    self.lift_term(&rw)
                }
                _ => Term::Select(Box::new(self.lift_term(a)), Box::new(self.lift_term(j))),
            },
            Term::Store(a, i, v) => Term::Store(
                Box::new(self.lift_term(a)),
                Box::new(self.lift_term(i)),
                Box::new(self.lift_term(v)),
            ),
            Term::Tag(a) => match a.as_ref() {
                Term::Ite(c, th, el) => {
                    let rw = Term::Ite(
                        c.clone(),
                        Box::new(Term::Tag(th.clone())),
                        Box::new(Term::Tag(el.clone())),
                    );
                    self.lift_term(&rw)
                }
                _ => Term::Tag(Box::new(self.lift_term(a))),
            },
            Term::Payload(a) => match a.as_ref() {
                Term::Ite(c, th, el) => {
                    let rw = Term::Ite(
                        c.clone(),
                        Box::new(Term::Payload(th.clone())),
                        Box::new(Term::Payload(el.clone())),
                    );
                    self.lift_term(&rw)
                }
                _ => Term::Payload(Box::new(self.lift_term(a))),
            },
            Term::App(name, args) => {
                Term::App(name.clone(), args.iter().map(|x| self.lift_term(x)).collect())
            }
            Term::Ite(c, th, el) => {
                let lc = self.lift_formula(c);
                let lt = self.lift_term(th);
                let le = self.lift_term(el);
                if lt == le {
                    return lt;
                }
                let key = (lc.clone(), lt.clone(), le.clone());
                if let Some(cached) = self.ite_cache.get(&key) {
                    return cached.clone();
                }
                let v = self.fresh_var("ite");
                self.extra.push(Formula::Or(vec![
                    Formula::And(vec![lc.clone(), Formula::Eq(v.clone(), lt)]),
                    Formula::And(vec![Formula::not(lc), Formula::Eq(v.clone(), le)]),
                ]));
                self.ite_cache.insert(key, v.clone());
                v
            }
            Term::Div(a, b) | Term::Mod(a, b) => {
                let la = self.lift_term(a);
                let lb = self.lift_term(b);
                let (q, r) = self.axiomatize_div_mod(la, lb);
                if matches!(t, Term::Div(_, _)) { q } else { r }
            }
        }
    }

    fn axiomatize_div_mod(&mut self, a: Term, b: Term) -> (Term, Term) {
        if let Some(pair) = self.div_cache.get(&(a.clone(), b.clone())) {
            return pair.clone();
        }
        let q = self.fresh_var("q");
        let r = self.fresh_var("r");
        if let Term::Int(k) = b {
            if k > 0 {
                // Exact linear axiomatization of truncating integer division by constant k > 0
                self.extra.push(Formula::Eq(
                    a.clone(),
                    Term::add(Term::mul(Term::Int(k), q.clone()), r.clone()),
                ));
                self.extra.push(Formula::implies(
                    Formula::Ge(a.clone(), Term::Int(0)),
                    Formula::And(vec![
                        Formula::Ge(r.clone(), Term::Int(0)),
                        Formula::Le(r.clone(), Term::Int(k - 1)),
                    ]),
                ));
                self.extra.push(Formula::implies(
                    Formula::Lt(a.clone(), Term::Int(0)),
                    Formula::And(vec![
                        Formula::Ge(r.clone(), Term::Int(-(k - 1))),
                        Formula::Le(r.clone(), Term::Int(0)),
                    ]),
                ));
            } else {
                self.has_approx = true;
            }
        } else {
            self.has_approx = true;
            self.extra.push(Formula::implies(
                Formula::And(vec![
                    Formula::Gt(b.clone(), Term::Int(0)),
                    Formula::Ge(a.clone(), Term::Int(0)),
                ]),
                Formula::And(vec![
                    Formula::Ge(r.clone(), Term::Int(0)),
                    Formula::Lt(r.clone(), b.clone()),
                    Formula::Ge(q.clone(), Term::Int(0)),
                    Formula::Le(q.clone(), a.clone()),
                ]),
            ));
        }
        self.div_cache.insert((a, b), (q.clone(), r.clone()));
        (q, r)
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
