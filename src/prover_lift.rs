use std::collections::{HashMap, HashSet};

use crate::formula::{Formula, Term};

/// Sound cone-of-influence premise pruning: returns the subset of `premises`
/// transitively connected by shared variables to `goal`. Proving `subset => goal`
/// strictly implies `premises => goal`.
pub(crate) fn coi_prune(premises: &[Formula], goal: &Formula) -> Vec<Formula> {
    let mut relevant = HashSet::new();
    collect_formula_vars(goal, &mut relevant);
    let mut kept = vec![false; premises.len()];
    let p_vars: Vec<HashSet<String>> = premises
        .iter()
        .map(|p| {
            let mut s = HashSet::new();
            collect_formula_vars(p, &mut s);
            s
        })
        .collect();
    for _ in 0..16 {
        let mut changed = false;
        for (idx, vars) in p_vars.iter().enumerate() {
            if kept[idx] {
                continue;
            }
            if vars.iter().any(|v| relevant.contains(v)) {
                kept[idx] = true;
                changed = true;
                for v in vars {
                    relevant.insert(v.clone());
                }
            }
        }
        if !changed {
            break;
        }
    }
    premises
        .iter()
        .enumerate()
        .filter(|(i, _)| kept[*i])
        .map(|(_, p)| p.clone())
        .collect()
}

fn collect_formula_vars(f: &Formula, out: &mut HashSet<String>) {
    match f {
        Formula::Bool(_) => {}
        Formula::Atom(s) => {
            out.insert(s.clone());
        }
        Formula::Not(a) => collect_formula_vars(a, out),
        Formula::And(vs) | Formula::Or(vs) => {
            for v in vs {
                collect_formula_vars(v, out);
            }
        }
        Formula::Implies(a, b) => {
            collect_formula_vars(a, out);
            collect_formula_vars(b, out);
        }
        Formula::Eq(a, b)
        | Formula::Ne(a, b)
        | Formula::Lt(a, b)
        | Formula::Le(a, b)
        | Formula::Gt(a, b)
        | Formula::Ge(a, b) => {
            collect_term_vars(a, out);
            collect_term_vars(b, out);
        }
        Formula::Forall { var, lo, hi, body } => {
            collect_term_vars(lo, out);
            collect_term_vars(hi, out);
            collect_formula_vars(body, out);
            out.remove(var);
        }
    }
}

fn collect_term_vars(t: &Term, out: &mut HashSet<String>) {
    match t {
        Term::Int(_) => {}
        Term::Var(v) => {
            out.insert(v.clone());
        }
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Div(a, b)
        | Term::Mod(a, b)
        | Term::Select(a, b) => {
            collect_term_vars(a, out);
            collect_term_vars(b, out);
        }
        Term::Store(a, i, v) => {
            collect_term_vars(a, out);
            collect_term_vars(i, out);
            collect_term_vars(v, out);
        }
        Term::Neg(a) | Term::Len(a) | Term::Tag(a) | Term::Payload(a) | Term::Field(a, _) => {
            collect_term_vars(a, out);
        }
        Term::Ite(c, th, el) => {
            collect_formula_vars(c, out);
            collect_term_vars(th, out);
            collect_term_vars(el, out);
        }
        Term::App(_, args) => {
            for a in args {
                collect_term_vars(a, out);
            }
        }
    }
}

pub(crate) fn formula_has_forall(f: &Formula) -> bool {
    match f {
        Formula::Forall { .. } => true,
        Formula::Not(a) => formula_has_forall(a),
        Formula::And(vs) | Formula::Or(vs) => vs.iter().any(formula_has_forall),
        Formula::Implies(a, b) => formula_has_forall(a) || formula_has_forall(b),
        _ => false,
    }
}

pub(crate) fn formula_needs_lift(f: &Formula) -> bool {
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

pub(crate) fn term_needs_lift(t: &Term) -> bool {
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

#[derive(Default, Clone)]
pub(crate) struct LiftCtx {
    next_id: usize,
    pub(crate) extra: Vec<Formula>,
    div_cache: HashMap<(Term, Term), (Term, Term)>,
    ite_cache: HashMap<(Formula, Term, Term), Term>,
    selects: HashMap<Term, Vec<Term>>,
    pub(crate) has_approx: bool,
}

impl LiftCtx {
    fn fresh_var(&mut self, prefix: &str) -> Term {
        let id = self.next_id;
        self.next_id += 1;
        Term::Var(format!("__smt_{}_{}", prefix, id))
    }

    pub(crate) fn lift_formula(&mut self, f: &Formula) -> Formula {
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
                _ => {
                    let la = self.lift_term(a);
                    let lj = self.lift_term(j);
                    let sel = Term::Select(Box::new(la.clone()), Box::new(lj.clone()));
                    let lj_sk = matches!(&lj, Term::Var(v) if v.starts_with("__sk_"));
                    let seen = self.selects.entry(la.clone()).or_default();
                    if !seen.contains(&lj) {
                        for prev in seen.iter() {
                            let prev_sk = matches!(prev, Term::Var(v) if v.starts_with("__sk_"));
                            if lj_sk || prev_sk {
                                self.extra.push(Formula::implies(
                                    Formula::Eq(prev.clone(), lj.clone()),
                                    Formula::Eq(
                                        Term::Select(Box::new(la.clone()), Box::new(prev.clone())),
                                        sel.clone(),
                                    ),
                                ));
                            }
                        }
                        if seen.len() < 12 {
                            seen.push(lj.clone());
                        }
                    }
                    sel
                }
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
                if let Term::Int(k) = lb {
                    if k > 0 {
                        if let Some((factor, x)) = match &la {
                            Term::Mul(l, r) => match (l.as_ref(), r.as_ref()) {
                                (Term::Int(m), other) if m % k == 0 => Some((*m / k, other.clone())),
                                (other, Term::Int(m)) if m % k == 0 => Some((*m / k, other.clone())),
                                _ => None,
                            },
                            _ => None,
                        } {
                            return if matches!(t, Term::Div(_, _)) {
                                if factor == 1 { x } else { Term::mul(Term::Int(factor), x) }
                            } else {
                                Term::Int(0)
                            };
                        }
                    }
                }
                let (q, r) = self.axiomatize_div_mod(la, lb);
                if matches!(t, Term::Div(_, _)) {
                    q
                } else {
                    r
                }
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
