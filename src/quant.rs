use std::collections::BTreeSet;

use crate::formula::{Formula, Term};

/// Substitute occurrences of variable `var` with `replacement` inside a `Term`.
pub fn subst_term(t: &Term, var: &str, replacement: &Term) -> Term {
    match t {
        Term::Int(_) => t.clone(),
        Term::Var(v) if v == var => replacement.clone(),
        Term::Var(_) => t.clone(),
        Term::Add(a, b) => Term::add(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Term::Sub(a, b) => Term::sub(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Term::Mul(a, b) => Term::mul(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Term::Div(a, b) => Term::div(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Term::Mod(a, b) => Term::rem(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Term::Neg(a) => Term::neg(subst_term(a, var, replacement)),
        Term::Len(a) => Term::Len(Box::new(subst_term(a, var, replacement))),
        Term::Field(a, f) => Term::Field(Box::new(subst_term(a, var, replacement)), f.clone()),
        Term::Select(a, i) => Term::Select(
            Box::new(subst_term(a, var, replacement)),
            Box::new(subst_term(i, var, replacement)),
        ),
        Term::Store(a, i, v) => Term::Store(
            Box::new(subst_term(a, var, replacement)),
            Box::new(subst_term(i, var, replacement)),
            Box::new(subst_term(v, var, replacement)),
        ),
        Term::Tag(a) => Term::Tag(Box::new(subst_term(a, var, replacement))),
        Term::Payload(a) => Term::Payload(Box::new(subst_term(a, var, replacement))),
        Term::Ite(c, th, el) => Term::Ite(
            Box::new(subst_formula(c, var, replacement)),
            Box::new(subst_term(th, var, replacement)),
            Box::new(subst_term(el, var, replacement)),
        ),
        Term::App(name, args) => Term::App(
            name.clone(),
            args.iter().map(|a| subst_term(a, var, replacement)).collect(),
        ),
    }
}

/// Substitute occurrences of variable `var` with `replacement` inside a `Formula`.
pub fn subst_formula(f: &Formula, var: &str, replacement: &Term) -> Formula {
    match f {
        Formula::Bool(_) | Formula::Atom(_) => f.clone(),
        Formula::Eq(a, b) => Formula::Eq(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Formula::Ne(a, b) => Formula::Ne(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Formula::Lt(a, b) => Formula::Lt(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Formula::Le(a, b) => Formula::Le(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Formula::Gt(a, b) => Formula::Gt(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Formula::Ge(a, b) => Formula::Ge(subst_term(a, var, replacement), subst_term(b, var, replacement)),
        Formula::Not(a) => Formula::not(subst_formula(a, var, replacement)),
        Formula::And(vs) => Formula::And(vs.iter().map(|x| subst_formula(x, var, replacement)).collect()),
        Formula::Or(vs) => Formula::Or(vs.iter().map(|x| subst_formula(x, var, replacement)).collect()),
        Formula::Implies(a, b) => Formula::implies(
            subst_formula(a, var, replacement),
            subst_formula(b, var, replacement),
        ),
        Formula::Forall { var: bvar, lo, hi, body } => {
            let nlo = subst_term(lo, var, replacement);
            let nhi = subst_term(hi, var, replacement);
            if bvar == var {
                Formula::Forall { var: bvar.clone(), lo: nlo, hi: nhi, body: body.clone() }
            } else {
                Formula::Forall {
                    var: bvar.clone(),
                    lo: nlo,
                    hi: nhi,
                    body: Box::new(subst_formula(body, var, replacement)),
                }
            }
        }
    }
}

/// Collect candidate instantiation terms from a formula for positive `forall` axioms.
pub fn collect_candidates(f: &Formula, out: &mut BTreeSet<String>, terms: &mut Vec<Term>) {
    let mut push = |t: &Term| {
        let key = t.to_string();
        if terms.len() < 24 && out.insert(key) {
            terms.push(t.clone());
        }
    };
    match f {
        Formula::Bool(_) | Formula::Atom(_) => {}
        Formula::Eq(a, b)
        | Formula::Ne(a, b)
        | Formula::Lt(a, b)
        | Formula::Le(a, b)
        | Formula::Gt(a, b)
        | Formula::Ge(a, b) => {
            collect_term_candidates(a, &mut push);
            collect_term_candidates(b, &mut push);
        }
        Formula::Not(a) => collect_candidates(a, out, terms),
        Formula::And(vs) | Formula::Or(vs) => {
            for v in vs {
                collect_candidates(v, out, terms);
            }
        }
        Formula::Implies(a, b) => {
            collect_candidates(a, out, terms);
            collect_candidates(b, out, terms);
        }
        Formula::Forall { lo, hi, body, .. } => {
            push(lo);
            push(&Term::sub(hi.clone(), Term::Int(1)));
            push(&Term::Int(0));
            collect_term_candidates(lo, &mut push);
            collect_term_candidates(hi, &mut push);
            collect_candidates(body, out, terms);
        }
    }
}

fn collect_term_candidates<F: FnMut(&Term)>(t: &Term, push: &mut F) {
    match t {
        Term::Var(_) => push(t),
        Term::Select(_, idx) => {
            push(idx);
            collect_term_candidates(idx, push);
        }
        Term::Store(a, idx, v) => {
            push(idx);
            collect_term_candidates(a, push);
            collect_term_candidates(idx, push);
            collect_term_candidates(v, push);
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            collect_term_candidates(a, push);
            collect_term_candidates(b, push);
        }
        Term::Neg(a) | Term::Len(a) | Term::Tag(a) | Term::Payload(a) | Term::Field(a, _) => {
            collect_term_candidates(a, push);
        }
        Term::Ite(_, th, el) => {
            collect_term_candidates(th, push);
            collect_term_candidates(el, push);
        }
        Term::App(_, args) => {
            for a in args {
                collect_term_candidates(a, push);
            }
        }
        Term::Int(_) => {}
    }
}

/// Replace `Term::Forall` in negative polarity via Skolemization and extract positive `Forall`s.
pub fn extract_and_skolemize(
    f: Formula,
    neg: bool,
    sk_counter: &mut usize,
    skolem_vars: &mut Vec<Term>,
    pos_foralls: &mut Vec<(String, Term, Term, Formula)>,
) -> Formula {
    match (f, neg) {
        (Formula::Not(a), n) => {
            extract_and_skolemize(*a, !n, sk_counter, skolem_vars, pos_foralls)
        }
        (Formula::Implies(a, b), false) => Formula::Or(vec![
            extract_and_skolemize(*a, true, sk_counter, skolem_vars, pos_foralls),
            extract_and_skolemize(*b, false, sk_counter, skolem_vars, pos_foralls),
        ]),
        (Formula::Implies(a, b), true) => Formula::And(vec![
            extract_and_skolemize(*a, false, sk_counter, skolem_vars, pos_foralls),
            extract_and_skolemize(*b, true, sk_counter, skolem_vars, pos_foralls),
        ]),
        (Formula::And(vs), false) => Formula::And(
            vs.into_iter()
                .map(|x| extract_and_skolemize(x, false, sk_counter, skolem_vars, pos_foralls))
                .collect(),
        ),
        (Formula::And(vs), true) => Formula::Or(
            vs.into_iter()
                .map(|x| extract_and_skolemize(x, true, sk_counter, skolem_vars, pos_foralls))
                .collect(),
        ),
        (Formula::Or(vs), false) => Formula::Or(
            vs.into_iter()
                .map(|x| extract_and_skolemize(x, false, sk_counter, skolem_vars, pos_foralls))
                .collect(),
        ),
        (Formula::Or(vs), true) => Formula::And(
            vs.into_iter()
                .map(|x| extract_and_skolemize(x, true, sk_counter, skolem_vars, pos_foralls))
                .collect(),
        ),
        (Formula::Forall { var, lo, hi, body }, true) => {
            // ¬(∀k ∈ [lo, hi). P(k)) ≡ ∃sk. lo <= sk ∧ sk < hi ∧ ¬P(sk)
            let id = *sk_counter;
            *sk_counter += 1;
            let sk = Term::Var(format!("__sk_{}_{}", var, id));
            skolem_vars.push(sk.clone());
            let sub = subst_formula(&body, &var, &sk);
            let neg_body = extract_and_skolemize(sub, true, sk_counter, skolem_vars, pos_foralls);
            Formula::And(vec![
                Formula::Le(lo, sk.clone()),
                Formula::Lt(sk, hi),
                neg_body,
            ])
        }
        (Formula::Forall { var, lo, hi, body }, false) => {
            pos_foralls.push((var, lo, hi, *body));
            Formula::Bool(true)
        }
        (other, false) => other,
        (other, true) => Formula::not(other),
    }
}
