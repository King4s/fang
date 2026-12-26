use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

use crate::prover::ProofOutcome;
use crate::prover_lift::formula_has_forall;
use crate::vcgen::{Formula, Term, VerificationCondition};

/// Serialize a verification condition into an SMT-LIB2 refutation query.
pub fn vc_to_smtlib2(vc: &VerificationCondition) -> String {
    if let Some(fp_smt) = crate::smtlib_fp::try_vc_to_smtlib2_fp(vc) {
        return fp_smt;
    }
    let mut ints = BTreeSet::new();
    let mut bools = BTreeSet::new();

    let premises: Vec<Formula> = vc.premises.iter().map(rewrite_mccarthy_formula).collect();
    let goal = rewrite_mccarthy_formula(&vc.goal);

    for p in &premises {
        collect_formula_vars(p, &mut ints, &mut bools);
    }
    collect_formula_vars(&goal, &mut ints, &mut bools);

    let mut out = String::new();
    out.push_str(&format!("; Fang VC #{} [{}] in {}\n", vc.id, vc.kind, vc.function));
    out.push_str(&format!("; {}\n", vc.description));
    let has_forall = premises.iter().any(formula_has_forall) || formula_has_forall(&goal);
    if has_forall {
        out.push_str("(set-logic ALL)\n");
    } else {
        out.push_str("(set-logic QF_NIA)\n");
    }
    out.push_str("(set-option :produce-models true)\n");

    for v in &ints {
        out.push_str(&format!("(declare-const {} Int)\n", sanitize_sym(v)));
    }
    for v in &bools {
        out.push_str(&format!("(declare-const {} Bool)\n", sanitize_sym(v)));
    }
    if premises.iter().any(formula_uses_int_div_mod) || formula_uses_int_div_mod(&goal) {
        out.push_str(TDIV_TREM_DEFS);
    }
    for p in &premises {
        out.push_str(&format!("(assert {})\n", fmt_formula(p)));
    }
    out.push_str(&format!("(assert (not {}))\n", fmt_formula(&goal)));
    out.push_str("(check-sat)\n");
    out.push_str("(get-model)\n");
    out
}

/// Execute `z3 -in` on an SMT-LIB2 script if Z3 is installed on PATH.
pub fn run_z3(smt: &str) -> Result<ProofOutcome, String> {
    let mut child = Command::new("z3")
        .args(["-in", "-T:10"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not spawn z3: {}", e))?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(smt.as_bytes())
            .map_err(|e| format!("failed to write to z3 stdin: {}", e))?;
    }

    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting for z3: {}", e))?;

    let stdout = String::from_utf8_lossy(&output.stdout);
    let first_line = stdout.lines().next().unwrap_or("").trim();
    match first_line {
        "unsat" => Ok(ProofOutcome::Proved),
        "sat" => Ok(ProofOutcome::Refuted {
            counterexample: parse_z3_model(&stdout),
        }),
        "unknown" => Ok(ProofOutcome::Unknown {
            reason: "z3 returned unknown".into(),
        }),
        other => Err(format!("unexpected z3 output: {}", other)),
    }
}

fn parse_z3_model(output: &str) -> Vec<(String, String)> {
    let mut res = Vec::new();
    let lines: Vec<&str> = output.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i].trim();
        if line.starts_with("(define-fun ") {
            let rest = &line["(define-fun ".len()..];
            if let Some(name) = rest.split_whitespace().next() {
                if !name.starts_with("__") {
                    let val = lines
                        .get(i + 1)
                        .map(|s| s.trim().trim_end_matches(')').to_string())
                        .unwrap_or_default();
                    if !val.is_empty() {
                        res.push((name.to_string(), val));
                    }
                }
            }
        }
        i += 1;
    }
    res
}

pub(crate) const TDIV_TREM_DEFS: &str = "\
(define-fun __fang_tdiv ((a Int) (b Int)) Int (ite (>= a 0) (div a b) (ite (= (mod a b) 0) (div a b) (ite (> b 0) (+ (div a b) 1) (- (div a b) 1)))))\n\
(define-fun __fang_trem ((a Int) (b Int)) Int (- a (* (__fang_tdiv a b) b)))\n";

pub(crate) fn vc_uses_int_div_mod(vc: &VerificationCondition) -> bool {
    vc.premises.iter().any(formula_uses_int_div_mod) || formula_uses_int_div_mod(&vc.goal)
}

fn formula_uses_int_div_mod(f: &Formula) -> bool {
    match f {
        Formula::Bool(_) | Formula::Atom(_) => false,
        Formula::Eq(a, b)
        | Formula::Ne(a, b)
        | Formula::Lt(a, b)
        | Formula::Le(a, b)
        | Formula::Gt(a, b)
        | Formula::Ge(a, b) => term_uses_int_div_mod(a) || term_uses_int_div_mod(b),
        Formula::Not(a) => formula_uses_int_div_mod(a),
        Formula::And(vs) | Formula::Or(vs) => vs.iter().any(formula_uses_int_div_mod),
        Formula::Implies(a, b) => formula_uses_int_div_mod(a) || formula_uses_int_div_mod(b),
        Formula::Forall { lo, hi, body, .. } => {
            term_uses_int_div_mod(lo) || term_uses_int_div_mod(hi) || formula_uses_int_div_mod(body)
        }
    }
}

fn term_uses_int_div_mod(t: &Term) -> bool {
    match t {
        Term::Div(_, _) | Term::Mod(_, _) => true,
        Term::Int(_) | Term::Var(_) => false,
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Select(a, b) => {
            term_uses_int_div_mod(a) || term_uses_int_div_mod(b)
        }
        Term::Store(a, b, c) => {
            term_uses_int_div_mod(a) || term_uses_int_div_mod(b) || term_uses_int_div_mod(c)
        }
        Term::Neg(a) | Term::Len(a) | Term::Field(a, _) | Term::Tag(a) | Term::Payload(a) => {
            term_uses_int_div_mod(a)
        }
        Term::Ite(c, th, el) => {
            formula_uses_int_div_mod(c) || term_uses_int_div_mod(th) || term_uses_int_div_mod(el)
        }
        Term::App(_, args) => args.iter().any(term_uses_int_div_mod),
    }
}

pub(crate) fn sanitize_sym(s: &str) -> String {
    if s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        s.to_string()
    } else {
        format!("|{}|", s.replace('|', "_"))
    }
}

fn collect_formula_vars(f: &Formula, ints: &mut BTreeSet<String>, bools: &mut BTreeSet<String>) {
    match f {
        Formula::Bool(_) => {}
        Formula::Atom(a) => {
            bools.insert(a.clone());
        }
        Formula::Eq(a, b)
        | Formula::Ne(a, b)
        | Formula::Lt(a, b)
        | Formula::Le(a, b)
        | Formula::Gt(a, b)
        | Formula::Ge(a, b) => {
            collect_term_vars(a, ints, bools);
            collect_term_vars(b, ints, bools);
        }
        Formula::Not(a) => collect_formula_vars(a, ints, bools),
        Formula::And(vs) | Formula::Or(vs) => {
            for v in vs {
                collect_formula_vars(v, ints, bools);
            }
        }
        Formula::Implies(a, b) => {
            collect_formula_vars(a, ints, bools);
            collect_formula_vars(b, ints, bools);
        }
        Formula::Forall { var, lo, hi, body } => {
            collect_term_vars(lo, ints, bools);
            collect_term_vars(hi, ints, bools);
            let had = ints.contains(var);
            collect_formula_vars(body, ints, bools);
            if !had {
                ints.remove(var);
            }
        }
    }
}

fn collect_term_vars(t: &Term, ints: &mut BTreeSet<String>, bools: &mut BTreeSet<String>) {
    match t {
        Term::Int(_) => {}
        Term::Var(v) => {
            ints.insert(v.clone());
        }
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Div(a, b)
        | Term::Mod(a, b) => {
            collect_term_vars(a, ints, bools);
            collect_term_vars(b, ints, bools);
        }
        Term::Neg(a) => collect_term_vars(a, ints, bools),
        Term::Ite(c, th, el) => {
            collect_formula_vars(c, ints, bools);
            collect_term_vars(th, ints, bools);
            collect_term_vars(el, ints, bools);
        }
        other => {
            ints.insert(other.to_string());
        }
    }
}

fn fmt_formula(f: &Formula) -> String {
    match f {
        Formula::Bool(b) => b.to_string(),
        Formula::Atom(a) => sanitize_sym(a),
        Formula::Eq(a, b) => format!("(= {} {})", fmt_term(a), fmt_term(b)),
        Formula::Ne(a, b) => format!("(distinct {} {})", fmt_term(a), fmt_term(b)),
        Formula::Lt(a, b) => format!("(< {} {})", fmt_term(a), fmt_term(b)),
        Formula::Le(a, b) => format!("(<= {} {})", fmt_term(a), fmt_term(b)),
        Formula::Gt(a, b) => format!("(> {} {})", fmt_term(a), fmt_term(b)),
        Formula::Ge(a, b) => format!("(>= {} {})", fmt_term(a), fmt_term(b)),
        Formula::Not(a) => format!("(not {})", fmt_formula(a)),
        Formula::And(vs) => {
            if vs.is_empty() {
                "true".into()
            } else {
                let s: Vec<String> = vs.iter().map(fmt_formula).collect();
                format!("(and {})", s.join(" "))
            }
        }
        Formula::Or(vs) => {
            if vs.is_empty() {
                "false".into()
            } else {
                let s: Vec<String> = vs.iter().map(fmt_formula).collect();
                format!("(or {})", s.join(" "))
            }
        }
        Formula::Implies(a, b) => format!("(=> {} {})", fmt_formula(a), fmt_formula(b)),
        Formula::Forall { var, lo, hi, body } => format!(
            "(forall (({v} Int)) (=> (and (<= {lo} {v}) (< {v} {hi})) {body}))",
            v = sanitize_sym(var),
            lo = fmt_term(lo),
            hi = fmt_term(hi),
            body = fmt_formula(body)
        ),
    }
}

fn fmt_term(t: &Term) -> String {
    match t {
        Term::Int(n) => {
            if *n < 0 {
                format!("(- {})", n.unsigned_abs())
            } else {
                n.to_string()
            }
        }
        Term::Var(v) => sanitize_sym(v),
        Term::Add(a, b) => format!("(+ {} {})", fmt_term(a), fmt_term(b)),
        Term::Sub(a, b) => format!("(- {} {})", fmt_term(a), fmt_term(b)),
        Term::Mul(a, b) => format!("(* {} {})", fmt_term(a), fmt_term(b)),
        Term::Div(a, b) => format!("(__fang_tdiv {} {})", fmt_term(a), fmt_term(b)),
        Term::Mod(a, b) => format!("(__fang_trem {} {})", fmt_term(a), fmt_term(b)),
        Term::Neg(a) => format!("(- {})", fmt_term(a)),
        Term::Ite(c, th, el) => format!("(ite {} {} {})", fmt_formula(c), fmt_term(th), fmt_term(el)),
        other => sanitize_sym(&other.to_string()),
    }
}

fn rewrite_mccarthy_formula(f: &Formula) -> Formula {
    match f {
        Formula::Bool(_) | Formula::Atom(_) => f.clone(),
        Formula::Eq(a, b) => Formula::Eq(rewrite_mccarthy_term(a), rewrite_mccarthy_term(b)),
        Formula::Ne(a, b) => Formula::Ne(rewrite_mccarthy_term(a), rewrite_mccarthy_term(b)),
        Formula::Lt(a, b) => Formula::Lt(rewrite_mccarthy_term(a), rewrite_mccarthy_term(b)),
        Formula::Le(a, b) => Formula::Le(rewrite_mccarthy_term(a), rewrite_mccarthy_term(b)),
        Formula::Gt(a, b) => Formula::Gt(rewrite_mccarthy_term(a), rewrite_mccarthy_term(b)),
        Formula::Ge(a, b) => Formula::Ge(rewrite_mccarthy_term(a), rewrite_mccarthy_term(b)),
        Formula::Not(a) => Formula::Not(Box::new(rewrite_mccarthy_formula(a))),
        Formula::And(vs) => Formula::And(vs.iter().map(rewrite_mccarthy_formula).collect()),
        Formula::Or(vs) => Formula::Or(vs.iter().map(rewrite_mccarthy_formula).collect()),
        Formula::Implies(a, b) => Formula::Implies(
            Box::new(rewrite_mccarthy_formula(a)),
            Box::new(rewrite_mccarthy_formula(b)),
        ),
        Formula::Forall { var, lo, hi, body } => Formula::Forall {
            var: var.clone(),
            lo: rewrite_mccarthy_term(lo),
            hi: rewrite_mccarthy_term(hi),
            body: Box::new(rewrite_mccarthy_formula(body)),
        },
    }
}

fn rewrite_mccarthy_term(t: &Term) -> Term {
    match t {
        Term::Int(_) | Term::Var(_) => t.clone(),
        Term::Add(a, b) => Term::Add(Box::new(rewrite_mccarthy_term(a)), Box::new(rewrite_mccarthy_term(b))),
        Term::Sub(a, b) => Term::Sub(Box::new(rewrite_mccarthy_term(a)), Box::new(rewrite_mccarthy_term(b))),
        Term::Mul(a, b) => Term::Mul(Box::new(rewrite_mccarthy_term(a)), Box::new(rewrite_mccarthy_term(b))),
        Term::Div(a, b) => Term::Div(Box::new(rewrite_mccarthy_term(a)), Box::new(rewrite_mccarthy_term(b))),
        Term::Mod(a, b) => Term::Mod(Box::new(rewrite_mccarthy_term(a)), Box::new(rewrite_mccarthy_term(b))),
        Term::Neg(a) => Term::Neg(Box::new(rewrite_mccarthy_term(a))),
        Term::Ite(c, th, el) => Term::Ite(
            Box::new(rewrite_mccarthy_formula(c)),
            Box::new(rewrite_mccarthy_term(th)),
            Box::new(rewrite_mccarthy_term(el)),
        ),
        Term::App(name, args) => {
            Term::App(name.clone(), args.iter().map(rewrite_mccarthy_term).collect())
        }
        Term::Store(a, i, v) => Term::Store(
            Box::new(rewrite_mccarthy_term(a)),
            Box::new(rewrite_mccarthy_term(i)),
            Box::new(rewrite_mccarthy_term(v)),
        ),
        Term::Select(a, j) => {
            let a_rw = rewrite_mccarthy_term(a);
            let j_rw = rewrite_mccarthy_term(j);
            match a_rw {
                Term::Store(base, i, v) => Term::Ite(
                    Box::new(Formula::Eq(*i, j_rw.clone())),
                    v,
                    Box::new(rewrite_mccarthy_term(&Term::Select(base, Box::new(j_rw)))),
                ),
                Term::Ite(c, th, el) => Term::Ite(
                    c,
                    Box::new(rewrite_mccarthy_term(&Term::Select(th, Box::new(j_rw.clone())))),
                    Box::new(rewrite_mccarthy_term(&Term::Select(el, Box::new(j_rw)))),
                ),
                other => Term::Select(Box::new(other), Box::new(j_rw)),
            }
        }
        Term::Len(a) => match rewrite_mccarthy_term(a) {
            Term::Store(base, _, _) => rewrite_mccarthy_term(&Term::Len(base)),
            Term::Ite(c, th, el) => Term::Ite(
                c,
                Box::new(rewrite_mccarthy_term(&Term::Len(th))),
                Box::new(rewrite_mccarthy_term(&Term::Len(el))),
            ),
            other => Term::Len(Box::new(other)),
        },
        Term::Field(a, fld) => match rewrite_mccarthy_term(a) {
            Term::Ite(c, th, el) => Term::Ite(
                c,
                Box::new(rewrite_mccarthy_term(&Term::Field(th, fld.clone()))),
                Box::new(rewrite_mccarthy_term(&Term::Field(el, fld.clone()))),
            ),
            other => Term::Field(Box::new(other), fld.clone()),
        },
        Term::Tag(a) => match rewrite_mccarthy_term(a) {
            Term::Ite(c, th, el) => Term::Ite(
                c,
                Box::new(rewrite_mccarthy_term(&Term::Tag(th))),
                Box::new(rewrite_mccarthy_term(&Term::Tag(el))),
            ),
            other => Term::Tag(Box::new(other)),
        },
        Term::Payload(a) => match rewrite_mccarthy_term(a) {
            Term::Ite(c, th, el) => Term::Ite(
                c,
                Box::new(rewrite_mccarthy_term(&Term::Payload(th))),
                Box::new(rewrite_mccarthy_term(&Term::Payload(el))),
            ),
            other => Term::Payload(Box::new(other)),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Span;
    use crate::formula::VcKind;

    #[test]
    fn smtlib2_rewrites_mccarthy_select_store() {
        let vc = VerificationCondition {
            id: 1,
            function: "set".into(),
            kind: VcKind::Postcondition,
            description: "postcondition of 'set' holds".into(),
            span: Span { file_id: 0, line: 1, col: 1, len: 1 },
            premises: vec![Formula::Eq(
                Term::Len(Box::new(Term::Store(
                    Box::new(Term::Var("a".into())),
                    Box::new(Term::Int(1)),
                    Box::new(Term::Var("v".into())),
                ))),
                Term::Len(Box::new(Term::Var("a".into()))),
            )],
            goal: Formula::Eq(
                Term::Select(
                    Box::new(Term::Store(
                        Box::new(Term::Var("a".into())),
                        Box::new(Term::Int(1)),
                        Box::new(Term::Var("v".into())),
                    )),
                    Box::new(Term::Int(1)),
                ),
                Term::Var("v".into()),
            ),
        };
        let smt = vc_to_smtlib2(&vc);
        assert!(smt.contains("(set-logic QF_NIA)"), "smt:\n{}", smt);
        assert!(smt.contains("(ite (= 1 1) v"), "smt:\n{}", smt);
        assert!(!smt.contains("|store(a, 1, v)[1]|"), "smt:\n{}", smt);
        assert!(!smt.contains("|len(store(a, 1, v))|"), "smt:\n{}", smt);
    }
}
