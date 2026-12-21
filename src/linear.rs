use crate::formula::{Formula, Term};
use crate::linear_fm::{run_fourier_motzkin, LinearIneq, VarTable};

pub enum BranchRes {
    Unsat,
    Sat(Vec<(String, String)>),
    Unknown(String),
}

enum NonlinOp {
    Mul(u32, Term, Term),
    DivConst(u32, Term, i128),
    ModConst(u32, Term, i128),
}

#[derive(Default)]
struct LinExpr {
    coeffs: Vec<(u32, i128)>,
    constant: i128,
}

impl LinExpr {
    fn add_term(
        &mut self,
        term: &Term,
        scale: i128,
        vars: &mut VarTable,
        approx: &mut bool,
        nonlin_ops: &mut Vec<NonlinOp>,
    ) -> bool {
        match term {
            Term::Int(n) => {
                if let Some(prod) = scale.checked_mul(*n) {
                    if let Some(sum) = self.constant.checked_add(prod) {
                        self.constant = sum;
                        return true;
                    }
                }
                false
            }
            Term::Var(v) => {
                let id = vars.intern(v);
                self.add_var(id, scale)
            }
            Term::Add(a, b) => {
                self.add_term(a, scale, vars, approx, nonlin_ops)
                    && self.add_term(b, scale, vars, approx, nonlin_ops)
            }
            Term::Sub(a, b) => {
                let Some(neg) = scale.checked_neg() else {
                    return false;
                };
                self.add_term(a, scale, vars, approx, nonlin_ops)
                    && self.add_term(b, neg, vars, approx, nonlin_ops)
            }
            Term::Neg(a) => {
                let Some(neg) = scale.checked_neg() else {
                    return false;
                };
                self.add_term(a, neg, vars, approx, nonlin_ops)
            }
            Term::Mul(a, b) => {
                if let Term::Int(k) = **a {
                    let Some(s) = scale.checked_mul(k) else {
                        return false;
                    };
                    return self.add_term(b, s, vars, approx, nonlin_ops);
                }
                if let Term::Int(k) = **b {
                    let Some(s) = scale.checked_mul(k) else {
                        return false;
                    };
                    return self.add_term(a, s, vars, approx, nonlin_ops);
                }
                *approx = true;
                let id = vars.intern(&term.to_string());
                nonlin_ops.push(NonlinOp::Mul(id, (**a).clone(), (**b).clone()));
                self.add_var(id, scale)
            }
            Term::Div(a, b) => {
                *approx = true;
                let id = vars.intern(&term.to_string());
                if let Term::Int(k) = **b {
                    if k > 0 {
                        nonlin_ops.push(NonlinOp::DivConst(id, (**a).clone(), k));
                    }
                }
                self.add_var(id, scale)
            }
            Term::Mod(a, b) => {
                *approx = true;
                let id = vars.intern(&term.to_string());
                if let Term::Int(k) = **b {
                    if k > 0 {
                        nonlin_ops.push(NonlinOp::ModConst(id, (**a).clone(), k));
                    }
                }
                self.add_var(id, scale)
            }
            other => {
                let id = vars.intern(&other.to_string());
                self.add_var(id, scale)
            }
        }
    }

    fn add_var(&mut self, id: u32, scale: i128) -> bool {
        match self.coeffs.binary_search_by_key(&id, |&(k, _)| k) {
            Ok(idx) => {
                let Some(new_val) = self.coeffs[idx].1.checked_add(scale) else {
                    return false;
                };
                if new_val == 0 {
                    self.coeffs.remove(idx);
                } else {
                    self.coeffs[idx].1 = new_val;
                }
            }
            Err(idx) => {
                if scale != 0 {
                    self.coeffs.insert(idx, (id, scale));
                }
            }
        }
        true
    }
}

fn make_ineq(
    a: &Term,
    b: &Term,
    strict_offset: i128,
    vars: &mut VarTable,
    approx: &mut bool,
    nonlin_ops: &mut Vec<NonlinOp>,
) -> Option<LinearIneq> {
    let mut expr = LinExpr::default();
    if !expr.add_term(a, 1, vars, approx, nonlin_ops)
        || !expr.add_term(b, -1, vars, approx, nonlin_ops)
    {
        return None;
    }
    let rhs = strict_offset.checked_sub(expr.constant)?;
    LinearIneq {
        coeffs: expr.coeffs,
        rhs,
    }
    .normalize()
}

fn eval_interval(
    term: &Term,
    vars: &VarTable,
    bounds: &[(Option<i128>, Option<i128>)],
) -> (Option<i128>, Option<i128>) {
    match term {
        Term::Int(n) => (Some(*n), Some(*n)),
        Term::Var(v) => vars
            .get_id(v)
            .and_then(|id| bounds.get(id as usize).copied())
            .unwrap_or((None, None)),
        Term::Neg(a) => {
            let (lo, hi) = eval_interval(a, vars, bounds);
            (hi.and_then(|h| h.checked_neg()), lo.and_then(|l| l.checked_neg()))
        }
        Term::Add(a, b) => {
            let (la, ha) = eval_interval(a, vars, bounds);
            let (lb, hb) = eval_interval(b, vars, bounds);
            (
                la.zip(lb).and_then(|(x, y)| x.checked_add(y)),
                ha.zip(hb).and_then(|(x, y)| x.checked_add(y)),
            )
        }
        Term::Sub(a, b) => {
            let (la, ha) = eval_interval(a, vars, bounds);
            let (lb, hb) = eval_interval(b, vars, bounds);
            (
                la.zip(hb).and_then(|(x, y)| x.checked_sub(y)),
                ha.zip(lb).and_then(|(x, y)| x.checked_sub(y)),
            )
        }
        other => vars
            .get_id(&other.to_string())
            .and_then(|id| bounds.get(id as usize).copied())
            .unwrap_or((None, None)),
    }
}

#[inline]
fn update_bound_from_unary(
    ineq: &LinearIneq,
    bounds: &mut [(Option<i128>, Option<i128>)],
) -> bool {
    if ineq.coeffs.len() != 1 {
        return true;
    }
    let (var, c) = ineq.coeffs[0];
    let entry = &mut bounds[var as usize];
    if c > 0 {
        let hi = ineq.rhs.div_euclid(c);
        entry.1 = Some(entry.1.map_or(hi, |prev| prev.min(hi)));
    } else {
        // c < 0: (-c)*x >= -rhs ==> x >= ceil(-rhs / -c)
        let denom = -c;
        let num = -ineq.rhs;
        let ceil = (num + denom - 1).div_euclid(denom);
        entry.0 = Some(entry.0.map_or(ceil, |prev| prev.max(ceil)));
    }
    !matches!(*entry, (Some(l), Some(h)) if l > h)
}

pub fn solve_conjunction(lits: &[Formula], initial_approx: bool) -> BranchRes {
    let refs: Vec<&Formula> = lits.iter().collect();
    solve_conjunction_refs(&refs, initial_approx)
}

pub fn solve_conjunction_refs(lits: &[&Formula], initial_approx: bool) -> BranchRes {
    let mut vars = VarTable::default();
    let mut bool_pos: Vec<(&str, bool)> = Vec::new();
    let mut ineqs: Vec<LinearIneq> = Vec::with_capacity(lits.len());
    let mut approx = initial_approx;
    let mut nonlin_ops: Vec<NonlinOp> = Vec::new();
    let mut has_var_eq = false;

    for &lit in lits {
        match lit {
            Formula::Bool(false) => return BranchRes::Unsat,
            Formula::Bool(true) => {}
            Formula::Atom(a) => {
                let s = a.as_str();
                if let Some(&(_, prev)) = bool_pos.iter().find(|&&(k, _)| k == s) {
                    if !prev {
                        return BranchRes::Unsat;
                    }
                } else {
                    bool_pos.push((s, true));
                }
            }
            Formula::Not(inner) => {
                if let Formula::Atom(a) = inner.as_ref() {
                    let s = a.as_str();
                    if let Some(&(_, prev)) = bool_pos.iter().find(|&&(k, _)| k == s) {
                        if prev {
                            return BranchRes::Unsat;
                        }
                    } else {
                        bool_pos.push((s, false));
                    }
                } else {
                    approx = true;
                }
            }
            Formula::Le(a, b) => match make_ineq(a, b, 0, &mut vars, &mut approx, &mut nonlin_ops) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Lt(a, b) => match make_ineq(a, b, -1, &mut vars, &mut approx, &mut nonlin_ops) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Ge(a, b) => match make_ineq(b, a, 0, &mut vars, &mut approx, &mut nonlin_ops) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Gt(a, b) => match make_ineq(b, a, -1, &mut vars, &mut approx, &mut nonlin_ops) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Eq(a, b) => {
                if matches!((a, b), (Term::Var(_), Term::Var(_))) {
                    has_var_eq = true;
                }
                match (
                    make_ineq(a, b, 0, &mut vars, &mut approx, &mut nonlin_ops),
                    make_ineq(b, a, 0, &mut vars, &mut approx, &mut nonlin_ops),
                ) {
                    (Some(i1), Some(i2)) => {
                        ineqs.push(i1);
                        ineqs.push(i2);
                    }
                    _ => return BranchRes::Unknown("arithmetic overflow in solver".into()),
                }
            }
            Formula::Ne(a, b) => {
                if a == b {
                    return BranchRes::Unsat;
                }
                approx = true;
            }
            Formula::Or(_) | Formula::And(_) | Formula::Implies(_, _) | Formula::Forall { .. } => {
                approx = true;
            }
        }
    }

    // Minimal congruence closure for array reads (only scan reads if var==var exists).
    if has_var_eq {
        let mut eq_pairs: Vec<(&str, &str)> = Vec::new();
        for &lit in lits {
            if let Formula::Eq(Term::Var(va), Term::Var(vb)) = lit {
                eq_pairs.push((va.as_str(), vb.as_str()));
            }
        }
        let mut reads: Vec<(String, String)> = Vec::new();
        for &lit in lits {
            collect_select_reads(lit, &mut reads);
        }
        if reads.len() > 1 {
            for (a1, i1) in &reads {
                for (a2, i2) in &reads {
                    if a1 == a2 && i1 != i2 {
                        let same = eq_pairs
                            .iter()
                            .any(|&(x, y)| (x == i1 && y == i2) || (x == i2 && y == i1));
                        if same {
                            let t1 = Term::Var(format!("{}[{}]", a1, i1));
                            let t2 = Term::Var(format!("{}[{}]", a2, i2));
                            if let (Some(q1), Some(q2)) = (
                                make_ineq(&t1, &t2, 0, &mut vars, &mut approx, &mut nonlin_ops),
                                make_ineq(&t2, &t1, 0, &mut vars, &mut approx, &mut nonlin_ops),
                            ) {
                                ineqs.push(q1);
                                ineqs.push(q2);
                            }
                        }
                    }
                }
            }
        }
    }

    // Check trivial contradictions & build flat interval bounds indexed by var id.
    let mut bounds: Vec<(Option<i128>, Option<i128>)> = vec![(None, None); vars.len()];
    for ineq in &ineqs {
        if ineq.is_false() || !update_bound_from_unary(ineq, &mut bounds) {
            return BranchRes::Unsat;
        }
    }

    // Sound interval bounds for non-linear `*`, `/ k`, and `% k` (`k > 0`).
    if !nonlin_ops.is_empty() {
        let extra_start = ineqs.len();
        for op in nonlin_ops {
            match op {
                NonlinOp::Mul(prod_id, a_term, b_term) => {
                    let is_square = a_term == b_term;
                    let (la, ha) = eval_interval(&a_term, &vars, &bounds);
                    let (lb, hb) = eval_interval(&b_term, &vars, &bounds);
                    if is_square {
                        if let (Some(la), Some(ha)) = (la, ha) {
                            if let (Some(s1), Some(s2)) = (la.checked_mul(la), ha.checked_mul(ha)) {
                                let max_p = s1.max(s2);
                                let min_p = if la <= 0 && ha >= 0 { 0 } else { s1.min(s2) };
                                if let Some(neg_min) = min_p.checked_neg() {
                                    ineqs.push(LinearIneq {
                                        coeffs: vec![(prod_id, -1)],
                                        rhs: neg_min,
                                    });
                                }
                                ineqs.push(LinearIneq {
                                    coeffs: vec![(prod_id, 1)],
                                    rhs: max_p,
                                });
                                continue;
                            }
                        }
                        ineqs.push(LinearIneq {
                            coeffs: vec![(prod_id, -1)],
                            rhs: 0,
                        });
                    } else if let (Some(la), Some(ha), Some(lb), Some(hb)) = (la, ha, lb, hb) {
                        if let (Some(c1), Some(c2), Some(c3), Some(c4)) = (
                            la.checked_mul(lb),
                            la.checked_mul(hb),
                            ha.checked_mul(lb),
                            ha.checked_mul(hb),
                        ) {
                            let min_p = c1.min(c2).min(c3).min(c4);
                            let max_p = c1.max(c2).max(c3).max(c4);
                            if let Some(neg_min) = min_p.checked_neg() {
                                ineqs.push(LinearIneq {
                                    coeffs: vec![(prod_id, -1)],
                                    rhs: neg_min,
                                });
                            }
                            ineqs.push(LinearIneq {
                                coeffs: vec![(prod_id, 1)],
                                rhs: max_p,
                            });
                        }
                    } else if la.is_some_and(|x| x >= 0) && lb.is_some_and(|y| y >= 0) {
                        ineqs.push(LinearIneq {
                            coeffs: vec![(prod_id, -1)],
                            rhs: 0,
                        });
                    }
                }
                NonlinOp::DivConst(id, a_term, k) => {
                    let (la, ha) = eval_interval(&a_term, &vars, &bounds);
                    if let Some(l) = la {
                        if let Some(q) = l.checked_div(k).and_then(|v| v.checked_neg()) {
                            ineqs.push(LinearIneq {
                                coeffs: vec![(id, -1)],
                                rhs: q,
                            });
                        }
                    }
                    if let Some(h) = ha {
                        if let Some(q) = h.checked_div(k) {
                            ineqs.push(LinearIneq {
                                coeffs: vec![(id, 1)],
                                rhs: q,
                            });
                        }
                    }
                }
                NonlinOp::ModConst(id, a_term, k) => {
                    let (la, ha) = eval_interval(&a_term, &vars, &bounds);
                    let km1 = k - 1;
                    if la.is_some_and(|l| l >= 0) {
                        ineqs.push(LinearIneq {
                            coeffs: vec![(id, -1)],
                            rhs: 0,
                        });
                        let upper = match ha {
                            Some(h) if h < km1 => h,
                            _ => km1,
                        };
                        ineqs.push(LinearIneq {
                            coeffs: vec![(id, 1)],
                            rhs: upper,
                        });
                    } else if let Some(neg_km1) = km1.checked_neg() {
                        if let Some(rhs_lo) = neg_km1.checked_neg() {
                            ineqs.push(LinearIneq {
                                coeffs: vec![(id, -1)],
                                rhs: rhs_lo,
                            });
                        }
                        ineqs.push(LinearIneq {
                            coeffs: vec![(id, 1)],
                            rhs: km1,
                        });
                    }
                }
            }
        }
        if bounds.len() < vars.len() {
            bounds.resize(vars.len(), (None, None));
        }
        for ineq in &ineqs[extra_start..] {
            if ineq.is_false() || !update_bound_from_unary(ineq, &mut bounds) {
                return BranchRes::Unsat;
            }
        }
    }

    // Propagate unit-interval equalities into multi-var constraints (fast path, lazy alloc).
    let mut fixed: Vec<Option<i128>> = Vec::new();
    for (id, &(lo, hi)) in bounds.iter().enumerate() {
        if let (Some(a), Some(b)) = (lo, hi) {
            if a == b {
                if fixed.is_empty() {
                    fixed.resize(vars.len(), None);
                }
                fixed[id] = Some(a);
            }
        }
    }
    if !fixed.is_empty() {
        for ineq in &mut ineqs {
            if ineq.coeffs.len() <= 1 {
                continue;
            }
            let mut new_rhs = ineq.rhs;
            let mut ok = true;
            ineq.coeffs.retain(|&(id, c)| {
                if !ok {
                    return true;
                }
                if let Some(val) = fixed[id as usize] {
                    match c.checked_mul(val).and_then(|p| new_rhs.checked_sub(p)) {
                        Some(r) => {
                            new_rhs = r;
                            false
                        }
                        None => {
                            ok = false;
                            true
                        }
                    }
                } else {
                    true
                }
            });
            if !ok {
                return BranchRes::Unknown("arithmetic overflow in propagation".into());
            }
            ineq.rhs = new_rhs;
            if ineq.is_false() {
                return BranchRes::Unsat;
            }
            if ineq.coeffs.len() == 1 && !update_bound_from_unary(ineq, &mut bounds) {
                return BranchRes::Unsat;
            }
        }
    }

    // Unary-only fast-path: skip Fourier-Motzkin when every constraint has <= 1 variable.
    if ineqs.iter().all(|i| i.coeffs.len() <= 1) {
        if approx {
            return BranchRes::Unknown("contains non-linear or uninterpreted terms".into());
        }
        let mut ce: Vec<(String, String)> = Vec::new();
        for (id, &(lo, hi)) in bounds.iter().enumerate() {
            let name = vars.name(id as u32);
            if !name.starts_with("__smt_") && !name.starts_with("__") {
                let v = match (lo, hi) {
                    (Some(l), _) => l,
                    (None, Some(h)) => h.min(0),
                    (None, None) => 0,
                };
                ce.push((name.to_string(), v.to_string()));
            }
        }
        for (k, v) in bool_pos {
            if !k.starts_with("__smt_") && !k.starts_with("__") {
                ce.push((k.to_string(), v.to_string()));
            }
        }
        return BranchRes::Sat(ce);
    }

    if fixed.is_empty() {
        fixed.resize(vars.len(), None);
    }
    run_fourier_motzkin(ineqs, fixed, &vars, bool_pos, approx)
}

fn collect_select_reads(f: &Formula, out: &mut Vec<(String, String)>) {
    match f {
        Formula::Eq(a, b)
        | Formula::Ne(a, b)
        | Formula::Lt(a, b)
        | Formula::Le(a, b)
        | Formula::Gt(a, b)
        | Formula::Ge(a, b) => {
            collect_term_reads(a, out);
            collect_term_reads(b, out);
        }
        Formula::Not(a) => collect_select_reads(a, out),
        Formula::And(vs) | Formula::Or(vs) => {
            for v in vs {
                collect_select_reads(v, out);
            }
        }
        Formula::Implies(a, b) => {
            collect_select_reads(a, out);
            collect_select_reads(b, out);
        }
        _ => {}
    }
}

fn collect_term_reads(t: &Term, out: &mut Vec<(String, String)>) {
    match t {
        Term::Select(a, i) => {
            let pair = (a.to_string(), i.to_string());
            if !out.contains(&pair) {
                out.push(pair);
            }
            collect_term_reads(a, out);
            collect_term_reads(i, out);
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            collect_term_reads(a, out);
            collect_term_reads(b, out);
        }
        Term::Neg(a) | Term::Len(a) | Term::Tag(a) | Term::Payload(a) | Term::Field(a, _) => {
            collect_term_reads(a, out);
        }
        Term::Ite(c, th, el) => {
            collect_select_reads(c, out);
            collect_term_reads(th, out);
            collect_term_reads(el, out);
        }
        _ => {}
    }
}
