use std::collections::{BTreeMap, HashMap};

use crate::formula::{Formula, Term};

pub enum BranchRes {
    Unsat,
    Sat(Vec<(String, String)>),
    Unknown(String),
}

/// Linear inequality: `Σ coeffs[v] * v <= rhs`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct LinearIneq {
    coeffs: BTreeMap<String, i128>,
    rhs: i128,
}

impl LinearIneq {
    fn normalize(mut self) -> Option<Self> {
        self.coeffs.retain(|_, c| *c != 0);
        if self.coeffs.is_empty() || self.coeffs.values().any(|&v| v == 1 || v == -1) {
            return Some(self);
        }
        let g = self
            .coeffs
            .values()
            .fold(0i128, |acc, &v| gcd(acc, v.unsigned_abs()));
        if g > 1 {
            for c in self.coeffs.values_mut() {
                *c /= g;
            }
            self.rhs = self.rhs.div_euclid(g);
        }
        Some(self)
    }

    fn is_false(&self) -> bool {
        self.coeffs.is_empty() && self.rhs < 0
    }

    fn is_true(&self) -> bool {
        self.coeffs.is_empty() && self.rhs >= 0
    }
}

fn gcd(a: i128, mut b: u128) -> i128 {
    let mut x = a.unsigned_abs();
    while b != 0 {
        let t = x % b;
        x = b;
        b = t;
    }
    (x as i128).max(1)
}

enum NonlinOp {
    Mul(String, Term, Term),
    DivConst(String, Term, i128),
    ModConst(String, Term, i128),
}

#[derive(Default)]
struct LinExpr {
    coeffs: BTreeMap<String, i128>,
    constant: i128,
}

impl LinExpr {
    fn add_term(
        &mut self,
        term: &Term,
        scale: i128,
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
            Term::Var(v) => self.add_var(v.clone(), scale),
            Term::Add(a, b) => {
                self.add_term(a, scale, approx, nonlin_ops)
                    && self.add_term(b, scale, approx, nonlin_ops)
            }
            Term::Sub(a, b) => {
                let Some(neg) = scale.checked_neg() else {
                    return false;
                };
                self.add_term(a, scale, approx, nonlin_ops)
                    && self.add_term(b, neg, approx, nonlin_ops)
            }
            Term::Neg(a) => {
                let Some(neg) = scale.checked_neg() else {
                    return false;
                };
                self.add_term(a, neg, approx, nonlin_ops)
            }
            Term::Mul(a, b) => {
                if let Term::Int(k) = **a {
                    let Some(s) = scale.checked_mul(k) else {
                        return false;
                    };
                    return self.add_term(b, s, approx, nonlin_ops);
                }
                if let Term::Int(k) = **b {
                    let Some(s) = scale.checked_mul(k) else {
                        return false;
                    };
                    return self.add_term(a, s, approx, nonlin_ops);
                }
                *approx = true;
                let key = term.to_string();
                nonlin_ops.push(NonlinOp::Mul(key.clone(), (**a).clone(), (**b).clone()));
                self.add_var(key, scale)
            }
            Term::Div(a, b) => {
                *approx = true;
                let key = term.to_string();
                if let Term::Int(k) = **b {
                    if k > 0 {
                        nonlin_ops.push(NonlinOp::DivConst(key.clone(), (**a).clone(), k));
                    }
                }
                self.add_var(key, scale)
            }
            Term::Mod(a, b) => {
                *approx = true;
                let key = term.to_string();
                if let Term::Int(k) = **b {
                    if k > 0 {
                        nonlin_ops.push(NonlinOp::ModConst(key.clone(), (**a).clone(), k));
                    }
                }
                self.add_var(key, scale)
            }
            other => self.add_var(other.to_string(), scale),
        }
    }

    fn add_var(&mut self, key: String, scale: i128) -> bool {
        let new_val = match self.coeffs.get(&key).copied().unwrap_or(0).checked_add(scale) {
            Some(v) => v,
            None => return false,
        };
        if new_val == 0 {
            self.coeffs.remove(&key);
        } else {
            self.coeffs.insert(key, new_val);
        }
        true
    }
}

fn make_ineq(
    a: &Term,
    b: &Term,
    strict_offset: i128,
    approx: &mut bool,
    nonlin_ops: &mut Vec<NonlinOp>,
) -> Option<LinearIneq> {
    let mut expr = LinExpr::default();
    if !expr.add_term(a, 1, approx, nonlin_ops) || !expr.add_term(b, -1, approx, nonlin_ops) {
        return None;
    }
    let rhs = strict_offset.checked_sub(expr.constant)?;
    expr.coeffs.retain(|_, c| *c != 0);
    LinearIneq {
        coeffs: expr.coeffs,
        rhs,
    }
    .normalize()
}

fn eval_interval(
    term: &Term,
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
) -> (Option<i128>, Option<i128>) {
    match term {
        Term::Int(n) => (Some(*n), Some(*n)),
        Term::Var(v) => bounds.get(v).copied().unwrap_or((None, None)),
        Term::Neg(a) => {
            let (lo, hi) = eval_interval(a, bounds);
            (hi.and_then(|h| h.checked_neg()), lo.and_then(|l| l.checked_neg()))
        }
        Term::Add(a, b) => {
            let (la, ha) = eval_interval(a, bounds);
            let (lb, hb) = eval_interval(b, bounds);
            (
                la.zip(lb).and_then(|(x, y)| x.checked_add(y)),
                ha.zip(hb).and_then(|(x, y)| x.checked_add(y)),
            )
        }
        Term::Sub(a, b) => {
            let (la, ha) = eval_interval(a, bounds);
            let (lb, hb) = eval_interval(b, bounds);
            (
                la.zip(hb).and_then(|(x, y)| x.checked_sub(y)),
                ha.zip(lb).and_then(|(x, y)| x.checked_sub(y)),
            )
        }
        other => bounds
            .get(&other.to_string())
            .copied()
            .unwrap_or((None, None)),
    }
}

pub fn solve_conjunction(lits: &[Formula], initial_approx: bool) -> BranchRes {
    let mut bool_pos: HashMap<String, bool> = HashMap::new();
    let mut ineqs: Vec<LinearIneq> = Vec::with_capacity(lits.len());
    let mut approx = initial_approx;
    let mut nonlin_ops: Vec<NonlinOp> = Vec::new();

    for lit in lits {
        match lit {
            Formula::Bool(false) => return BranchRes::Unsat,
            Formula::Bool(true) => {}
            Formula::Atom(a) => {
                if let Some(&prev) = bool_pos.get(a) {
                    if !prev {
                        return BranchRes::Unsat;
                    }
                }
                bool_pos.insert(a.clone(), true);
            }
            Formula::Not(inner) => {
                if let Formula::Atom(a) = inner.as_ref() {
                    if let Some(&prev) = bool_pos.get(a) {
                        if prev {
                            return BranchRes::Unsat;
                        }
                    }
                    bool_pos.insert(a.clone(), false);
                } else {
                    approx = true;
                }
            }
            Formula::Le(a, b) => match make_ineq(a, b, 0, &mut approx, &mut nonlin_ops) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Lt(a, b) => match make_ineq(a, b, -1, &mut approx, &mut nonlin_ops) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Ge(a, b) => match make_ineq(b, a, 0, &mut approx, &mut nonlin_ops) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Gt(a, b) => match make_ineq(b, a, -1, &mut approx, &mut nonlin_ops) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Eq(a, b) => {
                match (
                    make_ineq(a, b, 0, &mut approx, &mut nonlin_ops),
                    make_ineq(b, a, 0, &mut approx, &mut nonlin_ops),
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
    let mut eq_pairs: Vec<(String, String)> = Vec::new();
    for lit in lits {
        if let Formula::Eq(Term::Var(va), Term::Var(vb)) = lit {
            eq_pairs.push((va.clone(), vb.clone()));
        }
    }
    if !eq_pairs.is_empty() {
        let mut reads: Vec<(String, String)> = Vec::new();
        for lit in lits {
            collect_select_reads(lit, &mut reads);
        }
        if reads.len() > 1 {
            for (a1, i1) in &reads {
                for (a2, i2) in &reads {
                    if a1 == a2 && i1 != i2 {
                        let same = eq_pairs
                            .iter()
                            .any(|(x, y)| (x == i1 && y == i2) || (x == i2 && y == i1));
                        if same {
                            let t1 = Term::Var(format!("{}[{}]", a1, i1));
                            let t2 = Term::Var(format!("{}[{}]", a2, i2));
                            if let (Some(q1), Some(q2)) = (
                                make_ineq(&t1, &t2, 0, &mut approx, &mut nonlin_ops),
                                make_ineq(&t2, &t1, 0, &mut approx, &mut nonlin_ops),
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

    // Check trivial contradictions & build interval bounds
    let mut bounds: BTreeMap<String, (Option<i128>, Option<i128>)> = BTreeMap::new();
    for ineq in &ineqs {
        if ineq.is_false() {
            return BranchRes::Unsat;
        }
        if ineq.coeffs.len() == 1 {
            let (var, &c) = ineq.coeffs.iter().next().unwrap();
            let entry = bounds.entry(var.clone()).or_insert((None, None));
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
            if let (Some(l), Some(h)) = *entry {
                if l > h {
                    return BranchRes::Unsat;
                }
            }
        }
    }

    // Sound interval bounds for non-linear `*`, `/ k`, and `% k` (`k > 0`)
    if !nonlin_ops.is_empty() {
        for op in nonlin_ops {
            match op {
                NonlinOp::Mul(prod_key, a_term, b_term) => {
                    let is_square = a_term == b_term;
                    let (la, ha) = eval_interval(&a_term, &bounds);
                    let (lb, hb) = eval_interval(&b_term, &bounds);
                    if is_square {
                        if let (Some(la), Some(ha)) = (la, ha) {
                            if let (Some(s1), Some(s2)) = (la.checked_mul(la), ha.checked_mul(ha)) {
                                let max_p = s1.max(s2);
                                let min_p = if la <= 0 && ha >= 0 { 0 } else { s1.min(s2) };
                                let mut lo_c = BTreeMap::new();
                                lo_c.insert(prod_key.clone(), -1);
                                if let Some(neg_min) = min_p.checked_neg() {
                                    ineqs.push(LinearIneq { coeffs: lo_c, rhs: neg_min });
                                }
                                let mut hi_c = BTreeMap::new();
                                hi_c.insert(prod_key, 1);
                                ineqs.push(LinearIneq { coeffs: hi_c, rhs: max_p });
                                continue;
                            }
                        }
                        let mut lo_c = BTreeMap::new();
                        lo_c.insert(prod_key, -1);
                        ineqs.push(LinearIneq { coeffs: lo_c, rhs: 0 });
                    } else if let (Some(la), Some(ha), Some(lb), Some(hb)) = (la, ha, lb, hb) {
                        if let (Some(c1), Some(c2), Some(c3), Some(c4)) = (
                            la.checked_mul(lb),
                            la.checked_mul(hb),
                            ha.checked_mul(lb),
                            ha.checked_mul(hb),
                        ) {
                            let min_p = c1.min(c2).min(c3).min(c4);
                            let max_p = c1.max(c2).max(c3).max(c4);
                            let mut lo_c = BTreeMap::new();
                            lo_c.insert(prod_key.clone(), -1);
                            if let Some(neg_min) = min_p.checked_neg() {
                                ineqs.push(LinearIneq { coeffs: lo_c, rhs: neg_min });
                            }
                            let mut hi_c = BTreeMap::new();
                            hi_c.insert(prod_key, 1);
                            ineqs.push(LinearIneq { coeffs: hi_c, rhs: max_p });
                        }
                    } else if la.is_some_and(|x| x >= 0) && lb.is_some_and(|y| y >= 0) {
                        let mut lo_c = BTreeMap::new();
                        lo_c.insert(prod_key, -1);
                        ineqs.push(LinearIneq { coeffs: lo_c, rhs: 0 });
                    }
                }
                NonlinOp::DivConst(key, a_term, k) => {
                    let (la, ha) = eval_interval(&a_term, &bounds);
                    if let Some(l) = la {
                        if let Some(q) = l.checked_div(k).and_then(|v| v.checked_neg()) {
                            let mut lo_c = BTreeMap::new();
                            lo_c.insert(key.clone(), -1);
                            ineqs.push(LinearIneq { coeffs: lo_c, rhs: q });
                        }
                    }
                    if let Some(h) = ha {
                        if let Some(q) = h.checked_div(k) {
                            let mut hi_c = BTreeMap::new();
                            hi_c.insert(key, 1);
                            ineqs.push(LinearIneq { coeffs: hi_c, rhs: q });
                        }
                    }
                }
                NonlinOp::ModConst(key, a_term, k) => {
                    let (la, ha) = eval_interval(&a_term, &bounds);
                    let km1 = k - 1;
                    if la.is_some_and(|l| l >= 0) {
                        let mut lo_c = BTreeMap::new();
                        lo_c.insert(key.clone(), -1);
                        ineqs.push(LinearIneq { coeffs: lo_c, rhs: 0 });
                        let upper = match ha {
                            Some(h) if h < km1 => h,
                            _ => km1,
                        };
                        let mut hi_c = BTreeMap::new();
                        hi_c.insert(key, 1);
                        ineqs.push(LinearIneq { coeffs: hi_c, rhs: upper });
                    } else if let Some(neg_km1) = km1.checked_neg() {
                        if let Some(rhs_lo) = neg_km1.checked_neg() {
                            let mut lo_c = BTreeMap::new();
                            lo_c.insert(key.clone(), -1);
                            ineqs.push(LinearIneq { coeffs: lo_c, rhs: rhs_lo });
                        }
                        let mut hi_c = BTreeMap::new();
                        hi_c.insert(key, 1);
                        ineqs.push(LinearIneq { coeffs: hi_c, rhs: km1 });
                    }
                }
            }
        }
    }

    // Propagate unit-interval equalities into multi-var constraints (fast path)
    let fixed: BTreeMap<String, i128> = bounds
        .iter()
        .filter_map(|(k, (lo, hi))| match (lo, hi) {
            (Some(a), Some(b)) if a == b => Some((k.clone(), *a)),
            _ => None,
        })
        .collect();
    if !fixed.is_empty() {
        for ineq in &mut ineqs {
            let to_sub: Vec<(String, i128)> = ineq
                .coeffs
                .iter()
                .filter_map(|(k, &c)| fixed.get(k).map(|_| (k.clone(), c)))
                .collect();
            for (k, c) in to_sub {
                let val = fixed[&k];
                let Some(prod) = c.checked_mul(val) else {
                    return BranchRes::Unknown("arithmetic overflow in propagation".into());
                };
                let Some(new_rhs) = ineq.rhs.checked_sub(prod) else {
                    return BranchRes::Unknown("arithmetic overflow in propagation".into());
                };
                ineq.rhs = new_rhs;
                ineq.coeffs.remove(&k);
            }
            if ineq.is_false() {
                return BranchRes::Unsat;
            }
        }
    }

    // Unary-only fast-path: skip Fourier-Motzkin when every constraint has <= 1 variable.
    if ineqs.iter().all(|i| i.coeffs.len() <= 1) {
        let mut final_bounds = bounds.clone();
        for ineq in &ineqs {
            if ineq.is_false() {
                return BranchRes::Unsat;
            }
            if let Some((var, &c)) = ineq.coeffs.iter().next() {
                let entry = final_bounds.entry(var.clone()).or_insert((None, None));
                if c > 0 {
                    let hi = ineq.rhs.div_euclid(c);
                    entry.1 = Some(entry.1.map_or(hi, |prev| prev.min(hi)));
                } else {
                    let d = -c;
                    let n = -ineq.rhs;
                    let lo = (n + d - 1).div_euclid(d);
                    entry.0 = Some(entry.0.map_or(lo, |prev| prev.max(lo)));
                }
                if let (Some(l), Some(h)) = *entry {
                    if l > h {
                        return BranchRes::Unsat;
                    }
                }
            }
        }
        if approx {
            return BranchRes::Unknown("contains non-linear or uninterpreted terms".into());
        }
        let mut ce: Vec<(String, String)> = final_bounds
            .into_iter()
            .filter(|(k, _)| !k.starts_with("__smt_") && !k.starts_with("__"))
            .map(|(k, (lo, hi))| {
                let v = match (lo, hi) {
                    (Some(l), _) => l,
                    (None, Some(h)) => h.min(0),
                    (None, None) => 0,
                };
                (k, v.to_string())
            })
            .collect();
        for (k, v) in bool_pos {
            if !k.starts_with("__smt_") && !k.starts_with("__") {
                ce.push((k, v.to_string()));
            }
        }
        return BranchRes::Sat(ce);
    }

    // Run Fourier-Motzkin variable elimination
    let mut work: Vec<LinearIneq> = ineqs.into_iter().filter(|i| !i.is_true()).collect();
    let mut eliminated: Vec<(String, Vec<LinearIneq>)> = Vec::new();
    const MAX_CONSTRAINTS: usize = 1200;

    loop {
        let mut counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        for ineq in &work {
            if ineq.is_false() {
                return BranchRes::Unsat;
            }
            for (v, &c) in &ineq.coeffs {
                let entry = counts.entry(v.clone()).or_insert((0, 0));
                if c > 0 {
                    entry.0 += 1;
                } else if c < 0 {
                    entry.1 += 1;
                }
            }
        }
        if counts.is_empty() {
            break;
        }
        let Some((var, _)) = counts
            .into_iter()
            .min_by_key(|(_, (p, n))| p.saturating_mul(*n))
        else {
            break;
        };

        let mut pos = Vec::new();
        let mut neg = Vec::new();
        let mut rest = Vec::new();
        let mut var_constraints = Vec::new();

        for ineq in work {
            match ineq.coeffs.get(&var).copied() {
                Some(c) if c > 0 => {
                    var_constraints.push(ineq.clone());
                    pos.push((c, ineq));
                }
                Some(c) if c < 0 => {
                    var_constraints.push(ineq.clone());
                    neg.push((-c, ineq));
                }
                _ => rest.push(ineq),
            }
        }

        for (cp, ip) in &pos {
            for (cn, ineg) in &neg {
                let Some(rhs) = ip
                    .rhs
                    .checked_mul(*cn)
                    .and_then(|a| ineg.rhs.checked_mul(*cp).and_then(|b| a.checked_add(b)))
                else {
                    return BranchRes::Unknown("arithmetic overflow in Fourier-Motzkin".into());
                };
                let mut coeffs = BTreeMap::new();
                for (k, &v) in &ip.coeffs {
                    if k == &var {
                        continue;
                    }
                    let Some(m) = v.checked_mul(*cn) else {
                        return BranchRes::Unknown(
                            "arithmetic overflow in Fourier-Motzkin".into(),
                        );
                    };
                    if m != 0 {
                        coeffs.insert(k.clone(), m);
                    }
                }
                for (k, &v) in &ineg.coeffs {
                    if k == &var {
                        continue;
                    }
                    let Some(m) = v.checked_mul(*cp) else {
                        return BranchRes::Unknown(
                            "arithmetic overflow in Fourier-Motzkin".into(),
                        );
                    };
                    let entry = coeffs.entry(k.clone()).or_insert(0);
                    let Some(sum) = entry.checked_add(m) else {
                        return BranchRes::Unknown(
                            "arithmetic overflow in Fourier-Motzkin".into(),
                        );
                    };
                    if sum == 0 {
                        coeffs.remove(k);
                    } else {
                        *entry = sum;
                    }
                }
                let derived = LinearIneq { coeffs, rhs }.normalize().unwrap();
                if derived.is_false() {
                    return BranchRes::Unsat;
                }
                if !derived.is_true() && !rest.contains(&derived) {
                    rest.push(derived);
                }
                if rest.len() > MAX_CONSTRAINTS {
                    return BranchRes::Unknown("constraint limit exceeded".into());
                }
            }
        }

        eliminated.push((var, var_constraints));
        work = rest;
    }

    if approx {
        return BranchRes::Unknown("contains non-linear or uninterpreted terms".into());
    }

    // Back-substitute to build concrete integer counterexample witness
    let mut vals: BTreeMap<String, i128> = fixed;
    for (var, constraints) in eliminated.into_iter().rev() {
        let mut lo: Option<i128> = None;
        let mut hi: Option<i128> = None;
        for ineq in constraints {
            let Some(&c) = ineq.coeffs.get(&var) else {
                continue;
            };
            let mut rem = ineq.rhs;
            let mut ok = true;
            for (k, &ck) in &ineq.coeffs {
                if k == &var {
                    continue;
                }
                let vk = vals.get(k).copied().unwrap_or(0);
                if let Some(sub) = ck.checked_mul(vk).and_then(|p| rem.checked_sub(p)) {
                    rem = sub;
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            if c > 0 {
                let bound = rem.div_euclid(c);
                hi = Some(hi.map_or(bound, |p| p.min(bound)));
            } else {
                let d = -c;
                let n = -rem;
                let bound = (n + d - 1).div_euclid(d);
                lo = Some(lo.map_or(bound, |p| p.max(bound)));
            }
        }
        let chosen = match (lo, hi) {
            (Some(l), Some(h)) if l > h => {
                return BranchRes::Unknown("integer feasibility gap".into());
            }
            (Some(l), Some(_)) => l,
            (Some(l), None) => l,
            (None, Some(h)) => h.min(0),
            (None, None) => 0,
        };
        vals.insert(var, chosen);
    }

    let mut ce: Vec<(String, String)> = vals
        .into_iter()
        .filter(|(k, _)| !k.starts_with("__smt_") && !k.starts_with("__"))
        .map(|(k, v)| (k, v.to_string()))
        .collect();
    for (k, v) in bool_pos {
        if !k.starts_with("__smt_") && !k.starts_with("__") {
            ce.push((k, v.to_string()));
        }
    }
    BranchRes::Sat(ce)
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
