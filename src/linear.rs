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
        if self.coeffs.is_empty() {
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

#[derive(Default)]
struct LinExpr {
    coeffs: BTreeMap<String, i128>,
    constant: i128,
}

impl LinExpr {
    fn add_term(&mut self, term: &Term, scale: i128, approx: &mut bool) -> bool {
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
            Term::Add(a, b) => self.add_term(a, scale, approx) && self.add_term(b, scale, approx),
            Term::Sub(a, b) => {
                let Some(neg) = scale.checked_neg() else {
                    return false;
                };
                self.add_term(a, scale, approx) && self.add_term(b, neg, approx)
            }
            Term::Neg(a) => {
                let Some(neg) = scale.checked_neg() else {
                    return false;
                };
                self.add_term(a, neg, approx)
            }
            Term::Mul(a, b) => {
                if let Term::Int(k) = **a {
                    let Some(s) = scale.checked_mul(k) else {
                        return false;
                    };
                    return self.add_term(b, s, approx);
                }
                if let Term::Int(k) = **b {
                    let Some(s) = scale.checked_mul(k) else {
                        return false;
                    };
                    return self.add_term(a, s, approx);
                }
                *approx = true;
                self.add_var(term.to_string(), scale)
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

fn make_ineq(a: &Term, b: &Term, strict_offset: i128, approx: &mut bool) -> Option<LinearIneq> {
    let mut expr = LinExpr::default();
    if !expr.add_term(a, 1, approx) || !expr.add_term(b, -1, approx) {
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

pub fn solve_conjunction(lits: &[Formula], initial_approx: bool) -> BranchRes {
    let mut bool_pos: HashMap<String, bool> = HashMap::new();
    let mut ineqs: Vec<LinearIneq> = Vec::new();
    let mut approx = initial_approx;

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
            Formula::Le(a, b) => match make_ineq(a, b, 0, &mut approx) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Lt(a, b) => match make_ineq(a, b, -1, &mut approx) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Ge(a, b) => match make_ineq(b, a, 0, &mut approx) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Gt(a, b) => match make_ineq(b, a, -1, &mut approx) {
                Some(i) => ineqs.push(i),
                None => return BranchRes::Unknown("arithmetic overflow in solver".into()),
            },
            Formula::Eq(a, b) => {
                match (
                    make_ineq(a, b, 0, &mut approx),
                    make_ineq(b, a, 0, &mut approx),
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
            Formula::Or(_) | Formula::And(_) | Formula::Implies(_, _) => {
                approx = true;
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
