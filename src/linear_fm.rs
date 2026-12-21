use std::collections::HashMap;

use crate::linear::BranchRes;

#[derive(Default)]
pub(crate) struct VarTable {
    pub(crate) names: Vec<String>,
    ids: HashMap<String, u32>,
}

impl VarTable {
    pub(crate) fn intern(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.ids.get(name) {
            return id;
        }
        let id = self.names.len() as u32;
        self.names.push(name.to_string());
        self.ids.insert(name.to_string(), id);
        id
    }

    pub(crate) fn get_id(&self, name: &str) -> Option<u32> {
        self.ids.get(name).copied()
    }

    pub(crate) fn len(&self) -> usize {
        self.names.len()
    }

    pub(crate) fn name(&self, id: u32) -> &str {
        &self.names[id as usize]
    }
}

/// Linear inequality: `Σ coeff * var_id <= rhs`, with `coeffs` sorted by `var_id` and non-zero.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LinearIneq {
    pub(crate) coeffs: Vec<(u32, i128)>,
    pub(crate) rhs: i128,
}

impl LinearIneq {
    pub(crate) fn normalize(mut self) -> Option<Self> {
        self.coeffs.retain(|(_, c)| *c != 0);
        if self.coeffs.is_empty() || self.coeffs.iter().any(|&(_, v)| v == 1 || v == -1) {
            return Some(self);
        }
        let g = self
            .coeffs
            .iter()
            .fold(0i128, |acc, &(_, v)| gcd(acc, v.unsigned_abs()));
        if g > 1 {
            for (_, c) in &mut self.coeffs {
                *c /= g;
            }
            self.rhs = self.rhs.div_euclid(g);
        }
        Some(self)
    }

    pub(crate) fn is_false(&self) -> bool {
        self.coeffs.is_empty() && self.rhs < 0
    }

    pub(crate) fn is_true(&self) -> bool {
        self.coeffs.is_empty() && self.rhs >= 0
    }

    pub(crate) fn coeff_of(&self, id: u32) -> Option<i128> {
        self.coeffs
            .binary_search_by_key(&id, |&(k, _)| k)
            .ok()
            .map(|idx| self.coeffs[idx].1)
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

pub(crate) fn run_fourier_motzkin<'a>(
    ineqs: Vec<LinearIneq>,
    fixed: Vec<Option<i128>>,
    vars: &VarTable,
    bool_pos: Vec<(&'a str, bool)>,
    approx: bool,
) -> BranchRes {
    let num_vars = vars.len();
    let mut work: Vec<LinearIneq> = ineqs.into_iter().filter(|i| !i.is_true()).collect();
    let mut eliminated: Vec<(u32, Vec<LinearIneq>)> = Vec::new();
    let mut counts: Vec<(usize, usize)> = vec![(0, 0); num_vars];
    const MAX_CONSTRAINTS: usize = 1200;

    loop {
        counts.fill((0, 0));
        for ineq in &work {
            if ineq.is_false() {
                return BranchRes::Unsat;
            }
            for &(v, c) in &ineq.coeffs {
                let entry = &mut counts[v as usize];
                if c > 0 {
                    entry.0 += 1;
                } else if c < 0 {
                    entry.1 += 1;
                }
            }
        }

        let mut best_var: Option<(u32, usize)> = None;
        for (idx, &(p, n)) in counts.iter().enumerate() {
            if p == 0 && n == 0 {
                continue;
            }
            let score = p.saturating_mul(n);
            if best_var.is_none_or(|(_, bs)| score < bs) {
                best_var = Some((idx as u32, score));
            }
        }
        let Some((var, _)) = best_var else {
            break;
        };

        let mut pos: Vec<(i128, LinearIneq)> = Vec::new();
        let mut neg: Vec<(i128, LinearIneq)> = Vec::new();
        let mut rest: Vec<LinearIneq> = Vec::with_capacity(work.len());
        let mut var_constraints: Vec<LinearIneq> = Vec::new();

        for ineq in work {
            match ineq.coeff_of(var) {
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

                // O(k1 + k2) sorted merge-join skipping `var`.
                let mut coeffs: Vec<(u32, i128)> =
                    Vec::with_capacity(ip.coeffs.len() + ineg.coeffs.len());
                let mut i = 0usize;
                let mut j = 0usize;
                while i < ip.coeffs.len() || j < ineg.coeffs.len() {
                    let a = ip.coeffs.get(i).copied();
                    let b = ineg.coeffs.get(j).copied();
                    match (a, b) {
                        (Some((ka, _)), _) if ka == var => {
                            i += 1;
                        }
                        (_, Some((kb, _))) if kb == var => {
                            j += 1;
                        }
                        (Some((ka, va)), Some((kb, vb))) if ka == kb => {
                            let Some(ma) = va.checked_mul(*cn) else {
                                return BranchRes::Unknown(
                                    "arithmetic overflow in Fourier-Motzkin".into(),
                                );
                            };
                            let Some(mb) = vb.checked_mul(*cp) else {
                                return BranchRes::Unknown(
                                    "arithmetic overflow in Fourier-Motzkin".into(),
                                );
                            };
                            let Some(sum) = ma.checked_add(mb) else {
                                return BranchRes::Unknown(
                                    "arithmetic overflow in Fourier-Motzkin".into(),
                                );
                            };
                            if sum != 0 {
                                coeffs.push((ka, sum));
                            }
                            i += 1;
                            j += 1;
                        }
                        (Some((ka, va)), Some((kb, _))) if ka < kb => {
                            let Some(m) = va.checked_mul(*cn) else {
                                return BranchRes::Unknown(
                                    "arithmetic overflow in Fourier-Motzkin".into(),
                                );
                            };
                            if m != 0 {
                                coeffs.push((ka, m));
                            }
                            i += 1;
                        }
                        (_, Some((kb, vb))) => {
                            let Some(m) = vb.checked_mul(*cp) else {
                                return BranchRes::Unknown(
                                    "arithmetic overflow in Fourier-Motzkin".into(),
                                );
                            };
                            if m != 0 {
                                coeffs.push((kb, m));
                            }
                            j += 1;
                        }
                        (Some((ka, va)), None) => {
                            let Some(m) = va.checked_mul(*cn) else {
                                return BranchRes::Unknown(
                                    "arithmetic overflow in Fourier-Motzkin".into(),
                                );
                            };
                            if m != 0 {
                                coeffs.push((ka, m));
                            }
                            i += 1;
                        }
                        (None, None) => break,
                    }
                }

                let derived = LinearIneq { coeffs, rhs }.normalize().unwrap();
                if derived.is_false() {
                    return BranchRes::Unsat;
                }
                if !derived.is_true() {
                    if let Some(existing) = rest.iter_mut().find(|e| e.coeffs == derived.coeffs) {
                        if derived.rhs < existing.rhs {
                            existing.rhs = derived.rhs;
                        }
                    } else {
                        rest.push(derived);
                        if rest.len() > MAX_CONSTRAINTS {
                            return BranchRes::Unknown("constraint limit exceeded".into());
                        }
                    }
                }
            }
        }

        eliminated.push((var, var_constraints));
        work = rest;
    }

    if approx {
        return BranchRes::Unknown("contains non-linear or uninterpreted terms".into());
    }

    // Back-substitute using flat Vec<i128> to build concrete integer counterexample witness.
    let mut vals: Vec<i128> = fixed.iter().map(|v| v.unwrap_or(0)).collect();
    let mut assigned: Vec<bool> = fixed.iter().map(|v| v.is_some()).collect();

    for (var, constraints) in eliminated.into_iter().rev() {
        let mut lo: Option<i128> = None;
        let mut hi: Option<i128> = None;
        for ineq in constraints {
            let Some(c) = ineq.coeff_of(var) else {
                continue;
            };
            let mut rem = ineq.rhs;
            let mut ok = true;
            for &(k, ck) in &ineq.coeffs {
                if k == var {
                    continue;
                }
                let vk = vals[k as usize];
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
        vals[var as usize] = chosen;
        assigned[var as usize] = true;
    }

    let mut ce: Vec<(String, String)> = Vec::new();
    for id in 0..num_vars {
        if !assigned[id] {
            continue;
        }
        let name = vars.name(id as u32);
        if !name.starts_with("__smt_") && !name.starts_with("__") {
            ce.push((name.to_string(), vals[id].to_string()));
        }
    }
    for (k, v) in bool_pos {
        if !k.starts_with("__smt_") && !k.starts_with("__") {
            ce.push((k.to_string(), v.to_string()));
        }
    }
    BranchRes::Sat(ce)
}
