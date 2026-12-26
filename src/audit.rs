use crate::ast::{Block, CheckedProgram, Expr, ExprKind, Function, Span, Stmt};
use crate::formula::{Formula, VcKind, VerificationCondition};
use crate::json::JsonValue;
use crate::prover::{prove_vc, ProofOutcome, SolverMode};
use crate::vcgen::extract_fn_contract_formulas;

#[derive(Debug, Clone)]
pub struct AssumeSite {
    pub function: String,
    pub line: usize,
    pub col: usize,
}

#[derive(Debug, Clone)]
pub struct AuditReport {
    pub pub_fn_count: usize,
    pub total_fn_count: usize,
    pub pure_pub_count: usize,
    pub impure_pub_fns: Vec<(String, Vec<String>)>,
    pub undeclared_effect_pub: Vec<String>,
    pub trusted_fns: Vec<String>,
    pub unproved_fns: Vec<String>,
    pub assume_sites: Vec<AssumeSite>,
    pub vacuous_requires: Vec<String>,
    pub trivial_ensures: Vec<String>,
    pub missing_ensures: Vec<String>,
    pub non_total_pub: Vec<String>,
}

impl AuditReport {
    /// True when no TCB escape hatches, vacuous preconditions, or trivial postconditions exist.
    pub fn is_clean(&self) -> bool {
        self.trusted_fns.is_empty()
            && self.unproved_fns.is_empty()
            && self.assume_sites.is_empty()
            && self.vacuous_requires.is_empty()
            && self.trivial_ensures.is_empty()
    }

    /// True when `is_clean()` holds AND every non-main/non-test `pub fn` is `#[total]` with `ensures`
    /// and explicitly declares any host effects via `needs { ... }`.
    pub fn is_strict_clean(&self) -> bool {
        self.is_clean()
            && self.missing_ensures.is_empty()
            && self.non_total_pub.is_empty()
            && self.undeclared_effect_pub.is_empty()
    }

    pub fn to_json(&self) -> JsonValue {
        let strs = |vs: &[String]| JsonValue::Array(vs.iter().map(|s| JsonValue::Str(s.clone())).collect());
        let impure = JsonValue::Array(
            self.impure_pub_fns
                .iter()
                .map(|(name, effs)| {
                    JsonValue::obj(vec![
                        ("function", JsonValue::Str(name.clone())),
                        ("effects", strs(effs)),
                    ])
                })
                .collect(),
        );
        let assumes = JsonValue::Array(
            self.assume_sites
                .iter()
                .map(|a| {
                    JsonValue::obj(vec![
                        ("function", JsonValue::Str(a.function.clone())),
                        ("line", JsonValue::Int(a.line as i64)),
                        ("col", JsonValue::Int(a.col as i64)),
                    ])
                })
                .collect(),
        );
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(self.is_clean())),
            ("strict_ok", JsonValue::Bool(self.is_strict_clean())),
            ("pub_fn_count", JsonValue::Int(self.pub_fn_count as i64)),
            ("total_fn_count", JsonValue::Int(self.total_fn_count as i64)),
            ("pure_pub_count", JsonValue::Int(self.pure_pub_count as i64)),
            ("impure_pub_fns", impure),
            ("undeclared_effect_pub", strs(&self.undeclared_effect_pub)),
            ("trusted_fns", strs(&self.trusted_fns)),
            ("unproved_fns", strs(&self.unproved_fns)),
            ("assume_sites", assumes),
            ("vacuous_requires", strs(&self.vacuous_requires)),
            ("trivial_ensures", strs(&self.trivial_ensures)),
            ("missing_ensures", strs(&self.missing_ensures)),
            ("non_total_pub", strs(&self.non_total_pub)),
        ])
    }
}

fn check_formula_implied(
    fn_name: &str,
    premises: Vec<Formula>,
    goal: Formula,
    span: Span,
    solver: SolverMode,
) -> bool {
    let vc = VerificationCondition {
        id: 0,
        function: fn_name.to_string(),
        kind: VcKind::Assertion,
        description: "audit check".into(),
        span,
        premises,
        goal,
    };
    matches!(prove_vc(&vc, solver), ProofOutcome::Proved)
}

fn collect_assumes_block(fn_name: &str, block: &Block, out: &mut Vec<AssumeSite>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Assume { span, .. } => out.push(AssumeSite {
                function: fn_name.to_string(),
                line: span.line,
                col: span.col,
            }),
            Stmt::While { body, .. } | Stmt::For { body, .. } => {
                collect_assumes_block(fn_name, body, out);
            }
            Stmt::Expr(e)
            | Stmt::Let { value: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::IndexAssign { value: e, .. }
            | Stmt::FieldAssign { value: e, .. }
            | Stmt::Return { value: Some(e), .. } => collect_assumes_expr(fn_name, e, out),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_assumes_expr(fn_name, tail, out);
    }
}

fn collect_assumes_expr(fn_name: &str, expr: &Expr, out: &mut Vec<AssumeSite>) {
    match &expr.kind {
        ExprKind::If { then_branch, else_branch, .. } => {
            collect_assumes_block(fn_name, then_branch, out);
            if let Some(eb) = else_branch {
                collect_assumes_block(fn_name, eb, out);
            }
        }
        ExprKind::Match { arms, .. } => {
            for arm in arms {
                collect_assumes_expr(fn_name, &arm.body, out);
            }
        }
        _ => {}
    }
}

fn count_assumes_in_fn(f: &Function) -> usize {
    let mut sites = Vec::new();
    collect_assumes_block(&f.name, &f.body, &mut sites);
    sites.len()
}

/// Audit a checked Fang program for TCB escape hatches, vacuous `requires`, trivial `ensures`,
/// and public API contract coverage.
pub fn audit_program(checked: &CheckedProgram, solver: SolverMode) -> AuditReport {
    let inferred_effects = crate::effects::infer_program_effects(&checked.program);
    let mut rep = AuditReport {
        pub_fn_count: 0,
        total_fn_count: 0,
        pure_pub_count: 0,
        impure_pub_fns: Vec::new(),
        undeclared_effect_pub: Vec::new(),
        trusted_fns: Vec::new(),
        unproved_fns: Vec::new(),
        assume_sites: Vec::new(),
        vacuous_requires: Vec::new(),
        trivial_ensures: Vec::new(),
        missing_ensures: Vec::new(),
        non_total_pub: Vec::new(),
    };

    for f in &checked.program.functions {
        if f.attrs.test || f.attrs.prop_test {
            continue;
        }
        rep.total_fn_count += 1;
        let is_api_pub = f.is_pub && f.name != "main";
        if is_api_pub {
            rep.pub_fn_count += 1;
            let effs: Vec<String> = inferred_effects
                .get(&f.name)
                .map(|s| s.iter().map(|e| e.as_str().to_string()).collect())
                .unwrap_or_default();
            if effs.is_empty() {
                rep.pure_pub_count += 1;
            } else {
                rep.impure_pub_fns.push((f.name.clone(), effs));
                if f.needs.is_none() {
                    rep.undeclared_effect_pub.push(f.name.clone());
                }
            }
            if f.ensures.is_empty() {
                rep.missing_ensures.push(f.name.clone());
            }
            if !f.attrs.total {
                rep.non_total_pub.push(f.name.clone());
            }
        }
        if f.attrs.trusted {
            rep.trusted_fns.push(f.name.clone());
        }
        if f.attrs.unproved {
            rep.unproved_fns.push(f.name.clone());
        }
        collect_assumes_block(&f.name, &f.body, &mut rep.assume_sites);

        if !f.requires.is_empty() || !f.ensures.is_empty() {
            let (bounds, reqs, ens) = extract_fn_contract_formulas(checked, f, None);
            if !reqs.is_empty() {
                let mut premises = bounds;
                premises.extend(reqs);
                if check_formula_implied(&f.name, premises, Formula::Bool(false), f.span, solver) {
                    rep.vacuous_requires.push(f.name.clone());
                }
            }
            for e in ens {
                if check_formula_implied(&f.name, Vec::new(), e, f.span, solver) {
                    rep.trivial_ensures.push(f.name.clone());
                    break;
                }
            }
        }
    }
    rep
}

#[derive(Debug, Clone)]
pub struct ContractRegression {
    pub function: String,
    pub kind: String,
    pub detail: String,
}

#[derive(Debug, Clone)]
pub struct ContractDiffReport {
    pub checked_pub_fns: usize,
    pub regressions: Vec<ContractRegression>,
    pub improvements: Vec<String>,
}

impl ContractDiffReport {
    pub fn has_regressions(&self) -> bool {
        !self.regressions.is_empty()
    }

    pub fn to_json(&self) -> JsonValue {
        let regs = JsonValue::Array(
            self.regressions
                .iter()
                .map(|r| {
                    JsonValue::obj(vec![
                        ("function", JsonValue::Str(r.function.clone())),
                        ("kind", JsonValue::Str(r.kind.clone())),
                        ("detail", JsonValue::Str(r.detail.clone())),
                    ])
                })
                .collect(),
        );
        let imps = JsonValue::Array(
            self.improvements
                .iter()
                .map(|s| JsonValue::Str(s.clone()))
                .collect(),
        );
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(!self.has_regressions())),
            ("checked_pub_fns", JsonValue::Int(self.checked_pub_fns as i64)),
            ("regressions", regs),
            ("improvements", imps),
        ])
    }
}

/// Semantically compare public function contracts between `old` and `new` using the SMT prover.
pub fn diff_contracts(
    old: &CheckedProgram,
    new: &CheckedProgram,
    solver: SolverMode,
) -> ContractDiffReport {
    let mut rep = ContractDiffReport {
        checked_pub_fns: 0,
        regressions: Vec::new(),
        improvements: Vec::new(),
    };

    for old_f in &old.program.functions {
        if !old_f.is_pub || old_f.name == "main" || old_f.attrs.test {
            continue;
        }
        rep.checked_pub_fns += 1;
        let Some(new_f) = new.fn_map.get(&old_f.name) else {
            rep.regressions.push(ContractRegression {
                function: old_f.name.clone(),
                kind: "removed_pub_fn".into(),
                detail: "public function was removed".into(),
            });
            continue;
        };
        if !new_f.is_pub {
            rep.regressions.push(ContractRegression {
                function: old_f.name.clone(),
                kind: "removed_pub_fn".into(),
                detail: "public function is no longer pub".into(),
            });
            continue;
        }
        if old_f.attrs.total && !new_f.attrs.total {
            rep.regressions.push(ContractRegression {
                function: old_f.name.clone(),
                kind: "dropped_total".into(),
                detail: "#[total] termination guarantee was removed".into(),
            });
        } else if !old_f.attrs.total && new_f.attrs.total {
            rep.improvements.push(format!("{}: added #[total]", old_f.name));
        }
        if !old_f.attrs.trusted && new_f.attrs.trusted {
            rep.regressions.push(ContractRegression {
                function: old_f.name.clone(),
                kind: "added_trusted".into(),
                detail: "#[trusted] escape hatch was added".into(),
            });
        } else if old_f.attrs.trusted && !new_f.attrs.trusted {
            rep.improvements.push(format!("{}: removed #[trusted]", old_f.name));
        }
        if !old_f.attrs.unproved && new_f.attrs.unproved {
            rep.regressions.push(ContractRegression {
                function: old_f.name.clone(),
                kind: "added_unproved".into(),
                detail: "#[unproved] escape hatch was added".into(),
            });
        } else if old_f.attrs.unproved && !new_f.attrs.unproved {
            rep.improvements.push(format!("{}: removed #[unproved]", old_f.name));
        }
        let old_assumes = count_assumes_in_fn(old_f);
        let new_assumes = count_assumes_in_fn(new_f);
        if new_assumes > old_assumes {
            rep.regressions.push(ContractRegression {
                function: old_f.name.clone(),
                kind: "added_assume".into(),
                detail: format!("assume count increased from {} to {}", old_assumes, new_assumes),
            });
        }
        let sig_match = old_f.params.len() == new_f.params.len()
            && old_f.params.iter().zip(&new_f.params).all(|(a, b)| a.ty == b.ty)
            && old_f.ret_type == new_f.ret_type;
        if !sig_match {
            rep.regressions.push(ContractRegression {
                function: old_f.name.clone(),
                kind: "signature_changed".into(),
                detail: "parameter types or return type changed".into(),
            });
            continue;
        }

        let old_names: Vec<String> = old_f.params.iter().map(|p| p.name.clone()).collect();
        let (old_bounds, old_reqs, old_ens) = extract_fn_contract_formulas(old, old_f, None);
        let (new_bounds, new_reqs, new_ens) =
            extract_fn_contract_formulas(new, new_f, Some(&old_names));

        // 1. Strengthened `requires`: old_reqs must still imply every new_req.
        let mut req_prem = old_bounds.clone();
        req_prem.extend(new_bounds.iter().cloned());
        req_prem.extend(old_reqs.iter().cloned());
        for nr in &new_reqs {
            if !check_formula_implied(&old_f.name, req_prem.clone(), nr.clone(), new_f.span, solver) {
                rep.regressions.push(ContractRegression {
                    function: old_f.name.clone(),
                    kind: "strengthened_requires".into(),
                    detail: format!("new precondition not implied by old requires: {}", nr),
                });
            }
        }

        // 2. Weakened `ensures`: old_reqs + new_ens must still imply every old_ens.
        let mut ens_prem = old_bounds;
        ens_prem.extend(new_bounds);
        ens_prem.extend(old_reqs);
        ens_prem.extend(new_ens.iter().cloned());
        for oe in &old_ens {
            if !check_formula_implied(&old_f.name, ens_prem.clone(), oe.clone(), new_f.span, solver) {
                rep.regressions.push(ContractRegression {
                    function: old_f.name.clone(),
                    kind: "weakened_ensures".into(),
                    detail: format!("old postcondition no longer guaranteed: {}", oe),
                });
            }
        }
        if old_ens.is_empty() && !new_ens.is_empty() {
            rep.improvements.push(format!("{}: added ensures contract", old_f.name));
        }
    }
    rep
}

pub fn format_audit_text(rep: &AuditReport) -> String {
    let mut s = format!(
        "Fang Proof Audit: {} ({} pub fn, {} pure pub fn, {} total fn)\n",
        if rep.is_clean() { "CLEAN" } else { "ISSUES FOUND" },
        rep.pub_fn_count,
        rep.pure_pub_count,
        rep.total_fn_count
    );
    for (name, effs) in &rep.impure_pub_fns {
        s.push_str(&format!("  [EFFECTS ] {} ({})\n", name, effs.join(", ")));
    }
    if !rep.undeclared_effect_pub.is_empty() {
        s.push_str(&format!(
            "  [NO-NEEDS] {} pub fn perform undeclared effects\n",
            rep.undeclared_effect_pub.join(", ")
        ));
    }
    if !rep.trusted_fns.is_empty() {
        s.push_str(&format!("  [TRUSTED ] {}\n", rep.trusted_fns.join(", ")));
    }
    if !rep.unproved_fns.is_empty() {
        s.push_str(&format!("  [UNPROVED] {}\n", rep.unproved_fns.join(", ")));
    }
    for a in &rep.assume_sites {
        s.push_str(&format!("  [ASSUME  ] {} ({}:{})\n", a.function, a.line, a.col));
    }
    if !rep.vacuous_requires.is_empty() {
        s.push_str(&format!("  [VACUOUS ] {}\n", rep.vacuous_requires.join(", ")));
    }
    if !rep.trivial_ensures.is_empty() {
        s.push_str(&format!("  [TRIVIAL ] {}\n", rep.trivial_ensures.join(", ")));
    }
    if !rep.missing_ensures.is_empty() {
        s.push_str(&format!("  [NO-SPEC ] {} pub fn missing ensures\n", rep.missing_ensures.len()));
    }
    if !rep.non_total_pub.is_empty() {
        s.push_str(&format!("  [NON-TOT ] {} pub fn without #[total]\n", rep.non_total_pub.len()));
    }
    s
}

pub fn format_contract_diff_text(rep: &ContractDiffReport) -> String {
    let mut s = format!(
        "Fang Contract Diff: {} ({} pub fn checked, {} regressions, {} improvements)\n",
        if rep.has_regressions() { "REGRESSIONS" } else { "OK" },
        rep.checked_pub_fns,
        rep.regressions.len(),
        rep.improvements.len()
    );
    for r in &rep.regressions {
        s.push_str(&format!("  [REGR] {} [{}]: {}\n", r.function, r.kind, r.detail));
    }
    for imp in &rep.improvements {
        s.push_str(&format!("  [IMPR] {}\n", imp));
    }
    s
}
