use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use crate::ast::CheckedProgram;
use crate::audit::{audit_program, AuditReport};
use crate::audit_extra::{
    check_uniqueness, format_witness, run_contract_mutations, scan_trojan_source, MutationReport,
    TrojanFinding, UniquenessFinding, UniquenessStatus,
};
use crate::effects::{infer_program_allocs, infer_program_recursion};
use crate::json::{parse_json, JsonValue};
use crate::prover::SolverMode;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AuditFormat {
    Text,
    Json,
    Sarif,
}

#[derive(Debug, Clone)]
pub struct AuditOptions {
    pub strict: bool,
    pub uniqueness: bool,
    pub mutate: bool,
    pub no_alloc: bool,
    pub no_recursion: bool,
    pub format: AuditFormat,
    pub solver: SolverMode,
    pub baseline: Option<PathBuf>,
    pub write_baseline: Option<PathBuf>,
}

#[derive(Debug, Clone)]
pub struct AuditFinding {
    pub id: String,
    pub rule_id: &'static str,
    pub level: &'static str,
    pub function: String,
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub message: String,
}

#[derive(Debug, Clone)]
pub struct ExtendedAuditReport {
    pub base: AuditReport,
    pub trojan_source: Vec<TrojanFinding>,
    pub no_alloc_violations: Vec<(String, String)>,
    pub no_recursion_violations: Vec<(String, String)>,
    pub uniqueness: Vec<UniquenessFinding>,
    pub mutations: Option<MutationReport>,
    pub all_findings: Vec<AuditFinding>,
    pub active_findings: Vec<AuditFinding>,
    pub baseline_suppressed: usize,
}

impl ExtendedAuditReport {
    pub fn is_ok(&self) -> bool {
        self.active_findings.iter().all(|f| f.level != "error")
    }
}

fn fn_loc(files: &[(String, String)], checked: &CheckedProgram, fn_name: &str) -> (String, usize, usize) {
    if let Some(f) = checked.fn_map.get(fn_name) {
        let file = files
            .get(f.span.file_id)
            .or_else(|| files.first())
            .map(|(p, _)| p.clone())
            .unwrap_or_else(|| "<source>".into());
        (file, f.span.line.max(1), f.span.col.max(1))
    } else {
        let file = files.first().map(|(p, _)| p.clone()).unwrap_or_else(|| "<source>".into());
        (file, 1, 1)
    }
}

fn make_finding(
    rule_id: &'static str,
    level: &'static str,
    function: impl Into<String>,
    file: impl Into<String>,
    line: usize,
    col: usize,
    message: impl Into<String>,
) -> AuditFinding {
    let function = function.into();
    let file = file.into();
    let message = message.into();
    let id = format!("{}:{}:{}", rule_id, function, if file.is_empty() { "-" } else { &file });
    AuditFinding { id, rule_id, level, function, file, line, col, message }
}

pub fn load_baseline_ids(path: &Path) -> Result<BTreeSet<String>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read baseline '{}': {}", path.display(), e))?;
    let val = parse_json(&raw)
        .map_err(|e| format!("invalid JSON in baseline '{}': {}", path.display(), e))?;
    let mut ids = BTreeSet::new();
    if let Some(JsonValue::Array(arr)) = val.get("finding_ids") {
        for item in arr {
            if let Some(s) = item.as_str() {
                ids.insert(s.to_string());
            }
        }
    }
    Ok(ids)
}

pub fn save_baseline_ids(path: &Path, findings: &[AuditFinding]) -> Result<(), String> {
    let ids: BTreeSet<String> = findings.iter().map(|f| f.id.clone()).collect();
    let doc = JsonValue::obj(vec![
        ("schema", JsonValue::Str("fang-audit-baseline-v1".into())),
        (
            "finding_ids",
            JsonValue::Array(ids.into_iter().map(JsonValue::Str).collect()),
        ),
    ]);
    fs::write(path, doc.to_json())
        .map_err(|e| format!("failed to write baseline '{}': {}", path.display(), e))
}

/// Run base proof audit plus Trojan Source, `--no-alloc`, `--no-recursion`, `--uniqueness`
/// (Couplet), `--mutate`, and optional baseline suppression.
pub fn run_extended_audit(
    files: &[(String, String)],
    checked: &CheckedProgram,
    opts: &AuditOptions,
    baseline_ids: Option<&BTreeSet<String>>,
) -> ExtendedAuditReport {
    let base = audit_program(checked, opts.solver);
    let trojan_source = scan_trojan_source(files);

    let mut no_alloc_violations = Vec::new();
    if opts.no_alloc {
        let allocs = infer_program_allocs(&checked.program);
        for f in &checked.program.functions {
            if f.attrs.test || f.attrs.prop_test {
                continue;
            }
            if let Some(reason) = allocs.get(&f.name) {
                no_alloc_violations.push((f.name.clone(), reason.clone()));
            }
        }
    }

    let mut no_recursion_violations = Vec::new();
    if opts.no_recursion {
        let recs = infer_program_recursion(&checked.program);
        for f in &checked.program.functions {
            if f.attrs.test || f.attrs.prop_test {
                continue;
            }
            if let Some(reason) = recs.get(&f.name) {
                no_recursion_violations.push((f.name.clone(), reason.clone()));
            }
        }
    }

    let uniqueness = if opts.uniqueness {
        check_uniqueness(checked, opts.solver)
    } else {
        Vec::new()
    };

    let mutations = if opts.mutate {
        Some(run_contract_mutations(checked, opts.solver))
    } else {
        None
    };

    let mut all_findings = Vec::new();
    for name in &base.trusted_fns {
        let (file, line, col) = fn_loc(files, checked, name);
        all_findings.push(make_finding("FA001", "error", name, file, line, col, format!("function '{}' is marked #[trusted]", name)));
    }
    for name in &base.unproved_fns {
        let (file, line, col) = fn_loc(files, checked, name);
        all_findings.push(make_finding("FA002", "error", name, file, line, col, format!("function '{}' is marked #[unproved]", name)));
    }
    for a in &base.assume_sites {
        let (file, _, _) = fn_loc(files, checked, &a.function);
        all_findings.push(make_finding("FA003", "error", &a.function, file, a.line.max(1), a.col.max(1), format!("unproved assume statement in '{}'", a.function)));
    }
    for name in &base.vacuous_requires {
        let (file, line, col) = fn_loc(files, checked, name);
        all_findings.push(make_finding("FA004", "error", name, file, line, col, format!("requires clause of '{}' is vacuous (implies false)", name)));
    }
    for name in &base.trivial_ensures {
        let (file, line, col) = fn_loc(files, checked, name);
        all_findings.push(make_finding("FA005", "error", name, file, line, col, format!("ensures clause of '{}' is trivially true", name)));
    }
    if opts.strict {
        for name in &base.missing_ensures {
            let (file, line, col) = fn_loc(files, checked, name);
            all_findings.push(make_finding("FA006", "error", name, file, line, col, format!("public function '{}' is missing ensures contract", name)));
        }
        for name in &base.non_total_pub {
            let (file, line, col) = fn_loc(files, checked, name);
            all_findings.push(make_finding("FA007", "error", name, file, line, col, format!("public function '{}' is missing #[total]", name)));
        }
        for name in &base.undeclared_effect_pub {
            let (file, line, col) = fn_loc(files, checked, name);
            all_findings.push(make_finding("FA008", "error", name, file, line, col, format!("public function '{}' performs undeclared host effects (add needs {{ ... }})", name)));
        }
    }
    for t in &trojan_source {
        all_findings.push(AuditFinding {
            id: format!("FA009:{}:{}:U+{:04X}", t.file, t.line, t.codepoint),
            rule_id: "FA009",
            level: "error",
            function: "<source>".into(),
            file: t.file.clone(),
            line: t.line.max(1),
            col: t.col.max(1),
            message: format!("suspicious Unicode U+{:04X}: {}", t.codepoint, t.description),
        });
    }
    for (name, reason) in &no_alloc_violations {
        let (file, line, col) = fn_loc(files, checked, name);
        all_findings.push(make_finding("FA010", "error", name, file, line, col, format!("function '{}' allocates heap memory via {}", name, reason)));
    }
    for (name, reason) in &no_recursion_violations {
        let (file, line, col) = fn_loc(files, checked, name);
        all_findings.push(make_finding("FA011", "error", name, file, line, col, format!("function '{}' uses recursion ({})", name, reason)));
    }
    for u in &uniqueness {
        if let UniquenessStatus::Couplet { witness } = &u.status {
            let (file, _, _) = fn_loc(files, checked, &u.function);
            let w_str = format_witness(witness);
            all_findings.push(make_finding(
                "FA012",
                "error",
                &u.function,
                file,
                u.line.max(1),
                u.col.max(1),
                format!("under-specified contract (COUPLET): two distinct outputs pass ({})", w_str),
            ));
        }
    }
    if let Some(mrep) = &mutations {
        for s in &mrep.survived {
            let (file, _, _) = fn_loc(files, checked, &s.function);
            let w = s.witness.as_deref().unwrap_or("behavioral check skipped");
            all_findings.push(AuditFinding {
                id: format!("FA013:{}:{}", s.function, s.mutation_id),
                rule_id: "FA013",
                level: "error",
                function: s.function.clone(),
                file,
                line: s.line.max(1),
                col: s.col.max(1),
                message: format!("surviving contract mutant '{}' ({}): {}", s.mutation_id, s.description, w),
            });
        }
    }

    let mut active_findings = Vec::new();
    let mut baseline_suppressed = 0usize;
    for f in &all_findings {
        if baseline_ids.map_or(false, |b| b.contains(&f.id)) {
            baseline_suppressed += 1;
        } else {
            active_findings.push(f.clone());
        }
    }

    ExtendedAuditReport {
        base,
        trojan_source,
        no_alloc_violations,
        no_recursion_violations,
        uniqueness,
        mutations,
        all_findings,
        active_findings,
        baseline_suppressed,
    }
}

pub fn format_extended_audit_text(rep: &ExtendedAuditReport) -> String {
    let mut s = crate::audit::format_audit_text(&rep.base);
    if !rep.trojan_source.is_empty() {
        for t in &rep.trojan_source {
            s.push_str(&format!(
                "  [TROJAN  ] {}:{}:{} U+{:04X} ({})\n",
                t.file, t.line, t.col, t.codepoint, t.description
            ));
        }
    }
    for (name, reason) in &rep.no_alloc_violations {
        s.push_str(&format!("  [ALLOC   ] {} ({})\n", name, reason));
    }
    for (name, reason) in &rep.no_recursion_violations {
        s.push_str(&format!("  [RECURSE ] {} ({})\n", name, reason));
    }
    if !rep.uniqueness.is_empty() {
        let mut couplets = 0usize;
        let mut one_liners = 0usize;
        for u in &rep.uniqueness {
            match &u.status {
                UniquenessStatus::OneLiner => one_liners += 1,
                UniquenessStatus::Couplet { witness } => {
                    couplets += 1;
                    s.push_str(&format!(
                        "  [COUPLET ] {} ({})\n",
                        u.function,
                        format_witness(witness)
                    ));
                }
                UniquenessStatus::Unknown(reason) => {
                    s.push_str(&format!("  [UNIQ?   ] {} ({})\n", u.function, reason));
                }
            }
        }
        s.push_str(&format!(
            "  Uniqueness: {} one-liner(s), {} couplet(s)\n",
            one_liners, couplets
        ));
    }
    if let Some(m) = &rep.mutations {
        for sm in &m.survived {
            let w = sm.witness.as_deref().unwrap_or("untested");
            s.push_str(&format!(
                "  [MUTANT  ] {} [{}] {} ({})\n",
                sm.function, sm.mutation_id, sm.description, w
            ));
        }
        s.push_str(&format!(
            "  Mutations: {}/{} killed, {} equivalent skipped, {} survived ({} fn)\n",
            m.killed, m.total_mutants, m.equivalent_skipped, m.survived.len(), m.functions_tested
        ));
    }
    if rep.baseline_suppressed > 0 {
        s.push_str(&format!(
            "  Baseline: {} known finding(s) suppressed, {} active\n",
            rep.baseline_suppressed,
            rep.active_findings.len()
        ));
    }
    s
}

pub fn extended_audit_to_json(rep: &ExtendedAuditReport) -> JsonValue {
    let mut fields = match rep.base.to_json() {
        JsonValue::Object(map) => map,
        _ => Vec::new(),
    };
    let set_field = |fields: &mut Vec<(String, JsonValue)>, key: &str, val: JsonValue| {
        if let Some((_, existing)) = fields.iter_mut().find(|(k, _)| k == key) {
            *existing = val;
        } else {
            fields.push((key.to_string(), val));
        }
    };
    set_field(&mut fields, "ok", JsonValue::Bool(rep.is_ok()));
    set_field(
        &mut fields,
        "trojan_source",
        JsonValue::Array(
            rep.trojan_source
                .iter()
                .map(|t| {
                    JsonValue::obj(vec![
                        ("file", JsonValue::Str(t.file.clone())),
                        ("line", JsonValue::Int(t.line as i64)),
                        ("col", JsonValue::Int(t.col as i64)),
                        ("codepoint", JsonValue::Str(format!("U+{:04X}", t.codepoint))),
                        ("description", JsonValue::Str(t.description.into())),
                    ])
                })
                .collect(),
        ),
    );
    set_field(
        &mut fields,
        "no_alloc_violations",
        JsonValue::Array(
            rep.no_alloc_violations
                .iter()
                .map(|(n, r)| JsonValue::obj(vec![("function", JsonValue::Str(n.clone())), ("reason", JsonValue::Str(r.clone()))]))
                .collect(),
        ),
    );
    set_field(
        &mut fields,
        "no_recursion_violations",
        JsonValue::Array(
            rep.no_recursion_violations
                .iter()
                .map(|(n, r)| JsonValue::obj(vec![("function", JsonValue::Str(n.clone())), ("reason", JsonValue::Str(r.clone()))]))
                .collect(),
        ),
    );
    set_field(
        &mut fields,
        "uniqueness",
        JsonValue::Array(
            rep.uniqueness
                .iter()
                .map(|u| match &u.status {
                    UniquenessStatus::OneLiner => JsonValue::obj(vec![
                        ("function", JsonValue::Str(u.function.clone())),
                        ("status", JsonValue::Str("one-liner".into())),
                    ]),
                    UniquenessStatus::Couplet { witness } => JsonValue::obj(vec![
                        ("function", JsonValue::Str(u.function.clone())),
                        ("status", JsonValue::Str("couplet".into())),
                        ("witness", JsonValue::Str(format_witness(witness))),
                    ]),
                    UniquenessStatus::Unknown(reason) => JsonValue::obj(vec![
                        ("function", JsonValue::Str(u.function.clone())),
                        ("status", JsonValue::Str("unknown".into())),
                        ("reason", JsonValue::Str(reason.clone())),
                    ]),
                })
                .collect(),
        ),
    );
    if let Some(m) = &rep.mutations {
        set_field(
            &mut fields,
            "mutations",
            JsonValue::obj(vec![
                ("functions_tested", JsonValue::Int(m.functions_tested as i64)),
                ("total_mutants", JsonValue::Int(m.total_mutants as i64)),
                ("killed", JsonValue::Int(m.killed as i64)),
                ("equivalent_skipped", JsonValue::Int(m.equivalent_skipped as i64)),
                (
                    "survived",
                    JsonValue::Array(
                        m.survived
                            .iter()
                            .map(|s| {
                                JsonValue::obj(vec![
                                    ("function", JsonValue::Str(s.function.clone())),
                                    ("mutation_id", JsonValue::Str(s.mutation_id.clone())),
                                    ("description", JsonValue::Str(s.description.clone())),
                                    ("witness", JsonValue::Str(s.witness.clone().unwrap_or_default())),
                                ])
                            })
                            .collect(),
                    ),
                ),
            ]),
        );
    }
    set_field(&mut fields, "baseline_suppressed", JsonValue::Int(rep.baseline_suppressed as i64));
    set_field(
        &mut fields,
        "active_findings",
        JsonValue::Array(
            rep.active_findings
                .iter()
                .map(|f| {
                    JsonValue::obj(vec![
                        ("id", JsonValue::Str(f.id.clone())),
                        ("rule_id", JsonValue::Str(f.rule_id.into())),
                        ("level", JsonValue::Str(f.level.into())),
                        ("function", JsonValue::Str(f.function.clone())),
                        ("file", JsonValue::Str(f.file.clone())),
                        ("line", JsonValue::Int(f.line as i64)),
                        ("col", JsonValue::Int(f.col as i64)),
                        ("message", JsonValue::Str(f.message.clone())),
                    ])
                })
                .collect(),
        ),
    );
    JsonValue::Object(fields)
}

/// Emit SARIF v2.1.0 JSON for GitHub Code Scanning and IDE security panels.
pub fn audit_to_sarif(rep: &ExtendedAuditReport) -> JsonValue {
    let rules_meta: &[(&str, &str)] = &[
        ("FA001", "Function marked #[trusted] bypasses proof verification"),
        ("FA002", "Function marked #[unproved] skips proof verification"),
        ("FA003", "Unproved assume statement"),
        ("FA004", "Vacuous requires precondition implies false"),
        ("FA005", "Trivial ensures postcondition is always true"),
        ("FA006", "Public function missing ensures contract (--strict)"),
        ("FA007", "Public function missing #[total] attribute (--strict)"),
        ("FA008", "Public function performs undeclared host effects (--strict)"),
        ("FA009", "Suspicious Trojan Source / hidden Unicode character"),
        ("FA010", "Heap allocation detected under --no-alloc"),
        ("FA011", "Direct or transitive recursion detected under --no-recursion"),
        ("FA012", "Under-specified contract (COUPLET): two distinct outputs satisfy ensures"),
        ("FA013", "Surviving contract mutant not caught by ensures contract"),
    ];
    let rules = JsonValue::Array(
        rules_meta
            .iter()
            .map(|(id, desc)| {
                JsonValue::obj(vec![
                    ("id", JsonValue::Str((*id).into())),
                    ("shortDescription", JsonValue::obj(vec![("text", JsonValue::Str((*desc).into()))])),
                ])
            })
            .collect(),
    );
    let results = JsonValue::Array(
        rep.active_findings
            .iter()
            .map(|f| {
                JsonValue::obj(vec![
                    ("ruleId", JsonValue::Str(f.rule_id.into())),
                    ("level", JsonValue::Str(f.level.into())),
                    ("message", JsonValue::obj(vec![("text", JsonValue::Str(f.message.clone()))])),
                    (
                        "locations",
                        JsonValue::Array(vec![JsonValue::obj(vec![(
                            "physicalLocation",
                            JsonValue::obj(vec![
                                (
                                    "artifactLocation",
                                    JsonValue::obj(vec![("uri", JsonValue::Str(f.file.replace('\\', "/")))]),
                                ),
                                (
                                    "region",
                                    JsonValue::obj(vec![
                                        ("startLine", JsonValue::Int(f.line.max(1) as i64)),
                                        ("startColumn", JsonValue::Int(f.col.max(1) as i64)),
                                    ]),
                                ),
                            ]),
                        )])]),
                    ),
                ])
            })
            .collect(),
    );
    JsonValue::obj(vec![
        (
            "$schema",
            JsonValue::Str("https://json.schemastore.org/sarif-2.1.0.json".into()),
        ),
        ("version", JsonValue::Str("2.1.0".into())),
        (
            "runs",
            JsonValue::Array(vec![JsonValue::obj(vec![
                (
                    "tool",
                    JsonValue::obj(vec![(
                        "driver",
                        JsonValue::obj(vec![
                            ("name", JsonValue::Str("Fang".into())),
                            ("version", JsonValue::Str(env!("CARGO_PKG_VERSION").into())),
                            ("informationUri", JsonValue::Str("https://github.com/King4s/fang".into())),
                            ("rules", rules),
                        ]),
                    )]),
                ),
                ("results", results),
            ])]),
        ),
    ])
}
