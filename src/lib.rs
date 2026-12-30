pub mod alpha_rename;
pub mod ast;
pub mod ast_visit;
pub mod audit;
pub mod audit_extra;
pub mod audit_sarif;
pub mod backend;
pub mod backend_c;
mod backend_c_expr;
mod backend_c_helpers;
mod backend_expr;
pub mod backend_wasm;
mod backend_wasm_emit;
pub mod batch;
pub mod bench_diff;
pub mod bindgen;
mod bindgen_req;
mod bindgen_wasm;
pub mod borrow;
pub mod cache;
pub mod cert;
pub mod effects;
pub mod eval;
pub mod formula;
pub mod interp;
mod interp_val;
pub mod json;
pub mod lexer;
pub mod linear;
mod linear_fm;
pub mod llm_eval;
pub mod loader;
pub mod loop_engine;
pub mod lsp;
pub mod mcp;
mod mcp_tools;
pub mod mono;
mod mono_fn;
pub mod parser;
mod parser_expr;
mod parser_stmt;
pub mod port;
pub mod proptest;
pub mod prover;
mod prover_lift;
pub mod quant;
pub mod rattle_conv;
pub mod rattle_rt;
pub mod repair;
mod repair_syn;
pub mod self_hosted;
pub mod smtlib;
mod smtlib_fp;
pub mod stdlib;
pub mod typecheck;
mod typecheck_expr;
mod typecheck_resolve;
pub mod update;
pub mod vcgen;
mod vcgen_call;
mod vcgen_expr;
pub mod vcgen_float;
mod vcgen_loop;
pub mod witness;

use std::path::Path;
use std::time::Instant;

use ast::{CheckedProgram, Diagnostic};
use backend::{Backend, BuildArtifact, CodegenOptions, RustNativeBackend};
use prover::{prove_vc, ProofOutcome, SolverMode};
use vcgen::{generate_vcs, generate_vcs_with_ptr_bits, VerificationCondition};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FnStatus {
    Verified,
    Failed,
    Trusted,
    Unproved,
}

#[derive(Debug, Clone)]
pub struct FnReport {
    pub name: String,
    pub status: FnStatus,
    pub proved: usize,
    pub failed: usize,
    pub unknown: usize,
    pub axiom_deps: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct FailedVc {
    pub vc: VerificationCondition,
    pub outcome: ProofOutcome,
}

#[derive(Debug, Clone)]
pub struct VerificationReport {
    pub functions: Vec<FnReport>,
    pub total_vcs: usize,
    pub proved: usize,
    pub failed: usize,
    pub unknown: usize,
    pub failures: Vec<FailedVc>,
    pub warnings: Vec<Diagnostic>,
    pub elapsed_ms: u128,
}

impl VerificationReport {
    pub fn is_ok(&self) -> bool {
        self.failed == 0 && self.unknown == 0
    }
}

/// Fail-closed hybrid check selector: returns the set of `Span`s whose VCs returned `Unknown`
/// so codegen can retain runtime checks only on those operations. Returns `Err` if any VC was
/// refuted by the prover.
pub fn collect_hybrid_unproved_spans(
    report: &VerificationReport,
) -> Result<std::collections::HashSet<ast::Span>, Vec<&FailedVc>> {
    let refuted: Vec<&FailedVc> = report
        .failures
        .iter()
        .filter(|f| matches!(f.outcome, ProofOutcome::Refuted { .. }))
        .collect();
    if !refuted.is_empty() {
        return Err(refuted);
    }
    let spans = report
        .failures
        .iter()
        .filter(|f| matches!(f.outcome, ProofOutcome::Unknown { .. }))
        .map(|f| f.vc.span)
        .collect();
    Ok(spans)
}

pub fn check_source(source: &str) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let program = parser::parse_source(source).map_err(|d| vec![d])?;
    typecheck::typecheck(program)
}

pub type SourceFiles = Vec<(String, String)>;
pub type CheckFileResult = Result<(SourceFiles, CheckedProgram), (SourceFiles, Vec<Diagnostic>)>;

pub fn check_file(entry: &Path) -> CheckFileResult {
    let loaded = loader::load_program_from_file(entry)
        .map_err(|diags| (vec![(entry.display().to_string(), String::new())], diags))?;
    match typecheck::typecheck(loaded.program) {
        Ok(checked) => Ok((loaded.files, checked)),
        Err(diags) => Err((loaded.files, diags)),
    }
}

pub fn verify_program(checked: &CheckedProgram, mode: SolverMode) -> VerificationReport {
    verify_program_with_ptr_bits(checked, mode, 64)
}

pub fn verify_program_with_ptr_bits(
    checked: &CheckedProgram,
    mode: SolverMode,
    ptr_bits: u32,
) -> VerificationReport {
    let start = Instant::now();
    let vcs = generate_vcs_with_ptr_bits(checked, ptr_bits);
    let mut fn_reports: Vec<FnReport> = checked
        .program
        .functions
        .iter()
        .map(|f| {
            let status = if f.attrs.trusted {
                FnStatus::Trusted
            } else if f.attrs.unproved || f.attrs.prop_test {
                FnStatus::Unproved
            } else {
                FnStatus::Verified
            };
            FnReport {
                name: f.name.clone(),
                status,
                proved: 0,
                failed: 0,
                unknown: 0,
                axiom_deps: checked.axiom_deps.get(&f.name).cloned().unwrap_or_default(),
            }
        })
        .collect();

    let mut proved = 0usize;
    let mut failed = 0usize;
    let mut unknown = 0usize;
    let mut failures = Vec::new();

    // Prove VCs in parallel across CPU cores for larger modules (zero external deps).
    let outcomes: Vec<(VerificationCondition, ProofOutcome)> = if vcs.len() >= 64 {
        let workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .clamp(1, 8)
            .min(vcs.len());
        let chunk_size = vcs.len().div_ceil(workers);
        std::thread::scope(|scope| {
            let handles: Vec<_> = vcs
                .chunks(chunk_size)
                .map(|chunk| {
                    scope.spawn(move || {
                        chunk
                            .iter()
                            .map(|vc| (vc.clone(), prove_vc(vc, mode)))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            let mut results = Vec::with_capacity(vcs.len());
            for h in handles {
                if let Ok(part) = h.join() {
                    results.extend(part);
                }
            }
            results
        })
    } else {
        vcs.into_iter().map(|vc| {
            let o = prove_vc(&vc, mode);
            (vc, o)
        }).collect()
    };

    for (vc, outcome) in outcomes {
        let fr = fn_reports.iter_mut().find(|r| r.name == vc.function);
        match &outcome {
            ProofOutcome::Proved => {
                proved += 1;
                if let Some(r) = fr {
                    r.proved += 1;
                }
            }
            ProofOutcome::Refuted { .. } => {
                failed += 1;
                if let Some(r) = fr {
                    r.failed += 1;
                    r.status = FnStatus::Failed;
                }
                failures.push(FailedVc { vc, outcome });
            }
            ProofOutcome::Unknown { .. } => {
                unknown += 1;
                if let Some(r) = fr {
                    r.unknown += 1;
                    r.status = FnStatus::Failed;
                }
                failures.push(FailedVc { vc, outcome });
            }
        }
    }

    VerificationReport {
        functions: fn_reports,
        total_vcs: proved + failed + unknown,
        proved,
        failed,
        unknown,
        failures,
        warnings: checked.warnings.clone(),
        elapsed_ms: start.elapsed().as_millis(),
    }
}

pub fn emit_all_smtlib2(checked: &CheckedProgram) -> String {
    let vcs = generate_vcs(checked);
    let mut out = String::new();
    for vc in &vcs {
        out.push_str(&smtlib::vc_to_smtlib2(vc));
        out.push('\n');
    }
    out
}

pub fn build_source(
    source: &str,
    mode: SolverMode,
    opts: &CodegenOptions,
) -> Result<(VerificationReport, BuildArtifact), String> {
    let checked = check_source(source).map_err(|errs| {
        errs.iter()
            .map(|e| e.render("<source>", source))
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    let report = verify_program(&checked, mode);
    if opts.verified && !report.is_ok() {
        return Err(format!(
            "verification failed: {} failed, {} unknown out of {} VCs",
            report.failed, report.unknown, report.total_vcs
        ));
    }
    let backend = RustNativeBackend;
    let artifact = backend.build(&checked, opts)?;
    Ok((report, artifact))
}

pub fn run_interpreted(source: &str) -> Result<Vec<String>, String> {
    let checked = check_source(source).map_err(|errs| {
        errs.iter()
            .map(|e| e.render("<source>", source))
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    interp::run_main(&checked)
}
