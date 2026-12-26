use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::time::Instant;

use crate::ast::CheckedProgram;
use crate::prover::{prove_vc, ProofOutcome, SolverMode};
use crate::vcgen::generate_vcs;
use crate::{FailedVc, FnReport, FnStatus, VerificationReport};

/// Compute a deterministic 64-bit FNV-1a hash for caching unchanged verified functions.
fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

pub fn hash_function_vcs(fn_name: &str, vcs: &[&crate::formula::VerificationCondition]) -> u64 {
    let mut buf = String::new();
    buf.push_str(env!("CARGO_PKG_VERSION"));
    buf.push('|');
    buf.push_str(fn_name);
    for vc in vcs {
        buf.push('|');
        buf.push_str(&vc.kind.to_string());
        buf.push(':');
        for p in &vc.premises {
            buf.push_str(&p.to_string());
            buf.push(';');
        }
        buf.push_str("=>");
        buf.push_str(&vc.goal.to_string());
    }
    fnv1a_64(buf.as_bytes())
}

fn load_cache(path: &Path) -> HashMap<String, (u64, usize)> {
    let mut map = HashMap::new();
    if let Ok(content) = fs::read_to_string(path) {
        for line in content.lines() {
            let parts: Vec<&str> = line.split('\t').collect();
            if parts.len() == 3 {
                if let (Ok(h), Ok(p)) = (u64::from_str_radix(parts[1], 16), parts[2].parse::<usize>()) {
                    map.insert(parts[0].to_string(), (h, p));
                }
            }
        }
    }
    map
}

fn save_cache(path: &Path, map: &HashMap<String, (u64, usize)>) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let mut lines: Vec<String> = map
        .iter()
        .map(|(name, (h, proved))| format!("{}\t{:016x}\t{}", name, h, proved))
        .collect();
    lines.sort();
    let _ = fs::write(path, lines.join("\n"));
}

/// Incrementally verify a program, reusing cached proofs for unchanged functions.
/// Returns `(report, cache_hits)`.
pub fn verify_program_cached(
    checked: &CheckedProgram,
    mode: SolverMode,
    cache_path: &Path,
) -> (VerificationReport, usize) {
    let start = Instant::now();
    let vcs = generate_vcs(checked);
    let mut cache = load_cache(cache_path);

    let mut vcs_by_fn: HashMap<String, Vec<&crate::formula::VerificationCondition>> = HashMap::new();
    for vc in &vcs {
        vcs_by_fn.entry(vc.function.clone()).or_default().push(vc);
    }

    let mut fn_reports = Vec::new();
    let mut total_proved = 0usize;
    let mut total_failed = 0usize;
    let mut total_unknown = 0usize;
    let mut failures = Vec::new();
    let mut cache_hits = 0usize;

    for f in &checked.program.functions {
        if f.attrs.trusted {
            fn_reports.push(FnReport {
                name: f.name.clone(),
                status: FnStatus::Trusted,
                proved: 0,
                failed: 0,
                unknown: 0,
                axiom_deps: Vec::new(),
            });
            continue;
        }
        if f.attrs.unproved || f.attrs.prop_test {
            fn_reports.push(FnReport {
                name: f.name.clone(),
                status: FnStatus::Unproved,
                proved: 0,
                failed: 0,
                unknown: 0,
                axiom_deps: Vec::new(),
            });
            continue;
        }

        let fn_vcs = vcs_by_fn.get(&f.name).map(|v| v.as_slice()).unwrap_or(&[]);
        let digest = hash_function_vcs(&f.name, fn_vcs);
        if let Some(&(cached_hash, cached_proved)) = cache.get(&f.name) {
            if cached_hash == digest && cached_proved == fn_vcs.len() {
                cache_hits += 1;
                total_proved += cached_proved;
                fn_reports.push(FnReport {
                    name: f.name.clone(),
                    status: FnStatus::Verified,
                    proved: cached_proved,
                    failed: 0,
                    unknown: 0,
                    axiom_deps: checked.axiom_deps.get(&f.name).cloned().unwrap_or_default(),
                });
                continue;
            }
        }

        let mut proved = 0usize;
        let mut failed = 0usize;
        let mut unknown = 0usize;
        for vc in fn_vcs {
            let outcome = prove_vc(vc, mode);
            match &outcome {
                ProofOutcome::Proved => proved += 1,
                ProofOutcome::Refuted { .. } => {
                    failed += 1;
                    failures.push(FailedVc {
                        vc: (*vc).clone(),
                        outcome,
                    });
                }
                ProofOutcome::Unknown { .. } => {
                    unknown += 1;
                    failures.push(FailedVc {
                        vc: (*vc).clone(),
                        outcome,
                    });
                }
            }
        }

        let ok = failed == 0 && unknown == 0;
        if ok {
            cache.insert(f.name.clone(), (digest, proved));
        } else {
            cache.remove(&f.name);
        }

        total_proved += proved;
        total_failed += failed;
        total_unknown += unknown;
        fn_reports.push(FnReport {
            name: f.name.clone(),
            status: if ok { FnStatus::Verified } else { FnStatus::Failed },
            proved,
            failed,
            unknown,
            axiom_deps: checked.axiom_deps.get(&f.name).cloned().unwrap_or_default(),
        });
    }

    save_cache(cache_path, &cache);

    (
        VerificationReport {
            functions: fn_reports,
            total_vcs: total_proved + total_failed + total_unknown,
            proved: total_proved,
            failed: total_failed,
            unknown: total_unknown,
            failures,
            warnings: checked.warnings.clone(),
            elapsed_ms: start.elapsed().as_millis(),
        },
        cache_hits,
    )
}
