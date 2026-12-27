use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::time::Instant;

use crate::cache::verify_program_cached;
use crate::json::{parse_json, JsonValue};
use crate::prover::{prove_vc, ProofOutcome, SolverMode};
use crate::vcgen::generate_vcs;
use crate::{check_file, verify_program};

#[derive(Debug, Clone)]
pub struct FnBenchMetric {
    pub name: String,
    pub vcs: usize,
    pub proved: usize,
    pub failed: usize,
    pub unknown: usize,
    pub prove_us: u128,
}

#[derive(Debug, Clone)]
pub struct BenchReport {
    pub file: String,
    pub vcs: usize,
    pub proved: usize,
    pub parse_typecheck_ms: f64,
    pub vcgen_ms: f64,
    pub prove_ms: f64,
    pub cached_prove_ms: f64,
    pub cache_hits: usize,
    pub functions: Vec<FnBenchMetric>,
}

#[derive(Debug, Clone)]
pub struct FnBenchDelta {
    pub name: String,
    pub status: &'static str,
    pub delta_vcs: i64,
    pub delta_proved: i64,
    pub delta_prove_us: i64,
    pub base_prove_us: i64,
    pub head_prove_us: i64,
}

#[derive(Debug, Clone)]
pub struct BenchDiffReport {
    pub base_file: String,
    pub head_file: String,
    pub delta_vcs: i64,
    pub delta_proved: i64,
    pub has_proof_regression: bool,
    pub functions: Vec<FnBenchDelta>,
}

pub fn run_bench(target: &str) -> Result<BenchReport, String> {
    let t0 = Instant::now();
    let (_files, checked) =
        check_file(Path::new(target)).map_err(|_| format!("failed to check '{}'", target))?;
    let check_ms = t0.elapsed().as_micros() as f64 / 1000.0;

    let t1 = Instant::now();
    let vcs = generate_vcs(&checked);
    let vcgen_ms = t1.elapsed().as_micros() as f64 / 1000.0;

    let mut fn_metrics: BTreeMap<String, FnBenchMetric> = BTreeMap::new();
    for vc in &vcs {
        let entry = fn_metrics.entry(vc.function.clone()).or_insert_with(|| FnBenchMetric {
            name: vc.function.clone(),
            vcs: 0,
            proved: 0,
            failed: 0,
            unknown: 0,
            prove_us: 0,
        });
        entry.vcs += 1;
        let tv = Instant::now();
        let outcome = prove_vc(vc, SolverMode::Builtin);
        entry.prove_us += tv.elapsed().as_micros();
        match outcome {
            ProofOutcome::Proved => entry.proved += 1,
            ProofOutcome::Refuted { .. } => entry.failed += 1,
            ProofOutcome::Unknown { .. } => entry.unknown += 1,
        }
    }

    let t2 = Instant::now();
    let report = verify_program(&checked, SolverMode::Builtin);
    let prove_ms = t2.elapsed().as_micros() as f64 / 1000.0;

    let cache_path = std::env::temp_dir().join(format!("fang_bench_{}.cache", std::process::id()));
    let _ = fs::remove_file(&cache_path);
    let _ = verify_program_cached(&checked, SolverMode::Builtin, &cache_path);
    let t3 = Instant::now();
    let (_cached_rep, cache_hits) =
        verify_program_cached(&checked, SolverMode::Builtin, &cache_path);
    let cache_ms = t3.elapsed().as_micros() as f64 / 1000.0;
    let _ = fs::remove_file(&cache_path);

    let mut functions: Vec<FnBenchMetric> = fn_metrics.into_values().collect();
    functions.sort_by(|a, b| b.prove_us.cmp(&a.prove_us).then_with(|| a.name.cmp(&b.name)));

    Ok(BenchReport {
        file: target.to_string(),
        vcs: vcs.len(),
        proved: report.proved,
        parse_typecheck_ms: check_ms,
        vcgen_ms,
        prove_ms,
        cached_prove_ms: cache_ms,
        cache_hits,
        functions,
    })
}

pub fn bench_report_to_json(rep: &BenchReport) -> JsonValue {
    let fns = JsonValue::Array(
        rep.functions
            .iter()
            .map(|f| {
                JsonValue::obj(vec![
                    ("name", JsonValue::Str(f.name.clone())),
                    ("vcs", JsonValue::Int(f.vcs as i64)),
                    ("proved", JsonValue::Int(f.proved as i64)),
                    ("failed", JsonValue::Int(f.failed as i64)),
                    ("unknown", JsonValue::Int(f.unknown as i64)),
                    ("prove_us", JsonValue::Int(f.prove_us as i64)),
                ])
            })
            .collect(),
    );
    JsonValue::obj(vec![
        ("file", JsonValue::Str(rep.file.clone())),
        ("vcs", JsonValue::Int(rep.vcs as i64)),
        ("proved", JsonValue::Int(rep.proved as i64)),
        ("parse_typecheck_ms", JsonValue::Str(format!("{:.3}", rep.parse_typecheck_ms))),
        ("vcgen_ms", JsonValue::Str(format!("{:.3}", rep.vcgen_ms))),
        ("prove_ms", JsonValue::Str(format!("{:.3}", rep.prove_ms))),
        ("cached_prove_ms", JsonValue::Str(format!("{:.3}", rep.cached_prove_ms))),
        ("cache_hits", JsonValue::Int(rep.cache_hits as i64)),
        ("functions", fns),
    ])
}

pub fn format_bench_text(rep: &BenchReport) -> String {
    let mut s = format!(
        "Fang benchmark: {}\n  VCs:             {} ({} proved)\n  parse+typecheck: {:.3} ms\n  vcgen:           {:.3} ms\n  prove (cold):    {:.3} ms\n  prove (cached):  {:.3} ms ({} hits)\n",
        rep.file, rep.vcs, rep.proved, rep.parse_typecheck_ms, rep.vcgen_ms, rep.prove_ms, rep.cached_prove_ms, rep.cache_hits
    );
    if !rep.functions.is_empty() {
        s.push_str("  Per-function:\n");
        for f in rep.functions.iter().take(12) {
            s.push_str(&format!(
                "    - {:<28} {}/{} proved  {} us\n",
                f.name, f.proved, f.vcs, f.prove_us
            ));
        }
    }
    s
}

fn json_i64(v: &JsonValue, key: &str) -> i64 {
    match v.get(key) {
        Some(JsonValue::Int(n)) => *n,
        _ => 0,
    }
}

fn parse_fn_map(doc: &JsonValue) -> BTreeMap<String, (i64, i64, i64, i64, i64)> {
    let mut map = BTreeMap::new();
    if let Some(JsonValue::Array(arr)) = doc.get("functions") {
        for item in arr {
            if let Some(name) = item.get("name").and_then(|v| v.as_str()) {
                map.insert(
                    name.to_string(),
                    (
                        json_i64(item, "vcs"),
                        json_i64(item, "proved"),
                        json_i64(item, "failed"),
                        json_i64(item, "unknown"),
                        json_i64(item, "prove_us"),
                    ),
                );
            }
        }
    }
    map
}

/// Compare two `fang bench --format json` reports per function and detect proof regressions.
pub fn compare_bench_json(base_raw: &str, head_raw: &str) -> Result<BenchDiffReport, String> {
    let base = parse_json(base_raw).map_err(|e| format!("invalid base bench JSON: {}", e))?;
    let head = parse_json(head_raw).map_err(|e| format!("invalid head bench JSON: {}", e))?;

    let base_map = parse_fn_map(&base);
    let head_map = parse_fn_map(&head);
    let all_names: BTreeSet<String> = base_map.keys().chain(head_map.keys()).cloned().collect();

    let mut deltas = Vec::new();
    let mut has_proof_regression = false;
    for name in all_names {
        match (base_map.get(&name), head_map.get(&name)) {
            (Some(b), Some(h)) => {
                let proof_regr = h.1 < b.1 || h.2 > b.2 || h.3 > b.3;
                if proof_regr {
                    has_proof_regression = true;
                }
                let status = if proof_regr {
                    "regressed"
                } else if h.1 > b.1 || h.2 < b.2 || h.3 < b.3 {
                    "improved"
                } else {
                    "unchanged"
                };
                deltas.push(FnBenchDelta {
                    name,
                    status,
                    delta_vcs: h.0 - b.0,
                    delta_proved: h.1 - b.1,
                    delta_prove_us: h.4 - b.4,
                    base_prove_us: b.4,
                    head_prove_us: h.4,
                });
            }
            (None, Some(h)) => {
                if h.2 > 0 || h.3 > 0 {
                    has_proof_regression = true;
                }
                deltas.push(FnBenchDelta {
                    name,
                    status: "added",
                    delta_vcs: h.0,
                    delta_proved: h.1,
                    delta_prove_us: h.4,
                    base_prove_us: 0,
                    head_prove_us: h.4,
                });
            }
            (Some(b), None) => {
                deltas.push(FnBenchDelta {
                    name,
                    status: "removed",
                    delta_vcs: -b.0,
                    delta_proved: -b.1,
                    delta_prove_us: -b.4,
                    base_prove_us: b.4,
                    head_prove_us: 0,
                });
            }
            (None, None) => {}
        }
    }

    Ok(BenchDiffReport {
        base_file: base.get("file").and_then(|v| v.as_str()).unwrap_or("base").into(),
        head_file: head.get("file").and_then(|v| v.as_str()).unwrap_or("head").into(),
        delta_vcs: json_i64(&head, "vcs") - json_i64(&base, "vcs"),
        delta_proved: json_i64(&head, "proved") - json_i64(&base, "proved"),
        has_proof_regression,
        functions: deltas,
    })
}

pub fn bench_diff_to_json(rep: &BenchDiffReport) -> JsonValue {
    let fns = JsonValue::Array(
        rep.functions
            .iter()
            .map(|d| {
                JsonValue::obj(vec![
                    ("name", JsonValue::Str(d.name.clone())),
                    ("status", JsonValue::Str(d.status.into())),
                    ("delta_vcs", JsonValue::Int(d.delta_vcs)),
                    ("delta_proved", JsonValue::Int(d.delta_proved)),
                    ("delta_prove_us", JsonValue::Int(d.delta_prove_us)),
                    ("base_prove_us", JsonValue::Int(d.base_prove_us)),
                    ("head_prove_us", JsonValue::Int(d.head_prove_us)),
                ])
            })
            .collect(),
    );
    JsonValue::obj(vec![
        ("ok", JsonValue::Bool(!rep.has_proof_regression)),
        ("base_file", JsonValue::Str(rep.base_file.clone())),
        ("head_file", JsonValue::Str(rep.head_file.clone())),
        ("delta_vcs", JsonValue::Int(rep.delta_vcs)),
        ("delta_proved", JsonValue::Int(rep.delta_proved)),
        ("has_proof_regression", JsonValue::Bool(rep.has_proof_regression)),
        ("functions", fns),
    ])
}

pub fn format_bench_diff_text(rep: &BenchDiffReport) -> String {
    let mut s = format!(
        "Fang bench compare: {} -> {} ({})\n  Delta: {:+} VCs, {:+} proved\n",
        rep.base_file,
        rep.head_file,
        if rep.has_proof_regression { "REGRESSION" } else { "OK" },
        rep.delta_vcs,
        rep.delta_proved
    );
    for d in &rep.functions {
        s.push_str(&format!(
            "  [{:<9}] {:<28} {:+} proved  {} -> {} us ({:+} us)\n",
            d.status.to_uppercase(),
            d.name,
            d.delta_proved,
            d.base_prove_us,
            d.head_prove_us,
            d.delta_prove_us
        ));
    }
    s
}
