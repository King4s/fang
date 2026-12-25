use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::eval::{run_scorecard, scorecard_to_json, EvalScorecard};
use crate::json::{parse_json, JsonValue};

pub const LOOP_SCHEMA: &str = "fang.loop/v1";
pub const LOOP_BRIEF_SCHEMA: &str = "fang.loop-brief/v1";

#[derive(Debug, Clone)]
pub struct LoopConfig {
    pub max_rounds: usize,
    pub patience: usize,
    pub budget_secs: u64,
    pub min_speedup_pct: f64,
    pub stop_on_perfect: bool,
    pub git_guard: bool,
    pub improve_cmd: Option<String>,
    pub test_cmd: Option<String>,
    pub history_path: PathBuf,
    pub report_path: Option<PathBuf>,
}

impl Default for LoopConfig {
    fn default() -> Self {
        Self {
            max_rounds: 10,
            patience: 2,
            budget_secs: 0,
            min_speedup_pct: 3.0,
            stop_on_perfect: false,
            git_guard: false,
            improve_cmd: None,
            test_cmd: None,
            history_path: PathBuf::from("benchmarks/history.jsonl"),
            report_path: None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RoundDecision {
    Keep,
    Reject,
}

impl RoundDecision {
    pub fn as_str(&self) -> &'static str {
        match self {
            RoundDecision::Keep => "keep",
            RoundDecision::Reject => "reject",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StopReason {
    None,
    GoalReached,
    Plateau,
    MaxRounds,
    BudgetExceeded,
}

impl StopReason {
    pub fn as_str(&self) -> &'static str {
        match self {
            StopReason::None => "none",
            StopReason::GoalReached => "goal_reached",
            StopReason::Plateau => "plateau",
            StopReason::MaxRounds => "max_rounds",
            StopReason::BudgetExceeded => "budget_exceeded",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Judgement {
    pub decision: RoundDecision,
    pub improved: bool,
    pub reason: String,
}

fn get_i64(v: &JsonValue, key: &str) -> Option<i64> {
    match v.get(key) {
        Some(JsonValue::Int(n)) => Some(*n),
        _ => None,
    }
}

pub fn is_perfect(sc: &EvalScorecard) -> bool {
    sc.soundness_bugs == 0
        && sc.proof_passed == sc.proof_total
        && sc.repair_passed == sc.repair_total
        && sc.witness_confirmed == sc.witness_total
        && sc.real_world_passed == sc.real_world_total
}

pub fn recommended_focus(sc: &EvalScorecard) -> &'static str {
    if sc.soundness_bugs > 0 {
        "fix soundness bugs immediately"
    } else if sc.proof_passed < sc.proof_total {
        "fix failing proof task(s)"
    } else if sc.repair_passed < sc.repair_total {
        "improve auto-repair coverage"
    } else if sc.real_world_passed < sc.real_world_total {
        "fix failing real-world verification task(s)"
    } else if sc.witness_confirmed < sc.witness_total {
        "improve counterexample witness replay"
    } else {
        "optimize cold_prove_us / batch_ops_per_sec, raise fuzz_proved, or add stdlib/real-world tasks"
    }
}

pub fn judge_round(
    prev: Option<&JsonValue>,
    cur: &EvalScorecard,
    min_speedup_pct: f64,
) -> Judgement {
    if cur.soundness_bugs > 0 {
        return Judgement {
            decision: RoundDecision::Reject,
            improved: false,
            reason: format!("soundness regression: {} bug(s) detected", cur.soundness_bugs),
        };
    }
    let Some(prev) = prev else {
        return Judgement {
            decision: RoundDecision::Keep,
            improved: true,
            reason: "initial baseline".into(),
        };
    };

    let checks: [(&str, i64); 5] = [
        ("proof_passed", cur.proof_passed as i64),
        ("repair_passed", cur.repair_passed as i64),
        ("real_world_passed", cur.real_world_passed as i64),
        ("witness_confirmed", cur.witness_confirmed as i64),
        ("stdlib_modules", cur.stdlib_modules as i64),
    ];

    let mut regressed = Vec::new();
    let mut improved = Vec::new();
    for (key, cur_val) in checks {
        if let Some(prev_val) = get_i64(prev, key) {
            if cur_val < prev_val {
                regressed.push(format!("{}: {} -> {}", key, prev_val, cur_val));
            } else if cur_val > prev_val {
                improved.push(format!("{}: {} -> {}", key, prev_val, cur_val));
            }
        }
    }

    if !regressed.is_empty() {
        return Judgement {
            decision: RoundDecision::Reject,
            improved: false,
            reason: format!("metric regression ({})", regressed.join(", ")),
        };
    }
    if !improved.is_empty() {
        return Judgement {
            decision: RoundDecision::Keep,
            improved: true,
            reason: format!("improved ({})", improved.join(", ")),
        };
    }

    // Check performance deltas when correctness counts are unchanged.
    let mut prove_speedup = 0.0_f64;
    let mut prove_regressed = false;
    if let Some(prev_us) = get_i64(prev, "cold_prove_us") {
        if prev_us > 0 {
            let delta_pct = ((prev_us - cur.cold_prove_us as i64) as f64) / (prev_us as f64) * 100.0;
            prove_speedup = delta_pct;
            if delta_pct < -15.0 {
                prove_regressed = true;
            }
        }
    }

    let mut batch_gain = 0.0_f64;
    let mut batch_regressed = false;
    if let Some(prev_ops) = get_i64(prev, "batch_ops_per_sec") {
        if prev_ops > 0 {
            let delta_pct =
                ((cur.batch_ops_per_sec as i64 - prev_ops) as f64) / (prev_ops as f64) * 100.0;
            batch_gain = delta_pct;
            if delta_pct < -15.0 {
                batch_regressed = true;
            }
        }
    }

    if (prove_speedup >= min_speedup_pct || batch_gain >= min_speedup_pct)
        && !prove_regressed
        && !batch_regressed
    {
        let mut parts = Vec::new();
        if prove_speedup >= min_speedup_pct {
            parts.push(format!("cold_prove_us -{:.1}%", prove_speedup));
        }
        if batch_gain >= min_speedup_pct {
            parts.push(format!("batch_ops_per_sec +{:.1}%", batch_gain));
        }
        return Judgement {
            decision: RoundDecision::Keep,
            improved: true,
            reason: format!("speedup ({})", parts.join(", ")),
        };
    }

    Judgement {
        decision: RoundDecision::Keep,
        improved: false,
        reason: "no measurable gain".into(),
    }
}

pub fn read_last_history(path: &Path) -> Option<JsonValue> {
    let content = fs::read_to_string(path).ok()?;
    let last = content.lines().rev().find(|l| !l.trim().is_empty())?;
    parse_json(last).ok()
}

pub fn append_history(path: &Path, json: &JsonValue) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create '{}': {}", parent.display(), e))?;
        }
    }
    let mut f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("failed to open '{}': {}", path.display(), e))?;
    writeln!(f, "{}", json.to_json())
        .map_err(|e| format!("failed to write '{}': {}", path.display(), e))
}

pub fn build_brief_json(
    round: usize,
    sc: &EvalScorecard,
    prev: Option<&JsonValue>,
    stale_rounds: usize,
    cfg: &LoopConfig,
) -> JsonValue {
    let failing_proofs: Vec<JsonValue> = sc
        .proof_tasks
        .iter()
        .filter(|(_, ok)| !*ok)
        .map(|(name, _)| JsonValue::Str(name.clone()))
        .collect();

    let mut gaps = Vec::new();
    if sc.soundness_bugs > 0 {
        gaps.push(JsonValue::Str(format!("soundness_bugs={}", sc.soundness_bugs)));
    }
    if sc.proof_passed < sc.proof_total {
        gaps.push(JsonValue::Str(format!(
            "proof_tasks={}/{}",
            sc.proof_passed, sc.proof_total
        )));
    }
    if sc.repair_passed < sc.repair_total {
        gaps.push(JsonValue::Str(format!(
            "auto_repair={}/{}",
            sc.repair_passed, sc.repair_total
        )));
    }
    if sc.real_world_passed < sc.real_world_total {
        gaps.push(JsonValue::Str(format!(
            "real_world={}/{}",
            sc.real_world_passed, sc.real_world_total
        )));
    }
    if sc.witness_confirmed < sc.witness_total {
        gaps.push(JsonValue::Str(format!(
            "witness={}/{}",
            sc.witness_confirmed, sc.witness_total
        )));
    }

    let prev_version = prev
        .and_then(|p| p.get("version"))
        .and_then(|v| v.as_str())
        .map(|s| JsonValue::Str(s.to_string()))
        .unwrap_or(JsonValue::Null);

    JsonValue::obj(vec![
        ("schema", JsonValue::Str(LOOP_BRIEF_SCHEMA.into())),
        ("round", JsonValue::Int(round as i64)),
        ("version", JsonValue::Str(sc.version.clone())),
        ("previous_version", prev_version),
        ("perfect", JsonValue::Bool(is_perfect(sc))),
        ("recommended_focus", JsonValue::Str(recommended_focus(sc).into())),
        ("failing_proof_tasks", JsonValue::Array(failing_proofs)),
        ("gaps", JsonValue::Array(gaps)),
        ("cold_prove_us", JsonValue::Int(sc.cold_prove_us as i64)),
        ("batch_ops_per_sec", JsonValue::Int(sc.batch_ops_per_sec as i64)),
        ("fuzz_proved", JsonValue::Int(sc.fuzz_proved as i64)),
        ("fuzz_total", JsonValue::Int(sc.fuzz_total as i64)),
        ("stdlib_modules", JsonValue::Int(sc.stdlib_modules as i64)),
        ("stale_rounds", JsonValue::Int(stale_rounds as i64)),
        ("patience", JsonValue::Int(cfg.patience as i64)),
        ("max_rounds", JsonValue::Int(cfg.max_rounds as i64)),
    ])
}

fn run_shell_cmd(cmd: &str, brief_path: &Path, round: usize) -> Result<bool, String> {
    let mut c = if cfg!(windows) {
        let mut p = Command::new("pwsh");
        p.args(["-NoProfile", "-Command", cmd]);
        p
    } else {
        let mut p = Command::new("sh");
        p.args(["-c", cmd]);
        p
    };
    c.env("FANG_LOOP_BRIEF", brief_path)
        .env("FANG_LOOP_ROUND", round.to_string());
    let status = c
        .status()
        .map_err(|e| format!("failed to run command '{}': {}", cmd, e))?;
    Ok(status.success())
}

fn git_rollback() {
    let _ = Command::new("git").args(["checkout", "--", "."]).status();
}

pub fn run_autonomous_loop(cfg: &LoopConfig) -> Result<JsonValue, String> {
    let Some(improve_cmd) = cfg.improve_cmd.as_deref() else {
        return Err("missing --improve-cmd for autonomous loop (or use --plan / --judge)".into());
    };
    if cfg.git_guard {
        let out = Command::new("git")
            .args(["status", "--porcelain"])
            .output()
            .map_err(|e| format!("failed to run git status for --git-guard: {}", e))?;
        if !out.status.success() {
            return Err("git status failed; refusing --git-guard".into());
        }
        if !String::from_utf8_lossy(&out.stdout).trim().is_empty() {
            return Err(
                "refusing --git-guard on dirty git working tree; commit or stash changes first"
                    .into(),
            );
        }
    }

    let started = Instant::now();
    let baseline = run_scorecard();
    let mut prev: Option<JsonValue> =
        read_last_history(&cfg.history_path).or_else(|| Some(scorecard_to_json(&baseline)));
    let mut current_sc = baseline;

    let brief_path =
        std::env::temp_dir().join(format!("fang_loop_brief_{}.json", std::process::id()));
    let mut rounds_json = Vec::new();
    let mut kept = 0usize;
    let mut rejected = 0usize;
    let mut stale_rounds = 0usize;
    let mut stop_reason = StopReason::MaxRounds;

    for round in 1..=cfg.max_rounds {
        if cfg.budget_secs > 0 && started.elapsed().as_secs() >= cfg.budget_secs {
            stop_reason = StopReason::BudgetExceeded;
            break;
        }
        if cfg.stop_on_perfect && is_perfect(&current_sc) {
            stop_reason = StopReason::GoalReached;
            break;
        }

        let brief = build_brief_json(round, &current_sc, prev.as_ref(), stale_rounds, cfg);
        fs::write(&brief_path, brief.to_json())
            .map_err(|e| format!("failed to write brief '{}': {}", brief_path.display(), e))?;

        let improve_ok = run_shell_cmd(improve_cmd, &brief_path, round)?;
        if !improve_ok {
            rejected += 1;
            stale_rounds += 1;
            if cfg.git_guard {
                git_rollback();
            }
            rounds_json.push(JsonValue::obj(vec![
                ("round", JsonValue::Int(round as i64)),
                ("decision", JsonValue::Str(RoundDecision::Reject.as_str().into())),
                ("improved", JsonValue::Bool(false)),
                ("reason", JsonValue::Str("improve_cmd exited non-zero".into())),
            ]));
            if cfg.patience > 0 && stale_rounds >= cfg.patience {
                stop_reason = StopReason::Plateau;
                break;
            }
            continue;
        }

        if let Some(test_cmd) = cfg.test_cmd.as_deref() {
            let test_ok = run_shell_cmd(test_cmd, &brief_path, round)?;
            if !test_ok {
                rejected += 1;
                stale_rounds += 1;
                if cfg.git_guard {
                    git_rollback();
                }
                rounds_json.push(JsonValue::obj(vec![
                    ("round", JsonValue::Int(round as i64)),
                    ("decision", JsonValue::Str(RoundDecision::Reject.as_str().into())),
                    ("improved", JsonValue::Bool(false)),
                    ("reason", JsonValue::Str("test gate failed".into())),
                ]));
                if cfg.patience > 0 && stale_rounds >= cfg.patience {
                    stop_reason = StopReason::Plateau;
                    break;
                }
                continue;
            }
        }

        let cur = run_scorecard();
        let j = judge_round(prev.as_ref(), &cur, cfg.min_speedup_pct);
        let cur_json = scorecard_to_json(&cur);

        match j.decision {
            RoundDecision::Keep => {
                kept += 1;
                if j.improved {
                    stale_rounds = 0;
                    append_history(&cfg.history_path, &cur_json)?;
                    prev = Some(cur_json);
                } else {
                    stale_rounds += 1;
                }
                current_sc = cur;
            }
            RoundDecision::Reject => {
                rejected += 1;
                stale_rounds += 1;
                if cfg.git_guard {
                    git_rollback();
                }
            }
        }

        rounds_json.push(JsonValue::obj(vec![
            ("round", JsonValue::Int(round as i64)),
            ("decision", JsonValue::Str(j.decision.as_str().into())),
            ("improved", JsonValue::Bool(j.improved)),
            ("reason", JsonValue::Str(j.reason)),
            ("cold_prove_us", JsonValue::Int(current_sc.cold_prove_us as i64)),
            ("batch_ops_per_sec", JsonValue::Int(current_sc.batch_ops_per_sec as i64)),
        ]));

        if cfg.stop_on_perfect && is_perfect(&current_sc) {
            stop_reason = StopReason::GoalReached;
            break;
        }
        if cfg.patience > 0 && stale_rounds >= cfg.patience {
            stop_reason = StopReason::Plateau;
            break;
        }
    }

    let _ = fs::remove_file(&brief_path);

    let summary = JsonValue::obj(vec![
        ("schema", JsonValue::Str(LOOP_SCHEMA.into())),
        ("rounds_run", JsonValue::Int(rounds_json.len() as i64)),
        ("kept", JsonValue::Int(kept as i64)),
        ("rejected", JsonValue::Int(rejected as i64)),
        ("stop_reason", JsonValue::Str(stop_reason.as_str().into())),
        ("elapsed_ms", JsonValue::Int(started.elapsed().as_millis() as i64)),
        ("rounds", JsonValue::Array(rounds_json)),
    ]);

    if let Some(report_path) = &cfg.report_path {
        if let Some(parent) = report_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)
                    .map_err(|e| format!("failed to create '{}': {}", parent.display(), e))?;
            }
        }
        fs::write(report_path, summary.to_json())
            .map_err(|e| format!("failed to write report '{}': {}", report_path.display(), e))?;
    }

    Ok(summary)
}

pub fn format_plan_text(brief: &JsonValue) -> String {
    let focus = brief
        .get("recommended_focus")
        .and_then(|v| v.as_str())
        .unwrap_or("none");
    let perfect = brief.get("perfect").and_then(|v| v.as_bool()).unwrap_or(false);
    let cold_us = get_i64(brief, "cold_prove_us").unwrap_or(0);
    let ops = get_i64(brief, "batch_ops_per_sec").unwrap_or(0);
    let fuzz_p = get_i64(brief, "fuzz_proved").unwrap_or(0);
    let fuzz_t = get_i64(brief, "fuzz_total").unwrap_or(0);
    let stdlib = get_i64(brief, "stdlib_modules").unwrap_or(0);
    let mut out = String::new();
    out.push_str(&format!("Fang Loop Plan (perfect={})\n", perfect));
    out.push_str(&format!("  Recommended focus: {}\n", focus));
    out.push_str(&format!("  Cold prove median: {} us\n", cold_us));
    out.push_str(&format!("  Batch throughput:  {} ops/s\n", ops));
    out.push_str(&format!("  Fuzz proved:       {}/{}\n", fuzz_p, fuzz_t));
    out.push_str(&format!("  Stdlib modules:    {}\n", stdlib));
    out
}

pub fn format_judge_text(j: &Judgement, cur: &EvalScorecard) -> String {
    format!(
        "Fang Loop Judge: {} (improved={})\n  Reason: {}\n  Score: proof {}/{}, repair {}/{}, real-world {}/{}, witness {}/{}, bugs {}, {} us, {} ops/s\n",
        j.decision.as_str().to_uppercase(),
        j.improved,
        j.reason,
        cur.proof_passed,
        cur.proof_total,
        cur.repair_passed,
        cur.repair_total,
        cur.real_world_passed,
        cur.real_world_total,
        cur.witness_confirmed,
        cur.witness_total,
        cur.soundness_bugs,
        cur.cold_prove_us,
        cur.batch_ops_per_sec
    )
}

pub fn format_loop_summary_text(summary: &JsonValue) -> String {
    let runs = get_i64(summary, "rounds_run").unwrap_or(0);
    let kept = get_i64(summary, "kept").unwrap_or(0);
    let rejected = get_i64(summary, "rejected").unwrap_or(0);
    let stop = summary
        .get("stop_reason")
        .and_then(|v| v.as_str())
        .unwrap_or("unknown");
    let ms = get_i64(summary, "elapsed_ms").unwrap_or(0);
    let mut out = format!(
        "Fang Loop Summary: {} round(s), kept={}, rejected={}, stop={}, elapsed={} ms\n",
        runs, kept, rejected, stop, ms
    );
    if let Some(JsonValue::Array(rounds)) = summary.get("rounds") {
        for r in rounds {
            let n = get_i64(r, "round").unwrap_or(0);
            let dec = r.get("decision").and_then(|v| v.as_str()).unwrap_or("?");
            let reason = r.get("reason").and_then(|v| v.as_str()).unwrap_or("");
            out.push_str(&format!("  Round {}: [{}] {}\n", n, dec.to_uppercase(), reason));
        }
    }
    out
}
