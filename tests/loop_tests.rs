use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use fang::eval::{scorecard_to_json, EvalScorecard};
use fang::json::parse_json;
use fang::loop_engine::{judge_round, RoundDecision};

fn fang_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fang"))
}

fn sample_scorecard() -> EvalScorecard {
    EvalScorecard {
        version: "2026.12.21+0320".into(),
        proof_passed: 20,
        proof_total: 20,
        proof_tasks: vec![],
        repair_passed: 15,
        repair_total: 15,
        witness_confirmed: 5,
        witness_total: 5,
        real_world_passed: 4,
        real_world_total: 4,
        fuzz_total: 200,
        fuzz_proved: 83,
        fuzz_rejected: 117,
        soundness_bugs: 0,
        cold_prove_us: 5000,
        batch_ops_per_sec: 80000,
        stdlib_modules: 10,
        mcp_tools: 13,
        bindgen_langs: 7,
    }
}

#[test]
fn judge_round_keeps_improvements_and_rejects_regressions() {
    let base = sample_scorecard();
    let prev = scorecard_to_json(&base);

    // Identical run -> Keep, improved = false
    let same = judge_round(Some(&prev), &base, 3.0);
    assert_eq!(same.decision, RoundDecision::Keep);
    assert!(!same.improved);

    // Initial baseline (no prev) -> Keep, improved = true
    let init = judge_round(None, &base, 3.0);
    assert_eq!(init.decision, RoundDecision::Keep);
    assert!(init.improved);

    // Soundness bug -> hard Reject
    let mut buggy = base.clone();
    buggy.soundness_bugs = 1;
    let r_bug = judge_round(Some(&prev), &buggy, 3.0);
    assert_eq!(r_bug.decision, RoundDecision::Reject);

    // Proof regression -> hard Reject
    let mut reg = base.clone();
    reg.proof_passed = 19;
    let r_reg = judge_round(Some(&prev), &reg, 3.0);
    assert_eq!(r_reg.decision, RoundDecision::Reject);

    // Stdlib addition -> Keep, improved = true
    let mut better = base.clone();
    better.stdlib_modules = 11;
    let r_lib = judge_round(Some(&prev), &better, 3.0);
    assert_eq!(r_lib.decision, RoundDecision::Keep);
    assert!(r_lib.improved);

    // >= 3% speedup -> Keep, improved = true
    let mut faster = base.clone();
    faster.cold_prove_us = 4500; // -10%
    let r_fast = judge_round(Some(&prev), &faster, 3.0);
    assert_eq!(r_fast.decision, RoundDecision::Keep);
    assert!(r_fast.improved);
}

#[test]
fn autonomous_loop_stops_early_on_plateau() {
    let tmp_hist = std::env::temp_dir().join(format!("fang_loop_plat_{}.jsonl", std::process::id()));
    let _ = fs::remove_file(&tmp_hist);

    let out = Command::new(fang_bin())
        .args([
            "loop",
            "--improve-cmd",
            "exit 0",
            "--max-rounds",
            "10",
            "--patience",
            "2",
            "--min-speedup",
            "10000",
            "--history",
            tmp_hist.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    let _ = fs::remove_file(&tmp_hist);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let j = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(j.get("schema").and_then(|v| v.as_str()), Some("fang.loop/v1"));
    assert_eq!(j.get("rounds_run"), Some(&fang::json::JsonValue::Int(2)));
    assert_eq!(j.get("stop_reason").and_then(|v| v.as_str()), Some("plateau"));
}

#[test]
fn autonomous_loop_rejects_failing_test_gate() {
    let tmp_hist = std::env::temp_dir().join(format!("fang_loop_gate_{}.jsonl", std::process::id()));
    let _ = fs::remove_file(&tmp_hist);

    let out = Command::new(fang_bin())
        .args([
            "loop",
            "--improve-cmd",
            "exit 0",
            "--test-cmd",
            "exit 1",
            "--max-rounds",
            "5",
            "--patience",
            "1",
            "--history",
            tmp_hist.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    let _ = fs::remove_file(&tmp_hist);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let j = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(j.get("rejected"), Some(&fang::json::JsonValue::Int(1)));
    assert_eq!(j.get("stop_reason").and_then(|v| v.as_str()), Some("plateau"));
}

#[test]
fn cli_loop_plan_judge_and_mcp_13_tools() {
    let tmp_hist = std::env::temp_dir().join(format!("fang_loop_pj_{}.jsonl", std::process::id()));
    let _ = fs::remove_file(&tmp_hist);

    let plan = Command::new(fang_bin())
        .args([
            "loop",
            "--plan",
            "--history",
            tmp_hist.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(plan.status.success(), "{}", String::from_utf8_lossy(&plan.stderr));
    let pj = parse_json(String::from_utf8_lossy(&plan.stdout).trim()).unwrap();
    assert_eq!(
        pj.get("schema").and_then(|v| v.as_str()),
        Some("fang.loop-brief/v1")
    );
    assert!(pj.get("recommended_focus").and_then(|v| v.as_str()).is_some());

    let judge = Command::new(fang_bin())
        .args([
            "loop",
            "--judge",
            "--history",
            tmp_hist.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(judge.status.success(), "{}", String::from_utf8_lossy(&judge.stderr));
    let jj = parse_json(String::from_utf8_lossy(&judge.stdout).trim()).unwrap();
    assert_eq!(jj.get("decision").and_then(|v| v.as_str()), Some("keep"));

    // MCP tools/list must expose 13 tools including fang_loop.
    let mut mcp = Command::new(fang_bin())
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut m_in = mcp.stdin.take().unwrap();
    let mut m_out = BufReader::new(mcp.stdout.take().unwrap());
    let mut rpc = |msg: &str| {
        writeln!(m_in, "{}", msg).unwrap();
        m_in.flush().unwrap();
        let mut s = String::new();
        m_out.read_line(&mut s).unwrap();
        parse_json(s.trim()).unwrap()
    };
    let _ = rpc(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#);
    let list = rpc(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#);
    assert!(matches!(
        list.get("result").and_then(|r| r.get("tools")),
        Some(fang::json::JsonValue::Array(a)) if a.len() == 13
    ));
    let call = rpc(
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"fang_loop","arguments":{"mode":"plan"}}}"#,
    );
    assert_eq!(
        call.get("result")
            .and_then(|r| r.get("isError"))
            .and_then(|v| v.as_bool()),
        Some(false)
    );
    drop(m_in);
    let _ = mcp.wait();
    let _ = fs::remove_file(&tmp_hist);
}
