use std::path::PathBuf;
use std::process::Command;

use fang::audit_extra::{check_uniqueness, run_contract_mutations, scan_trojan_source, UniquenessStatus};
use fang::check_source;
use fang::json::{parse_json, JsonValue};
use fang::prover::SolverMode;

fn fang_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_fang"))
}

fn tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "fang_rattle_eco_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn uniqueness_couplet_flags_underspecified_and_proves_complete_contract() {
    let src = "\
#[total]
pub fn bigger_weak(x: u8, y: u8) -> u8
    ensures { result >= x && result >= y }
{
    if x < y { y } else { x }
}

#[total]
pub fn bigger_fixed(x: u8, y: u8) -> u8
    ensures { result >= x && result >= y && (result == x || result == y) }
{
    if x < y { y } else { x }
}
";
    let checked = check_source(src).unwrap_or_else(|e| panic!("check failed: {:?}", e));
    let findings = check_uniqueness(&checked, SolverMode::Builtin);
    assert_eq!(findings.len(), 2);

    let weak = findings.iter().find(|f| f.function == "bigger_weak").unwrap();
    match &weak.status {
        UniquenessStatus::Couplet { witness } => {
            let r1 = witness.iter().find(|(k, _)| k == "result_1").map(|(_, v)| v.as_str());
            let r2 = witness.iter().find(|(k, _)| k == "result_2").map(|(_, v)| v.as_str());
            assert!(
                r1.is_some() && r2.is_some() && r1 != r2,
                "expected distinct result_1 != result_2 witness, got {:?}",
                witness
            );
        }
        other => panic!("expected bigger_weak to be Couplet, got {:?}", other),
    }

    let fixed = findings.iter().find(|f| f.function == "bigger_fixed").unwrap();
    assert!(
        matches!(fixed.status, UniquenessStatus::OneLiner),
        "expected bigger_fixed to be OneLiner, got {:?}",
        fixed.status
    );
}

#[test]
fn mutation_testing_catches_weak_contract_and_skips_equivalent_mutants() {
    let weak_src = "\
#[total]
pub fn bigger_weak(x: u8, y: u8) -> u8
    ensures { result >= x && result >= y }
{
    if x < y { y } else { x }
}
";
    let weak_checked = check_source(weak_src).unwrap();
    let weak_rep = run_contract_mutations(&weak_checked, SolverMode::Builtin);
    assert_eq!(weak_rep.functions_tested, 1);
    assert!(weak_rep.total_mutants >= 4);
    assert!(
        !weak_rep.survived.is_empty(),
        "expected surviving mutants for weak max contract (e.g. const_hi=255), got {:?}",
        weak_rep
    );
    assert!(
        weak_rep.survived.iter().any(|s| s.witness.is_some()),
        "expected concrete behavioral witness on surviving mutant: {:?}",
        weak_rep.survived
    );

    let fixed_src = "\
#[total]
pub fn bigger_fixed(x: u8, y: u8) -> u8
    ensures { result >= x && result >= y && (result == x || result == y) }
{
    if x < y { y } else { x }
}
";
    let fixed_checked = check_source(fixed_src).unwrap();
    let fixed_rep = run_contract_mutations(&fixed_checked, SolverMode::Builtin);
    assert_eq!(fixed_rep.functions_tested, 1);
    assert!(
        fixed_rep.survived.is_empty(),
        "expected 0 surviving mutants for complete max contract, got {:?}",
        fixed_rep.survived
    );
    assert!(fixed_rep.killed >= 3);
}

#[test]
fn trojan_source_scanner_flags_bidi_and_zero_width_chars() {
    let src_rlo = "pub fn ok() -> i64 { 1 } // \u{202E}hidden\n";
    let src_zwsp = "pub fn ok2() -> i64 { 2 } // \u{200B}zwsp\n";
    let hits = scan_trojan_source(&[
        ("rlo.fg".into(), src_rlo.into()),
        ("zwsp.fg".into(), src_zwsp.into()),
    ]);
    assert_eq!(hits.len(), 2);
    assert_eq!(hits[0].codepoint, 0x202E);
    assert_eq!(hits[1].codepoint, 0x200B);

    let dir = tmp_dir("trojan_cli");
    let fg = dir.join("trojan.fg");
    std::fs::write(&fg, src_rlo).unwrap();
    let out = Command::new(fang_bin())
        .args(["audit", fg.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(!out.status.success(), "fang audit must fail on Trojan Source Unicode");
    let doc = parse_json(&String::from_utf8_lossy(&out.stdout)).unwrap();
    match doc.get("trojan_source") {
        Some(JsonValue::Array(arr)) => assert_eq!(arr.len(), 1),
        other => panic!("expected trojan_source array, got {:?}", other),
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn no_alloc_and_no_recursion_enforced_in_typecheck_and_audit() {
    let bad_alloc = "\
fn alloc_helper() -> i64 {
    let mut v: Vec<i64> = vec_new();
    v.push(1);
    v.len() as i64
}

#[no_alloc]
pub fn caller() -> i64 {
    alloc_helper()
}
";
    let err_alloc = check_source(bad_alloc).unwrap_err();
    assert!(
        err_alloc.iter().any(|d| d.code == "E0272"),
        "expected E0272 for transitive #[no_alloc] violation, got {:?}",
        err_alloc
    );

    let bad_rec = "\
fn ping(n: i64) -> i64 {
    if n <= 0 { 0 } else { pong(n - 1) }
}
fn pong(n: i64) -> i64 {
    if n <= 0 { 0 } else { ping(n - 1) }
}

#[no_recursion]
pub fn entry(n: i64) -> i64 {
    ping(n)
}
";
    let err_rec = check_source(bad_rec).unwrap_err();
    assert!(
        err_rec.iter().any(|d| d.code == "E0273"),
        "expected E0273 for transitive mutual #[no_recursion] violation, got {:?}",
        err_rec
    );

    let dir = tmp_dir("alloc_rec_audit");
    let fg = dir.join("prog.fg");
    std::fs::write(
        &fg,
        "\
fn alloc_helper() -> i64 {
    let mut v: Vec<i64> = vec_new();
    v.push(1);
    v.len() as i64
}
pub fn ping(n: i64) -> i64 {
    if n <= 0 { 0 } else { ping(n - 1) }
}
pub fn run(n: i64) -> i64 { alloc_helper() + ping(n) }
",
    )
    .unwrap();
    let out = Command::new(fang_bin())
        .args(["audit", fg.to_str().unwrap(), "--no-alloc", "--no-recursion", "--format", "json"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let doc = parse_json(&String::from_utf8_lossy(&out.stdout)).unwrap();
    match (doc.get("no_alloc_violations"), doc.get("no_recursion_violations")) {
        (Some(JsonValue::Array(a)), Some(JsonValue::Array(r))) => {
            assert!(!a.is_empty(), "expected no_alloc_violations");
            assert!(!r.is_empty(), "expected no_recursion_violations");
        }
        other => panic!("unexpected JSON: {:?}", other),
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn audit_baseline_suppression_and_sarif_v210_output() {
    let dir = tmp_dir("baseline_sarif");
    let fg = dir.join("mod.fg");
    let baseline = dir.join("baseline.json");
    let base_src = "\
#[total]
pub fn bigger_weak(x: u8, y: u8) -> u8
    ensures { result >= x && result >= y }
{
    if x < y { y } else { x }
}
";
    std::fs::write(&fg, base_src).unwrap();

    // 1. Write baseline -> exits 0 even with Couplet finding.
    let w_out = Command::new(fang_bin())
        .args([
            "audit",
            fg.to_str().unwrap(),
            "--uniqueness",
            "--write-baseline",
            baseline.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(w_out.status.success(), "write-baseline failed: {}", String::from_utf8_lossy(&w_out.stderr));
    assert!(baseline.exists());

    // 2. Re-run with --baseline -> known finding suppressed, exits 0.
    let b_out = Command::new(fang_bin())
        .args([
            "audit",
            fg.to_str().unwrap(),
            "--uniqueness",
            "--baseline",
            baseline.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(b_out.status.success(), "baseline run should pass:\n{}", String::from_utf8_lossy(&b_out.stdout));
    let b_doc = parse_json(&String::from_utf8_lossy(&b_out.stdout)).unwrap();
    assert!(
        matches!(b_doc.get("baseline_suppressed"), Some(JsonValue::Int(1))),
        "expected baseline_suppressed == 1, got {:?}",
        b_doc.get("baseline_suppressed")
    );

    // 3. Add a NEW finding -> fails even with baseline.
    std::fs::write(
        &fg,
        format!("{}\n#[trusted]\npub fn escape() -> i64 {{ 1 }}\n", base_src),
    )
    .unwrap();
    let s_out = Command::new(fang_bin())
        .args([
            "audit",
            fg.to_str().unwrap(),
            "--uniqueness",
            "--baseline",
            baseline.to_str().unwrap(),
            "--format",
            "sarif",
        ])
        .output()
        .unwrap();
    assert!(!s_out.status.success(), "new #[trusted] finding must fail under baseline");
    let sarif = parse_json(&String::from_utf8_lossy(&s_out.stdout)).unwrap();
    assert_eq!(sarif.get("version").and_then(|v| v.as_str()), Some("2.1.0"));
    match sarif.get("runs") {
        Some(JsonValue::Array(runs)) => {
            let run0 = &runs[0];
            let tool_name = run0
                .get("tool")
                .and_then(|t| t.get("driver"))
                .and_then(|d| d.get("name"))
                .and_then(|n| n.as_str());
            assert_eq!(tool_name, Some("Fang"));
            match run0.get("results") {
                Some(JsonValue::Array(res)) => {
                    assert!(
                        res.iter().any(|r| r.get("ruleId").and_then(|v| v.as_str()) == Some("FA001")),
                        "expected FA001 result in SARIF: {:?}",
                        res
                    );
                }
                other => panic!("expected SARIF results array, got {:?}", other),
            }
        }
        other => panic!("expected SARIF runs array, got {:?}", other),
    }

    let _ = std::fs::remove_dir_all(&dir);
}
