use std::fs;
use std::path::PathBuf;
use std::process::Command;

use fang::json::parse_json;
use fang::prover::SolverMode;
use fang::rattle_conv::{convert_rt_to_fg, emit_antt_from_fg, run_antt_check};
use fang::rattle_rt::{audit_rattle_path, audit_to_sarif, parse_antt_source, parse_rt_source};
use fang::{check_source, verify_program};

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("fang_rattle_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn rattle_parses_and_audits_authentic_rt_and_antt_project() {
    let dir = temp_dir("authentic");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("specs")).unwrap();
    fs::create_dir_all(dir.join("proofs")).unwrap();

    fs::write(
        dir.join("src/lib.rt"),
        "// Copyright 2026 Anthropic PBC\n\
         ghost { from Rattle.demo.specs use limit };\n\n\
         #[never_panics]\n\
         pub fn clamp(x: i32, lo: i32, hi: i32) -> i32\n\
             requires has_order { lo ≤ hi }\n\
             ensures bounds { lo ≤ result ∧ result ≤ hi }\n\
         {\n\
             if x < lo { lo } else if x > hi { hi } else { x }\n\
         }\n\n\
         pub fn helper_unspec(x: i32) -> i32 {\n\
             x\n\
         }\n",
    )
    .unwrap();

    fs::write(
        dir.join("specs/Lib.antt"),
        "-- Spec module modeled on Anthropic rounding/specs/Lib.antt\n\
         from Prim.Native.Nat use ℕ\n\
         from std.Path use ◌≡◌\n\n\
         abbrev pub limit : ℕ = 100\n\
         infix 5 ◌≤?◌\n\
         ◌≤?◌ : ℕ → ℕ → Bool\n",
    )
    .unwrap();

    fs::write(
        dir.join("proofs/Lib.antt"),
        "mod proofs where\n\
         from Rattle.demo.specs use limit\n\
         clamp-ok : (x : ℕ) → x ≡ x\n\
         clamp-ok x = refl\n",
    )
    .unwrap();

    let non_strict = audit_rattle_path(&dir, false).expect("audit succeeds");
    assert_eq!(non_strict.rt_files.len(), 1);
    assert_eq!(non_strict.antt_files.len(), 2);
    assert!(non_strict.is_ok(), "non-strict should warn on RT005, not error");
    assert!(non_strict.findings.iter().any(|f| f.rule_id == "RT005" && f.severity == "warning"));
    assert!(
        non_strict.antt_files.iter().all(|a| a.holes.is_empty()),
        "operator `≤?` must NOT be misclassified as a proof hole"
    );

    let strict = audit_rattle_path(&dir, true).expect("strict audit succeeds");
    assert!(!strict.is_ok());
    assert!(strict.findings.iter().any(|f| f.rule_id == "RT005" && f.severity == "error"));

    let sarif = audit_to_sarif(&strict);
    assert_eq!(sarif.get("version").and_then(|v| v.as_str()), Some("2.1.0"));

    // CLI inspect & SARIF check
    let exe = env!("CARGO_BIN_EXE_fang");
    let insp = Command::new(exe)
        .args(["rattle", "inspect", dir.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(insp.status.success(), "stderr: {}", String::from_utf8_lossy(&insp.stderr));
    let j = parse_json(&String::from_utf8_lossy(&insp.stdout)).unwrap();
    assert_eq!(j.get("ok").and_then(|v| v.as_bool()), Some(true));

    let sarif_out = Command::new(exe)
        .args(["rattle", "audit", dir.to_str().unwrap(), "--strict", "--format", "sarif"])
        .output()
        .unwrap();
    assert!(!sarif_out.status.success());
    let sj = parse_json(&String::from_utf8_lossy(&sarif_out.stdout)).unwrap();
    assert_eq!(sj.get("version").and_then(|v| v.as_str()), Some("2.1.0"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rattle_audit_catches_axioms_holes_trojan_and_escape_hatches() {
    let dir = temp_dir("hazards");
    fs::write(
        dir.join("bad.rt"),
        "// hidden bidi \u{202E} override\n\
         #[trusted]\n\
         pub fn sneaky(x: i32) -> i32\n\
         {\n\
             unsafe { x }\n\
             assume { x > 0 };\n\
             todo!()\n\
         }\n",
    )
    .unwrap();

    fs::write(
        dir.join("bad.core.antt"),
        "-- axiom and holes\n\
         data ℕ : Type 0 where\n\
           zero : ℕ\n\
           suc : ℕ → ℕ\n\
         axiom f : ℕ → ℕ\n\
         infix 5 ◌≤?◌\n\
         proof_a : ℕ\n\
         proof_a = ?\n\
         proof_b : ℕ\n\
         proof_b = {! fill me !}\n\
         proof_c : ℕ\n\
         proof_c = ?named_hole\n",
    )
    .unwrap();

    let rep = audit_rattle_path(&dir, true).expect("audit succeeds");
    assert!(!rep.is_ok());
    let has = |rule: &str| rep.findings.iter().any(|f| f.rule_id == rule);
    assert!(has("RT001"), "missing RT001 Trojan Source: {:?}", rep.findings);
    assert!(has("RT002"), "missing RT002 trusted/unsafe/assume: {:?}", rep.findings);
    assert!(has("RT003"), "missing RT003 axiom: {:?}", rep.findings);
    assert!(has("RT004"), "missing RT004 proof hole: {:?}", rep.findings);
    assert!(has("RT005"), "missing RT005 missing ensures: {:?}", rep.findings);
    assert!(has("RT006"), "missing RT006 todo!(): {:?}", rep.findings);

    let antt = &rep.antt_files[0];
    assert!(antt.is_core);
    assert_eq!(antt.axioms.len(), 1);
    assert_eq!(antt.holes.len(), 3, "expected exactly 3 holes (?, {{! !}}, ?named_hole), got {:?}", antt.holes);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rattle_convert_rt_to_fg_verifies_with_fang_smt() {
    let dir = temp_dir("convert_ok");
    let rt_path = dir.join("math.rt");
    fs::write(
        &rt_path,
        "#[never_panics]\n\
         pub fn midpoint(a: u32, b: u32) -> u32\n\
             requires ordered { a ≤ b }\n\
             ensures in_range { result ≥ a ∧ result ≤ b }\n\
         {\n\
             a + (b - a) / 2\n\
         }\n\n\
         #[never_panics]\n\
         pub fn first_or_zero(buf: &[u8]) -> u8\n\
             ensures bounded { result ≤ 255 }\n\
         {\n\
             if buf.len() == 0 { 0 } else { buf[0] }\n\
         }\n",
    )
    .unwrap();

    let src = fs::read_to_string(&rt_path).unwrap();
    let parsed = parse_rt_source("math.rt", &src);
    let conv = convert_rt_to_fg(&parsed, &[]);
    assert_eq!(conv.converted_fns, vec!["midpoint", "first_or_zero"]);
    assert!(conv.partial_fns.is_empty(), "warnings: {:?}", conv.warnings);

    let checked = check_source(&conv.fang_source)
        .unwrap_or_else(|e| panic!("converted .fg failed typecheck:\n{}\nerrs: {:?}", conv.fang_source, e));
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "converted .fg failed SMT: {:?}", vrep.failures);

    // CLI convert --verify --format json
    let exe = env!("CARGO_BIN_EXE_fang");
    let out_fg = dir.join("math.fg");
    let cmd = Command::new(exe)
        .args(["rattle", "convert", rt_path.to_str().unwrap(), "-o", out_fg.to_str().unwrap(), "--verify", "--format", "json"])
        .output()
        .unwrap();
    assert!(cmd.status.success(), "stdout: {}\nstderr: {}", String::from_utf8_lossy(&cmd.stdout), String::from_utf8_lossy(&cmd.stderr));
    let j = parse_json(&String::from_utf8_lossy(&cmd.stdout)).unwrap();
    assert_eq!(j.get("ok").and_then(|v| v.as_bool()), Some(true));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rattle_convert_reports_unsupported_higher_order_constructs_honestly() {
    let chunks_excerpt = "\
        pub fn each_chunk<T, F>(items: &mut [T], size: usize, work: &F)\n\
        where\n\
            T: Send,\n\
            F: Fn(usize, &mut [T]) + Sync,\n\
            requires has_size { 0 < size }\n\
            requires is_ready { specs.AllReady (F-Fn.pre work.now) 0 size items.old }\n\
            ensures { specs.AllDone (λ it. F-Fn.post work.now it tt) 0 size items }\n\
            panics_only_if { (call : _) × (it : _) × F-Fn.call-allows call work it panic }\n\
        {\n\
            thread::join(move || { }, move || { });\n\
        }\n";
    let parsed = parse_rt_source("chunks/src/lib.rt", chunks_excerpt);
    assert_eq!(parsed.functions.len(), 1);
    assert_eq!(parsed.functions[0].contracts.len(), 4);

    let conv = convert_rt_to_fg(&parsed, &[]);
    assert!(conv.converted_fns.is_empty());
    assert_eq!(conv.partial_fns, vec!["each_chunk"]);
    assert!(!conv.warnings.is_empty());
    assert!(conv.fang_source.contains("PARTIAL PORT"));
    assert!(conv.fang_source.contains("panics_only_if"));
}

#[test]
fn rattle_emit_antt_roundtrips_and_check_antt_invokes_binary() {
    let dir = temp_dir("antt_emit");
    let fg = "#[total]\n\
              pub fn clamp(x: i32, lo: i32, hi: i32) -> i32\n\
                  requires { lo <= hi }\n\
                  ensures { result >= lo && result <= hi }\n\
              {\n\
                  if x < lo { lo } else if x > hi { hi } else { x }\n\
              }\n";
    let antt_src = emit_antt_from_fg(fg, "ClampSpecs").expect("emit_antt succeeds");
    assert!(antt_src.contains("abbrev pub clamp_requires"));
    assert!(antt_src.contains("abbrev pub clamp_ensures"));
    assert!(antt_src.contains("(result ≥ lo)"));
    assert!(antt_src.contains("(result ≤ hi)"));
    assert!(!antt_src.contains("true ≥") && !antt_src.contains("true ≤"));

    let antt_file = dir.join("ClampSpecs.antt");
    fs::write(&antt_file, &antt_src).unwrap();
    let parsed = parse_antt_source("ClampSpecs.antt", &antt_src);
    assert!(parsed.axioms.is_empty());
    assert!(parsed.holes.is_empty());
    assert!(parsed.decls.len() >= 2);

    // Graceful missing-binary check
    let missing = run_antt_check(&antt_file, Some("fang_nonexistent_antt_bin_xyz"));
    assert!(!missing.antt_installed);
    assert!(missing.ok, "clean static AnTT spec should pass static audit");

    // Mock `antt` binary check (testing accepted, accepted:with-axioms, and rejected)
    #[cfg(windows)]
    let mock_bin = {
        let p = dir.join("mock_antt.cmd");
        fs::write(
            &p,
            "@echo off\r\n\
             if \"%1\"==\"--version\" (echo antt 0.1-mock & exit /b 0)\r\n\
             findstr /C:\"FORCE_AXIOM\" \"%3\" >nul && (echo accepted:with-axioms & exit /b 0)\r\n\
             findstr /C:\"FORCE_REJECT\" \"%3\" >nul && (echo rejected & exit /b 1)\r\n\
             echo accepted\r\n\
             exit /b 0\r\n",
        )
        .unwrap();
        p
    };
    #[cfg(unix)]
    let mock_bin = {
        use std::os::unix::fs::PermissionsExt;
        let p = dir.join("mock_antt.sh");
        fs::write(
            &p,
            "#!/bin/sh\n\
             if [ \"$1\" = \"--version\" ]; then echo \"antt 0.1-mock\"; exit 0; fi\n\
             if grep -q \"FORCE_AXIOM\" \"$3\"; then echo \"accepted:with-axioms\"; exit 0; fi\n\
             if grep -q \"FORCE_REJECT\" \"$3\"; then echo \"rejected\"; exit 1; fi\n\
             echo \"accepted\"\n\
             exit 0\n",
        )
        .unwrap();
        let mut perms = fs::metadata(&p).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&p, perms).unwrap();
        p
    };

    let ok_rep = run_antt_check(&antt_file, Some(mock_bin.to_str().unwrap()));
    assert!(ok_rep.antt_installed);
    assert!(ok_rep.ok);
    assert_eq!(ok_rep.files[0].status, "accepted");

    let ax_file = dir.join("Ax.antt");
    fs::write(&ax_file, "-- FORCE_AXIOM\n").unwrap();
    let ax_rep = run_antt_check(&ax_file, Some(mock_bin.to_str().unwrap()));
    assert!(!ax_rep.ok);
    assert_eq!(ax_rep.files[0].status, "accepted:with-axioms");

    let rej_file = dir.join("Rej.antt");
    fs::write(&rej_file, "-- FORCE_REJECT\n").unwrap();
    let rej_rep = run_antt_check(&rej_file, Some(mock_bin.to_str().unwrap()));
    assert!(!rej_rep.ok);
    assert_eq!(rej_rep.files[0].status, "rejected");

    let _ = fs::remove_dir_all(&dir);
}
