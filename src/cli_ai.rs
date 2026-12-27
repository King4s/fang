use std::fs;
use std::path::Path;
use std::time::Instant;

use fang::json::JsonValue;
use fang::prover::SolverMode;
use fang::{check_file, verify_program};

use crate::{load_checked, parse_format, parse_solver};

pub fn cmd_batch() -> i32 {
    if let Err(e) = fang::batch::run_batch_worker() {
        eprintln!("batch error: {}", e);
        1
    } else {
        0
    }
}

pub fn cmd_repair(args: &[String]) -> i32 {
    let mut file: Option<String> = None;
    let mut apply = false;
    let mut json_fmt = false;
    let mut solver = SolverMode::Builtin;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--apply" => apply = true,
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()).and_then(|s| parse_format(s).ok()) {
                    Some(fmt) => json_fmt = fmt,
                    None => {
                        eprintln!("error: --format expects 'text' or 'json'");
                        return 1;
                    }
                }
            }
            "--solver" => {
                i += 1;
                match args.get(i).map(|s| parse_solver(s)) {
                    Some(Ok(m)) => solver = m,
                    Some(Err(e)) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                    None => {
                        eprintln!("error: missing value for --solver");
                        return 1;
                    }
                }
            }
            s if s.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", s);
                return 1;
            }
            s => file = Some(s.to_string()),
        }
        i += 1;
    }
    let Some(path) = file else {
        eprintln!("error: missing input file\nusage: fang repair <file.fg> [--apply] [--format text|json]");
        return 1;
    };
    let src = match fs::read_to_string(&path) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: failed to read '{}': {}", path, e);
            return 1;
        }
    };
    let res = fang::repair::repair_source(&src, solver);
    if apply && res.repaired && !res.already_verified {
        if let Err(e) = fs::write(&path, &res.patched_source) {
            eprintln!("error: failed to write '{}': {}", path, e);
            return 1;
        }
    }
    if json_fmt {
        println!("{}", fang::repair::repair_result_to_json(&src, &res).to_json());
    } else if res.already_verified {
        println!("Already verified: {} ({} VCs proved)", path, res.after_proved);
    } else if res.repaired {
        println!(
            "Repaired {} ({} patch(es); {} VCs proved, 0 failed):",
            path,
            res.patches.len(),
            res.after_proved
        );
        for p in &res.patches {
            println!("  fn {}: requires {{ {} }}", p.function, p.added_requires.join(" && "));
        }
        if apply {
            println!("Applied changes to {}", path);
        }
    } else {
        eprintln!(
            "Could not fully repair {} ({} failed, {} unknown remaining)",
            path, res.after_failed, res.after_unknown
        );
    }
    if res.repaired { 0 } else { 1 }
}

pub fn cmd_cert(args: &[String]) -> i32 {
    if args.iter().any(|s| s == "--verify") {
        let mut cert_path: Option<String> = None;
        let mut reprove = false;
        let mut solver = SolverMode::Builtin;
        let mut i = 0;
        while i < args.len() {
            match args[i].as_str() {
                "--verify" => {}
                "--reprove" => reprove = true,
                "--solver" => {
                    i += 1;
                    if let Some(Ok(m)) = args.get(i).map(|s| parse_solver(s)) {
                        solver = m;
                    } else {
                        eprintln!("error: invalid value for --solver");
                        return 1;
                    }
                }
                s if s.starts_with('-') => {
                    eprintln!("error: unknown flag '{}'", s);
                    return 1;
                }
                s => cert_path = Some(s.to_string()),
            }
            i += 1;
        }
        let Some(cert_path) = cert_path else {
            eprintln!("error: missing certificate file\nusage: fang cert --verify [--reprove] [--solver builtin|z3|auto] <cert.json>");
            return 1;
        };
        let raw = match fs::read_to_string(&cert_path) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: failed to read '{}': {}", cert_path, e);
                return 1;
            }
        };
        match fang::cert::verify_certificate_with_reprove(&raw, reprove, solver) {
            Ok(res) => {
                let valid = res.get("valid").and_then(|v| v.as_bool()).unwrap_or(false);
                println!("{}", res.to_json());
                return if valid { 0 } else { 1 };
            }
            Err(e) => {
                eprintln!("error: {}", e);
                return 1;
            }
        }
    }
    let mut file: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut solver = SolverMode::Builtin;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--output" => {
                i += 1;
                out_path = args.get(i).cloned();
            }
            "--solver" => {
                i += 1;
                if let Some(Ok(m)) = args.get(i).map(|s| parse_solver(s)) {
                    solver = m;
                } else {
                    eprintln!("error: invalid value for --solver");
                    return 1;
                }
            }
            s if s.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", s);
                return 1;
            }
            s => file = Some(s.to_string()),
        }
        i += 1;
    }
    let Some(path_str) = file else {
        eprintln!("error: missing input file\nusage: fang cert <file.fg> [-o <cert.json>]");
        return 1;
    };
    let (_, files, checked) = match load_checked(Some(Path::new(&path_str)), false) {
        Ok(x) => x,
        Err(code) => return code,
    };
    let rel_entry = fang::cert::normalize_cert_path(&path_str);
    let rel_files: Vec<(String, String)> = files
        .into_iter()
        .map(|(p, content)| (fang::cert::normalize_cert_path(&p), content))
        .collect();
    let report = verify_program(&checked, solver);
    let cert = fang::cert::generate_certificate(&rel_entry, &rel_files, &checked, &report, solver);
    let json = cert.to_json();
    if let Some(out) = out_path {
        if let Err(e) = fs::write(&out, &json) {
            eprintln!("error: failed to write '{}': {}", out, e);
            return 1;
        }
        println!("Wrote proof certificate to {}", out);
    } else {
        println!("{}", json);
    }
    if report.is_ok() { 0 } else { 1 }
}

pub fn cmd_witness(args: &[String]) -> i32 {
    let mut file: Option<String> = None;
    let mut json_fmt = false;
    let mut solver = SolverMode::Builtin;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()).and_then(|s| parse_format(s).ok()) {
                    Some(fmt) => json_fmt = fmt,
                    None => {
                        eprintln!("error: --format expects 'text' or 'json'");
                        return 1;
                    }
                }
            }
            "--solver" => {
                i += 1;
                match args.get(i).map(|s| parse_solver(s)) {
                    Some(Ok(m)) => solver = m,
                    Some(Err(e)) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                    None => {
                        eprintln!("error: missing value for --solver");
                        return 1;
                    }
                }
            }
            s if s.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", s);
                return 1;
            }
            s => file = Some(s.to_string()),
        }
        i += 1;
    }
    let Some(path) = file else {
        eprintln!("error: missing input file\nusage: fang witness <file.fg> [--format text|json]");
        return 1;
    };
    let src = match fs::read_to_string(&path) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: failed to read '{}': {}", path, e);
            return 1;
        }
    };
    match fang::witness::generate_witnesses(&src, solver) {
        Ok(entries) => {
            if json_fmt {
                println!("{}", fang::witness::witnesses_to_json(&entries).to_json());
            } else if entries.is_empty() {
                println!("No refutable counterexample witnesses found for {}", path);
            } else {
                for w in &entries {
                    let status = if w.confirmed_runtime_bug { "CONFIRMED BUG" } else { "REFUTED" };
                    println!("[{}] fn {} ({}): {}", status, w.function, w.vc_kind, w.description);
                    if let Some(err) = &w.runtime_error {
                        println!("  runtime error: {}", err);
                    }
                    if let Some(test) = &w.repro_test {
                        println!("{}", test);
                    }
                }
            }
            0
        }
        Err(diags) => {
            for d in diags {
                eprintln!("{}", d.render(&path, &src));
            }
            1
        }
    }
}

pub fn cmd_bench(args: &[String]) -> i32 {
    let mut file: Option<String> = None;
    let mut json_fmt = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()).and_then(|s| parse_format(s).ok()) {
                    Some(fmt) => json_fmt = fmt,
                    None => {
                        eprintln!("error: --format expects 'text' or 'json'");
                        return 1;
                    }
                }
            }
            s if s.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", s);
                return 1;
            }
            s => file = Some(s.to_string()),
        }
        i += 1;
    }
    let target = file.unwrap_or_else(|| "examples/v1_showcase.fg".into());
    let t0 = Instant::now();
    let Ok((_files, checked)) = check_file(Path::new(&target)) else {
        eprintln!("error: failed to check '{}'", target);
        return 1;
    };
    let check_ms = t0.elapsed().as_micros() as f64 / 1000.0;

    let t1 = Instant::now();
    let vcs = fang::vcgen::generate_vcs(&checked);
    let vcgen_ms = t1.elapsed().as_micros() as f64 / 1000.0;

    let t2 = Instant::now();
    let report = verify_program(&checked, SolverMode::Builtin);
    let prove_ms = t2.elapsed().as_micros() as f64 / 1000.0;

    let cache_path = std::env::temp_dir().join(format!("fang_bench_{}.cache", std::process::id()));
    let _ = fs::remove_file(&cache_path);
    let _ = fang::cache::verify_program_cached(&checked, SolverMode::Builtin, &cache_path);
    let t3 = Instant::now();
    let (_cached_rep, cache_hits) =
        fang::cache::verify_program_cached(&checked, SolverMode::Builtin, &cache_path);
    let cache_ms = t3.elapsed().as_micros() as f64 / 1000.0;
    let _ = fs::remove_file(&cache_path);

    if json_fmt {
        let doc = JsonValue::obj(vec![
            ("file", JsonValue::Str(target)),
            ("vcs", JsonValue::Int(vcs.len() as i64)),
            ("proved", JsonValue::Int(report.proved as i64)),
            ("parse_typecheck_ms", JsonValue::Str(format!("{:.3}", check_ms))),
            ("vcgen_ms", JsonValue::Str(format!("{:.3}", vcgen_ms))),
            ("prove_ms", JsonValue::Str(format!("{:.3}", prove_ms))),
            ("cached_prove_ms", JsonValue::Str(format!("{:.3}", cache_ms))),
            ("cache_hits", JsonValue::Int(cache_hits as i64)),
        ]);
        println!("{}", doc.to_json());
    } else {
        println!("Fang benchmark: {}", target);
        println!("  VCs:             {} ({} proved)", vcs.len(), report.proved);
        println!("  parse+typecheck: {:.3} ms", check_ms);
        println!("  vcgen:           {:.3} ms", vcgen_ms);
        println!("  prove (cold):    {:.3} ms", prove_ms);
        println!("  prove (cached):  {:.3} ms ({} hits)", cache_ms, cache_hits);
    }
    0
}

pub fn cmd_eval(args: &[String]) -> i32 {
    let mut json_fmt = false;
    let mut record_path: Option<String> = None;
    let mut compare_path: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()).and_then(|s| parse_format(s).ok()) {
                    Some(fmt) => json_fmt = fmt,
                    None => {
                        eprintln!("error: --format expects 'text' or 'json'");
                        return 1;
                    }
                }
            }
            "--record" => {
                if let Some(next) = args.get(i + 1) {
                    if !next.starts_with('-') {
                        record_path = Some(next.clone());
                        i += 1;
                    } else {
                        record_path = Some("benchmarks/history.jsonl".into());
                    }
                } else {
                    record_path = Some("benchmarks/history.jsonl".into());
                }
            }
            "--compare" => {
                if let Some(next) = args.get(i + 1) {
                    if !next.starts_with('-') {
                        compare_path = Some(next.clone());
                        i += 1;
                    } else {
                        compare_path = Some("benchmarks/history.jsonl".into());
                    }
                } else {
                    compare_path = Some("benchmarks/history.jsonl".into());
                }
            }
            other => {
                eprintln!("error: unknown flag '{}'", other);
                return 1;
            }
        }
        i += 1;
    }

    let lookup_path = compare_path.as_deref().or(record_path.as_deref());
    let prev = lookup_path.and_then(|p| {
        let content = fs::read_to_string(p).ok()?;
        let last = content.lines().rev().find(|l| !l.trim().is_empty())?;
        fang::json::parse_json(last).ok()
    });

    let sc = fang::eval::run_scorecard();
    let json = fang::eval::scorecard_to_json(&sc);

    if let Some(path) = &record_path {
        let p = Path::new(path);
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                if let Err(e) = fs::create_dir_all(parent) {
                    eprintln!("error: failed to create '{}': {}", parent.display(), e);
                    return 1;
                }
            }
        }
        use std::io::Write;
        let mut f = match fs::OpenOptions::new().create(true).append(true).open(p) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("error: failed to open '{}': {}", path, e);
                return 1;
            }
        };
        if let Err(e) = writeln!(f, "{}", json.to_json()) {
            eprintln!("error: failed to write '{}': {}", path, e);
            return 1;
        }
    }

    if json_fmt {
        println!("{}", json.to_json());
    } else {
        print!("{}", fang::eval::format_scorecard_text(&sc, prev.as_ref()));
        if let Some(path) = &record_path {
            println!("Recorded baseline to {}", path);
        }
    }
    if sc.soundness_bugs == 0 { 0 } else { 1 }
}

pub fn cmd_loop(args: &[String]) -> i32 {
    use fang::loop_engine::{
        append_history, build_brief_json, format_judge_text, format_loop_summary_text,
        format_plan_text, judge_round, read_last_history, run_autonomous_loop, LoopConfig,
        RoundDecision,
    };
    use std::path::PathBuf;

    let mut cfg = LoopConfig::default();
    let mut plan_mode = false;
    let mut judge_mode = false;
    let mut record = false;
    let mut json_fmt = false;
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--plan" => plan_mode = true,
            "--judge" => judge_mode = true,
            "--record" => record = true,
            "--stop-on-perfect" => cfg.stop_on_perfect = true,
            "--git-guard" => cfg.git_guard = true,
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()).and_then(|s| parse_format(s).ok()) {
                    Some(fmt) => json_fmt = fmt,
                    None => {
                        eprintln!("error: --format expects 'text' or 'json'");
                        return 1;
                    }
                }
            }
            "--improve-cmd" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: missing value for --improve-cmd");
                    return 1;
                };
                cfg.improve_cmd = Some(v.clone());
            }
            "--test-cmd" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: missing value for --test-cmd");
                    return 1;
                };
                cfg.test_cmd = Some(v.clone());
            }
            "--max-rounds" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => cfg.max_rounds = n,
                    _ => {
                        eprintln!("error: --max-rounds expects a positive integer");
                        return 1;
                    }
                }
            }
            "--patience" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) => cfg.patience = n,
                    None => {
                        eprintln!("error: --patience expects a non-negative integer");
                        return 1;
                    }
                }
            }
            "--budget-secs" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<u64>().ok()) {
                    Some(n) => cfg.budget_secs = n,
                    None => {
                        eprintln!("error: --budget-secs expects a non-negative integer");
                        return 1;
                    }
                }
            }
            "--min-speedup" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    Some(n) if n >= 0.0 => cfg.min_speedup_pct = n,
                    _ => {
                        eprintln!("error: --min-speedup expects a non-negative number");
                        return 1;
                    }
                }
            }
            "--history" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: missing value for --history");
                    return 1;
                };
                cfg.history_path = PathBuf::from(v);
            }
            "--report" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: missing value for --report");
                    return 1;
                };
                cfg.report_path = Some(PathBuf::from(v));
            }
            other => {
                eprintln!("error: unknown flag '{}'", other);
                return 1;
            }
        }
        i += 1;
    }

    if plan_mode {
        let prev = read_last_history(&cfg.history_path);
        let sc = fang::eval::run_scorecard();
        let brief = build_brief_json(1, &sc, prev.as_ref(), 0, &cfg);
        if json_fmt {
            println!("{}", brief.to_json());
        } else {
            print!("{}", format_plan_text(&brief));
        }
        return if sc.soundness_bugs == 0 { 0 } else { 1 };
    }

    if judge_mode {
        let prev = read_last_history(&cfg.history_path);
        let sc = fang::eval::run_scorecard();
        let j = judge_round(prev.as_ref(), &sc, cfg.min_speedup_pct);
        let sc_json = fang::eval::scorecard_to_json(&sc);
        if record && j.decision == RoundDecision::Keep {
            if let Err(e) = append_history(&cfg.history_path, &sc_json) {
                eprintln!("error: {}", e);
                return 1;
            }
        }
        if json_fmt {
            let payload = JsonValue::obj(vec![
                ("decision", JsonValue::Str(j.decision.as_str().into())),
                ("improved", JsonValue::Bool(j.improved)),
                ("reason", JsonValue::Str(j.reason.clone())),
                ("recorded", JsonValue::Bool(record && j.decision == RoundDecision::Keep)),
                ("scorecard", sc_json),
            ]);
            println!("{}", payload.to_json());
        } else {
            print!("{}", format_judge_text(&j, &sc));
        }
        return if j.decision == RoundDecision::Keep { 0 } else { 1 };
    }

    match run_autonomous_loop(&cfg) {
        Ok(summary) => {
            if json_fmt {
                println!("{}", summary.to_json());
            } else {
                print!("{}", format_loop_summary_text(&summary));
            }
            0
        }
        Err(e) => {
            eprintln!("error: {}", e);
            1
        }
    }
}

pub fn cmd_audit(args: &[String]) -> i32 {
    use fang::audit_sarif::{
        audit_to_sarif, extended_audit_to_json, format_extended_audit_text, load_baseline_ids,
        run_extended_audit, save_baseline_ids, AuditFormat, AuditOptions,
    };
    let mut file: Option<std::path::PathBuf> = None;
    let mut opts = AuditOptions {
        strict: false, uniqueness: false, mutate: false, no_alloc: false, no_recursion: false,
        format: AuditFormat::Text, solver: SolverMode::Builtin, baseline: None, write_baseline: None,
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--strict" => opts.strict = true,
            "--uniqueness" => opts.uniqueness = true,
            "--mutate" => opts.mutate = true,
            "--no-alloc" => opts.no_alloc = true,
            "--no-recursion" => opts.no_recursion = true,
            "--baseline" => { i += 1; opts.baseline = args.get(i).map(std::path::PathBuf::from); }
            "--write-baseline" => { i += 1; opts.write_baseline = args.get(i).map(std::path::PathBuf::from); }
            "--format" => {
                i += 1;
                opts.format = match args.get(i).map(|s| s.as_str()) {
                    Some("text") => AuditFormat::Text,
                    Some("json") => AuditFormat::Json,
                    Some("sarif") => AuditFormat::Sarif,
                    _ => { eprintln!("error: --format expects 'text', 'json', or 'sarif'"); return 1; }
                };
            }
            "--solver" => {
                i += 1;
                match args.get(i).map(|s| parse_solver(s)) {
                    Some(Ok(m)) => opts.solver = m,
                    Some(Err(e)) => { eprintln!("error: {}", e); return 1; }
                    None => { eprintln!("error: missing value for --solver"); return 1; }
                }
            }
            s if s.starts_with('-') => { eprintln!("error: unknown flag '{}'", s); return 1; }
            s => file = Some(std::path::PathBuf::from(s)),
        }
        i += 1;
    }
    let json_mode = opts.format != AuditFormat::Text;
    let Ok((_, files, checked)) = load_checked(file.as_deref(), json_mode) else { return 1; };
    let baseline_ids = match opts.baseline.as_deref() {
        Some(p) => match load_baseline_ids(p) {
            Ok(ids) => Some(ids),
            Err(e) => { eprintln!("error: {}", e); return 1; }
        },
        None => None,
    };
    let rep = run_extended_audit(&files, &checked, &opts, baseline_ids.as_ref());
    if let Some(wp) = opts.write_baseline.as_deref() {
        if let Err(e) = save_baseline_ids(wp, &rep.all_findings) {
            eprintln!("error: {}", e);
            return 1;
        }
    }
    match opts.format {
        AuditFormat::Text => print!("{}", format_extended_audit_text(&rep)),
        AuditFormat::Json => println!("{}", extended_audit_to_json(&rep).to_json()),
        AuditFormat::Sarif => println!("{}", audit_to_sarif(&rep).to_json()),
    }
    if opts.write_baseline.is_some() || rep.is_ok() { 0 } else { 1 }
}

pub fn cmd_contract_diff(args: &[String]) -> i32 {
    let mut paths: Vec<String> = Vec::new();
    let mut fail_on_regr = false;
    let mut json_fmt = false;
    let mut solver = SolverMode::Builtin;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--fail-on-regression" => fail_on_regr = true,
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()).and_then(|s| parse_format(s).ok()) {
                    Some(fmt) => json_fmt = fmt,
                    None => { eprintln!("error: --format expects 'text' or 'json'"); return 1; }
                }
            }
            "--solver" => {
                i += 1;
                match args.get(i).map(|s| parse_solver(s)) {
                    Some(Ok(m)) => solver = m,
                    Some(Err(e)) => { eprintln!("error: {}", e); return 1; }
                    None => { eprintln!("error: missing value for --solver"); return 1; }
                }
            }
            s if s.starts_with('-') => { eprintln!("error: unknown flag '{}'", s); return 1; }
            s => paths.push(s.to_string()),
        }
        i += 1;
    }
    if paths.len() != 2 {
        eprintln!("error: expected two files\nusage: fang contract-diff <old.fg> <new.fg> [--fail-on-regression] [--format text|json]");
        return 1;
    }
    let (_, old_checked) = match check_file(Path::new(&paths[0])) {
        Ok(x) => x,
        Err((files, diags)) => {
            if json_fmt { println!("{}", fang::json::diags_to_json(&files, &diags).to_json()); }
            else { for d in diags { eprint!("{}", d.render_files(&files)); } }
            return 1;
        }
    };
    let (_, new_checked) = match check_file(Path::new(&paths[1])) {
        Ok(x) => x,
        Err((files, diags)) => {
            if json_fmt { println!("{}", fang::json::diags_to_json(&files, &diags).to_json()); }
            else { for d in diags { eprint!("{}", d.render_files(&files)); } }
            return 1;
        }
    };
    let rep = fang::audit::diff_contracts(&old_checked, &new_checked, solver);
    if json_fmt {
        println!("{}", rep.to_json().to_json());
    } else {
        print!("{}", fang::audit::format_contract_diff_text(&rep));
    }
    if fail_on_regr && rep.has_regressions() { 1 } else { 0 }
}
