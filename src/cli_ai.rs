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
    if args.first().map(|s| s.as_str()) == Some("--verify") {
        let Some(cert_path) = args.get(1) else {
            eprintln!("error: missing certificate file\nusage: fang cert --verify <cert.json>");
            return 1;
        };
        let raw = match fs::read_to_string(cert_path) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: failed to read '{}': {}", cert_path, e);
                return 1;
            }
        };
        match fang::cert::verify_certificate(&raw) {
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
    let report = verify_program(&checked, solver);
    let cert = fang::cert::generate_certificate(&path_str, &files, &checked, &report, solver);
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
