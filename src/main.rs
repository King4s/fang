mod cli_ai;
mod cli_cmd;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

use fang::ast::{CheckedProgram, Diagnostic};
use fang::backend::{
    build_test_runner, default_output_path, Backend, CodegenOptions, RustNativeBackend, TargetSpec,
};
use fang::json::{diags_to_json, fix_hint, report_to_json, JsonValue};
use fang::loader::resolve_entry;
use fang::prover::{ProofOutcome, SolverMode};
use fang::{check_file, emit_all_smtlib2, verify_program, FnStatus, VerificationReport};

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        cli_cmd::print_help();
        process::exit(0);
    }

    // Run compiler passes on a dedicated 16 MB stack thread so deep `if/else if` chains
    // never trip Windows' 1 MB default main-thread stack in debug builds.
    let exit_code = std::thread::Builder::new()
        .name("fang-main".into())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || run_cli(&args))
        .expect("failed to spawn fang worker thread")
        .join()
        .unwrap_or(1);
    process::exit(exit_code);
}

fn run_cli(args: &[String]) -> i32 {
    fang::update::cleanup_stale_old_binary();
    if args.len() >= 2 && matches!(args[1].as_str(), "--help" | "-h") {
        if cli_cmd::print_subcommand_help(&args[0]) {
            return 0;
        }
    }
    match args[0].as_str() {
        "check" => cmd_check(&args[1..]),
        "repair" => cli_ai::cmd_repair(&args[1..]),
        "witness" => cli_ai::cmd_witness(&args[1..]),
        "bench" => cli_ai::cmd_bench(&args[1..]),
        "eval" => cli_ai::cmd_eval(&args[1..]),
        "loop" => cli_ai::cmd_loop(&args[1..]),
        "cert" => cli_ai::cmd_cert(&args[1..]),
        "audit" => cli_ai::cmd_audit(&args[1..]),
        "contract-diff" => cli_ai::cmd_contract_diff(&args[1..]),
        "batch" => cli_ai::cmd_batch(),
        "test" => cmd_test(&args[1..]),
        "explain" => cli_cmd::cmd_explain(&args[1..]),
        "build" => cmd_build(&args[1..]),
        "run" => cmd_run(&args[1..]),
        "lsp" => cli_cmd::cmd_lsp(),
        "mcp" => cli_cmd::cmd_mcp(),
        "bindgen" => cli_cmd::cmd_bindgen(&args[1..]),
        "update" => cli_cmd::cmd_update(&args[1..]),
        "doctor" => cli_cmd::cmd_doctor(),
        "agent-setup" => cli_cmd::cmd_agent_setup(&args[1..]),
        "init" => cli_cmd::cmd_init(&args[1..]),
        "targets" => cli_cmd::cmd_targets(),
        "--help" | "-h" | "help" => {
            cli_cmd::print_help();
            0
        }
        "--version" | "-V" => {
            println!("fang {}", VERSION);
            0
        }
        other => {
            eprintln!("error: unknown command '{}'\n", other);
            cli_cmd::print_help();
            1
        }
    }
}

pub(crate) fn parse_solver(s: &str) -> Result<SolverMode, String> {
    match s {
        "builtin" => Ok(SolverMode::Builtin),
        "z3" => Ok(SolverMode::Z3),
        "auto" => Ok(SolverMode::Auto),
        other => Err(format!(
            "unknown solver '{}'; expected builtin, z3, or auto",
            other
        )),
    }
}

pub(crate) fn parse_format(s: &str) -> Result<bool, String> {
    match s {
        "text" => Ok(false),
        "json" => Ok(true),
        other => Err(format!("unknown format '{}'; expected text or json", other)),
    }
}

pub(crate) fn load_checked(
    file: Option<&Path>,
    json_mode: bool,
) -> Result<(PathBuf, Vec<(String, String)>, CheckedProgram), i32> {
    let path = match resolve_entry(file) {
        Ok(p) => p,
        Err(e) => {
            if json_mode {
                println!(
                    "{}",
                    JsonValue::obj(vec![
                        ("ok", JsonValue::Bool(false)),
                        ("error", JsonValue::Str(e)),
                    ])
                    .to_json()
                );
            } else {
                eprintln!("error: {}", e);
            }
            return Err(1);
        }
    };
    match check_file(&path) {
        Ok((files, checked)) => Ok((path, files, checked)),
        Err((files, diags)) => {
            if json_mode {
                println!("{}", diags_to_json(&files, &diags).to_json());
            } else {
                for d in diags {
                    eprint!("{}", d.render_files(&files));
                }
            }
            Err(1)
        }
    }
}

fn print_report(files: &[(String, String)], report: &VerificationReport, verbose: bool) {
    for w in &report.warnings {
        eprint!("{}", w.render_files(files));
    }
    for f in &report.functions {
        let tag = match f.status {
            FnStatus::Verified => "PASS",
            FnStatus::Failed => "FAIL",
            FnStatus::Trusted => "TRUSTED",
            FnStatus::Unproved => "UNPROVED",
        };
        let extra = if !f.axiom_deps.is_empty() {
            format!(" (axioms: {})", f.axiom_deps.join(", "))
        } else {
            String::new()
        };
        if verbose
            || f.status != FnStatus::Verified
            || !extra.is_empty()
            || report.functions.len() <= 12
        {
            println!(
                "  [{:<8}] {:<24} {} proved, {} failed, {} unknown{}",
                tag, f.name, f.proved, f.failed, f.unknown, extra
            );
        }
    }

    for failure in &report.failures {
        let msg = match &failure.outcome {
            ProofOutcome::Refuted { counterexample } => {
                if counterexample.is_empty() {
                    format!(
                        "proof failed [{}]: {}",
                        failure.vc.kind, failure.vc.description
                    )
                } else {
                    let ce: Vec<String> = counterexample
                        .iter()
                        .map(|(k, v)| format!("{} = {}", fang::vcgen_float::pretty_f64_text(k), v))
                        .collect();
                    format!(
                        "proof failed [{}]: {} (counterexample: {})",
                        failure.vc.kind,
                        failure.vc.description,
                        ce.join(", ")
                    )
                }
            }
            ProofOutcome::Unknown { reason } => format!(
                "proof inconclusive [{}]: {} ({})",
                failure.vc.kind, failure.vc.description, reason
            ),
            ProofOutcome::Proved => unreachable!(),
        };
        let diag = Diagnostic::error("E0300", msg, failure.vc.span)
            .with_note(format!(
                "in function '{}': goal is {}",
                failure.vc.function,
                fang::vcgen_float::pretty_f64_text(&failure.vc.goal.to_string())
            ))
            .with_note(format!("hint: {}", fix_hint(&failure.vc)));
        eprint!("{}", diag.render_files(files));
    }

    println!(
        "\nVerification summary: {}/{} VCs proved ({} failed, {} unknown) in {} ms",
        report.proved, report.total_vcs, report.failed, report.unknown, report.elapsed_ms
    );
}

fn cmd_check(args: &[String]) -> i32 {
    let mut file: Option<PathBuf> = None;
    let mut solver = SolverMode::Builtin;
    let mut emit_smt = false;
    let mut verbose = false;
    let mut json_mode = false;
    let mut use_cache = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--solver" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --solver requires a value");
                    return 1;
                };
                match parse_solver(val) {
                    Ok(m) => solver = m,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                }
            }
            "--format" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --format requires text or json");
                    return 1;
                };
                match parse_format(val) {
                    Ok(j) => json_mode = j,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                }
            }
            "--cache" => use_cache = true,
            "--emit-smt" => emit_smt = true,
            "--verbose" | "-v" => verbose = true,
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
                return 1;
            }
            path => file = Some(PathBuf::from(path)),
        }
        i += 1;
    }

    let Ok((_, files, checked)) = load_checked(file.as_deref(), json_mode) else {
        return 1;
    };
    if emit_smt && !json_mode {
        print!("{}", emit_all_smtlib2(&checked));
    }
    let (report, hits) = if use_cache {
        fang::cache::verify_program_cached(&checked, solver, Path::new(".fang-cache/verify.cache"))
    } else {
        (verify_program(&checked, solver), 0)
    };
    if json_mode {
        println!("{}", report_to_json(&files, &report).to_json());
    } else {
        print_report(&files, &report, verbose);
        if use_cache && hits > 0 {
            println!("Cache hits: {} unchanged function(s) reused", hits);
        }
    }
    if report.is_ok() { 0 } else { 1 }
}

fn cmd_test(args: &[String]) -> i32 {
    let mut file: Option<PathBuf> = None;
    let mut solver = SolverMode::Builtin;
    let mut interp_mode = false;
    let mut json_mode = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--interp" => interp_mode = true,
            "--solver" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --solver requires a value");
                    return 1;
                };
                match parse_solver(val) {
                    Ok(m) => solver = m,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                }
            }
            "--format" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --format requires text or json");
                    return 1;
                };
                match parse_format(val) {
                    Ok(j) => json_mode = j,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                }
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
                return 1;
            }
            path => file = Some(PathBuf::from(path)),
        }
        i += 1;
    }

    let Ok((_, files, checked)) = load_checked(file.as_deref(), json_mode) else {
        return 1;
    };
    let report = verify_program(&checked, solver);
    if !report.is_ok() {
        if json_mode {
            println!("{}", report_to_json(&files, &report).to_json());
        } else {
            print_report(&files, &report, false);
        }
        return 1;
    }

    let test_results: Vec<(String, Result<(), String>)> = if interp_mode {
        fang::interp::run_tests(&checked)
    } else {
        let target = TargetSpec::Native;
        let ext = target.default_extension();
        let exe_name = if ext.is_empty() {
            format!("fang_test_{}", std::process::id())
        } else {
            format!("fang_test_{}.{}", std::process::id(), ext)
        };
        let exe_path = std::env::temp_dir().join(exe_name);
        let opts = CodegenOptions {
            target,
            release: false,
            verified: true,
            emit_rs: None,
            output_path: exe_path,
        };
        let art = match build_test_runner(&checked, &opts) {
            Ok(a) => a,
            Err(e) => {
                if json_mode {
                    println!(
                        "{}",
                        JsonValue::obj(vec![
                            ("ok", JsonValue::Bool(false)),
                            ("error", JsonValue::Str(e)),
                        ])
                        .to_json()
                    );
                } else {
                    eprintln!("error: {}", e);
                }
                return 1;
            }
        };
        let output = Command::new(&art.output_path).output();
        let _ = fs::remove_file(&art.output_path);
        match output {
            Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout)
                .lines()
                .filter_map(|l| l.strip_prefix("TEST_PASS:"))
                .map(|name| (name.to_string(), Ok(())))
                .collect(),
            Ok(o) => vec![(
                "test_runner".into(),
                Err(String::from_utf8_lossy(&o.stderr).to_string()),
            )],
            Err(e) => vec![("test_runner".into(), Err(e.to_string()))],
        }
    };

    let prop_results = fang::proptest::run_prop_tests(&checked);
    let all_ok = test_results.iter().all(|(_, r)| r.is_ok()) && prop_results.iter().all(|p| p.passed);
    if json_mode {
        let mut tests_json: Vec<JsonValue> = test_results
            .into_iter()
            .map(|(n, r)| match r {
                Ok(()) => JsonValue::obj(vec![
                    ("name", JsonValue::Str(n)),
                    ("status", JsonValue::Str("passed".into())),
                ]),
                Err(e) => JsonValue::obj(vec![
                    ("name", JsonValue::Str(n)),
                    ("status", JsonValue::Str("failed".into())),
                    ("error", JsonValue::Str(e)),
                ]),
            })
            .collect();
        for p in prop_results {
            tests_json.push(p.to_json());
        }
        println!(
            "{}",
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(all_ok)),
                ("verification", report_to_json(&files, &report)),
                ("tests", JsonValue::Array(tests_json)),
            ])
            .to_json()
        );
    } else {
        print_report(&files, &report, false);
        println!("\nRunning {} #[test] function(s):", test_results.len());
        for (name, res) in &test_results {
            match res {
                Ok(()) => println!("  [PASS    ] {}", name),
                Err(e) => println!("  [FAIL    ] {}: {}", name, e),
            }
        }
        if !prop_results.is_empty() {
            println!("Running {} #[prop_test] function(s):", prop_results.len());
            for p in &prop_results {
                let tag = if p.passed { "PASS    " } else { "FAIL    " };
                println!("  [{}] {}", tag, p.format_summary());
            }
        }
    }
    if all_ok { 0 } else { 1 }
}

fn cmd_build(args: &[String]) -> i32 {
    let mut file: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut target = TargetSpec::Native;
    let mut release = false;
    let mut unproved = false;
    let mut safe_rust = false;
    let mut hybrid = false;
    let mut emit_rs = false;
    let mut emit_c = false;
    let mut use_c_backend = false;
    let mut use_wasm_backend = false;
    let mut emit_smt = false;
    let mut solver = SolverMode::Builtin;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--output" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: -o requires a path");
                    return 1;
                };
                output = Some(PathBuf::from(val));
            }
            "--target" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --target requires a target triple");
                    return 1;
                };
                target = TargetSpec::from_str(val);
            }
            "--backend" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()) {
                    Some("c") | Some("c11") => { use_c_backend = true; use_wasm_backend = false; }
                    Some("wasm") | Some("wasm-direct") => { use_wasm_backend = true; use_c_backend = false; }
                    Some("rust") => { use_c_backend = false; use_wasm_backend = false; }
                    _ => {
                        eprintln!("error: --backend expects 'rust', 'c', or 'wasm'");
                        return 1;
                    }
                }
            }
            "--solver" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --solver requires a value");
                    return 1;
                };
                match parse_solver(val) {
                    Ok(m) => solver = m,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                }
            }
            "--release" => release = true,
            "--unproved" => unproved = true,
            "--safe" => safe_rust = true,
            "--hybrid" => hybrid = true,
            "--emit-rs" => emit_rs = true,
            "--emit-c" => emit_c = true,
            "--emit-smt" => emit_smt = true,
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
                return 1;
            }
            path => file = Some(PathBuf::from(path)),
        }
        i += 1;
    }

    let Ok((path, files, checked)) = load_checked(file.as_deref(), false) else {
        return 1;
    };

    if emit_smt {
        let smt_path = path.with_extension("smt2");
        if let Err(e) = fs::write(&smt_path, emit_all_smtlib2(&checked)) {
            eprintln!("error: failed to write {}: {}", smt_path.display(), e);
            return 1;
        }
        println!("Wrote SMT-LIB2 queries to {}", smt_path.display());
    }

    let mut hybrid_spans = std::collections::HashSet::new();
    if !unproved {
        let ptr_bits = if use_wasm_backend || matches!(target, TargetSpec::Wasm32) {
            32
        } else {
            64
        };
        let report = fang::verify_program_with_ptr_bits(&checked, solver, ptr_bits);
        print_report(&files, &report, false);
        if !report.is_ok() {
            if hybrid {
                match fang::collect_hybrid_unproved_spans(&report) {
                    Ok(spans) => {
                        println!(
                            "Hybrid mode: {}/{} VCs proved; {} Unknown check(s) retained at runtime",
                            report.proved, report.total_vcs, spans.len()
                        );
                        hybrid_spans = spans;
                    }
                    Err(refuted) => {
                        eprintln!(
                            "error: build aborted because {} VC(s) were refuted (hybrid mode only falls back on Unknown)",
                            refuted.len()
                        );
                        return 1;
                    }
                }
            } else {
                eprintln!("error: build aborted because verification failed (pass --hybrid or --unproved to bypass)");
                return 1;
            }
        }
    } else {
        println!("Warning: building with --unproved (proof checks skipped, runtime checks retained)");
    }

    let out_path = output.unwrap_or_else(|| {
        if use_wasm_backend {
            path.with_extension("wasm")
        } else {
            default_output_path(&path, &target)
        }
    });
    if emit_c {
        let c_path = out_path.with_extension("c");
        let c_src = match fang::backend_c::CBackend::try_emit_source_hybrid(
            &checked,
            false,
            unproved,
            hybrid_spans.clone(),
        ) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: {}", e);
                return 1;
            }
        };
        if let Err(e) = fs::write(&c_path, c_src) {
            eprintln!("error: failed to write {}: {}", c_path.display(), e);
            return 1;
        }
        println!("Wrote C11 source to {}", c_path.display());
        if use_c_backend && !output_requested(args) {
            return 0;
        }
    }

    let rs_path = if emit_rs {
        Some(out_path.with_extension("generated.rs"))
    } else {
        None
    };

    let opts = CodegenOptions {
        target,
        release,
        verified: !unproved && !safe_rust,
        emit_rs: rs_path,
        output_path: out_path,
    };
    let res = if use_wasm_backend {
        fang::backend_wasm::WasmDirectBackend.build(&checked, &opts)
    } else if use_c_backend {
        fang::backend_c::CBackend.build_hybrid(&checked, &opts, hybrid_spans)
    } else {
        RustNativeBackend.build_hybrid(&checked, &opts, &hybrid_spans)
    };
    match res {
        Ok(art) => {
            println!("Built {}", art.output_path.display());
            if let Some(rp) = art.rust_path {
                println!("Wrote generated source to {}", rp.display());
            }
            0
        }
        Err(e) => {
            eprintln!("error: {}", e);
            1
        }
    }
}

fn output_requested(args: &[String]) -> bool {
    args.iter().any(|a| a == "-o" || a == "--output")
}

fn cmd_run(args: &[String]) -> i32 {
    let mut file: Option<PathBuf> = None;
    let mut interp = false;
    let mut release = false;
    let mut unproved = false;
    let mut safe_rust = false;
    let mut hybrid = false;
    let mut solver = SolverMode::Builtin;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--interp" => interp = true,
            "--release" => release = true,
            "--unproved" => unproved = true,
            "--safe" => safe_rust = true,
            "--hybrid" => hybrid = true,
            "--solver" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("error: --solver requires a value");
                    return 1;
                };
                match parse_solver(val) {
                    Ok(m) => solver = m,
                    Err(e) => {
                        eprintln!("error: {}", e);
                        return 1;
                    }
                }
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
                return 1;
            }
            path => file = Some(PathBuf::from(path)),
        }
        i += 1;
    }

    let Ok((_, files, checked)) = load_checked(file.as_deref(), false) else {
        return 1;
    };

    let mut hybrid_spans = std::collections::HashSet::new();
    if !unproved {
        let report = verify_program(&checked, solver);
        if !report.is_ok() {
            if hybrid {
                match fang::collect_hybrid_unproved_spans(&report) {
                    Ok(spans) => hybrid_spans = spans,
                    Err(_) => {
                        print_report(&files, &report, false);
                        return 1;
                    }
                }
            } else {
                print_report(&files, &report, false);
                return 1;
            }
        }
    }

    if interp {
        match fang::interp::run_main(&checked) {
            Ok(lines) => {
                for l in lines {
                    println!("{}", l);
                }
                0
            }
            Err(e) => {
                eprintln!("runtime error: {}", e);
                1
            }
        }
    } else {
        let target = TargetSpec::Native;
        let ext = target.default_extension();
        let exe_name = if ext.is_empty() {
            format!("fang_run_{}", std::process::id())
        } else {
            format!("fang_run_{}.{}", std::process::id(), ext)
        };
        let exe_path = std::env::temp_dir().join(exe_name);
        let opts = CodegenOptions {
            target,
            release,
            verified: !unproved && !safe_rust,
            emit_rs: None,
            output_path: exe_path,
        };
        let art = match RustNativeBackend.build_hybrid(&checked, &opts, &hybrid_spans) {
            Ok(a) => a,
            Err(e) => {
                eprintln!("error: {}", e);
                return 1;
            }
        };
        let status = Command::new(&art.output_path).status();
        let _ = fs::remove_file(&art.output_path);
        match status {
            Ok(s) => s.code().unwrap_or(1),
            Err(e) => {
                eprintln!("error: failed to execute binary: {}", e);
                1
            }
        }
    }
}
