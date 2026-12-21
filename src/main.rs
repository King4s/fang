use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

use fang::ast::Diagnostic;
use fang::backend::{
    default_output_path, detect_installed_targets, Backend, CodegenOptions, RustNativeBackend,
    TargetSpec,
};
use fang::prover::{ProofOutcome, SolverMode};
use fang::{check_source, emit_all_smtlib2, verify_program, FnStatus, VerificationReport};

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        print_help();
        process::exit(0);
    }

    let exit_code = match args[0].as_str() {
        "check" => cmd_check(&args[1..]),
        "build" => cmd_build(&args[1..]),
        "run" => cmd_run(&args[1..]),
        "init" => cmd_init(&args[1..]),
        "targets" => cmd_targets(),
        "--help" | "-h" | "help" => {
            print_help();
            0
        }
        "--version" | "-V" => {
            println!("fang {}", VERSION);
            0
        }
        other => {
            eprintln!("error: unknown command '{}'\n", other);
            print_help();
            1
        }
    };
    process::exit(exit_code);
}

fn print_help() {
    println!(
        "fang {} — Windows-first verified systems language (inspired by Rattle)

USAGE:
    fang check <file.fg> [--solver builtin|z3|auto] [--emit-smt] [--verbose]
    fang build <file.fg> [-o <out>] [--release] [--target <triple>] [--unproved]
               [--emit-rs] [--emit-smt] [--solver builtin|z3|auto]
    fang run   <file.fg> [--interp] [--release] [--unproved] [--solver builtin|z3|auto]
    fang init  <dir>
    fang targets
    fang --version
    fang --help",
        VERSION
    );
}

fn parse_solver(s: &str) -> Result<SolverMode, String> {
    match s {
        "builtin" => Ok(SolverMode::Builtin),
        "z3" => Ok(SolverMode::Z3),
        "auto" => Ok(SolverMode::Auto),
        other => Err(format!("unknown solver '{}'; expected builtin, z3, or auto", other)),
    }
}

fn load_and_check(path: &Path) -> Result<(String, fang::ast::CheckedProgram), i32> {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to read '{}': {}", path.display(), e);
            return Err(1);
        }
    };
    let name = path.display().to_string();
    match check_source(&source) {
        Ok(checked) => Ok((source, checked)),
        Err(diags) => {
            for d in diags {
                eprint!("{}", d.render(&name, &source));
            }
            Err(1)
        }
    }
}

fn print_report(filename: &str, source: &str, report: &VerificationReport, verbose: bool) {
    for w in &report.warnings {
        eprint!("{}", w.render(filename, source));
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
        if verbose || f.status != FnStatus::Verified || !extra.is_empty() || report.functions.len() <= 12 {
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
                    format!("proof failed [{}]: {}", failure.vc.kind, failure.vc.description)
                } else {
                    let ce: Vec<String> = counterexample
                        .iter()
                        .map(|(k, v)| format!("{} = {}", k, v))
                        .collect();
                    format!(
                        "proof failed [{}]: {} (counterexample: {})",
                        failure.vc.kind,
                        failure.vc.description,
                        ce.join(", ")
                    )
                }
            }
            ProofOutcome::Unknown { reason } => {
                format!("proof inconclusive [{}]: {} ({})", failure.vc.kind, failure.vc.description, reason)
            }
            ProofOutcome::Proved => unreachable!(),
        };
        let diag = Diagnostic::error("E0300", msg, failure.vc.span)
            .with_note(format!("in function '{}': goal is {}", failure.vc.function, failure.vc.goal));
        eprint!("{}", diag.render(filename, source));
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

    let Some(path) = file else {
        eprintln!("error: missing input file\nusage: fang check <file.fg>");
        return 1;
    };
    let Ok((source, checked)) = load_and_check(&path) else {
        return 1;
    };
    if emit_smt {
        print!("{}", emit_all_smtlib2(&checked));
    }
    let report = verify_program(&checked, solver);
    print_report(&path.display().to_string(), &source, &report, verbose);
    if report.is_ok() { 0 } else { 1 }
}

fn cmd_build(args: &[String]) -> i32 {
    let mut file: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut target = TargetSpec::Native;
    let mut release = false;
    let mut unproved = false;
    let mut emit_rs = false;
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
            "--emit-rs" => emit_rs = true,
            "--emit-smt" => emit_smt = true,
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
                return 1;
            }
            path => file = Some(PathBuf::from(path)),
        }
        i += 1;
    }

    let Some(path) = file else {
        eprintln!("error: missing input file\nusage: fang build <file.fg>");
        return 1;
    };
    let Ok((source, checked)) = load_and_check(&path) else {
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

    if !unproved {
        let report = verify_program(&checked, solver);
        print_report(&path.display().to_string(), &source, &report, false);
        if !report.is_ok() {
            eprintln!("error: build aborted because verification failed (pass --unproved to bypass)");
            return 1;
        }
    } else {
        println!("Warning: building with --unproved (proof checks skipped, runtime checks retained)");
    }

    let out_path = output.unwrap_or_else(|| default_output_path(&path, &target));
    let rs_path = if emit_rs {
        Some(out_path.with_extension("generated.rs"))
    } else {
        None
    };

    let opts = CodegenOptions {
        target,
        release,
        verified: !unproved,
        emit_rs: rs_path,
        output_path: out_path,
    };
    let backend = RustNativeBackend;
    match backend.build(&checked, &opts) {
        Ok(art) => {
            println!("Built {} ({})", art.output_path.display(), backend.name());
            if let Some(rp) = art.rust_path {
                println!("Wrote generated Rust source to {}", rp.display());
            }
            0
        }
        Err(e) => {
            eprintln!("error: {}", e);
            1
        }
    }
}

fn cmd_run(args: &[String]) -> i32 {
    let mut file: Option<PathBuf> = None;
    let mut interp = false;
    let mut release = false;
    let mut unproved = false;
    let mut solver = SolverMode::Builtin;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--interp" => interp = true,
            "--release" => release = true,
            "--unproved" => unproved = true,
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

    let Some(path) = file else {
        eprintln!("error: missing input file\nusage: fang run <file.fg>");
        return 1;
    };
    let Ok((source, checked)) = load_and_check(&path) else {
        return 1;
    };

    if !unproved {
        let report = verify_program(&checked, solver);
        if !report.is_ok() {
            print_report(&path.display().to_string(), &source, &report, false);
            return 1;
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
        let exe_name = format!(
            "fang_run_{}.{}",
            std::process::id(),
            target.default_extension()
        );
        let exe_path = std::env::temp_dir().join(exe_name.trim_end_matches('.'));
        let opts = CodegenOptions {
            target,
            release,
            verified: !unproved,
            emit_rs: None,
            output_path: exe_path.clone(),
        };
        let backend = RustNativeBackend;
        let art = match backend.build(&checked, &opts) {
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

fn cmd_init(args: &[String]) -> i32 {
    let Some(dir) = args.first() else {
        eprintln!("error: missing directory\nusage: fang init <dir>");
        return 1;
    };
    let root = PathBuf::from(dir);
    let src_dir = root.join("src");
    if let Err(e) = fs::create_dir_all(&src_dir) {
        eprintln!("error: failed to create '{}': {}", src_dir.display(), e);
        return 1;
    }
    let name = root
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("fang_app");
    let toml = format!(
        "[package]\nname = \"{}\"\nversion = \"0.1.0\"\n\n[verify]\nsolver = \"builtin\"\n",
        name
    );
    let main_fg = r#"spec fn max_spec(a: i64, b: i64) -> i64 {
    if a < b { b } else { a }
}

#[total]
pub fn max(a: i64, b: i64) -> i64
    ensures { result == max_spec(a, b) }
{
    if a < b { b } else { a }
}

fn main() {
    println(max(12, 42));
}
"#;
    let agents_md = "# Fang Agent Guide\n\n- Run `fang check src/main.fg` to verify contracts.\n- Run `fang run src/main.fg` to build and execute natively.\n- Use `#[total]` on functions whose loops include `decreases { ... }`.\n";

    let files = [
        (root.join("fang.toml"), toml),
        (src_dir.join("main.fg"), main_fg.to_string()),
        (root.join("AGENTS.md"), agents_md.to_string()),
    ];
    for (p, content) in files {
        if let Err(e) = fs::write(&p, content) {
            eprintln!("error: failed to write '{}': {}", p.display(), e);
            return 1;
        }
    }
    println!("Initialized Fang project in {}", root.display());
    0
}

fn cmd_targets() -> i32 {
    println!("Installed rustc compilation targets:");
    let targets = detect_installed_targets();
    if targets.is_empty() {
        println!("  (unable to query rustup; native host target is still available)");
    } else {
        for t in targets {
            let note = match t.as_str() {
                "x86_64-pc-windows-msvc" => "  (Windows x64 native .exe)",
                "wasm32-unknown-unknown" => "  (WebAssembly cdylib)",
                "x86_64-unknown-linux-gnu" => "  (Linux x64 ELF)",
                _ => "",
            };
            println!("  - {}{}", t, note);
        }
    }
    0
}
