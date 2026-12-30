use std::fs;
use std::path::PathBuf;
use std::process::Command;

use fang::backend::{default_output_path, Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::prover::SolverMode;
use fang::{emit_all_smtlib2, verify_program};

use crate::{load_checked, parse_solver, print_report};

pub(crate) fn cmd_build(args: &[String]) -> i32 {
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
                    Some("c") | Some("c11") => {
                        use_c_backend = true;
                        use_wasm_backend = false;
                    }
                    Some("wasm") | Some("wasm-direct") => {
                        use_wasm_backend = true;
                        use_c_backend = false;
                    }
                    Some("rust") => {
                        use_c_backend = false;
                        use_wasm_backend = false;
                    }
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

pub(crate) fn cmd_run(args: &[String]) -> i32 {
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

pub fn cmd_doctor(args: &[String]) -> i32 {
    use fang::backend::detect_installed_targets;
    use fang::json::JsonValue;

    let mut json_mode = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()) {
                    Some(fmt) => match crate::parse_format(fmt) {
                        Ok(j) => json_mode = j,
                        Err(e) => {
                            eprintln!("error: {}", e);
                            return 1;
                        }
                    },
                    None => {
                        eprintln!("error: missing value for --format (expected text or json)");
                        return 1;
                    }
                }
            }
            "--json" => json_mode = true,
            flag => {
                eprintln!("error: unknown flag '{}' (usage: fang doctor [--format text|json])", flag);
                return 1;
            }
        }
        i += 1;
    }

    let probe = |cmd: &str, cargs: &[&str]| -> Option<String> {
        let o = Command::new(cmd).args(cargs).output().ok()?;
        if !o.status.success() {
            return None;
        }
        let first = String::from_utf8_lossy(&o.stdout)
            .lines()
            .next()
            .unwrap_or("ok")
            .trim()
            .to_string();
        Some(if first.is_empty() { "ok".into() } else { first })
    };

    let rustc_v = probe("rustc", &["--version"]);
    let z3_v = probe("z3", &["--version"]);
    let antt_v = probe("antt", &["--version"]);
    let gcc_v = probe("gcc", &["--version"]);
    let clang_v = probe("clang", &["--version"]);
    let node_v = probe("node", &["--version"]);
    let py_v = probe("python3", &["--version"]).or_else(|| probe("python", &["--version"]));
    let gofmt_v = probe("gofmt", &["-h"]).or_else(|| {
        Command::new("gofmt").output().ok().map(|_| "installed".into())
    });
    let has_wasm32 = detect_installed_targets().iter().any(|t| t == "wasm32-unknown-unknown");
    let has_cc = gcc_v.is_some() || clang_v.is_some();
    let stdlib_count = fang::stdlib::list_modules().len();

    let tools: Vec<(&str, bool, String)> = vec![
        ("builtin_smt", true, "zero-dependency built-in LIA/Bool/array prover".into()),
        ("interp", true, "built-in checked AST interpreter".into()),
        ("direct_wasm", true, "built-in pure-Rust WebAssembly 1.0 (--backend wasm)".into()),
        ("rustc", rustc_v.is_some(), rustc_v.clone().unwrap_or_else(|| "(optional)".into())),
        ("z3", z3_v.is_some(), z3_v.clone().unwrap_or_else(|| "(optional)".into())),
        ("antt", antt_v.is_some(), antt_v.clone().unwrap_or_else(|| "(optional)".into())),
        ("gcc", gcc_v.is_some(), gcc_v.clone().unwrap_or_else(|| "(optional)".into())),
        ("clang", clang_v.is_some(), clang_v.clone().unwrap_or_else(|| "(optional)".into())),
        ("node", node_v.is_some(), node_v.clone().unwrap_or_else(|| "(optional)".into())),
        ("python", py_v.is_some(), py_v.clone().unwrap_or_else(|| "(optional)".into())),
        ("gofmt", gofmt_v.is_some(), gofmt_v.clone().unwrap_or_else(|| "(optional)".into())),
        (
            "wasm32",
            has_wasm32,
            if has_wasm32 {
                "wasm32-unknown-unknown installed".into()
            } else {
                "run: rustup target add wasm32-unknown-unknown".into()
            },
        ),
        ("stdlib", true, format!("{} modules embedded", stdlib_count)),
    ];

    let mut executed_targets: Vec<&str> = vec!["builtin_smt", "interp", "direct_wasm"];
    let mut skipped_targets: Vec<&str> = Vec::new();
    for (target, ok) in [
        ("native_rust", rustc_v.is_some()),
        ("wasm32_rustc", has_wasm32),
        ("z3_smt", z3_v.is_some()),
        ("c11_exec", has_cc),
        ("js_wasm_exec", node_v.is_some()),
        ("python_ffi_exec", py_v.is_some()),
        ("go_fmt", gofmt_v.is_some()),
        ("antt_check", antt_v.is_some()),
    ] {
        if ok {
            executed_targets.push(target);
        } else {
            skipped_targets.push(target);
        }
    }

    if json_mode {
        let j_tools = JsonValue::Array(
            tools
                .iter()
                .map(|(name, ok, detail)| {
                    JsonValue::obj(vec![
                        ("name", JsonValue::Str((*name).into())),
                        ("status", JsonValue::Str(if *ok { "ok" } else { "missing" }.into())),
                        ("detail", JsonValue::Str(detail.clone())),
                    ])
                })
                .collect(),
        );
        let j_exec = JsonValue::Array(executed_targets.iter().map(|s| JsonValue::Str((*s).into())).collect());
        let j_skip = JsonValue::Array(skipped_targets.iter().map(|s| JsonValue::Str((*s).into())).collect());
        let out = JsonValue::obj(vec![
            ("version", JsonValue::Str(crate::VERSION.into())),
            ("executed_targets", j_exec),
            ("skipped_targets", j_skip),
            ("stdlib_modules", JsonValue::Int(stdlib_count as i64)),
            ("tools", j_tools),
        ]);
        println!("{}", out.to_json());
    } else {
        println!("Fang {} toolchain doctor:", crate::VERSION);
        for (name, ok, detail) in &tools {
            let tag = if *ok { "OK     " } else { "MISSING" };
            println!("  [{}] {:<14} {}", tag, name, detail);
        }
        println!("  Executed targets: {}", executed_targets.join(", "));
        println!(
            "  Skipped targets:  {}",
            if skipped_targets.is_empty() {
                "none".to_string()
            } else {
                skipped_targets.join(", ")
            }
        );
    }
    0
}
