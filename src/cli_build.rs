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
