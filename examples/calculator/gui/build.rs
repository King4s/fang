use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::prover::SolverMode;

fn main() {
    println!("cargo:rerun-if-changed=../src/ops.fg");
    println!("cargo:rerun-if-changed=../src/stats.fg");

    let entry = Path::new("../src/stats.fg");
    let (files, checked) = match fang::check_file(entry) {
        Ok(res) => res,
        Err((files, diags)) => {
            let rendered: Vec<String> = diags.iter().map(|d| d.render_files(&files)).collect();
            panic!(
                "Fang typecheck failed for calculator core:\n{}",
                rendered.join("\n")
            );
        }
    };

    let report = fang::verify_program(&checked, SolverMode::Builtin);
    if !report.is_ok() {
        let details: Vec<String> = report
            .failures
            .iter()
            .map(|f| {
                format!(
                    "  [{}] {}: {:?} (goal: {})",
                    f.vc.kind, f.vc.function, f.outcome, f.vc.goal
                )
            })
            .collect();
        let _ = files;
        panic!(
            "Fang formal verification failed for calculator core ({}/{} proved):\n{}",
            report.proved,
            report.total_vcs,
            details.join("\n")
        );
    }

    let opts = CodegenOptions {
        target: TargetSpec::Native,
        release: true,
        verified: true,
        emit_rs: None,
        output_path: PathBuf::from("calc_core"),
    };
    let generated = RustNativeBackend.emit_source(&checked, &opts);

    // Strip inner crate attribute `#![allow(...)]` so it can live inside `mod calc_core { include!(...); }`.
    let mut cleaned = String::new();
    for line in generated.lines() {
        if line.trim_start().starts_with("#![allow(") {
            continue;
        }
        cleaned.push_str(line);
        cleaned.push('\n');
    }

    cleaned.push_str(&format!(
        "\npub const VERIFIED_VC_COUNT: usize = {};\npub const VERIFIED_TOTAL_VCS: usize = {};\npub const VERIFIED_ELAPSED_MS: u128 = {};\n",
        report.proved, report.total_vcs, report.elapsed_ms
    ));

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR not set"));
    let dest = out_dir.join("calc_verified.rs");
    fs::write(&dest, cleaned).expect("failed to write calc_verified.rs");
}
