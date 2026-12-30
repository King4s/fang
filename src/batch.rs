use std::io::{self, BufRead, Write};
use std::path::Path;

use crate::cert::generate_certificate;
use crate::interp;
use crate::json::{diags_to_json, parse_json, report_to_json, JsonValue};
use crate::loader::load_program_from_file;
use crate::prover::SolverMode;
use crate::repair::{repair_result_to_json, repair_source};
use crate::{check_source, typecheck, verify_program, FnStatus};

/// High-throughput NDJSON batch worker for AI orchestrators (zero per-request spawn overhead).
/// Reads one JSON request per line on stdin and emits one compact JSON response per line on stdout.
pub fn run_batch_worker() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();

    for line in stdin.lock().lines() {
        let line = line.map_err(|e| format!("stdin read error: {}", e))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let resp = handle_batch_line(trimmed);
        writeln!(out, "{}", resp.to_json()).map_err(|e| e.to_string())?;
        out.flush().map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn handle_batch_line(line: &str) -> JsonValue {
    let req = match parse_json(line) {
        Ok(v) => v,
        Err(e) => {
            return JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str(format!("parse error: {}", e))),
            ]);
        }
    };
    let id = req.get("id").cloned().unwrap_or(JsonValue::Null);
    let op = req.get("op").and_then(|v| v.as_str()).unwrap_or("");
    let solver = match req.get("solver").and_then(|v| v.as_str()) {
        Some("z3") => SolverMode::Z3,
        Some("auto") => SolverMode::Auto,
        _ => SolverMode::Builtin,
    };

    let (ok, payload) = match op {
        "ping" => (true, JsonValue::obj(vec![("pong", JsonValue::Bool(true))])),
        "check" => op_check(&req, solver),
        "repair" => op_repair(&req, solver),
        "witness" => op_witness(&req, solver),
        "test" => op_test(&req, solver),
        "run" => op_run(&req, solver),
        "explain" => op_explain(&req, solver),
        "cert" => op_cert(&req, solver),
        other => (
            false,
            JsonValue::obj(vec![(
                "error",
                JsonValue::Str(format!("unknown op '{}'", other)),
            )]),
        ),
    };

    JsonValue::obj(vec![
        ("id", id),
        ("ok", JsonValue::Bool(ok)),
        ("result", payload),
    ])
}

type LoadedReq = (String, Vec<(String, String)>, crate::ast::CheckedProgram);

fn load_req(req: &JsonValue) -> Result<LoadedReq, JsonValue> {
    if let Some(src) = req.get("source").and_then(|v| v.as_str()) {
        let files = vec![("<source>".to_string(), src.to_string())];
        match check_source(src) {
            Ok(checked) => Ok(("<source>".into(), files, checked)),
            Err(diags) => Err(diags_to_json(&files, &diags)),
        }
    } else if let Some(file) = req.get("file").and_then(|v| v.as_str()) {
        let loaded = match load_program_from_file(Path::new(file)) {
            Ok(l) => l,
            Err(diags) => {
                let files = vec![(file.to_string(), String::new())];
                return Err(diags_to_json(&files, &diags));
            }
        };
        match typecheck::typecheck(loaded.program) {
            Ok(checked) => Ok((file.to_string(), loaded.files, checked)),
            Err(diags) => Err(diags_to_json(&loaded.files, &diags)),
        }
    } else {
        Err(JsonValue::obj(vec![(
            "error",
            JsonValue::Str("provide either 'source' or 'file'".into()),
        )]))
    }
}

fn op_check(req: &JsonValue, solver: SolverMode) -> (bool, JsonValue) {
    let (_, files, checked) = match load_req(req) {
        Ok(x) => x,
        Err(e) => return (false, e),
    };
    let report = verify_program(&checked, solver);
    (report.is_ok(), report_to_json(&files, &report))
}

fn op_repair(req: &JsonValue, solver: SolverMode) -> (bool, JsonValue) {
    let src = if let Some(s) = req.get("source").and_then(|v| v.as_str()) {
        s.to_string()
    } else if let Some(f) = req.get("file").and_then(|v| v.as_str()) {
        match std::fs::read_to_string(f) {
            Ok(c) => c,
            Err(e) => {
                return (
                    false,
                    JsonValue::obj(vec![("error", JsonValue::Str(e.to_string()))]),
                );
            }
        }
    } else {
        return (
            false,
            JsonValue::obj(vec![("error", JsonValue::Str("provide 'source' or 'file'".into()))]),
        );
    };
    let res = repair_source(&src, solver);
    (res.repaired, repair_result_to_json(&src, &res))
}

fn op_test(req: &JsonValue, solver: SolverMode) -> (bool, JsonValue) {
    let (_, files, checked) = match load_req(req) {
        Ok(x) => x,
        Err(e) => return (false, e),
    };
    let report = verify_program(&checked, solver);
    if !report.is_ok() {
        return (false, report_to_json(&files, &report));
    }
    let results = interp::run_tests(&checked);
    let all_ok = results.iter().all(|(_, r)| r.is_ok());
    let tests_json = results
        .into_iter()
        .map(|(name, r)| match r {
            Ok(()) => JsonValue::obj(vec![
                ("name", JsonValue::Str(name)),
                ("passed", JsonValue::Bool(true)),
                ("error", JsonValue::Null),
            ]),
            Err(e) => JsonValue::obj(vec![
                ("name", JsonValue::Str(name)),
                ("passed", JsonValue::Bool(false)),
                ("error", JsonValue::Str(e)),
            ]),
        })
        .collect();
    (
        all_ok,
        JsonValue::obj(vec![
            ("proved", JsonValue::Int(report.proved as i64)),
            ("tests", JsonValue::Array(tests_json)),
        ]),
    )
}

fn op_run(req: &JsonValue, solver: SolverMode) -> (bool, JsonValue) {
    let (_, files, checked) = match load_req(req) {
        Ok(x) => x,
        Err(e) => return (false, e),
    };
    let report = verify_program(&checked, solver);
    if !report.is_ok() {
        return (false, report_to_json(&files, &report));
    }
    match interp::run_main(&checked) {
        Ok(lines) => (
            true,
            JsonValue::obj(vec![
                ("stdout", JsonValue::Str(lines.join("\n"))),
                ("proved", JsonValue::Int(report.proved as i64)),
            ]),
        ),
        Err(e) => (false, JsonValue::obj(vec![("error", JsonValue::Str(e))])),
    }
}

fn op_explain(req: &JsonValue, solver: SolverMode) -> (bool, JsonValue) {
    let (_, _, checked) = match load_req(req) {
        Ok(x) => x,
        Err(e) => return (false, e),
    };
    let report = verify_program(&checked, solver);
    let fns = checked
        .program
        .functions
        .iter()
        .map(|f| {
            let status = report
                .functions
                .iter()
                .find(|fr| fr.name == f.name)
                .map(|fr| match fr.status {
                    FnStatus::Verified => "verified",
                    FnStatus::Failed => "failed",
                    FnStatus::Trusted => "trusted",
                    FnStatus::Unproved => "unproved",
                })
                .unwrap_or("unknown");
            JsonValue::obj(vec![
                ("name", JsonValue::Str(f.name.clone())),
                ("status", JsonValue::Str(status.into())),
                ("ret_type", JsonValue::Str(f.ret_type.to_string())),
            ])
        })
        .collect();
    (
        true,
        JsonValue::obj(vec![
            ("proved", JsonValue::Int(report.proved as i64)),
            ("failed", JsonValue::Int(report.failed as i64)),
            ("functions", JsonValue::Array(fns)),
        ]),
    )
}

fn op_witness(req: &JsonValue, solver: SolverMode) -> (bool, JsonValue) {
    let src = if let Some(s) = req.get("source").and_then(|v| v.as_str()) {
        s.to_string()
    } else if let Some(f) = req.get("file").and_then(|v| v.as_str()) {
        match std::fs::read_to_string(f) {
            Ok(c) => c,
            Err(e) => {
                return (
                    false,
                    JsonValue::obj(vec![("error", JsonValue::Str(e.to_string()))]),
                );
            }
        }
    } else {
        return (
            false,
            JsonValue::obj(vec![("error", JsonValue::Str("provide 'source' or 'file'".into()))]),
        );
    };
    match crate::witness::generate_witnesses(&src, solver) {
        Ok(entries) => (true, crate::witness::witnesses_to_json(&entries)),
        Err(diags) => {
            let files = vec![("<source>".to_string(), src)];
            (false, diags_to_json(&files, &diags))
        }
    }
}

fn op_cert(req: &JsonValue, solver: SolverMode) -> (bool, JsonValue) {
    let (entry, files, checked) = match load_req(req) {
        Ok(x) => x,
        Err(e) => return (false, e),
    };
    let report = verify_program(&checked, solver);
    let cert = generate_certificate(&entry, &files, &checked, &report, solver);
    (report.is_ok(), cert)
}
