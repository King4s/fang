use std::path::{Path, PathBuf};

use crate::backend::{default_output_path, Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use crate::json::{report_to_json, JsonValue};
use crate::mcp::{load_from_args, tool_result};
use crate::prover::SolverMode;
use crate::verify_program;

pub(crate) fn call_build(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let Some(file) = args.and_then(|a| a.get("file")).and_then(|v| v.as_str()) else {
        return tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str("missing 'file'".into())),
            ])
            .to_json(),
            true,
        );
    };
    let (files, checked) = match load_from_args(args) {
        Ok(x) => x,
        Err(e) => return e,
    };
    let report = verify_program(&checked, solver);
    if !report.is_ok() {
        return tool_result(report_to_json(&files, &report).to_json(), true);
    }
    let target = args
        .and_then(|a| a.get("target"))
        .and_then(|v| v.as_str())
        .map(TargetSpec::from_str)
        .unwrap_or(TargetSpec::Native);
    let release = args
        .and_then(|a| a.get("release"))
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let path = Path::new(file);
    let out_path = args
        .and_then(|a| a.get("output"))
        .and_then(|v| v.as_str())
        .map(PathBuf::from)
        .unwrap_or_else(|| default_output_path(path, &target));

    let opts = CodegenOptions {
        target,
        release,
        verified: true,
        emit_rs: None,
        output_path: out_path,
    };
    match RustNativeBackend.build(&checked, &opts) {
        Ok(art) => tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(true)),
                (
                    "output",
                    JsonValue::Str(art.output_path.display().to_string()),
                ),
            ])
            .to_json(),
            false,
        ),
        Err(e) => tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str(e)),
            ])
            .to_json(),
            true,
        ),
    }
}

pub(crate) fn call_repair(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let src = if let Some(s) = args.and_then(|a| a.get("source")).and_then(|v| v.as_str()) {
        s.to_string()
    } else if let Some(f) = args.and_then(|a| a.get("file")).and_then(|v| v.as_str()) {
        match std::fs::read_to_string(f) {
            Ok(c) => c,
            Err(e) => {
                return tool_result(
                    JsonValue::obj(vec![
                        ("ok", JsonValue::Bool(false)),
                        ("error", JsonValue::Str(e.to_string())),
                    ])
                    .to_json(),
                    true,
                );
            }
        }
    } else {
        return tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str("provide either 'source' or 'file'".into())),
            ])
            .to_json(),
            true,
        );
    };
    let res = crate::repair::repair_source(&src, solver);
    let ok = res.repaired;
    tool_result(crate::repair::repair_result_to_json(&src, &res).to_json(), !ok)
}

pub(crate) fn call_witness(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let src = if let Some(s) = args.and_then(|a| a.get("source")).and_then(|v| v.as_str()) {
        s.to_string()
    } else if let Some(f) = args.and_then(|a| a.get("file")).and_then(|v| v.as_str()) {
        match std::fs::read_to_string(f) {
            Ok(c) => c,
            Err(e) => {
                return tool_result(
                    JsonValue::obj(vec![
                        ("ok", JsonValue::Bool(false)),
                        ("error", JsonValue::Str(e.to_string())),
                    ])
                    .to_json(),
                    true,
                );
            }
        }
    } else {
        return tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str("provide either 'source' or 'file'".into())),
            ])
            .to_json(),
            true,
        );
    };
    match crate::witness::generate_witnesses(&src, solver) {
        Ok(entries) => tool_result(crate::witness::witnesses_to_json(&entries).to_json(), false),
        Err(diags) => {
            let files = vec![("<source>".to_string(), src)];
            tool_result(crate::json::diags_to_json(&files, &diags).to_json(), true)
        }
    }
}

pub(crate) fn call_cert(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let (files, checked) = match load_from_args(args) {
        Ok(x) => x,
        Err(e) => return e,
    };
    let entry = args
        .and_then(|a| a.get("file"))
        .and_then(|v| v.as_str())
        .unwrap_or("<source>");
    let report = verify_program(&checked, solver);
    let cert = crate::cert::generate_certificate(entry, &files, &checked, &report, solver);
    tool_result(cert.to_json(), !report.is_ok())
}

pub(crate) fn call_bindgen(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let Some(file) = args.and_then(|a| a.get("file")).and_then(|v| v.as_str()) else {
        return tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str("missing 'file'".into())),
            ])
            .to_json(),
            true,
        );
    };
    let Some(lang) = args.and_then(|a| a.get("lang")).and_then(|v| v.as_str()) else {
        return tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str("missing 'lang'".into())),
            ])
            .to_json(),
            true,
        );
    };
    let (files, checked) = match load_from_args(args) {
        Ok(x) => x,
        Err(e) => return e,
    };
    let report = verify_program(&checked, solver);
    if !report.is_ok() {
        return tool_result(report_to_json(&files, &report).to_json(), true);
    }
    let out_dir = args
        .and_then(|a| a.get("output_dir"))
        .and_then(|v| v.as_str())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(format!("dist/{}", lang)));
    match crate::bindgen::generate_bindings(&checked, Path::new(file), lang, &out_dir) {
        Ok(generated) => {
            let paths = generated
                .into_iter()
                .map(|p| JsonValue::Str(p.display().to_string()))
                .collect();
            tool_result(
                JsonValue::obj(vec![
                    ("ok", JsonValue::Bool(true)),
                    ("lang", JsonValue::Str(lang.into())),
                    ("files", JsonValue::Array(paths)),
                ])
                .to_json(),
                false,
            )
        }
        Err(e) => tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str(e)),
            ])
            .to_json(),
            true,
        ),
    }
}

pub(crate) fn call_eval() -> JsonValue {
    let sc = crate::eval::run_scorecard();
    let ok = sc.soundness_bugs == 0;
    tool_result(crate::eval::scorecard_to_json(&sc).to_json(), !ok)
}

pub(crate) fn call_loop(args: Option<&JsonValue>) -> JsonValue {
    use crate::loop_engine::{
        append_history, build_brief_json, judge_round, read_last_history, LoopConfig,
        RoundDecision,
    };

    let mode = args
        .and_then(|a| a.get("mode"))
        .and_then(|v| v.as_str())
        .unwrap_or("plan");
    let history_path = args
        .and_then(|a| a.get("history_path"))
        .and_then(|v| v.as_str())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("benchmarks/history.jsonl"));
    let record = args
        .and_then(|a| a.get("record"))
        .and_then(|v| v.as_bool())
        .unwrap_or(false);

    let cfg = LoopConfig {
        history_path: history_path.clone(),
        ..LoopConfig::default()
    };
    let prev = read_last_history(&history_path);
    let sc = crate::eval::run_scorecard();

    match mode {
        "plan" => {
            let brief = build_brief_json(1, &sc, prev.as_ref(), 0, &cfg);
            tool_result(brief.to_json(), sc.soundness_bugs > 0)
        }
        "judge" => {
            let j = judge_round(prev.as_ref(), &sc, cfg.min_speedup_pct);
            let sc_json = crate::eval::scorecard_to_json(&sc);
            let recorded = if record && j.decision == RoundDecision::Keep {
                if let Err(e) = append_history(&history_path, &sc_json) {
                    return tool_result(
                        JsonValue::obj(vec![
                            ("ok", JsonValue::Bool(false)),
                            ("error", JsonValue::Str(e)),
                        ])
                        .to_json(),
                        true,
                    );
                }
                true
            } else {
                false
            };
            let payload = JsonValue::obj(vec![
                ("decision", JsonValue::Str(j.decision.as_str().into())),
                ("improved", JsonValue::Bool(j.improved)),
                ("reason", JsonValue::Str(j.reason)),
                ("recorded", JsonValue::Bool(recorded)),
                ("scorecard", sc_json),
            ]);
            tool_result(payload.to_json(), j.decision == RoundDecision::Reject)
        }
        other => tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str(format!("unknown mode '{}'; expected 'plan' or 'judge'", other))),
            ])
            .to_json(),
            true,
        ),
    }
}
