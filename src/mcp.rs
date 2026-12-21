use std::io::{self, BufRead, Write};
use std::path::Path;

use crate::interp;
use crate::json::{diags_to_json, parse_json, report_to_json, JsonValue};
use crate::loader::load_program_from_file;
use crate::mcp_tools::{
    call_bindgen, call_build, call_cert, call_eval, call_loop, call_repair, call_witness,
};
use crate::prover::SolverMode;
use crate::{check_source, typecheck, verify_program};

const MCP_PROTOCOL_VERSION: &str = "2024-11-05";

/// Run Fang's built-in stdio JSON-RPC 2.0 MCP server (works with Claude, Gemini, Codex, Cursor, Windsurf, etc.).
pub fn run_mcp_server() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();

    for line in stdin.lock().lines() {
        let line = line.map_err(|e| format!("stdin read error: {}", e))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let req = match parse_json(trimmed) {
            Ok(v) => v,
            Err(e) => {
                let err = jsonrpc_error(JsonValue::Null, -32700, &format!("parse error: {}", e));
                writeln!(out, "{}", err.to_json()).map_err(|e| e.to_string())?;
                out.flush().map_err(|e| e.to_string())?;
                continue;
            }
        };

        let id = req.get("id").cloned();
        let method = req.get("method").and_then(|v| v.as_str()).unwrap_or("");
        let params = req.get("params");

        // Notifications have no `id` and expect no response.
        if id.is_none() || method.starts_with("notifications/") {
            continue;
        }
        let id = id.unwrap();

        let response = match method {
            "initialize" => jsonrpc_ok(
                id,
                JsonValue::obj(vec![
                    ("protocolVersion", JsonValue::Str(MCP_PROTOCOL_VERSION.into())),
                    (
                        "capabilities",
                        JsonValue::obj(vec![("tools", JsonValue::obj(vec![]))]),
                    ),
                    (
                        "serverInfo",
                        JsonValue::obj(vec![
                            ("name", JsonValue::Str("fang".into())),
                            ("version", JsonValue::Str(env!("CARGO_PKG_VERSION").into())),
                        ]),
                    ),
                ]),
            ),
            "ping" => jsonrpc_ok(id, JsonValue::obj(vec![])),
            "tools/list" => jsonrpc_ok(id, tools_list()),
            "tools/call" => handle_tool_call(id, params),
            _ => jsonrpc_error(id, -32601, &format!("method not found: {}", method)),
        };

        writeln!(out, "{}", response.to_json()).map_err(|e| e.to_string())?;
        out.flush().map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn jsonrpc_ok(id: JsonValue, result: JsonValue) -> JsonValue {
    JsonValue::obj(vec![
        ("jsonrpc", JsonValue::Str("2.0".into())),
        ("id", id),
        ("result", result),
    ])
}

fn jsonrpc_error(id: JsonValue, code: i64, message: &str) -> JsonValue {
    JsonValue::obj(vec![
        ("jsonrpc", JsonValue::Str("2.0".into())),
        ("id", id),
        (
            "error",
            JsonValue::obj(vec![
                ("code", JsonValue::Int(code)),
                ("message", JsonValue::Str(message.into())),
            ]),
        ),
    ])
}

pub(crate) fn tool_result(text: String, is_error: bool) -> JsonValue {
    JsonValue::obj(vec![
        (
            "content",
            JsonValue::Array(vec![JsonValue::obj(vec![
                ("type", JsonValue::Str("text".into())),
                ("text", JsonValue::Str(text)),
            ])]),
        ),
        ("isError", JsonValue::Bool(is_error)),
    ])
}

fn tools_list() -> JsonValue {
    let schema_check = JsonValue::obj(vec![
        ("type", JsonValue::Str("object".into())),
        (
            "properties",
            JsonValue::obj(vec![
                ("source", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                ("file", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                ("solver", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
            ]),
        ),
    ]);
    let schema_build = JsonValue::obj(vec![
        ("type", JsonValue::Str("object".into())),
        (
            "properties",
            JsonValue::obj(vec![
                ("file", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                ("target", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                ("output", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                ("release", JsonValue::obj(vec![("type", JsonValue::Str("boolean".into()))])),
            ]),
        ),
        ("required", JsonValue::Array(vec![JsonValue::Str("file".into())])),
    ]);
    JsonValue::obj(vec![(
        "tools",
        JsonValue::Array(vec![
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_check".into())),
                ("description", JsonValue::Str("Formally verify Fang (.fg) code and return JSON proof results with counterexamples and fix_hint suggestions.".into())),
                ("inputSchema", schema_check.clone()),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_test".into())),
                ("description", JsonValue::Str("Formally verify Fang (.fg) code and run all #[test] functions.".into())),
                ("inputSchema", schema_check.clone()),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_run".into())),
                ("description", JsonValue::Str("Formally verify Fang (.fg) code and execute main() via the built-in interpreter.".into())),
                ("inputSchema", schema_check.clone()),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_explain".into())),
                ("description", JsonValue::Str("Summarize structs, enums, functions, contracts, and verification status for Fang (.fg) code.".into())),
                ("inputSchema", schema_check.clone()),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_verify_fn".into())),
                ("description", JsonValue::Str("Verify only a single named function for fast incremental AI iteration.".into())),
                (
                    "inputSchema",
                    JsonValue::obj(vec![
                        ("type", JsonValue::Str("object".into())),
                        (
                            "properties",
                            JsonValue::obj(vec![
                                ("source", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                                ("file", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                                ("function", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                                ("solver", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                            ]),
                        ),
                        ("required", JsonValue::Array(vec![JsonValue::Str("function".into())])),
                    ]),
                ),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_stdlib_docs".into())),
                ("description", JsonValue::Str("List and return source/API documentation for Fang's embedded verified std/* modules.".into())),
                (
                    "inputSchema",
                    JsonValue::obj(vec![
                        ("type", JsonValue::Str("object".into())),
                        (
                            "properties",
                            JsonValue::obj(vec![
                                ("module", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                            ]),
                        ),
                    ]),
                ),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_build".into())),
                ("description", JsonValue::Str("Formally verify a Fang (.fg) file and compile it to native Windows .exe, Linux ELF, or WebAssembly .wasm.".into())),
                ("inputSchema", schema_build),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_repair".into())),
                ("description", JsonValue::Str("Automatically synthesize missing requires {...} preconditions for failing VCs and verify the repaired Fang code.".into())),
                ("inputSchema", schema_check.clone()),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_witness".into())),
                ("description", JsonValue::Str("Replay refuted counterexamples in the interpreter to confirm runtime crashes and generate #[test] regression functions.".into())),
                ("inputSchema", schema_check.clone()),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_cert".into())),
                ("description", JsonValue::Str("Verify Fang (.fg) code and emit a tamper-evident SHA-256 proof certificate (fang.proof-certificate/v1).".into())),
                ("inputSchema", schema_check),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_bindgen".into())),
                ("description", JsonValue::Str("Verify a Fang (.fg) file and export bindings for c, ts, js, python, go, rust, or schema (LLM tool JSON).".into())),
                (
                    "inputSchema",
                    JsonValue::obj(vec![
                        ("type", JsonValue::Str("object".into())),
                        (
                            "properties",
                            JsonValue::obj(vec![
                                ("file", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                                ("lang", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                                ("output_dir", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                                ("solver", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                            ]),
                        ),
                        ("required", JsonValue::Array(vec![JsonValue::Str("file".into()), JsonValue::Str("lang".into())])),
                    ]),
                ),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_eval".into())),
                ("description", JsonValue::Str("Run Fang's locked deterministic evaluation scorecard (proofs, auto-repair, witnesses, soundness fuzz, speed).".into())),
                (
                    "inputSchema",
                    JsonValue::obj(vec![
                        ("type", JsonValue::Str("object".into())),
                        ("properties", JsonValue::obj(vec![])),
                    ]),
                ),
            ]),
            JsonValue::obj(vec![
                ("name", JsonValue::Str("fang_loop".into())),
                ("description", JsonValue::Str("Plan or judge a round of Fang's adaptive self-stopping improvement loop (mode: 'plan' or 'judge').".into())),
                (
                    "inputSchema",
                    JsonValue::obj(vec![
                        ("type", JsonValue::Str("object".into())),
                        (
                            "properties",
                            JsonValue::obj(vec![
                                ("mode", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                                ("history_path", JsonValue::obj(vec![("type", JsonValue::Str("string".into()))])),
                                ("record", JsonValue::obj(vec![("type", JsonValue::Str("boolean".into()))])),
                            ]),
                        ),
                    ]),
                ),
            ]),
        ]),
    )])
}

fn handle_tool_call(id: JsonValue, params: Option<&JsonValue>) -> JsonValue {
    let Some(params) = params else {
        return jsonrpc_error(id, -32602, "missing params");
    };
    let name = params.get("name").and_then(|v| v.as_str()).unwrap_or("");
    let args = params.get("arguments");
    let solver = match args.and_then(|a| a.get("solver")).and_then(|v| v.as_str()) {
        Some("z3") => SolverMode::Z3,
        Some("auto") => SolverMode::Auto,
        _ => SolverMode::Builtin,
    };

    let res = match name {
        "fang_check" => call_check(args, solver),
        "fang_test" => call_test(args, solver),
        "fang_run" => call_run(args, solver),
        "fang_explain" => call_explain(args, solver),
        "fang_verify_fn" => call_verify_fn(args, solver),
        "fang_stdlib_docs" => call_stdlib_docs(args),
        "fang_build" => call_build(args, solver),
        "fang_repair" => call_repair(args, solver),
        "fang_witness" => call_witness(args, solver),
        "fang_cert" => call_cert(args, solver),
        "fang_bindgen" => call_bindgen(args, solver),
        "fang_eval" => call_eval(),
        "fang_loop" => call_loop(args),
        _ => return jsonrpc_error(id, -32602, &format!("unknown tool: {}", name)),
    };
    jsonrpc_ok(id, res)
}

pub(crate) fn load_from_args(
    args: Option<&JsonValue>,
) -> Result<(Vec<(String, String)>, crate::ast::CheckedProgram), JsonValue> {
    if let Some(src) = args.and_then(|a| a.get("source")).and_then(|v| v.as_str()) {
        let files = vec![("<source>".to_string(), src.to_string())];
        match check_source(src) {
            Ok(checked) => Ok((files, checked)),
            Err(diags) => Err(tool_result(diags_to_json(&files, &diags).to_json(), true)),
        }
    } else if let Some(file) = args.and_then(|a| a.get("file")).and_then(|v| v.as_str()) {
        let loaded = match load_program_from_file(Path::new(file)) {
            Ok(l) => l,
            Err(diags) => {
                let files = vec![(file.to_string(), String::new())];
                return Err(tool_result(diags_to_json(&files, &diags).to_json(), true));
            }
        };
        match typecheck::typecheck(loaded.program) {
            Ok(checked) => Ok((loaded.files, checked)),
            Err(diags) => Err(tool_result(diags_to_json(&loaded.files, &diags).to_json(), true)),
        }
    } else {
        Err(tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str("provide either 'source' or 'file'".into())),
            ])
            .to_json(),
            true,
        ))
    }
}

fn call_check(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let (files, checked) = match load_from_args(args) {
        Ok(x) => x,
        Err(e) => return e,
    };
    let report = verify_program(&checked, solver);
    let ok = report.is_ok();
    tool_result(report_to_json(&files, &report).to_json(), !ok)
}

fn call_test(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let (files, checked) = match load_from_args(args) {
        Ok(x) => x,
        Err(e) => return e,
    };
    let report = verify_program(&checked, solver);
    if !report.is_ok() {
        return tool_result(report_to_json(&files, &report).to_json(), true);
    }
    let test_results = interp::run_tests(&checked);
    let all_ok = test_results.iter().all(|(_, r)| r.is_ok());
    let tests_json: Vec<JsonValue> = test_results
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
    let payload = JsonValue::obj(vec![
        ("ok", JsonValue::Bool(all_ok)),
        ("verification", report_to_json(&files, &report)),
        ("tests", JsonValue::Array(tests_json)),
    ]);
    tool_result(payload.to_json(), !all_ok)
}

fn call_run(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let (files, checked) = match load_from_args(args) {
        Ok(x) => x,
        Err(e) => return e,
    };
    let report = verify_program(&checked, solver);
    if !report.is_ok() {
        return tool_result(report_to_json(&files, &report).to_json(), true);
    }
    match interp::run_main(&checked) {
        Ok(lines) => {
            let payload = JsonValue::obj(vec![
                ("ok", JsonValue::Bool(true)),
                (
                    "stdout",
                    JsonValue::Array(lines.into_iter().map(JsonValue::Str).collect()),
                ),
            ]);
            tool_result(payload.to_json(), false)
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

fn call_explain(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let (files, checked) = match load_from_args(args) {
        Ok(x) => x,
        Err(e) => return e,
    };
    let report = verify_program(&checked, solver);
    let fns: Vec<JsonValue> = checked
        .program
        .functions
        .iter()
        .map(|f| {
            let params: Vec<String> = f
                .params
                .iter()
                .map(|p| format!("{}: {}", p.name, p.ty))
                .collect();
            JsonValue::obj(vec![
                ("name", JsonValue::Str(f.name.clone())),
                (
                    "signature",
                    JsonValue::Str(format!(
                        "fn {}({}) -> {}",
                        f.name,
                        params.join(", "),
                        f.ret_type
                    )),
                ),
                ("requires_count", JsonValue::Int(f.requires.len() as i64)),
                ("ensures_count", JsonValue::Int(f.ensures.len() as i64)),
            ])
        })
        .collect();
    let payload = JsonValue::obj(vec![
        ("ok", JsonValue::Bool(report.is_ok())),
        ("verification", report_to_json(&files, &report)),
        (
            "structs",
            JsonValue::Array(
                checked
                    .program
                    .structs
                    .iter()
                    .map(|s| JsonValue::Str(s.name.clone()))
                    .collect(),
            ),
        ),
        (
            "enums",
            JsonValue::Array(
                checked
                    .program
                    .enums
                    .iter()
                    .map(|e| JsonValue::Str(e.name.clone()))
                    .collect(),
            ),
        ),
        ("functions", JsonValue::Array(fns)),
    ]);
    tool_result(payload.to_json(), false)
}

fn call_verify_fn(args: Option<&JsonValue>, solver: SolverMode) -> JsonValue {
    let Some(fn_name) = args.and_then(|a| a.get("function")).and_then(|v| v.as_str()) else {
        return tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str("missing 'function' parameter".into())),
            ])
            .to_json(),
            true,
        );
    };
    let (files, checked) = match load_from_args(args) {
        Ok(x) => x,
        Err(e) => return e,
    };
    let vcs = crate::vcgen::generate_vcs(&checked);
    let mut proved = 0usize;
    let mut failures = Vec::new();
    for vc in vcs.into_iter().filter(|v| v.function == fn_name) {
        let outcome = crate::prover::prove_vc(&vc, solver);
        match outcome {
            crate::prover::ProofOutcome::Proved => proved += 1,
            other => failures.push(crate::FailedVc { vc, outcome: other }),
        }
    }
    let failed = failures
        .iter()
        .filter(|f| matches!(f.outcome, crate::prover::ProofOutcome::Refuted { .. }))
        .count();
    let unknown = failures.len() - failed;
    let report = crate::VerificationReport {
        functions: Vec::new(),
        total_vcs: proved + failures.len(),
        proved,
        failed,
        unknown,
        failures,
        warnings: Vec::new(),
        elapsed_ms: 0,
    };
    let ok = report.is_ok();
    tool_result(report_to_json(&files, &report).to_json(), !ok)
}

fn call_stdlib_docs(args: Option<&JsonValue>) -> JsonValue {
    if let Some(m) = args.and_then(|a| a.get("module")).and_then(|v| v.as_str()) {
        if let Some(src) = crate::stdlib::lookup(m) {
            return tool_result(
                JsonValue::obj(vec![
                    ("module", JsonValue::Str(m.into())),
                    ("source", JsonValue::Str(src.into())),
                ])
                .to_json(),
                false,
            );
        }
        return tool_result(
            JsonValue::obj(vec![
                ("ok", JsonValue::Bool(false)),
                ("error", JsonValue::Str(format!("unknown stdlib module '{}'", m))),
            ])
            .to_json(),
            true,
        );
    }
    let mods: Vec<JsonValue> = crate::stdlib::list_modules()
        .iter()
        .map(|m| {
            JsonValue::obj(vec![
                ("module", JsonValue::Str((*m).into())),
                (
                    "source",
                    JsonValue::Str(crate::stdlib::lookup(m).unwrap_or("").into()),
                ),
            ])
        })
        .collect();
    tool_result(
        JsonValue::obj(vec![("modules", JsonValue::Array(mods))]).to_json(),
        false,
    )
}
