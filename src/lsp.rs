use std::collections::HashMap;
use std::io::{self, BufRead, Write};

use crate::json::{fix_hint, parse_json, JsonValue};
use crate::prover::{ProofOutcome, SolverMode};
use crate::{check_source, verify_program, FnStatus};

/// Run Fang's standard stdio Language Server Protocol (LSP) server for VS Code, Cursor, Windsurf, etc.
pub fn run_lsp_server() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = io::BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    let mut docs: HashMap<String, String> = HashMap::new();

    while let Some(raw) = read_lsp_message(&mut reader)? {
        let Ok(msg) = parse_json(&raw) else {
            continue;
        };
        let method = msg.get("method").and_then(|v| v.as_str()).unwrap_or("");
        let id = msg.get("id").cloned();
        let params = msg.get("params");

        match method {
            "initialize" => {
                if let Some(id) = id {
                    let resp = JsonValue::obj(vec![
                        ("jsonrpc", JsonValue::Str("2.0".into())),
                        ("id", id),
                        (
                            "result",
                            JsonValue::obj(vec![
                                (
                                    "capabilities",
                                    JsonValue::obj(vec![
                                        ("textDocumentSync", JsonValue::Int(1)),
                                        ("hoverProvider", JsonValue::Bool(true)),
                                        ("documentSymbolProvider", JsonValue::Bool(true)),
                                        (
                                            "codeLensProvider",
                                            JsonValue::obj(vec![("resolveProvider", JsonValue::Bool(false))]),
                                        ),
                                    ]),
                                ),
                                (
                                    "serverInfo",
                                    JsonValue::obj(vec![
                                        ("name", JsonValue::Str("fang-lsp".into())),
                                        ("version", JsonValue::Str(env!("CARGO_PKG_VERSION").into())),
                                    ]),
                                ),
                            ]),
                        ),
                    ]);
                    write_lsp_message(&mut writer, &resp.to_json())?;
                }
            }
            "shutdown" => {
                if let Some(id) = id {
                    let resp = JsonValue::obj(vec![
                        ("jsonrpc", JsonValue::Str("2.0".into())),
                        ("id", id),
                        ("result", JsonValue::Null),
                    ]);
                    write_lsp_message(&mut writer, &resp.to_json())?;
                }
            }
            "exit" => break,
            "textDocument/didOpen" => {
                if let Some(td) = params.and_then(|p| p.get("textDocument")) {
                    if let (Some(uri), Some(text)) = (
                        td.get("uri").and_then(|v| v.as_str()),
                        td.get("text").and_then(|v| v.as_str()),
                    ) {
                        docs.insert(uri.to_string(), text.to_string());
                        let notif = publish_diagnostics(uri, text);
                        write_lsp_message(&mut writer, &notif.to_json())?;
                    }
                }
            }
            "textDocument/didChange" => {
                if let (Some(uri), Some(changes)) = (
                    params
                        .and_then(|p| p.get("textDocument"))
                        .and_then(|t| t.get("uri"))
                        .and_then(|v| v.as_str()),
                    params.and_then(|p| p.get("contentChanges")),
                ) {
                    if let JsonValue::Array(arr) = changes {
                        if let Some(text) = arr
                            .last()
                            .and_then(|c| c.get("text"))
                            .and_then(|v| v.as_str())
                        {
                            docs.insert(uri.to_string(), text.to_string());
                            let notif = publish_diagnostics(uri, text);
                            write_lsp_message(&mut writer, &notif.to_json())?;
                        }
                    }
                }
            }
            "textDocument/didSave" => {
                if let Some(uri) = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|t| t.get("uri"))
                    .and_then(|v| v.as_str())
                {
                    if let Some(text) = docs.get(uri) {
                        let notif = publish_diagnostics(uri, text);
                        write_lsp_message(&mut writer, &notif.to_json())?;
                    }
                }
            }
            "textDocument/hover" => {
                if let Some(id) = id {
                    let uri = params
                        .and_then(|p| p.get("textDocument"))
                        .and_then(|t| t.get("uri"))
                        .and_then(|v| v.as_str())
                        .unwrap_or("");
                    let line = params
                        .and_then(|p| p.get("position"))
                        .and_then(|pos| pos.get("line"))
                        .and_then(|v| match v {
                            JsonValue::Int(n) => Some(*n as usize),
                            _ => None,
                        })
                        .unwrap_or(0);
                    let result = docs
                        .get(uri)
                        .and_then(|text| compute_hover(text, line + 1))
                        .unwrap_or(JsonValue::Null);
                    let resp = JsonValue::obj(vec![
                        ("jsonrpc", JsonValue::Str("2.0".into())),
                        ("id", id),
                        ("result", result),
                    ]);
                    write_lsp_message(&mut writer, &resp.to_json())?;
                }
            }
            "textDocument/codeLens" => {
                if let Some(id) = id {
                    let uri = params
                        .and_then(|p| p.get("textDocument"))
                        .and_then(|t| t.get("uri"))
                        .and_then(|v| v.as_str())
                        .unwrap_or("");
                    let lenses = docs
                        .get(uri)
                        .map(|text| compute_code_lenses(text))
                        .unwrap_or_else(|| JsonValue::Array(Vec::new()));
                    let resp = JsonValue::obj(vec![
                        ("jsonrpc", JsonValue::Str("2.0".into())),
                        ("id", id),
                        ("result", lenses),
                    ]);
                    write_lsp_message(&mut writer, &resp.to_json())?;
                }
            }
            "textDocument/documentSymbol" => {
                if let Some(id) = id {
                    let uri = params
                        .and_then(|p| p.get("textDocument"))
                        .and_then(|t| t.get("uri"))
                        .and_then(|v| v.as_str())
                        .unwrap_or("");
                    let symbols = docs
                        .get(uri)
                        .map(|text| document_symbols(text))
                        .unwrap_or_else(|| JsonValue::Array(Vec::new()));
                    let resp = JsonValue::obj(vec![
                        ("jsonrpc", JsonValue::Str("2.0".into())),
                        ("id", id),
                        ("result", symbols),
                    ]);
                    write_lsp_message(&mut writer, &resp.to_json())?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<String>, String> {
    let mut content_length: Option<usize> = None;
    loop {
        let mut header = String::new();
        let n = reader.read_line(&mut header).map_err(|e| e.to_string())?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = header.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
            content_length = rest.trim().parse::<usize>().ok();
        }
    }
    let len = content_length.ok_or("missing Content-Length header in LSP message")?;
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf).map_err(|e| e.to_string())?;
    String::from_utf8(buf).map(Some).map_err(|e| e.to_string())
}

fn write_lsp_message<W: Write>(writer: &mut W, body: &str) -> Result<(), String> {
    let header = format!("Content-Length: {}\r\n\r\n", body.len());
    writer
        .write_all(header.as_bytes())
        .and_then(|_| writer.write_all(body.as_bytes()))
        .and_then(|_| writer.flush())
        .map_err(|e| e.to_string())
}

fn publish_diagnostics(uri: &str, text: &str) -> JsonValue {
    let mut items = Vec::new();
    match check_source(text) {
        Err(diags) => {
            for d in diags {
                let line = d.span.line.saturating_sub(1) as i64;
                let col = d.span.col.saturating_sub(1) as i64;
                let end_col = col + (d.span.len.max(1) as i64);
                items.push(lsp_diag(line, col, end_col, 1, d.code, &d.message));
            }
        }
        Ok(checked) => {
            let report = verify_program(&checked, SolverMode::Builtin);
            for f in &report.failures {
                let line = f.vc.span.line.saturating_sub(1) as i64;
                let col = f.vc.span.col.saturating_sub(1) as i64;
                let end_col = col + (f.vc.span.len.max(1) as i64);
                let detail = match &f.outcome {
                    ProofOutcome::Refuted { counterexample } if !counterexample.is_empty() => {
                        let ce: Vec<String> = counterexample
                            .iter()
                            .map(|(k, v)| format!("{}={}", k, v))
                            .collect();
                        format!("{} (counterexample: {})", f.vc.description, ce.join(", "))
                    }
                    ProofOutcome::Unknown { reason } => {
                        format!("{} ({})", f.vc.description, reason)
                    }
                    _ => f.vc.description.clone(),
                };
                let msg = format!("[{}] {} | hint: {}", f.vc.kind, detail, fix_hint(&f.vc));
                items.push(lsp_diag(line, col, end_col, 1, "E0300", &msg));
            }
        }
    }
    JsonValue::obj(vec![
        ("jsonrpc", JsonValue::Str("2.0".into())),
        ("method", JsonValue::Str("textDocument/publishDiagnostics".into())),
        (
            "params",
            JsonValue::obj(vec![
                ("uri", JsonValue::Str(uri.into())),
                ("diagnostics", JsonValue::Array(items)),
            ]),
        ),
    ])
}

fn lsp_diag(line: i64, col: i64, end_col: i64, severity: i64, code: &str, message: &str) -> JsonValue {
    JsonValue::obj(vec![
        (
            "range",
            JsonValue::obj(vec![
                ("start", JsonValue::obj(vec![("line", JsonValue::Int(line)), ("character", JsonValue::Int(col))])),
                ("end", JsonValue::obj(vec![("line", JsonValue::Int(line)), ("character", JsonValue::Int(end_col))])),
            ]),
        ),
        ("severity", JsonValue::Int(severity)),
        ("code", JsonValue::Str(code.into())),
        ("source", JsonValue::Str("fang".into())),
        ("message", JsonValue::Str(message.into())),
    ])
}

/// Compute inline LSP proof CodeLens annotations for every function in `text`.
pub fn compute_code_lenses(text: &str) -> JsonValue {
    let Ok(checked) = check_source(text) else {
        return JsonValue::Array(Vec::new());
    };
    let report = verify_program(&checked, SolverMode::Builtin);
    let mut lenses = Vec::new();
    for f in &checked.program.functions {
        let line = f.span.line.saturating_sub(1) as i64;
        let mut tags = Vec::new();
        if f.attrs.total { tags.push("total"); }
        if f.attrs.pure { tags.push("pure"); }
        if f.attrs.no_alloc { tags.push("no_alloc"); }
        if f.attrs.no_recursion { tags.push("no_recursion"); }
        let suffix = if tags.is_empty() {
            String::new()
        } else {
            format!(" [{}]", tags.join(", "))
        };
        let title = if f.attrs.prop_test {
            "◈ #[prop_test]".to_string()
        } else {
            report
                .functions
                .iter()
                .find(|r| r.name == f.name)
                .map(|r| match r.status {
                    FnStatus::Trusted => "⚠ #[trusted] axiom".to_string(),
                    FnStatus::Unproved => "○ #[unproved]".to_string(),
                    FnStatus::Verified => format!("✓ {}/{} VCs proved{}", r.proved, r.proved, suffix),
                    FnStatus::Failed => format!(
                        "✗ {}/{} VCs proved ({} failed, {} unknown){}",
                        r.proved,
                        r.proved + r.failed + r.unknown,
                        r.failed,
                        r.unknown,
                        suffix
                    ),
                })
                .unwrap_or_else(|| "○ unverified".to_string())
        };
        lenses.push(JsonValue::obj(vec![
            (
                "range",
                JsonValue::obj(vec![
                    ("start", JsonValue::obj(vec![("line", JsonValue::Int(line)), ("character", JsonValue::Int(0))])),
                    ("end", JsonValue::obj(vec![("line", JsonValue::Int(line)), ("character", JsonValue::Int(f.name.len() as i64))])),
                ]),
            ),
            (
                "command",
                JsonValue::obj(vec![
                    ("title", JsonValue::Str(title)),
                    ("command", JsonValue::Str("fang.verifyFunction".into())),
                    ("arguments", JsonValue::Array(vec![JsonValue::Str(f.name.clone())])),
                ]),
            ),
        ]));
    }
    JsonValue::Array(lenses)
}

/// Compute enriched LSP hover markdown (signature, attributes, effects, contract counts, proof status).
pub fn compute_hover(text: &str, one_based_line: usize) -> Option<JsonValue> {
    let checked = check_source(text).ok()?;
    let report = verify_program(&checked, SolverMode::Builtin);
    let effects = crate::effects::infer_program_effects(&checked.program);
    for f in &checked.program.functions {
        if f.span.line == one_based_line {
            let st = report
                .functions
                .iter()
                .find(|r| r.name == f.name)
                .map(|r| match r.status {
                    FnStatus::Verified => format!("PASS ({} VCs proved)", r.proved),
                    FnStatus::Failed => format!("FAIL ({} failed, {} unknown)", r.failed, r.unknown),
                    FnStatus::Trusted => "TRUSTED (axiom)".into(),
                    FnStatus::Unproved => "UNPROVED".into(),
                })
                .unwrap_or_default();
            let mut attrs = Vec::new();
            if f.attrs.total { attrs.push("#[total]"); }
            if f.attrs.pure { attrs.push("#[pure]"); }
            if f.attrs.no_alloc { attrs.push("#[no_alloc]"); }
            if f.attrs.no_recursion { attrs.push("#[no_recursion]"); }
            if f.attrs.prop_test { attrs.push("#[prop_test]"); }
            if f.attrs.trusted { attrs.push("#[trusted]"); }
            if f.attrs.unproved { attrs.push("#[unproved]"); }
            let eff_str = effects
                .get(&f.name)
                .filter(|s| !s.is_empty())
                .map(|s| s.iter().map(|e| e.as_str()).collect::<Vec<_>>().join(", "))
                .unwrap_or_else(|| "pure".into());
            let params: Vec<String> = f.params.iter().map(|p| format!("{}: {}", p.name, p.ty)).collect();
            let attr_line = if attrs.is_empty() { String::new() } else { format!("{}\n", attrs.join(" ")) };
            let md = format!(
                "```fang\n{}fn {}({}) -> {}\n```\n**Fang verification**: {}\n**Effects**: {} · **Contracts**: {} requires, {} ensures",
                attr_line,
                f.name,
                params.join(", "),
                f.ret_type,
                st,
                eff_str,
                f.requires.len(),
                f.ensures.len()
            );
            return Some(JsonValue::obj(vec![(
                "contents",
                JsonValue::obj(vec![
                    ("kind", JsonValue::Str("markdown".into())),
                    ("value", JsonValue::Str(md)),
                ]),
            )]));
        }
    }
    None
}

fn document_symbols(text: &str) -> JsonValue {
    let Ok(checked) = check_source(text) else {
        return JsonValue::Array(Vec::new());
    };
    let mut syms = Vec::new();
    for f in &checked.program.functions {
        let line = f.span.line.saturating_sub(1) as i64;
        syms.push(JsonValue::obj(vec![
            ("name", JsonValue::Str(f.name.clone())),
            ("kind", JsonValue::Int(12)), // Function
            (
                "location",
                JsonValue::obj(vec![
                    ("uri", JsonValue::Str("".into())),
                    (
                        "range",
                        JsonValue::obj(vec![
                            ("start", JsonValue::obj(vec![("line", JsonValue::Int(line)), ("character", JsonValue::Int(0))])),
                            ("end", JsonValue::obj(vec![("line", JsonValue::Int(line)), ("character", JsonValue::Int(f.name.len() as i64))])),
                        ]),
                    ),
                ]),
            ),
        ]));
    }
    JsonValue::Array(syms)
}
