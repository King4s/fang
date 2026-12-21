use std::fs;
use std::path::{Path, PathBuf};

use fang::ast::CheckedProgram;
use fang::backend::detect_installed_targets;
use fang::json::JsonValue;
use fang::mcp::run_mcp_server;
use fang::prover::SolverMode;
use fang::{verify_program, FnStatus, VerificationReport};

use crate::{load_checked, parse_format, parse_solver};

const VERSION: &str = env!("CARGO_PKG_VERSION");

pub fn print_help() {
    println!(
        "fang {} — Cross-platform, multi-agent verified systems language (inspired by Rattle)

USAGE:
    fang check       [file.fg] [--cache] [--format text|json] [--solver builtin|z3|auto] [--emit-smt] [--verbose]
    fang repair      <file.fg> [--apply] [--format text|json] [--solver builtin|z3|auto]
    fang cert        <file.fg> [-o <cert.json>] [--solver builtin|z3|auto]
    fang cert        --verify <cert.json>
    fang batch                 Run high-throughput NDJSON batch worker on stdio
    fang test        [file.fg] [--interp] [--format text|json] [--solver builtin|z3|auto]
    fang explain     [file.fg] [--format text|json] [--solver builtin|z3|auto]
    fang build       [file.fg] [-o <out>] [--backend rust|c] [--emit-c] [--release] [--target <triple>]
                               [--unproved] [--emit-rs] [--emit-smt] [--solver builtin|z3|auto]
    fang run         [file.fg] [--interp] [--release] [--unproved] [--solver builtin|z3|auto]
    fang bindgen     <file.fg> --lang c|ts|js|python|go|rust|schema [-o <dir>]
    fang lsp                   Start headless stdio Language Server
    fang mcp                   Start built-in stdio MCP server (10 tools for any AI)
    fang doctor                Check local toolchain (rustc, wasm32, z3, gcc/clang)
    fang agent-setup [dir]     Generate universal AI configs (AGENTS/CLAUDE/GEMINI, .mcp.json, SKILL.md)
    fang init        <dir>     Scaffold a new Fang project
    fang targets               List installed rustc targets
    fang --version
    fang --help",
        VERSION
    );
}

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

pub fn cmd_lsp() -> i32 {
    if let Err(e) = fang::lsp::run_lsp_server() {
        eprintln!("lsp error: {}", e);
        1
    } else {
        0
    }
}

pub fn cmd_doctor() -> i32 {
    use std::process::Command;
    println!("Fang {} toolchain doctor:", VERSION);
    let check_tool = |cmd: &str, args: &[&str], label: &str| {
        match Command::new(cmd).args(args).output() {
            Ok(o) if o.status.success() => {
                let first = String::from_utf8_lossy(&o.stdout)
                    .lines()
                    .next()
                    .unwrap_or("ok")
                    .trim()
                    .to_string();
                println!("  [OK     ] {:<14} {}", label, first);
            }
            _ => println!("  [MISSING] {:<14} (optional)", label),
        }
    };
    check_tool("rustc", &["--version"], "rustc");
    check_tool("z3", &["--version"], "z3");
    check_tool("gcc", &["--version"], "gcc");
    check_tool("clang", &["--version"], "clang");
    let targets = detect_installed_targets();
    let has_wasm = targets.iter().any(|t| t == "wasm32-unknown-unknown");
    if has_wasm {
        println!("  [OK     ] {:<14} wasm32-unknown-unknown installed", "wasm32");
    } else {
        println!("  [MISSING] {:<14} run: rustup target add wasm32-unknown-unknown", "wasm32");
    }
    println!("  [OK     ] {:<14} {} modules embedded", "stdlib", fang::stdlib::list_modules().len());
    0
}

pub fn cmd_bindgen(args: &[String]) -> i32 {
    let mut file: Option<PathBuf> = None;
    let mut lang: Option<String> = None;
    let mut out_dir: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lang" => {
                i += 1;
                lang = args.get(i).cloned();
            }
            "-o" | "--output" => {
                i += 1;
                out_dir = args.get(i).map(PathBuf::from);
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
                return 1;
            }
            p => file = Some(PathBuf::from(p)),
        }
        i += 1;
    }

    let Some(lang) = lang else {
        eprintln!("error: missing --lang (c, ts, python, or rust)");
        return 1;
    };
    let Ok((entry, files, checked)) = load_checked(file.as_deref(), false) else {
        return 1;
    };
    let report = verify_program(&checked, SolverMode::Builtin);
    if !report.is_ok() {
        for f in &report.failures {
            eprintln!("error: verification failed in '{}' [{}]: {}", f.vc.function, f.vc.kind, f.vc.description);
        }
        let _ = files;
        return 1;
    }
    let out = out_dir.unwrap_or_else(|| PathBuf::from("fang_bindings"));
    match fang::bindgen::generate_bindings(&checked, &entry, &lang, &out) {
        Ok(paths) => {
            println!("Generated {} verified binding(s) for '{}':", paths.len(), lang);
            for p in paths {
                println!("  - {}", p.display());
            }
            0
        }
        Err(e) => {
            eprintln!("error: {}", e);
            1
        }
    }
}

pub fn cmd_mcp() -> i32 {
    if let Err(e) = run_mcp_server() {
        eprintln!("mcp error: {}", e);
        1
    } else {
        0
    }
}

pub fn cmd_explain(args: &[String]) -> i32 {
    let mut file: Option<PathBuf> = None;
    let mut solver = SolverMode::Builtin;
    let mut json_mode = false;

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
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{}'", flag);
                return 1;
            }
            path => file = Some(PathBuf::from(path)),
        }
        i += 1;
    }

    let Ok((entry, _files, checked)) = load_checked(file.as_deref(), json_mode) else {
        return 1;
    };
    let report = verify_program(&checked, solver);
    if json_mode {
        println!("{}", explain_program_json(&entry, &checked, &report).to_json());
    } else {
        print!("{}", explain_program_text(&entry, &checked, &report));
    }
    0
}

pub fn explain_program_json(
    entry: &Path,
    checked: &CheckedProgram,
    report: &VerificationReport,
) -> JsonValue {
    let structs: Vec<JsonValue> = checked
        .program
        .structs
        .iter()
        .map(|s| {
            JsonValue::obj(vec![
                ("name", JsonValue::Str(s.name.clone())),
                (
                    "fields",
                    JsonValue::Array(
                        s.fields
                            .iter()
                            .map(|f| JsonValue::Str(format!("{}: {}", f.name, f.ty)))
                            .collect(),
                    ),
                ),
            ])
        })
        .collect();
    let enums: Vec<JsonValue> = checked
        .program
        .enums
        .iter()
        .map(|e| {
            JsonValue::obj(vec![
                ("name", JsonValue::Str(e.name.clone())),
                (
                    "variants",
                    JsonValue::Array(
                        e.variants
                            .iter()
                            .map(|v| match &v.payload {
                                Some(t) => JsonValue::Str(format!("{}({})", v.name, t)),
                                None => JsonValue::Str(v.name.clone()),
                            })
                            .collect(),
                    ),
                ),
            ])
        })
        .collect();
    let fns: Vec<JsonValue> = checked
        .program
        .functions
        .iter()
        .map(|f| {
            let status = report
                .functions
                .iter()
                .find(|r| r.name == f.name)
                .map(|r| match r.status {
                    FnStatus::Verified => "verified",
                    FnStatus::Failed => "failed",
                    FnStatus::Trusted => "trusted",
                    FnStatus::Unproved => "unproved",
                })
                .unwrap_or("unknown");
            let sig_params: Vec<String> = f
                .params
                .iter()
                .map(|p| format!("{}: {}", p.name, p.ty))
                .collect();
            let mut attrs = Vec::new();
            if f.attrs.total { attrs.push(JsonValue::Str("total".into())); }
            if f.attrs.test { attrs.push(JsonValue::Str("test".into())); }
            if f.attrs.trusted { attrs.push(JsonValue::Str("trusted".into())); }
            if f.attrs.unproved { attrs.push(JsonValue::Str("unproved".into())); }
            JsonValue::obj(vec![
                ("name", JsonValue::Str(f.name.clone())),
                (
                    "signature",
                    JsonValue::Str(format!(
                        "fn {}({}) -> {}",
                        f.name,
                        sig_params.join(", "),
                        f.ret_type
                    )),
                ),
                ("status", JsonValue::Str(status.into())),
                ("attrs", JsonValue::Array(attrs)),
                ("requires_count", JsonValue::Int(f.requires.len() as i64)),
                ("ensures_count", JsonValue::Int(f.ensures.len() as i64)),
            ])
        })
        .collect();
    JsonValue::obj(vec![
        ("entry", JsonValue::Str(entry.display().to_string())),
        ("ok", JsonValue::Bool(report.is_ok())),
        ("proved", JsonValue::Int(report.proved as i64)),
        ("total_vcs", JsonValue::Int(report.total_vcs as i64)),
        ("structs", JsonValue::Array(structs)),
        ("enums", JsonValue::Array(enums)),
        ("functions", JsonValue::Array(fns)),
    ])
}

pub fn explain_program_text(
    entry: &Path,
    checked: &CheckedProgram,
    report: &VerificationReport,
) -> String {
    let mut out = format!("Program: {}\n", entry.display());
    out.push_str(&format!(
        "Verification: {}/{} VCs proved ({} failed, {} unknown)\n",
        report.proved, report.total_vcs, report.failed, report.unknown
    ));
    if !checked.program.structs.is_empty() {
        out.push_str("\nStructs:\n");
        for s in &checked.program.structs {
            let flds: Vec<String> = s
                .fields
                .iter()
                .map(|f| format!("{}: {}", f.name, f.ty))
                .collect();
            out.push_str(&format!("  struct {} {{ {} }}\n", s.name, flds.join(", ")));
        }
    }
    if !checked.program.enums.is_empty() {
        out.push_str("\nEnums:\n");
        for e in &checked.program.enums {
            let vs: Vec<String> = e
                .variants
                .iter()
                .map(|v| match &v.payload {
                    Some(t) => format!("{}({})", v.name, t),
                    None => v.name.clone(),
                })
                .collect();
            out.push_str(&format!("  enum {} {{ {} }}\n", e.name, vs.join(", ")));
        }
    }
    out.push_str("\nFunctions:\n");
    for f in &checked.program.functions {
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, p.ty))
            .collect();
        let st = report
            .functions
            .iter()
            .find(|r| r.name == f.name)
            .map(|r| match r.status {
                FnStatus::Verified => "PASS",
                FnStatus::Failed => "FAIL",
                FnStatus::Trusted => "TRUSTED",
                FnStatus::Unproved => "UNPROVED",
            })
            .unwrap_or("?");
        out.push_str(&format!(
            "  [{:<8}] fn {}({}) -> {} (requires: {}, ensures: {})\n",
            st,
            f.name,
            params.join(", "),
            f.ret_type,
            f.requires.len(),
            f.ensures.len()
        ));
    }
    out
}

pub fn cmd_agent_setup(args: &[String]) -> i32 {
    let root = args
        .first()
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    let skill_dir = root.join("skills").join("fang");
    if let Err(e) = fs::create_dir_all(&skill_dir) {
        eprintln!("error: failed to create '{}': {}", skill_dir.display(), e);
        return 1;
    }
    let universal = "# Fang Multi-Agent Guide (Headless / Pure AI)\n\n\
Use `fang` to write, formally verify, test, explain, and export safe `.fg` code on Windows, Linux, macOS, and WASM.\n\n\
## Commands (for any AI agent)\n\
- `fang check [file.fg] --cache --format json` — incremental JSON proof results, counterexamples, and `fix_hint`.\n\
- `fang repair <file.fg> [--apply] --format json` — auto-synthesize `requires {...}` preconditions and re-verify.\n\
- `fang cert <file.fg> -o <cert.json>` / `fang cert --verify <cert.json>` — tamper-evident SHA-256 proof certificates.\n\
- `fang batch` — high-throughput NDJSON worker on stdio (zero per-request spawn overhead).\n\
- `fang test [file.fg] --format json` — verifies contracts and runs all `#[test]` functions.\n\
- `fang explain [file.fg] --format json` — summarizes structs, enums, functions, contracts, and proof status.\n\
- `fang run [file.fg]` — verifies and runs natively (or `--interp` for instant feedback).\n\
- `fang bindgen <file.fg> --lang c|ts|js|python|go|rust|schema -o <dir>` — export verified modules anywhere.\n\
- `fang build <file.fg> --backend c --emit-c` — emit portable C11 source.\n\
- `fang build [file.fg] --target wasm32-unknown-unknown` — cross-compile to WebAssembly.\n\
- `fang doctor` — check local toolchain status.\n\
- `fang lsp` — headless stdio Language Server.\n\
- `fang mcp` — built-in stdio MCP server (10 tools: `fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`, `fang_repair`, `fang_cert`, `fang_bindgen`).\n\n\
## Embedded Stdlib\n\
`std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg`, `std/io.fg`\n\n\
## MCP Config (Claude Code / Gemini / Antigravity / Codex / Cursor / Windsurf / custom)\n\
```json\n{\n  \"mcpServers\": {\n    \"fang\": {\n      \"command\": \"fang\",\n      \"args\": [\"mcp\"]\n    }\n  }\n}\n```\n";
    let mcp_json = "{\n  \"mcpServers\": {\n    \"fang\": {\n      \"command\": \"fang\",\n      \"args\": [\"mcp\"]\n    }\n  }\n}\n";
    let skill_md = "---\n\
name: fang\n\
description: Headless, zero-dependency verified systems language for AI agents. Write, auto-repair, formally verify, certify (SHA-256), test, explain, and export Fang (.fg) modules to C, TS/JS/WASM, Python, Go, Rust, or LLM tool JSON via CLI, NDJSON batch, LSP, or the 10-tool fang mcp server.\n\
---\n\n\
# Fang Language Skill (Headless / Pure AI)\n\n\
Works with **any AI agent, runtime, or OS** (Claude, Gemini, Codex, Cursor, Windsurf, custom pipelines). Versions use date-and-time CalVer (`YYYY.M.D+HHMM`).\n\n\
## Key Commands\n\n\
- `fang agent-setup [dir]` (drops `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.mcp.json`, `skills/fang/SKILL.md` into any project)\n\
- `fang check [file.fg] --cache --format json`\n\
- `fang repair <file.fg> [--apply] --format json`\n\
- `fang cert <file.fg> -o <cert.json>` / `fang cert --verify <cert.json>`\n\
- `fang batch` (NDJSON stdio worker)\n\
- `fang test [file.fg] --format json`\n\
- `fang explain [file.fg] --format json`\n\
- `fang bindgen <file.fg> --lang c|ts|js|python|go|rust|schema -o <dir>`\n\
- `fang build <file.fg> --backend c --emit-c`\n\
- `fang doctor`\n\
- `fang lsp` (headless stdio LSP server)\n\
- `fang mcp` (10 tools: `fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`, `fang_repair`, `fang_cert`, `fang_bindgen`)\n\n\
## Language & Verification Features\n\n\
- Types: `i64`, `u64`, `i32`, `u32`, `u8`, `usize`, `f64`, `bool`, `&str`, `String`, `&[T]`, `&mut [T]`, `[T; N]`, `Vec<T>`, `struct`, generic `enum`/`struct` (`Option<T>`, `Result<T, E>` + `?` operator)\n\
- Embedded stdlib: `std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg`, `std/io.fg`\n\
- Ownership & borrow checking (`E0260` use-after-move, `E0261` mutable aliasing)\n\
- Proofs: overflow, div-by-zero (int + `f64`), `sqrt_f64 >= 0`, shift bounds, slice/array/`Vec` bounds, `forall`, interval mul, mutual recursion detection\n";
    for (p, content) in [
        (root.join("AGENTS.md"), universal),
        (root.join("CLAUDE.md"), universal),
        (root.join("GEMINI.md"), universal),
        (root.join(".mcp.json"), mcp_json),
        (skill_dir.join("SKILL.md"), skill_md),
    ] {
        if let Err(e) = fs::write(&p, content) {
            eprintln!("error: failed to write '{}': {}", p.display(), e);
            return 1;
        }
    }
    println!(
        "Wrote AGENTS.md, CLAUDE.md, GEMINI.md, .mcp.json, and skills/fang/SKILL.md in {}",
        root.display()
    );
    0
}

pub fn cmd_init(args: &[String]) -> i32 {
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
        "[package]\nname = \"{}\"\nversion = \"{}\"\nentry = \"src/main.fg\"\n\n[verify]\nsolver = \"builtin\"\n",
        name, VERSION
    );
    let main_fg = r#"import "std/math.fg";

#[test]
fn test_clamp() {
    let v = clamp_i64(150, 0, 100);
    assert { 0 <= v && v <= 100 };
}

fn main() {
    println("Hello from Fang!");
    println(clamp_i64(150, 0, 100));
}
"#;
    let agents_md = "# Fang Agent Guide\n\n- Run `fang check --format json` for structured proofs + fix hints.\n- Run `fang test` to verify and execute `#[test]` functions.\n- Run `fang explain --format json` to inspect APIs and contracts.\n- Run `fang run` to build and execute natively.\n";
    for (p, content) in [
        (root.join("fang.toml"), toml),
        (src_dir.join("main.fg"), main_fg.to_string()),
        (root.join("AGENTS.md"), agents_md.to_string()),
    ] {
        if let Err(e) = fs::write(&p, content) {
            eprintln!("error: failed to write '{}': {}", p.display(), e);
            return 1;
        }
    }
    println!("Initialized Fang project in {}", root.display());
    0
}

pub fn cmd_targets() -> i32 {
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
