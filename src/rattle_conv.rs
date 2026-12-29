use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::{BinOp, Expr, ExprKind, Type, UnOp};
use crate::json::JsonValue;
use crate::prover::SolverMode;
use crate::rattle_rt::{
    audit_rattle_path, audit_to_json, audit_to_sarif, collect_rattle_files, format_audit_text,
    format_inspect_text, inspect_to_json, parse_antt_source, parse_rt_source, AnttFileSummary,
    RtFileSummary,
};
use crate::{check_source, verify_program};

#[derive(Debug, Clone)]
pub struct RtConversionResult {
    pub fang_source: String,
    pub converted_fns: Vec<String>,
    pub partial_fns: Vec<String>,
    pub warnings: Vec<String>,
    pub antt_specs_loaded: usize,
}

impl RtConversionResult {
    pub fn to_json(&self) -> JsonValue {
        let strs = |vs: &[String]| JsonValue::Array(vs.iter().map(|s| JsonValue::Str(s.clone())).collect());
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(self.partial_fns.is_empty())),
            ("converted_fns", strs(&self.converted_fns)),
            ("partial_fns", strs(&self.partial_fns)),
            ("warnings", strs(&self.warnings)),
            ("antt_specs_loaded", JsonValue::Int(self.antt_specs_loaded as i64)),
            ("fang_source", JsonValue::Str(self.fang_source.clone())),
        ])
    }
}

#[derive(Debug, Clone)]
pub struct AnttFileCheck {
    pub file: String,
    pub status: String,
    pub exit_code: Option<i32>,
    pub axioms: usize,
    pub holes: usize,
    pub output: String,
}

#[derive(Debug, Clone)]
pub struct AnttCheckReport {
    pub antt_installed: bool,
    pub antt_bin: String,
    pub files: Vec<AnttFileCheck>,
    pub note: String,
    pub ok: bool,
}

impl AnttCheckReport {
    pub fn to_json(&self) -> JsonValue {
        let items = JsonValue::Array(self.files.iter().map(|f| JsonValue::obj(vec![
            ("file", JsonValue::Str(f.file.clone())),
            ("status", JsonValue::Str(f.status.clone())),
            ("exit_code", f.exit_code.map(|c| JsonValue::Int(c as i64)).unwrap_or(JsonValue::Null)),
            ("axioms", JsonValue::Int(f.axioms as i64)),
            ("holes", JsonValue::Int(f.holes as i64)),
            ("output", JsonValue::Str(f.output.clone())),
        ])).collect());
        JsonValue::obj(vec![
            ("ok", JsonValue::Bool(self.ok)),
            ("antt_installed", JsonValue::Bool(self.antt_installed)),
            ("antt_bin", JsonValue::Str(self.antt_bin.clone())),
            ("note", JsonValue::Str(self.note.clone())),
            ("files", items),
        ])
    }

    pub fn format_text(&self) -> String {
        let mut s = format!("AnTT Proof Check (bin='{}', installed={}):\n", self.antt_bin, self.antt_installed);
        for f in &self.files {
            s.push_str(&format!(
                "  [{:<20}] {} (axioms={}, holes={})\n",
                f.status, f.file, f.axioms, f.holes
            ));
            if !f.output.trim().is_empty() {
                for l in f.output.lines().take(5) {
                    s.push_str(&format!("    {}\n", l));
                }
            }
        }
        s.push_str(&format!("Note: {}\n", self.note));
        s
    }
}

fn collect_simple_abbrevs(specs: &[AnttFileSummary]) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for spec in specs {
        for d in &spec.decls {
            if d.kind == "abbrev" {
                // Only inline zero-arg scalar/expression abbrevs like `abbrev pub limit = 100`.
                if let Some((lhs, rhs)) = d.signature.split_once(" = ") {
                    let parts: Vec<&str> = lhs.split_whitespace().collect();
                    if let Some(last) = parts.last() {
                        let rhs_t = rhs.trim();
                        if !rhs_t.contains('λ') && !rhs_t.contains("→") && !rhs_t.contains("Type") {
                            map.insert((*last).to_string(), rhs_t.to_string());
                        }
                    }
                }
            }
        }
    }
    map
}

fn translate_contract_expr(expr: &str, abbrevs: &BTreeMap<String, String>, warnings: &mut Vec<String>, fn_name: &str) -> (String, bool) {
    let mut out = expr.to_string();
    let mut partial = false;

    for (k, v) in abbrevs {
        let needle = format!("specs.{}", k);
        if out.contains(&needle) {
            out = out.replace(&needle, v);
        }
    }

    // Translate AnTT Unicode operators to Fang ASCII operators.
    out = out
        .replace('≡', "==")
        .replace('≠', "!=")
        .replace('≤', "<=")
        .replace('≥', ">=")
        .replace('∧', "&&")
        .replace('∨', "||")
        .replace('¬', "!");

    // Translate AnTT `length x` -> Fang `x.len()`.
    out = rewrite_length_calls(&out);

    let unsupported = [
        ("λ", "lambda binder in AnTT contract"),
        ("×", "dependent product (Σ/×) in contract"),
        ("ℕ", "mathematical natural number type ℕ"),
        ("→", "dependent implication/arrow in contract"),
        ("specs.", "unresolved higher-order specs.* predicate"),
        (".old", "stateful .old reference snapshot"),
        (".new", "stateful .new reference snapshot"),
    ];
    for (pat, desc) in unsupported {
        if out.contains(pat) {
            warnings.push(format!("fn '{}': {} requires manual porting or AnTT checking", fn_name, desc));
            partial = true;
        }
    }
    (out, partial)
}

fn rewrite_length_calls(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let rest: String = chars[i..].iter().collect();
        if rest.starts_with("length ") && (i == 0 || !chars[i - 1].is_alphanumeric()) {
            let mut j = i + 7;
            while j < chars.len() && chars[j].is_whitespace() { j += 1; }
            let start = j;
            while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_' || chars[j] == '.') { j += 1; }
            if j > start {
                let arg: String = chars[start..j].iter().collect();
                out.push_str(&format!("{}.len()", arg));
                i = j;
                continue;
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// Honestly convert a parsed Rattle `.rt` file into Fang `.fg` source without silently dropping contracts.
pub fn convert_rt_to_fg(rt: &RtFileSummary, antt_specs: &[AnttFileSummary]) -> RtConversionResult {
    let abbrevs = collect_simple_abbrevs(antt_specs);
    let mut out = String::from("// Converted from Anthropic Rattle (.rt) by Fang\n\n");
    let mut converted_fns = Vec::new();
    let mut partial_fns = Vec::new();
    let mut warnings = Vec::new();

    for f in &rt.functions {
        let mut is_partial = false;
        if let Some(ref w) = f.where_clause {
            if w.contains("Fn") || w.contains("Sync") || w.contains("Send") {
                warnings.push(format!("fn '{}': Rust trait bound `where {}` not supported in Fang", f.name, w));
                is_partial = true;
            }
        }
        if !f.generics.is_empty() {
            warnings.push(format!("fn '{}': generic signature '{}' may require monomorphization in Fang", f.name, f.generics));
            is_partial = true;
        }
        if f.body.contains("std::thread") || f.body.contains("thread::join") {
            warnings.push(format!("fn '{}': concurrency primitive (`thread`) not supported in Fang", f.name));
            is_partial = true;
        }
        if f.body.contains("move ||") || f.body.contains("while let") || f.body.contains("vec![") {
            warnings.push(format!("fn '{}': closure/while-let/vec! macro requires manual porting to Fang", f.name));
            is_partial = true;
        }

        let mut fg_contracts = Vec::new();
        for c in &f.contracts {
            if c.kind == "panics_only_if" {
                warnings.push(format!("fn '{}': `panics_only_if` contract has no direct Fang equivalent (preserved as comment)", f.name));
                is_partial = true;
                fg_contracts.push(format!("    // RATTLE panics_only_if {{ {} }}", c.expr.replace('\n', " ")));
                continue;
            }
            if c.name.as_deref() == Some("suffices") || c.name.as_deref() == Some("shrinks") {
                warnings.push(format!("fn '{}': Rattle `{} {}` clause requires AnTT or manual Fang loop invariant", f.name, c.kind, c.name.as_deref().unwrap_or("")));
                is_partial = true;
                fg_contracts.push(format!("    // RATTLE {} {} {{ {} }}", c.kind, c.name.as_deref().unwrap_or(""), c.expr.replace('\n', " ")));
                continue;
            }
            let (translated, c_partial) = translate_contract_expr(&c.expr, &abbrevs, &mut warnings, &f.name);
            if c_partial {
                is_partial = true;
                fg_contracts.push(format!("    // RATTLE {} {{ {} }}", c.kind, c.expr.replace('\n', " ")));
            } else {
                fg_contracts.push(format!("    {} {{ {} }}", c.kind, translated));
            }
        }

        let has_total = f.attrs.iter().any(|a| a.contains("never_panics") || a.contains("total"));
        if is_partial {
            out.push_str(&format!("// PARTIAL PORT (check with AnTT or complete manually): {}\n", f.name));
            if has_total { out.push_str("// #[total]\n"); }
            let vis = if f.is_pub { "pub " } else { "" };
            let ret = f.ret_type.as_ref().map(|r| format!(" -> {}", r)).unwrap_or_default();
            out.push_str(&format!("// {}fn {}{}({}){}\n", vis, f.name, f.generics, f.params, ret));
            for c in &fg_contracts {
                out.push_str(&format!("// {}\n", c.trim_start()));
            }
            out.push_str("// { /* original Rattle body preserved in source .rt */ }\n\n");
            partial_fns.push(f.name.clone());
        } else {
            if has_total { out.push_str("#[total]\n"); }
            let vis = if f.is_pub { "pub " } else { "" };
            let ret = f.ret_type.as_ref().map(|r| format!(" -> {}", r)).unwrap_or_default();
            out.push_str(&format!("{}fn {}({}){}\n", vis, f.name, f.params, ret));
            for c in &fg_contracts {
                out.push_str(&format!("{}\n", c));
            }
            out.push_str(&format!("{{{}}}\n\n", f.body));
            converted_fns.push(f.name.clone());
        }
    }

    RtConversionResult {
        fang_source: out,
        converted_fns,
        partial_fns,
        warnings,
        antt_specs_loaded: antt_specs.len(),
    }
}

fn fg_type_to_antt(ty: &Type) -> String {
    match ty {
        Type::U8 | Type::U16 | Type::U32 | Type::U64 | Type::Usize
        | Type::I16 | Type::I32 | Type::I64 => "ℕ".into(),
        Type::Bool => "Bool".into(),
        Type::F64 => "Float64".into(),
        Type::Str | Type::String => "String".into(),
        Type::Slice(inner) | Type::MutSlice(inner) | Type::Array(inner, _) | Type::Vec(inner) => {
            format!("List {}", fg_type_to_antt(inner))
        }
        Type::MutRef(inner) => fg_type_to_antt(inner),
        Type::Struct(n) | Type::Enum(n) => n.clone(),
        Type::Unit => "Unit".into(),
        _ => "Type 0".into(),
    }
}

fn expr_to_antt(e: &Expr) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => n.to_string(),
        ExprKind::BoolLit(b) => if *b { "true" } else { "false" }.into(),
        ExprKind::Var(v) => v.clone(),
        ExprKind::Result => "result".into(),
        ExprKind::Len(inner) => format!("length {}", expr_to_antt(inner)),
        ExprKind::Unary(UnOp::Not, expr) => format!("¬ ({})", expr_to_antt(expr)),
        ExprKind::Unary(UnOp::Neg, expr) => format!("(- {})", expr_to_antt(expr)),
        ExprKind::Binary(op, left, right) => {
            let sym = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::Eq => "≡",
                BinOp::Ne => "≠",
                BinOp::Lt => "<",
                BinOp::Le => "≤",
                BinOp::Gt => ">",
                BinOp::Ge => "≥",
                BinOp::And => "∧",
                BinOp::Or => "∨",
                _ => "?",
            };
            format!("({} {} {})", expr_to_antt(left), sym, expr_to_antt(right))
        }
        ExprKind::Cast { expr, .. } => expr_to_antt(expr),
        ExprKind::Call { callee, args, .. } => {
            if args.is_empty() {
                callee.clone()
            } else {
                let a: Vec<String> = args.iter().map(expr_to_antt).collect();
                format!("({} {})", callee, a.join(" "))
            }
        }
        ExprKind::Index { base, index } => format!("(get_or {} {} 0)", expr_to_antt(base), expr_to_antt(index)),
        _ => "true".into(),
    }
}

/// Emit a pure AnTT `.antt` specification module (0 axioms, 0 proof holes) from a Fang `.fg` program.
pub fn emit_antt_from_fg(source: &str, module_name: &str) -> Result<String, String> {
    let checked = check_source(source).map_err(|diags| {
        diags.iter().map(|d| format!("{}: {}", d.code, d.message)).collect::<Vec<_>>().join("; ")
    })?;
    let mut out = format!(
        "-- Generated by Fang {} for Anthropic AnTT\n\
         -- Module: {} (pure contract specs — 0 axioms, 0 proof holes)\n\n\
         from Prim.Native.Nat use ℕ\n\
         from std.Bool use Bool\n\
         from std.Path use ◌≡◌\n\n",
        env!("CARGO_PKG_VERSION"),
        module_name
    );

    for f in &checked.program.functions {
        if f.attrs.test || f.attrs.prop_test || f.name == "main" { continue; }
        let mut params_ty: Vec<String> = f.params.iter().map(|p| format!("({} : {})", p.name, fg_type_to_antt(&p.ty))).collect();
        if !f.requires.is_empty() {
            let sig = if params_ty.is_empty() { "Type 0".into() } else { format!("{} → Type 0", params_ty.join(" ")) };
            let names: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
            let rhs: Vec<String> = f.requires.iter().map(expr_to_antt).collect();
            out.push_str(&format!("abbrev pub {}_requires : {}\n", f.name, sig));
            out.push_str(&format!("{}_requires {} = {}\n\n", f.name, names.join(" "), rhs.join(" ∧ ")));
        }
        if !f.ensures.is_empty() {
            params_ty.push(format!("(result : {})", fg_type_to_antt(&f.ret_type)));
            let sig = format!("{} → Type 0", params_ty.join(" "));
            let mut names: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
            names.push("result".into());
            let rhs: Vec<String> = f.ensures.iter().map(expr_to_antt).collect();
            out.push_str(&format!("abbrev pub {}_ensures : {}\n", f.name, sig));
            out.push_str(&format!("{}_ensures {} = {}\n\n", f.name, names.join(" "), rhs.join(" ∧ ")));
        }
    }
    Ok(out)
}

/// Run static AnTT audit + invoke the real `antt check --no-cache` CLI when installed.
pub fn run_antt_check(path: &Path, antt_bin: Option<&str>) -> AnttCheckReport {
    let bin = antt_bin.unwrap_or("antt").to_string();
    let (_, antt_paths) = match collect_rattle_files(path) {
        Ok(p) => p,
        Err(e) => {
            return AnttCheckReport {
                antt_installed: false,
                antt_bin: bin,
                files: Vec::new(),
                note: e,
                ok: false,
            };
        }
    };

    let installed = Command::new(&bin).arg("--version").output().is_ok();
    let mut files = Vec::new();
    let mut all_ok = true;

    for p in &antt_paths {
        let display = p.display().to_string();
        let content = fs::read_to_string(p).unwrap_or_default();
        let parsed = parse_antt_source(&display, &content);
        if installed {
            match Command::new(&bin).args(["check", "--no-cache", &display]).output() {
                Ok(out) => {
                    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
                    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
                    let combined = format!("{}{}", stdout, stderr);
                    let code = out.status.code();
                    let status = if out.status.success() {
                        if combined.contains("accepted:with-axioms") || !parsed.axioms.is_empty() {
                            all_ok = false;
                            "accepted:with-axioms".into()
                        } else {
                            "accepted".into()
                        }
                    } else {
                        all_ok = false;
                        "rejected".into()
                    };
                    files.push(AnttFileCheck {
                        file: display, status, exit_code: code,
                        axioms: parsed.axioms.len(), holes: parsed.holes.len(), output: combined,
                    });
                }
                Err(e) => {
                    all_ok = false;
                    files.push(AnttFileCheck {
                        file: display, status: "exec-error".into(), exit_code: None,
                        axioms: parsed.axioms.len(), holes: parsed.holes.len(), output: e.to_string(),
                    });
                }
            }
        } else {
            let status = if !parsed.axioms.is_empty() || !parsed.holes.is_empty() {
                all_ok = false;
                "static-issues".into()
            } else {
                "static-clean".into()
            };
            files.push(AnttFileCheck {
                file: display, status, exit_code: None,
                axioms: parsed.axioms.len(), holes: parsed.holes.len(), output: String::new(),
            });
        }
    }

    let note = if installed {
        format!("invoked '{} check --no-cache' on {} .antt file(s)", bin, files.len())
    } else {
        "static AnTT audit completed; install Anthropic's antt binary (or pass --antt-bin) to run kernel typechecking".into()
    };

    AnttCheckReport { antt_installed: installed, antt_bin: bin, files, note, ok: all_ok }
}

fn parse_solver_arg(val: &str) -> Result<SolverMode, String> {
    match val {
        "builtin" => Ok(SolverMode::Builtin),
        "z3" => Ok(SolverMode::Z3),
        "auto" => Ok(SolverMode::Auto),
        other => Err(format!("unknown solver '{}'; expected builtin, z3, or auto", other)),
    }
}

pub fn cmd_rattle(args: &[String]) -> i32 {
    if args.is_empty() {
        eprintln!("usage: fang rattle <inspect|audit|check-antt|convert|emit-antt> ...");
        return 1;
    }
    let mut format = "text".to_string();
    let mut strict = false;
    let mut verify = false;
    let mut solver = SolverMode::Builtin;
    let mut output: Option<PathBuf> = None;
    let mut specs_dir: Option<PathBuf> = None;
    let mut module_name = "FangSpecs".to_string();
    let mut antt_bin: Option<String> = None;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("error: --format requires text|json|sarif"); return 1; };
                format = v.clone();
            }
            "--strict" => strict = true,
            "--verify" => verify = true,
            "--solver" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("error: --solver requires a value"); return 1; };
                match parse_solver_arg(v) { Ok(m) => solver = m, Err(e) => { eprintln!("error: {}", e); return 1; } }
            }
            "-o" | "--output" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("error: -o requires a path"); return 1; };
                output = Some(PathBuf::from(v));
            }
            "--specs" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("error: --specs requires a directory"); return 1; };
                specs_dir = Some(PathBuf::from(v));
            }
            "--module" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("error: --module requires a name"); return 1; };
                module_name = v.clone();
            }
            "--antt-bin" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("error: --antt-bin requires a path"); return 1; };
                antt_bin = Some(v.clone());
            }
            flag if flag.starts_with('-') => { eprintln!("error: unknown flag '{}'", flag); return 1; }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    match args[0].as_str() {
        "inspect" => {
            if positional.len() != 1 { eprintln!("usage: fang rattle inspect <path> [--format text|json]"); return 1; }
            match audit_rattle_path(Path::new(&positional[0]), false) {
                Ok(rep) => {
                    if format == "json" { println!("{}", inspect_to_json(&rep).to_json()); }
                    else { print!("{}", format_inspect_text(&rep)); }
                    0
                }
                Err(e) => { eprintln!("error: {}", e); 1 }
            }
        }
        "audit" => {
            if positional.len() != 1 { eprintln!("usage: fang rattle audit <path> [--strict] [--format text|json|sarif]"); return 1; }
            match audit_rattle_path(Path::new(&positional[0]), strict) {
                Ok(rep) => {
                    match format.as_str() {
                        "json" => println!("{}", audit_to_json(&rep).to_json()),
                        "sarif" => println!("{}", audit_to_sarif(&rep).to_json()),
                        _ => print!("{}", format_audit_text(&rep)),
                    }
                    if rep.is_ok() { 0 } else { 1 }
                }
                Err(e) => { eprintln!("error: {}", e); 1 }
            }
        }
        "check-antt" => {
            if positional.len() != 1 { eprintln!("usage: fang rattle check-antt <path> [--antt-bin <path>] [--format text|json]"); return 1; }
            let rep = run_antt_check(Path::new(&positional[0]), antt_bin.as_deref());
            if format == "json" { println!("{}", rep.to_json().to_json()); }
            else { print!("{}", rep.format_text()); }
            if rep.ok { 0 } else { 1 }
        }
        "convert" => {
            if positional.len() != 1 { eprintln!("usage: fang rattle convert <file.rt> [-o <out.fg>] [--specs <dir>] [--verify] [--solver builtin|z3|auto] [--format text|json]"); return 1; }
            let rt_src = match fs::read_to_string(&positional[0]) { Ok(s) => s, Err(e) => { eprintln!("error: {}", e); return 1; } };
            let rt = parse_rt_source(&positional[0], &rt_src);
            let mut specs = Vec::new();
            if let Some(sd) = specs_dir {
                if let Ok((_, antts)) = collect_rattle_files(&sd) {
                    for ap in antts {
                        if let Ok(sc) = fs::read_to_string(&ap) {
                            specs.push(parse_antt_source(&ap.display().to_string(), &sc));
                        }
                    }
                }
            }
            let res = convert_rt_to_fg(&rt, &specs);
            if let Some(out_p) = &output {
                if let Err(e) = fs::write(out_p, &res.fang_source) { eprintln!("error: {}", e); return 1; }
            }
            let mut verified_ok = true;
            if verify {
                match check_source(&res.fang_source) {
                    Ok(checked) => {
                        let vrep = verify_program(&checked, solver);
                        verified_ok = vrep.is_ok();
                        if format != "json" {
                            println!("Verification: {}/{} VCs proved", vrep.proved, vrep.total_vcs);
                        }
                    }
                    Err(diags) => {
                        verified_ok = false;
                        if format != "json" {
                            for d in diags { eprintln!("{}: {}", d.code, d.message); }
                        }
                    }
                }
            }
            if format == "json" {
                println!("{}", res.to_json().to_json());
            } else {
                println!(
                    "Converted {} fn(s) ({} partial, {} warning(s), {} AnTT spec file(s) loaded)",
                    res.converted_fns.len(), res.partial_fns.len(), res.warnings.len(), res.antt_specs_loaded
                );
                for w in &res.warnings { println!("  [WARN] {}", w); }
                if output.is_none() { print!("\n{}", res.fang_source); }
            }
            if verified_ok && res.partial_fns.is_empty() { 0 } else if verify && !verified_ok { 1 } else { 0 }
        }
        "emit-antt" => {
            if positional.len() != 1 { eprintln!("usage: fang rattle emit-antt <file.fg> [-o <out.antt>] [--module <Name>] [--format text|json]"); return 1; }
            let fg_src = match fs::read_to_string(&positional[0]) { Ok(s) => s, Err(e) => { eprintln!("error: {}", e); return 1; } };
            match emit_antt_from_fg(&fg_src, &module_name) {
                Ok(antt_src) => {
                    if let Some(out_p) = &output {
                        if let Err(e) = fs::write(out_p, &antt_src) { eprintln!("error: {}", e); return 1; }
                    }
                    if format == "json" {
                        println!("{}", JsonValue::obj(vec![
                            ("ok", JsonValue::Bool(true)),
                            ("module", JsonValue::Str(module_name)),
                            ("antt_source", JsonValue::Str(antt_src)),
                        ]).to_json());
                    } else if output.is_none() {
                        print!("{}", antt_src);
                    } else {
                        println!("Wrote AnTT specs to {}", output.unwrap().display());
                    }
                    0
                }
                Err(e) => { eprintln!("error: {}", e); 1 }
            }
        }
        other => { eprintln!("error: unknown rattle subcommand '{}'; expected inspect, audit, check-antt, convert, or emit-antt", other); 1 }
    }
}
