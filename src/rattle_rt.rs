use std::fs;
use std::path::{Path, PathBuf};

use crate::audit_extra::scan_trojan_source;
use crate::json::JsonValue;

#[derive(Debug, Clone)]
pub struct RtContract {
    pub kind: String,
    pub name: Option<String>,
    pub expr: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct RtFunction {
    pub is_pub: bool,
    pub name: String,
    pub generics: String,
    pub params: String,
    pub ret_type: Option<String>,
    pub where_clause: Option<String>,
    pub attrs: Vec<String>,
    pub contracts: Vec<RtContract>,
    pub body: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct RtFileSummary {
    pub path: String,
    pub ghost_decls: Vec<(usize, String)>,
    pub functions: Vec<RtFunction>,
    pub unsafe_lines: Vec<usize>,
    pub assume_lines: Vec<usize>,
    pub todo_lines: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct AnttDecl {
    pub kind: String,
    pub is_pub: bool,
    pub name: String,
    pub signature: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct AnttFileSummary {
    pub path: String,
    pub is_core: bool,
    pub module_name: Option<String>,
    pub imports: Vec<String>,
    pub decls: Vec<AnttDecl>,
    pub axioms: Vec<(usize, String)>,
    pub holes: Vec<(usize, String)>,
    pub tactics: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct RattleAuditFinding {
    pub rule_id: &'static str,
    pub severity: &'static str,
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub message: String,
}

#[derive(Debug, Clone)]
pub struct RattleAuditReport {
    pub rt_files: Vec<RtFileSummary>,
    pub antt_files: Vec<AnttFileSummary>,
    pub findings: Vec<RattleAuditFinding>,
    pub strict: bool,
}

impl RattleAuditReport {
    pub fn is_ok(&self) -> bool {
        self.findings.iter().all(|f| f.severity != "error")
    }
}

/// Collect `.rt` and `.antt` files from a file or directory (skipping build/VCS dirs).
pub fn collect_rattle_files(path: &Path) -> Result<(Vec<PathBuf>, Vec<PathBuf>), String> {
    let mut rt = Vec::new();
    let mut antt = Vec::new();
    if path.is_file() {
        classify_file(path, &mut rt, &mut antt);
        return Ok((rt, antt));
    }
    if !path.is_dir() {
        return Err(format!("path does not exist: {}", path.display()));
    }
    walk_dir(path, &mut rt, &mut antt)?;
    rt.sort();
    antt.sort();
    Ok((rt, antt))
}

fn classify_file(p: &Path, rt: &mut Vec<PathBuf>, antt: &mut Vec<PathBuf>) {
    let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if name.ends_with(".rt") {
        rt.push(p.to_path_buf());
    } else if name.ends_with(".antt") {
        antt.push(p.to_path_buf());
    }
}

fn walk_dir(dir: &Path, rt: &mut Vec<PathBuf>, antt: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("failed to read '{}': {}", dir.display(), e))?;
    for entry in entries {
        let entry = entry.map_err(|e| e.to_string())?;
        let p = entry.path();
        if p.is_dir() {
            let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if matches!(name, "target" | ".git" | "node_modules" | ".fang-cache") {
                continue;
            }
            walk_dir(&p, rt, antt)?;
        } else {
            classify_file(&p, rt, antt);
        }
    }
    Ok(())
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn line_at(bytes: &[u8], pos: usize) -> usize {
    bytes[..pos.min(bytes.len())].iter().filter(|&&b| b == b'\n').count() + 1
}

/// Skip Rust-like comments and string/char literals starting at `i`; returns new index if skipped.
fn skip_rt_trivia(bytes: &[u8], mut i: usize) -> Option<usize> {
    let n = bytes.len();
    if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'/' {
        i += 2;
        while i < n && bytes[i] != b'\n' { i += 1; }
        return Some(i);
    }
    if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' {
        i += 2;
        let mut depth = 1usize;
        while i + 1 < n && depth > 0 {
            if bytes[i] == b'/' && bytes[i + 1] == b'*' { depth += 1; i += 2; }
            else if bytes[i] == b'*' && bytes[i + 1] == b'/' { depth -= 1; i += 2; }
            else { i += 1; }
        }
        return Some(i.min(n));
    }
    if bytes[i] == b'"' {
        i += 1;
        while i < n {
            if bytes[i] == b'\\' && i + 1 < n { i += 2; }
            else if bytes[i] == b'"' { return Some(i + 1); }
            else { i += 1; }
        }
        return Some(n);
    }
    if bytes[i] == b'\'' {
        // Distinguish char literal ('x', '\n') from lifetime ('a).
        if i + 2 < n && bytes[i + 1] != b'\\' && bytes[i + 2] == b'\'' {
            return Some(i + 3);
        }
        if i + 3 < n && bytes[i + 1] == b'\\' && bytes[i + 3] == b'\'' {
            return Some(i + 4);
        }
    }
    None
}

fn find_matching_brace(src: &str, open_idx: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    let mut i = open_idx + 1;
    let mut depth = 1usize;
    while i < bytes.len() {
        if let Some(next) = skip_rt_trivia(bytes, i) { i = next; continue; }
        match bytes[i] {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 { return Some(i); }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn find_matching_delim(src: &str, open_idx: usize, open: u8, close: u8) -> Option<usize> {
    let bytes = src.as_bytes();
    let mut i = open_idx + 1;
    let mut depth = 1usize;
    while i < bytes.len() {
        if let Some(next) = skip_rt_trivia(bytes, i) { i = next; continue; }
        if bytes[i] == open { depth += 1; }
        else if bytes[i] == close {
            depth -= 1;
            if depth == 0 { return Some(i); }
        }
        i += 1;
    }
    None
}

fn match_kw(bytes: &[u8], i: usize, kw: &str) -> bool {
    let kb = kw.as_bytes();
    if i + kb.len() > bytes.len() || &bytes[i..i + kb.len()] != kb {
        return false;
    }
    let before_ok = i == 0 || !is_ident_char(bytes[i - 1]);
    let after_ok = i + kb.len() == bytes.len() || !is_ident_char(bytes[i + kb.len()]);
    before_ok && after_ok
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() { i += 1; continue; }
        if i + 1 < bytes.len() && bytes[i] == b'/' && (bytes[i + 1] == b'/' || bytes[i + 1] == b'*') {
            if let Some(next) = skip_rt_trivia(bytes, i) { i = next; continue; }
        }
        break;
    }
    i
}

fn scan_body_hazards(body: &str, base_line: usize, summary: &mut RtFileSummary) {
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(next) = skip_rt_trivia(bytes, i) { i = next; continue; }
        let line = base_line + line_at(bytes, i) - 1;
        if match_kw(bytes, i, "unsafe") {
            let after = skip_ws_and_comments(bytes, i + 6);
            if after < bytes.len() && bytes[after] == b'{' { summary.unsafe_lines.push(line); }
        } else if match_kw(bytes, i, "assume") {
            let after = skip_ws_and_comments(bytes, i + 6);
            if after < bytes.len() && bytes[after] == b'{' { summary.assume_lines.push(line); }
        } else if match_kw(bytes, i, "todo") || match_kw(bytes, i, "unimplemented") {
            let kw_len = if match_kw(bytes, i, "todo") { 4 } else { 13 };
            let after = skip_ws_and_comments(bytes, i + kw_len);
            if after < bytes.len() && bytes[after] == b'!' { summary.todo_lines.push(line); }
        }
        i += 1;
    }
}

/// Parse an Anthropic Rattle `.rt` source file into functions, contracts, ghost blocks, and hazards.
pub fn parse_rt_source(path: &str, source: &str) -> RtFileSummary {
    let bytes = source.as_bytes();
    let mut summary = RtFileSummary {
        path: path.to_string(),
        ghost_decls: Vec::new(),
        functions: Vec::new(),
        unsafe_lines: Vec::new(),
        assume_lines: Vec::new(),
        todo_lines: Vec::new(),
    };
    let mut pending_attrs: Vec<String> = Vec::new();
    let mut pending_pub = false;
    let mut brace_depth = 0usize;
    let mut i = 0usize;

    while i < bytes.len() {
        if let Some(next) = skip_rt_trivia(bytes, i) { i = next; continue; }
        let b = bytes[i];
        if b == b'{' { brace_depth += 1; i += 1; continue; }
        if b == b'}' { brace_depth = brace_depth.saturating_sub(1); i += 1; continue; }

        // Hazard scan across the whole file (outside comments/strings).
        if match_kw(bytes, i, "unsafe") {
            let after = skip_ws_and_comments(bytes, i + 6);
            if after < bytes.len() && bytes[after] == b'{' {
                summary.unsafe_lines.push(line_at(bytes, i));
            }
        }
        if match_kw(bytes, i, "assume") {
            let after = skip_ws_and_comments(bytes, i + 6);
            if after < bytes.len() && bytes[after] == b'{' {
                summary.assume_lines.push(line_at(bytes, i));
            }
        }
        if match_kw(bytes, i, "todo") || match_kw(bytes, i, "unimplemented") {
            let kw_len = if match_kw(bytes, i, "todo") { 4 } else { 13 };
            let after = skip_ws_and_comments(bytes, i + kw_len);
            if after < bytes.len() && bytes[after] == b'!' {
                summary.todo_lines.push(line_at(bytes, i));
            }
        }

        if brace_depth == 0 {
            if b == b'#' && i + 1 < bytes.len() && bytes[i + 1] == b'[' {
                if let Some(end) = find_matching_delim(source, i + 1, b'[', b']') {
                    let attr = source[i + 2..end].trim().to_string();
                    pending_attrs.push(attr);
                    i = end + 1;
                    continue;
                }
            }
            if match_kw(bytes, i, "ghost") {
                let after = skip_ws_and_comments(bytes, i + 5);
                if after < bytes.len() && bytes[after] == b'{' {
                    if let Some(end) = find_matching_brace(source, after) {
                        summary.ghost_decls.push((line_at(bytes, i), source[after + 1..end].trim().to_string()));
                        i = end + 1;
                        continue;
                    }
                }
            }
            if match_kw(bytes, i, "pub") {
                pending_pub = true;
                i += 3;
                continue;
            }
            if match_kw(bytes, i, "fn") {
                let line = line_at(bytes, i);
                if let Some((func, next_i)) = parse_rt_fn(source, i, line, pending_pub, std::mem::take(&mut pending_attrs)) {
                    scan_body_hazards(&func.body, func.line, &mut summary);
                    summary.functions.push(func);
                    pending_pub = false;
                    i = next_i;
                    continue;
                }
                pending_pub = false;
            }
            if b == b';' {
                pending_pub = false;
                pending_attrs.clear();
            }
        }
        i += 1;
    }
    summary
}

fn parse_rt_fn(
    src: &str,
    fn_idx: usize,
    line: usize,
    is_pub: bool,
    attrs: Vec<String>,
) -> Option<(RtFunction, usize)> {
    let bytes = src.as_bytes();
    let mut i = skip_ws_and_comments(bytes, fn_idx + 2);
    let name_start = i;
    while i < bytes.len() && is_ident_char(bytes[i]) { i += 1; }
    if i == name_start { return None; }
    let name = src[name_start..i].to_string();
    i = skip_ws_and_comments(bytes, i);

    let mut generics = String::new();
    if i < bytes.len() && bytes[i] == b'<' {
        let end = find_matching_delim(src, i, b'<', b'>')?;
        generics = src[i..=end].to_string();
        i = skip_ws_and_comments(bytes, end + 1);
    }

    if i >= bytes.len() || bytes[i] != b'(' { return None; }
    let p_end = find_matching_delim(src, i, b'(', b')')?;
    let params = src[i + 1..p_end].trim().to_string();
    i = skip_ws_and_comments(bytes, p_end + 1);

    let mut ret_type = None;
    if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'>' {
        i = skip_ws_and_comments(bytes, i + 2);
        let r_start = i;
        while i < bytes.len() {
            if let Some(next) = skip_rt_trivia(bytes, i) { i = next; continue; }
            if bytes[i] == b'{' || match_kw(bytes, i, "where") || match_kw(bytes, i, "requires")
                || match_kw(bytes, i, "ensures") || match_kw(bytes, i, "panics_only_if")
            {
                break;
            }
            i += 1;
        }
        let r = src[r_start..i].trim();
        if !r.is_empty() { ret_type = Some(r.to_string()); }
        i = skip_ws_and_comments(bytes, i);
    }

    let mut where_parts: Vec<String> = Vec::new();
    if match_kw(bytes, i, "where") {
        i = skip_ws_and_comments(bytes, i + 5);
        let w_start = i;
        while i < bytes.len() {
            if let Some(next) = skip_rt_trivia(bytes, i) { i = next; continue; }
            if bytes[i] == b'{' || match_kw(bytes, i, "requires") || match_kw(bytes, i, "ensures")
                || match_kw(bytes, i, "panics_only_if")
            {
                break;
            }
            i += 1;
        }
        let w = src[w_start..i].trim().trim_end_matches(',').trim();
        if !w.is_empty() { where_parts.push(w.to_string()); }
        i = skip_ws_and_comments(bytes, i);
    }

    let mut contracts = Vec::new();
    loop {
        let kind = if match_kw(bytes, i, "requires") { "requires" }
            else if match_kw(bytes, i, "ensures") { "ensures" }
            else if match_kw(bytes, i, "panics_only_if") { "panics_only_if" }
            else { break };
        let c_line = line_at(bytes, i);
        i = skip_ws_and_comments(bytes, i + kind.len());
        let mut c_name = None;
        if i < bytes.len() && bytes[i] != b'{' && is_ident_char(bytes[i]) {
            let ns = i;
            while i < bytes.len() && is_ident_char(bytes[i]) { i += 1; }
            c_name = Some(src[ns..i].to_string());
            i = skip_ws_and_comments(bytes, i);
        }
        if i >= bytes.len() || bytes[i] != b'{' { break; }
        let c_end = find_matching_brace(src, i)?;
        let expr = src[i + 1..c_end].trim().to_string();
        contracts.push(RtContract { kind: kind.to_string(), name: c_name, expr, line: c_line });
        i = skip_ws_and_comments(bytes, c_end + 1);
    }

    let (body, next_i) = if i < bytes.len() && bytes[i] == b'{' {
        let b_end = find_matching_brace(src, i)?;
        (src[i + 1..b_end].to_string(), b_end + 1)
    } else if i < bytes.len() && bytes[i] == b';' {
        (String::new(), i + 1)
    } else {
        return None;
    };

    Some((RtFunction {
        is_pub, name, generics, params, ret_type,
        where_clause: if where_parts.is_empty() { None } else { Some(where_parts.join(", ")) },
        attrs, contracts, body, line,
    }, next_i))
}

/// Strip `-- ...` line comments and nested `{- ... -}` block comments from AnTT source, preserving newlines.
fn strip_antt_comments(source: &str) -> String {
    let chars: Vec<char> = source.chars().collect();
    let mut out = String::with_capacity(source.len());
    let mut i = 0usize;
    let mut in_str = false;
    let mut block_depth = 0usize;

    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if block_depth > 0 {
            if c == '{' && next == Some('-') { block_depth += 1; out.push(' '); out.push(' '); i += 2; continue; }
            if c == '-' && next == Some('}') { block_depth -= 1; out.push(' '); out.push(' '); i += 2; continue; }
            out.push(if c == '\n' { '\n' } else { ' ' });
            i += 1;
            continue;
        }
        if in_str {
            if c == '\\' && next.is_some() { out.push(' '); out.push(' '); i += 2; continue; }
            if c == '"' { in_str = false; }
            out.push(if c == '\n' { '\n' } else { ' ' });
            i += 1;
            continue;
        }
        if c == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' { out.push(' '); i += 1; }
            continue;
        }
        if c == '{' && next == Some('-') {
            block_depth = 1;
            out.push(' '); out.push(' ');
            i += 2;
            continue;
        }
        if c == '"' { in_str = true; out.push(' '); i += 1; continue; }
        out.push(c);
        i += 1;
    }
    out
}

fn is_antt_hole_boundary(c: Option<char>) -> bool {
    match c {
        None => true,
        Some(ch) => ch.is_whitespace() || matches!(ch, '(' | ')' | '[' | ']' | '{' | '}' | ',' | ';' | ':'),
    }
}

/// Parse an Anthropic AnTT `.antt` or `.core.antt` file for modules, decls, axioms, holes, and tactics.
pub fn parse_antt_source(path: &str, source: &str) -> AnttFileSummary {
    let clean = strip_antt_comments(source);
    let mut sum = AnttFileSummary {
        path: path.to_string(),
        is_core: path.ends_with(".core.antt"),
        module_name: None,
        imports: Vec::new(),
        decls: Vec::new(),
        axioms: Vec::new(),
        holes: Vec::new(),
        tactics: Vec::new(),
    };
    let tactic_words = ["omega", "grind", "refl", "subst", "unfolding", "default_tactic", "simp", "rw"];
    let mut seen_tactics = Vec::new();

    for (idx, line) in clean.lines().enumerate() {
        let lineno = idx + 1;
        let trimmed = line.trim();
        if trimmed.is_empty() { continue; }
        let is_top = !line.starts_with(' ') && !line.starts_with('\t');

        if is_top {
            if let Some(rest) = trimmed.strip_prefix("mod ") {
                let name = rest.split_whitespace().next().unwrap_or("").to_string();
                if sum.module_name.is_none() && !name.is_empty() {
                    sum.module_name = Some(name.clone());
                }
                sum.decls.push(AnttDecl { kind: "mod".into(), is_pub: false, name, signature: trimmed.to_string(), line: lineno });
            } else if trimmed.starts_with("from ") || trimmed.starts_with("use ")
                || trimmed.starts_with("pub from ") || trimmed.starts_with("pub use ")
            {
                sum.imports.push(trimmed.to_string());
            } else if let Some(rest) = trimmed.strip_prefix("axiom ") {
                let name = rest.split(':').next().unwrap_or("").trim().to_string();
                sum.axioms.push((lineno, trimmed.to_string()));
                sum.decls.push(AnttDecl { kind: "axiom".into(), is_pub: false, name, signature: trimmed.to_string(), line: lineno });
            } else if let Some(rest) = trimmed.strip_prefix("data ") {
                let name = rest.split_whitespace().next().unwrap_or("").to_string();
                sum.decls.push(AnttDecl { kind: "data".into(), is_pub: true, name, signature: trimmed.to_string(), line: lineno });
            } else if let Some(rest) = trimmed.strip_prefix("record ") {
                let name = rest.split_whitespace().next().unwrap_or("").to_string();
                sum.decls.push(AnttDecl { kind: "record".into(), is_pub: true, name, signature: trimmed.to_string(), line: lineno });
            } else if let Some(rest) = trimmed.strip_prefix("abbrev ") {
                let (is_pub, after) = if let Some(r) = rest.strip_prefix("pub ") { (true, r) } else { (false, rest) };
                let name = after.split(':').next().unwrap_or("").split_whitespace().next().unwrap_or("").to_string();
                sum.decls.push(AnttDecl { kind: "abbrev".into(), is_pub, name, signature: trimmed.to_string(), line: lineno });
            } else if let Some((lhs, rhs)) = trimmed.split_once(" : ") {
                let (is_pub, name) = if let Some(r) = lhs.trim().strip_prefix("pub ") {
                    (true, r.trim().to_string())
                } else {
                    (false, lhs.trim().to_string())
                };
                if !name.is_empty() && !name.contains('=') && !name.starts_with('(') {
                    sum.decls.push(AnttDecl {
                        kind: "def".into(), is_pub, name, signature: format!("{} : {}", lhs.trim(), rhs.trim()), line: lineno,
                    });
                }
            }
        }

        // Interaction holes `{! ... !}`
        if let Some(pos) = trimmed.find("{!") {
            let end = trimmed[pos..].find("!}").map(|e| pos + e + 2).unwrap_or(trimmed.len());
            sum.holes.push((lineno, trimmed[pos..end].to_string()));
        }
        // Standalone `?` or `?ident` holes (never match operator symbols like `≤?` or `◌≤?◌`).
        let lc: Vec<char> = line.chars().collect();
        for ci in 0..lc.len() {
            if lc[ci] == '?' {
                let prev = if ci > 0 { Some(lc[ci - 1]) } else { None };
                let next = lc.get(ci + 1).copied();
                if is_antt_hole_boundary(prev) {
                    if is_antt_hole_boundary(next) {
                        sum.holes.push((lineno, "?".into()));
                    } else if next.map(|c| c.is_alphabetic() || c == '_').unwrap_or(false) {
                        let mut end = ci + 1;
                        while end < lc.len() && (lc[end].is_alphanumeric() || lc[end] == '_') { end += 1; }
                        let tok: String = lc[ci..end].iter().collect();
                        sum.holes.push((lineno, tok));
                    }
                }
            }
        }

        // Collect tactics used.
        for tok in trimmed.split(|c: char| !c.is_alphanumeric() && c != '_') {
            if tactic_words.contains(&tok) && !seen_tactics.iter().any(|s: &String| s == tok) {
                seen_tactics.push(tok.to_string());
            }
        }
    }
    sum.tactics = seen_tactics;
    sum
}

/// Audit a single `.rt`/`.antt` file or an entire Rattle project directory.
pub fn audit_rattle_path(path: &Path, strict: bool) -> Result<RattleAuditReport, String> {
    let (rt_paths, antt_paths) = collect_rattle_files(path)?;
    let mut rt_files = Vec::new();
    let mut antt_files = Vec::new();
    let mut findings = Vec::new();
    let mut raw_files = Vec::new();

    for p in &rt_paths {
        let content = fs::read_to_string(p).map_err(|e| format!("failed to read '{}': {}", p.display(), e))?;
        let display = p.display().to_string();
        raw_files.push((display.clone(), content.clone()));
        let parsed = parse_rt_source(&display, &content);
        for &ln in &parsed.unsafe_lines {
            findings.push(RattleAuditFinding { rule_id: "RT002", severity: "error", file: display.clone(), line: ln, col: 1, message: "unsafe block found in Rattle .rt source".into() });
        }
        for &ln in &parsed.assume_lines {
            findings.push(RattleAuditFinding { rule_id: "RT002", severity: "error", file: display.clone(), line: ln, col: 1, message: "assume escape hatch found in Rattle .rt source".into() });
        }
        for &ln in &parsed.todo_lines {
            findings.push(RattleAuditFinding { rule_id: "RT006", severity: "error", file: display.clone(), line: ln, col: 1, message: "todo!()/unimplemented!() stub found in Rattle .rt source".into() });
        }
        for f in &parsed.functions {
            for attr in &f.attrs {
                if attr.contains("trusted") || attr.contains("unproved") {
                    findings.push(RattleAuditFinding { rule_id: "RT002", severity: "error", file: display.clone(), line: f.line, col: 1, message: format!("function '{}' uses #[{}] escape hatch", f.name, attr) });
                }
            }
            if f.is_pub && f.name != "main" && !f.contracts.iter().any(|c| c.kind == "ensures") {
                findings.push(RattleAuditFinding {
                    rule_id: "RT005", severity: if strict { "error" } else { "warning" }, file: display.clone(), line: f.line, col: 1,
                    message: format!("public function '{}' is missing an ensures contract", f.name),
                });
            }
        }
        rt_files.push(parsed);
    }

    for p in &antt_paths {
        let content = fs::read_to_string(p).map_err(|e| format!("failed to read '{}': {}", p.display(), e))?;
        let display = p.display().to_string();
        raw_files.push((display.clone(), content.clone()));
        let parsed = parse_antt_source(&display, &content);
        for (ln, ax) in &parsed.axioms {
            findings.push(RattleAuditFinding { rule_id: "RT003", severity: "error", file: display.clone(), line: *ln, col: 1, message: format!("unproved AnTT axiom: {}", ax) });
        }
        for (ln, hole) in &parsed.holes {
            findings.push(RattleAuditFinding { rule_id: "RT004", severity: "error", file: display.clone(), line: *ln, col: 1, message: format!("unfilled AnTT proof hole: {}", hole) });
        }
        antt_files.push(parsed);
    }

    for tr in scan_trojan_source(&raw_files) {
        findings.push(RattleAuditFinding { rule_id: "RT001", severity: "error", file: tr.file, line: tr.line, col: tr.col, message: format!("trojan source / hidden unicode: {} (U+{:04X})", tr.description, tr.codepoint) });
    }

    Ok(RattleAuditReport { rt_files, antt_files, findings, strict })
}

pub fn format_inspect_text(rep: &RattleAuditReport) -> String {
    let mut s = format!("Rattle/AnTT Inspect: {} .rt file(s), {} .antt file(s)\n", rep.rt_files.len(), rep.antt_files.len());
    for rt in &rep.rt_files {
        s.push_str(&format!("  [RT  ] {} ({} fn, {} ghost)\n", rt.path, rt.functions.len(), rt.ghost_decls.len()));
        for f in &rt.functions {
            let vis = if f.is_pub { "pub " } else { "" };
            s.push_str(&format!("         L{}: {}fn {} ({} contract(s))\n", f.line, vis, f.name, f.contracts.len()));
        }
    }
    for antt in &rep.antt_files {
        let tag = if antt.is_core { "CORE" } else { "ANTT" };
        s.push_str(&format!(
            "  [{:<4}] {} ({} decl, {} axiom, {} hole, tactics: {})\n",
            tag, antt.path, antt.decls.len(), antt.axioms.len(), antt.holes.len(),
            if antt.tactics.is_empty() { "-".into() } else { antt.tactics.join(",") }
        ));
    }
    s
}

pub fn inspect_to_json(rep: &RattleAuditReport) -> JsonValue {
    let rts = JsonValue::Array(rep.rt_files.iter().map(|r| JsonValue::obj(vec![
        ("path", JsonValue::Str(r.path.clone())),
        ("ghost_count", JsonValue::Int(r.ghost_decls.len() as i64)),
        ("functions", JsonValue::Array(r.functions.iter().map(|f| JsonValue::obj(vec![
            ("name", JsonValue::Str(f.name.clone())),
            ("is_pub", JsonValue::Bool(f.is_pub)),
            ("line", JsonValue::Int(f.line as i64)),
            ("contract_count", JsonValue::Int(f.contracts.len() as i64)),
            ("attrs", JsonValue::Array(f.attrs.iter().map(|a| JsonValue::Str(a.clone())).collect())),
        ])).collect())),
    ])).collect());
    let antts = JsonValue::Array(rep.antt_files.iter().map(|a| JsonValue::obj(vec![
        ("path", JsonValue::Str(a.path.clone())),
        ("is_core", JsonValue::Bool(a.is_core)),
        ("decl_count", JsonValue::Int(a.decls.len() as i64)),
        ("axiom_count", JsonValue::Int(a.axioms.len() as i64)),
        ("hole_count", JsonValue::Int(a.holes.len() as i64)),
        ("tactics", JsonValue::Array(a.tactics.iter().map(|t| JsonValue::Str(t.clone())).collect())),
    ])).collect());
    JsonValue::obj(vec![("ok", JsonValue::Bool(true)), ("rt_files", rts), ("antt_files", antts)])
}

pub fn format_audit_text(rep: &RattleAuditReport) -> String {
    let status = if rep.is_ok() { "CLEAN" } else { "ISSUES FOUND" };
    let mut s = format!(
        "Rattle/AnTT Audit [{}]: {} .rt, {} .antt, {} finding(s) (strict={})\n",
        status, rep.rt_files.len(), rep.antt_files.len(), rep.findings.len(), rep.strict
    );
    for f in &rep.findings {
        s.push_str(&format!("  [{:<7}] {} {}:{}:{} — {}\n", f.rule_id, f.severity.to_uppercase(), f.file, f.line, f.col, f.message));
    }
    s
}

pub fn audit_to_json(rep: &RattleAuditReport) -> JsonValue {
    let items = JsonValue::Array(rep.findings.iter().map(|f| JsonValue::obj(vec![
        ("rule_id", JsonValue::Str(f.rule_id.to_string())),
        ("severity", JsonValue::Str(f.severity.to_string())),
        ("file", JsonValue::Str(f.file.clone())),
        ("line", JsonValue::Int(f.line as i64)),
        ("col", JsonValue::Int(f.col as i64)),
        ("message", JsonValue::Str(f.message.clone())),
    ])).collect());
    JsonValue::obj(vec![
        ("ok", JsonValue::Bool(rep.is_ok())),
        ("strict", JsonValue::Bool(rep.strict)),
        ("rt_file_count", JsonValue::Int(rep.rt_files.len() as i64)),
        ("antt_file_count", JsonValue::Int(rep.antt_files.len() as i64)),
        ("findings", items),
    ])
}

pub fn audit_to_sarif(rep: &RattleAuditReport) -> JsonValue {
    let results = JsonValue::Array(rep.findings.iter().map(|f| JsonValue::obj(vec![
        ("ruleId", JsonValue::Str(f.rule_id.to_string())),
        ("level", JsonValue::Str(f.severity.to_string())),
        ("message", JsonValue::obj(vec![("text", JsonValue::Str(f.message.clone()))])),
        ("locations", JsonValue::Array(vec![JsonValue::obj(vec![
            ("physicalLocation", JsonValue::obj(vec![
                ("artifactLocation", JsonValue::obj(vec![("uri", JsonValue::Str(f.file.replace('\\', "/")))])),
                ("region", JsonValue::obj(vec![
                    ("startLine", JsonValue::Int(f.line.max(1) as i64)),
                    ("startColumn", JsonValue::Int(f.col.max(1) as i64)),
                ])),
            ])),
        ])])),
    ])).collect());
    JsonValue::obj(vec![
        ("$schema", JsonValue::Str("https://json.schemastore.org/sarif-2.1.0.json".into())),
        ("version", JsonValue::Str("2.1.0".into())),
        ("runs", JsonValue::Array(vec![JsonValue::obj(vec![
            ("tool", JsonValue::obj(vec![("driver", JsonValue::obj(vec![
                ("name", JsonValue::Str("fang-rattle-audit".into())),
                ("version", JsonValue::Str(env!("CARGO_PKG_VERSION").into())),
            ]))])),
            ("results", results),
        ])])),
    ])
}
