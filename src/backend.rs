use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

use crate::ast::{CheckedProgram, ConstDef, EnumDef, Expr, ExprKind, Function, Span, Stmt, StructDef, Type};
use crate::backend_expr::{expr_uses_spec, rust_type};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetSpec {
    Native,
    WindowsX64,
    LinuxX64,
    Wasm32,
    Custom(String),
}

impl TargetSpec {
    #[allow(clippy::should_implement_trait)]
    pub fn from_str(s: &str) -> Self {
        match s {
            "native" | "" => TargetSpec::Native,
            "windows" | "x86_64-pc-windows-msvc" => TargetSpec::WindowsX64,
            "linux" | "x86_64-unknown-linux-gnu" => TargetSpec::LinuxX64,
            "wasm32" | "wasm" | "wasm32-unknown-unknown" => TargetSpec::Wasm32,
            other => TargetSpec::Custom(other.to_string()),
        }
    }

    pub fn triple(&self) -> Option<&str> {
        match self {
            TargetSpec::Native => None,
            TargetSpec::WindowsX64 => Some("x86_64-pc-windows-msvc"),
            TargetSpec::LinuxX64 => Some("x86_64-unknown-linux-gnu"),
            TargetSpec::Wasm32 => Some("wasm32-unknown-unknown"),
            TargetSpec::Custom(t) => Some(t.as_str()),
        }
    }

    pub fn is_wasm(&self) -> bool {
        matches!(self, TargetSpec::Wasm32)
            || matches!(self, TargetSpec::Custom(t) if t.starts_with("wasm"))
    }

    pub fn is_windows(&self) -> bool {
        match self {
            TargetSpec::WindowsX64 => true,
            TargetSpec::Native => cfg!(windows),
            TargetSpec::Custom(t) => t.contains("windows"),
            _ => false,
        }
    }

    pub fn default_extension(&self) -> &str {
        if self.is_wasm() {
            "wasm"
        } else if self.is_windows() {
            "exe"
        } else {
            ""
        }
    }
}

#[derive(Debug, Clone)]
pub struct CodegenOptions {
    pub target: TargetSpec,
    pub release: bool,
    pub verified: bool,
    pub emit_rs: Option<PathBuf>,
    pub output_path: PathBuf,
}

#[derive(Debug, Clone)]
pub struct BuildArtifact {
    pub output_path: PathBuf,
    pub generated_rust: String,
    pub rust_path: Option<PathBuf>,
}

/// Extensible backend trait (implemented by `RustNativeBackend`; ready for Cranelift).
pub trait Backend {
    fn name(&self) -> &'static str;
    fn emit_source(&self, checked: &CheckedProgram, opts: &CodegenOptions) -> String;
    fn build(
        &self,
        checked: &CheckedProgram,
        opts: &CodegenOptions,
    ) -> Result<BuildArtifact, String>;
}

pub struct RustNativeBackend;

impl RustNativeBackend {
    /// Emit Rust source keeping runtime checks only on operations in `unproved_spans`.
    pub fn emit_source_hybrid(
        &self,
        checked: &CheckedProgram,
        opts: &CodegenOptions,
        unproved_spans: &HashSet<Span>,
    ) -> String {
        let mut emitter = RustEmitter {
            checked,
            opts,
            out: String::new(),
            indent: 0,
            in_verified_fn: false,
            wasm_mode: opts.target.is_wasm(),
            test_mode: false,
            unproved_spans: unproved_spans.clone(),
        };
        emitter.emit_program();
        emitter.out
    }

    /// Build a native/WASM binary keeping runtime checks only on operations in `unproved_spans`.
    pub fn build_hybrid(
        &self,
        checked: &CheckedProgram,
        opts: &CodegenOptions,
        unproved_spans: &HashSet<Span>,
    ) -> Result<BuildArtifact, String> {
        let rust_code = self.emit_source_hybrid(checked, opts, unproved_spans);
        compile_rust_source(&rust_code, opts)
    }
}

impl Backend for RustNativeBackend {
    fn name(&self) -> &'static str {
        "rust-native"
    }

    fn emit_source(&self, checked: &CheckedProgram, opts: &CodegenOptions) -> String {
        self.emit_source_hybrid(checked, opts, &HashSet::new())
    }

    fn build(
        &self,
        checked: &CheckedProgram,
        opts: &CodegenOptions,
    ) -> Result<BuildArtifact, String> {
        let rust_code = self.emit_source(checked, opts);
        compile_rust_source(&rust_code, opts)
    }
}

/// Build a native test runner binary that runs every `#[test]` function.
pub fn build_test_runner(
    checked: &CheckedProgram,
    opts: &CodegenOptions,
) -> Result<BuildArtifact, String> {
    let mut emitter = RustEmitter {
        checked,
        opts,
        out: String::new(),
        indent: 0,
        in_verified_fn: false,
        wasm_mode: false,
        test_mode: true,
        unproved_spans: HashSet::new(),
    };
    emitter.emit_program();
    compile_rust_source(&emitter.out, opts)
}

fn sanitize_crate_name(raw: &str) -> String {
    let mut name: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if name.is_empty() || name.chars().all(|c| c == '_') {
        return "fang_out".to_string();
    }
    if name.as_bytes()[0].is_ascii_digit() {
        name.insert(0, '_');
    }
    name
}

fn compile_rust_source(rust_code: &str, opts: &CodegenOptions) -> Result<BuildArtifact, String> {
    if let Some(parent) = opts.output_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create output directory: {}", e))?;
        }
    }

    let crate_name = sanitize_crate_name(
        opts.output_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("fang_out"),
    );

    let tmp_rs = opts.emit_rs.clone().unwrap_or_else(|| {
        let mut p = std::env::temp_dir();
        let pid = std::process::id();
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        p.push(format!("fang_{}_{}_{}.rs", crate_name, pid, seq));
        p
    });
    if let Some(parent) = tmp_rs.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create temp directory: {}", e))?;
        }
    }
    fs::write(&tmp_rs, rust_code)
        .map_err(|e| format!("failed to write generated Rust source: {}", e))?;

    let mut cmd = Command::new("rustc");
    cmd.arg("--edition=2021");
    cmd.arg("--crate-name").arg(&crate_name);
    if opts.target.is_wasm() {
        cmd.arg("--crate-type=cdylib");
    } else {
        cmd.arg("--crate-type=bin");
    }
    if opts.release {
        cmd.arg("-C").arg("opt-level=3");
    }
    if let Some(triple) = opts.target.triple() {
        cmd.arg("--target").arg(triple);
    }
    cmd.arg("-o").arg(&opts.output_path).arg(&tmp_rs);

    let output = cmd
        .output()
        .map_err(|e| {
            format!(
                "failed to invoke rustc: {} (hint: install Rust from https://rustup.rs or run with 'fang run --interp')",
                e
            )
        })?;

    let kept_rs = opts.emit_rs.clone();
    if kept_rs.is_none() {
        let _ = fs::remove_file(&tmp_rs);
    }

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("rustc failed ({}):\n{}", output.status, stderr));
    }

    Ok(BuildArtifact {
        output_path: opts.output_path.clone(),
        generated_rust: rust_code.to_string(),
        rust_path: kept_rs,
    })
}

pub fn detect_installed_targets() -> Vec<String> {
    let out = Command::new("rustup")
        .args(["target", "list", "--installed"])
        .output();
    match out {
        Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout)
            .lines()
            .map(|l| l.trim().to_string())
            .filter(|l| !l.is_empty())
            .collect(),
        _ => Vec::new(),
    }
}

pub fn default_output_path(input: &Path, target: &TargetSpec) -> PathBuf {
    let stem = input
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("program");
    let ext = target.default_extension();
    if ext.is_empty() {
        PathBuf::from(stem)
    } else {
        PathBuf::from(format!("{}.{}", stem, ext))
    }
}

pub(crate) struct RustEmitter<'a> {
    pub(crate) checked: &'a CheckedProgram,
    pub(crate) opts: &'a CodegenOptions,
    pub(crate) out: String,
    pub(crate) indent: usize,
    pub(crate) in_verified_fn: bool,
    pub(crate) wasm_mode: bool,
    pub(crate) test_mode: bool,
    pub(crate) unproved_spans: HashSet<Span>,
}

impl<'a> RustEmitter<'a> {
    pub(crate) fn op_is_verified(&self, span: Span) -> bool {
        self.in_verified_fn && !self.unproved_spans.contains(&span)
    }

    pub(crate) fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn emit_program(&mut self) {
        if self.opts.verified && !self.unproved_spans.is_empty() {
            self.line(&format!(
                "// Generated by Fang (--hybrid: {} unproved check(s) retained at runtime)",
                self.unproved_spans.len()
            ));
        } else if self.opts.verified {
            self.line("// Generated by Fang (verified: runtime checks eliminated)");
        } else {
            self.line("// Generated by Fang (--unproved: runtime checks retained)");
        }
        self.line("#![allow(unused_unsafe, dead_code, unused_variables, unused_mut, non_snake_case, unused_parens)]");
        self.out.push('\n');

        let (uses_read_i64, uses_read_line, uses_fs_read, uses_fs_write) =
            io_helper_usage(self.checked);
        if uses_read_i64 {
            if self.wasm_mode {
                self.line("fn __fang_read_i64() -> i64 { 0 }");
            } else {
                self.line("fn __fang_read_i64() -> i64 {");
                self.indent += 1;
                self.line("use std::io::{self, Write};");
                self.line("let _ = io::stdout().flush();");
                self.line("let mut buf = String::new();");
                self.line("if io::stdin().read_line(&mut buf).is_err() { return 0; }");
                self.line("buf.trim().parse::<i64>().unwrap_or(0)");
                self.indent -= 1;
                self.line("}");
            }
        }
        if uses_read_line {
            if self.wasm_mode {
                self.line("fn __fang_read_line() -> String { String::new() }");
            } else {
                self.line("fn __fang_read_line() -> String {");
                self.indent += 1;
                self.line("let mut buf = String::new();");
                self.line("let _ = std::io::stdin().read_line(&mut buf);");
                self.line("buf.trim_end().to_string()");
                self.indent -= 1;
                self.line("}");
            }
        }
        if uses_fs_read {
            if self.wasm_mode {
                self.line("fn __fang_fs_read(_p: &str) -> String { String::new() }");
            } else {
                self.line("fn __fang_fs_read(p: &str) -> String { std::fs::read_to_string(p).unwrap_or_default() }");
            }
        }
        if uses_fs_write {
            if self.wasm_mode {
                self.line("fn __fang_fs_write(_p: &str, _d: &str) -> bool { false }");
            } else {
                self.line("fn __fang_fs_write(p: &str, d: &str) -> bool { std::fs::write(p, d).is_ok() }");
            }
        }
        if uses_read_i64 || uses_read_line || uses_fs_read || uses_fs_write {
            self.out.push('\n');
        }

        for c in &self.checked.program.consts {
            self.emit_const(c);
        }
        for s in &self.checked.program.structs {
            self.emit_struct(s);
        }
        for e in &self.checked.program.enums {
            self.emit_enum(e);
        }
        for f in &self.checked.program.functions {
            if (self.wasm_mode || self.test_mode) && f.name == "main" {
                continue;
            }
            if f.attrs.prop_test {
                continue;
            }
            self.emit_fn(f);
        }

        if self.test_mode {
            self.line("fn main() {");
            self.indent += 1;
            let tests: Vec<&Function> = self
                .checked
                .program
                .functions
                .iter()
                .filter(|f| f.attrs.test)
                .collect();
            for t in tests {
                self.line(&format!("{}();", t.name));
                self.line(&format!("println!(\"TEST_PASS:{}\");", t.name));
            }
            self.indent -= 1;
            self.line("}");
        }
    }

    fn emit_const(&mut self, c: &ConstDef) {
        let vis = if c.is_pub { "pub " } else { "" };
        self.line(&format!(
            "{}const {}: {} = {};",
            vis,
            c.name,
            rust_type(&c.ty),
            self.fmt_expr(&c.value)
        ));
    }

    fn emit_struct(&mut self, s: &StructDef) {
        let mut seen = std::collections::HashSet::new();
        let copy = s.fields.iter().all(|f| type_is_copy(self.checked, &f.ty, &mut seen));
        if copy {
            self.line("#[derive(Debug, Clone, Copy, PartialEq)]");
        } else {
            self.line("#[derive(Debug, Clone, PartialEq)]");
        }
        let vis = if s.is_pub { "pub " } else { "" };
        self.line(&format!("{}struct {} {{", vis, s.name));
        self.indent += 1;
        for fld in &s.fields {
            self.line(&format!("pub {}: {},", fld.name, rust_type(&fld.ty)));
        }
        self.indent -= 1;
        self.line("}\n");
    }

    fn emit_enum(&mut self, e: &EnumDef) {
        let mut seen = std::collections::HashSet::new();
        let copy = e.variants.iter().all(|v| {
            v.payload
                .as_ref()
                .is_none_or(|ty| type_is_copy(self.checked, ty, &mut seen))
        });
        if copy {
            self.line("#[derive(Debug, Clone, Copy, PartialEq)]");
        } else {
            self.line("#[derive(Debug, Clone, PartialEq)]");
        }
        let vis = if e.is_pub { "pub " } else { "" };
        self.line(&format!("{}enum {} {{", vis, e.name));
        self.indent += 1;
        for v in &e.variants {
            match &v.payload {
                Some(ty) => self.line(&format!("{}({}),", v.name, rust_type(ty))),
                None => self.line(&format!("{},", v.name)),
            }
        }
        self.indent -= 1;
        self.line("}\n");
    }

    fn emit_fn(&mut self, f: &Function) {
        self.in_verified_fn = self.opts.verified && !f.attrs.unproved;
        let ffi_export = self.wasm_mode
            && f.is_pub
            && f.params.iter().all(|p| p.ty.is_ffi_safe())
            && f.ret_type.is_ffi_safe();

        if ffi_export {
            self.line("#[no_mangle]");
        }

        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, rust_type(&p.ty)))
            .collect();
        let ret = if f.ret_type == Type::Unit {
            String::new()
        } else {
            format!(" -> {}", rust_type(&f.ret_type))
        };
        let header = if ffi_export {
            format!("pub extern \"C\" fn {}({}){} {{", f.name, params.join(", "), ret)
        } else {
            let vis = if f.is_pub { "pub " } else { "" };
            format!("{}fn {}({}){} {{", vis, f.name, params.join(", "), ret)
        };
        self.line(&header);
        self.indent += 1;

        for req in &f.requires {
            if (!self.in_verified_fn || self.unproved_spans.contains(&req.span))
                && !expr_uses_spec(req, self.checked)
            {
                let s = self.fmt_expr(req);
                self.line(&format!("assert!({}, \"Fang requires failed in {}\");", s, f.name));
            }
        }

        self.emit_block_body(&f.body);
        self.indent -= 1;
        self.line("}\n");
    }

    fn emit_block_body(&mut self, block: &crate::ast::Block) {
        for stmt in &block.stmts {
            self.emit_stmt(stmt);
        }
        if let Some(tail) = &block.tail {
            let s = self.fmt_expr(tail);
            self.line(&s);
        }
    }

    fn emit_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, mutable, ty, value, .. } => {
                let m = if *mutable { "mut " } else { "" };
                let t = ty.as_ref().map(|t| format!(": {}", rust_type(t))).unwrap_or_default();
                let v = self.fmt_expr(value);
                self.line(&format!("let {}{}{} = {};", m, name, t, v));
            }
            Stmt::Assign { name, value, .. } => {
                let v = self.fmt_expr(value);
                self.line(&format!("{} = {};", name, v));
            }
            Stmt::IndexAssign { target, index, value, span } => {
                let i = self.fmt_expr(index);
                let v = self.fmt_expr(value);
                if self.op_is_verified(*span) {
                    self.line(&format!("unsafe {{ *({}).get_unchecked_mut({}) = {}; }}", target, i, v));
                } else {
                    self.line(&format!("({})[{}] = {};", target, i, v));
                }
            }
            Stmt::FieldAssign { target, field, value, .. } => {
                let v = self.fmt_expr(value);
                self.line(&format!("{}.{} = {};", target, field, v));
            }
            Stmt::DerefAssign { target, value, .. } => {
                let v = self.fmt_expr(value);
                self.line(&format!("*{} = {};", target, v));
            }
            Stmt::For { var, start, end, body, .. } => {
                let s = self.fmt_expr(start);
                let e = self.fmt_expr(end);
                self.line(&format!("for {} in ({})..({}) {{", var, s, e));
                self.indent += 1;
                self.emit_block_body(body);
                self.indent -= 1;
                self.line("}");
            }
            Stmt::While { cond, body, .. } => {
                let c = self.fmt_expr(cond);
                self.line(&format!("while {} {{", c));
                self.indent += 1;
                self.emit_block_body(body);
                self.indent -= 1;
                self.line("}");
            }
            Stmt::Assert { expr, span } => {
                if !self.op_is_verified(*span) && !expr_uses_spec(expr, self.checked) {
                    let s = self.fmt_expr(expr);
                    self.line(&format!("assert!({});", s));
                }
            }
            Stmt::Assume { .. } => {}
            Stmt::Break(_) => self.line("break;"),
            Stmt::Continue(_) => self.line("continue;"),
            Stmt::Return { value, .. } => match value {
                Some(e) => {
                    let s = self.fmt_expr(e);
                    self.line(&format!("return {};", s));
                }
                None => self.line("return;"),
            },
            Stmt::Print { expr, newline, .. } => {
                let s = self.fmt_expr(expr);
                if self.wasm_mode {
                    self.line(&format!("let _ = {};", s));
                } else if *newline {
                    self.line(&format!("println!(\"{{}}\", {});", s));
                } else {
                    self.line(&format!("print!(\"{{}}\", {});", s));
                }
            }
            Stmt::Expr(expr) => {
                let s = self.fmt_expr(expr);
                self.line(&format!("{};", s));
            }
        }
    }
}

fn io_helper_usage(checked: &CheckedProgram) -> (bool, bool, bool, bool) {
    let mut flags = (false, false, false, false);
    for f in &checked.program.functions {
        walk_block_io(&f.body, &mut flags);
    }
    flags
}

fn walk_block_io(b: &crate::ast::Block, flags: &mut (bool, bool, bool, bool)) {
    for s in &b.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Expr(value)
            | Stmt::Print { expr: value, .. } => walk_expr_io(value, flags),
            Stmt::IndexAssign { index, value, .. } => {
                walk_expr_io(index, flags);
                walk_expr_io(value, flags);
            }
            Stmt::For { start, end, body, .. } => {
                walk_expr_io(start, flags);
                walk_expr_io(end, flags);
                walk_block_io(body, flags);
            }
            Stmt::While { cond, body, .. } => {
                walk_expr_io(cond, flags);
                walk_block_io(body, flags);
            }
            Stmt::Return { value: Some(v), .. } => walk_expr_io(v, flags),
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        walk_expr_io(t, flags);
    }
}

fn walk_expr_io(e: &Expr, flags: &mut (bool, bool, bool, bool)) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            match callee.as_str() {
                "read_i64" => flags.0 = true,
                "read_line" => flags.1 = true,
                "fs_read" => flags.2 = true,
                "fs_write" => flags.3 = true,
                _ => {}
            }
            for a in args {
                walk_expr_io(a, flags);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            walk_expr_io(receiver, flags);
            for a in args {
                walk_expr_io(a, flags);
            }
        }
        ExprKind::Binary(_, a, b) => {
            walk_expr_io(a, flags);
            walk_expr_io(b, flags);
        }
        ExprKind::Unary(_, a)
        | ExprKind::Len(a)
        | ExprKind::Try(a)
        | ExprKind::Ref { expr: a, .. }
        | ExprKind::Cast { expr: a, .. } => {
            walk_expr_io(a, flags);
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            walk_expr_io(cond, flags);
            walk_block_io(then_branch, flags);
            if let Some(eb) = else_branch {
                walk_block_io(eb, flags);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr_io(scrutinee, flags);
            for arm in arms {
                walk_expr_io(&arm.body, flags);
            }
        }
        ExprKind::Index { base, index } => {
            walk_expr_io(base, flags);
            walk_expr_io(index, flags);
        }
        ExprKind::FieldAccess { base, .. } => walk_expr_io(base, flags),
        ExprKind::ArrayLit(es) => {
            for a in es {
                walk_expr_io(a, flags);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, a) in fields {
                walk_expr_io(a, flags);
            }
        }
        ExprKind::EnumLit { payload: Some(p), .. } => walk_expr_io(p, flags),
        _ => {}
    }
}

fn type_is_copy(
    checked: &CheckedProgram,
    ty: &Type,
    seen: &mut std::collections::HashSet<String>,
) -> bool {
    match ty {
        Type::Vec(_) | Type::String | Type::MutSlice(_) | Type::MutRef(_) => false,
        Type::Array(inner, _) => type_is_copy(checked, inner, seen),
        Type::Struct(name) => {
            if !seen.insert(name.clone()) {
                return true;
            }
            let ok = checked
                .struct_map
                .get(name)
                .is_none_or(|d| d.fields.iter().all(|f| type_is_copy(checked, &f.ty, seen)));
            seen.remove(name);
            ok
        }
        Type::Enum(name) => {
            if !seen.insert(name.clone()) {
                return true;
            }
            let ok = checked.enum_map.get(name).is_none_or(|d| {
                d.variants.iter().all(|v| {
                    v.payload
                        .as_ref()
                        .is_none_or(|pty| type_is_copy(checked, pty, seen))
                })
            });
            seen.remove(name);
            ok
        }
        _ => true,
    }
}
