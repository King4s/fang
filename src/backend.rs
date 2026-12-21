use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::{CheckedProgram, EnumDef, Function, Stmt, StructDef, Type};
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

impl Backend for RustNativeBackend {
    fn name(&self) -> &'static str {
        "rust-native"
    }

    fn emit_source(&self, checked: &CheckedProgram, opts: &CodegenOptions) -> String {
        let mut emitter = RustEmitter {
            checked,
            opts,
            out: String::new(),
            indent: 0,
            in_verified_fn: false,
            wasm_mode: opts.target.is_wasm(),
            test_mode: false,
        };
        emitter.emit_program();
        emitter.out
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
    };
    emitter.emit_program();
    compile_rust_source(&emitter.out, opts)
}

fn compile_rust_source(rust_code: &str, opts: &CodegenOptions) -> Result<BuildArtifact, String> {
    if let Some(parent) = opts.output_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create output directory: {}", e))?;
        }
    }

    let tmp_rs = opts.emit_rs.clone().unwrap_or_else(|| {
        let mut p = std::env::temp_dir();
        let pid = std::process::id();
        let stem = opts
            .output_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("fang_out");
        p.push(format!("fang_{}_{}.rs", stem, pid));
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
        .map_err(|e| format!("failed to invoke rustc: {}", e))?;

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
}

impl<'a> RustEmitter<'a> {
    pub(crate) fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn emit_program(&mut self) {
        if self.opts.verified {
            self.line("// Generated by Fang (verified: runtime checks eliminated)");
        } else {
            self.line("// Generated by Fang (--unproved: runtime checks retained)");
        }
        self.line("#![allow(unused_unsafe, dead_code, unused_variables, unused_mut, non_snake_case, unused_parens)]");
        self.out.push('\n');

        if self.wasm_mode {
            self.line("fn __fang_read_i64() -> i64 { 0 }");
            self.line("fn __fang_read_line() -> String { String::new() }");
            self.line("fn __fang_fs_read(_p: &str) -> String { String::new() }");
            self.line("fn __fang_fs_write(_p: &str, _d: &str) -> bool { false }");
            self.line("fn __fang_ui_html(_p: &str, _t: &str, _b: &str) -> bool { false }\n");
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
            self.line("fn __fang_read_line() -> String {");
            self.indent += 1;
            self.line("let mut buf = String::new();");
            self.line("let _ = std::io::stdin().read_line(&mut buf);");
            self.line("buf.trim_end().to_string()");
            self.indent -= 1;
            self.line("}");
            self.line("fn __fang_fs_read(p: &str) -> String { std::fs::read_to_string(p).unwrap_or_default() }");
            self.line("fn __fang_fs_write(p: &str, d: &str) -> bool { std::fs::write(p, d).is_ok() }");
            self.line("fn __fang_ui_html(p: &str, t: &str, b: &str) -> bool {");
            self.indent += 1;
            self.line("let html = format!(\"<!doctype html><html><head><meta charset=utf-8><title>{}</title><style>body{{font-family:system-ui;background:#0f1218;color:#f1f5f9;padding:32px}}.card{{background:#181d27;border:1px solid #2c3444;border-radius:12px;padding:24px;max-width:720px}}</style></head><body><div class=card><h1>{}</h1><pre>{}</pre></div></body></html>\", t, t, b);");
            self.line("std::fs::write(p, html).is_ok()");
            self.indent -= 1;
            self.line("}\n");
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

    fn emit_struct(&mut self, s: &StructDef) {
        self.line("#[derive(Debug, Clone, Copy, PartialEq, Eq)]");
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
        self.line("#[derive(Debug, Clone, Copy, PartialEq, Eq)]");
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

        if !self.in_verified_fn {
            for req in &f.requires {
                if !expr_uses_spec(req, self.checked) {
                    let s = self.fmt_expr(req);
                    self.line(&format!("assert!({}, \"Fang requires failed in {}\");", s, f.name));
                }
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
            Stmt::IndexAssign { target, index, value, .. } => {
                let i = self.fmt_expr(index);
                let v = self.fmt_expr(value);
                if self.in_verified_fn {
                    self.line(&format!("unsafe {{ *({}).get_unchecked_mut({}) = {}; }}", target, i, v));
                } else {
                    self.line(&format!("({})[{}] = {};", target, i, v));
                }
            }
            Stmt::FieldAssign { target, field, value, .. } => {
                let v = self.fmt_expr(value);
                self.line(&format!("{}.{} = {};", target, field, v));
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
            Stmt::Assert { expr, .. } => {
                if !self.in_verified_fn && !expr_uses_spec(expr, self.checked) {
                    let s = self.fmt_expr(expr);
                    self.line(&format!("assert!({});", s));
                }
            }
            Stmt::Assume { .. } => {}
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
