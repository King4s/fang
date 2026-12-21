use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::{
    BinOp, Block, CheckedProgram, Expr, ExprKind, Function, Stmt, StructDef, Type, UnOp,
};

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

struct RustEmitter<'a> {
    checked: &'a CheckedProgram,
    opts: &'a CodegenOptions,
    out: String,
    indent: usize,
    in_verified_fn: bool,
    wasm_mode: bool,
    test_mode: bool,
}

impl<'a> RustEmitter<'a> {
    fn line(&mut self, s: &str) {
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

        for s in &self.checked.program.structs {
            self.emit_struct(s);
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
            format!(
                "pub extern \"C\" fn {}({}){} {{",
                f.name,
                params.join(", "),
                ret
            )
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
                    self.line(&format!(
                        "assert!({}, \"Fang requires failed in {}\");",
                        s, f.name
                    ));
                }
            }
        }

        self.emit_block_body(&f.body);
        self.indent -= 1;
        self.line("}\n");
    }

    fn emit_block_body(&mut self, block: &Block) {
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
            Stmt::Let {
                name,
                mutable,
                ty,
                value,
                ..
            } => {
                let m = if *mutable { "mut " } else { "" };
                let t = ty
                    .as_ref()
                    .map(|t| format!(": {}", rust_type(t)))
                    .unwrap_or_default();
                let v = self.fmt_expr(value);
                self.line(&format!("let {}{}{} = {};", m, name, t, v));
            }
            Stmt::Assign { name, value, .. } => {
                let v = self.fmt_expr(value);
                self.line(&format!("{} = {};", name, v));
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                let i = self.fmt_expr(index);
                let v = self.fmt_expr(value);
                if self.in_verified_fn {
                    self.line(&format!(
                        "unsafe {{ *({}).get_unchecked_mut({}) = {}; }}",
                        target, i, v
                    ));
                } else {
                    self.line(&format!("({})[{}] = {};", target, i, v));
                }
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

    fn fmt_expr(&self, expr: &Expr) -> String {
        let ty = self.checked.expr_type(expr);
        match &expr.kind {
            ExprKind::IntLit(n) => {
                if ty.is_int() {
                    format!("{}{}", n, rust_type(ty))
                } else {
                    n.to_string()
                }
            }
            ExprKind::BoolLit(b) => b.to_string(),
            ExprKind::StrLit(s) => format!("\"{}\"", escape_rust_str(s)),
            ExprKind::Var(name) => name.clone(),
            ExprKind::Result => "result".into(),
            ExprKind::Unary(op, inner) => match op {
                UnOp::Neg => format!("(-({}))", self.fmt_expr(inner)),
                UnOp::Not => format!("(!({}))", self.fmt_expr(inner)),
            },
            ExprKind::Binary(op, lhs, rhs) => {
                let l = self.fmt_expr(lhs);
                let r = self.fmt_expr(rhs);
                if self.in_verified_fn
                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                    && ty.is_int()
                {
                    let method = match op {
                        BinOp::Add => "unchecked_add",
                        BinOp::Sub => "unchecked_sub",
                        BinOp::Mul => "unchecked_mul",
                        _ => unreachable!(),
                    };
                    format!("unsafe {{ ({}).{}({}) }}", l, method, r)
                } else if self.in_verified_fn && matches!(op, BinOp::Shl | BinOp::Shr) {
                    let method = if *op == BinOp::Shl {
                        "wrapping_shl"
                    } else {
                        "wrapping_shr"
                    };
                    format!("(({}).{}(({}) as u32))", l, method, r)
                } else {
                    let sym = match op {
                        BinOp::Add => "+",
                        BinOp::Sub => "-",
                        BinOp::Mul => "*",
                        BinOp::Div => "/",
                        BinOp::Mod => "%",
                        BinOp::BitAnd => "&",
                        BinOp::BitOr => "|",
                        BinOp::BitXor => "^",
                        BinOp::Shl => "<<",
                        BinOp::Shr => ">>",
                        BinOp::Eq => "==",
                        BinOp::Ne => "!=",
                        BinOp::Lt => "<",
                        BinOp::Le => "<=",
                        BinOp::Gt => ">",
                        BinOp::Ge => ">=",
                        BinOp::And => "&&",
                        BinOp::Or => "||",
                        BinOp::Implies => {
                            return format!("((!({})) || ({}))", l, r);
                        }
                    };
                    format!("(({}) {} ({}))", l, sym, r)
                }
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = self.fmt_expr(cond);
                let th = self.fmt_block_inline(then_branch);
                if let Some(eb) = else_branch {
                    let el = self.fmt_block_inline(eb);
                    format!("if {} {{ {} }} else {{ {} }}", c, th, el)
                } else {
                    format!("if {} {{ {} }}", c, th)
                }
            }
            ExprKind::Call { callee, args } => {
                let mut formatted = Vec::new();
                let fn_def = self.checked.fn_map.get(callee);
                for (i, a) in args.iter().enumerate() {
                    let s = self.fmt_expr(a);
                    let arg_ty = self.checked.expr_type(a);
                    let param_ty = fn_def.and_then(|f| f.params.get(i)).map(|p| &p.ty);
                    match (param_ty, arg_ty) {
                        (Some(Type::MutSlice(_)), Type::Array(_, _)) => {
                            formatted.push(format!("&mut {}", s));
                        }
                        (Some(Type::Slice(_)), Type::Array(_, _)) => {
                            formatted.push(format!("&{}", s));
                        }
                        (Some(Type::Slice(_)), Type::MutSlice(_)) => {
                            formatted.push(format!("&*{}", s));
                        }
                        _ => formatted.push(s),
                    }
                }
                format!("{}({})", callee, formatted.join(", "))
            }
            ExprKind::Index { base, index } => {
                let b = self.fmt_expr(base);
                let i = self.fmt_expr(index);
                if self.in_verified_fn {
                    format!("unsafe {{ *({}).get_unchecked({}) }}", b, i)
                } else {
                    format!("({})[{}]", b, i)
                }
            }
            ExprKind::Len(base) => format!("({}).len()", self.fmt_expr(base)),
            ExprKind::ArrayLit(elems) => {
                let s: Vec<String> = elems.iter().map(|e| self.fmt_expr(e)).collect();
                format!("[{}]", s.join(", "))
            }
            ExprKind::StructLit { name, fields } => {
                let s: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k, self.fmt_expr(v)))
                    .collect();
                format!("{} {{ {} }}", name, s.join(", "))
            }
            ExprKind::FieldAccess { base, field } => {
                format!("({}).{}", self.fmt_expr(base), field)
            }
            ExprKind::Cast { expr: inner, ty: target } => {
                format!("(({}) as {})", self.fmt_expr(inner), rust_type(target))
            }
        }
    }

    fn fmt_block_inline(&self, block: &Block) -> String {
        let mut parts = Vec::new();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let {
                    name,
                    mutable,
                    ty,
                    value,
                    ..
                } => {
                    let m = if *mutable { "mut " } else { "" };
                    let t = ty
                        .as_ref()
                        .map(|t| format!(": {}", rust_type(t)))
                        .unwrap_or_default();
                    parts.push(format!("let {}{}{} = {};", m, name, t, self.fmt_expr(value)));
                }
                Stmt::Assign { name, value, .. } => {
                    parts.push(format!("{} = {};", name, self.fmt_expr(value)));
                }
                Stmt::IndexAssign {
                    target,
                    index,
                    value,
                    ..
                } => {
                    let i = self.fmt_expr(index);
                    let v = self.fmt_expr(value);
                    if self.in_verified_fn {
                        parts.push(format!(
                            "unsafe {{ *({}).get_unchecked_mut({}) = {}; }}",
                            target, i, v
                        ));
                    } else {
                        parts.push(format!("({})[{}] = {};", target, i, v));
                    }
                }
                Stmt::Return { value, .. } => match value {
                    Some(e) => parts.push(format!("return {};", self.fmt_expr(e))),
                    None => parts.push("return;".into()),
                },
                Stmt::Print { expr, newline, .. } => {
                    let s = self.fmt_expr(expr);
                    if self.wasm_mode {
                        parts.push(format!("let _ = {};", s));
                    } else if *newline {
                        parts.push(format!("println!(\"{{}}\", {});", s));
                    } else {
                        parts.push(format!("print!(\"{{}}\", {});", s));
                    }
                }
                Stmt::Expr(e) => parts.push(format!("{};", self.fmt_expr(e))),
                Stmt::Assert { expr, .. } => {
                    if !self.in_verified_fn && !expr_uses_spec(expr, self.checked) {
                        parts.push(format!("assert!({});", self.fmt_expr(expr)));
                    }
                }
                Stmt::Assume { .. } | Stmt::While { .. } => {}
            }
        }
        if let Some(tail) = &block.tail {
            parts.push(self.fmt_expr(tail));
        }
        parts.join(" ")
    }
}

fn escape_rust_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            other => out.push(other),
        }
    }
    out
}

fn rust_type(ty: &Type) -> String {
    match ty {
        Type::I64 => "i64".into(),
        Type::U64 => "u64".into(),
        Type::I32 => "i32".into(),
        Type::U32 => "u32".into(),
        Type::U8 => "u8".into(),
        Type::Usize => "usize".into(),
        Type::Bool => "bool".into(),
        Type::Str => "&str".into(),
        Type::Unit => "()".into(),
        Type::Slice(t) => format!("&[{}]", rust_type(t)),
        Type::MutSlice(t) => format!("&mut [{}]", rust_type(t)),
        Type::Array(t, n) => format!("[{}; {}]", rust_type(t), n),
        Type::Struct(name) => name.clone(),
    }
}

fn expr_uses_spec(expr: &Expr, checked: &CheckedProgram) -> bool {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            checked.spec_map.contains_key(callee) || args.iter().any(|a| expr_uses_spec(a, checked))
        }
        ExprKind::Binary(_, a, b) => expr_uses_spec(a, checked) || expr_uses_spec(b, checked),
        ExprKind::Unary(_, a) | ExprKind::Len(a) | ExprKind::Cast { expr: a, .. } => {
            expr_uses_spec(a, checked)
        }
        ExprKind::Index { base, index } => {
            expr_uses_spec(base, checked) || expr_uses_spec(index, checked)
        }
        ExprKind::FieldAccess { base, .. } => expr_uses_spec(base, checked),
        ExprKind::ArrayLit(es) => es.iter().any(|e| expr_uses_spec(e, checked)),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_uses_spec(e, checked)),
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_uses_spec(cond, checked)
                || then_branch
                    .tail
                    .as_ref()
                    .is_some_and(|t| expr_uses_spec(t, checked))
                || else_branch
                    .as_ref()
                    .and_then(|b| b.tail.as_ref())
                    .is_some_and(|t| expr_uses_spec(t, checked))
        }
        _ => false,
    }
}
