use std::collections::{HashMap, HashSet};

use crate::ast::{
    Block, CheckedProgram, EnumDef, Expr, ExprKind, Function, MatchArm, MatchPattern, Span, Stmt,
    StructDef, Type,
};
use crate::backend::{Backend, BuildArtifact, CodegenOptions};
use crate::backend_c_helpers::compile_c_artifact;
pub use crate::backend_c_helpers::c_type;

/// Portable C11 backend (no `rustc` required to compile the emitted `.c` file).
pub struct CBackend;

impl CBackend {
    /// Emit C11 source, returning an error instead of silently substituting `0` for unsupported
    /// Fang constructs (such as `Vec`, `String`, `Try`, or `Forall`).
    pub fn try_emit_source(checked: &CheckedProgram, skip_main: bool) -> Result<String, String> {
        Self::try_emit_source_checked(checked, skip_main, false)
    }

    /// Emit C11 source with optional `--unproved` runtime bounds/div-zero/shift/sqrt/overflow checks.
    pub fn try_emit_source_checked(
        checked: &CheckedProgram,
        skip_main: bool,
        runtime_checks: bool,
    ) -> Result<String, String> {
        Self::try_emit_source_hybrid(checked, skip_main, runtime_checks, HashSet::new())
    }

    /// Emit C11 source keeping runtime checks on `unproved_spans` (or all ops if `runtime_checks`).
    pub fn try_emit_source_hybrid(
        checked: &CheckedProgram,
        skip_main: bool,
        runtime_checks: bool,
        unproved_spans: HashSet<Span>,
    ) -> Result<String, String> {
        let mut e = CEmitter::new(
            checked,
            skip_main,
            runtime_checks,
            HashSet::new(),
            HashSet::new(),
            unproved_spans,
        );
        e.emit_program();
        if !e.errors.is_empty() {
            e.errors.dedup();
            return Err(format!("C11 backend unsupported constructs: {}", e.errors.join("; ")));
        }
        Ok(e.out)
    }

    /// Build a C11 binary keeping runtime checks only on `unproved_spans`.
    pub fn build_hybrid(
        &self,
        checked: &CheckedProgram,
        opts: &CodegenOptions,
        unproved_spans: HashSet<Span>,
    ) -> Result<BuildArtifact, String> {
        let c_code = Self::try_emit_source_hybrid(checked, false, !opts.verified, unproved_spans)?;
        compile_c_artifact(c_code, opts)
    }

    /// Emit C11 source for `bindgen --lang c`, keeping only validated exported API names unprefixed.
    pub fn try_emit_bindgen_source(
        checked: &CheckedProgram,
        exported_fns: HashSet<String>,
        exported_structs: HashSet<String>,
    ) -> Result<String, String> {
        let mut e = CEmitter::new(
            checked,
            true,
            false,
            exported_fns,
            exported_structs,
            HashSet::new(),
        );
        e.emit_program();
        if !e.errors.is_empty() {
            e.errors.dedup();
            return Err(format!("C11 backend unsupported constructs: {}", e.errors.join("; ")));
        }
        Ok(e.out)
    }
}

impl Backend for CBackend {
    fn name(&self) -> &'static str {
        "c11"
    }

    fn emit_source(&self, checked: &CheckedProgram, opts: &CodegenOptions) -> String {
        let mut e = CEmitter::new(
            checked,
            false,
            !opts.verified,
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
        );
        e.emit_program();
        e.out
    }

    fn build(
        &self,
        checked: &CheckedProgram,
        opts: &CodegenOptions,
    ) -> Result<BuildArtifact, String> {
        let c_code = Self::try_emit_source_checked(checked, false, !opts.verified)?;
        compile_c_artifact(c_code, opts)
    }
}

pub(crate) struct CEmitter<'a> {
    pub(crate) checked: &'a CheckedProgram,
    pub(crate) out: String,
    pub(crate) indent: usize,
    pub(crate) skip_main: bool,
    pub(crate) runtime_checks: bool,
    pub(crate) unproved_spans: HashSet<Span>,
    pub(crate) exported_fns: HashSet<String>,
    pub(crate) exported_structs: HashSet<String>,
    pub(crate) errors: Vec<String>,
    pub(crate) scopes: Vec<HashMap<String, String>>,
    pub(crate) var_types: Vec<HashMap<String, Type>>,
    pub(crate) slice_lens: HashMap<String, String>,
    pub(crate) next_id: usize,
}

impl<'a> CEmitter<'a> {
    pub(crate) fn new(
        checked: &'a CheckedProgram,
        skip_main: bool,
        runtime_checks: bool,
        exported_fns: HashSet<String>,
        exported_structs: HashSet<String>,
        unproved_spans: HashSet<Span>,
    ) -> Self {
        Self {
            checked,
            out: String::new(),
            indent: 0,
            skip_main,
            runtime_checks,
            unproved_spans,
            exported_fns,
            exported_structs,
            errors: Vec::new(),
            scopes: Vec::new(),
            var_types: Vec::new(),
            slice_lens: HashMap::new(),
            next_id: 0,
        }
    }

    pub(crate) fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    pub(crate) fn fresh_tmp(&mut self) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__fang_t{}", id)
    }

    fn fresh_var(&mut self, name: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__fang_v_{}_{}", name, id)
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
        self.var_types.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
        self.var_types.pop();
    }

    fn bind_var(&mut self, name: &str, c_name: String, ty: Type) {
        if let Some(frame) = self.scopes.last_mut() {
            frame.insert(name.to_string(), c_name);
        }
        if let Some(tframe) = self.var_types.last_mut() {
            tframe.insert(name.to_string(), ty);
        }
    }

    pub(crate) fn lookup_var_type(&self, name: &str) -> Option<Type> {
        for frame in self.var_types.iter().rev() {
            if let Some(t) = frame.get(name) {
                return Some(t.clone());
            }
        }
        None
    }

    pub(crate) fn lookup_var(&self, name: &str) -> String {
        for frame in self.scopes.iter().rev() {
            if let Some(cn) = frame.get(name) {
                return cn.clone();
            }
        }
        if self.checked.program.consts.iter().any(|c| c.name == name) {
            return self.c_const_name(name);
        }
        name.to_string()
    }

    fn emit_program(&mut self) {
        if self.runtime_checks {
            self.line("/* Generated by Fang C11 backend (--unproved: runtime checks retained) */");
        } else if !self.unproved_spans.is_empty() {
            self.line("/* Generated by Fang C11 backend (--hybrid: runtime checks retained on unproved ops) */");
        } else {
            self.line("/* Generated by Fang C11 backend (verified source) */");
        }
        self.line("#include <stdint.h>");
        self.line("#include <stdbool.h>");
        self.line("#include <stddef.h>");
        self.line("#include <stdio.h>");
        self.line("#include <stdlib.h>");
        self.line("#include <string.h>");
        self.line("#include <math.h>");
        self.out.push('\n');

        for c in &self.checked.program.consts {
            let cname = self.c_const_name(&c.name);
            if let Type::Array(elem, n) = &c.ty {
                if let ExprKind::ArrayLit(es) = &c.value.kind {
                    let vals: Vec<String> = es.iter().map(|e| self.fmt_const_expr(e)).collect();
                    let ct = self.c_ty(elem);
                    self.line(&format!("static const {} {}[{}] = {{{}}};", ct, cname, n, vals.join(", ")));
                    continue;
                }
                if let ExprKind::ByteStr(bytes) = &c.value.kind {
                    let vals: Vec<String> = bytes.iter().map(|b| b.to_string()).collect();
                    let ct = self.c_ty(elem);
                    self.line(&format!("static const {} {}[{}] = {{{}}};", ct, cname, n, vals.join(", ")));
                    continue;
                }
            }
            let ct = self.c_ty(&c.ty);
            let cv = self.fmt_const_expr(&c.value);
            self.line(&format!("static const {} {} = {};", ct, cname, cv));
        }
        self.emit_sorted_types_and_eq_helpers();
        for f in &self.checked.program.functions {
            if f.name != "main" && !f.attrs.prop_test {
                let sig = self.fn_sig(f);
                self.line(&format!("{};", sig));
            }
        }
        self.out.push('\n');
        for f in &self.checked.program.functions {
            if (self.skip_main && f.name == "main") || f.attrs.prop_test {
                continue;
            }
            self.emit_fn(f);
        }
    }

    fn emit_field_decl(&mut self, name: &str, ty: &Type) {
        if let Type::Array(elem, n) = ty {
            let ct = self.c_ty(elem);
            self.line(&format!("{} {}[{}];", ct, name, n));
        } else {
            let ct = self.c_ty(ty);
            self.line(&format!("{} {};", ct, name));
        }
    }

    pub(crate) fn emit_struct(&mut self, s: &StructDef) {
        self.line("typedef struct {");
        self.indent += 1;
        for fld in &s.fields {
            let cf = self.c_field_name(&s.name, &fld.name);
            self.emit_field_decl(&cf, &fld.ty);
        }
        self.indent -= 1;
        let ct = self.c_type_name(&s.name);
        self.line(&format!("}} {};\n", ct));
    }

    pub(crate) fn emit_enum(&mut self, e: &EnumDef) {
        self.line("typedef struct {");
        self.indent += 1;
        self.line("int tag;");
        let has_payload = e.variants.iter().any(|v| v.payload.is_some());
        if has_payload {
            self.line("union {");
            self.indent += 1;
            for v in &e.variants {
                if let Some(ty) = &v.payload {
                    let cv = self.c_variant_field(&v.name);
                    self.emit_field_decl(&cv, ty);
                }
            }
            self.indent -= 1;
            self.line("} data;");
        }
        self.indent -= 1;
        let ct = self.c_type_name(&e.name);
        self.line(&format!("}} {};\n", ct));
    }

    pub(crate) fn c_ty(&mut self, ty: &Type) -> String {
        match ty {
            Type::Struct(name) | Type::Enum(name) => self.c_type_name(name),
            Type::MutRef(inner) => format!("{}*", self.c_ty(inner)),
            Type::Vec(_) => {
                self.errors.push("Vec<T> is not supported by the C11 backend".into());
                "void*".into()
            }
            Type::String => {
                self.errors.push("String is not supported by the C11 backend".into());
                "const char*".into()
            }
            Type::Array(_, _) => {
                self.errors.push("fixed-size array value is not supported directly in this C11 type position".into());
                "void*".into()
            }
            _ => c_type(ty).to_string(),
        }
    }

    fn fn_sig(&mut self, f: &Function) -> String {
        if f.name == "main" {
            return "int main(void)".into();
        }
        let mut params: Vec<String> = Vec::new();
        for p in &f.params {
            match &p.ty {
                Type::Slice(inner) => {
                    let ct = self.c_ty(inner);
                    params.push(format!("const {}* __fang_p_{}", ct, p.name));
                    params.push(format!("size_t __fang_plen_{}", p.name));
                }
                Type::MutSlice(inner) => {
                    let ct = self.c_ty(inner);
                    params.push(format!("{}* __fang_p_{}", ct, p.name));
                    params.push(format!("size_t __fang_plen_{}", p.name));
                }
                Type::Array(_, _) => {
                    self.errors.push(format!(
                        "fixed-size array parameter '{}' in '{}' is not supported by the C11 backend; use a slice &[T] / &mut [T]",
                        p.name, f.name
                    ));
                    params.push(format!("void* __fang_p_{}", p.name));
                }
                _ => {
                    let ct = self.c_ty(&p.ty);
                    params.push(format!("{} __fang_p_{}", ct, p.name));
                }
            }
        }
        let plist = if params.is_empty() { "void".into() } else { params.join(", ") };
        let rt = if matches!(f.ret_type, Type::Array(_, _)) {
            self.errors.push(format!(
                "fixed-size array return type in '{}' is not supported by the C11 backend",
                f.name
            ));
            "void".into()
        } else {
            self.c_ty(&f.ret_type)
        };
        format!("{} {}({})", rt, self.c_fn_name(&f.name), plist)
    }

    fn emit_fn(&mut self, f: &Function) {
        self.scopes.clear();
        self.var_types.clear();
        self.slice_lens.clear();
        self.push_scope();
        let sig = self.fn_sig(f);
        self.line(&format!("{} {{", sig));
        self.indent += 1;
        for p in &f.params {
            let cp = format!("__fang_p_{}", p.name);
            self.bind_var(&p.name, cp.clone(), p.ty.clone());
            self.line(&format!("(void){};", cp));
            if matches!(p.ty, Type::Slice(_) | Type::MutSlice(_)) {
                let cl = format!("__fang_plen_{}", p.name);
                self.slice_lens.insert(cp, cl.clone());
                self.line(&format!("(void){};", cl));
            }
        }
        self.emit_block_into(&f.body, None, f.ret_type != Type::Unit);
        if f.name == "main" {
            self.line("return 0;");
        }
        self.indent -= 1;
        self.line("}\n");
        self.pop_scope();
    }

    pub(crate) fn emit_block_into(
        &mut self,
        block: &Block,
        target: Option<(&str, &Type)>,
        return_tail: bool,
    ) {
        self.push_scope();
        for stmt in &block.stmts {
            self.emit_stmt(stmt);
        }
        if let Some(tail) = &block.tail {
            self.emit_expr_into(tail, target, return_tail);
        }
        self.pop_scope();
    }

    fn emit_expr_into(
        &mut self,
        expr: &Expr,
        target: Option<(&str, &Type)>,
        return_tail: bool,
    ) {
        match &expr.kind {
            ExprKind::If { cond, then_branch, else_branch } => {
                self.emit_if_into(cond, then_branch, else_branch.as_ref(), target, return_tail);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.emit_match_into(scrutinee, arms, target, return_tail);
            }
            _ => {
                let v = self.eval_expr(expr);
                if return_tail {
                    self.line(&format!("return {};", v));
                } else if let Some((dst, ty)) = target {
                    self.emit_assign_val(dst, &v, ty);
                } else if v != "((void)0)" {
                    self.line(&format!("{};", v));
                }
            }
        }
    }

    pub(crate) fn emit_if_into(
        &mut self,
        cond: &Expr,
        then_branch: &Block,
        else_branch: Option<&Block>,
        target: Option<(&str, &Type)>,
        return_tail: bool,
    ) {
        let c_s = self.eval_expr(cond);
        self.line(&format!("if ({}) {{", c_s));
        self.indent += 1;
        self.emit_block_into(then_branch, target, return_tail);
        self.indent -= 1;
        if let Some(eb) = else_branch {
            self.line("} else {");
            self.indent += 1;
            self.emit_block_into(eb, target, return_tail);
            self.indent -= 1;
            self.line("}");
        } else {
            self.line("}");
        }
    }

    pub(crate) fn emit_match_into(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        target: Option<(&str, &Type)>,
        return_tail: bool,
    ) {
        if arms.is_empty() {
            return;
        }
        let sc_ty = self.checked.expr_type(scrutinee).clone();
        let sc_expr = self.eval_expr(scrutinee);
        let sc_tmp = self.materialize(sc_expr, &sc_ty);
        let total = arms.len();
        let has_wildcard = arms.iter().any(|a| matches!(a.pattern, MatchPattern::Wildcard));
        let mut opened = false;
        for (idx, arm) in arms.iter().enumerate() {
            let is_last = idx + 1 == total;
            match &arm.pattern {
                MatchPattern::Wildcard => {
                    if opened {
                        self.line("} else {");
                    } else {
                        self.line("{");
                    }
                    opened = true;
                    self.indent += 1;
                    self.push_scope();
                    self.emit_expr_into(&arm.body, target, return_tail);
                    self.pop_scope();
                    self.indent -= 1;
                    break;
                }
                MatchPattern::Variant { enum_name, variant, binding } => {
                    let tag = self
                        .checked
                        .enum_map
                        .get(enum_name)
                        .and_then(|d| d.variants.iter().position(|v| v.name == *variant))
                        .unwrap_or(0);
                    let use_else = !has_wildcard && is_last && total > 1;
                    if use_else {
                        self.line("} else {");
                    } else if opened {
                        self.line(&format!("}} else if ({}.tag == {}) {{", sc_tmp, tag));
                    } else {
                        self.line(&format!("if ({}.tag == {}) {{", sc_tmp, tag));
                    }
                    opened = true;
                    self.indent += 1;
                    self.push_scope();
                    if let Some(b) = binding {
                        let pty = self
                            .checked
                            .enum_map
                            .get(enum_name)
                            .and_then(|d| d.variants.iter().find(|v| v.name == *variant))
                            .and_then(|v| v.payload.clone())
                            .unwrap_or(Type::I64);
                        let c_b = self.fresh_var(b);
                        let cv = self.c_variant_field(variant);
                        let src = format!("{}.data.{}", sc_tmp, cv);
                        if let Type::Array(elem, n) = &pty {
                            let ct = self.c_ty(elem);
                            self.line(&format!("{} {}[{}];", ct, c_b, n));
                            self.line(&format!("memcpy({}, {}, sizeof({}));", c_b, src, c_b));
                        } else {
                            let ct = self.c_ty(&pty);
                            self.line(&format!("{} {} = {};", ct, c_b, src));
                        }
                        self.line(&format!("(void){};", c_b));
                        self.bind_var(b, c_b, pty);
                    }
                    self.emit_expr_into(&arm.body, target, return_tail);
                    self.pop_scope();
                    self.indent -= 1;
                }
            }
        }
        if opened {
            if return_tail && !has_wildcard && total == 1 {
                self.line("} else {");
                self.indent += 1;
                self.line("abort();");
                self.indent -= 1;
            }
            self.line("}");
        }
    }

    fn emit_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let t = ty.as_ref().unwrap_or_else(|| self.checked.expr_type(value)).clone();
                match &t {
                    Type::Array(elem, n) => {
                        let vals = self.eval_array_init(value);
                        let c_name = self.fresh_var(name);
                        let ct = self.c_ty(elem);
                        if let Some(elems) = vals {
                            self.line(&format!("{} {}[{}] = {{{}}};", ct, c_name, n, elems.join(", ")));
                        } else {
                            let src = self.eval_expr(value);
                            self.line(&format!("{} {}[{}];", ct, c_name, n));
                            self.line(&format!("memcpy({}, {}, sizeof({}));", c_name, src, c_name));
                        }
                        self.line(&format!("(void){};", c_name));
                        self.slice_lens.insert(c_name.clone(), format!("{}ULL", n));
                        self.bind_var(name, c_name, t);
                    }
                    Type::Slice(inner) => {
                        let (ptr, len) = self.eval_slice_arg(value);
                        let c_name = self.fresh_var(name);
                        let len_name = format!("{}_len", c_name);
                        let ct = self.c_ty(inner);
                        self.line(&format!("const {}* {} = {};", ct, c_name, ptr));
                        self.line(&format!("size_t {} = {};", len_name, len));
                        self.line(&format!("(void){}; (void){};", c_name, len_name));
                        self.slice_lens.insert(c_name.clone(), len_name);
                        self.bind_var(name, c_name, t);
                    }
                    Type::Unit => {
                        let v = self.eval_expr(value);
                        if v != "((void)0)" {
                            self.line(&format!("{};", v));
                        }
                    }
                    _ => {
                        let val_s = self.eval_expr(value);
                        let c_name = self.fresh_var(name);
                        let ct = self.c_ty(&t);
                        self.line(&format!("{} {} = {};", ct, c_name, val_s));
                        self.line(&format!("(void){};", c_name));
                        self.bind_var(name, c_name, t);
                    }
                }
            }
            Stmt::Assign { name, value, .. } => {
                let val_ty = self.checked.expr_type(value).clone();
                let v_s = self.eval_expr(value);
                let c_name = self.lookup_var(name);
                self.emit_assign_val(&c_name, &v_s, &val_ty);
            }
            Stmt::IndexAssign { target, index, value, span } => {
                let val_ty = self.checked.expr_type(value).clone();
                let v_s = self.eval_expr(value);
                let v_tmp = self.materialize(v_s, &val_ty);
                let i_s = self.eval_expr(index);
                let c_target = self.lookup_var(target);
                let i_use = if self.needs_runtime_check(*span) {
                    let ity = self.checked.expr_type(index).clone();
                    let itmp = self.materialize(i_s, &ity);
                    if let Some(len_s) = self.slice_lens.get(&c_target).cloned() {
                        self.line(&format!("if ((size_t)({}) >= (size_t)({})) {{ fprintf(stderr, \"Fang runtime error: index out of bounds\\n\"); abort(); }}", itmp, len_s));
                    }
                    itmp
                } else { i_s };
                let dst = format!("{}[{}]", c_target, i_use);
                self.emit_assign_val(&dst, &v_tmp, &val_ty);
            }
            Stmt::FieldAssign { target, field, value, .. } => {
                let val_ty = self.checked.expr_type(value).clone();
                let v_s = self.eval_expr(value);
                let c_target = self.lookup_var(target);
                let (c_field, sep) = match self.lookup_var_type(target) {
                    Some(Type::Struct(sname)) => (self.c_field_name(&sname, field), "."),
                    Some(Type::MutRef(inner)) => match inner.as_ref() {
                        Type::Struct(sname) => (self.c_field_name(sname, field), "->"),
                        _ => (format!("__fang_f_{}", field), "->"),
                    },
                    _ => (format!("__fang_f_{}", field), "."),
                };
                let dst = format!("{}{}{}", c_target, sep, c_field);
                self.emit_assign_val(&dst, &v_s, &val_ty);
            }
            Stmt::DerefAssign { target, value, .. } => {
                let val_ty = self.checked.expr_type(value).clone();
                let v_s = self.eval_expr(value);
                let c_target = self.lookup_var(target);
                let dst = format!("(*{})", c_target);
                self.emit_assign_val(&dst, &v_s, &val_ty);
            }
            Stmt::For { var, start, end, body, .. } => {
                let s_ty = self.checked.expr_type(start).clone();
                let s_expr = self.eval_expr(start);
                let s_tmp = self.materialize(s_expr, &s_ty);
                let e_ty = self.checked.expr_type(end).clone();
                let e_expr = self.eval_expr(end);
                let e_tmp = self.materialize(e_expr, &e_ty);
                self.push_scope();
                let c_var = self.fresh_var(var);
                self.bind_var(var, c_var.clone(), s_ty.clone());
                let loop_ct = self.c_ty(&s_ty);
                self.line(&format!(
                    "for ({ct} {v} = ({ct})({s}); {v} < ({ct})({e}); {v}++) {{",
                    ct = loop_ct,
                    v = c_var,
                    s = s_tmp,
                    e = e_tmp
                ));
                self.indent += 1;
                self.line(&format!("(void){};", c_var));
                self.emit_block_into(body, None, false);
                self.indent -= 1;
                self.line("}");
                self.pop_scope();
            }
            Stmt::While { cond, body, .. } => {
                self.line("while (1) {");
                self.indent += 1;
                let c_s = self.eval_expr(cond);
                self.line(&format!("if (!({})) break;", c_s));
                self.emit_block_into(body, None, false);
                self.indent -= 1;
                self.line("}");
            }
            Stmt::Break(_) => self.line("break;"),
            Stmt::Continue(_) => self.line("continue;"),
            Stmt::Return { value: Some(v), .. } => {
                self.emit_expr_into(v, None, true);
            }
            Stmt::Return { value: None, .. } => self.line("return;"),
            Stmt::Print { expr, newline, .. } => {
                let ty = self.checked.expr_type(expr).clone();
                let e_s = self.eval_expr(expr);
                let nl = if *newline { "\\n" } else { "" };
                match ty {
                    Type::F64 => self.line(&format!("printf(\"%.17g{}\", {});", nl, e_s)),
                    Type::Str | Type::String => self.line(&format!("printf(\"%s{}\", {});", nl, e_s)),
                    Type::Bool => {
                        self.line(&format!("printf(\"%s{}\", ({}) ? \"true\" : \"false\");", nl, e_s));
                    }
                    Type::U64 | Type::Usize => {
                        self.line(&format!("printf(\"%llu{}\", (unsigned long long)({}));", nl, e_s));
                    }
                    _ => self.line(&format!("printf(\"%lld{}\", (long long)({}));", nl, e_s)),
                }
            }
            Stmt::Expr(e) => self.emit_expr_into(e, None, false),
            Stmt::Assert { expr, span } => {
                if self.needs_runtime_check(*span) {
                    let c = self.eval_expr(expr);
                    self.line(&format!("if (!({})) {{ fprintf(stderr, \"Fang runtime error: assertion failed\\n\"); abort(); }}", c));
                }
            }
            Stmt::Assume { .. } => {}
        }
    }
}
