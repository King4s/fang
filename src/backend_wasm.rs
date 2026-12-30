use crate::backend_wasm_emit::FnCompiler;
use std::collections::HashMap;
use std::fs;

use crate::ast::{CheckedProgram, ExprKind, Function, StructDef, Type};
use crate::backend::{Backend, BuildArtifact, CodegenOptions};
use crate::self_hosted::{sleb128_size_i64, uleb128_size_u32, wasm_align_up_16};

/// Pure-Rust, zero-dependency direct WebAssembly 1.0 backend (no `rustc` or C compiler needed).
pub struct WasmDirectBackend;

impl Backend for WasmDirectBackend {
    fn name(&self) -> &'static str {
        "wasm-direct"
    }

    fn emit_source(&self, checked: &CheckedProgram, _opts: &CodegenOptions) -> String {
        match compile_to_wasm_bytes(checked) {
            Ok(bytes) => format!(";; Fang direct WASM 1.0 binary ({} bytes)\n", bytes.len()),
            Err(e) => format!(";; WasmDirectBackend unsupported: {}\n", e),
        }
    }

    fn build(
        &self,
        checked: &CheckedProgram,
        opts: &CodegenOptions,
    ) -> Result<BuildArtifact, String> {
        let bytes = compile_to_wasm_bytes(checked)?;
        if let Some(parent) = opts.output_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        fs::write(&opts.output_path, &bytes)
            .map_err(|e| format!("failed to write wasm '{}': {}", opts.output_path.display(), e))?;
        Ok(BuildArtifact {
            output_path: opts.output_path.clone(),
            generated_rust: format!(";; Fang direct WASM 1.0 binary ({} bytes)\n", bytes.len()),
            rust_path: None,
        })
    }
}

/// Return true if `ty` is a struct whose fields are all non-Unit FFI-safe scalars.
pub fn is_ffi_flat_struct<'a>(checked: &'a CheckedProgram, ty: &Type) -> Option<&'a StructDef> {
    if let Type::Struct(name) = ty {
        let def = checked.struct_map.get(name)?;
        if def.type_params.is_empty()
            && !def.fields.is_empty()
            && def.fields.iter().all(|f| f.ty.is_ffi_safe() && f.ty != Type::Unit)
        {
            return Some(def);
        }
    }
    None
}

/// Check if a type can be lowered directly by `WasmDirectBackend`.
pub fn is_wasm_supported_type(checked: &CheckedProgram, ty: &Type) -> bool {
    ty.is_ffi_safe() || ty.is_byte_slice() || is_ffi_flat_struct(checked, ty).is_some()
}

pub(crate) fn wasm_valtype(ty: &Type) -> Option<u8> {
    match ty {
        Type::Bool | Type::U8 | Type::I16 | Type::U16 | Type::I32 | Type::U32 | Type::Usize => {
            Some(0x7F) // i32
        }
        Type::I64 | Type::U64 => Some(0x7E), // i64
        Type::F64 => Some(0x7C),             // f64
        _ => None,
    }
}

fn scalar_byte_size(ty: &Type) -> u32 {
    match ty {
        Type::I64 | Type::U64 | Type::F64 => 8,
        _ => 4,
    }
}

pub fn struct_mem_layout(def: &StructDef) -> (Vec<(String, Type, u32)>, u32) {
    let mut off = 0u32;
    let mut fields = Vec::with_capacity(def.fields.len());
    for f in &def.fields {
        let sz = scalar_byte_size(&f.ty);
        if sz == 8 && !off.is_multiple_of(8) {
            off += 4;
        }
        fields.push((f.name.clone(), f.ty.clone(), off));
        off += sz;
    }
    let aligned = if !off.is_multiple_of(8) { off + 4 } else { off };
    (fields, aligned.max(8))
}

pub(crate) fn push_uleb32(out: &mut Vec<u8>, mut val: u32) {
    let expected = uleb128_size_u32(val) as usize;
    let start = out.len();
    loop {
        let mut b = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            b |= 0x80;
        }
        out.push(b);
        if val == 0 {
            break;
        }
    }
    debug_assert_eq!(out.len() - start, expected);
}

pub(crate) fn push_sleb64(out: &mut Vec<u8>, mut val: i64) {
    let expected = sleb128_size_i64(val) as usize;
    let start = out.len();
    loop {
        let b = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (b & 0x40) == 0) || (val == -1 && (b & 0x40) != 0);
        if done {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
    debug_assert_eq!(out.len() - start, expected);
}

pub(crate) fn push_sleb32(out: &mut Vec<u8>, val: i32) {
    push_sleb64(out, val as i64);
}

fn push_str(out: &mut Vec<u8>, s: &str) {
    push_uleb32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_uleb32(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

#[derive(Clone)]
pub(crate) enum LocalBinding {
    Scalar(u32),
    Slice { ptr: u32, len: u32 },
    Struct(HashMap<String, (u32, Type)>),
}

pub(crate) struct FnSigInfo {
    pub(crate) wasm_idx: u32,
    pub(crate) type_idx: u32,
    pub(crate) results: Vec<u8>,
}

pub(crate) struct Compiler<'a> {
    pub(crate) checked: &'a CheckedProgram,
    pub(crate) data: Vec<u8>,
    pub(crate) data_start: u32,
    pub(crate) const_scalars: HashMap<String, (i128, Type)>,
    pub(crate) const_bytes: HashMap<String, (u32, u32)>,
    pub(crate) fns: HashMap<String, FnSigInfo>,
    pub(crate) types: Vec<(Vec<u8>, Vec<u8>)>,
}

/// Compile a checked Fang program directly to a valid WebAssembly 1.0 binary.
pub fn compile_to_wasm_bytes(checked: &CheckedProgram) -> Result<Vec<u8>, String> {
    let mut ret_buf_size = 64u32;
    for s in &checked.program.structs {
        if let Some(def) = is_ffi_flat_struct(checked, &Type::Struct(s.name.clone())) {
            let (_, sz) = struct_mem_layout(def);
            ret_buf_size = ret_buf_size.max(sz);
        }
    }
    let data_start = wasm_align_up_16(ret_buf_size.min(2147483632));
    let mut c = Compiler {
        checked,
        data: Vec::new(),
        data_start,
        const_scalars: HashMap::new(),
        const_bytes: HashMap::new(),
        fns: HashMap::new(),
        types: Vec::new(),
    };

    for cd in &checked.program.consts {
        match &cd.value.kind {
            ExprKind::IntLit(n) => {
                c.const_scalars.insert(cd.name.clone(), (*n, cd.ty.clone()));
            }
            ExprKind::BoolLit(b) => {
                c.const_scalars.insert(cd.name.clone(), (if *b { 1 } else { 0 }, Type::Bool));
            }
            ExprKind::ByteStr(bytes) => {
                let addr = c.intern_bytes(bytes);
                c.const_bytes.insert(cd.name.clone(), (addr, bytes.len() as u32));
            }
            ExprKind::ArrayLit(items) if matches!(&cd.ty, Type::Array(t, _) if **t == Type::U8) => {
                let mut bytes = Vec::with_capacity(items.len());
                for it in items {
                    if let ExprKind::IntLit(v) = it.kind {
                        bytes.push(v as u8);
                    } else {
                        return Err(format!("non-constant byte in const array '{}'", cd.name));
                    }
                }
                let addr = c.intern_bytes(&bytes);
                c.const_bytes.insert(cd.name.clone(), (addr, bytes.len() as u32));
            }
            _ => return Err(format!("unsupported const '{}' for direct WASM", cd.name)),
        }
    }

    let user_fns: Vec<&Function> = checked
        .program
        .functions
        .iter()
        .filter(|f| f.name != "main" && !f.attrs.test && !f.attrs.prop_test)
        .collect();
    if user_fns.is_empty() {
        return Err("no exportable functions found for direct WASM".into());
    }

    for (i, f) in user_fns.iter().enumerate() {
        let mut params = Vec::new();
        for p in &f.params {
            if p.ty.is_byte_slice() {
                params.push(0x7F);
                params.push(0x7F);
            } else if let Some(def) = is_ffi_flat_struct(checked, &p.ty) {
                for fld in &def.fields {
                    params.push(wasm_valtype(&fld.ty).ok_or("unsupported struct field")?);
                }
            } else if let Some(vt) = wasm_valtype(&p.ty) {
                params.push(vt);
            } else {
                return Err(format!("unsupported param type '{}' in '{}'", p.ty, f.name));
            }
        }
        let results = if f.ret_type == Type::Unit || is_ffi_flat_struct(checked, &f.ret_type).is_some() {
            Vec::new()
        } else if let Some(vt) = wasm_valtype(&f.ret_type) {
            vec![vt]
        } else {
            return Err(format!("unsupported return type '{}' in '{}'", f.ret_type, f.name));
        };
        let type_idx = c.intern_type(params.clone(), results.clone());
        c.fns.insert(
            f.name.clone(),
            FnSigInfo {
                wasm_idx: i as u32,
                type_idx,
                results,
            },
        );
    }

    let alloc_idx = user_fns.len() as u32;
    let alloc_type = c.intern_type(vec![0x7F], vec![0x7F]);
    let reset_idx = alloc_idx + 1;
    let reset_type = c.intern_type(vec![], vec![]);

    let heap_base = wasm_align_up_16((c.data_start + c.data.len() as u32).min(2147483632));

    let mut bodies: Vec<Vec<u8>> = Vec::with_capacity(user_fns.len() + 2);
    for f in &user_fns {
        bodies.push(c.compile_fn(f)?);
    }
    bodies.push(emit_alloc_body());
    bodies.push(emit_reset_body(heap_base));

    let mut out = vec![0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];

    // Type section (1)
    let mut sec = Vec::new();
    push_uleb32(&mut sec, c.types.len() as u32);
    for (p, r) in &c.types {
        sec.push(0x60);
        push_uleb32(&mut sec, p.len() as u32);
        sec.extend_from_slice(p);
        push_uleb32(&mut sec, r.len() as u32);
        sec.extend_from_slice(r);
    }
    push_section(&mut out, 1, &sec);

    // Function section (3)
    sec.clear();
    push_uleb32(&mut sec, (user_fns.len() + 2) as u32);
    for f in &user_fns {
        push_uleb32(&mut sec, c.fns[&f.name].type_idx);
    }
    push_uleb32(&mut sec, alloc_type);
    push_uleb32(&mut sec, reset_type);
    push_section(&mut out, 3, &sec);

    // Memory section (5) — 1 page min, 256 pages max
    sec.clear();
    push_uleb32(&mut sec, 1);
    sec.push(0x01);
    push_uleb32(&mut sec, 1);
    push_uleb32(&mut sec, 256);
    push_section(&mut out, 5, &sec);

    // Global section (6) — global 0: mut i32 heap_ptr = heap_base
    sec.clear();
    push_uleb32(&mut sec, 1);
    sec.push(0x7F);
    sec.push(0x01);
    sec.push(0x41);
    push_sleb32(&mut sec, heap_base as i32);
    sec.push(0x0B);
    push_section(&mut out, 6, &sec);

    // Export section (7)
    sec.clear();
    let pub_exports: Vec<&Function> = user_fns.iter().copied().filter(|f| f.is_pub).collect();
    push_uleb32(&mut sec, (pub_exports.len() + 3) as u32);
    push_str(&mut sec, "memory");
    sec.push(0x02);
    push_uleb32(&mut sec, 0);
    push_str(&mut sec, "__fang_alloc");
    sec.push(0x00);
    push_uleb32(&mut sec, alloc_idx);
    push_str(&mut sec, "__fang_reset");
    sec.push(0x00);
    push_uleb32(&mut sec, reset_idx);
    for f in &pub_exports {
        push_str(&mut sec, &f.name);
        sec.push(0x00);
        push_uleb32(&mut sec, c.fns[&f.name].wasm_idx);
    }
    push_section(&mut out, 7, &sec);

    // Code section (10)
    sec.clear();
    push_uleb32(&mut sec, bodies.len() as u32);
    for b in &bodies {
        push_uleb32(&mut sec, b.len() as u32);
        sec.extend_from_slice(b);
    }
    push_section(&mut out, 10, &sec);

    // Data section (11)
    if !c.data.is_empty() {
        sec.clear();
        push_uleb32(&mut sec, 1);
        sec.push(0x00);
        sec.push(0x41);
        push_sleb32(&mut sec, c.data_start as i32);
        sec.push(0x0B);
        push_uleb32(&mut sec, c.data.len() as u32);
        sec.extend_from_slice(&c.data);
        push_section(&mut out, 11, &sec);
    }

    Ok(out)
}

fn emit_alloc_body() -> Vec<u8> {
    // param 0 = size (i32); locals: 1 = ptr (i32), 2 = next (i32), 3 = need_pages (i32)
    let mut b = vec![0x01, 0x03, 0x7F];
    // ptr = global.get 0
    b.extend_from_slice(&[0x23, 0x00, 0x21, 0x01]);
    // next = (ptr + size + 15) & -16
    b.extend_from_slice(&[0x20, 0x01, 0x20, 0x00, 0x6A, 0x41, 0x0F, 0x6A, 0x41, 0x70, 0x71, 0x21, 0x02]);
    // if next > (memory.size << 16)
    b.extend_from_slice(&[0x20, 0x02, 0x3F, 0x00, 0x41, 0x10, 0x74, 0x4B, 0x04, 0x40]);
    // need_pages = (next - (memory.size << 16) + 65535) >> 16
    b.extend_from_slice(&[0x20, 0x02, 0x3F, 0x00, 0x41, 0x10, 0x74, 0x6B]);
    b.push(0x41);
    push_sleb32(&mut b, 65535);
    b.extend_from_slice(&[0x6A, 0x41, 0x10, 0x76, 0x21, 0x03]);
    b.extend_from_slice(&[0x20, 0x03, 0x40, 0x00, 0x1A, 0x0B]);
    // global.set 0 = next; return ptr
    b.extend_from_slice(&[0x20, 0x02, 0x24, 0x00, 0x20, 0x01, 0x0B]);
    b
}

fn emit_reset_body(heap_base: u32) -> Vec<u8> {
    let mut b = vec![0x00, 0x41];
    push_sleb32(&mut b, heap_base as i32);
    b.extend_from_slice(&[0x24, 0x00, 0x0B]);
    b
}

impl<'a> Compiler<'a> {
    fn intern_type(&mut self, params: Vec<u8>, results: Vec<u8>) -> u32 {
        if let Some(pos) = self.types.iter().position(|t| t.0 == params && t.1 == results) {
            return pos as u32;
        }
        let idx = self.types.len() as u32;
        self.types.push((params, results));
        idx
    }

    pub(crate) fn intern_bytes(&mut self, bytes: &[u8]) -> u32 {
        let off = self.data_start + self.data.len() as u32;
        self.data.extend_from_slice(bytes);
        while !self.data.len().is_multiple_of(4) {
            self.data.push(0);
        }
        off
    }

    fn compile_fn(&mut self, f: &Function) -> Result<Vec<u8>, String> {
        let mut fc = FnCompiler {
            c: self,
            code: Vec::new(),
            extra_locals: Vec::new(),
            next_local: 0,
            env: HashMap::new(),
            depth: 0,
            loop_stack: Vec::new(),
            ret_type: f.ret_type.clone(),
        };
        for p in &f.params {
            if p.ty.is_byte_slice() {
                let ptr = fc.alloc_param();
                let len = fc.alloc_param();
                fc.env.insert(p.name.clone(), LocalBinding::Slice { ptr, len });
            } else if let Some(def) = is_ffi_flat_struct(fc.c.checked, &p.ty) {
                let mut fields = HashMap::new();
                for fld in &def.fields {
                    fields.insert(fld.name.clone(), (fc.alloc_param(), fld.ty.clone()));
                }
                fc.env.insert(p.name.clone(), LocalBinding::Struct(fields));
            } else {
                let param_idx = fc.alloc_param();
                fc.env.insert(p.name.clone(), LocalBinding::Scalar(param_idx));
            }
        }
        let has_res = !fc.c.fns[&f.name].results.is_empty();
        fc.emit_block(&f.body, has_res)?;
        if is_ffi_flat_struct(fc.c.checked, &f.ret_type).is_some() && f.body.tail.is_none() {
            // already written via explicit return
        }
        fc.code.push(0x0B);

        let mut body = Vec::new();
        push_uleb32(&mut body, fc.extra_locals.len() as u32);
        for vt in &fc.extra_locals {
            push_uleb32(&mut body, 1);
            body.push(*vt);
        }
        body.extend_from_slice(&fc.code);
        Ok(body)
    }
}

