use std::fs;
use std::path::{Path, PathBuf};

use crate::ast::{CheckedProgram, Function, StructDef, Type};
use crate::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use crate::backend_wasm::{compile_to_wasm_bytes, is_ffi_flat_struct, struct_mem_layout};

fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        None => String::new(),
        Some(c) => c.to_uppercase().collect::<String>() + chars.as_str(),
    }
}

pub(crate) fn js_ts_type(checked: &CheckedProgram, ty: &Type) -> String {
    if ty.is_byte_slice() {
        return "Uint8Array".into();
    }
    if let Some(def) = is_ffi_flat_struct(checked, ty) {
        return def.name.clone();
    }
    match ty {
        Type::I64 | Type::U64 => "bigint".into(),
        Type::Bool => "boolean".into(),
        Type::Unit => "void".into(),
        _ => "number".into(),
    }
}

fn js_wrap_return(ret_ty: &Type, expr: &str) -> String {
    match ret_ty {
        Type::Bool => format!("Boolean({})", expr),
        Type::U8 => format!("({} & 0xff)", expr),
        Type::U16 => format!("({} & 0xffff)", expr),
        Type::I16 => format!("(({} << 16) >> 16)", expr),
        Type::U32 | Type::Usize => format!("({} >>> 0)", expr),
        Type::U64 => format!("BigInt.asUintN(64, {})", expr),
        _ => expr.to_string(),
    }
}

fn dataview_read(ty: &Type, off: u32) -> String {
    match ty {
        Type::I64 => format!("dv.getBigInt64({}, true)", off),
        Type::U64 => format!("dv.getBigUint64({}, true)", off),
        Type::F64 => format!("dv.getFloat64({}, true)", off),
        Type::Bool => format!("dv.getInt32({}, true) !== 0", off),
        Type::U8 => format!("dv.getUint32({}, true) & 0xff", off),
        Type::U16 => format!("dv.getUint32({}, true) & 0xffff", off),
        Type::I16 => format!("(dv.getInt32({}, true) << 16) >> 16", off),
        Type::U32 | Type::Usize => format!("dv.getUint32({}, true)", off),
        _ => format!("dv.getInt32({}, true)", off),
    }
}

fn emit_ts_interfaces(checked: &CheckedProgram, exports: &[&Function]) -> String {
    let mut seen = std::collections::BTreeSet::new();
    let mut out = String::new();
    for f in exports {
        for p in &f.params {
            if let Some(def) = is_ffi_flat_struct(checked, &p.ty) {
                if seen.insert(def.name.clone()) {
                    out.push_str(&format_ts_struct(checked, def));
                }
            }
        }
        if let Some(def) = is_ffi_flat_struct(checked, &f.ret_type) {
            if seen.insert(def.name.clone()) {
                out.push_str(&format_ts_struct(checked, def));
            }
        }
    }
    out
}

fn format_ts_struct(checked: &CheckedProgram, def: &StructDef) -> String {
    let mut s = format!("export interface {} {{\n", def.name);
    for fld in &def.fields {
        s.push_str(&format!("  {}: {};\n", fld.name, js_ts_type(checked, &fld.ty)));
    }
    s.push_str("}\n\n");
    s
}

fn emit_js_wrapper_method(checked: &CheckedProgram, f: &Function, uses_dm_any: &mut bool) -> String {
    let pnames: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
    let mut pre = Vec::new();
    let mut call_args = Vec::new();
    let mut uses_alloc = false;

    for p in &f.params {
        if p.ty.is_byte_slice() {
            uses_alloc = true;
            pre.push(format!(
                "const {n}_b = {n} instanceof Uint8Array ? {n} : new Uint8Array({n}); const {n}_p = instance.exports.__fang_alloc({n}_b.length); new Uint8Array(instance.exports.memory.buffer, {n}_p, {n}_b.length).set({n}_b);",
                n = p.name
            ));
            call_args.push(format!("{}_p", p.name));
            call_args.push(format!("{}_b.length", p.name));
        } else if let Some(def) = is_ffi_flat_struct(checked, &p.ty) {
            for fld in &def.fields {
                if matches!(fld.ty, Type::I64 | Type::U64) {
                    call_args.push(format!("BigInt({}.{})", p.name, fld.name));
                } else {
                    call_args.push(format!("{}.{}", p.name, fld.name));
                }
            }
        } else if matches!(p.ty, Type::I64 | Type::U64) {
            call_args.push(format!("BigInt({})", p.name));
        } else {
            call_args.push(p.name.clone());
        }
    }

    let call = format!("instance.exports.{}({})", f.name, call_args.join(", "));
    let reset = if uses_alloc {
        " instance.exports.__fang_reset();"
    } else {
        ""
    };
    let body = if let Some(def) = is_ffi_flat_struct(checked, &f.ret_type) {
        let (layout, sz) = struct_mem_layout(def);
        let fields: Vec<String> = layout
            .iter()
            .map(|(fnm, fty, off)| format!("{}: {}", fnm, dataview_read(fty, *off)))
            .collect();
        format!(
            "{} {};{} const dv = new DataView(instance.exports.memory.buffer, 0, {}); return {{ {} }};",
            pre.join(" "),
            call,
            reset,
            sz,
            fields.join(", ")
        )
    } else if f.ret_type == Type::Unit {
        format!("{} {};{}", pre.join(" "), call, reset)
    } else {
        let wrapped = js_wrap_return(&f.ret_type, &call);
        format!("{} const __r = {};{} return __r;", pre.join(" "), wrapped, reset)
    };
    let arg_checks = crate::bindgen_req::emit_js_arg_checks(checked, f).join(" ");
    let (req_lines, _, uses_dm) = crate::bindgen_req::emit_js_requires(checked, f);
    *uses_dm_any |= uses_dm;
    let reqs = req_lines.join(" ");
    let mut prefix = String::new();
    if !arg_checks.is_empty() {
        prefix.push_str(&arg_checks);
        prefix.push(' ');
    }
    if !reqs.is_empty() {
        prefix.push_str(&reqs);
        prefix.push(' ');
    }
    format!("    {}({}) {{ {}{} }},\n", f.name, pnames.join(", "), prefix, body.trim())
}

fn build_wasm_file(
    checked: &CheckedProgram,
    wasm_path: &Path,
) -> Result<bool, String> {
    let report = crate::verify_program_with_ptr_bits(checked, crate::prover::SolverMode::Builtin, 32);
    if !report.is_ok() {
        return Err(format!(
            "WASM 32-bit verification failed ({} failed, {} unknown out of {} VCs; note `usize` is 32-bit in WASM)",
            report.failed, report.unknown, report.total_vcs
        ));
    }
    if let Ok(bytes) = compile_to_wasm_bytes(checked) {
        fs::write(wasm_path, bytes).map_err(|e| e.to_string())?;
        return Ok(true); // direct zero-rustc WASM
    }
    let opts = CodegenOptions {
        target: TargetSpec::Wasm32,
        release: true,
        verified: true,
        emit_rs: None,
        output_path: wasm_path.to_path_buf(),
    };
    RustNativeBackend.build(checked, &opts)?;
    Ok(false)
}

pub(crate) fn emit_js_wasm_bindings(
    checked: &CheckedProgram,
    stem: &str,
    out_dir: &Path,
    wasm_exports: &[&Function],
    scalar_exports: &[&Function],
) -> Result<Vec<PathBuf>, String> {
    let wasm_path = out_dir.join(format!("{}.wasm", stem));
    let mjs_path = out_dir.join(format!("{}.mjs", stem));
    let dts_path = out_dir.join(format!("{}.d.ts", stem));

    let used_direct = build_wasm_file(checked, &wasm_path)?;
    let exports = if used_direct { wasm_exports } else { scalar_exports };

    let name = capitalize(stem);
    let mut mjs = format!(
        "// Auto-generated by `fang bindgen --lang js` (verified Fang WASM ES module)\n\
         // Compatible with Node, Deno, Bun, browsers, and Cloudflare Workers.\n\
         export async function load{name}(wasmBytesOrUrl) {{\n\
           let instance;\n\
           if (wasmBytesOrUrl instanceof ArrayBuffer || ArrayBuffer.isView(wasmBytesOrUrl)) {{\n\
             ({{ instance }} = await WebAssembly.instantiate(wasmBytesOrUrl, {{}}));\n\
           }} else {{\n\
             const res = await fetch(wasmBytesOrUrl ?? new URL('./{stem}.wasm', import.meta.url));\n\
             const buf = await res.arrayBuffer();\n\
             ({{ instance }} = await WebAssembly.instantiate(buf, {{}}));\n\
           }}\n\
           return {{\n",
        name = name,
        stem = stem
    );
    let mut dts = format!(
        "// Auto-generated by `fang bindgen --lang js`\n{}export interface {name}Exports {{\n",
        emit_ts_interfaces(checked, exports),
        name = name
    );
    let mut methods = String::new();
    let mut uses_dm_any = false;
    for f in exports {
        if used_direct {
            methods.push_str(&emit_js_wrapper_method(checked, f, &mut uses_dm_any));
        } else {
            let pnames: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
            let call_args: Vec<String> = f
                .params
                .iter()
                .map(|p| {
                    if matches!(p.ty, Type::I64 | Type::U64) {
                        format!("BigInt({})", p.name)
                    } else {
                        p.name.clone()
                    }
                })
                .collect();
            let call_expr = format!("instance.exports.{}({})", f.name, call_args.join(", "));
            let body = if f.ret_type == Type::Unit {
                format!("{};", call_expr)
            } else {
                format!("return {};", js_wrap_return(&f.ret_type, &call_expr))
            };
            let arg_checks = crate::bindgen_req::emit_js_arg_checks(checked, f).join(" ");
            let (req_lines, _, uses_dm) = crate::bindgen_req::emit_js_requires(checked, f);
            uses_dm_any |= uses_dm;
            let reqs = req_lines.join(" ");
            let mut prefix = String::new();
            if !arg_checks.is_empty() {
                prefix.push_str(&arg_checks);
                prefix.push(' ');
            }
            if !reqs.is_empty() {
                prefix.push_str(&reqs);
                prefix.push(' ');
            }
            methods.push_str(&format!("    {}({}) {{ {}{} }},\n", f.name, pnames.join(", "), prefix, body));
        }
        let ptypes: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, js_ts_type(checked, &p.ty)))
            .collect();
        dts.push_str(&format!(
            "  {}({}): {};\n",
            f.name,
            ptypes.join(", "),
            js_ts_type(checked, &f.ret_type)
        ));
    }
    if uses_dm_any {
        mjs = format!("{}{}", crate::bindgen_req::JS_TDIV_HELPERS, mjs);
    }
    mjs.push_str(&methods);
    mjs.push_str("  };\n}\n");
    dts.push_str(&format!(
        "}}\nexport function load{name}(wasmBytesOrUrl?: ArrayBuffer | ArrayBufferView | string | URL): Promise<{name}Exports>;\n",
        name = name
    ));

    fs::write(&mjs_path, mjs).map_err(|e| e.to_string())?;
    fs::write(&dts_path, dts).map_err(|e| e.to_string())?;
    Ok(vec![wasm_path, mjs_path, dts_path])
}

pub(crate) fn emit_ts_wasm_bindings(
    checked: &CheckedProgram,
    stem: &str,
    out_dir: &Path,
    wasm_exports: &[&Function],
    scalar_exports: &[&Function],
) -> Result<Vec<PathBuf>, String> {
    let wasm_path = out_dir.join(format!("{}.wasm", stem));
    let ts_path = out_dir.join(format!("{}.ts", stem));

    let used_direct = build_wasm_file(checked, &wasm_path)?;
    let exports = if used_direct { wasm_exports } else { scalar_exports };

    let mut ts = format!(
        "// Auto-generated by `fang bindgen --lang ts` (verified Fang WASM module)\n\
         {}export interface {name}Exports {{\n",
        emit_ts_interfaces(checked, exports),
        name = capitalize(stem)
    );
    for f in exports {
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, js_ts_type(checked, &p.ty)))
            .collect();
        ts.push_str(&format!(
            "  {}({}): {};\n",
            f.name,
            params.join(", "),
            js_ts_type(checked, &f.ret_type)
        ));
    }
    ts.push_str(&format!(
        "}}\n\nexport async function load{name}(wasmUrl: string | URL = './{stem}.wasm'): Promise<{name}Exports> {{\n\
         \tconst bytes = await (await fetch(wasmUrl)).arrayBuffer();\n\
         \tconst {{ instance }} = await WebAssembly.instantiate(bytes, {{}});\n",
        name = capitalize(stem),
        stem = stem
    ));
    if used_direct {
        let mut methods = String::new();
        let mut uses_dm_any = false;
        for f in exports {
            methods.push_str(&emit_js_wrapper_method(checked, f, &mut uses_dm_any));
        }
        if uses_dm_any {
            ts = format!("{}{}", crate::bindgen_req::JS_TDIV_HELPERS, ts);
        }
        ts.push_str("\treturn {\n");
        ts.push_str(&methods);
        ts.push_str("\t} as unknown as ");
        ts.push_str(&capitalize(stem));
        ts.push_str("Exports;\n}\n");
    } else {
        ts.push_str(&format!(
            "\treturn instance.exports as unknown as {}Exports;\n}}\n",
            capitalize(stem)
        ));
    }

    fs::write(&ts_path, ts).map_err(|e| e.to_string())?;
    Ok(vec![wasm_path, ts_path])
}
