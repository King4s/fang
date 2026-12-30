use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::{CheckedProgram, Function, Type};
use crate::backend::{Backend, CodegenOptions, RustNativeBackend};
use crate::backend_c::{c_type, CBackend};
use crate::backend_c_helpers::{is_c_keyword_or_macro, is_c_reserved_or_stdlib};
use crate::backend_wasm::{is_ffi_flat_struct, is_wasm_supported_type};
use crate::bindgen_wasm::{emit_js_wasm_bindings, emit_ts_wasm_bindings};

fn is_ffi_param_ok(checked: &CheckedProgram, ty: &Type) -> bool {
    is_wasm_supported_type(checked, ty)
}

fn is_ffi_ret_ok(checked: &CheckedProgram, ty: &Type) -> bool {
    ty.is_ffi_safe() || is_ffi_flat_struct(checked, ty).is_some()
}

fn collect_flat_structs<'a>(
    checked: &'a CheckedProgram,
    exports: &[&Function],
) -> Vec<&'a crate::ast::StructDef> {
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    for f in exports {
        for p in &f.params {
            if let Some(def) = is_ffi_flat_struct(checked, &p.ty) {
                if seen.insert(def.name.clone()) {
                    out.push(def);
                }
            }
        }
        if let Some(def) = is_ffi_flat_struct(checked, &f.ret_type) {
            if seen.insert(def.name.clone()) {
                out.push(def);
            }
        }
    }
    out
}

/// Export verified Fang functions for C, TypeScript (WASM), Python (ctypes DLL/so), Go, or Rust.
/// For `--lang rust`, emits 100% safe, `#![forbid(unsafe_code)]`-compatible Rust by default.
pub fn generate_bindings(
    checked: &CheckedProgram,
    input: &Path,
    lang: &str,
    out_dir: &Path,
) -> Result<Vec<PathBuf>, String> {
    generate_bindings_with_options(checked, input, lang, out_dir, false)
}

/// Export verified Fang functions with explicit opt-in (`rust_unchecked = true`) for `unsafe`
/// check-eliminated Rust codegen.
pub fn generate_bindings_with_options(
    checked: &CheckedProgram,
    input: &Path,
    lang: &str,
    out_dir: &Path,
    rust_unchecked: bool,
) -> Result<Vec<PathBuf>, String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("failed to create output dir: {}", e))?;
    let stem = input
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("fang_lib");

    let scalar_exports: Vec<&Function> = checked
        .program
        .functions
        .iter()
        .filter(|f| {
            f.is_pub
                && f.name != "main"
                && !f.attrs.test
                && !f.attrs.prop_test
                && f.params.iter().all(|p| p.ty.is_ffi_safe())
                && f.ret_type.is_ffi_safe()
        })
        .collect();

    let rich_exports: Vec<&Function> = checked
        .program
        .functions
        .iter()
        .filter(|f| {
            f.is_pub
                && f.name != "main"
                && !f.attrs.test
                && !f.attrs.prop_test
                && f.params.iter().all(|p| is_ffi_param_ok(checked, &p.ty))
                && is_ffi_ret_ok(checked, &f.ret_type)
        })
        .collect();

    match lang {
        "c" => emit_c_bindings(checked, stem, out_dir, &rich_exports),
        "rust" => emit_rust_bindings(checked, stem, out_dir, rust_unchecked),
        "ts" => emit_ts_wasm_bindings(checked, stem, out_dir, &rich_exports, &scalar_exports),
        "js" => emit_js_wasm_bindings(checked, stem, out_dir, &rich_exports, &scalar_exports),
        "go" => emit_go_bindings(checked, stem, out_dir, &rich_exports),
        "python" => emit_python_bindings(checked, stem, out_dir, &rich_exports),
        "schema" => emit_tool_schema(stem, out_dir, &scalar_exports),
        other => Err(format!(
            "unsupported bindgen language '{}'; expected c, ts, js, python, go, rust, or schema",
            other
        )),
    }
}

fn emit_c_bindings(
    checked: &CheckedProgram,
    stem: &str,
    out_dir: &Path,
    exports: &[&Function],
) -> Result<Vec<PathBuf>, String> {
    let flat_structs = collect_flat_structs(checked, exports);
    for f in exports {
        if is_c_reserved_or_stdlib(&f.name) {
            return Err(format!(
                "cannot export pub fn '{}' in C bindings: name collides with a C keyword, macro, type, or stdlib symbol",
                f.name
            ));
        }
    }
    for st in &flat_structs {
        if is_c_reserved_or_stdlib(&st.name) {
            return Err(format!(
                "cannot export struct '{}' in C bindings: name collides with a C keyword, macro, type, or stdlib symbol",
                st.name
            ));
        }
        for fld in &st.fields {
            if is_c_keyword_or_macro(&fld.name) {
                return Err(format!(
                    "cannot export field '{}.{}' in C bindings: name collides with a C keyword, macro, or standard type",
                    st.name, fld.name
                ));
            }
        }
    }

    let h_path = out_dir.join(format!("{}.h", stem));
    let c_path = out_dir.join(format!("{}.c", stem));
    let guard = format!("FANG_{}_H", stem.to_uppercase());

    let mut hdr = format!(
        "/* Auto-generated by `fang bindgen --lang c` (verified Fang module) */\n\
         #ifndef {g}\n#define {g}\n\n#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n\
         #ifdef __cplusplus\nextern \"C\" {{\n#endif\n\n",
        g = guard
    );
    for st in &flat_structs {
        hdr.push_str("typedef struct {\n");
        for fld in &st.fields {
            hdr.push_str(&format!("    {} {};\n", c_type(&fld.ty), fld.name));
        }
        hdr.push_str(&format!("}} {};\n\n", st.name));
    }
    for f in exports {
        let mut params: Vec<String> = Vec::new();
        for p in &f.params {
            let pname = if is_c_keyword_or_macro(&p.name) {
                format!("fang_p_{}", p.name)
            } else {
                p.name.clone()
            };
            if p.ty.is_byte_slice() {
                params.push(format!("const uint8_t* {}", pname));
                params.push(format!("size_t {}_len", pname));
            } else {
                params.push(format!("{} {}", c_type(&p.ty), pname));
            }
        }
        let plist = if params.is_empty() { "void".into() } else { params.join(", ") };
        hdr.push_str(&format!("{} {}({});\n", c_type(&f.ret_type), f.name, plist));
    }
    hdr.push_str("\n#ifdef __cplusplus\n}\n#endif\n#endif\n");

    let exported_fns = exports.iter().map(|f| f.name.clone()).collect();
    let exported_structs = flat_structs.iter().map(|s| s.name.clone()).collect();
    let c_src = CBackend::try_emit_bindgen_source(checked, exported_fns, exported_structs)?;
    fs::write(&h_path, hdr).map_err(|e| e.to_string())?;
    fs::write(&c_path, c_src).map_err(|e| e.to_string())?;
    Ok(vec![h_path, c_path])
}

fn emit_rust_bindings(
    checked: &CheckedProgram,
    stem: &str,
    out_dir: &Path,
    rust_unchecked: bool,
) -> Result<Vec<PathBuf>, String> {
    let rs_path = out_dir.join(format!("{}.rs", stem));
    let opts = CodegenOptions {
        target: crate::backend::TargetSpec::Native,
        release: true,
        verified: rust_unchecked,
        emit_rs: None,
        output_path: out_dir.join(stem),
    };
    let raw = RustNativeBackend.emit_source(checked, &opts);
    let test_allow = if rust_unchecked {
        "#[cfg(test)]\n#[test]\n#[allow(unused_unsafe, unused_parens, unused_variables, unused_assignments, unused_mut, dead_code, clippy::all)]\n"
    } else {
        "#[cfg(test)]\n#[test]\n#[allow(unused_parens, unused_variables, unused_assignments, unused_mut, dead_code, clippy::all)]\n"
    };
    let fn_allow = if rust_unchecked {
        "#[allow(unused_unsafe, unused_parens, unused_assignments, dead_code, clippy::all)]\n"
    } else {
        "#[allow(unused_parens, unused_assignments, dead_code, clippy::all)]\n"
    };
    let test_names: Vec<&str> = checked
        .program
        .functions
        .iter()
        .filter(|f| f.attrs.test)
        .map(|f| f.name.as_str())
        .collect();
    let mut cleaned = String::new();
    let mut skip_main = false;
    let mut brace_depth: isize = 0;
    for l in raw.lines() {
        let trimmed = l.trim_start();
        if trimmed.starts_with("#![allow(") {
            continue;
        }
        if !rust_unchecked && trimmed == "// Generated by Fang (--unproved: runtime checks retained)" {
            cleaned.push_str("// Generated by Fang (verified safe Rust: 0 unsafe blocks, #![forbid(unsafe_code)] compatible)\n");
            continue;
        }
        if skip_main {
            for ch in l.chars() {
                if ch == '{' {
                    brace_depth += 1;
                } else if ch == '}' {
                    brace_depth -= 1;
                }
            }
            if brace_depth <= 0 {
                skip_main = false;
            }
            continue;
        }
        if !l.starts_with(' ') && trimmed.starts_with("fn main(") {
            skip_main = true;
            brace_depth = 0;
            for ch in l.chars() {
                if ch == '{' {
                    brace_depth += 1;
                } else if ch == '}' {
                    brace_depth -= 1;
                }
            }
            if brace_depth <= 0 {
                skip_main = false;
            }
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("fn ") {
            if test_names.iter().any(|tn| rest.starts_with(&format!("{}(", tn))) {
                cleaned.push_str(test_allow);
            } else if !l.starts_with(' ') {
                cleaned.push_str(fn_allow);
            }
        } else if !l.starts_with(' ') && trimmed.starts_with("pub fn ") {
            cleaned.push_str(fn_allow);
        }
        cleaned.push_str(l);
        cleaned.push('\n');
    }
    fs::write(&rs_path, cleaned).map_err(|e| e.to_string())?;
    Ok(vec![rs_path])
}

fn emit_python_bindings(
    checked: &CheckedProgram,
    stem: &str,
    out_dir: &Path,
    exports: &[&Function],
) -> Result<Vec<PathBuf>, String> {
    let lib_name = if cfg!(windows) {
        format!("{}.dll", stem)
    } else if cfg!(target_os = "macos") {
        format!("lib{}.dylib", stem)
    } else {
        format!("lib{}.so", stem)
    };
    let lib_path = out_dir.join(&lib_name);
    let py_path = out_dir.join(format!("{}.py", stem));

    let opts = CodegenOptions {
        target: crate::backend::TargetSpec::Native,
        release: true,
        verified: true,
        emit_rs: None,
        output_path: lib_path.clone(),
    };
    let mut rs = RustNativeBackend.emit_source(checked, &opts);
    let flat_structs = collect_flat_structs(checked, exports);
    for st in &flat_structs {
        for pat in [
            format!("pub struct {} {{", st.name),
            format!("struct {} {{", st.name),
        ] {
            if rs.contains(&pat) {
                rs = rs.replace(&pat, &format!("#[repr(C)]\n{}", pat));
                break;
            }
        }
    }
    for f in exports {
        let has_slice = f.params.iter().any(|p| p.ty.is_byte_slice());
        if !has_slice {
            let needle = format!("pub fn {}(", f.name);
            let repl = format!("#[no_mangle]\npub extern \"C\" fn {}(", f.name);
            rs = rs.replace(&needle, &repl);
        } else {
            let mut w_params = Vec::new();
            let mut w_body = String::new();
            let mut call_args = Vec::new();
            for p in &f.params {
                if p.ty.is_byte_slice() {
                    w_params.push(format!("{}_ptr: *const u8", p.name));
                    w_params.push(format!("{}_len: usize", p.name));
                    w_body.push_str(&format!(
                        "    let {}_s: &[u8] = if {}_len == 0 || {}_ptr.is_null() {{ &[] }} else {{ unsafe {{ std::slice::from_raw_parts({}_ptr, {}_len) }} }};\n",
                        p.name, p.name, p.name, p.name, p.name
                    ));
                    call_args.push(format!("{}_s", p.name));
                } else {
                    w_params.push(format!("{}: {}", p.name, crate::backend_expr::rust_type(&p.ty)));
                    call_args.push(p.name.clone());
                }
            }
            let ret = if f.ret_type == Type::Unit {
                String::new()
            } else {
                format!(" -> {}", crate::backend_expr::rust_type(&f.ret_type))
            };
            rs.push_str(&format!(
                "\n#[no_mangle]\npub extern \"C\" fn __fang_ffi_{}({}){} {{\n{}    {}({})\n}}\n",
                f.name,
                w_params.join(", "),
                ret,
                w_body,
                f.name,
                call_args.join(", ")
            ));
        }
    }

    let tmp_rs = std::env::temp_dir().join(format!("fang_py_{}_{}.rs", stem, std::process::id()));
    fs::write(&tmp_rs, &rs).map_err(|e| e.to_string())?;
    let out = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=cdylib", "-C", "opt-level=3", "-o"])
        .arg(&lib_path)
        .arg(&tmp_rs)
        .output()
        .map_err(|e| format!("failed to run rustc: {}", e))?;
    let _ = fs::remove_file(&tmp_rs);
    if !out.status.success() {
        return Err(format!(
            "rustc cdylib failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }

    let mut py = format!(
        "\"\"\"Auto-generated by `fang bindgen --lang python` (verified Fang native library).\"\"\"\n\
         import ctypes\nfrom pathlib import Path\n\n{helpers}_LIB = ctypes.CDLL(str(Path(__file__).with_name(\"{lib}\")))\n\n",
        helpers = crate::bindgen_req::PY_PREAMBLE_HELPERS,
        lib = lib_name
    );
    for st in &flat_structs {
        let flds: Vec<String> = st
            .fields
            .iter()
            .map(|fl| format!("(\"{}\", {})", fl.name, ctypes_type(&fl.ty)))
            .collect();
        let bounds: Vec<String> = st
            .fields
            .iter()
            .filter_map(|fl| {
                fl.ty
                    .int_bounds_for(64)
                    .map(|(min, max)| format!("\"{}\": ({}, {})", fl.name, min, max))
            })
            .collect();
        py.push_str(&format!(
            "class {name}(ctypes.Structure):\n    _fields_ = [{flds}]\n    _fang_bounds_ = {{{bounds}}}\n    def _fang_check_field(self, _n, _v):\n        _b = self._fang_bounds_.get(_n)\n        if _b is not None and (_fang_isinstance(_v, _fang_bool) or not _fang_isinstance(_v, _fang_int) or _v < _b[0] or _v > _b[1]):\n            raise _fang_ValueError(f\"Fang field '{{_n}}' out of range\")\n    def __init__(self, /, *__args, **__kwargs):\n        for (_k, _), _v in _fang_zip(self._fields_, __args):\n            self._fang_check_field(_k, _v)\n        for _k, _v in __kwargs.items():\n            self._fang_check_field(_k, _v)\n        super().__init__(*__args, **__kwargs)\n    def __setattr__(self, _n, _v):\n        self._fang_check_field(_n, _v)\n        super().__setattr__(_n, _v)\n\n",
            name = st.name,
            flds = flds.join(", "),
            bounds = bounds.join(", ")
        ));
    }
    let py_ctype = |ty: &Type| -> String {
        if let Some(def) = is_ffi_flat_struct(checked, ty) {
            def.name.clone()
        } else {
            ctypes_type(ty).to_string()
        }
    };
    for f in exports {
        let has_slice = f.params.iter().any(|p| p.ty.is_byte_slice());
        let sym = if has_slice {
            format!("__fang_ffi_{}", f.name)
        } else {
            f.name.clone()
        };
        let mut argtypes = Vec::new();
        let mut call_args = Vec::new();
        for p in &f.params {
            if p.ty.is_byte_slice() {
                argtypes.push("ctypes.c_char_p".into());
                argtypes.push("ctypes.c_size_t".into());
                call_args.push(format!("_fang_bytes({})", p.name));
                call_args.push(format!("_fang_len({})", p.name));
            } else {
                argtypes.push(py_ctype(&p.ty));
                call_args.push(p.name.clone());
            }
        }
        let ret = if f.ret_type == Type::Unit {
            "None".into()
        } else {
            py_ctype(&f.ret_type)
        };
        py.push_str(&format!("_LIB.{}.argtypes = [{}]\n", sym, argtypes.join(", ")));
        py.push_str(&format!("_LIB.{}.restype = {}\n", sym, ret));
        let pnames: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
        let arg_checks = crate::bindgen_req::emit_python_arg_checks(checked, f);
        let (req_checks, _skipped, uses_dm) = crate::bindgen_req::emit_python_requires(checked, f);
        if uses_dm && !py.contains("def _fang_tdiv(") {
            py.push_str(crate::bindgen_req::PY_TDIV_HELPERS);
        }
        py.push_str(&format!("def {}({}):\n", f.name, pnames.join(", ")));
        for chk in arg_checks.into_iter().chain(req_checks) {
            py.push_str(&format!("    {}\n", chk));
        }
        py.push_str(&format!("    return _LIB.{}({})\n\n", sym, call_args.join(", ")));
    }
    fs::write(&py_path, py).map_err(|e| e.to_string())?;
    Ok(vec![lib_path, py_path])
}

fn emit_go_bindings(
    checked: &CheckedProgram,
    stem: &str,
    out_dir: &Path,
    exports: &[&Function],
) -> Result<Vec<PathBuf>, String> {
    let mut files = emit_c_bindings(checked, stem, out_dir, exports)?;
    let go_path = out_dir.join(format!("{}.go", stem));
    let uses_slice = exports.iter().any(|f| f.params.iter().any(|p| p.ty.is_byte_slice()));
    let unsafe_import = if uses_slice { "import \"unsafe\"\n\n" } else { "\n" };
    let mut go = format!(
        "// Auto-generated by `fang bindgen --lang go` (verified Fang cgo wrapper)\n\
         package fang\n\n\
         /*\n#include \"{stem}.h\"\n*/\nimport \"C\"\n{u}",
        stem = stem,
        u = unsafe_import
    );
    for f in exports {
        let mut params = Vec::new();
        let mut args = Vec::new();
        let mut preamble = String::new();
        for p in &f.params {
            if p.ty.is_byte_slice() {
                params.push(format!("{} []byte", p.name));
                preamble.push_str(&format!(
                    "\tvar {}_ptr *C.uint8_t\n\tif len({}) > 0 {{\n\t\t{}_ptr = (*C.uint8_t)(unsafe.Pointer(&{}[0]))\n\t}}\n",
                    p.name, p.name, p.name, p.name
                ));
                args.push(format!("{}_ptr", p.name));
                args.push(format!("C.size_t(len({}))", p.name));
            } else if let Some(def) = is_ffi_flat_struct(checked, &p.ty) {
                params.push(format!("{} C.{}", p.name, def.name));
                args.push(p.name.clone());
            } else {
                params.push(format!("{} {}", p.name, go_type(&p.ty)));
                args.push(format!("C.{}({})", go_cgo_type(&p.ty), p.name));
            }
        }
        let (go_reqs, _) = crate::bindgen_req::emit_go_requires(checked, f);
        for chk in go_reqs {
            preamble.push_str(&format!("\t{}\n", chk));
        }
        let gname = capitalize(&f.name);
        if f.ret_type == Type::Unit {
            go.push_str(&format!(
                "func {}({}) {{\n{}\tC.{}({})\n}}\n\n",
                gname,
                params.join(", "),
                preamble,
                f.name,
                args.join(", ")
            ));
        } else if let Some(def) = is_ffi_flat_struct(checked, &f.ret_type) {
            go.push_str(&format!(
                "func {}({}) C.{} {{\n{}\treturn C.{}({})\n}}\n\n",
                gname,
                params.join(", "),
                def.name,
                preamble,
                f.name,
                args.join(", ")
            ));
        } else {
            go.push_str(&format!(
                "func {}({}) {} {{\n{}\treturn {}(C.{}({}))\n}}\n\n",
                gname,
                params.join(", "),
                go_type(&f.ret_type),
                preamble,
                go_type(&f.ret_type),
                f.name,
                args.join(", ")
            ));
        }
    }
    fs::write(&go_path, go).map_err(|e| e.to_string())?;
    files.push(go_path);
    Ok(files)
}

fn emit_tool_schema(
    stem: &str,
    out_dir: &Path,
    exports: &[&Function],
) -> Result<Vec<PathBuf>, String> {
    use crate::json::JsonValue;
    let schema_path = out_dir.join(format!("{}.tools.json", stem));
    let tools: Vec<JsonValue> = exports
        .iter()
        .map(|f| {
            let props: Vec<(&str, JsonValue)> = f
                .params
                .iter()
                .map(|p| {
                    let jty = match &p.ty {
                        Type::F64 => "number",
                        Type::Bool => "boolean",
                        Type::Str | Type::String => "string",
                        _ => "integer",
                    };
                    (
                        p.name.as_str(),
                        JsonValue::obj(vec![
                            ("type", JsonValue::Str(jty.into())),
                            ("fang_type", JsonValue::Str(p.ty.to_string())),
                        ]),
                    )
                })
                .collect();
            let req: Vec<JsonValue> = f
                .params
                .iter()
                .map(|p| JsonValue::Str(p.name.clone()))
                .collect();
            JsonValue::obj(vec![
                ("name", JsonValue::Str(f.name.clone())),
                (
                    "description",
                    JsonValue::Str(format!(
                        "Formally verified Fang function '{}' returning {}.",
                        f.name, f.ret_type
                    )),
                ),
                (
                    "input_schema",
                    JsonValue::obj(vec![
                        ("type", JsonValue::Str("object".into())),
                        ("properties", JsonValue::obj(props)),
                        ("required", JsonValue::Array(req)),
                    ]),
                ),
                (
                    "x_fang_verified",
                    JsonValue::obj(vec![
                        ("returns", JsonValue::Str(f.ret_type.to_string())),
                        ("requires_count", JsonValue::Int(f.requires.len() as i64)),
                        ("ensures_count", JsonValue::Int(f.ensures.len() as i64)),
                        ("total", JsonValue::Bool(f.attrs.total)),
                    ]),
                ),
            ])
        })
        .collect();
    let doc = JsonValue::obj(vec![
        ("schema", JsonValue::Str("fang.tool-schema/v1".into())),
        ("module", JsonValue::Str(stem.into())),
        ("tools", JsonValue::Array(tools)),
    ]);
    fs::write(&schema_path, doc.to_json()).map_err(|e| e.to_string())?;
    Ok(vec![schema_path])
}

fn go_type(ty: &Type) -> &'static str {
    match ty {
        Type::I64 => "int64",
        Type::U64 => "uint64",
        Type::I32 => "int32",
        Type::U32 => "uint32",
        Type::I16 => "int16",
        Type::U16 => "uint16",
        Type::U8 => "uint8",
        Type::Usize => "uint",
        Type::F64 => "float64",
        Type::Bool => "bool",
        _ => "int64",
    }
}

fn go_cgo_type(ty: &Type) -> &'static str {
    match ty {
        Type::I64 => "int64_t",
        Type::U64 => "uint64_t",
        Type::I32 => "int32_t",
        Type::U32 => "uint32_t",
        Type::I16 => "int16_t",
        Type::U16 => "uint16_t",
        Type::U8 => "uint8_t",
        Type::Usize => "size_t",
        Type::F64 => "double",
        Type::Bool => "bool",
        _ => "int64_t",
    }
}

fn ctypes_type(ty: &Type) -> &'static str {
    match ty {
        Type::I64 => "ctypes.c_int64",
        Type::U64 => "ctypes.c_uint64",
        Type::I32 => "ctypes.c_int32",
        Type::U32 => "ctypes.c_uint32",
        Type::I16 => "ctypes.c_int16",
        Type::U16 => "ctypes.c_uint16",
        Type::U8 => "ctypes.c_uint8",
        Type::Usize => "ctypes.c_size_t",
        Type::F64 => "ctypes.c_double",
        Type::Bool => "ctypes.c_bool",
        _ => "ctypes.c_int64",
    }
}

fn capitalize(s: &str) -> String {
    let mut c = s.chars();
    match c.next() {
        None => String::new(),
        Some(f) => f.to_uppercase().collect::<String>() + c.as_str(),
    }
}
