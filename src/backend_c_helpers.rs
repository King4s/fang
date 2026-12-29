use std::fs;
use std::process::Command;

use crate::ast::{BinOp, Expr, ExprKind, Type, UnOp};
use crate::backend::{BuildArtifact, CodegenOptions};
use crate::backend_c::CEmitter;

pub(crate) fn compile_c_artifact(c_code: String, opts: &CodegenOptions) -> Result<BuildArtifact, String> {
    let c_path = opts
        .emit_rs
        .clone()
        .unwrap_or_else(|| opts.output_path.with_extension("c"));
    if let Some(parent) = c_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
    }
    fs::write(&c_path, &c_code).map_err(|e| format!("failed to write C file: {}", e))?;

    let cc = ["gcc", "clang"]
        .iter()
        .find(|tool| Command::new(tool).arg("--version").output().is_ok())
        .copied();

    let Some(cc) = cc else {
        return Err(format!(
            "emitted C11 source to '{}', but no C compiler (gcc/clang) was found on PATH",
            c_path.display()
        ));
    };

    let mut cmd = Command::new(cc);
    cmd.arg("-std=c11");
    if opts.release {
        cmd.arg("-O3");
    }
    cmd.arg("-o").arg(&opts.output_path).arg(&c_path).arg("-lm");
    let output = cmd.output().map_err(|e| format!("failed to run {}: {}", cc, e))?;
    if !output.status.success() {
        return Err(format!(
            "{} failed:\n{}",
            cc,
            String::from_utf8_lossy(&output.stderr)
        ));
    }

    Ok(BuildArtifact {
        output_path: opts.output_path.clone(),
        generated_rust: c_code,
        rust_path: Some(c_path),
    })
}

pub fn c_type(ty: &Type) -> &'static str {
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
        Type::Str | Type::String => "const char*",
        Type::Unit => "void",
        _ => "int64_t",
    }
}

pub(crate) fn fmt_int_lit_c(n: i128, ty: &Type) -> String {
    if matches!(ty, Type::U64 | Type::Usize) || n > i64::MAX as i128 {
        format!("{}ULL", n)
    } else if *ty == Type::U32 {
        format!("{}U", n)
    } else {
        format!("{}LL", n)
    }
}

pub(crate) fn fmt_unop_c(op: &UnOp, inner: &Expr, val_s: &str, res_ty: &Type) -> String {
    match op {
        UnOp::Not => format!("(!({}))", val_s),
        UnOp::Neg => {
            if let ExprKind::IntLit(n) = inner.kind {
                match (res_ty, n) {
                    (Type::I64, 9223372036854775808) => return "INT64_MIN".into(),
                    (Type::I32, 2147483648) => return "INT32_MIN".into(),
                    (Type::I16, 32768) => return "INT16_MIN".into(),
                    _ => {}
                }
            }
            if res_ty.is_int() {
                let ct = c_type(res_ty);
                format!("(({ct})(-(({ct})({v}))))", ct = ct, v = val_s)
            } else {
                format!("(-({}))", val_s)
            }
        }
    }
}

pub(crate) fn fmt_binop_c(
    op: &BinOp,
    l: &str,
    r: &str,
    lhs_ty: &Type,
    res_ty: &Type,
) -> String {
    if *op == BinOp::Implies {
        return format!("((!({})) || ({}))", l, r);
    }
    if *op == BinOp::Mod && *lhs_ty == Type::F64 {
        return format!("fmod({}, {})", l, r);
    }
    match op {
        BinOp::Shl => match res_ty {
            Type::U8 => format!("((uint8_t)(((unsigned int)(uint8_t)({l})) << ({r})))"),
            Type::U16 => format!("((uint16_t)(((unsigned int)(uint16_t)({l})) << ({r})))"),
            Type::I16 => format!("((int16_t)(((unsigned int)(uint16_t)({l})) << ({r})))"),
            Type::U32 => format!("(((uint32_t)({l})) << ({r}))"),
            Type::I32 => format!("((int32_t)(((uint32_t)({l})) << ({r})))"),
            Type::U64 => format!("(((uint64_t)({l})) << ({r}))"),
            Type::I64 => format!("((int64_t)(((uint64_t)({l})) << ({r})))"),
            Type::Usize => format!("(((size_t)({l})) << ({r}))"),
            _ => format!("(({l}) << ({r}))"),
        },
        BinOp::Shr => {
            if res_ty.is_int() {
                let ct = c_type(res_ty);
                format!("(({ct})((({ct})({l})) >> ({r})))", ct = ct, l = l, r = r)
            } else {
                format!("(({l}) >> ({r}))")
            }
        }
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Mod
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::BitXor => {
            if res_ty.is_int() {
                let ct = c_type(res_ty);
                format!(
                    "(({ct})((({ct})({l})) {op} (({ct})({r}))))",
                    ct = ct,
                    l = l,
                    op = op,
                    r = r
                )
            } else {
                format!("(({l}) {op} ({r}))")
            }
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            if lhs_ty.is_int() {
                let lct = c_type(lhs_ty);
                format!(
                    "((({lct})({l})) {op} (({lct})({r})))",
                    lct = lct,
                    l = l,
                    op = op,
                    r = r
                )
            } else {
                format!("(({l}) {op} ({r}))")
            }
        }
        BinOp::And => format!("(({l}) && ({r}))"),
        BinOp::Or => format!("(({l}) || ({r}))"),
        BinOp::Implies => unreachable!(),
    }
}

pub(crate) fn expr_may_have_effects(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::If { .. }
        | ExprKind::Match { .. }
        | ExprKind::Call { .. }
        | ExprKind::MethodCall { .. }
        | ExprKind::Try(_) => true,
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Var(_)
        | ExprKind::Result => false,
        ExprKind::Unary(_, a)
        | ExprKind::Deref(a)
        | ExprKind::Len(a)
        | ExprKind::Ref { expr: a, .. }
        | ExprKind::Cast { expr: a, .. }
        | ExprKind::FieldAccess { base: a, .. } => expr_may_have_effects(a),
        ExprKind::Binary(_, a, b) | ExprKind::Index { base: a, index: b } => {
            expr_may_have_effects(a) || expr_may_have_effects(b)
        }
        ExprKind::ArrayLit(es) => es.iter().any(expr_may_have_effects),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_may_have_effects(e)),
        ExprKind::EnumLit { payload, .. } => payload.as_deref().is_some_and(expr_may_have_effects),
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            expr_may_have_effects(lo) || expr_may_have_effects(hi) || expr_may_have_effects(body)
        }
        ExprKind::Old(inner) => expr_may_have_effects(inner),
    }
}

pub(crate) fn is_c_keyword_or_macro(name: &str) -> bool {
    matches!(
        name,
        // C11 keywords
        "auto" | "break" | "case" | "char" | "const" | "continue" | "default" | "do" | "double"
        | "else" | "enum" | "extern" | "float" | "for" | "goto" | "if" | "inline" | "int" | "long"
        | "register" | "restrict" | "return" | "short" | "signed" | "sizeof" | "static" | "struct"
        | "switch" | "typedef" | "union" | "unsigned" | "void" | "volatile" | "while" | "bool"
        | "true" | "false" | "_Bool" | "_Complex" | "_Generic" | "_Static_assert" | "_Alignas"
        | "_Alignof" | "_Atomic" | "_Imaginary" | "_Noreturn" | "_Thread_local"
        // Common C++ keywords (headers use extern "C")
        | "class" | "namespace" | "template" | "typename" | "new" | "delete" | "operator"
        | "private" | "protected" | "public" | "virtual" | "this" | "using"
        // Standard C11 macros and types
        | "NULL" | "EOF" | "RAND_MAX" | "EXIT_SUCCESS" | "EXIT_FAILURE" | "BUFSIZ" | "FILENAME_MAX"
        | "FOPEN_MAX" | "TMP_MAX" | "L_tmpnam" | "SEEK_SET" | "SEEK_CUR" | "SEEK_END" | "FILE"
        | "fpos_t" | "size_t" | "ptrdiff_t" | "wchar_t" | "max_align_t"
        | "int8_t" | "uint8_t" | "int16_t" | "uint16_t" | "int32_t" | "uint32_t"
        | "int64_t" | "uint64_t" | "intptr_t" | "uintptr_t" | "intmax_t" | "uintmax_t"
        | "INT8_MIN" | "INT8_MAX" | "UINT8_MAX" | "INT16_MIN" | "INT16_MAX" | "UINT16_MAX"
        | "INT32_MIN" | "INT32_MAX" | "UINT32_MAX" | "INT64_MIN" | "INT64_MAX" | "UINT64_MAX"
        | "SIZE_MAX" | "HUGE_VAL" | "HUGE_VALF" | "HUGE_VALL" | "INFINITY" | "NAN"
        | "FP_INFINITE" | "FP_NAN" | "FP_NORMAL" | "FP_SUBNORMAL" | "FP_ZERO"
        | "MATH_ERRNO" | "MATH_ERREXCEPT" | "stdin" | "stdout" | "stderr" | "errno"
        | "div_t" | "ldiv_t" | "lldiv_t"
    )
}

pub(crate) fn is_c_reserved_or_stdlib(name: &str) -> bool {
    if is_c_keyword_or_macro(name) {
        return true;
    }
    matches!(
        name,
        // stdlib.h
        "abs" | "labs" | "llabs" | "div" | "ldiv" | "lldiv" | "exit" | "abort" | "free"
        | "malloc" | "calloc" | "realloc" | "aligned_alloc" | "atexit" | "quick_exit" | "_Exit"
        | "atoi" | "atol" | "atoll" | "atof" | "strtol" | "strtoul" | "strtoll" | "strtoull"
        | "strtof" | "strtod" | "strtold" | "rand" | "srand" | "random" | "srandom"
        | "drand48" | "erand48" | "lrand48" | "nrand48" | "mrand48" | "jrand48" | "srand48"
        | "system" | "getenv" | "setenv" | "unsetenv" | "putenv" | "realpath" | "mkstemp"
        | "qsort" | "bsearch"
        // stdio.h
        | "printf" | "fprintf" | "sprintf" | "snprintf" | "vprintf" | "vfprintf" | "vsprintf"
        | "vsnprintf" | "dprintf" | "asprintf" | "scanf" | "fscanf" | "sscanf" | "puts"
        | "fputs" | "fgets" | "getline" | "getchar" | "putchar" | "fgetc" | "fputc" | "getc"
        | "putc" | "ungetc" | "fopen" | "fclose" | "fdopen" | "popen" | "pclose" | "fileno"
        | "fread" | "fwrite" | "fseek" | "ftell" | "rewind" | "fflush" | "feof" | "ferror"
        | "clearerr" | "perror" | "tmpfile" | "tmpnam" | "setbuf" | "setvbuf" | "remove" | "rename"
        // string.h / strings.h
        | "memcpy" | "memmove" | "memset" | "memcmp" | "memchr" | "bzero" | "bcopy" | "bcmp"
        | "strlen" | "strcmp" | "strncmp" | "strcpy" | "strncpy" | "strcat" | "strncat"
        | "strchr" | "strrchr" | "strstr" | "strtok" | "strdup" | "strspn" | "strcspn"
        | "strpbrk" | "strerror" | "strcoll" | "strxfrm" | "strcasecmp" | "strncasecmp"
        | "index" | "rindex" | "ffs"
        // math.h
        | "sqrt" | "sqrtf" | "fmod" | "fmodf" | "sin" | "sinf" | "cos" | "cosf" | "tan" | "tanf"
        | "asin" | "acos" | "atan" | "atan2" | "sinh" | "cosh" | "tanh" | "asinh" | "acosh"
        | "atanh" | "exp" | "expf" | "exp2" | "expm1" | "log" | "logf" | "log10" | "log2"
        | "log1p" | "pow" | "powf" | "ceil" | "ceilf" | "floor" | "floorf" | "fabs" | "fabsf"
        | "round" | "roundf" | "trunc" | "truncf" | "hypot" | "hypotf" | "cbrt" | "cbrtf"
        | "y0" | "y1" | "yn" | "j0" | "j1" | "jn" | "erf" | "erfc" | "fma" | "fmax" | "fmin"
        | "fdim" | "lgamma" | "tgamma" | "copysign" | "nextafter" | "nexttoward" | "remainder"
        | "remquo" | "rint" | "lrint" | "llrint" | "lround" | "llround" | "nearbyint" | "frexp"
        | "ldexp" | "modf" | "scalbn" | "scalbln" | "ilogb" | "logb" | "nan" | "nanf" | "nanl"
        | "isnan" | "isinf" | "isfinite" | "isnormal" | "signbit" | "fpclassify"
        | "isgreater" | "isgreaterequal" | "isless" | "islessequal" | "islessgreater"
        | "isunordered"
        // time.h / unistd.h
        | "time" | "clock" | "link" | "unlink" | "read" | "write" | "open" | "close"
    )
}

impl<'a> CEmitter<'a> {
    pub(crate) fn needs_runtime_check(&self, span: crate::ast::Span) -> bool {
        self.runtime_checks || self.unproved_spans.contains(&span)
    }

    pub(crate) fn emit_checked_int_binop(
        &mut self,
        op: &BinOp,
        l_tmp: &str,
        r_tmp: &str,
        lhs_ty: &Type,
        res_ty: &Type,
    ) -> String {
        let ct = c_type(res_ty);
        let unsigned_max = match res_ty {
            Type::U8 => Some("UINT8_MAX"),
            Type::U16 => Some("UINT16_MAX"),
            Type::U32 => Some("UINT32_MAX"),
            Type::U64 => Some("UINT64_MAX"),
            Type::Usize => Some("SIZE_MAX"),
            _ => None,
        };
        if let Some(max_lit) = unsigned_max {
            match op {
                BinOp::Add => {
                    self.line(&format!(
                        "if (({ct})({l}) > (({ct})({max}) - ({ct})({r}))) {{ fprintf(stderr, \"Fang runtime error: integer overflow\\n\"); abort(); }}",
                        ct = ct, l = l_tmp, max = max_lit, r = r_tmp
                    ));
                }
                BinOp::Sub => {
                    self.line(&format!(
                        "if (({ct})({l}) < ({ct})({r})) {{ fprintf(stderr, \"Fang runtime error: integer overflow\\n\"); abort(); }}",
                        ct = ct, l = l_tmp, r = r_tmp
                    ));
                }
                BinOp::Mul => {
                    self.line(&format!(
                        "if (({ct})({r}) != 0 && ({ct})({l}) > (({ct})({max}) / ({ct})({r}))) {{ fprintf(stderr, \"Fang runtime error: integer overflow\\n\"); abort(); }}",
                        ct = ct, l = l_tmp, max = max_lit, r = r_tmp
                    ));
                }
                _ => {}
            }
            return fmt_binop_c(op, l_tmp, r_tmp, lhs_ty, res_ty);
        }

        let narrow_signed = match res_ty {
            Type::I16 => Some(("INT16_MIN", "INT16_MAX")),
            Type::I32 => Some(("INT32_MIN", "INT32_MAX")),
            _ => None,
        };
        if let Some((min_lit, max_lit)) = narrow_signed {
            let res = self.fresh_tmp();
            self.line(&format!(
                "int64_t {res} = (int64_t)({l}) {op} (int64_t)({r});",
                res = res, l = l_tmp, op = op, r = r_tmp
            ));
            self.line(&format!(
                "if ({res} < {min} || {res} > {max}) {{ fprintf(stderr, \"Fang runtime error: integer overflow\\n\"); abort(); }}",
                res = res, min = min_lit, max = max_lit
            ));
            return format!("(({ct})({res}))", ct = ct, res = res);
        }

        if *res_ty == Type::I64 {
            match op {
                BinOp::Add => {
                    self.line(&format!(
                        "if ((({r}) > 0 && ({l}) > INT64_MAX - ({r})) || (({r}) < 0 && ({l}) < INT64_MIN - ({r}))) {{ fprintf(stderr, \"Fang runtime error: integer overflow\\n\"); abort(); }}",
                        l = l_tmp, r = r_tmp
                    ));
                }
                BinOp::Sub => {
                    self.line(&format!(
                        "if ((({r}) < 0 && ({l}) > INT64_MAX + ({r})) || (({r}) > 0 && ({l}) < INT64_MIN + ({r}))) {{ fprintf(stderr, \"Fang runtime error: integer overflow\\n\"); abort(); }}",
                        l = l_tmp, r = r_tmp
                    ));
                }
                BinOp::Mul => {
                    self.line(&format!(
                        "if ((({l}) > 0 && ((({r}) > 0 && ({l}) > INT64_MAX / ({r})) || (({r}) < 0 && ({r}) < INT64_MIN / ({l})))) || (({l}) < 0 && ((({r}) > 0 && ({l}) < INT64_MIN / ({r})) || (({r}) < 0 && ({l}) < INT64_MAX / ({r}))))) {{ fprintf(stderr, \"Fang runtime error: integer overflow\\n\"); abort(); }}",
                        l = l_tmp, r = r_tmp
                    ));
                }
                _ => {}
            }
        }
        fmt_binop_c(op, l_tmp, r_tmp, lhs_ty, res_ty)
    }

    pub(crate) fn emit_checked_int_neg(&mut self, v_tmp: &str, res_ty: &Type) {
        let min_lit = match res_ty {
            Type::I64 => Some("INT64_MIN"),
            Type::I32 => Some("INT32_MIN"),
            Type::I16 => Some("INT16_MIN"),
            _ => None,
        };
        if let Some(min_lit) = min_lit {
            self.line(&format!(
                "if (({v}) == {min}) {{ fprintf(stderr, \"Fang runtime error: integer overflow\\n\"); abort(); }}",
                v = v_tmp, min = min_lit
            ));
        }
    }

    pub(crate) fn emit_decl_zero(&mut self, name: &str, ty: &Type) {
        match ty {
            Type::Array(elem, n) => {
                let ct = self.c_ty(elem);
                self.line(&format!("{} {}[{}];", ct, name, n));
                self.line(&format!("memset({}, 0, sizeof({}));", name, name));
            }
            Type::Struct(_) | Type::Enum(_) => {
                let ct = self.c_ty(ty);
                self.line(&format!("{} {};", ct, name));
                self.line(&format!("memset(&{}, 0, sizeof({}));", name, name));
            }
            Type::Slice(inner) => {
                let ct = self.c_ty(inner);
                self.line(&format!("const {}* {} = NULL;", ct, name));
                self.line(&format!("size_t {}_len = 0;", name));
                self.slice_lens.insert(name.to_string(), format!("{}_len", name));
            }
            Type::MutSlice(inner) => {
                let ct = self.c_ty(inner);
                self.line(&format!("{}* {} = NULL;", ct, name));
                self.line(&format!("size_t {}_len = 0;", name));
                self.slice_lens.insert(name.to_string(), format!("{}_len", name));
            }
            Type::Unit => {}
            _ => {
                let ct = self.c_ty(ty);
                self.line(&format!("{} {} = 0;", ct, name));
            }
        }
    }

    pub(crate) fn emit_assign_val(&mut self, dst: &str, val_s: &str, ty: &Type) {
        match ty {
            Type::Array(_, _) => {
                self.line(&format!("memcpy({}, {}, sizeof({}));", dst, val_s, dst));
            }
            Type::Slice(_) | Type::MutSlice(_) => {
                let dl = self.lookup_slice_len(dst);
                let sl = self.lookup_slice_len(val_s);
                self.line(&format!("{} = {}; {} = {};", dst, val_s, dl, sl));
            }
            Type::Unit => {
                if !val_s.is_empty() && val_s != "((void)0)" {
                    self.line(&format!("{};", val_s));
                }
            }
            _ => {
                self.line(&format!("{} = {};", dst, val_s));
            }
        }
    }

    pub(crate) fn materialize(&mut self, val_s: String, ty: &Type) -> String {
        match ty {
            Type::Unit => val_s,
            Type::Array(elem, n) => {
                let tmp = self.fresh_tmp();
                let ct = self.c_ty(elem);
                self.line(&format!("{} {}[{}];", ct, tmp, n));
                self.line(&format!("memcpy({}, {}, sizeof({}));", tmp, val_s, tmp));
                self.slice_lens.insert(tmp.clone(), format!("{}ULL", n));
                tmp
            }
            Type::Slice(inner) => {
                let tmp = self.fresh_tmp();
                let ct = self.c_ty(inner);
                self.line(&format!("const {}* {} = {};", ct, tmp, val_s));
                if let Some(len) = self.slice_lens.get(&val_s).cloned() {
                    self.slice_lens.insert(tmp.clone(), len);
                }
                tmp
            }
            Type::MutSlice(inner) => {
                let tmp = self.fresh_tmp();
                let ct = self.c_ty(inner);
                self.line(&format!("{}* {} = {};", ct, tmp, val_s));
                if let Some(len) = self.slice_lens.get(&val_s).cloned() {
                    self.slice_lens.insert(tmp.clone(), len);
                }
                tmp
            }
            _ => {
                let tmp = self.fresh_tmp();
                let ct = self.c_ty(ty);
                self.line(&format!("{} {} = {};", ct, tmp, val_s));
                tmp
            }
        }
    }
}
