use std::collections::{HashMap, HashSet};
use crate::ast::{BinOp, Expr, ExprKind, Type, UnOp};
use crate::backend_c::CEmitter;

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
        ExprKind::Forall { lo, hi, body, .. } => {
            expr_may_have_effects(lo) || expr_may_have_effects(hi) || expr_may_have_effects(body)
        }
    }
}

pub(crate) fn is_c_reserved_or_stdlib(name: &str) -> bool {
    matches!(
        name,
        "auto" | "break" | "case" | "char" | "const" | "continue" | "default" | "do" | "double"
        | "else" | "enum" | "extern" | "float" | "for" | "goto" | "if" | "inline" | "int" | "long"
        | "register" | "restrict" | "return" | "short" | "signed" | "sizeof" | "static" | "struct"
        | "switch" | "typedef" | "union" | "unsigned" | "void" | "volatile" | "while" | "bool"
        | "true" | "false" | "NULL" | "EOF" | "_Bool" | "_Complex" | "_Generic" | "_Static_assert"
        | "_Alignas" | "_Alignof" | "_Atomic" | "_Imaginary" | "_Noreturn" | "_Thread_local"
        | "abs" | "labs" | "llabs" | "div" | "ldiv" | "exit" | "abort" | "free" | "malloc"
        | "calloc" | "realloc" | "atoi" | "atol" | "atof" | "rand" | "srand" | "system" | "getenv"
        | "qsort" | "bsearch" | "printf" | "fprintf" | "sprintf" | "snprintf" | "puts" | "getchar"
        | "putchar" | "fopen" | "fclose" | "remove" | "rename" | "memcpy" | "memmove" | "memset"
        | "memcmp" | "strlen" | "strcmp" | "strcpy" | "strncpy" | "sqrt" | "fmod" | "sin" | "cos"
        | "tan" | "asin" | "acos" | "atan" | "atan2" | "exp" | "log" | "log10" | "pow" | "ceil"
        | "floor" | "fabs" | "round" | "trunc" | "isnan" | "isinf" | "min" | "max" | "index"
        | "rindex" | "time" | "clock" | "link" | "unlink" | "read" | "write" | "open" | "close"
    )
}

pub(crate) fn fmt_val_eq_c(ty: &Type, a: &str, b: &str) -> String {
    match ty {
        Type::Struct(name) | Type::Enum(name) => format!("__fang_eq_{}({}, {})", name, a, b),
        _ => format!("(({}) == ({}))", a, b),
    }
}

impl<'a> CEmitter<'a> {
    pub(crate) fn c_fn_name(&self, name: &str) -> String {
        if name == "main" {
            return "main".into();
        }
        let is_pub = self.checked.fn_map.get(name).is_some_and(|f| f.is_pub);
        if is_pub && (self.skip_main || !is_c_reserved_or_stdlib(name)) {
            name.to_string()
        } else {
            format!("__fang_fn_{}", name)
        }
    }

    pub(crate) fn lookup_slice_len(&self, base_c: &str) -> String {
        self.slice_lens
            .get(base_c)
            .cloned()
            .unwrap_or_else(|| format!("{}_len", base_c))
    }

    pub(crate) fn emit_sorted_types_and_eq_helpers(&mut self) {
        let mut s_map = HashMap::new();
        let mut e_map = HashMap::new();
        let mut all_names = Vec::new();
        for s in &self.checked.program.structs {
            s_map.insert(s.name.as_str(), s);
            all_names.push(s.name.as_str());
        }
        for e in &self.checked.program.enums {
            e_map.insert(e.name.as_str(), e);
            all_names.push(e.name.as_str());
        }
        fn collect_dep<'b>(ty: &'b Type, out: &mut Vec<&'b str>) {
            match ty {
                Type::Array(inner, _) => collect_dep(inner, out),
                Type::Struct(n) | Type::Enum(n) => out.push(n.as_str()),
                _ => {}
            }
        }
        fn visit<'b>(
            name: &'b str,
            s_map: &HashMap<&'b str, &'b crate::ast::StructDef>,
            e_map: &HashMap<&'b str, &'b crate::ast::EnumDef>,
            visiting: &mut HashSet<&'b str>,
            visited: &mut HashSet<&'b str>,
            order: &mut Vec<&'b str>,
        ) {
            if visited.contains(name) || !visiting.insert(name) {
                return;
            }
            let mut deps = Vec::new();
            if let Some(s) = s_map.get(name) {
                for f in &s.fields { collect_dep(&f.ty, &mut deps); }
            } else if let Some(e) = e_map.get(name) {
                for v in &e.variants {
                    if let Some(p) = &v.payload { collect_dep(p, &mut deps); }
                }
            }
            for d in deps { visit(d, s_map, e_map, visiting, visited, order); }
            visiting.remove(name);
            visited.insert(name);
            order.push(name);
        }
        let (mut visiting, mut visited, mut order) = (HashSet::new(), HashSet::new(), Vec::new());
        for n in all_names { visit(n, &s_map, &e_map, &mut visiting, &mut visited, &mut order); }
        for name in &order {
            if let Some(s) = s_map.get(name) { self.emit_struct(s); }
            else if let Some(e) = e_map.get(name) { self.emit_enum(e); }
        }
        for name in &order {
            self.line(&format!(
                "#if defined(__GNUC__) || defined(__clang__)\n__attribute__((unused))\n#endif\nstatic inline bool __fang_eq_{n}({n} a, {n} b) {{",
                n = name
            ));
            self.indent += 1;
            self.line("(void)a; (void)b;");
            if let Some(s) = s_map.get(name) {
                for f in &s.fields {
                    let fa = format!("a.{}", f.name);
                    let fb = format!("b.{}", f.name);
                    if let Type::Array(elem, len) = &f.ty {
                        let eq = fmt_val_eq_c(elem, &format!("{}[__i]", fa), &format!("{}[__i]", fb));
                        self.line(&format!("for (size_t __i = 0; __i < {len}ULL; __i++) {{ if (!({eq})) return false; }}"));
                    } else {
                        self.line(&format!("if (!({})) return false;", fmt_val_eq_c(&f.ty, &fa, &fb)));
                    }
                }
                self.line("return true;");
            } else if let Some(e) = e_map.get(name) {
                self.line("if (a.tag != b.tag) return false;");
                for (tag, v) in e.variants.iter().enumerate() {
                    if let Some(pty) = &v.payload {
                        let va = format!("a.data.{}", v.name);
                        let vb = format!("b.data.{}", v.name);
                        self.line(&format!("if (a.tag == {}) {{", tag));
                        self.indent += 1;
                        if let Type::Array(elem, len) = pty {
                            let eq = fmt_val_eq_c(elem, &format!("{}[__i]", va), &format!("{}[__i]", vb));
                            self.line(&format!("for (size_t __i = 0; __i < {len}ULL; __i++) {{ if (!({eq})) return false; }}"));
                        } else {
                            self.line(&format!("if (!({})) return false;", fmt_val_eq_c(pty, &va, &vb)));
                        }
                        self.indent -= 1;
                        self.line("}");
                    }
                }
                self.line("return true;");
            }
            self.indent -= 1;
            self.line("}\n");
        }
    }

    pub(crate) fn eval_array_init(&mut self, value: &Expr) -> Option<Vec<String>> {
        match &value.kind {
            ExprKind::ArrayLit(es) => {
                let mut out = Vec::with_capacity(es.len());
                for (i, e) in es.iter().enumerate() {
                    let s = self.eval_expr(e);
                    let later_fx = es[i + 1..].iter().any(expr_may_have_effects);
                    if later_fx {
                        let ty = self.checked.expr_type(e).clone();
                        out.push(self.materialize(s, &ty));
                    } else {
                        out.push(s);
                    }
                }
                Some(out)
            }
            ExprKind::ByteStr(bytes) => Some(bytes.iter().map(|b| b.to_string()).collect()),
            _ => None,
        }
    }

    pub(crate) fn eval_slice_arg(&mut self, expr: &Expr) -> (String, String) {
        let inner = match &expr.kind {
            ExprKind::Ref { expr: e, .. } => e.as_ref(),
            _ => expr,
        };
        let ty = self.checked.expr_type(inner).clone();
        match ty {
            Type::Array(_, n) => {
                let base = self.eval_expr(inner);
                (base, format!("{}ULL", n))
            }
            Type::Slice(_) | Type::MutSlice(_) => {
                let base = self.eval_expr(inner);
                let len = self.lookup_slice_len(&base);
                (base, len)
            }
            _ => {
                let base = self.eval_expr(inner);
                (base, "0ULL".into())
            }
        }
    }

    pub(crate) fn eval_expr(&mut self, expr: &Expr) -> String {
        let ty = self.checked.expr_type(expr).clone();
        match &expr.kind {
            ExprKind::IntLit(n) => fmt_int_lit_c(*n, &ty),
            ExprKind::FloatLit(s) => s.clone(),
            ExprKind::BoolLit(b) => b.to_string(),
            ExprKind::StrLit(s) => format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")),
            ExprKind::Var(n) => self.lookup_var(n),
            ExprKind::Ref { expr: inner, .. } => self.eval_expr(inner),
            ExprKind::Unary(op, inner) => {
                let v = self.eval_expr(inner);
                fmt_unop_c(op, inner, &v, &ty)
            }
            ExprKind::Binary(op, a, b) => self.eval_binary(op, a, b, &ty),
            ExprKind::If { cond, then_branch, else_branch } => {
                if ty == Type::Unit {
                    self.emit_if_into(cond, then_branch, else_branch.as_ref(), None, false);
                    "((void)0)".into()
                } else {
                    let tmp = self.fresh_tmp();
                    self.emit_decl_zero(&tmp, &ty);
                    self.emit_if_into(cond, then_branch, else_branch.as_ref(), Some((&tmp, &ty)), false);
                    tmp
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                if ty == Type::Unit {
                    self.emit_match_into(scrutinee, arms, None, false);
                    "((void)0)".into()
                } else {
                    let tmp = self.fresh_tmp();
                    self.emit_decl_zero(&tmp, &ty);
                    self.emit_match_into(scrutinee, arms, Some((&tmp, &ty)), false);
                    tmp
                }
            }
            ExprKind::Call { callee, args } => self.eval_call(callee, args),
            ExprKind::StructLit { name, fields } => {
                let mut vals = Vec::with_capacity(fields.len());
                let mut has_arr = false;
                for (i, (k, e)) in fields.iter().enumerate() {
                    let fty = self.checked.expr_type(e).clone();
                    if matches!(fty, Type::Array(_, _)) {
                        has_arr = true;
                    }
                    let s = self.eval_expr(e);
                    let later_fx = fields[i + 1..].iter().any(|(_, x)| expr_may_have_effects(x));
                    let v = if later_fx { self.materialize(s, &fty) } else { s };
                    vals.push((k, v, fty));
                }
                if has_arr {
                    let tmp = self.fresh_tmp();
                    self.line(&format!("{} {}; memset(&{}, 0, sizeof({}));", name, tmp, tmp, tmp));
                    for (k, v, fty) in vals {
                        let dst = format!("{}.{}", tmp, k);
                        self.emit_assign_val(&dst, &v, &fty);
                    }
                    tmp
                } else {
                    let inits: Vec<String> = vals.iter().map(|(k, v, _)| format!(".{} = {}", k, v)).collect();
                    format!("(({}){{ {} }})", name, inits.join(", "))
                }
            }
            ExprKind::Index { base, index } => {
                let bty = self.checked.expr_type(base).clone();
                let b_s = self.eval_expr(base);
                let len_opt = match &bty {
                    Type::Array(_, n) => Some(format!("{}ULL", n)),
                    Type::Slice(_) | Type::MutSlice(_) => Some(self.lookup_slice_len(&b_s)),
                    _ => None,
                };
                let b = if expr_may_have_effects(index) {
                    self.materialize(b_s, &bty)
                } else {
                    b_s
                };
                let i_s = self.eval_expr(index);
                let i_use = if self.runtime_checks {
                    let ity = self.checked.expr_type(index).clone();
                    let itmp = self.materialize(i_s, &ity);
                    if let Some(len_s) = len_opt {
                        self.line(&format!("if ((size_t)({}) >= (size_t)({})) {{ fprintf(stderr, \"Fang runtime error: index out of bounds\\n\"); abort(); }}", itmp, len_s));
                    }
                    itmp
                } else {
                    i_s
                };
                format!("({})[{}]", b, i_use)
            }
            ExprKind::Len(base) => self.eval_len(base),
            ExprKind::MethodCall { receiver, method, .. } if method == "len" => {
                self.eval_len(receiver)
            }
            ExprKind::FieldAccess { base, field } => format!("({}).{}", self.eval_expr(base), field),
            ExprKind::Cast { expr: inner, ty: target } => {
                format!("(({})({}))", c_type(target), self.eval_expr(inner))
            }
            ExprKind::EnumLit { enum_name, variant, payload, .. } => {
                let tag = self
                    .checked
                    .enum_map
                    .get(enum_name)
                    .and_then(|d| d.variants.iter().position(|v| v.name == *variant))
                    .unwrap_or(0);
                match payload {
                    Some(p) => {
                        let pty = self.checked.expr_type(p).clone();
                        let pv = self.eval_expr(p);
                        if matches!(pty, Type::Array(_, _)) {
                            let tmp = self.fresh_tmp();
                            self.line(&format!("{} {}; memset(&{}, 0, sizeof({}));", enum_name, tmp, tmp, tmp));
                            self.line(&format!("{}.tag = {};", tmp, tag));
                            self.line(&format!("memcpy({}.data.{}, {}, sizeof({}.data.{}));", tmp, variant, pv, tmp, variant));
                            tmp
                        } else {
                            format!("(({}){{ .tag = {}, .data = {{ .{} = {} }} }})", enum_name, tag, variant, pv)
                        }
                    }
                    None => format!("(({}){{ .tag = {} }})", enum_name, tag),
                }
            }
            ExprKind::ArrayLit(_) | ExprKind::ByteStr(_) => {
                let vals = self.eval_array_init(expr).unwrap_or_default();
                let (elem_ct, n) = match &ty {
                    Type::Array(e, n) => (self.c_ty(e), *n),
                    _ => ("uint8_t".into(), vals.len()),
                };
                let tmp = self.fresh_tmp();
                self.line(&format!("{} {}[{}] = {{{}}};", elem_ct, tmp, n, vals.join(", ")));
                tmp
            }
            ExprKind::MethodCall { method, .. } => {
                self.errors.push(format!("method '.{}()' is not supported by the C11 backend", method));
                "0".into()
            }
            ExprKind::Try(_) => {
                self.errors.push("'?' operator is not supported by the C11 backend".into());
                "0".into()
            }
            ExprKind::Forall { .. } => {
                self.errors.push("'forall' is not supported by the C11 backend".into());
                "0".into()
            }
            ExprKind::Result => {
                self.errors.push("'result' cannot be emitted in C11 code".into());
                "0".into()
            }
        }
    }

    fn eval_binary(&mut self, op: &BinOp, a: &Expr, b: &Expr, res_ty: &Type) -> String {
        if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
            let tmp = self.fresh_tmp();
            let lv = self.eval_expr(a);
            match op {
                BinOp::And => {
                    self.line(&format!("bool {} = false;", tmp));
                    self.line(&format!("if ({}) {{", lv));
                    self.indent += 1;
                    let rv = self.eval_expr(b);
                    self.line(&format!("{} = ({});", tmp, rv));
                    self.indent -= 1;
                    self.line("}");
                }
                BinOp::Or => {
                    self.line(&format!("bool {} = true;", tmp));
                    self.line(&format!("if (!({})) {{", lv));
                    self.indent += 1;
                    let rv = self.eval_expr(b);
                    self.line(&format!("{} = ({});", tmp, rv));
                    self.indent -= 1;
                    self.line("}");
                }
                BinOp::Implies => {
                    self.line(&format!("bool {} = true;", tmp));
                    self.line(&format!("if ({}) {{", lv));
                    self.indent += 1;
                    let rv = self.eval_expr(b);
                    self.line(&format!("{} = ({});", tmp, rv));
                    self.indent -= 1;
                    self.line("}");
                }
                _ => unreachable!(),
            }
            return tmp;
        }
        let lhs_ty = self.checked.expr_type(a).clone();
        let l_raw = self.eval_expr(a);
        let l = if expr_may_have_effects(b) {
            self.materialize(l_raw, &lhs_ty)
        } else {
            l_raw
        };
        let r_raw = self.eval_expr(b);
        if self.runtime_checks && lhs_ty.is_int() {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                let l_tmp = self.materialize(l, &lhs_ty);
                let r_tmp = self.materialize(r_raw, self.checked.expr_type(b));
                self.line(&format!("if (({}) == 0) {{ fprintf(stderr, \"Fang runtime error: division by zero\\n\"); abort(); }}", r_tmp));
                if let Some(min_lit) = match lhs_ty { Type::I64 => Some("INT64_MIN"), Type::I32 => Some("INT32_MIN"), Type::I16 => Some("INT16_MIN"), _ => None } {
                    self.line(&format!("if (({}) == {} && ({}) == -1) {{ fprintf(stderr, \"Fang runtime error: division overflow\\n\"); abort(); }}", l_tmp, min_lit, r_tmp));
                }
                return fmt_binop_c(op, &l_tmp, &r_tmp, &lhs_ty, res_ty);
            }
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                let bits = match res_ty { Type::U8 => 8, Type::U16 | Type::I16 => 16, Type::U32 | Type::I32 => 32, _ => 64 };
                let r_tmp = self.materialize(r_raw, self.checked.expr_type(b));
                self.line(&format!("if ((uint64_t)({}) >= {}ULL) {{ fprintf(stderr, \"Fang runtime error: shift out of range\\n\"); abort(); }}", r_tmp, bits));
                return fmt_binop_c(op, &l, &r_tmp, &lhs_ty, res_ty);
            }
        }
        let r = r_raw;
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            match &lhs_ty {
                Type::Struct(name) | Type::Enum(name) => {
                    let eq = format!("__fang_eq_{}({}, {})", name, l, r);
                    return if *op == BinOp::Eq { eq } else { format!("(!({}))", eq) };
                }
                Type::Array(elem, n) => {
                    let tmp = self.fresh_tmp();
                    let idx = self.fresh_tmp();
                    let eq_init = if *op == BinOp::Eq { "true" } else { "false" };
                    let eq_hit = if *op == BinOp::Eq { "false" } else { "true" };
                    let elem_eq = fmt_val_eq_c(elem, &format!("({})[{idx}]", l), &format!("({})[{idx}]", r));
                    self.line(&format!("bool {} = {};", tmp, eq_init));
                    self.line(&format!("for (size_t {i} = 0; {i} < {n}ULL; {i}++) {{", i = idx, n = n));
                    self.indent += 1;
                    self.line(&format!("if (!({})) {{ {} = {}; break; }}", elem_eq, tmp, eq_hit));
                    self.indent -= 1;
                    self.line("}");
                    return tmp;
                }
                _ => {}
            }
        }
        fmt_binop_c(op, &l, &r, &lhs_ty, res_ty)
    }

    fn eval_len(&mut self, base: &Expr) -> String {
        let bty = self.checked.expr_type(base).clone();
        match bty {
            Type::Array(_, n) => {
                if expr_may_have_effects(base) {
                    let _ = self.eval_expr(base);
                }
                format!("{}ULL", n)
            }
            Type::Slice(_) | Type::MutSlice(_) => {
                let b = self.eval_expr(base);
                self.lookup_slice_len(&b)
            }
            _ => {
                self.errors.push(".len() on unsupported type in C11 backend".into());
                "0ULL".into()
            }
        }
    }

    fn eval_call(&mut self, callee: &str, args: &[Expr]) -> String {
        if callee == "sqrt_f64" && args.len() == 1 {
            let a = self.eval_expr(&args[0]);
            if self.runtime_checks {
                let at = self.materialize(a, &Type::F64);
                self.line(&format!("if (({}) < 0.0) {{ fprintf(stderr, \"Fang runtime error: sqrt_f64 of negative number\\n\"); abort(); }}", at));
                return format!("sqrt({})", at);
            }
            return format!("sqrt({})", a);
        }
        if callee == "test_assert" && args.len() == 1 {
            let a = self.eval_expr(&args[0]);
            self.line(&format!("if (!({})) abort();", a));
            return "((void)0)".into();
        }
        if callee == "assert_eq" && args.len() == 2 {
            let lty = self.checked.expr_type(&args[0]).clone();
            let lv_raw = self.eval_expr(&args[0]);
            let lv = if expr_may_have_effects(&args[1]) {
                self.materialize(lv_raw, &lty)
            } else {
                lv_raw
            };
            let rv = self.eval_expr(&args[1]);
            self.line(&format!("if (!({})) abort();", fmt_val_eq_c(&lty, &lv, &rv)));
            return "((void)0)".into();
        }
        if matches!(
            callee,
            "vec_new" | "str_from" | "str_concat" | "str_len" | "read_line" | "fs_read" | "fs_write" | "read_i64"
        ) {
            self.errors.push(format!("builtin '{}' is not supported by the C11 backend", callee));
            return "0".into();
        }
        let param_tys: Vec<Type> = self
            .checked
            .fn_map
            .get(callee)
            .map(|f| f.params.iter().map(|p| p.ty.clone()).collect())
            .unwrap_or_default();
        let mut c_args = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let later_fx = args[i + 1..].iter().any(expr_may_have_effects);
            let pty = param_tys.get(i);
            if matches!(pty, Some(Type::Slice(_) | Type::MutSlice(_))) {
                let (ptr, len) = self.eval_slice_arg(a);
                c_args.push(ptr);
                c_args.push(len);
            } else {
                let s = self.eval_expr(a);
                if later_fx {
                    let aty = self.checked.expr_type(a).clone();
                    c_args.push(self.materialize(s, &aty));
                } else {
                    c_args.push(s);
                }
            }
        }
        format!("{}({})", self.c_fn_name(callee), c_args.join(", "))
    }

    pub(crate) fn fmt_const_expr(&mut self, expr: &Expr) -> String {
        let ty = self.checked.expr_type(expr).clone();
        match &expr.kind {
            ExprKind::IntLit(n) => fmt_int_lit_c(*n, &ty),
            ExprKind::FloatLit(s) => s.clone(),
            ExprKind::BoolLit(b) => b.to_string(),
            ExprKind::StrLit(s) => format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")),
            ExprKind::Var(n) => n.clone(),
            ExprKind::Unary(op, a) => {
                let v = self.fmt_const_expr(a);
                fmt_unop_c(op, a, &v, &ty)
            }
            ExprKind::Binary(op, a, b) => {
                let lty = self.checked.expr_type(a).clone();
                let l = self.fmt_const_expr(a);
                let r = self.fmt_const_expr(b);
                fmt_binop_c(op, &l, &r, &lty, &ty)
            }
            ExprKind::Cast { expr: inner, ty: target } => {
                format!("(({})({}))", c_type(target), self.fmt_const_expr(inner))
            }
            _ => {
                self.errors.push("unsupported expression in C11 static const initializer".into());
                "0".into()
            }
        }
    }
}
