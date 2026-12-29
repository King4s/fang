use crate::ast::{BinOp, Block, CheckedProgram, Expr, ExprKind, MatchPattern, Stmt, Type, UnOp};
use crate::backend::RustEmitter;

impl<'a> RustEmitter<'a> {
    pub(crate) fn fmt_expr(&self, expr: &Expr) -> String {
        let ty = self.checked.expr_type(expr);
        match &expr.kind {
            ExprKind::IntLit(n) => {
                if ty.is_int() {
                    format!("{}{}", n, rust_type(ty))
                } else {
                    n.to_string()
                }
            }
            ExprKind::FloatLit(s) => format!("{}_f64", s),
            ExprKind::BoolLit(b) => b.to_string(),
            ExprKind::StrLit(s) => format!("\"{}\"", escape_rust_str(s)),
            ExprKind::ByteStr(bytes) => {
                if bytes.is_empty() {
                    "[0u8; 0]".into()
                } else {
                    let s: Vec<String> = bytes.iter().map(|b| format!("{}u8", b)).collect();
                    format!("[{}]", s.join(", "))
                }
            }
            ExprKind::Ref { mutable, expr: inner } => {
                if *mutable { format!("&mut {}", self.fmt_expr(inner)) } else { format!("&{}", self.fmt_expr(inner)) }
            }
            ExprKind::Deref(inner) => format!("(*({}))", self.fmt_expr(inner)),
            ExprKind::Var(name) => name.clone(),
            ExprKind::Result => "result".into(),
            ExprKind::Unary(op, inner) => match op {
                UnOp::Neg => format!("(-({}))", self.fmt_expr(inner)),
                UnOp::Not => format!("(!({}))", self.fmt_expr(inner)),
            },
            ExprKind::Binary(op, lhs, rhs) => {
                let l = wrap_atom(lhs, self.fmt_expr(lhs));
                let r = wrap_atom(rhs, self.fmt_expr(rhs));
                if self.op_is_verified(expr.span)
                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                    && ty.is_int()
                {
                    let method = match op {
                        BinOp::Add => "unchecked_add",
                        BinOp::Sub => "unchecked_sub",
                        BinOp::Mul => "unchecked_mul",
                        _ => unreachable!(),
                    };
                    format!("unsafe {{ {}.{}({}) }}", l, method, self.fmt_expr(rhs))
                } else if self.op_is_verified(expr.span) && matches!(op, BinOp::Shl | BinOp::Shr) {
                    let method = if *op == BinOp::Shl {
                        "wrapping_shl"
                    } else {
                        "wrapping_shr"
                    };
                    format!("{}.{}({} as u32)", l, method, r)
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
                        BinOp::Implies => return format!("(!{} || {})", l, r),
                    };
                    format!("{} {} {}", l, sym, r)
                }
            }
            ExprKind::If { cond, then_branch, else_branch } => {
                let th = self.fmt_block_inline(then_branch);
                if let Some(eb) = else_branch {
                    let c = self.fmt_expr(cond);
                    let el = self.fmt_block_inline(eb);
                    format!("if {} {{ {} }} else {{ {} }}", c, th, el)
                } else if matches!(cond.kind, ExprKind::BoolLit(true)) {
                    format!("{{ {} }}", th)
                } else {
                    let c = self.fmt_expr(cond);
                    format!("if {} {{ {} }}", c, th)
                }
            }
            ExprKind::EnumLit { enum_name, variant, payload, .. } => match payload {
                Some(p) => format!("{}::{}({})", enum_name, variant, self.fmt_expr(p)),
                None => format!("{}::{}", enum_name, variant),
            },
            ExprKind::Match { scrutinee, arms } => {
                let sc = self.fmt_expr(scrutinee);
                let mut parts = Vec::new();
                for arm in arms {
                    let pat = match &arm.pattern {
                        MatchPattern::Wildcard => "_".into(),
                        MatchPattern::Variant { enum_name, variant, binding } => match binding {
                            Some(b) => format!("{}::{}({})", enum_name, variant, b),
                            None => format!("{}::{}", enum_name, variant),
                        },
                    };
                    parts.push(format!("{} => {}", pat, self.fmt_expr(&arm.body)));
                }
                format!("match {} {{ {} }}", sc, parts.join(", "))
            }
            ExprKind::Forall { .. } | ExprKind::Exists { .. } | ExprKind::Old(_) => "true".into(),
            ExprKind::Call { callee, args } => {
                match callee.as_str() {
                    "read_i64" => return "__fang_read_i64()".into(),
                    "read_line" => return "__fang_read_line()".into(),
                    "vec_new" => return "Vec::new()".into(),
                    "sqrt_f64" if args.len() == 1 => {
                        return format!("({}).sqrt()", self.fmt_expr(&args[0]));
                    }
                    "str_from" if args.len() == 1 => {
                        return format!("String::from({})", self.fmt_expr(&args[0]));
                    }
                    "str_concat" if args.len() == 2 => {
                        return format!("format!(\"{{}}{{}}\", {}, {})", self.fmt_expr(&args[0]), self.fmt_expr(&args[1]));
                    }
                    "str_len" if args.len() == 1 => {
                        return format!("({}).len()", self.fmt_expr(&args[0]));
                    }
                    "fs_read" if args.len() == 1 => {
                        return format!("__fang_fs_read(&({}))", self.fmt_expr(&args[0]));
                    }
                    "fs_write" if args.len() == 2 => {
                        return format!("__fang_fs_write(&({}), &({}))", self.fmt_expr(&args[0]), self.fmt_expr(&args[1]));
                    }
                    "test_assert" if args.len() == 1 => {
                        return format!("assert!({})", self.fmt_expr(&args[0]));
                    }
                    "assert_eq" if args.len() == 2 => {
                        return format!("assert_eq!({}, {})", self.fmt_expr(&args[0]), self.fmt_expr(&args[1]));
                    }
                    _ => {}
                }
                let mut formatted = Vec::new();
                let fn_def = self.checked.fn_map.get(callee);
                for (i, a) in args.iter().enumerate() {
                    let s = self.fmt_expr(a);
                    let arg_ty = self.checked.expr_type(a);
                    let param_ty = fn_def.and_then(|f| f.params.get(i)).map(|p| &p.ty);
                    match (param_ty, arg_ty) {
                        (Some(Type::MutSlice(_)), Type::Array(_, _) | Type::Vec(_)) => {
                            formatted.push(format!("&mut {}", s));
                        }
                        (Some(Type::MutRef(_)), at) if !matches!(at, Type::MutRef(_)) => {
                            formatted.push(format!("&mut {}", s));
                        }
                        (Some(Type::Slice(_)), Type::Array(_, _) | Type::Vec(_)) => {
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
            ExprKind::MethodCall { receiver, method, args } => {
                let recv = self.fmt_expr(receiver);
                match method.as_str() {
                    "push" if args.len() == 1 => format!("{}.push({})", recv, self.fmt_expr(&args[0])),
                    "pop" => {
                        if self.op_is_verified(expr.span) {
                            format!("unsafe {{ {}.pop().unwrap_unchecked() }}", recv)
                        } else {
                            format!("{}.pop().unwrap()", recv)
                        }
                    }
                    "concat" if args.len() == 1 => {
                        format!("format!(\"{{}}{{}}\", {}, {})", recv, self.fmt_expr(&args[0]))
                    }
                    _ => {
                        let a: Vec<String> = args.iter().map(|e| self.fmt_expr(e)).collect();
                        format!("{}.{}({})", recv, method, a.join(", "))
                    }
                }
            }
            ExprKind::Try(inner) => {
                let val = self.fmt_expr(inner);
                if let Type::Enum(ename) = self.checked.expr_type(inner) {
                    if let Some(def) = self.checked.enum_map.get(ename) {
                        if def.variants.iter().any(|v| v.name == "Ok")
                            && def.variants.iter().any(|v| v.name == "Err")
                        {
                            return format!(
                                "match ({}) {{ {}::Ok(__v) => __v, {}::Err(__e) => return {}::Err(__e) }}",
                                val, ename, ename, ename
                            );
                        }
                        if def.variants.iter().any(|v| v.name == "Some")
                            && def.variants.iter().any(|v| v.name == "None")
                        {
                            return format!(
                                "match ({}) {{ {}::Some(__v) => __v, {}::None => return {}::None }}",
                                val, ename, ename, ename
                            );
                        }
                    }
                }
                format!("({})?", val)
            }
            ExprKind::Index { base, index } => {
                let b = self.fmt_expr(base);
                let i = self.fmt_expr(index);
                if self.op_is_verified(expr.span) {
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
                Stmt::Let { name, mutable, ty, value, .. } => {
                    let m = if *mutable { "mut " } else { "" };
                    let t = ty.as_ref().map(|t| format!(": {}", rust_type(t))).unwrap_or_default();
                    parts.push(format!("let {}{}{} = {};", m, name, t, self.fmt_expr(value)));
                }
                Stmt::Assign { name, value, .. } => {
                    parts.push(format!("{} = {};", name, self.fmt_expr(value)));
                }
                Stmt::IndexAssign { target, index, value, span } => {
                    let i = self.fmt_expr(index);
                    let v = self.fmt_expr(value);
                    if self.op_is_verified(*span) {
                        parts.push(format!("unsafe {{ *({}).get_unchecked_mut({}) = {}; }}", target, i, v));
                    } else {
                        parts.push(format!("({})[{}] = {};", target, i, v));
                    }
                }
                Stmt::FieldAssign { target, field, value, .. } => {
                    parts.push(format!("{}.{} = {};", target, field, self.fmt_expr(value)));
                }
                Stmt::DerefAssign { target, value, .. } => {
                    parts.push(format!("*{} = {};", target, self.fmt_expr(value)));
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
                Stmt::Assert { expr, span } => {
                    if !self.op_is_verified(*span) && !expr_uses_spec(expr, self.checked) {
                        parts.push(format!("assert!({});", self.fmt_expr(expr)));
                    }
                }
                Stmt::Assume { .. } => {}
                Stmt::While { cond, body, .. } => {
                    parts.push(format!(
                        "while {} {{ {} }}",
                        self.fmt_expr(cond),
                        self.fmt_block_inline(body)
                    ));
                }
                Stmt::For { var, start, end, body, .. } => {
                    parts.push(format!(
                        "for {} in ({})..({}) {{ {} }}",
                        var,
                        self.fmt_expr(start),
                        self.fmt_expr(end),
                        self.fmt_block_inline(body)
                    ));
                }
                Stmt::Break(_) => parts.push("break;".into()),
                Stmt::Continue(_) => parts.push("continue;".into()),
            }
        }
        if let Some(tail) = &block.tail {
            parts.push(self.fmt_expr(tail));
        }
        parts.join(" ")
    }
}

fn wrap_atom(expr: &Expr, s: String) -> String {
    if s.starts_with("unsafe {")
        || s.starts_with("if ")
        || s.starts_with("match ")
        || s.starts_with('{')
    {
        return format!("({})", s);
    }
    match &expr.kind {
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_)
        | ExprKind::Var(_)
        | ExprKind::Result
        | ExprKind::Call { .. }
        | ExprKind::MethodCall { .. }
        | ExprKind::Index { .. }
        | ExprKind::FieldAccess { .. }
        | ExprKind::Len(_) => s,
        _ => format!("({})", s),
    }
}

pub(crate) fn escape_rust_str(s: &str) -> String {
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

pub(crate) fn rust_type(ty: &Type) -> String {
    match ty {
        Type::I64 => "i64".into(),
        Type::U64 => "u64".into(),
        Type::I32 => "i32".into(),
        Type::U32 => "u32".into(),
        Type::I16 => "i16".into(),
        Type::U16 => "u16".into(),
        Type::U8 => "u8".into(),
        Type::Usize => "usize".into(),
        Type::F64 => "f64".into(),
        Type::Bool => "bool".into(),
        Type::Str => "&'static str".into(),
        Type::String => "String".into(),
        Type::Unit => "()".into(),
        Type::Slice(t) => format!("&[{}]", rust_type(t)),
        Type::MutSlice(t) => format!("&mut [{}]", rust_type(t)),
        Type::MutRef(t) => format!("&mut {}", rust_type(t)),
        Type::Array(t, n) => format!("[{}; {}]", rust_type(t), n),
        Type::Vec(t) => format!("Vec<{}>", rust_type(t)),
        Type::Struct(name) | Type::Enum(name) => name.clone(),
        Type::Generic(name, _) => name.clone(),
    }
}

pub(crate) fn expr_uses_spec(expr: &Expr, checked: &CheckedProgram) -> bool {
    match &expr.kind {
        ExprKind::Forall { .. } | ExprKind::Exists { .. } | ExprKind::Old(_) => true,
        ExprKind::Call { callee, args } => {
            checked.spec_map.contains_key(callee) || args.iter().any(|a| expr_uses_spec(a, checked))
        }
        ExprKind::Binary(_, a, b) => {
            let ta = checked.expr_type(a);
            let tb = checked.expr_type(b);
            (ta.is_int() && tb.is_int() && ta != tb)
                || expr_uses_spec(a, checked)
                || expr_uses_spec(b, checked)
        }
        ExprKind::Unary(_, a)
        | ExprKind::Len(a)
        | ExprKind::Ref { expr: a, .. }
        | ExprKind::Cast { expr: a, .. } => expr_uses_spec(a, checked),
        ExprKind::Index { base, index } => {
            expr_uses_spec(base, checked) || expr_uses_spec(index, checked)
        }
        ExprKind::FieldAccess { base, .. } => expr_uses_spec(base, checked),
        ExprKind::ArrayLit(es) => es.iter().any(|e| expr_uses_spec(e, checked)),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_uses_spec(e, checked)),
        ExprKind::EnumLit { payload: Some(p), .. } => expr_uses_spec(p, checked),
        ExprKind::Match { scrutinee, arms } => {
            expr_uses_spec(scrutinee, checked)
                || arms.iter().any(|a| expr_uses_spec(&a.body, checked))
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            expr_uses_spec(cond, checked)
                || then_branch.tail.as_ref().is_some_and(|t| expr_uses_spec(t, checked))
                || else_branch
                    .as_ref()
                    .and_then(|b| b.tail.as_ref())
                    .is_some_and(|t| expr_uses_spec(t, checked))
        }
        _ => false,
    }
}
