use std::collections::{HashMap, HashSet};

use crate::ast::{Block, EnumDef, EnumVariant, Expr, ExprKind, FieldDef, Function, MatchPattern, Program, Stmt, StructDef, Type};

/// Monomorphize generic `struct` and `enum` definitions (e.g. `Option<i64>` -> `Option__i64`,
/// `Result<i64, i64>` -> `Result__i64__i64`) so backend, VCGen, and prover stay concrete.
pub fn monomorphize(program: &mut Program) {
    crate::mono_fn::monomorphize_functions(program);
    if !program.structs.iter().any(|s| !s.type_params.is_empty())
        && !program.enums.iter().any(|e| !e.type_params.is_empty())
    {
        return;
    }

    let generic_structs: HashMap<String, StructDef> = program
        .structs
        .iter()
        .filter(|s| !s.type_params.is_empty())
        .map(|s| (s.name.clone(), s.clone()))
        .collect();
    let generic_enums: HashMap<String, EnumDef> = program
        .enums
        .iter()
        .filter(|e| !e.type_params.is_empty())
        .map(|e| (e.name.clone(), e.clone()))
        .collect();

    if generic_structs.is_empty() && generic_enums.is_empty() {
        return;
    }

    let mut inst_structs: HashMap<String, StructDef> = HashMap::new();
    let mut inst_enums: HashMap<String, EnumDef> = HashMap::new();
    let mut seen: HashSet<String> = HashSet::new();

    // First pass: instantiate all concrete signatures and record callee return types.
    let mut fn_ret_types: HashMap<String, Type> = HashMap::new();
    for f in &mut program.functions {
        for p in &mut f.params {
            instantiate_type(&mut p.ty, &generic_structs, &generic_enums, &mut inst_structs, &mut inst_enums, &mut seen);
        }
        instantiate_type(&mut f.ret_type, &generic_structs, &generic_enums, &mut inst_structs, &mut inst_enums, &mut seen);
        fn_ret_types.insert(f.name.clone(), f.ret_type.clone());
    }

    // Second pass: rewrite bodies and contracts using per-function and callee-inferred enum aliases.
    for f in &mut program.functions {
        // Track generic enum mappings in scope (e.g. `Option` -> `Option__i64` from ret_type/params)
        let mut enum_aliases: HashMap<String, String> = HashMap::new();
        let mut var_aliases: HashMap<String, (String, String)> = HashMap::new();
        for p in &f.params {
            record_enum_alias(&p.ty, &generic_enums, &mut enum_aliases);
            if let Some(pair) = generic_enum_pair(&p.ty, &generic_enums) {
                var_aliases.insert(p.name.clone(), pair);
            }
        }
        record_enum_alias(&f.ret_type, &generic_enums, &mut enum_aliases);
        rewrite_block(&mut f.body, &generic_structs, &generic_enums, &mut inst_structs, &mut inst_enums, &mut seen, &mut enum_aliases, &mut var_aliases, &fn_ret_types);
        for req in &mut f.requires {
            rewrite_expr(req, &generic_structs, &generic_enums, &mut inst_structs, &mut inst_enums, &mut seen, &mut enum_aliases, &mut var_aliases, &fn_ret_types);
        }
        for ens in &mut f.ensures {
            rewrite_expr(ens, &generic_structs, &generic_enums, &mut inst_structs, &mut inst_enums, &mut seen, &mut enum_aliases, &mut var_aliases, &fn_ret_types);
        }
        if let Some(dec) = &mut f.decreases {
            rewrite_expr(dec, &generic_structs, &generic_enums, &mut inst_structs, &mut inst_enums, &mut seen, &mut enum_aliases, &mut var_aliases, &fn_ret_types);
        }
    }

    for s in &mut program.structs {
        if !s.type_params.is_empty() {
            continue;
        }
        for fld in &mut s.fields {
            instantiate_type(&mut fld.ty, &generic_structs, &generic_enums, &mut inst_structs, &mut inst_enums, &mut seen);
        }
    }
    for e in &mut program.enums {
        if !e.type_params.is_empty() {
            continue;
        }
        for v in &mut e.variants {
            if let Some(t) = &mut v.payload {
                instantiate_type(t, &generic_structs, &generic_enums, &mut inst_structs, &mut inst_enums, &mut seen);
            }
        }
    }

    // Drop uninstantiated generic templates and append concrete monomorphized defs.
    program.structs.retain(|s| s.type_params.is_empty());
    program.enums.retain(|e| e.type_params.is_empty());
    let mut new_structs: Vec<StructDef> = inst_structs.into_values().collect();
    new_structs.sort_by(|a, b| a.name.cmp(&b.name));
    program.structs.extend(new_structs);
    let mut new_enums: Vec<EnumDef> = inst_enums.into_values().collect();
    new_enums.sort_by(|a, b| a.name.cmp(&b.name));
    program.enums.extend(new_enums);

    // Keep unused helper quiet if future generic fn expansion uses it
    let _ = fn_type_params_present(&program.functions);
}

fn fn_type_params_present(fns: &[Function]) -> bool {
    fns.iter().any(|f| !f.type_params.is_empty())
}

pub fn mangle_name(base: &str, args: &[Type]) -> String {
    let parts: Vec<String> = args.iter().map(type_mangle_part).collect();
    format!("{}__{}", base, parts.join("__"))
}

fn type_mangle_part(ty: &Type) -> String {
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
        Type::Str => "str".into(),
        Type::String => "String".into(),
        Type::Unit => "unit".into(),
        Type::Slice(t) => format!("slice_{}", type_mangle_part(t)),
        Type::MutSlice(t) => format!("mslice_{}", type_mangle_part(t)),
        Type::MutRef(t) => format!("mref_{}", type_mangle_part(t)),
        Type::Array(t, n) => format!("arr{}_{}", n, type_mangle_part(t)),
        Type::Vec(t) => format!("vec_{}", type_mangle_part(t)),
        Type::Struct(n) | Type::Enum(n) => n.clone(),
        Type::Generic(n, args) => mangle_name(n, args),
    }
}

fn generic_enum_pair(
    ty: &Type,
    generic_enums: &HashMap<String, EnumDef>,
) -> Option<(String, String)> {
    if let Type::Struct(mangled) | Type::Enum(mangled) = ty {
        if let Some((base, _)) = mangled.split_once("__") {
            if generic_enums.contains_key(base) {
                return Some((base.to_string(), mangled.clone()));
            }
        }
    }
    None
}

fn record_enum_alias(
    ty: &Type,
    generic_enums: &HashMap<String, EnumDef>,
    aliases: &mut HashMap<String, String>,
) {
    if let Some((base, mangled)) = generic_enum_pair(ty, generic_enums) {
        aliases.insert(base, mangled);
    }
}

fn subst_type(ty: &Type, map: &HashMap<String, Type>) -> Type {
    match ty {
        Type::Struct(n) | Type::Enum(n) => map.get(n).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(inner) => Type::Slice(Box::new(subst_type(inner, map))),
        Type::MutSlice(inner) => Type::MutSlice(Box::new(subst_type(inner, map))),
        Type::MutRef(inner) => Type::MutRef(Box::new(subst_type(inner, map))),
        Type::Array(inner, n) => Type::Array(Box::new(subst_type(inner, map)), *n),
        Type::Vec(inner) => Type::Vec(Box::new(subst_type(inner, map))),
        Type::Generic(name, args) => Type::Generic(
            name.clone(),
            args.iter().map(|a| subst_type(a, map)).collect(),
        ),
        other => other.clone(),
    }
}

fn instantiate_type(
    ty: &mut Type,
    g_structs: &HashMap<String, StructDef>,
    g_enums: &HashMap<String, EnumDef>,
    inst_structs: &mut HashMap<String, StructDef>,
    inst_enums: &mut HashMap<String, EnumDef>,
    seen: &mut HashSet<String>,
) {
    match ty {
        Type::Slice(inner) | Type::MutSlice(inner) | Type::MutRef(inner) | Type::Array(inner, _) | Type::Vec(inner) => {
            instantiate_type(inner, g_structs, g_enums, inst_structs, inst_enums, seen);
        }
        Type::Generic(name, args) => {
            let mut resolved_args = args.clone();
            for a in &mut resolved_args {
                instantiate_type(a, g_structs, g_enums, inst_structs, inst_enums, seen);
            }
            let mangled = mangle_name(name, &resolved_args);
            if seen.insert(mangled.clone()) {
                if let Some(def) = g_structs.get(name) {
                    let map: HashMap<String, Type> = def
                        .type_params
                        .iter()
                        .cloned()
                        .zip(resolved_args.iter().cloned())
                        .collect();
                    let mut fields = Vec::new();
                    for f in &def.fields {
                        let mut fty = subst_type(&f.ty, &map);
                        instantiate_type(&mut fty, g_structs, g_enums, inst_structs, inst_enums, seen);
                        fields.push(FieldDef { name: f.name.clone(), ty: fty, span: f.span });
                    }
                    inst_structs.insert(
                        mangled.clone(),
                        StructDef { name: mangled.clone(), is_pub: def.is_pub, type_params: Vec::new(), fields, span: def.span },
                    );
                } else if let Some(def) = g_enums.get(name) {
                    let map: HashMap<String, Type> = def
                        .type_params
                        .iter()
                        .cloned()
                        .zip(resolved_args.iter().cloned())
                        .collect();
                    let mut variants = Vec::new();
                    for v in &def.variants {
                        let payload = v.payload.as_ref().map(|p| {
                            let mut pty = subst_type(p, &map);
                            instantiate_type(&mut pty, g_structs, g_enums, inst_structs, inst_enums, seen);
                            pty
                        });
                        variants.push(EnumVariant { name: v.name.clone(), payload, span: v.span });
                    }
                    inst_enums.insert(
                        mangled.clone(),
                        EnumDef { name: mangled.clone(), is_pub: def.is_pub, type_params: Vec::new(), variants, span: def.span },
                    );
                }
            }
            *ty = Type::Struct(mangled);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_block(
    block: &mut Block,
    g_structs: &HashMap<String, StructDef>,
    g_enums: &HashMap<String, EnumDef>,
    inst_structs: &mut HashMap<String, StructDef>,
    inst_enums: &mut HashMap<String, EnumDef>,
    seen: &mut HashSet<String>,
    aliases: &mut HashMap<String, String>,
    var_aliases: &mut HashMap<String, (String, String)>,
    fn_ret_types: &HashMap<String, Type>,
) {
    for stmt in &mut block.stmts {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                if let Some(t) = ty {
                    instantiate_type(t, g_structs, g_enums, inst_structs, inst_enums, seen);
                    record_enum_alias(t, g_enums, aliases);
                    if let Some(pair) = generic_enum_pair(t, g_enums) {
                        var_aliases.insert(name.clone(), pair);
                    }
                } else if let ExprKind::Call { callee, .. } = &value.kind {
                    if let Some(ret_ty) = fn_ret_types.get(callee) {
                        record_enum_alias(ret_ty, g_enums, aliases);
                        if let Some(pair) = generic_enum_pair(ret_ty, g_enums) {
                            var_aliases.insert(name.clone(), pair);
                        }
                    }
                }
                rewrite_expr(value, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
            Stmt::Assign { value, .. } | Stmt::IndexAssign { value, .. } | Stmt::FieldAssign { value, .. } | Stmt::DerefAssign { value, .. } => {
                rewrite_expr(value, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
            Stmt::For { start, end, invariants, body, .. } => {
                rewrite_expr(start, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
                rewrite_expr(end, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
                for inv in invariants {
                    rewrite_expr(inv, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
                }
                rewrite_block(body, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
            Stmt::While { cond, invariants, decreases, body, .. } => {
                rewrite_expr(cond, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
                for inv in invariants {
                    rewrite_expr(inv, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
                }
                if let Some(d) = decreases {
                    rewrite_expr(d, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
                }
                rewrite_block(body, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } | Stmt::Print { expr, .. } | Stmt::Expr(expr) => {
                rewrite_expr(expr, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
            Stmt::Return { value: Some(v), .. } => {
                rewrite_expr(v, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
    if let Some(tail) = &mut block.tail {
        rewrite_expr(tail, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_expr(
    expr: &mut Expr,
    g_structs: &HashMap<String, StructDef>,
    g_enums: &HashMap<String, EnumDef>,
    inst_structs: &mut HashMap<String, StructDef>,
    inst_enums: &mut HashMap<String, EnumDef>,
    seen: &mut HashSet<String>,
    aliases: &mut HashMap<String, String>,
    var_aliases: &mut HashMap<String, (String, String)>,
    fn_ret_types: &HashMap<String, Type>,
) {
    match &mut expr.kind {
        ExprKind::EnumLit { enum_name, type_args, payload, .. } => {
            if !type_args.is_empty() {
                let mut tmp = Type::Generic(enum_name.clone(), type_args.clone());
                instantiate_type(&mut tmp, g_structs, g_enums, inst_structs, inst_enums, seen);
                if let Type::Struct(mangled) = tmp {
                    aliases.insert(enum_name.clone(), mangled.clone());
                    *enum_name = mangled;
                    type_args.clear();
                }
            } else if let Some(mangled) = aliases.get(enum_name) {
                *enum_name = mangled.clone();
            }
            if let Some(p) = payload {
                rewrite_expr(p, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            rewrite_expr(scrutinee, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            let scrut_pair = match &scrutinee.kind {
                ExprKind::Var(v) => var_aliases.get(v).cloned(),
                ExprKind::Call { callee, .. } => fn_ret_types
                    .get(callee)
                    .and_then(|rt| generic_enum_pair(rt, g_enums)),
                _ => None,
            };
            for arm in arms {
                if let MatchPattern::Variant { enum_name, .. } = &mut arm.pattern {
                    if let Some((base, mangled)) = &scrut_pair {
                        if enum_name == base {
                            *enum_name = mangled.clone();
                        }
                    } else if let Some(mangled) = aliases.get(enum_name) {
                        *enum_name = mangled.clone();
                    }
                }
                rewrite_expr(&mut arm.body, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
        }
        ExprKind::Cast { expr: inner, ty } => {
            instantiate_type(ty, g_structs, g_enums, inst_structs, inst_enums, seen);
            rewrite_expr(inner, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
        }
        ExprKind::Binary(_, a, b) => {
            rewrite_expr(a, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            rewrite_expr(b, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
        }
        ExprKind::Unary(_, a) | ExprKind::Len(a) | ExprKind::Try(a) | ExprKind::Ref { expr: a, .. } | ExprKind::FieldAccess { base: a, .. } => {
            rewrite_expr(a, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
        }
        ExprKind::Index { base, index } => {
            rewrite_expr(base, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            rewrite_expr(index, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            rewrite_expr(cond, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            rewrite_block(then_branch, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            if let Some(eb) = else_branch {
                rewrite_block(eb, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                rewrite_expr(a, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            rewrite_expr(receiver, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            for a in args {
                rewrite_expr(a, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, e) in fields {
                rewrite_expr(e, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            }
        }
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            rewrite_expr(lo, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            rewrite_expr(hi, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
            rewrite_expr(body, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
        }
        ExprKind::Old(inner) => {
            rewrite_expr(inner, g_structs, g_enums, inst_structs, inst_enums, seen, aliases, var_aliases, fn_ret_types);
        }
        _ => {}
    }
}
