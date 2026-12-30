use std::collections::{BTreeSet, HashMap};

use crate::ast::{Block, Diagnostic, Expr, ExprKind, Function, Program, Stmt};

/// Host capability / side-effect categories tracked statically across call graphs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Effect {
    Io,
    Fs,
}

impl Effect {
    pub fn as_str(self) -> &'static str {
        match self {
            Effect::Io => "io",
            Effect::Fs => "fs",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "io" => Some(Effect::Io),
            "fs" => Some(Effect::Fs),
            _ => None,
        }
    }
}

/// Infer the transitive host effects of every function in `program`.
pub fn infer_program_effects(program: &Program) -> HashMap<String, BTreeSet<Effect>> {
    let (effects, _) = infer_with_origins(program);
    effects
}

type EffectMap = HashMap<String, BTreeSet<Effect>>;
type EffectOrigins = HashMap<(String, Effect), String>;

fn infer_with_origins(program: &Program) -> (EffectMap, EffectOrigins) {
    let mut effects: HashMap<String, BTreeSet<Effect>> = HashMap::new();
    let mut calls: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut origins: HashMap<(String, Effect), String> = HashMap::new();

    for f in &program.functions {
        let mut direct = BTreeSet::new();
        let mut callees = BTreeSet::new();
        walk_block(&f.body, &mut direct, &mut callees);
        for eff in &direct {
            origins.insert((f.name.clone(), *eff), "<direct>".into());
        }
        effects.insert(f.name.clone(), direct);
        calls.insert(f.name.clone(), callees);
    }

    let fn_names: Vec<String> = program.functions.iter().map(|f| f.name.clone()).collect();
    loop {
        let mut changed = false;
        for name in &fn_names {
            let Some(callees) = calls.get(name) else {
                continue;
            };
            let mut to_add: Vec<(Effect, String)> = Vec::new();
            let cur = effects.get(name).cloned().unwrap_or_default();
            for callee in callees {
                if let Some(c_effs) = effects.get(callee) {
                    for eff in c_effs {
                        if !cur.contains(eff) {
                            to_add.push((*eff, callee.clone()));
                        }
                    }
                }
            }
            if !to_add.is_empty() {
                let entry = effects.entry(name.clone()).or_default();
                for (eff, via) in to_add {
                    if entry.insert(eff) {
                        origins.entry((name.clone(), eff)).or_insert(via);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    (effects, origins)
}

fn walk_block(block: &Block, direct: &mut BTreeSet<Effect>, callees: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Print { expr, .. } => {
                direct.insert(Effect::Io);
                walk_expr(expr, direct, callees);
            }
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::DerefAssign { value, .. }
            | Stmt::Expr(value)
            | Stmt::Assert { expr: value, .. }
            | Stmt::Assume { expr: value, .. } => walk_expr(value, direct, callees),
            Stmt::IndexAssign { index, value, .. } => {
                walk_expr(index, direct, callees);
                walk_expr(value, direct, callees);
            }
            Stmt::For { start, end, body, .. } => {
                walk_expr(start, direct, callees);
                walk_expr(end, direct, callees);
                walk_block(body, direct, callees);
            }
            Stmt::While { cond, body, .. } => {
                walk_expr(cond, direct, callees);
                walk_block(body, direct, callees);
            }
            Stmt::Return { value: Some(v), .. } => walk_expr(v, direct, callees),
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
    if let Some(tail) = &block.tail {
        walk_expr(tail, direct, callees);
    }
}

fn walk_expr(expr: &Expr, direct: &mut BTreeSet<Effect>, callees: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            match callee.as_str() {
                "read_i64" | "read_line" => {
                    direct.insert(Effect::Io);
                }
                "fs_read" | "fs_write" => {
                    direct.insert(Effect::Fs);
                }
                _ => {
                    callees.insert(callee.clone());
                }
            }
            for a in args {
                walk_expr(a, direct, callees);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            walk_expr(receiver, direct, callees);
            for a in args {
                walk_expr(a, direct, callees);
            }
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index { base: a, index: b } => {
            walk_expr(a, direct, callees);
            walk_expr(b, direct, callees);
        }
        ExprKind::Unary(_, a)
        | ExprKind::Len(a)
        | ExprKind::Try(a)
        | ExprKind::Ref { expr: a, .. }
        | ExprKind::Cast { expr: a, .. }
        | ExprKind::FieldAccess { base: a, .. } => walk_expr(a, direct, callees),
        ExprKind::If { cond, then_branch, else_branch } => {
            walk_expr(cond, direct, callees);
            walk_block(then_branch, direct, callees);
            if let Some(eb) = else_branch {
                walk_block(eb, direct, callees);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr(scrutinee, direct, callees);
            for arm in arms {
                walk_expr(&arm.body, direct, callees);
            }
        }
        ExprKind::ArrayLit(es) => {
            for e in es {
                walk_expr(e, direct, callees);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, e) in fields {
                walk_expr(e, direct, callees);
            }
        }
        ExprKind::EnumLit { payload: Some(p), .. } => walk_expr(p, direct, callees),
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            walk_expr(lo, direct, callees);
            walk_expr(hi, direct, callees);
            walk_expr(body, direct, callees);
        }
        ExprKind::Old(inner) | ExprKind::Deref(inner) => walk_expr(inner, direct, callees),
        _ => {}
    }
}

/// Infer functions that directly or transitively allocate heap memory (`vec_new`, `Vec::push`,
/// `fs_read`, `read_line`). Returns `fn_name -> origin_description`.
pub fn infer_program_allocs(program: &Program) -> HashMap<String, String> {
    let mut allocs: HashMap<String, String> = HashMap::new();
    let mut calls: HashMap<String, BTreeSet<String>> = HashMap::new();

    for f in &program.functions {
        let mut direct_alloc: Option<&'static str> = None;
        let mut callees = BTreeSet::new();
        walk_block_meta(&f.body, &mut direct_alloc, &mut callees);
        if let Some(op) = direct_alloc {
            allocs.insert(f.name.clone(), op.to_string());
        }
        calls.insert(f.name.clone(), callees);
    }

    let fn_names: Vec<String> = program.functions.iter().map(|f| f.name.clone()).collect();
    loop {
        let mut changed = false;
        for name in &fn_names {
            if allocs.contains_key(name) {
                continue;
            }
            let Some(callees) = calls.get(name) else {
                continue;
            };
            for callee in callees {
                if let Some(reason) = allocs.get(callee) {
                    let msg = format!("call to '{}' ({})", callee, reason);
                    allocs.insert(name.clone(), msg);
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }
    allocs
}

/// Infer functions that are directly recursive, mutually recursive, or transitively call a
/// recursive function. Returns `fn_name -> origin_description`.
pub fn infer_program_recursion(program: &Program) -> HashMap<String, String> {
    let mut calls: HashMap<String, BTreeSet<String>> = HashMap::new();
    for f in &program.functions {
        let mut dummy = None;
        let mut callees = BTreeSet::new();
        walk_block_meta(&f.body, &mut dummy, &mut callees);
        calls.insert(f.name.clone(), callees);
    }

    let fn_names: Vec<String> = program.functions.iter().map(|f| f.name.clone()).collect();
    let mut recursive: HashMap<String, String> = HashMap::new();

    // 1. Direct or mutual recursion via DFS reachability back to `start`.
    for start in &fn_names {
        let mut stack: Vec<(String, String)> = Vec::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        if let Some(direct) = calls.get(start) {
            for callee in direct {
                if callee == start {
                    recursive.insert(start.clone(), "direct self-recursion".into());
                    break;
                }
                stack.push((callee.clone(), callee.clone()));
            }
        }
        if recursive.contains_key(start) {
            continue;
        }
        while let Some((node, first_hop)) = stack.pop() {
            if !visited.insert(node.clone()) {
                continue;
            }
            if let Some(nexts) = calls.get(&node) {
                for nxt in nexts {
                    if nxt == start {
                        recursive.insert(
                            start.clone(),
                            format!("mutual recursion via '{}'", first_hop),
                        );
                        stack.clear();
                        break;
                    }
                    if !visited.contains(nxt) {
                        stack.push((nxt.clone(), first_hop.clone()));
                    }
                }
            }
        }
    }

    // 2. Functions transitively calling a recursive function.
    loop {
        let mut changed = false;
        for name in &fn_names {
            if recursive.contains_key(name) {
                continue;
            }
            let Some(callees) = calls.get(name) else {
                continue;
            };
            for callee in callees {
                if recursive.contains_key(callee) {
                    recursive.insert(
                        name.clone(),
                        format!("calls recursive function '{}'", callee),
                    );
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }
    recursive
}

fn walk_block_meta(
    block: &Block,
    direct_alloc: &mut Option<&'static str>,
    callees: &mut BTreeSet<String>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Print { expr, .. }
            | Stmt::Let { value: expr, .. }
            | Stmt::Assign { value: expr, .. }
            | Stmt::FieldAssign { value: expr, .. }
            | Stmt::DerefAssign { value: expr, .. }
            | Stmt::Expr(expr)
            | Stmt::Assert { expr, .. }
            | Stmt::Assume { expr, .. } => walk_expr_meta(expr, direct_alloc, callees),
            Stmt::IndexAssign { index, value, .. } => {
                walk_expr_meta(index, direct_alloc, callees);
                walk_expr_meta(value, direct_alloc, callees);
            }
            Stmt::For { start, end, body, .. } => {
                walk_expr_meta(start, direct_alloc, callees);
                walk_expr_meta(end, direct_alloc, callees);
                walk_block_meta(body, direct_alloc, callees);
            }
            Stmt::While { cond, body, .. } => {
                walk_expr_meta(cond, direct_alloc, callees);
                walk_block_meta(body, direct_alloc, callees);
            }
            Stmt::Return { value: Some(v), .. } => walk_expr_meta(v, direct_alloc, callees),
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
    if let Some(tail) = &block.tail {
        walk_expr_meta(tail, direct_alloc, callees);
    }
}

fn walk_expr_meta(
    expr: &Expr,
    direct_alloc: &mut Option<&'static str>,
    callees: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            match callee.as_str() {
                "vec_new" => {
                    *direct_alloc = direct_alloc.or(Some("vec_new"));
                }
                "fs_read" => {
                    *direct_alloc = direct_alloc.or(Some("fs_read"));
                }
                "read_line" => {
                    *direct_alloc = direct_alloc.or(Some("read_line"));
                }
                _ => {
                    callees.insert(callee.clone());
                }
            }
            for a in args {
                walk_expr_meta(a, direct_alloc, callees);
            }
        }
        ExprKind::MethodCall { receiver, method, args } => {
            if method == "push" {
                *direct_alloc = direct_alloc.or(Some("Vec::push"));
            }
            walk_expr_meta(receiver, direct_alloc, callees);
            for a in args {
                walk_expr_meta(a, direct_alloc, callees);
            }
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index { base: a, index: b } => {
            walk_expr_meta(a, direct_alloc, callees);
            walk_expr_meta(b, direct_alloc, callees);
        }
        ExprKind::Unary(_, a)
        | ExprKind::Len(a)
        | ExprKind::Try(a)
        | ExprKind::Ref { expr: a, .. }
        | ExprKind::Cast { expr: a, .. }
        | ExprKind::FieldAccess { base: a, .. } => walk_expr_meta(a, direct_alloc, callees),
        ExprKind::If { cond, then_branch, else_branch } => {
            walk_expr_meta(cond, direct_alloc, callees);
            walk_block_meta(then_branch, direct_alloc, callees);
            if let Some(eb) = else_branch {
                walk_block_meta(eb, direct_alloc, callees);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr_meta(scrutinee, direct_alloc, callees);
            for arm in arms {
                walk_expr_meta(&arm.body, direct_alloc, callees);
            }
        }
        ExprKind::ArrayLit(es) => {
            for e in es {
                walk_expr_meta(e, direct_alloc, callees);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, e) in fields {
                walk_expr_meta(e, direct_alloc, callees);
            }
        }
        ExprKind::EnumLit { payload: Some(p), .. } => walk_expr_meta(p, direct_alloc, callees),
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            walk_expr_meta(lo, direct_alloc, callees);
            walk_expr_meta(hi, direct_alloc, callees);
            walk_expr_meta(body, direct_alloc, callees);
        }
        ExprKind::Old(inner) | ExprKind::Deref(inner) => walk_expr_meta(inner, direct_alloc, callees),
        _ => {}
    }
}

/// Statically verify `#[pure]`, `needs { ... }`, `#[no_alloc]`, and `#[no_recursion]`
/// declarations on every function.
pub fn check_effects(program: &Program) -> Vec<Diagnostic> {
    let (inferred, origins) = infer_with_origins(program);
    let allocs = infer_program_allocs(program);
    let recursions = infer_program_recursion(program);
    let mut diags = Vec::new();

    for f in &program.functions {
        check_fn_effects(f, &inferred, &origins, &mut diags);
        if f.attrs.no_alloc {
            if let Some(reason) = allocs.get(&f.name) {
                diags.push(
                    Diagnostic::error(
                        "E0272",
                        format!("function '{}' is marked #[no_alloc] but allocates via {}", f.name, reason),
                        f.span,
                    )
                    .with_note("remove heap allocations or remove #[no_alloc]"),
                );
            }
        }
        if f.attrs.no_recursion {
            if let Some(reason) = recursions.get(&f.name) {
                diags.push(
                    Diagnostic::error(
                        "E0273",
                        format!(
                            "function '{}' is marked #[no_recursion] but uses recursion ({})",
                            f.name, reason
                        ),
                        f.span,
                    )
                    .with_note("replace recursion with an explicit loop or remove #[no_recursion]"),
                );
            }
        }
    }
    diags
}

fn check_fn_effects(
    f: &Function,
    inferred: &HashMap<String, BTreeSet<Effect>>,
    origins: &HashMap<(String, Effect), String>,
    diags: &mut Vec<Diagnostic>,
) {
    let mut allowed = BTreeSet::new();
    let mut enforced = f.attrs.pure;

    if let Some(needs) = &f.needs {
        enforced = true;
        if f.attrs.pure && !needs.is_empty() {
            diags.push(Diagnostic::error(
                "E0270",
                format!(
                    "function '{}' cannot be marked #[pure] with a non-empty 'needs' clause",
                    f.name
                ),
                f.span,
            ));
        }
        for (cap, span) in needs {
            match Effect::from_name(cap) {
                Some(eff) => {
                    allowed.insert(eff);
                }
                None => {
                    diags.push(Diagnostic::error(
                        "E0270",
                        format!(
                            "unknown capability '{}' in 'needs' clause (supported: io, fs)",
                            cap
                        ),
                        *span,
                    ));
                }
            }
        }
    }

    if !enforced {
        return;
    }

    let Some(actual) = inferred.get(&f.name) else {
        return;
    };
    for eff in actual {
        if !allowed.contains(eff) {
            let via = origins
                .get(&(f.name.clone(), *eff))
                .map(|s| s.as_str())
                .unwrap_or("<direct>");
            let msg = if via == "<direct>" {
                format!(
                    "function '{}' performs undeclared effect '{}'",
                    f.name,
                    eff.as_str()
                )
            } else {
                format!(
                    "function '{}' performs undeclared effect '{}' via call to '{}'",
                    f.name,
                    eff.as_str(),
                    via
                )
            };
            let hint = if f.attrs.pure {
                format!(
                    "remove #[pure] or remove the '{}' operation from '{}'",
                    eff.as_str(),
                    f.name
                )
            } else {
                format!("add '{}' to 'needs {{ ... }}' on '{}'", eff.as_str(), f.name)
            };
            diags.push(Diagnostic::error("E0271", msg, f.span).with_note(hint));
        }
    }
}
