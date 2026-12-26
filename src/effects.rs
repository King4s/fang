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

fn infer_with_origins(
    program: &Program,
) -> (
    HashMap<String, BTreeSet<Effect>>,
    HashMap<(String, Effect), String>,
) {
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
        ExprKind::Forall { lo, hi, body, .. } => {
            walk_expr(lo, direct, callees);
            walk_expr(hi, direct, callees);
            walk_expr(body, direct, callees);
        }
        _ => {}
    }
}

/// Statically verify `#[pure]` and `needs { ... }` capability declarations on every function.
pub fn check_effects(program: &Program) -> Vec<Diagnostic> {
    let (inferred, origins) = infer_with_origins(program);
    let mut diags = Vec::new();

    for f in &program.functions {
        check_fn_effects(f, &inferred, &origins, &mut diags);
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
