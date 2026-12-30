use std::collections::BTreeMap;

use crate::ast::{BinOp, Block, Expr, ExprKind, Span, Stmt, Type};
use crate::formula::{Formula, Term};

/// Synthesize missing loop `invariant { ... }` bounds for failing `while` loops.
pub(crate) fn repair_missing_loop_invariants(
    source: &str,
    checked: &crate::ast::CheckedProgram,
    report: &crate::VerificationReport,
) -> Option<(String, Vec<(String, String)>)> {
    use std::collections::BTreeSet;
    let target_fns: BTreeSet<&str> = report
        .failures
        .iter()
        .filter(|f| {
            matches!(
                f.vc.kind,
                crate::formula::VcKind::LoopTerminationNonNeg
                    | crate::formula::VcKind::BoundsCheck
                    | crate::formula::VcKind::Overflow
                    | crate::formula::VcKind::LoopInvariantInit
                    | crate::formula::VcKind::LoopInvariantPreserved
                    | crate::formula::VcKind::Postcondition
            )
        })
        .map(|f| f.vc.function.as_str())
        .collect();
    if target_fns.is_empty() {
        return None;
    }
    let mut edits: Vec<(usize, String, String, String)> = Vec::new();
    for f in &checked.program.functions {
        if !target_fns.contains(f.name.as_str()) {
            continue;
        }
        collect_while_inv_edits(source, checked, &f.name, &f.body, &mut edits);
    }
    if edits.is_empty() {
        return None;
    }
    edits.sort_by_key(|a| std::cmp::Reverse(a.0));
    let mut patched = source.to_string();
    let mut patches = Vec::new();
    for (offset, text, fname, clause) in edits {
        patched.insert_str(offset, &text);
        patches.push((fname, clause));
    }
    Some((patched, patches))
}

fn collect_while_inv_edits(
    source: &str,
    checked: &crate::ast::CheckedProgram,
    fn_name: &str,
    block: &Block,
    edits: &mut Vec<(usize, String, String, String)>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::While { cond, invariants, span, body, .. } => {
                let mut bounds = Vec::new();
                extract_while_bounds(cond, checked, &mut bounds);
                let mut missing = Vec::new();
                for (var_name, ub_str, is_unsigned) in bounds {
                    let already_bounded = invariants.iter().any(|inv| expr_mentions_var(inv, &var_name));
                    if !already_bounded {
                        if is_unsigned {
                            missing.push(format!("{} <= {}", var_name, ub_str));
                        } else {
                            missing.push(format!("0 <= {} && {} <= {}", var_name, var_name, ub_str));
                        }
                    }
                }
                if !missing.is_empty() {
                    if let Some(brace_off) = find_while_body_brace_offset(source, *span) {
                        let clause = format!("invariant {{ {} }}", missing.join(" && "));
                        edits.push((brace_off, format!("{} ", clause), fn_name.to_string(), clause));
                    }
                }
                collect_while_inv_edits(source, checked, fn_name, body, edits);
            }
            Stmt::For { body, .. } => collect_while_inv_edits(source, checked, fn_name, body, edits),
            _ => {}
        }
    }
}

fn extract_while_bounds(
    cond: &Expr,
    checked: &crate::ast::CheckedProgram,
    out: &mut Vec<(String, String, bool)>,
) {
    if let ExprKind::Binary(op, a, b) = &cond.kind {
        if *op == BinOp::And {
            extract_while_bounds(a, checked, out);
            extract_while_bounds(b, checked, out);
            return;
        }
        if matches!(op, BinOp::Lt | BinOp::Le) {
            if let ExprKind::Var(name) = &a.kind {
                if let Some(ub) = ast_expr_to_measure(b) {
                    let is_unsigned = checked.expr_type(a).is_unsigned();
                    out.push((name.clone(), ub, is_unsigned));
                }
            }
        }
    }
}

fn expr_mentions_var(expr: &Expr, name: &str) -> bool {
    match &expr.kind {
        ExprKind::Var(v) => v == name,
        ExprKind::Binary(_, a, b) | ExprKind::Index { base: a, index: b } => {
            expr_mentions_var(a, name) || expr_mentions_var(b, name)
        }
        ExprKind::Unary(_, a) | ExprKind::Len(a) | ExprKind::Cast { expr: a, .. } => {
            expr_mentions_var(a, name)
        }
        _ => false,
    }
}

/// Synthesize `decreases { ... }` clauses for `#[total]` functions missing loop measures (`E0231`).
pub(crate) fn repair_missing_decreases(source: &str) -> Option<(String, Vec<(String, String)>)> {
    let program = crate::parser::parse_source(source).ok()?;
    let mut edits: Vec<(usize, String, String, String)> = Vec::new();
    for f in &program.functions {
        if !f.attrs.total {
            continue;
        }
        collect_while_edits(source, &f.name, &f.body, &mut edits);
    }
    if edits.is_empty() {
        return None;
    }
    edits.sort_by_key(|a| std::cmp::Reverse(a.0));
    let mut patched = source.to_string();
    let mut patches = Vec::new();
    for (offset, text, fname, clause) in edits {
        patched.insert_str(offset, &text);
        patches.push((fname, clause));
    }
    Some((patched, patches))
}

fn collect_while_edits(
    source: &str,
    fn_name: &str,
    block: &Block,
    edits: &mut Vec<(usize, String, String, String)>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::While { cond, decreases: None, span, body, .. } => {
                if let Some(measure) = synth_decreases_from_cond(cond) {
                    if let Some(brace_off) = find_while_body_brace_offset(source, *span) {
                        edits.push((
                            brace_off,
                            format!("decreases {{ {} }} ", measure),
                            fn_name.to_string(),
                            format!("decreases {{ {} }}", measure),
                        ));
                    }
                }
                collect_while_edits(source, fn_name, body, edits);
            }
            Stmt::While { body, .. } | Stmt::For { body, .. } => {
                collect_while_edits(source, fn_name, body, edits);
            }
            _ => {}
        }
    }
}

fn synth_decreases_from_cond(cond: &Expr) -> Option<String> {
    if let ExprKind::Binary(op, a, b) = &cond.kind {
        if *op == BinOp::And {
            return synth_decreases_from_cond(a).or_else(|| synth_decreases_from_cond(b));
        }
        let sa = ast_expr_to_measure(a)?;
        let sb = ast_expr_to_measure(b)?;
        match op {
            BinOp::Lt => Some(format!("{} - {}", sb, sa)),
            BinOp::Le => Some(format!("({} - {}) + 1", sb, sa)),
            BinOp::Gt => Some(format!("{} - {}", sa, sb)),
            BinOp::Ge => Some(format!("({} - {}) + 1", sa, sb)),
            _ => None,
        }
    } else {
        None
    }
}

fn ast_expr_to_measure(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.clone()),
        ExprKind::IntLit(n) => Some(n.to_string()),
        ExprKind::Len(inner) => Some(format!("{}.len()", ast_expr_to_measure(inner)?)),
        ExprKind::Binary(BinOp::Add, a, b) => Some(format!(
            "({} + {})",
            ast_expr_to_measure(a)?,
            ast_expr_to_measure(b)?
        )),
        ExprKind::Binary(BinOp::Sub, a, b) => Some(format!(
            "({} - {})",
            ast_expr_to_measure(a)?,
            ast_expr_to_measure(b)?
        )),
        _ => None,
    }
}

fn find_while_body_brace_offset(source: &str, span: Span) -> Option<usize> {
    let start = line_col_to_byte(source, span.line, span.col)?;
    let bytes = source.as_bytes();
    let mut i = start;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let before = source[..i].trim_end();
            if before.ends_with("invariant") || before.ends_with("decreases") {
                let mut depth = 1usize;
                i += 1;
                while i < bytes.len() && depth > 0 {
                    match bytes[i] {
                        b'{' => depth += 1,
                        b'}' => depth -= 1,
                        _ => {}
                    }
                    i += 1;
                }
                continue;
            }
            return Some(i);
        }
        i += 1;
    }
    None
}

pub(crate) fn formula_to_fang_expr(
    f: &Formula,
    params: &BTreeMap<&str, &Type>,
) -> Option<String> {
    let term_s = |t: &Term| -> Option<String> { term_to_fang_expr(t, params) };
    match f {
        Formula::Bool(b) => Some(b.to_string()),
        Formula::Atom(a) if params.contains_key(a.as_str()) => Some(a.clone()),
        Formula::Eq(a, b) => Some(format!("{} == {}", term_s(a)?, term_s(b)?)),
        Formula::Ne(a, b) => Some(format!("{} != {}", term_s(a)?, term_s(b)?)),
        Formula::Lt(a, b) => Some(format!("{} < {}", term_s(a)?, term_s(b)?)),
        Formula::Le(a, b) => Some(format!("{} <= {}", term_s(a)?, term_s(b)?)),
        Formula::Gt(a, b) => Some(format!("{} > {}", term_s(a)?, term_s(b)?)),
        Formula::Ge(a, b) => Some(format!("{} >= {}", term_s(a)?, term_s(b)?)),
        Formula::Not(a) => Some(format!("!({})", formula_to_fang_expr(a, params)?)),
        Formula::And(vs) => {
            let parts: Option<Vec<String>> =
                vs.iter().map(|v| formula_to_fang_expr(v, params)).collect();
            Some(parts?.join(" && "))
        }
        Formula::Or(vs) => {
            let parts: Option<Vec<String>> =
                vs.iter().map(|v| formula_to_fang_expr(v, params)).collect();
            Some(format!("({})", parts?.join(" || ")))
        }
        _ => None,
    }
}

pub(crate) fn term_to_fang_expr(t: &Term, params: &BTreeMap<&str, &Type>) -> Option<String> {
    match t {
        Term::Int(n) => Some(n.to_string()),
        Term::Neg(inner) => match inner.as_ref() {
            Term::Int(n) => Some(format!("-{}", n)),
            other => Some(format!("(-{})", term_to_fang_expr(other, params)?)),
        },
        Term::Var(v) if params.contains_key(v.as_str()) => Some(v.clone()),
        Term::Len(inner) => Some(format!("{}.len()", term_to_fang_expr(inner, params)?)),
        Term::Add(a, b) => Some(format!(
            "({} + {})",
            term_to_fang_expr(a, params)?,
            term_to_fang_expr(b, params)?
        )),
        Term::Sub(a, b) => Some(format!(
            "({} - {})",
            term_to_fang_expr(a, params)?,
            term_to_fang_expr(b, params)?
        )),
        _ => None,
    }
}

pub(crate) fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros()).div_ceil(2));
    loop {
        let next = (x + n / x) / 2;
        if next >= x {
            return x;
        }
        x = next;
    }
}

pub(crate) fn find_fn_body_brace_offset(source: &str, span: Span) -> Option<usize> {
    let start = line_col_to_byte(source, span.line, span.col)?;
    let bytes = source.as_bytes();
    let mut i = start;
    let mut paren_depth = 0usize;
    let mut brace_depth = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => paren_depth += 1,
            b')' => paren_depth = paren_depth.saturating_sub(1),
            b'{' if paren_depth == 0 => {
                let before = source[..i].trim_end();
                let is_contract = before.ends_with("requires")
                    || before.ends_with("ensures")
                    || before.ends_with("decreases");
                if is_contract {
                    brace_depth += 1;
                    i += 1;
                    while i < bytes.len() && brace_depth > 0 {
                        match bytes[i] {
                            b'{' => brace_depth += 1,
                            b'}' => brace_depth -= 1,
                            _ => {}
                        }
                        i += 1;
                    }
                    continue;
                }
                return Some(i);
            }
            _ => {}
        }
        i += 1;
    }
    None
}

pub(crate) fn line_col_to_byte(source: &str, line: usize, col: usize) -> Option<usize> {
    if line == 1 {
        return Some(col.saturating_sub(1).min(source.len()));
    }
    let mut cur_line = 1usize;
    for (idx, b) in source.bytes().enumerate() {
        if b == b'\n' {
            cur_line += 1;
            if cur_line == line {
                return Some((idx + 1 + col.saturating_sub(1)).min(source.len()));
            }
        }
    }
    None
}

pub(crate) fn find_expr_by_span_in_block<'a, F: Fn(&Expr) -> bool>(
    block: &'a Block,
    target: Span,
    pred: &F,
) -> Option<&'a Expr> {
    for stmt in &block.stmts {
        let found = match stmt {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::IndexAssign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::DerefAssign { value, .. }
            | Stmt::Return { value: Some(value), .. } => find_expr_by_span(value, target, pred),
            Stmt::Print { expr, .. }
            | Stmt::Assert { expr, .. }
            | Stmt::Assume { expr, .. }
            | Stmt::Expr(expr) => find_expr_by_span(expr, target, pred),
            Stmt::For { start, end, body, .. } => find_expr_by_span(start, target, pred)
                .or_else(|| find_expr_by_span(end, target, pred))
                .or_else(|| find_expr_by_span_in_block(body, target, pred)),
            Stmt::While { cond, body, .. } => find_expr_by_span(cond, target, pred)
                .or_else(|| find_expr_by_span_in_block(body, target, pred)),
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => None,
        };
        if found.is_some() {
            return found;
        }
    }
    block
        .tail
        .as_ref()
        .and_then(|e| find_expr_by_span(e, target, pred))
}

fn find_expr_by_span<'a, F: Fn(&Expr) -> bool>(
    expr: &'a Expr,
    target: Span,
    pred: &F,
) -> Option<&'a Expr> {
    if expr.span.file_id == target.file_id
        && expr.span.line == target.line
        && expr.span.col == target.col
        && pred(expr)
    {
        return Some(expr);
    }
    match &expr.kind {
        ExprKind::Binary(_, a, b) => {
            find_expr_by_span(a, target, pred).or_else(|| find_expr_by_span(b, target, pred))
        }
        ExprKind::Unary(_, a)
        | ExprKind::Len(a)
        | ExprKind::Try(a)
        | ExprKind::Cast { expr: a, .. }
        | ExprKind::FieldAccess { base: a, .. } => find_expr_by_span(a, target, pred),
        ExprKind::Index { base, index } => {
            find_expr_by_span(base, target, pred).or_else(|| find_expr_by_span(index, target, pred))
        }
        ExprKind::If { cond, then_branch, else_branch } => find_expr_by_span(cond, target, pred)
            .or_else(|| find_expr_by_span_in_block(then_branch, target, pred))
            .or_else(|| {
                else_branch
                    .as_ref()
                    .and_then(|b| find_expr_by_span_in_block(b, target, pred))
            }),
        ExprKind::Match { scrutinee, arms } => find_expr_by_span(scrutinee, target, pred)
            .or_else(|| arms.iter().find_map(|a| find_expr_by_span(&a.body, target, pred))),
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            args.iter().find_map(|a| find_expr_by_span(a, target, pred))
        }
        ExprKind::MethodCall { receiver, args, .. } => find_expr_by_span(receiver, target, pred)
            .or_else(|| args.iter().find_map(|a| find_expr_by_span(a, target, pred))),
        ExprKind::StructLit { fields, .. } => {
            fields.iter().find_map(|(_, e)| find_expr_by_span(e, target, pred))
        }
        ExprKind::EnumLit { payload: Some(p), .. } => find_expr_by_span(p, target, pred),
        _ => None,
    }
}
