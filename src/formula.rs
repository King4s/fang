use std::collections::BTreeSet;
use std::fmt;

use crate::ast::{Block, CheckedProgram, Expr, ExprKind, Span, Stmt, Type};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    Int(i128),
    Var(String),
    Add(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Div(Box<Term>, Box<Term>),
    Mod(Box<Term>, Box<Term>),
    Neg(Box<Term>),
    Len(Box<Term>),
    Field(Box<Term>, String),
    Select(Box<Term>, Box<Term>),
    Store(Box<Term>, Box<Term>, Box<Term>),
    Tag(Box<Term>),
    Payload(Box<Term>),
    Ite(Box<Formula>, Box<Term>, Box<Term>),
    App(String, Vec<Term>),
}

#[allow(clippy::should_implement_trait)]
impl Term {
    pub fn add(a: Term, b: Term) -> Term {
        Term::Add(Box::new(a), Box::new(b))
    }
    pub fn sub(a: Term, b: Term) -> Term {
        Term::Sub(Box::new(a), Box::new(b))
    }
    pub fn mul(a: Term, b: Term) -> Term {
        Term::Mul(Box::new(a), Box::new(b))
    }
    pub fn div(a: Term, b: Term) -> Term {
        Term::Div(Box::new(a), Box::new(b))
    }
    pub fn rem(a: Term, b: Term) -> Term {
        Term::Mod(Box::new(a), Box::new(b))
    }
    pub fn neg(a: Term) -> Term {
        Term::Neg(Box::new(a))
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Int(n) => write!(f, "{}", n),
            Term::Var(v) => write!(f, "{}", v),
            Term::Add(a, b) => write!(f, "({} + {})", a, b),
            Term::Sub(a, b) => write!(f, "({} - {})", a, b),
            Term::Mul(a, b) => write!(f, "({} * {})", a, b),
            Term::Div(a, b) => write!(f, "({} / {})", a, b),
            Term::Mod(a, b) => write!(f, "({} % {})", a, b),
            Term::Neg(a) => write!(f, "(-{})", a),
            Term::Len(a) => write!(f, "len({})", a),
            Term::Field(a, fld) => write!(f, "{}.{}", a, fld),
            Term::Select(a, i) => write!(f, "{}[{}]", a, i),
            Term::Store(a, i, v) => write!(f, "store({}, {}, {})", a, i, v),
            Term::Tag(a) => write!(f, "tag({})", a),
            Term::Payload(a) => write!(f, "payload({})", a),
            Term::Ite(c, t, e) => write!(f, "(if {} then {} else {})", c, t, e),
            Term::App(name, args) => {
                let s: Vec<String> = args.iter().map(|a| a.to_string()).collect();
                write!(f, "{}({})", name, s.join(", "))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Formula {
    Bool(bool),
    Atom(String),
    Eq(Term, Term),
    Ne(Term, Term),
    Lt(Term, Term),
    Le(Term, Term),
    Gt(Term, Term),
    Ge(Term, Term),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    Forall {
        var: String,
        lo: Term,
        hi: Term,
        body: Box<Formula>,
    },
}

#[allow(clippy::should_implement_trait)]
impl Formula {
    pub fn not(a: Formula) -> Formula {
        Formula::Not(Box::new(a))
    }
    pub fn implies(a: Formula, b: Formula) -> Formula {
        Formula::Implies(Box::new(a), Box::new(b))
    }
    pub fn and_all(items: Vec<Formula>) -> Formula {
        match items.len() {
            0 => Formula::Bool(true),
            1 => items.into_iter().next().unwrap(),
            _ => Formula::And(items),
        }
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Formula::Bool(b) => write!(f, "{}", b),
            Formula::Atom(a) => write!(f, "{}", a),
            Formula::Eq(a, b) => write!(f, "({} == {})", a, b),
            Formula::Ne(a, b) => write!(f, "({} != {})", a, b),
            Formula::Lt(a, b) => write!(f, "({} < {})", a, b),
            Formula::Le(a, b) => write!(f, "({} <= {})", a, b),
            Formula::Gt(a, b) => write!(f, "({} > {})", a, b),
            Formula::Ge(a, b) => write!(f, "({} >= {})", a, b),
            Formula::Not(a) => write!(f, "(!{})", a),
            Formula::And(v) => {
                let s: Vec<String> = v.iter().map(|x| x.to_string()).collect();
                write!(f, "({})", s.join(" && "))
            }
            Formula::Or(v) => {
                let s: Vec<String> = v.iter().map(|x| x.to_string()).collect();
                write!(f, "({})", s.join(" || "))
            }
            Formula::Implies(a, b) => write!(f, "({} ==> {})", a, b),
            Formula::Forall { var, lo, hi, body } => {
                write!(f, "(forall {} in {}..{} {{ {} }})", var, lo, hi, body)
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VcKind {
    Precondition,
    Postcondition,
    Overflow,
    DivByZero,
    ShiftBounds,
    BoundsCheck,
    Assertion,
    LoopInvariantInit,
    LoopInvariantPreserved,
    LoopTerminationNonNeg,
    LoopTerminationDecreases,
}

impl fmt::Display for VcKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            VcKind::Precondition => "precondition",
            VcKind::Postcondition => "postcondition",
            VcKind::Overflow => "overflow-free",
            VcKind::DivByZero => "div-by-zero",
            VcKind::ShiftBounds => "shift-bounds",
            VcKind::BoundsCheck => "bounds-check",
            VcKind::Assertion => "assertion",
            VcKind::LoopInvariantInit => "invariant-init",
            VcKind::LoopInvariantPreserved => "invariant-preserved",
            VcKind::LoopTerminationNonNeg => "decreases-non-neg",
            VcKind::LoopTerminationDecreases => "decreases-strictly",
        };
        write!(f, "{}", s)
    }
}

#[derive(Debug, Clone)]
pub struct VerificationCondition {
    pub id: usize,
    pub function: String,
    pub kind: VcKind,
    pub description: String,
    pub span: Span,
    pub premises: Vec<Formula>,
    pub goal: Formula,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymVal {
    Int(Term),
    Bool(Formula),
}

impl SymVal {
    pub fn into_term(self) -> Term {
        match self {
            SymVal::Int(t) => t,
            SymVal::Bool(f) => Term::Ite(Box::new(f), Box::new(Term::Int(1)), Box::new(Term::Int(0))),
        }
    }
    pub fn into_formula(self) -> Formula {
        match self {
            SymVal::Bool(f) => f,
            SymVal::Int(t) => Formula::Ne(t, Term::Int(0)),
        }
    }
}

pub fn merge_sym_val(cond: &Formula, t: &SymVal, e: &SymVal) -> SymVal {
    if std::mem::discriminant(t) == std::mem::discriminant(e) {
        match (t, e) {
            (SymVal::Int(a), SymVal::Int(b)) if a == b => return SymVal::Int(a.clone()),
            (SymVal::Bool(a), SymVal::Bool(b)) if a == b => return SymVal::Bool(a.clone()),
            (SymVal::Int(a), SymVal::Int(b)) => {
                return SymVal::Int(Term::Ite(
                    Box::new(cond.clone()),
                    Box::new(a.clone()),
                    Box::new(b.clone()),
                ));
            }
            (SymVal::Bool(a), SymVal::Bool(b)) => {
                return SymVal::Bool(Formula::Or(vec![
                    Formula::And(vec![cond.clone(), a.clone()]),
                    Formula::And(vec![Formula::not(cond.clone()), b.clone()]),
                ]));
            }
            _ => unreachable!(),
        }
    }
    SymVal::Int(Term::Ite(
        Box::new(cond.clone()),
        Box::new(t.clone().into_term()),
        Box::new(e.clone().into_term()),
    ))
}

pub(crate) fn extract_root_var(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::Ref { expr: inner, .. }
        | ExprKind::Index { base: inner, .. }
        | ExprKind::FieldAccess { base: inner, .. } => extract_root_var(inner),
        _ => None,
    }
}

pub fn collect_modified_vars(checked: &CheckedProgram, block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => {
                collect_modified_in_expr(checked, value, out);
            }
            Stmt::Assign { name, value, .. } => {
                out.insert(name.clone());
                collect_modified_in_expr(checked, value, out);
            }
            Stmt::IndexAssign { target, index, value, .. } => {
                out.insert(target.clone());
                collect_modified_in_expr(checked, index, out);
                collect_modified_in_expr(checked, value, out);
            }
            Stmt::FieldAssign { target, value, .. } => {
                out.insert(target.clone());
                collect_modified_in_expr(checked, value, out);
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_modified_in_expr(checked, v, out);
            }
            Stmt::Return { value: None, .. } => {}
            Stmt::For { var, start, end, invariants, body, .. } => {
                out.insert(var.clone());
                collect_modified_in_expr(checked, start, out);
                collect_modified_in_expr(checked, end, out);
                for inv in invariants {
                    collect_modified_in_expr(checked, inv, out);
                }
                collect_modified_vars(checked, body, out);
            }
            Stmt::While { cond, invariants, decreases, body, .. } => {
                collect_modified_in_expr(checked, cond, out);
                for inv in invariants {
                    collect_modified_in_expr(checked, inv, out);
                }
                if let Some(d) = decreases {
                    collect_modified_in_expr(checked, d, out);
                }
                collect_modified_vars(checked, body, out);
            }
            Stmt::Print { expr, .. }
            | Stmt::Assert { expr, .. }
            | Stmt::Assume { expr, .. }
            | Stmt::Expr(expr) => {
                collect_modified_in_expr(checked, expr, out);
            }
            Stmt::DerefAssign { target, value, .. } => {
                out.insert(target.clone());
                collect_modified_in_expr(checked, value, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_modified_in_expr(checked, tail, out);
    }
}

pub(crate) fn collect_modified_in_expr(checked: &CheckedProgram, expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Var(_)
        | ExprKind::Result => {}
        ExprKind::Unary(_, inner)
        | ExprKind::Deref(inner)
        | ExprKind::Len(inner)
        | ExprKind::Try(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::FieldAccess { base: inner, .. } => {
            collect_modified_in_expr(checked, inner, out);
        }
        ExprKind::Ref { mutable, expr: inner } => {
            if *mutable {
                if let Some(name) = extract_root_var(inner) {
                    out.insert(name);
                }
            }
            collect_modified_in_expr(checked, inner, out);
        }
        ExprKind::Binary(_, lhs, rhs) => {
            collect_modified_in_expr(checked, lhs, out);
            collect_modified_in_expr(checked, rhs, out);
        }
        ExprKind::Index { base, index } => {
            collect_modified_in_expr(checked, base, out);
            collect_modified_in_expr(checked, index, out);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_modified_in_expr(checked, cond, out);
            collect_modified_vars(checked, then_branch, out);
            if let Some(eb) = else_branch {
                collect_modified_vars(checked, eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_modified_in_expr(checked, scrutinee, out);
            for arm in arms {
                collect_modified_in_expr(checked, &arm.body, out);
            }
        }
        ExprKind::Call { callee, args } => {
            let fn_def = checked.fn_map.get(callee);
            for (i, a) in args.iter().enumerate() {
                if fn_def
                    .and_then(|f| f.params.get(i))
                    .is_some_and(|p| matches!(p.ty, Type::MutSlice(_) | Type::MutRef(_)))
                {
                    if let Some(name) = extract_root_var(a) {
                        out.insert(name);
                    }
                }
                collect_modified_in_expr(checked, a, out);
            }
        }
        ExprKind::MethodCall { receiver, method, args } => {
            if matches!(method.as_str(), "push" | "pop") {
                if let Some(name) = extract_root_var(receiver) {
                    out.insert(name);
                }
            }
            collect_modified_in_expr(checked, receiver, out);
            for a in args {
                collect_modified_in_expr(checked, a, out);
            }
        }
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                collect_modified_in_expr(checked, e, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, e) in fields {
                collect_modified_in_expr(checked, e, out);
            }
        }
        ExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_modified_in_expr(checked, p, out);
            }
        }
        ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
            collect_modified_in_expr(checked, lo, out);
            collect_modified_in_expr(checked, hi, out);
            collect_modified_in_expr(checked, body, out);
        }
        ExprKind::Old(inner) => collect_modified_in_expr(checked, inner, out),
    }
}
