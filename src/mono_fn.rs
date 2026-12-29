use std::collections::{HashMap, HashSet};

use crate::ast::{Block, Expr, ExprKind, Function, Program, Stmt, Type};
use crate::mono::mangle_name;

/// Monomorphize generic functions (e.g. `fn id<T>(x: T) -> T` called with `i64` -> `id__i64`)
/// before struct/enum monomorphization so generic return types like `Option<T>` expand cleanly.
pub(crate) fn monomorphize_functions(program: &mut Program) {
    if !program.functions.iter().any(|f| !f.type_params.is_empty()) {
        return;
    }

    let generic_fns: HashMap<String, Function> = program
        .functions
        .iter()
        .filter(|f| !f.type_params.is_empty())
        .map(|f| (f.name.clone(), f.clone()))
        .collect();

    let mut known_rets: HashMap<String, Type> = program
        .functions
        .iter()
        .filter(|f| f.type_params.is_empty())
        .map(|f| (f.name.clone(), f.ret_type.clone()))
        .collect();
    for sp in &program.specs {
        known_rets.insert(sp.name.clone(), sp.ret_type.clone());
    }
    let const_types: HashMap<String, Type> = program
        .consts
        .iter()
        .map(|c| (c.name.clone(), c.ty.clone()))
        .collect();
    let struct_fields: HashMap<String, HashMap<String, Type>> = program
        .structs
        .iter()
        .map(|s| {
            let fs = s.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
            (s.name.clone(), fs)
        })
        .collect();

    let mut next_expr_id = find_max_expr_id(program) + 1;
    let mut inst_fns: HashMap<String, Function> = HashMap::new();
    let mut queue: Vec<String> = Vec::new();
    let mut concrete: Vec<Function> = program
        .functions
        .iter()
        .filter(|f| f.type_params.is_empty())
        .cloned()
        .collect();

    // Pass 1: rewrite generic call sites inside all initially concrete functions.
    for f in &mut concrete {
        let mut ctx = InferCtx {
            env: const_types.clone(),
            known_rets: &mut known_rets,
            struct_fields: &struct_fields,
            generic_fns: &generic_fns,
            inst_fns: &mut inst_fns,
            queue: &mut queue,
            next_expr_id: &mut next_expr_id,
        };
        for p in &f.params {
            ctx.env.insert(p.name.clone(), p.ty.clone());
        }
        ctx.rewrite_block(&mut f.body);
        for r in &mut f.requires { ctx.rewrite_expr(r); }
        for e in &mut f.ensures { ctx.rewrite_expr(e); }
        if let Some(d) = &mut f.decreases { ctx.rewrite_expr(d); }
    }

    // Pass 2: transitively rewrite newly instantiated generic functions.
    while let Some(name) = queue.pop() {
        let Some(mut f) = inst_fns.remove(&name) else { continue };
        let mut ctx = InferCtx {
            env: const_types.clone(),
            known_rets: &mut known_rets,
            struct_fields: &struct_fields,
            generic_fns: &generic_fns,
            inst_fns: &mut inst_fns,
            queue: &mut queue,
            next_expr_id: &mut next_expr_id,
        };
        for p in &f.params {
            ctx.env.insert(p.name.clone(), p.ty.clone());
        }
        ctx.rewrite_block(&mut f.body);
        for r in &mut f.requires { ctx.rewrite_expr(r); }
        for e in &mut f.ensures { ctx.rewrite_expr(e); }
        if let Some(d) = &mut f.decreases { ctx.rewrite_expr(d); }
        inst_fns.insert(name, f);
    }

    let mut added: Vec<Function> = inst_fns.into_values().collect();
    added.sort_by(|a, b| a.name.cmp(&b.name));
    concrete.extend(added);
    program.functions = concrete;
}

struct InferCtx<'a> {
    env: HashMap<String, Type>,
    known_rets: &'a mut HashMap<String, Type>,
    struct_fields: &'a HashMap<String, HashMap<String, Type>>,
    generic_fns: &'a HashMap<String, Function>,
    inst_fns: &'a mut HashMap<String, Function>,
    queue: &'a mut Vec<String>,
    next_expr_id: &'a mut usize,
}

impl<'a> InferCtx<'a> {
    fn infer_expr_ty(&self, expr: &Expr) -> Option<Type> {
        match &expr.kind {
            ExprKind::IntLit(_) => Some(Type::I64),
            ExprKind::FloatLit(_) => Some(Type::F64),
            ExprKind::BoolLit(_) => Some(Type::Bool),
            ExprKind::StrLit(_) => Some(Type::Str),
            ExprKind::ByteStr(_) => Some(Type::Slice(Box::new(Type::U8))),
            ExprKind::Var(n) => self.env.get(n).cloned(),
            ExprKind::Cast { ty, .. } => Some(ty.clone()),
            ExprKind::StructLit { name, .. } => Some(Type::Struct(name.clone())),
            ExprKind::ArrayLit(elems) => {
                let et = elems.first().and_then(|e| self.infer_expr_ty(e)).unwrap_or(Type::I64);
                Some(Type::Array(Box::new(et), elems.len()))
            }
            ExprKind::Ref { mutable, expr: inner } => {
                let it = self.infer_expr_ty(inner)?;
                Some(match it {
                    Type::Array(t, _) | Type::Vec(t) | Type::Slice(t) | Type::MutSlice(t) => {
                        if *mutable { Type::MutSlice(t) } else { Type::Slice(t) }
                    }
                    other if *mutable => Type::MutRef(Box::new(other)),
                    other => other,
                })
            }
            ExprKind::Deref(inner) => match self.infer_expr_ty(inner)? {
                Type::MutRef(t) => Some(*t),
                other => Some(other),
            },
            ExprKind::FieldAccess { base, field } => {
                let bt = self.infer_expr_ty(base)?;
                let sname = match bt {
                    Type::Struct(n) => n,
                    Type::MutRef(inner) => match *inner {
                        Type::Struct(n) => n,
                        _ => return None,
                    },
                    _ => return None,
                };
                self.struct_fields.get(&sname)?.get(field).cloned()
            }
            ExprKind::Call { callee, .. } => self.known_rets.get(callee).cloned(),
            ExprKind::If { then_branch, .. } => {
                then_branch.tail.as_ref().and_then(|t| self.infer_expr_ty(t))
            }
            ExprKind::Binary(op, l, _) => match op {
                crate::ast::BinOp::Eq | crate::ast::BinOp::Ne | crate::ast::BinOp::Lt
                | crate::ast::BinOp::Le | crate::ast::BinOp::Gt | crate::ast::BinOp::Ge
                | crate::ast::BinOp::And | crate::ast::BinOp::Or | crate::ast::BinOp::Implies => Some(Type::Bool),
                _ => self.infer_expr_ty(l),
            },
            ExprKind::Unary(crate::ast::UnOp::Not, _) => Some(Type::Bool),
            ExprKind::Unary(crate::ast::UnOp::Neg, e) => self.infer_expr_ty(e),
            ExprKind::Len(_) => Some(Type::Usize),
            _ => None,
        }
    }

    fn rewrite_block(&mut self, block: &mut Block) {
        let saved = self.env.clone();
        for stmt in &mut block.stmts {
            self.rewrite_stmt(stmt);
        }
        if let Some(tail) = &mut block.tail {
            self.rewrite_expr(tail);
        }
        self.env = saved;
    }

    fn rewrite_stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                self.rewrite_expr(value);
                let inferred = ty.clone().or_else(|| self.infer_expr_ty(value));
                if let Some(t) = inferred {
                    self.env.insert(name.clone(), t);
                }
            }
            Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::DerefAssign { value, .. } => self.rewrite_expr(value),
            Stmt::IndexAssign { index, value, .. } => {
                self.rewrite_expr(index);
                self.rewrite_expr(value);
            }
            Stmt::For { var, start, end, invariants, body, .. } => {
                self.rewrite_expr(start);
                self.rewrite_expr(end);
                let saved = self.env.clone();
                let it = self.infer_expr_ty(end).or_else(|| self.infer_expr_ty(start)).unwrap_or(Type::Usize);
                self.env.insert(var.clone(), it);
                for inv in invariants { self.rewrite_expr(inv); }
                self.rewrite_block(body);
                self.env = saved;
            }
            Stmt::While { cond, invariants, decreases, body, .. } => {
                self.rewrite_expr(cond);
                for inv in invariants { self.rewrite_expr(inv); }
                if let Some(d) = decreases { self.rewrite_expr(d); }
                self.rewrite_block(body);
            }
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } | Stmt::Print { expr, .. } | Stmt::Expr(expr) => {
                self.rewrite_expr(expr);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value { self.rewrite_expr(v); }
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }

    fn rewrite_expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Call { callee, args } => {
                for a in args.iter_mut() {
                    self.rewrite_expr(a);
                }
                if let Some(tmpl) = self.generic_fns.get(callee.as_str()).cloned() {
                    let tp_set: HashSet<&str> = tmpl.type_params.iter().map(|s| s.as_str()).collect();
                    let mut mapping: HashMap<String, Type> = HashMap::new();
                    for (p, a) in tmpl.params.iter().zip(args.iter()) {
                        if let Some(aty) = self.infer_expr_ty(a) {
                            match_type_pattern(&p.ty, &aty, &tp_set, &mut mapping);
                        }
                    }
                    if tmpl.type_params.iter().all(|tp| mapping.contains_key(tp)) {
                        let type_args: Vec<Type> = tmpl.type_params.iter().map(|tp| mapping[tp].clone()).collect();
                        let mangled = mangle_name(callee, &type_args);
                        if !self.known_rets.contains_key(&mangled) {
                            let mut inst = tmpl.clone();
                            inst.name = mangled.clone();
                            inst.type_params.clear();
                            for p in &mut inst.params {
                                p.ty = subst_ty(&p.ty, &mapping);
                            }
                            inst.ret_type = subst_ty(&inst.ret_type, &mapping);
                            for r in &mut inst.requires { subst_expr_types(r, &mapping, self.next_expr_id); }
                            for e in &mut inst.ensures { subst_expr_types(e, &mapping, self.next_expr_id); }
                            if let Some(d) = &mut inst.decreases { subst_expr_types(d, &mapping, self.next_expr_id); }
                            subst_block_types(&mut inst.body, &mapping, self.next_expr_id);
                            self.known_rets.insert(mangled.clone(), inst.ret_type.clone());
                            self.inst_fns.insert(mangled.clone(), inst);
                            self.queue.push(mangled.clone());
                        }
                        *callee = mangled;
                    }
                }
            }
            ExprKind::Ref { expr: i, .. } | ExprKind::Deref(i) | ExprKind::Unary(_, i)
            | ExprKind::Try(i) | ExprKind::Len(i) | ExprKind::Old(i)
            | ExprKind::FieldAccess { base: i, .. } | ExprKind::Cast { expr: i, .. } => self.rewrite_expr(i),
            ExprKind::Binary(_, a, b) | ExprKind::Index { base: a, index: b } => {
                self.rewrite_expr(a);
                self.rewrite_expr(b);
            }
            ExprKind::If { cond, then_branch, else_branch } => {
                self.rewrite_expr(cond);
                self.rewrite_block(then_branch);
                if let Some(eb) = else_branch { self.rewrite_block(eb); }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.rewrite_expr(scrutinee);
                for arm in arms { self.rewrite_expr(&mut arm.body); }
            }
            ExprKind::Forall { lo, hi, body, .. } | ExprKind::Exists { lo, hi, body, .. } => {
                self.rewrite_expr(lo);
                self.rewrite_expr(hi);
                self.rewrite_expr(body);
            }
            ExprKind::ArrayLit(args) => { for a in args { self.rewrite_expr(a); } }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.rewrite_expr(receiver);
                for a in args { self.rewrite_expr(a); }
            }
            ExprKind::StructLit { fields, .. } => { for (_, v) in fields { self.rewrite_expr(v); } }
            ExprKind::EnumLit { payload, .. } => { if let Some(p) = payload { self.rewrite_expr(p); } }
            ExprKind::IntLit(_) | ExprKind::FloatLit(_) | ExprKind::BoolLit(_)
            | ExprKind::StrLit(_) | ExprKind::ByteStr(_) | ExprKind::Var(_) | ExprKind::Result => {}
        }
    }
}

fn match_type_pattern(pat: &Type, concrete: &Type, tps: &HashSet<&str>, out: &mut HashMap<String, Type>) {
    match (pat, concrete) {
        (Type::Struct(name), c) if tps.contains(name.as_str()) => {
            out.entry(name.clone()).or_insert_with(|| c.clone());
        }
        (Type::Slice(p), Type::Slice(c) | Type::MutSlice(c) | Type::Array(c, _) | Type::Vec(c))
        | (Type::MutSlice(p), Type::MutSlice(c) | Type::Array(c, _) | Type::Vec(c))
        | (Type::MutRef(p), Type::MutRef(c))
        | (Type::Vec(p), Type::Vec(c))
        | (Type::Array(p, _), Type::Array(c, _)) => match_type_pattern(p, c, tps, out),
        (Type::Generic(pn, pa), Type::Generic(cn, ca)) if pn == cn && pa.len() == ca.len() => {
            for (p, c) in pa.iter().zip(ca.iter()) {
                match_type_pattern(p, c, tps, out);
            }
        }
        _ => {}
    }
}

fn subst_ty(ty: &Type, map: &HashMap<String, Type>) -> Type {
    match ty {
        Type::Struct(name) => map.get(name).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(i) => Type::Slice(Box::new(subst_ty(i, map))),
        Type::MutSlice(i) => Type::MutSlice(Box::new(subst_ty(i, map))),
        Type::MutRef(i) => Type::MutRef(Box::new(subst_ty(i, map))),
        Type::Array(i, n) => Type::Array(Box::new(subst_ty(i, map)), *n),
        Type::Vec(i) => Type::Vec(Box::new(subst_ty(i, map))),
        Type::Generic(n, args) => Type::Generic(n.clone(), args.iter().map(|a| subst_ty(a, map)).collect()),
        other => other.clone(),
    }
}

fn subst_block_types(block: &mut Block, map: &HashMap<String, Type>, next_id: &mut usize) {
    crate::ast_visit::walk_block_stmts_mut(
        block,
        &mut |stmt| {
            if let Stmt::Let { ty: Some(t), .. } = stmt {
                *t = subst_ty(t, map);
            }
        },
        &mut |expr| {
            expr.id = *next_id;
            *next_id += 1;
            match &mut expr.kind {
                ExprKind::Cast { ty, .. } => *ty = subst_ty(ty, map),
                ExprKind::EnumLit { type_args, .. } => {
                    for ta in type_args { *ta = subst_ty(ta, map); }
                }
                _ => {}
            }
        },
    );
}

fn subst_expr_types(expr: &mut Expr, map: &HashMap<String, Type>, next_id: &mut usize) {
    crate::ast_visit::walk_expr_mut(expr, &mut |e| {
        e.id = *next_id;
        *next_id += 1;
        match &mut e.kind {
            ExprKind::Cast { ty, .. } => *ty = subst_ty(ty, map),
            ExprKind::EnumLit { type_args, .. } => {
                for ta in type_args { *ta = subst_ty(ta, map); }
            }
            _ => {}
        }
    });
}

fn find_max_expr_id(program: &Program) -> usize {
    let mut max_id = 0usize;
    let mut bump = |e: &Expr| { if e.id > max_id { max_id = e.id; } };
    for c in &program.consts { crate::ast_visit::walk_expr(&c.value, &mut bump); }
    for sp in &program.specs { crate::ast_visit::walk_expr(&sp.body, &mut bump); }
    for f in &program.functions {
        for r in &f.requires { crate::ast_visit::walk_expr(r, &mut bump); }
        for e in &f.ensures { crate::ast_visit::walk_expr(e, &mut bump); }
        if let Some(d) = &f.decreases { crate::ast_visit::walk_expr(d, &mut bump); }
        crate::ast_visit::walk_block(&f.body, &mut bump);
    }
    max_id
}
