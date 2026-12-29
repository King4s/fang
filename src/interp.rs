use std::collections::HashMap;

use crate::ast::{BinOp, Block, CheckedProgram, Expr, ExprKind, MatchPattern, Stmt, Type, UnOp};
use crate::interp_val::{check_bounds, eval_binary_val};
pub use crate::interp_val::Value;

/// Evaluate all `requires` preconditions of `fn_name` against concrete `Value` arguments.
pub fn eval_requires(
    checked: &CheckedProgram,
    fn_name: &str,
    args: &[Value],
) -> Result<bool, String> {
    let f = checked
        .fn_map
        .get(fn_name)
        .ok_or_else(|| format!("unknown function '{}'", fn_name))?;
    if f.requires.is_empty() {
        return Ok(true);
    }
    let mut interp = Interp {
        checked,
        output: Vec::new(),
        line_buf: String::new(),
        steps: 0,
        max_steps: 200_000,
        pending_return: None,
        pending_break: false,
        pending_continue: false,
        ret_enum: None,
    };
    let mut env = HashMap::new();
    for (p, v) in f.params.iter().zip(args.iter()) {
        env.insert(p.name.clone(), v.clone());
    }
    for req in &f.requires {
        if !interp.eval_expr(req, &mut env)?.as_bool()? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Directly invoke a named Fang function on concrete `Value` arguments (used by `fang witness`).
pub fn eval_call(
    checked: &CheckedProgram,
    fn_name: &str,
    mut args: Vec<Value>,
) -> Result<Value, String> {
    let mut interp = Interp {
        checked,
        output: Vec::new(),
        line_buf: String::new(),
        steps: 0,
        max_steps: 200_000,
        pending_return: None,
        pending_break: false,
        pending_continue: false,
        ret_enum: None,
    };
    let mut env = HashMap::new();
    interp.call_fn(fn_name, &mut args, &[], &mut env)
}

pub fn run_main(checked: &CheckedProgram) -> Result<Vec<String>, String> {
    let mut interp = Interp {
        checked,
        output: Vec::new(),
        line_buf: String::new(),
        steps: 0,
        max_steps: 2_000_000,
        pending_return: None,
        pending_break: false,
        pending_continue: false,
        ret_enum: None,
    };
    let mut env = HashMap::new();
    let _ = interp.call_fn("main", &mut Vec::new(), &[], &mut env)?;
    if !interp.line_buf.is_empty() {
        let rest = std::mem::take(&mut interp.line_buf);
        interp.output.push(rest);
    }
    Ok(interp.output)
}

/// Run every `#[test]` function via the interpreter and return `(name, result)`.
pub fn run_tests(checked: &CheckedProgram) -> Vec<(String, Result<(), String>)> {
    let mut results = Vec::new();
    let names: Vec<String> = checked
        .program
        .functions
        .iter()
        .filter(|f| f.attrs.test)
        .map(|f| f.name.clone())
        .collect();
    for name in names {
        let mut interp = Interp {
            checked,
            output: Vec::new(),
            line_buf: String::new(),
            steps: 0,
            max_steps: 2_000_000,
            pending_return: None,
            pending_break: false,
            pending_continue: false,
            ret_enum: None,
        };
        let mut env = HashMap::new();
        let res = interp.call_fn(&name, &mut Vec::new(), &[], &mut env).map(|_| ());
        results.push((name, res));
    }
    results
}

struct Interp<'a> {
    checked: &'a CheckedProgram,
    output: Vec<String>,
    line_buf: String,
    steps: usize,
    max_steps: usize,
    pending_return: Option<Value>,
    pending_break: bool,
    pending_continue: bool,
    ret_enum: Option<String>,
}

enum Flow {
    Next(Value),
    Return(Value),
    Break,
    Continue,
}

impl<'a> Interp<'a> {
    fn tick(&mut self) -> Result<(), String> {
        self.steps += 1;
        if self.steps > self.max_steps {
            return Err("interpreter step limit exceeded".into());
        }
        Ok(())
    }

    fn call_fn(
        &mut self,
        name: &str,
        args: &mut [Value],
        arg_exprs: &[Expr],
        caller_env: &mut HashMap<String, Value>,
    ) -> Result<Value, String> {
        let f = self
            .checked
            .fn_map
            .get(name)
            .ok_or_else(|| format!("function '{}' not found", name))?
            .clone();
        let mut env = HashMap::new();
        for c in &self.checked.program.consts {
            let v = self.eval_expr(&c.value, &mut env)?;
            env.insert(c.name.clone(), v);
        }
        for (p, v) in f.params.iter().zip(args.iter()) {
            env.insert(p.name.clone(), v.clone());
        }
        let prev_ret = self.pending_return.take();
        let prev_brk = std::mem::replace(&mut self.pending_break, false);
        let prev_cnt = std::mem::replace(&mut self.pending_continue, false);
        let prev_enum = self.ret_enum.take();
        self.ret_enum = match &f.ret_type {
            Type::Enum(en) => Some(en.clone()),
            _ => None,
        };
        let ret = match self.eval_block(&f.body, &mut env)? {
            Flow::Next(v) | Flow::Return(v) => v,
            Flow::Break | Flow::Continue => Value::Unit,
        };
        self.ret_enum = prev_enum;
        self.pending_return = prev_ret;
        self.pending_break = prev_brk;
        self.pending_continue = prev_cnt;
        for (p, aexpr) in f.params.iter().zip(arg_exprs.iter()) {
            if matches!(p.ty, Type::MutSlice(_) | Type::MutRef(_)) {
                let target = match &aexpr.kind { ExprKind::Ref { expr, .. } => &expr.kind, other => other };
                match target {
                    ExprKind::Var(caller_var) => {
                        if let Some(updated) = env.get(&p.name) { caller_env.insert(caller_var.clone(), updated.clone()); }
                    }
                    ExprKind::FieldAccess { base, field } => {
                        if let (ExprKind::Var(root), Some(updated)) = (&base.kind, env.get(&p.name)) {
                            if let Some(Value::Struct(map)) = caller_env.get_mut(root) { map.insert(field.clone(), updated.clone()); }
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(ret)
    }

    fn eval_block(&mut self, block: &Block, env: &mut HashMap<String, Value>) -> Result<Flow, String> {
        let mut shadows: HashMap<String, Option<Value>> = HashMap::new();
        let res = self.eval_block_inner(block, env, &mut shadows);
        for (name, old) in shadows {
            if let Some(v) = old {
                env.insert(name, v);
            } else {
                env.remove(&name);
            }
        }
        res
    }

    fn has_pending_flow(&self) -> bool {
        self.pending_return.is_some() || self.pending_break || self.pending_continue
    }

    fn take_pending_flow(&mut self) -> Option<Flow> {
        if let Some(rv) = self.pending_return.take() {
            return Some(Flow::Return(rv));
        }
        if self.pending_break {
            self.pending_break = false;
            return Some(Flow::Break);
        }
        if self.pending_continue {
            self.pending_continue = false;
            return Some(Flow::Continue);
        }
        None
    }

    fn eval_block_inner(
        &mut self,
        block: &Block,
        env: &mut HashMap<String, Value>,
        shadows: &mut HashMap<String, Option<Value>>,
    ) -> Result<Flow, String> {
        for stmt in &block.stmts {
            self.tick()?;
            match stmt {
                Stmt::Let { name, value, .. } => {
                    let v = self.eval_expr(value, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    shadows
                        .entry(name.clone())
                        .or_insert_with(|| env.get(name).cloned());
                    env.insert(name.clone(), v);
                }
                Stmt::Assign { name, value, .. } => {
                    let v = self.eval_expr(value, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    env.insert(name.clone(), v);
                }
                Stmt::IndexAssign {
                    target,
                    index,
                    value,
                    ..
                } => {
                    let val = self.eval_expr(value, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    let idx_val = self.eval_expr(index, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    let idx = idx_val.as_int()?;
                    let arr = env
                        .get_mut(target)
                        .ok_or_else(|| format!("unbound variable '{}'", target))?;
                    match arr {
                        Value::Array(elems) => {
                            if idx < 0 || (idx as usize) >= elems.len() {
                                return Err(format!(
                                    "index {} out of bounds (len {})",
                                    idx,
                                    elems.len()
                                ));
                            }
                            elems[idx as usize] = val;
                        }
                        other => return Err(format!("cannot index-assign {:?}", other)),
                    }
                }
                Stmt::FieldAssign { target, field, value, .. } => {
                    let val = self.eval_expr(value, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    let st = env.get_mut(target).ok_or_else(|| format!("unbound variable '{}'", target))?;
                    match st {
                        Value::Struct(map) => { map.insert(field.clone(), val); }
                        other => return Err(format!("cannot field-assign {:?}", other)),
                    }
                }
                Stmt::DerefAssign { target, value, .. } => {
                    let val = self.eval_expr(value, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    env.insert(target.clone(), val);
                }
                Stmt::For {
                    var,
                    start,
                    end,
                    body,
                    ..
                } => {
                    let sv = self.eval_expr(start, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    let s = sv.as_int()?;
                    let ev = self.eval_expr(end, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    let e = ev.as_int()?;
                    let prev = env.get(var).cloned();
                    let mut i = s;
                    while i < e {
                        self.tick()?;
                        env.insert(var.clone(), Value::Int(i));
                        match self.eval_block(body, env)? {
                            Flow::Return(v) => return Ok(Flow::Return(v)),
                            Flow::Break => break,
                            Flow::Continue | Flow::Next(_) => {}
                        }
                        i += 1;
                    }
                    if let Some(old) = prev {
                        env.insert(var.clone(), old);
                    } else {
                        env.remove(var);
                    }
                }
                Stmt::While { cond, body, .. } => {
                    loop {
                        let cv = self.eval_expr(cond, env)?;
                        if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                        if !cv.as_bool()? { break; }
                        self.tick()?;
                        match self.eval_block(body, env)? {
                            Flow::Return(v) => return Ok(Flow::Return(v)),
                            Flow::Break => break,
                            Flow::Continue | Flow::Next(_) => {}
                        }
                    }
                }
                Stmt::Break(_) => return Ok(Flow::Break),
                Stmt::Continue(_) => return Ok(Flow::Continue),
                Stmt::Assert { expr, .. } => {
                    let cv = self.eval_expr(expr, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    if !cv.as_bool()? {
                        return Err("runtime assertion failed".into());
                    }
                }
                Stmt::Assume { .. } => {}
                Stmt::Return { value, .. } => {
                    let v = match value {
                        Some(e) => {
                            let val = self.eval_expr(e, env)?;
                            if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                            val
                        }
                        None => Value::Unit,
                    };
                    return Ok(Flow::Return(v));
                }
                Stmt::Print { expr, newline, .. } => {
                    let v = self.eval_expr(expr, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                    self.line_buf.push_str(&v.display());
                    if *newline {
                        let line = std::mem::take(&mut self.line_buf);
                        self.output.push(line);
                    }
                }
                Stmt::Expr(e) => {
                    let _ = self.eval_expr(e, env)?;
                    if let Some(fl) = self.take_pending_flow() { return Ok(fl); }
                }
            }
        }
        if let Some(tail) = &block.tail {
            let v = self.eval_expr(tail, env)?;
            if let Some(fl) = self.take_pending_flow() { Ok(fl) } else { Ok(Flow::Next(v)) }
        } else {
            Ok(Flow::Next(Value::Unit))
        }
    }

    fn eval_expr(&mut self, expr: &Expr, env: &mut HashMap<String, Value>) -> Result<Value, String> {
        self.tick()?;
        let ty = self.checked.expr_type(expr);
        match &expr.kind {
            ExprKind::IntLit(n) => Ok(Value::Int(*n)),
            ExprKind::FloatLit(s) => Ok(Value::Float(s.parse::<f64>().unwrap_or(0.0))),
            ExprKind::BoolLit(b) => Ok(Value::Bool(*b)),
            ExprKind::StrLit(s) => Ok(Value::Str(s.clone())),
            ExprKind::ByteStr(bytes) => Ok(Value::Array(
                bytes.iter().map(|&b| Value::Int(b as i128)).collect(),
            )),
            ExprKind::Ref { expr: inner, .. } | ExprKind::Deref(inner) => self.eval_expr(inner, env),
            ExprKind::Var(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unbound variable '{}'", name)),
            ExprKind::Result => Err("'result' evaluated at runtime".into()),
            ExprKind::Unary(op, inner) => {
                let v = self.eval_expr(inner, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                match op {
                    UnOp::Neg => {
                        if let Value::Float(f) = v {
                            return Ok(Value::Float(-f));
                        }
                        let r = v.as_int()?.checked_neg().ok_or("integer overflow")?;
                        check_bounds(r, ty)?;
                        Ok(Value::Int(r))
                    }
                    UnOp::Not => Ok(Value::Bool(!v.as_bool()?)),
                }
            }
            ExprKind::Binary(op, lhs, rhs) => {
                let lv = self.eval_expr(lhs, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                if matches!(op, BinOp::And) && !lv.as_bool()? {
                    return Ok(Value::Bool(false));
                }
                if matches!(op, BinOp::Or) && lv.as_bool()? {
                    return Ok(Value::Bool(true));
                }
                if matches!(op, BinOp::Implies) && !lv.as_bool()? {
                    return Ok(Value::Bool(true));
                }
                let rv = self.eval_expr(rhs, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                eval_binary_val(op, lv, rv, ty)
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cv = self.eval_expr(cond, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                if cv.as_bool()? {
                    match self.eval_block(then_branch, env)? {
                        Flow::Next(v) => Ok(v),
                        Flow::Return(v) => {
                            self.pending_return = Some(v.clone());
                            Ok(v)
                        }
                        Flow::Break => {
                            self.pending_break = true;
                            Ok(Value::Unit)
                        }
                        Flow::Continue => {
                            self.pending_continue = true;
                            Ok(Value::Unit)
                        }
                    }
                } else if let Some(eb) = else_branch {
                    match self.eval_block(eb, env)? {
                        Flow::Next(v) => Ok(v),
                        Flow::Return(v) => {
                            self.pending_return = Some(v.clone());
                            Ok(v)
                        }
                        Flow::Break => {
                            self.pending_break = true;
                            Ok(Value::Unit)
                        }
                        Flow::Continue => {
                            self.pending_continue = true;
                            Ok(Value::Unit)
                        }
                    }
                } else {
                    Ok(Value::Unit)
                }
            }
            ExprKind::Call { callee, args } => {
                match callee.as_str() {
                    "read_i64" => return Ok(Value::Int(0)),
                    "read_line" => return Ok(Value::Str(String::new())),
                    "vec_new" => return Ok(Value::Array(Vec::new())),
                    "sqrt_f64" => {
                        let xv = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        let x = xv.as_float()?;
                        if x < 0.0 {
                            return Err("sqrt_f64 of negative number".into());
                        }
                        return Ok(Value::Float(x.sqrt()));
                    }
                    "str_from" => {
                        let v = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        return Ok(Value::Str(v.as_str()?));
                    }
                    "str_concat" => {
                        let av = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        let bv = self.eval_expr(&args[1], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        return Ok(Value::Str(format!("{}{}", av.as_str()?, bv.as_str()?)));
                    }
                    "str_len" => {
                        let av = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        return Ok(Value::Int(av.as_str()?.len() as i128));
                    }
                    "fs_read" => {
                        let pv = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        return Ok(Value::Str(std::fs::read_to_string(pv.as_str()?).unwrap_or_default()));
                    }
                    "fs_write" => {
                        let pv = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        let dv = self.eval_expr(&args[1], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        return Ok(Value::Bool(std::fs::write(pv.as_str()?, dv.as_str()?).is_ok()));
                    }
                    "test_assert" => {
                        let cv = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        if !cv.as_bool()? {
                            return Err("runtime assert! failed".into());
                        }
                        return Ok(Value::Unit);
                    }
                    "assert_eq" => {
                        let lv = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        let rv = self.eval_expr(&args[1], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        if lv != rv {
                            return Err(format!("assert_eq! failed: left={} != right={}", lv.display(), rv.display()));
                        }
                        return Ok(Value::Unit);
                    }
                    _ => {}
                }
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    let v = self.eval_expr(a, env)?;
                    if self.has_pending_flow() { return Ok(Value::Unit); }
                    vals.push(v);
                }
                self.call_fn(callee, &mut vals, args, env)
            }
            ExprKind::MethodCall { receiver, method, args } => {
                match method.as_str() {
                    "push" => {
                        let val = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        if let ExprKind::Var(name) = &receiver.kind {
                            if let Some(Value::Array(elems)) = env.get_mut(name) {
                                elems.push(val);
                            }
                        }
                        Ok(Value::Unit)
                    }
                    "pop" => {
                        if let ExprKind::Var(name) = &receiver.kind {
                            if let Some(Value::Array(elems)) = env.get_mut(name) {
                                return elems.pop().ok_or_else(|| "pop() on empty Vec".into());
                            }
                        }
                        Err("pop() requires Vec variable".into())
                    }
                    "concat" => {
                        let av = self.eval_expr(receiver, env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        let bv = self.eval_expr(&args[0], env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        Ok(Value::Str(format!("{}{}", av.as_str()?, bv.as_str()?)))
                    }
                    _ => Err(format!("unknown method '{}'", method)),
                }
            }
            ExprKind::Try(inner) => {
                let v = self.eval_expr(inner, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                match v {
                    Value::Enum {
                        variant,
                        payload: Some(p),
                        ..
                    } if variant == "Ok" || variant == "Some" => Ok(*p),
                    Value::Enum {
                        enum_name,
                        variant,
                        payload,
                    } => {
                        let out_enum = self.ret_enum.clone().unwrap_or(enum_name);
                        self.pending_return = Some(Value::Enum {
                            enum_name: out_enum,
                            variant,
                            payload,
                        });
                        Ok(Value::Unit)
                    }
                    other => {
                        self.pending_return = Some(other);
                        Ok(Value::Unit)
                    }
                }
            }
            ExprKind::EnumLit {
                enum_name,
                variant,
                payload,
                ..
            } => {
                let pv = match payload {
                    Some(e) => {
                        let v = self.eval_expr(e, env)?;
                        if self.has_pending_flow() { return Ok(Value::Unit); }
                        Some(Box::new(v))
                    }
                    None => None,
                };
                Ok(Value::Enum {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    payload: pv,
                })
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = self.eval_expr(scrutinee, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                let (en, var, pl) = match sv {
                    Value::Enum {
                        enum_name,
                        variant,
                        payload,
                    } => (enum_name, variant, payload),
                    other => return Err(format!("match requires enum, got {:?}", other)),
                };
                for arm in arms {
                    match &arm.pattern {
                        MatchPattern::Wildcard => {
                            return self.eval_expr(&arm.body, env);
                        }
                        MatchPattern::Variant {
                            enum_name,
                            variant,
                            binding,
                        } if enum_name == &en && variant == &var => {
                            let prev = binding.as_ref().and_then(|b| env.get(b).cloned());
                            if let (Some(b), Some(pv)) = (binding, pl) {
                                env.insert(b.clone(), *pv);
                            }
                            let out = self.eval_expr(&arm.body, env);
                            if let Some(b) = binding {
                                if let Some(old) = prev {
                                    env.insert(b.clone(), old);
                                } else {
                                    env.remove(b);
                                }
                            }
                            return out;
                        }
                        _ => {}
                    }
                }
                Err(format!("non-exhaustive match on {}::{}", en, var))
            }
            ExprKind::Forall { .. } | ExprKind::Exists { .. } | ExprKind::Old(_) => Ok(Value::Bool(true)),
            ExprKind::Index { base, index } => {
                let bv = self.eval_expr(base, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                let idx_val = self.eval_expr(index, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                let idx = idx_val.as_int()?;
                match bv {
                    Value::Array(elems) => {
                        if idx < 0 || (idx as usize) >= elems.len() {
                            return Err(format!("index {} out of bounds (len {})", idx, elems.len()));
                        }
                        Ok(elems[idx as usize].clone())
                    }
                    other => Err(format!("cannot index {:?}", other)),
                }
            }
            ExprKind::Len(base) => {
                let bv = self.eval_expr(base, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                match bv {
                    Value::Array(elems) => Ok(Value::Int(elems.len() as i128)),
                    other => Err(format!(".len() on {:?}", other)),
                }
            }
            ExprKind::ArrayLit(elems) => {
                let mut vals = Vec::with_capacity(elems.len());
                for e in elems {
                    let v = self.eval_expr(e, env)?;
                    if self.has_pending_flow() { return Ok(Value::Unit); }
                    vals.push(v);
                }
                Ok(Value::Array(vals))
            }
            ExprKind::StructLit { fields, .. } => {
                let mut map = HashMap::new();
                for (k, e) in fields {
                    let v = self.eval_expr(e, env)?;
                    if self.has_pending_flow() { return Ok(Value::Unit); }
                    map.insert(k.clone(), v);
                }
                Ok(Value::Struct(map))
            }
            ExprKind::FieldAccess { base, field } => {
                let bv = self.eval_expr(base, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                match bv {
                    Value::Struct(map) => map
                        .get(field)
                        .cloned()
                        .ok_or_else(|| format!("missing field '{}'", field)),
                    other => Err(format!("field access on {:?}", other)),
                }
            }
            ExprKind::Cast { expr: inner, ty: target } => {
                let v = self.eval_expr(inner, env)?;
                if self.has_pending_flow() { return Ok(Value::Unit); }
                if *target == Type::F64 {
                    Ok(Value::Float(v.as_float()?))
                } else {
                    let n = match v {
                        Value::Float(f) => {
                            if !f.is_finite() {
                                return Err(format!("cannot cast non-finite f64 ({}) to {}", f, target));
                            }
                            let tr = f.trunc();
                            if let Some((min, max)) = target.int_bounds() {
                                let hi_ok = if (max as f64) as i128 == max {
                                    tr <= max as f64
                                } else {
                                    tr < max as f64
                                };
                                if tr < min as f64 || !hi_ok {
                                    return Err(format!("float {} overflows {}", f, target));
                                }
                            }
                            tr as i128
                        }
                        _ => v.as_int()?,
                    };
                    check_bounds(n, target)?;
                    Ok(Value::Int(n))
                }
            }
        }
    }
}
