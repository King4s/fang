use std::collections::HashMap;

use crate::ast::{BinOp, Block, Expr, ExprKind, Stmt, StructDef, Type, UnOp};
use crate::backend_wasm::{
    is_ffi_flat_struct, push_sleb32, push_sleb64, push_uleb32, struct_mem_layout, wasm_valtype,
    Compiler, LocalBinding,
};
pub(crate) struct FnCompiler<'a, 'b> {
    pub(crate) c: &'a mut Compiler<'b>,
    pub(crate) code: Vec<u8>,
    pub(crate) extra_locals: Vec<u8>,
    pub(crate) next_local: u32,
    pub(crate) env: HashMap<String, LocalBinding>,
    pub(crate) depth: usize,
    pub(crate) loop_stack: Vec<(usize, usize)>, // (break_depth, cont_depth)
    pub(crate) ret_type: Type,
}

impl<'a, 'b> FnCompiler<'a, 'b> {
    pub(crate) fn alloc_param(&mut self) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        idx
    }

    fn alloc_local(&mut self, vt: u8) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        self.extra_locals.push(vt);
        idx
    }

    pub(crate) fn emit_block(&mut self, block: &Block, want_value: bool) -> Result<(), String> {
        let saved_env = self.env.clone();
        let res = self.emit_block_inner(block, want_value);
        self.env = saved_env;
        res
    }

    fn emit_block_inner(&mut self, block: &Block, want_value: bool) -> Result<(), String> {
        for stmt in &block.stmts {
            self.emit_stmt(stmt)?;
        }
        if let Some(tail) = &block.tail {
            if is_ffi_flat_struct(self.c.checked, &self.ret_type).is_some() && !want_value {
                if let ExprKind::StructLit { name, fields } = &tail.kind {
                    if let Some(def) = self.c.checked.struct_map.get(name).cloned() {
                        self.emit_store_struct_ret(&def, fields)?;
                        return Ok(());
                    }
                }
            }
            self.emit_expr(tail)?;
            if !want_value && *self.c.checked.expr_type(tail) != Type::Unit {
                self.code.push(0x1A); // drop
            }
        }
        Ok(())
    }

    fn emit_store_struct_ret(&mut self, def: &StructDef, fields: &[(String, Expr)]) -> Result<(), String> {
        let (layout, _) = struct_mem_layout(def);
        for (fname, fty, off) in layout {
            let val_expr = fields
                .iter()
                .find(|(k, _)| k == &fname)
                .map(|(_, e)| e)
                .ok_or_else(|| format!("missing field '{}' in struct return", fname))?;
            self.code.push(0x41);
            push_sleb32(&mut self.code, off as i32);
            self.emit_expr(val_expr)?;
            emit_store_scalar(&mut self.code, &fty);
        }
        Ok(())
    }

    fn emit_stmt(&mut self, stmt: &Stmt) -> Result<(), String> {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let vty = ty.clone().unwrap_or_else(|| self.c.checked.expr_type(value).clone());
                if vty.is_byte_slice() || matches!(&vty, Type::Array(t, _) if **t == Type::U8) {
                    let (ptr, len) = self.emit_byte_seq_alloc(value)?;
                    self.env.insert(name.clone(), LocalBinding::Slice { ptr, len });
                } else if let Some(def) = is_ffi_flat_struct(self.c.checked, &vty).cloned() {
                    let mut map = HashMap::new();
                    match &value.kind {
                        ExprKind::StructLit { fields, .. } => {
                            for fld in &def.fields {
                                let vt = wasm_valtype(&fld.ty).ok_or("unsupported struct field")?;
                                let l = self.alloc_local(vt);
                                let fe = fields.iter().find(|(k, _)| k == &fld.name).map(|(_, e)| e).ok_or("missing field")?;
                                self.emit_expr(fe)?;
                                self.local_set(l);
                                map.insert(fld.name.clone(), (l, fld.ty.clone()));
                            }
                        }
                        ExprKind::Var(src) => {
                            let src_b = self.env.get(src).cloned().ok_or("unbound struct")?;
                            if let LocalBinding::Struct(sf) = src_b {
                                for fld in &def.fields {
                                    let (sl, sty) = &sf[&fld.name];
                                    let vt = wasm_valtype(sty).ok_or("unsupported struct field")?;
                                    let l = self.alloc_local(vt);
                                    self.local_get(*sl);
                                    self.local_set(l);
                                    map.insert(fld.name.clone(), (l, sty.clone()));
                                }
                            }
                        }
                        ExprKind::Call { callee, args } => {
                            self.emit_call_raw(callee, args)?;
                            let (layout, _) = struct_mem_layout(&def);
                            for (fname, fty, off) in layout {
                                let vt = wasm_valtype(&fty).ok_or("unsupported field")?;
                                let l = self.alloc_local(vt);
                                self.code.push(0x41);
                                push_sleb32(&mut self.code, off as i32);
                                emit_load_scalar(&mut self.code, &fty);
                                self.local_set(l);
                                map.insert(fname, (l, fty));
                            }
                        }
                        _ => return Err("unsupported struct let initializer in direct WASM".into()),
                    }
                    self.env.insert(name.clone(), LocalBinding::Struct(map));
                } else {
                    let vt = wasm_valtype(&vty).ok_or_else(|| format!("unsupported let type '{}'", vty))?;
                    let l = self.alloc_local(vt);
                    self.emit_expr(value)?;
                    self.local_set(l);
                    self.env.insert(name.clone(), LocalBinding::Scalar(l));
                }
            }
            Stmt::Assign { name, value, .. } => {
                let b = self.env.get(name).cloned().ok_or_else(|| format!("unbound '{}'", name))?;
                if let LocalBinding::Scalar(l) = b {
                    self.emit_expr(value)?;
                    self.local_set(l);
                } else {
                    return Err("unsupported non-scalar assignment in direct WASM".into());
                }
            }
            Stmt::FieldAssign { target, field, value, .. } => {
                let b = self.env.get(target).cloned().ok_or_else(|| format!("unbound '{}'", target))?;
                if let LocalBinding::Struct(map) = b {
                    let (l, _) = map.get(field).ok_or("missing field")?;
                    self.emit_expr(value)?;
                    self.local_set(*l);
                } else {
                    return Err("field assign on non-struct".into());
                }
            }
            Stmt::While { cond, body, .. } => {
                self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]); // block; loop
                let break_d = self.depth;
                let cont_d = self.depth + 1;
                self.depth += 2;
                self.loop_stack.push((break_d, cont_d));
                self.emit_expr(cond)?;
                self.code.extend_from_slice(&[0x45, 0x0D, 0x01]); // i32.eqz; br_if 1 (break)
                self.emit_block(body, false)?;
                self.code.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]); // br 0 (loop); end; end
                self.loop_stack.pop();
                self.depth -= 2;
            }
            Stmt::For { var, start, end, body, .. } => {
                let lty = self.c.checked.expr_type(start).clone();
                let vt = wasm_valtype(&lty).unwrap_or(0x7F);
                let i_loc = self.alloc_local(vt);
                let end_loc = self.alloc_local(vt);
                self.emit_expr(start)?;
                self.local_set(i_loc);
                self.emit_expr(end)?;
                self.local_set(end_loc);
                let prev = self.env.insert(var.clone(), LocalBinding::Scalar(i_loc));
                self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]); // block break; loop
                self.local_get(i_loc);
                self.local_get(end_loc);
                self.code.push(if vt == 0x7E {
                    if lty.is_unsigned() { 0x5A } else { 0x59 } // ge_u / ge_s
                } else if lty.is_unsigned() { 0x4F } else { 0x4E });
                self.code.extend_from_slice(&[0x0D, 0x01]); // br_if break
                self.code.extend_from_slice(&[0x02, 0x40]); // block $cont
                let break_d = self.depth;
                let cont_d = self.depth + 2;
                self.depth += 3;
                self.loop_stack.push((break_d, cont_d));
                self.emit_block(body, false)?;
                self.loop_stack.pop();
                self.depth -= 3;
                self.code.push(0x0B); // end $cont
                self.local_get(i_loc);
                if vt == 0x7E {
                    self.code.extend_from_slice(&[0x42, 0x01, 0x7C]);
                } else {
                    self.code.extend_from_slice(&[0x41, 0x01, 0x6A]);
                }
                self.local_set(i_loc);
                self.code.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]); // br loop; end; end
                if let Some(p) = prev {
                    self.env.insert(var.clone(), p);
                } else {
                    self.env.remove(var);
                }
            }
            Stmt::Break(_) => {
                let (bd, _) = *self.loop_stack.last().ok_or("break outside loop")?;
                let rel = (self.depth - bd - 1) as u32;
                self.code.push(0x0C);
                push_uleb32(&mut self.code, rel);
            }
            Stmt::Continue(_) => {
                let (_, cd) = *self.loop_stack.last().ok_or("continue outside loop")?;
                let rel = (self.depth - cd - 1) as u32;
                self.code.push(0x0C);
                push_uleb32(&mut self.code, rel);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    if let Some(def) = is_ffi_flat_struct(self.c.checked, &self.ret_type).cloned() {
                        if let ExprKind::StructLit { fields, .. } = &v.kind {
                            self.emit_store_struct_ret(&def, fields)?;
                        } else if let ExprKind::Var(vn) = &v.kind {
                            if let Some(LocalBinding::Struct(map)) = self.env.get(vn).cloned() {
                                let (layout, _) = struct_mem_layout(&def);
                                for (fname, fty, off) in layout {
                                    self.code.push(0x41);
                                    push_sleb32(&mut self.code, off as i32);
                                    self.local_get(map[&fname].0);
                                    emit_store_scalar(&mut self.code, &fty);
                                }
                            }
                        } else {
                            return Err("unsupported struct return expression in direct WASM".into());
                        }
                    } else {
                        self.emit_expr(v)?;
                    }
                }
                self.code.push(0x0F);
            }
            Stmt::Assert { .. } | Stmt::Assume { .. } | Stmt::Print { .. } => {}
            Stmt::Expr(e) => {
                self.emit_expr(e)?;
                if *self.c.checked.expr_type(e) != Type::Unit {
                    self.code.push(0x1A);
                }
            }
            Stmt::IndexAssign { .. } => {
                return Err("mutable slice index assignment not yet supported in direct WASM".into());
            }
            Stmt::DerefAssign { .. } => {
                return Err("&mut T deref assignment is not supported by direct WASM backend yet".into());
            }
        }
        Ok(())
    }

    fn emit_byte_seq_alloc(&mut self, value: &Expr) -> Result<(u32, u32), String> {
        match &value.kind {
            ExprKind::Var(v) => {
                if let Some(LocalBinding::Slice { ptr, len }) = self.env.get(v).cloned() {
                    return Ok((ptr, len));
                }
                if let Some(&(addr, n)) = self.c.const_bytes.get(v) {
                    let pl = self.alloc_local(0x7F);
                    let ll = self.alloc_local(0x7F);
                    self.code.push(0x41);
                    push_sleb32(&mut self.code, addr as i32);
                    self.local_set(pl);
                    self.code.push(0x41);
                    push_sleb32(&mut self.code, n as i32);
                    self.local_set(ll);
                    return Ok((pl, ll));
                }
                Err(format!("unbound byte sequence '{}'", v))
            }
            ExprKind::Ref { expr, .. } => self.emit_byte_seq_alloc(expr),
            ExprKind::ByteStr(bytes) => {
                let addr = self.c.intern_bytes(bytes);
                let pl = self.alloc_local(0x7F);
                let ll = self.alloc_local(0x7F);
                self.code.push(0x41);
                push_sleb32(&mut self.code, addr as i32);
                self.local_set(pl);
                self.code.push(0x41);
                push_sleb32(&mut self.code, bytes.len() as i32);
                self.local_set(ll);
                Ok((pl, ll))
            }
            ExprKind::ArrayLit(items) => {
                let mut bytes = Vec::with_capacity(items.len());
                for it in items {
                    if let ExprKind::IntLit(v) = it.kind {
                        bytes.push(v as u8);
                    } else {
                        return Err("non-constant byte array literal in direct WASM".into());
                    }
                }
                let addr = self.c.intern_bytes(&bytes);
                let pl = self.alloc_local(0x7F);
                let ll = self.alloc_local(0x7F);
                self.code.push(0x41);
                push_sleb32(&mut self.code, addr as i32);
                self.local_set(pl);
                self.code.push(0x41);
                push_sleb32(&mut self.code, bytes.len() as i32);
                self.local_set(ll);
                Ok((pl, ll))
            }
            _ => Err("unsupported byte sequence initializer in direct WASM".into()),
        }
    }

    fn emit_call_raw(&mut self, callee: &str, args: &[Expr]) -> Result<(), String> {
        let sig_idx = self
            .c
            .fns
            .get(callee)
            .ok_or_else(|| format!("unknown function '{}' in direct WASM", callee))?
            .wasm_idx;
        for a in args {
            let aty = self.c.checked.expr_type(a).clone();
            if aty.is_byte_slice() || matches!(&aty, Type::Array(t, _) if **t == Type::U8) {
                let (p, l) = self.emit_byte_seq_alloc(a)?;
                self.local_get(p);
                self.local_get(l);
            } else if let Some(def) = is_ffi_flat_struct(self.c.checked, &aty).cloned() {
                match &a.kind {
                    ExprKind::Var(vn) => {
                        if let Some(LocalBinding::Struct(map)) = self.env.get(vn).cloned() {
                            for fld in &def.fields {
                                self.local_get(map[&fld.name].0);
                            }
                        }
                    }
                    ExprKind::StructLit { fields, .. } => {
                        for fld in &def.fields {
                            let fe = fields.iter().find(|(k, _)| k == &fld.name).map(|(_, e)| e).ok_or("missing field")?;
                            self.emit_expr(fe)?;
                        }
                    }
                    _ => return Err("unsupported struct arg in direct WASM".into()),
                }
            } else {
                self.emit_expr(a)?;
            }
        }
        self.code.push(0x10);
        push_uleb32(&mut self.code, sig_idx);
        Ok(())
    }

    fn emit_expr(&mut self, expr: &Expr) -> Result<(), String> {
        let ty = self.c.checked.expr_type(expr).clone();
        match &expr.kind {
            ExprKind::IntLit(n) => {
                if matches!(ty, Type::I64 | Type::U64) {
                    self.code.push(0x42);
                    push_sleb64(&mut self.code, *n as i64);
                } else {
                    self.code.push(0x41);
                    push_sleb32(&mut self.code, *n as i32);
                }
            }
            ExprKind::BoolLit(b) => {
                self.code.push(0x41);
                push_sleb32(&mut self.code, if *b { 1 } else { 0 });
            }
            ExprKind::FloatLit(s) => {
                let v: f64 = s.parse().unwrap_or(0.0);
                self.code.push(0x44);
                self.code.extend_from_slice(&v.to_le_bytes());
            }
            ExprKind::Var(name) => {
                if let Some(LocalBinding::Scalar(l)) = self.env.get(name) {
                    self.local_get(*l);
                } else if let Some(&(val, ref cty)) = self.c.const_scalars.get(name) {
                    if matches!(cty, Type::I64 | Type::U64) {
                        self.code.push(0x42);
                        push_sleb64(&mut self.code, val as i64);
                    } else {
                        self.code.push(0x41);
                        push_sleb32(&mut self.code, val as i32);
                    }
                } else {
                    return Err(format!("cannot load non-scalar var '{}' in direct WASM", name));
                }
            }
            ExprKind::FieldAccess { base, field } => {
                if let ExprKind::Var(vn) = &base.kind {
                    if let Some(LocalBinding::Struct(map)) = self.env.get(vn) {
                        let (l, _) = map.get(field).ok_or("missing field")?;
                        self.local_get(*l);
                        return Ok(());
                    }
                }
                return Err("unsupported field access in direct WASM".into());
            }
            ExprKind::Len(base) => {
                if let ExprKind::Var(vn) = &base.kind {
                    if let Some(LocalBinding::Slice { len, .. }) = self.env.get(vn) {
                        self.local_get(*len);
                        return Ok(());
                    }
                    if let Some(&(_, n)) = self.c.const_bytes.get(vn) {
                        self.code.push(0x41);
                        push_sleb32(&mut self.code, n as i32);
                        return Ok(());
                    }
                }
                return Err("unsupported .len() in direct WASM".into());
            }
            ExprKind::Index { base, index } => {
                if let ExprKind::Var(vn) = &base.kind {
                    if let Some(LocalBinding::Slice { ptr, .. }) = self.env.get(vn).cloned() {
                        self.local_get(ptr);
                        self.emit_expr(index)?;
                        self.code.push(0x6A); // add
                        self.code.extend_from_slice(&[0x2D, 0x00, 0x00]); // i32.load8_u
                        return Ok(());
                    }
                    if let Some(&(addr, _)) = self.c.const_bytes.get(vn) {
                        self.code.push(0x41);
                        push_sleb32(&mut self.code, addr as i32);
                        self.emit_expr(index)?;
                        self.code.push(0x6A);
                        self.code.extend_from_slice(&[0x2D, 0x00, 0x00]);
                        return Ok(());
                    }
                }
                return Err("unsupported indexing in direct WASM".into());
            }
            ExprKind::Unary(op, inner) => {
                let ity = self.c.checked.expr_type(inner).clone();
                match op {
                    UnOp::Neg => {
                        if ity == Type::F64 {
                            self.emit_expr(inner)?;
                            self.code.push(0x9A);
                        } else if matches!(ity, Type::I64 | Type::U64) {
                            self.code.extend_from_slice(&[0x42, 0x00]);
                            self.emit_expr(inner)?;
                            self.code.push(0x7D);
                        } else {
                            self.code.extend_from_slice(&[0x41, 0x00]);
                            self.emit_expr(inner)?;
                            self.code.push(0x6B);
                        }
                    }
                    UnOp::Not => {
                        self.emit_expr(inner)?;
                        self.code.push(0x45); // i32.eqz
                    }
                }
            }
            ExprKind::Binary(op, lhs, rhs) => {
                self.emit_binary(*op, lhs, rhs)?;
            }
            ExprKind::If { cond, then_branch, else_branch } => {
                let want = ty != Type::Unit;
                let bt = if want { wasm_valtype(&ty).unwrap_or(0x40) } else { 0x40 };
                self.emit_expr(cond)?;
                self.code.extend_from_slice(&[0x04, bt]);
                self.depth += 1;
                self.emit_block(then_branch, want)?;
                if let Some(eb) = else_branch {
                    self.code.push(0x05);
                    self.emit_block(eb, want)?;
                }
                self.depth -= 1;
                self.code.push(0x0B);
            }
            ExprKind::Call { callee, args } => {
                if callee == "sqrt_f64" && args.len() == 1 {
                    self.emit_expr(&args[0])?;
                    self.code.push(0x9F); // f64.sqrt
                    return Ok(());
                }
                if callee == "test_assert" || callee == "assert_eq" {
                    return Ok(());
                }
                self.emit_call_raw(callee, args)?;
            }
            ExprKind::Cast { expr: inner, ty: target } => {
                let src = self.c.checked.expr_type(inner).clone();
                self.emit_expr(inner)?;
                emit_cast(&mut self.code, &src, target)?;
            }
            ExprKind::Ref { expr: inner, .. } => self.emit_expr(inner)?,
            _ => return Err(format!("unsupported expression in direct WASM: {:?}", expr.kind)),
        }
        Ok(())
    }

    fn emit_binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> Result<(), String> {
        if matches!(op, BinOp::And) {
            self.emit_expr(lhs)?;
            self.code.extend_from_slice(&[0x04, 0x7F]);
            self.depth += 1;
            self.emit_expr(rhs)?;
            self.code.extend_from_slice(&[0x05, 0x41, 0x00, 0x0B]);
            self.depth -= 1;
            return Ok(());
        }
        if matches!(op, BinOp::Or) {
            self.emit_expr(lhs)?;
            self.code.extend_from_slice(&[0x04, 0x7F, 0x41, 0x01, 0x05]);
            self.depth += 1;
            self.emit_expr(rhs)?;
            self.code.push(0x0B);
            self.depth -= 1;
            return Ok(());
        }
        let lty = self.c.checked.expr_type(lhs).clone();
        let rty = self.c.checked.expr_type(rhs).clone();
        let is_64 = matches!(lty, Type::I64 | Type::U64);
        let is_f64 = lty == Type::F64;
        let is_u = lty.is_unsigned();
        if is_f64 && op == BinOp::Mod {
            return Err(
                "f64 '%' requires exact IEEE-754 fmod (falling back to wasm32/native backend)"
                    .into(),
            );
        }
        self.emit_expr(lhs)?;
        self.emit_expr(rhs)?;
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let r_is_64 = matches!(rty, Type::I64 | Type::U64);
            if is_64 && !r_is_64 {
                self.code.push(0xAD); // i64.extend_i32_u
            } else if !is_64 && r_is_64 {
                self.code.push(0xA7); // i32.wrap_i64
            }
        }
        let opcode = if is_f64 {
            match op {
                BinOp::Add => 0xA0, BinOp::Sub => 0xA1, BinOp::Mul => 0xA2, BinOp::Div => 0xA3,
                BinOp::Eq => 0x61, BinOp::Ne => 0x62, BinOp::Lt => 0x63, BinOp::Gt => 0x64,
                BinOp::Le => 0x65, BinOp::Ge => 0x66,
                _ => return Err(format!("unsupported f64 op '{}'", op)),
            }
        } else if is_64 {
            match op {
                BinOp::Add => 0x7C, BinOp::Sub => 0x7D, BinOp::Mul => 0x7E,
                BinOp::Div => if is_u { 0x80 } else { 0x7F },
                BinOp::Mod => if is_u { 0x82 } else { 0x81 },
                BinOp::BitAnd => 0x83, BinOp::BitOr => 0x84, BinOp::BitXor => 0x85,
                BinOp::Shl => 0x86, BinOp::Shr => if is_u { 0x88 } else { 0x87 },
                BinOp::Eq => 0x51, BinOp::Ne => 0x52,
                BinOp::Lt => if is_u { 0x54 } else { 0x53 },
                BinOp::Gt => if is_u { 0x56 } else { 0x55 },
                BinOp::Le => if is_u { 0x58 } else { 0x57 },
                BinOp::Ge => if is_u { 0x5A } else { 0x59 },
                _ => return Err(format!("unsupported i64 op '{}'", op)),
            }
        } else {
            match op {
                BinOp::Add => 0x6A, BinOp::Sub => 0x6B, BinOp::Mul => 0x6C,
                BinOp::Div => if is_u { 0x6E } else { 0x6D },
                BinOp::Mod => if is_u { 0x70 } else { 0x6F },
                BinOp::BitAnd => 0x71, BinOp::BitOr => 0x72, BinOp::BitXor => 0x73,
                BinOp::Shl => 0x74, BinOp::Shr => if is_u { 0x76 } else { 0x75 },
                BinOp::Eq => 0x46, BinOp::Ne => 0x47,
                BinOp::Lt => if is_u { 0x49 } else { 0x48 },
                BinOp::Gt => if is_u { 0x4B } else { 0x4A },
                BinOp::Le => if is_u { 0x4D } else { 0x4C },
                BinOp::Ge => if is_u { 0x4F } else { 0x4E },
                _ => return Err(format!("unsupported i32 op '{}'", op)),
            }
        };
        self.code.push(opcode);
        if op == BinOp::Shl {
            match lty {
                Type::U8 => {
                    self.code.push(0x41);
                    push_sleb32(&mut self.code, 0xFF);
                    self.code.push(0x71); // i32.and
                }
                Type::U16 => {
                    self.code.push(0x41);
                    push_sleb32(&mut self.code, 0xFFFF);
                    self.code.push(0x71); // i32.and
                }
                Type::I16 => {
                    self.code.extend_from_slice(&[0x41, 0x10, 0x74, 0x41, 0x10, 0x75]);
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn local_get(&mut self, idx: u32) {
        self.code.push(0x20);
        push_uleb32(&mut self.code, idx);
    }

    fn local_set(&mut self, idx: u32) {
        self.code.push(0x21);
        push_uleb32(&mut self.code, idx);
    }
}

fn emit_store_scalar(code: &mut Vec<u8>, ty: &Type) {
    match ty {
        Type::I64 | Type::U64 => code.extend_from_slice(&[0x37, 0x03, 0x00]),
        Type::F64 => code.extend_from_slice(&[0x39, 0x03, 0x00]),
        _ => code.extend_from_slice(&[0x36, 0x02, 0x00]),
    }
}

fn emit_load_scalar(code: &mut Vec<u8>, ty: &Type) {
    match ty {
        Type::I64 | Type::U64 => code.extend_from_slice(&[0x29, 0x03, 0x00]),
        Type::F64 => code.extend_from_slice(&[0x2B, 0x03, 0x00]),
        _ => code.extend_from_slice(&[0x28, 0x02, 0x00]),
    }
}

fn emit_cast(code: &mut Vec<u8>, src: &Type, dst: &Type) -> Result<(), String> {
    let s64 = matches!(src, Type::I64 | Type::U64);
    let d64 = matches!(dst, Type::I64 | Type::U64);
    if *src == *dst {
        return Ok(());
    }
    if *src == Type::F64 && d64 {
        code.push(if dst.is_unsigned() { 0xAF } else { 0xAE });
    } else if *src == Type::F64 && dst.is_int() {
        code.push(if dst.is_unsigned() { 0xAB } else { 0xAA });
    } else if s64 && *dst == Type::F64 {
        code.push(if src.is_unsigned() { 0xBA } else { 0xB9 });
    } else if src.is_int() && *dst == Type::F64 {
        code.push(if src.is_unsigned() { 0xB8 } else { 0xB7 });
    } else if s64 && !d64 {
        code.push(0xA7); // i32.wrap_i64
    } else if !s64 && d64 {
        code.push(if src.is_unsigned() { 0xAD } else { 0xAC });
    }
    match dst {
        Type::U8 => {
            code.push(0x41);
            push_sleb32(code, 0xFF);
            code.push(0x71);
        }
        Type::U16 => {
            code.push(0x41);
            push_sleb32(code, 0xFFFF);
            code.push(0x71);
        }
        Type::I16 => {
            code.extend_from_slice(&[0x41, 0x10, 0x74, 0x41, 0x10, 0x75]);
        }
        _ => {}
    }
    Ok(())
}
