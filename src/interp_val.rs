use std::collections::HashMap;

use crate::ast::{BinOp, Type};

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    Unit,
    Array(Vec<Value>),
    Struct(HashMap<String, Value>),
    Enum {
        enum_name: String,
        variant: String,
        payload: Option<Box<Value>>,
    },
}

impl Value {
    pub(crate) fn as_float(&self) -> Result<f64, String> {
        match self {
            Value::Float(f) => Ok(*f),
            Value::Int(n) => Ok(*n as f64),
            other => Err(format!("expected float, got {:?}", other)),
        }
    }

    pub(crate) fn as_str(&self) -> Result<String, String> {
        match self {
            Value::Str(s) => Ok(s.clone()),
            other => Err(format!("expected string, got {:?}", other)),
        }
    }

    pub(crate) fn as_int(&self) -> Result<i128, String> {
        match self {
            Value::Int(n) => Ok(*n),
            other => Err(format!("expected integer, got {:?}", other)),
        }
    }

    pub(crate) fn as_bool(&self) -> Result<bool, String> {
        match self {
            Value::Bool(b) => Ok(*b),
            other => Err(format!("expected bool, got {:?}", other)),
        }
    }

    pub(crate) fn display(&self) -> String {
        match self {
            Value::Int(n) => n.to_string(),
            Value::Float(f) => f.to_string(),
            Value::Bool(b) => b.to_string(),
            Value::Str(s) => s.clone(),
            Value::Unit => "()".into(),
            Value::Array(elems) => {
                let s: Vec<String> = elems.iter().map(|e| e.display()).collect();
                format!("[{}]", s.join(", "))
            }
            Value::Struct(fields) => format!("{:?}", fields),
            Value::Enum {
                enum_name,
                variant,
                payload,
            } => match payload {
                Some(p) => format!("{}::{}({})", enum_name, variant, p.display()),
                None => format!("{}::{}", enum_name, variant),
            },
        }
    }
}

pub(crate) fn mask_bits(v: i128, ty: &Type) -> i128 {
    match ty {
        Type::U8 => (v as u8) as i128,
        Type::U16 => (v as u16) as i128,
        Type::I16 => (v as i16) as i128,
        Type::U32 => (v as u32) as i128,
        Type::I32 => (v as i32) as i128,
        Type::U64 | Type::Usize => (v as u64) as i128,
        Type::I64 => (v as i64) as i128,
        _ => v,
    }
}

pub(crate) fn apply_shl(v: i128, sh: u32, ty: &Type) -> i128 {
    match ty {
        Type::U8 => (v as u8).wrapping_shl(sh) as i128,
        Type::U16 => (v as u16).wrapping_shl(sh) as i128,
        Type::I16 => (v as i16).wrapping_shl(sh) as i128,
        Type::U32 => (v as u32).wrapping_shl(sh) as i128,
        Type::I32 => (v as i32).wrapping_shl(sh) as i128,
        Type::U64 | Type::Usize => (v as u64).wrapping_shl(sh) as i128,
        Type::I64 => (v as i64).wrapping_shl(sh) as i128,
        _ => v.wrapping_shl(sh),
    }
}

pub(crate) fn apply_shr(v: i128, sh: u32, ty: &Type) -> i128 {
    match ty {
        Type::U8 => (v as u8).wrapping_shr(sh) as i128,
        Type::U16 => (v as u16).wrapping_shr(sh) as i128,
        Type::I16 => (v as i16).wrapping_shr(sh) as i128,
        Type::U32 => (v as u32).wrapping_shr(sh) as i128,
        Type::I32 => (v as i32).wrapping_shr(sh) as i128,
        Type::U64 | Type::Usize => (v as u64).wrapping_shr(sh) as i128,
        Type::I64 => (v as i64).wrapping_shr(sh) as i128,
        _ => v.wrapping_shr(sh),
    }
}

pub(crate) fn check_bounds(val: i128, ty: &Type) -> Result<(), String> {
    if let Some((min, max)) = ty.int_bounds() {
        if val < min || val > max {
            return Err(format!("value {} overflows {}", val, ty));
        }
    }
    Ok(())
}

pub(crate) fn eval_binary_val(op: &BinOp, lv: Value, rv: Value, ty: &Type) -> Result<Value, String> {
    match op {
        BinOp::Add => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                Ok(Value::Float(lv.as_float()? + rv.as_float()?))
            } else {
                let r = lv.as_int()?.checked_add(rv.as_int()?).ok_or("integer overflow")?;
                check_bounds(r, ty)?;
                Ok(Value::Int(r))
            }
        }
        BinOp::Sub => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                Ok(Value::Float(lv.as_float()? - rv.as_float()?))
            } else {
                let r = lv.as_int()?.checked_sub(rv.as_int()?).ok_or("integer overflow")?;
                check_bounds(r, ty)?;
                Ok(Value::Int(r))
            }
        }
        BinOp::Mul => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                Ok(Value::Float(lv.as_float()? * rv.as_float()?))
            } else {
                let r = lv.as_int()?.checked_mul(rv.as_int()?).ok_or("integer overflow")?;
                check_bounds(r, ty)?;
                Ok(Value::Int(r))
            }
        }
        BinOp::Div => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                let d = rv.as_float()?;
                if d == 0.0 {
                    return Err("float division by zero".into());
                }
                Ok(Value::Float(lv.as_float()? / d))
            } else {
                let d = rv.as_int()?;
                if d == 0 {
                    return Err("division by zero".into());
                }
                let r = lv.as_int()?.checked_div(d).ok_or("division overflow")?;
                check_bounds(r, ty)?;
                Ok(Value::Int(r))
            }
        }
        BinOp::Mod => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                let d = rv.as_float()?;
                if d == 0.0 {
                    return Err("float modulo by zero".into());
                }
                Ok(Value::Float(lv.as_float()? % d))
            } else {
                let d = rv.as_int()?;
                if d == 0 {
                    return Err("modulo by zero".into());
                }
                let r = lv.as_int()?.checked_rem(d).ok_or("modulo overflow")?;
                check_bounds(r, ty)?;
                Ok(Value::Int(r))
            }
        }
        BinOp::BitAnd => Ok(Value::Int(mask_bits(lv.as_int()? & rv.as_int()?, ty))),
        BinOp::BitOr => Ok(Value::Int(mask_bits(lv.as_int()? | rv.as_int()?, ty))),
        BinOp::BitXor => Ok(Value::Int(mask_bits(lv.as_int()? ^ rv.as_int()?, ty))),
        BinOp::Shl => {
            let sh = rv.as_int()?;
            let w = ty.bit_width().unwrap_or(64);
            if sh < 0 || sh >= w {
                return Err(format!("shift amount {} out of bounds [0, {})", sh, w));
            }
            Ok(Value::Int(apply_shl(lv.as_int()?, sh as u32, ty)))
        }
        BinOp::Shr => {
            let sh = rv.as_int()?;
            let w = ty.bit_width().unwrap_or(64);
            if sh < 0 || sh >= w {
                return Err(format!("shift amount {} out of bounds [0, {})", sh, w));
            }
            Ok(Value::Int(apply_shr(lv.as_int()?, sh as u32, ty)))
        }
        BinOp::Eq => Ok(Value::Bool(lv == rv)),
        BinOp::Ne => Ok(Value::Bool(lv != rv)),
        BinOp::Lt => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                Ok(Value::Bool(lv.as_float()? < rv.as_float()?))
            } else {
                Ok(Value::Bool(lv.as_int()? < rv.as_int()?))
            }
        }
        BinOp::Le => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                Ok(Value::Bool(lv.as_float()? <= rv.as_float()?))
            } else {
                Ok(Value::Bool(lv.as_int()? <= rv.as_int()?))
            }
        }
        BinOp::Gt => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                Ok(Value::Bool(lv.as_float()? > rv.as_float()?))
            } else {
                Ok(Value::Bool(lv.as_int()? > rv.as_int()?))
            }
        }
        BinOp::Ge => {
            if matches!(lv, Value::Float(_)) || matches!(rv, Value::Float(_)) {
                Ok(Value::Bool(lv.as_float()? >= rv.as_float()?))
            } else {
                Ok(Value::Bool(lv.as_int()? >= rv.as_int()?))
            }
        }
        BinOp::And | BinOp::Or | BinOp::Implies => Ok(Value::Bool(rv.as_bool()?)),
    }
}
