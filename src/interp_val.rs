use std::collections::HashMap;

use crate::ast::Type;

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
