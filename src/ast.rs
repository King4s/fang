use std::collections::HashMap;
use std::fmt;

/// Source span with 0-based file index and 1-based line/column coordinates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Span {
    pub file_id: usize,
    pub line: usize,
    pub col: usize,
    pub len: usize,
}

impl Span {
    pub fn new(line: usize, col: usize, len: usize) -> Self {
        Self { file_id: 0, line, col, len: len.max(1) }
    }

    pub fn with_file(file_id: usize, line: usize, col: usize, len: usize) -> Self {
        Self { file_id, line, col, len: len.max(1) }
    }
}

/// Severity of a compiler or verifier diagnostic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Severity::Error => write!(f, "error"),
            Severity::Warning => write!(f, "warning"),
            Severity::Note => write!(f, "note"),
        }
    }
}

/// A structured diagnostic tied to a source span.
#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub span: Span,
    pub notes: Vec<String>,
}

impl Diagnostic {
    pub fn error(code: &'static str, message: impl Into<String>, span: Span) -> Self {
        Self {
            severity: Severity::Error,
            code,
            message: message.into(),
            span,
            notes: Vec::new(),
        }
    }

    pub fn warning(code: &'static str, message: impl Into<String>, span: Span) -> Self {
        Self {
            severity: Severity::Warning,
            code,
            message: message.into(),
            span,
            notes: Vec::new(),
        }
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Format diagnostic against a single file/source pair.
    pub fn render(&self, filename: &str, source: &str) -> String {
        let mut out = format!("{}: {}[{}]: {}\n", filename, self.severity, self.code, self.message);
        if self.span.line > 0 {
            out.push_str(&format!("  --> {}:{}:{}\n", filename, self.span.line, self.span.col));
            if let Some(line_str) = source.lines().nth(self.span.line.saturating_sub(1)) {
                let gutter = format!("{}", self.span.line);
                let pad = " ".repeat(gutter.len());
                out.push_str(&format!("   {} |\n", pad));
                out.push_str(&format!("   {} | {}\n", gutter, line_str));
                let col_offset = self.span.col.saturating_sub(1);
                let max_len = line_str.len().saturating_sub(col_offset).max(1);
                let caret_len = self.span.len.min(max_len).max(1);
                out.push_str(&format!(
                    "   {} | {}{}\n",
                    pad,
                    " ".repeat(col_offset),
                    "^".repeat(caret_len)
                ));
            }
        }
        for note in &self.notes {
            out.push_str(&format!("   = note: {}\n", note));
        }
        out
    }

    /// Format diagnostic using the multi-file table indexed by `span.file_id`.
    pub fn render_files(&self, files: &[(String, String)]) -> String {
        if let Some((name, src)) = files.get(self.span.file_id).or_else(|| files.first()) {
            self.render(name, src)
        } else {
            self.render("<source>", "")
        }
    }
}

/// Language types in Fang.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    I64,
    U64,
    I32,
    U32,
    I16,
    U16,
    U8,
    Usize,
    F64,
    Bool,
    Str,
    String,
    Unit,
    Slice(Box<Type>),
    MutSlice(Box<Type>),
    MutRef(Box<Type>),
    Array(Box<Type>, usize),
    Vec(Box<Type>),
    Struct(String),
    Enum(String),
    Generic(String, Vec<Type>),
}

impl Type {
    /// Mathematical integer bounds `(min, max)` for the given pointer width (`32` for WASM, `64` native).
    pub fn int_bounds_for(&self, ptr_bits: u32) -> Option<(i128, i128)> {
        match self {
            Type::I64 => Some((i64::MIN as i128, i64::MAX as i128)),
            Type::U64 => Some((0, u64::MAX as i128)),
            Type::Usize => {
                if ptr_bits == 32 {
                    Some((0, u32::MAX as i128))
                } else {
                    Some((0, u64::MAX as i128))
                }
            }
            Type::I32 => Some((i32::MIN as i128, i32::MAX as i128)),
            Type::U32 => Some((0, u32::MAX as i128)),
            Type::I16 => Some((i16::MIN as i128, i16::MAX as i128)),
            Type::U16 => Some((0, u16::MAX as i128)),
            Type::U8 => Some((0, u8::MAX as i128)),
            _ => None,
        }
    }

    /// Mathematical integer bounds `(min, max)` on 64-bit targets.
    pub fn int_bounds(&self) -> Option<(i128, i128)> {
        self.int_bounds_for(64)
    }

    /// Bit width of integer types for the given pointer width (`32` for WASM, `64` native).
    pub fn bit_width_for(&self, ptr_bits: u32) -> Option<i128> {
        match self {
            Type::U8 => Some(8),
            Type::I16 | Type::U16 => Some(16),
            Type::I32 | Type::U32 => Some(32),
            Type::I64 | Type::U64 => Some(64),
            Type::Usize => Some(ptr_bits as i128),
            _ => None,
        }
    }

    /// Bit width of integer types (used for shift-bounds verification).
    pub fn bit_width(&self) -> Option<i128> {
        self.bit_width_for(64)
    }

    pub fn is_int(&self) -> bool {
        self.int_bounds().is_some()
    }

    pub fn is_float(&self) -> bool {
        matches!(self, Type::F64)
    }

    pub fn is_numeric(&self) -> bool {
        self.is_int() || self.is_float()
    }

    pub fn is_owned_move(&self) -> bool {
        matches!(self, Type::Vec(_) | Type::String)
    }

    pub fn is_signed(&self) -> bool {
        matches!(self, Type::I64 | Type::I32 | Type::I16)
    }

    pub fn is_unsigned(&self) -> bool {
        matches!(self, Type::U64 | Type::U32 | Type::U16 | Type::U8 | Type::Usize)
    }

    pub fn is_mut_ref(&self) -> bool {
        matches!(self, Type::MutRef(_))
    }

    pub fn is_seq(&self) -> bool {
        matches!(
            self,
            Type::Slice(_) | Type::MutSlice(_) | Type::Array(_, _) | Type::Vec(_)
        )
    }

    pub fn elem_type(&self) -> Option<&Type> {
        match self {
            Type::Slice(inner) | Type::MutSlice(inner) | Type::Array(inner, _) | Type::Vec(inner) => {
                Some(inner)
            }
            _ => None,
        }
    }

    pub fn is_ffi_safe(&self) -> bool {
        matches!(
            self,
            Type::I64
                | Type::U64
                | Type::I32
                | Type::U32
                | Type::I16
                | Type::U16
                | Type::U8
                | Type::Usize
                | Type::F64
                | Type::Bool
                | Type::Unit
        )
    }

    pub fn is_byte_slice(&self) -> bool {
        matches!(self, Type::Slice(inner) if **inner == Type::U8)
    }

    pub fn is_bindgen_param(&self) -> bool {
        self.is_ffi_safe() || self.is_byte_slice()
    }

    pub fn from_name(name: &str) -> Option<Type> {
        match name {
            "i64" => Some(Type::I64),
            "u64" => Some(Type::U64),
            "i32" => Some(Type::I32),
            "u32" => Some(Type::U32),
            "i16" => Some(Type::I16),
            "u16" => Some(Type::U16),
            "u8" => Some(Type::U8),
            "usize" => Some(Type::Usize),
            "f64" => Some(Type::F64),
            "bool" => Some(Type::Bool),
            "str" => Some(Type::Str),
            "String" => Some(Type::String),
            "unit" => Some(Type::Unit),
            _ => None,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::I64 => write!(f, "i64"),
            Type::U64 => write!(f, "u64"),
            Type::I32 => write!(f, "i32"),
            Type::U32 => write!(f, "u32"),
            Type::I16 => write!(f, "i16"),
            Type::U16 => write!(f, "u16"),
            Type::U8 => write!(f, "u8"),
            Type::Usize => write!(f, "usize"),
            Type::F64 => write!(f, "f64"),
            Type::Bool => write!(f, "bool"),
            Type::Str => write!(f, "&str"),
            Type::String => write!(f, "String"),
            Type::Unit => write!(f, "()"),
            Type::Slice(t) => write!(f, "&[{}]", t),
            Type::MutSlice(t) => write!(f, "&mut [{}]", t),
            Type::MutRef(t) => write!(f, "&mut {}", t),
            Type::Array(t, n) => write!(f, "[{}; {}]", t, n),
            Type::Vec(t) => write!(f, "Vec<{}>", t),
            Type::Struct(name) | Type::Enum(name) => write!(f, "{}", name),
            Type::Generic(name, args) => {
                let s: Vec<String> = args.iter().map(|a| a.to_string()).collect();
                write!(f, "{}<{}>", name, s.join(", "))
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FnAttrs {
    pub total: bool,
    pub trusted: bool,
    pub unproved: bool,
    pub test: bool,
    pub prop_test: bool,
    pub pure: bool,
    pub no_alloc: bool,
    pub no_recursion: bool,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FieldDef {
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct StructDef {
    pub name: String,
    pub is_pub: bool,
    pub type_params: Vec<String>,
    pub fields: Vec<FieldDef>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct SpecFn {
    pub name: String,
    pub is_pub: bool,
    pub params: Vec<Param>,
    pub ret_type: Type,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Function {
    pub name: String,
    pub is_pub: bool,
    pub attrs: FnAttrs,
    pub type_params: Vec<String>,
    pub params: Vec<Param>,
    pub ret_type: Type,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    pub needs: Option<Vec<(String, Span)>>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EnumVariant {
    pub name: String,
    pub payload: Option<Type>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EnumDef {
    pub name: String,
    pub is_pub: bool,
    pub type_params: Vec<String>,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ConstDef {
    pub is_pub: bool,
    pub name: String,
    pub ty: Type,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Program {
    pub imports: Vec<(String, Span)>,
    pub consts: Vec<ConstDef>,
    pub structs: Vec<StructDef>,
    pub enums: Vec<EnumDef>,
    pub specs: Vec<SpecFn>,
    pub functions: Vec<Function>,
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let {
        name: String,
        mutable: bool,
        ty: Option<Type>,
        value: Expr,
        span: Span,
    },
    Assign {
        name: String,
        value: Expr,
        span: Span,
    },
    IndexAssign {
        target: String,
        index: Expr,
        value: Expr,
        span: Span,
    },
    FieldAssign {
        target: String,
        field: String,
        value: Expr,
        span: Span,
    },
    DerefAssign {
        target: String,
        value: Expr,
        span: Span,
    },
    For {
        var: String,
        start: Expr,
        end: Expr,
        invariants: Vec<Expr>,
        body: Block,
        span: Span,
    },
    While {
        cond: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Block,
        span: Span,
    },
    Assert {
        expr: Expr,
        span: Span,
    },
    Assume {
        expr: Expr,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Break(Span),
    Continue(Span),
    Print {
        expr: Expr,
        newline: bool,
        span: Span,
    },
    Expr(Expr),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Implies => "==>",
        };
        write!(f, "{}", s)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
}

impl fmt::Display for UnOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnOp::Neg => write!(f, "-"),
            UnOp::Not => write!(f, "!"),
        }
    }
}

/// Expression node with unique ID and source span.
#[derive(Debug, Clone)]
pub struct Expr {
    pub id: usize,
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum MatchPattern {
    Variant {
        enum_name: String,
        variant: String,
        binding: Option<String>,
    },
    Wildcard,
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: MatchPattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    IntLit(i128),
    FloatLit(String),
    BoolLit(bool),
    StrLit(String),
    ByteStr(Vec<u8>),
    Ref {
        mutable: bool,
        expr: Box<Expr>,
    },
    Deref(Box<Expr>),
    Var(String),
    Result,
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Unary(UnOp, Box<Expr>),
    If {
        cond: Box<Expr>,
        then_branch: Block,
        else_branch: Option<Block>,
    },
    EnumLit {
        enum_name: String,
        type_args: Vec<Type>,
        variant: String,
        payload: Option<Box<Expr>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Forall {
        var: String,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
    Exists {
        var: String,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
    Old(Box<Expr>),
    Call {
        callee: String,
        args: Vec<Expr>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<Expr>,
    },
    Try(Box<Expr>),
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    Len(Box<Expr>),
    ArrayLit(Vec<Expr>),
    StructLit {
        name: String,
        fields: Vec<(String, Expr)>,
    },
    FieldAccess {
        base: Box<Expr>,
        field: String,
    },
    Cast {
        expr: Box<Expr>,
        ty: Type,
    },
}

/// Type-checked program with resolved types for every expression ID.
#[derive(Debug, Clone)]
pub struct CheckedProgram {
    pub program: Program,
    pub expr_types: HashMap<usize, Type>,
    pub const_map: HashMap<String, ConstDef>,
    pub struct_map: HashMap<String, StructDef>,
    pub enum_map: HashMap<String, EnumDef>,
    pub spec_map: HashMap<String, SpecFn>,
    pub fn_map: HashMap<String, Function>,
    pub axiom_deps: HashMap<String, Vec<String>>,
    pub warnings: Vec<Diagnostic>,
}

impl CheckedProgram {
    pub fn expr_type(&self, expr: &Expr) -> &Type {
        self.expr_types.get(&expr.id).unwrap_or(&Type::Unit)
    }
}
