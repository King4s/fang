use crate::ast::{BinOp, Expr, Span, Type};
use crate::formula::{Formula, SymVal, Term, VcKind};
use crate::vcgen::VcGen;

impl<'a> VcGen<'a> {
    pub(crate) fn f64_const_term(v: f64) -> Term {
        // Canonicalize -0.0 to +0.0 because IEEE-754 treats -0.0 == +0.0 and -0.0 < +0.0 is false.
        let c = if v == 0.0 { 0.0_f64 } else { v };
        Term::Var(format!("__f64_c_{:016x}", c.to_bits()))
    }

    pub(crate) fn f64_const_val(term: &Term) -> Option<f64> {
        let Term::Var(name) = term else {
            return None;
        };
        let hex = name.strip_prefix("__f64_c_")?;
        if hex.len() != 16 {
            return None;
        }
        let bits = u64::from_str_radix(hex, 16).ok()?;
        Some(f64::from_bits(bits))
    }

    pub(crate) fn f64_zero() -> Term {
        Self::f64_const_term(0.0)
    }

    pub(crate) fn f64_lit(&mut self, s: &str) -> Term {
        if let Ok(v) = s.parse::<f64>() {
            Self::f64_const_term(v)
        } else {
            Term::Var(self.fresh_name("flt"))
        }
    }

    fn f64_lt_atom(a: &Term, b: &Term) -> Formula {
        Formula::Atom(format!("__f64_lt({}, {})", a, b))
    }

    fn f64_eq_atom(a: &Term, b: &Term) -> Formula {
        let sa = a.to_string();
        let sb = b.to_string();
        let (lo, hi) = if sa <= sb { (sa, sb) } else { (sb, sa) };
        Formula::Atom(format!("__f64_eq({}, {})", lo, hi))
    }

    /// Emit sound IEEE-754 mutual-exclusion axioms for `(a, b)`.
    /// Deliberately omits reflexivity of `==` and trichotomy so `NaN` remains possible.
    fn emit_f64_order_axioms(&mut self, a: &Term, b: &Term) {
        let sa = a.to_string();
        let sb = b.to_string();
        let key = if sa <= sb { (sa, sb) } else { (sb, sa) };
        if !self.f64_axiom_pairs.insert(key) {
            return;
        }
        if a == b {
            // `<` is always irreflexive, including for NaN and Infinities.
            self.seq_facts.push(Formula::not(Self::f64_lt_atom(a, a)));
            return;
        }
        let lt_ab = Self::f64_lt_atom(a, b);
        let lt_ba = Self::f64_lt_atom(b, a);
        let eq_ab = Self::f64_eq_atom(a, b);
        self.seq_facts
            .push(Formula::not(Formula::And(vec![lt_ab.clone(), lt_ba.clone()])));
        self.seq_facts
            .push(Formula::not(Formula::And(vec![lt_ab, eq_ab.clone()])));
        self.seq_facts
            .push(Formula::not(Formula::And(vec![lt_ba, eq_ab])));
    }

    pub(crate) fn f64_cmp(&mut self, op: BinOp, lt: Term, rt: Term) -> Formula {
        if let (Some(lv), Some(rv)) = (Self::f64_const_val(&lt), Self::f64_const_val(&rt)) {
            let res = match op {
                BinOp::Eq => lv == rv,
                BinOp::Ne => lv != rv,
                BinOp::Lt => lv < rv,
                BinOp::Le => lv <= rv,
                BinOp::Gt => lv > rv,
                BinOp::Ge => lv >= rv,
                _ => unreachable!("non-comparison op in f64_cmp"),
            };
            return Formula::Bool(res);
        }
        self.emit_f64_order_axioms(&lt, &rt);
        match op {
            BinOp::Eq => Self::f64_eq_atom(&lt, &rt),
            BinOp::Ne => Formula::not(Self::f64_eq_atom(&lt, &rt)),
            BinOp::Lt => Self::f64_lt_atom(&lt, &rt),
            BinOp::Le => Formula::Or(vec![Self::f64_lt_atom(&lt, &rt), Self::f64_eq_atom(&lt, &rt)]),
            BinOp::Gt => Self::f64_lt_atom(&rt, &lt),
            BinOp::Ge => Formula::Or(vec![Self::f64_lt_atom(&rt, &lt), Self::f64_eq_atom(&lt, &rt)]),
            _ => unreachable!("non-comparison op in f64_cmp"),
        }
    }

    pub(crate) fn f64_neg(&mut self, inner: &Expr, check_runtime: bool) -> SymVal {
        let t = self.eval_term(inner, check_runtime);
        if let Some(v) = Self::f64_const_val(&t) {
            return SymVal::Int(Self::f64_const_term(-v));
        }
        SymVal::Int(Term::App("__f64_neg".into(), vec![t]))
    }

    pub(crate) fn eval_float_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        check_runtime: bool,
    ) -> SymVal {
        let lt = self.eval_term(lhs, check_runtime);
        let rt = self.eval_term(rhs, check_runtime);
        match op {
            BinOp::Div | BinOp::Mod => {
                if check_runtime {
                    let goal = self.f64_cmp(BinOp::Ne, rt.clone(), Self::f64_zero());
                    self.emit(
                        VcKind::DivByZero,
                        format!("divisor for '{}' is non-zero", op),
                        span,
                        goal,
                    );
                }
                if let (Some(lv), Some(rv)) = (Self::f64_const_val(&lt), Self::f64_const_val(&rt)) {
                    let res = if op == BinOp::Div { lv / rv } else { lv % rv };
                    return SymVal::Int(Self::f64_const_term(res));
                }
                let name = if op == BinOp::Div {
                    "__f64_div"
                } else {
                    "__f64_rem"
                };
                SymVal::Int(Term::App(name.into(), vec![lt, rt]))
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                if let (Some(lv), Some(rv)) = (Self::f64_const_val(&lt), Self::f64_const_val(&rt)) {
                    let res = match op {
                        BinOp::Add => lv + rv,
                        BinOp::Sub => lv - rv,
                        BinOp::Mul => lv * rv,
                        _ => unreachable!(),
                    };
                    return SymVal::Int(Self::f64_const_term(res));
                }
                let name = match op {
                    BinOp::Add => "__f64_add",
                    BinOp::Sub => "__f64_sub",
                    BinOp::Mul => "__f64_mul",
                    _ => unreachable!(),
                };
                SymVal::Int(Term::App(name.into(), vec![lt, rt]))
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                SymVal::Bool(self.f64_cmp(op, lt, rt))
            }
            _ => unreachable!("unexpected op in eval_float_binary"),
        }
    }

    pub(crate) fn eval_float_cast(
        &mut self,
        inner: &Expr,
        src_ty: &Type,
        target: &Type,
        span: Span,
        check_runtime: bool,
    ) -> SymVal {
        if src_ty.is_int() && *target == Type::F64 {
            let it = self.eval_term(inner, check_runtime);
            if let Term::Int(n) = it {
                return SymVal::Int(Self::f64_const_term(n as f64));
            }
            let ft = Term::App("__f64_from_int".into(), vec![it.clone()]);
            let z = Self::f64_zero();
            self.emit_f64_order_axioms(&ft, &z);
            let eq_z = Self::f64_eq_atom(&ft, &z);
            let gt_z = Self::f64_lt_atom(&z, &ft);
            let lt_z = Self::f64_lt_atom(&ft, &z);
            let int_eq_z = Formula::Eq(it.clone(), Term::Int(0));
            let int_gt_z = Formula::Gt(it.clone(), Term::Int(0));
            let int_lt_z = Formula::Lt(it, Term::Int(0));
            self.seq_facts.push(Formula::implies(int_eq_z.clone(), eq_z.clone()));
            self.seq_facts.push(Formula::implies(eq_z, int_eq_z));
            self.seq_facts.push(Formula::implies(int_gt_z.clone(), gt_z.clone()));
            self.seq_facts.push(Formula::implies(gt_z, int_gt_z));
            self.seq_facts.push(Formula::implies(int_lt_z.clone(), lt_z.clone()));
            self.seq_facts.push(Formula::implies(lt_z, int_lt_z));
            return SymVal::Int(ft);
        }
        if *src_ty == Type::F64 && target.is_int() {
            let ft = self.eval_term(inner, check_runtime);
            if check_runtime {
                if let Some((min, max)) = target.int_bounds_for(self.ptr_bits) {
                    let lo_f = self.f64_cmp(BinOp::Ge, ft.clone(), Self::f64_const_term(min as f64));
                    let hi_bound = Self::f64_const_term(max as f64);
                    let hi_f = if (max as f64) as i128 == max {
                        self.f64_cmp(BinOp::Le, ft.clone(), hi_bound)
                    } else {
                        self.f64_cmp(BinOp::Lt, ft.clone(), hi_bound)
                    };
                    self.emit(
                        VcKind::Overflow,
                        format!("cast to {} stays in bounds [{}, {}]", target, min, max),
                        span,
                        Formula::And(vec![lo_f, hi_f]),
                    );
                }
            }
            if let Some(v) = Self::f64_const_val(&ft) {
                if v.is_finite() {
                    let trunc = v.trunc();
                    if let Some((min, max)) = target.int_bounds_for(self.ptr_bits) {
                        if trunc >= min as f64
                            && (if (max as f64) as i128 == max {
                                trunc <= max as f64
                            } else {
                                trunc < max as f64
                            })
                        {
                            return SymVal::Int(Term::Int(trunc as i128));
                        }
                    }
                }
            }
            let res = Term::App(format!("__f64_to_{}", target), vec![ft]);
            self.assume_type_bounds(&res, target);
            return SymVal::Int(res);
        }
        self.eval_expr(inner, check_runtime)
    }

    pub(crate) fn type_contains_float(&self, ty: &Type) -> bool {
        self.type_contains_float_depth(ty, 0)
    }

    fn type_contains_float_depth(&self, ty: &Type, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        match ty {
            Type::F64 => true,
            Type::Array(elem, _) | Type::Slice(elem) | Type::MutSlice(elem) | Type::MutRef(elem) | Type::Vec(elem) => {
                self.type_contains_float_depth(elem, depth + 1)
            }
            Type::Struct(name) => self
                .checked
                .struct_map
                .get(name)
                .map(|def| {
                    def.fields
                        .iter()
                        .any(|f| self.type_contains_float_depth(&f.ty, depth + 1))
                })
                .unwrap_or(false),
            Type::Enum(name) => self
                .checked
                .enum_map
                .get(name)
                .map(|def| {
                    def.variants.iter().any(|v| {
                        v.payload
                            .as_ref()
                            .map(|p| self.type_contains_float_depth(p, depth + 1))
                            .unwrap_or(false)
                    })
                })
                .unwrap_or(false),
            _ => false,
        }
    }

    pub(crate) fn f64_compound_eq_ne(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        check_runtime: bool,
    ) -> SymVal {
        let lt = self.eval_term(lhs, check_runtime);
        let rt = self.eval_term(rhs, check_runtime);
        let sl = lt.to_string();
        let sr = rt.to_string();
        let (lo, hi) = if sl <= sr { (sl, sr) } else { (sr, sl) };
        let eq = Formula::Atom(format!("__f64_ceq({}, {})", lo, hi));
        if op == BinOp::Eq {
            SymVal::Bool(eq)
        } else {
            SymVal::Bool(Formula::not(eq))
        }
    }
}

/// Format internal `__f64_*` atoms, operators, and bit-encoded constants for user-facing output.
/// Only used for diagnostics/JSON display — never modifies prover/cache/SMT-LIB2 representations.
pub fn pretty_f64_text(raw: &str) -> String {
    if !raw.contains("__f64_") {
        return raw.to_string();
    }
    let mut s = replace_f64_consts(raw);
    for _ in 0..32 {
        let next = rewrite_f64_ops_once(&s);
        if next == s {
            break;
        }
        s = next;
    }
    s
}

fn replace_f64_consts(input: &str) -> String {
    const PREFIX: &str = "__f64_c_";
    let mut out = String::with_capacity(input.len());
    let mut rest = input;
    while let Some(pos) = rest.find(PREFIX) {
        out.push_str(&rest[..pos]);
        let after = &rest[pos + PREFIX.len()..];
        if after.len() >= 16 && after.as_bytes()[..16].iter().all(|b| b.is_ascii_hexdigit()) {
            let hex = &after[..16];
            if let Ok(bits) = u64::from_str_radix(hex, 16) {
                out.push_str(&format_f64_pretty(f64::from_bits(bits)));
                rest = &after[16..];
                continue;
            }
        }
        out.push_str(PREFIX);
        rest = after;
    }
    out.push_str(rest);
    out
}

fn format_f64_pretty(v: f64) -> String {
    if v.is_nan() {
        "NaN".into()
    } else if v.is_infinite() {
        if v.is_sign_positive() {
            "inf".into()
        } else {
            "-inf".into()
        }
    } else if v == 0.0 {
        "0.0".into()
    } else if v.fract() == 0.0 && v.abs() < 1e15 {
        format!("{:.1}", v)
    } else {
        format!("{}", v)
    }
}

fn rewrite_f64_ops_once(input: &str) -> String {
    const BINARY_OPS: &[(&str, &str)] = &[
        ("__f64_lt(", "<"),
        ("__f64_eq(", "=="),
        ("__f64_ceq(", "=="),
        ("__f64_add(", "+"),
        ("__f64_sub(", "-"),
        ("__f64_mul(", "*"),
        ("__f64_div(", "/"),
        ("__f64_rem(", "%"),
    ];
    let bytes = input.as_bytes();
    let mut out = String::with_capacity(input.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let rest = &input[i..];
        if let Some((op_sym, call_len, args)) = match_f64_binary(rest, BINARY_OPS) {
            if let Some((a, b)) = split_top_level_comma(args) {
                out.push('(');
                out.push_str(a.trim());
                out.push(' ');
                out.push_str(op_sym);
                out.push(' ');
                out.push_str(b.trim());
                out.push(')');
                i += call_len;
                continue;
            }
        }
        if let Some(after) = rest.strip_prefix("__f64_neg(") {
            if let Some(close) = find_matching_paren(after) {
                out.push_str("(-");
                out.push_str(after[..close].trim());
                out.push(')');
                i += "__f64_neg(".len() + close + 1;
                continue;
            }
        }
        if let Some(after) = rest.strip_prefix("__f64_from_int(") {
            if let Some(close) = find_matching_paren(after) {
                out.push('(');
                out.push_str(after[..close].trim());
                out.push_str(" as f64)");
                i += "__f64_from_int(".len() + close + 1;
                continue;
            }
        }
        if let Some(after) = rest.strip_prefix("__f64_to_") {
            if let Some(lparen) = after.find('(') {
                let target = &after[..lparen];
                if !target.is_empty() && target.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                    let arg_start = &after[lparen + 1..];
                    if let Some(close) = find_matching_paren(arg_start) {
                        out.push('(');
                        out.push_str(arg_start[..close].trim());
                        out.push_str(" as ");
                        out.push_str(target);
                        out.push(')');
                        i += "__f64_to_".len() + lparen + 1 + close + 1;
                        continue;
                    }
                }
            }
        }
        let ch = rest.chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn match_f64_binary<'a>(
    rest: &'a str,
    table: &[(&str, &'a str)],
) -> Option<(&'a str, usize, &'a str)> {
    for &(prefix, sym) in table {
        if let Some(after) = rest.strip_prefix(prefix) {
            if let Some(close) = find_matching_paren(after) {
                return Some((sym, prefix.len() + close + 1, &after[..close]));
            }
        }
    }
    None
}

fn find_matching_paren(s: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, b) in s.bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => {
                if depth == 0 {
                    return Some(idx);
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    None
}

fn split_top_level_comma(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (idx, b) in s.bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => return Some((&s[..idx], &s[idx + 1..])),
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::pretty_f64_text;

    #[test]
    fn pretty_prints_nested_f64_expressions() {
        assert_eq!(
            pretty_f64_text("__f64_lt(__f64_add(x, __f64_c_3ff0000000000000), x)"),
            "((x + 1.0) < x)"
        );
        assert_eq!(
            pretty_f64_text("__f64_eq(__f64_to_i64(__f64_from_int(n)), __f64_c_0000000000000000)"),
            "(((n as f64) as i64) == 0.0)"
        );
        assert_eq!(pretty_f64_text("__f64_neg(x)"), "(-x)");
        assert_eq!(pretty_f64_text("__f64_c_7ff8000000000000"), "NaN");
        assert_eq!(pretty_f64_text("__f64_c_7ff0000000000000"), "inf");
        assert_eq!(pretty_f64_text("__f64_c_fff0000000000000"), "-inf");
        assert_eq!(pretty_f64_text("x + 1"), "x + 1");
    }
}
