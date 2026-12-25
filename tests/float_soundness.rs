use std::process::Command;

use fang::prover::SolverMode;
use fang::witness::generate_witnesses;
use fang::{check_source, verify_program};

fn has_z3() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn assert_rejected(label: &str, src: &str) {
    let checked = check_source(src).unwrap_or_else(|e| panic!("{} typecheck failed: {:?}", label, e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        !rep.is_ok(),
        "{} MUST be rejected by builtin solver, but proved {}/{}",
        label,
        rep.proved,
        rep.total_vcs
    );
    if has_z3() {
        let zrep = verify_program(&checked, SolverMode::Z3);
        assert!(
            !zrep.is_ok(),
            "{} MUST be rejected by Z3 solver, but proved {}/{}",
            label,
            zrep.proved,
            zrep.total_vcs
        );
    }
}

fn assert_proved(label: &str, src: &str) {
    let checked = check_source(src).unwrap_or_else(|e| panic!("{} typecheck failed: {:?}", label, e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "{} should prove cleanly, failures: {:?}",
        label,
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
}

#[test]
fn rejects_unsound_f64_contracts() {
    assert_rejected(
        "no_gap",
        r#"
#[total]
pub fn no_gap(x: f64) -> bool
    ensures { result }
{
    if x > 0.0 {
        return x >= 1.0;
    }
    true
}
"#,
    );

    assert_rejected(
        "non_associative_add",
        r#"
#[total]
pub fn assoc(a: f64, b: f64, c: f64) -> bool
    ensures { result }
{
    (a + b) + c == a + (b + c)
}
"#,
    );

    assert_rejected(
        "ulp_absorption",
        r#"
#[total]
pub fn ulp(x: f64) -> bool
    ensures { result }
{
    x + 1.0 > x
}
"#,
    );

    assert_rejected(
        "nan_self_eq",
        r#"
#[total]
pub fn self_eq(x: f64) -> bool
    ensures { result }
{
    x == x
}
"#,
    );

    assert_rejected(
        "nan_array_self_eq",
        r#"
#[total]
pub fn arr_eq(a: [f64; 2]) -> bool
    ensures { result }
{
    a == a
}
"#,
    );

    assert_rejected(
        "nan_struct_self_eq",
        r#"
struct Pt { x: f64, y: f64 }
#[total]
pub fn pt_eq(p: Pt) -> bool
    ensures { result }
{
    p == p
}
"#,
    );

    assert_rejected(
        "nan_sign_totality",
        r#"
#[total]
pub fn total_sign(r: f64) -> bool
    ensures { result }
{
    r >= 0.0 || r < 0.0
}
"#,
    );

    assert_rejected(
        "nan_not_lt_implies_le",
        r#"
#[total]
pub fn not_lt_le(a: f64, b: f64) -> bool
    requires { !(b < a) }
    ensures { result }
{
    a <= b
}
"#,
    );

    assert_rejected(
        "cast_truncation_roundtrip",
        r#"
#[total]
pub fn trunc_rt(x: f64) -> bool
    requires { x >= -100.0 && x <= 100.0 }
    ensures { result }
{
    ((x as i64) as f64) == x
}
"#,
    );

    assert_rejected(
        "conservative_gt_constant",
        r#"
#[total]
pub fn gt_one_implies_pos(x: f64) -> bool
    requires { x > 1.0 }
    ensures { result }
{
    x > 0.0
}
"#,
    );
}

#[test]
fn proves_sound_f64_guards_and_constants() {
    assert_proved(
        "div_ne_zero",
        "pub fn safe_div(a: f64, b: f64) -> f64 requires { b != 0.0 } { a / b }",
    );
    assert_proved(
        "div_gt_zero",
        "pub fn safe_div(a: f64, b: f64) -> f64 requires { b > 0.0 } { a / b }",
    );
    assert_proved(
        "sqrt_ge_zero",
        "pub fn safe_sqrt(x: f64) -> f64 requires { x >= 0.0 } { sqrt_f64(x) }",
    );
    assert_proved(
        "sqrt_gt_zero",
        "pub fn safe_sqrt(x: f64) -> f64 requires { x > 0.0 } { sqrt_f64(x) }",
    );
    assert_proved(
        "cast_to_u8_guarded",
        "pub fn to_byte(x: f64) -> u8 requires { x >= 0.0 && x <= 255.0 } { x as u8 }",
    );
    assert_proved(
        "div_by_pos_int_cast",
        "pub fn avg(x: f64, n: i64) -> f64 requires { n > 0 } { x / (n as f64) }",
    );
    assert_proved(
        "const_f64_facts",
        r#"
#[total]
pub fn consts() -> bool
    ensures { result }
{
    (0.5 < 1.0) && (-0.0 == 0.0) && ((1.0 / 2.0) == 0.5)
}
"#,
    );
}

#[test]
fn f64_witness_confirms_sqrt_neg() {
    let src = "pub fn f(x: f64) -> f64 { sqrt_f64(x) }";
    let ws = generate_witnesses(src, SolverMode::Builtin).unwrap();
    assert!(
        ws.iter().any(|w| w.confirmed_runtime_bug),
        "expected witness to confirm runtime bug for sqrt_f64(x), got {:?}",
        ws
    );
}

#[test]
fn interp_f64_mod_and_cast_bounds() {
    use fang::interp::{eval_call, Value};

    let mod_src = "pub fn f(a: f64, b: f64) -> f64 requires { b != 0.0 } { a % b }";
    let mod_chk = check_source(mod_src).unwrap();
    assert_eq!(
        eval_call(&mod_chk, "f", vec![Value::Float(5.5), Value::Float(2.0)]).unwrap(),
        Value::Float(1.5)
    );
    assert!(
        eval_call(&mod_chk, "f", vec![Value::Float(5.5), Value::Float(0.0)]).is_err(),
        "f64 modulo by 0.0 must fail at runtime"
    );

    let cast_u8_src = "pub fn f(x: f64) -> u8 { x as u8 }";
    let cast_u8 = check_source(cast_u8_src).unwrap();
    assert!(
        eval_call(&cast_u8, "f", vec![Value::Float(f64::NAN)]).is_err(),
        "NaN as u8 must fail at runtime"
    );
    assert!(
        eval_call(&cast_u8, "f", vec![Value::Float(f64::INFINITY)]).is_err(),
        "inf as u8 must fail at runtime"
    );

    let cast_i64_src = "pub fn f(x: f64) -> i64 { x as i64 }";
    let cast_i64 = check_source(cast_i64_src).unwrap();
    assert!(
        eval_call(&cast_i64, "f", vec![Value::Float(1e30)]).is_err(),
        "1e30 as i64 must fail at runtime"
    );
    assert_eq!(
        eval_call(&cast_i64, "f", vec![Value::Float(-3.9)]).unwrap(),
        Value::Int(-3)
    );
}

#[test]
fn pretty_f64_text_cleans_real_vc_goals() {
    use fang::vcgen_float::pretty_f64_text;

    let src = r#"
#[total]
pub fn bad_ulp(x: f64) -> bool
    ensures { result }
{
    x + 1.0 > x
}
"#;
    let checked = check_source(src).unwrap();
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(!rep.failures.is_empty());
    let pretty = pretty_f64_text(&rep.failures[0].vc.goal.to_string());
    assert!(
        !pretty.contains("__f64_"),
        "expected no internal __f64_ tokens in pretty goal, got: {}",
        pretty
    );
    assert!(
        pretty.contains("1.0") && pretty.contains("+"),
        "expected readable float goal, got: {}",
        pretty
    );
}
