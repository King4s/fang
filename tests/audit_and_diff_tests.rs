use std::path::Path;

use fang::audit::{audit_program, diff_contracts};
use fang::prover::SolverMode;
use fang::{check_file, check_source};

#[test]
fn audit_detects_trusted_unproved_assume_vacuous_and_trivial_ensures() {
    let clean_src = r#"
#[total]
pub fn inc(x: u8) -> u8
    requires { x < 200 }
    ensures { result == x + 1 }
{
    x + 1
}
"#;
    let clean = check_source(clean_src).expect("typecheck clean");
    let crep = audit_program(&clean, SolverMode::Builtin);
    assert!(crep.is_clean(), "clean program flagged: {}", crep.to_json().to_json());
    assert!(crep.is_strict_clean(), "clean program not strict clean: {}", crep.to_json().to_json());

    let shady_src = r#"
#[trusted]
pub fn t_fn(x: i64) -> i64 { x }

#[unproved]
pub fn u_fn(x: i64) -> i64 { x }

pub fn a_fn(x: i64) -> i64
    requires { x > 0 }
{
    if x > 1 {
        assume { x > 10 };
    }
    x
}

#[total]
pub fn vac_fn(x: i64) -> i64
    requires { x > 10 && x < 5 }
    ensures { result == 999 }
{
    0
}

#[total]
pub fn triv_fn(x: i64) -> i64
    ensures { true }
{
    x
}
"#;
    let shady = check_source(shady_src).expect("typecheck shady");
    let srep = audit_program(&shady, SolverMode::Builtin);
    assert!(!srep.is_clean());
    assert_eq!(srep.trusted_fns, vec!["t_fn"]);
    assert_eq!(srep.unproved_fns, vec!["u_fn"]);
    assert_eq!(srep.assume_sites.len(), 1);
    assert_eq!(srep.assume_sites[0].function, "a_fn");
    assert_eq!(srep.vacuous_requires, vec!["vac_fn"]);
    assert_eq!(srep.trivial_ensures, vec!["triv_fn"]);
    assert!(srep.non_total_pub.contains(&"a_fn".to_string()));
    assert!(srep.missing_ensures.contains(&"a_fn".to_string()));
}

#[test]
fn contract_diff_catches_weakened_ensures_strengthened_requires_and_escape_hatches() {
    let old_src = r#"
#[total]
pub fn clamp(x: i64) -> i64
    requires { x >= 0 && x < 100 }
    ensures { result >= 0 && result <= 100 }
{
    x
}

#[total]
pub fn helper(n: u32) -> u32
    ensures { result == n }
{
    n
}
"#;
    let new_src = r#"
#[total]
pub fn clamp(x: i64) -> i64
    requires { x >= 0 && x < 50 }
    ensures { result >= 0 }
{
    assume { x >= 0 };
    x
}

#[trusted]
pub fn helper(n: u32) -> u32
    ensures { result == n }
{
    n
}
"#;
    let old = check_source(old_src).expect("old");
    let new = check_source(new_src).expect("new");
    let diff = diff_contracts(&old, &new, SolverMode::Builtin);
    assert!(diff.has_regressions());
    let kinds: Vec<&str> = diff.regressions.iter().map(|r| r.kind.as_str()).collect();
    assert!(kinds.contains(&"strengthened_requires"), "got {:?}", kinds);
    assert!(kinds.contains(&"weakened_ensures"), "got {:?}", kinds);
    assert!(kinds.contains(&"added_assume"), "got {:?}", kinds);
    assert!(kinds.contains(&"dropped_total"), "got {:?}", kinds);
    assert!(kinds.contains(&"added_trusted"), "got {:?}", kinds);
}

#[test]
fn contract_diff_allows_stronger_ensures_weaker_requires_and_param_rename() {
    let old_src = r#"
#[total]
pub fn inc(x: i64) -> i64
    requires { x >= 0 && x < 50 }
    ensures { result >= 0 }
{
    x + 1
}
"#;
    let new_src = r#"
#[total]
pub fn inc(val: i64) -> i64
    requires { val >= 0 && val < 100 }
    ensures { result >= 1 && result <= 100 }
{
    val + 1
}
"#;
    let old = check_source(old_src).expect("old");
    let new = check_source(new_src).expect("new");
    let diff = diff_contracts(&old, &new, SolverMode::Builtin);
    assert!(
        !diff.has_regressions(),
        "unexpected regressions: {}",
        diff.to_json().to_json()
    );
}

#[test]
fn audit_passes_cleanly_on_self_hosted_fang_kernels() {
    let (_, checked) = check_file(Path::new("fang_core/self_hosted.fg")).expect("self_hosted");
    let rep = audit_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_clean(),
        "self_hosted.fg audit should be clean: {}",
        rep.to_json().to_json()
    );
}
