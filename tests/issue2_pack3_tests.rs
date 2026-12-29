use fang::backend::{Backend, CodegenOptions, RustNativeBackend, TargetSpec};
use fang::backend_c::CBackend;
use fang::interp::{eval_call, Value};
use fang::prover::SolverMode;
use fang::{check_source, verify_program};
use std::fs;
use std::process::Command;

fn run_native(src: &str, tag: &str) -> Vec<String> {
    let checked = check_source(src).expect("typecheck");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "verification failed: {:?}", vrep.failures);
    let dir = std::env::temp_dir().join(format!("fang_pack3_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let ext = TargetSpec::Native.default_extension();
    let exe = dir.join(if ext.is_empty() { "bin".into() } else { format!("bin.{}", ext) });
    let art = RustNativeBackend
        .build(
            &checked,
            &CodegenOptions { target: TargetSpec::Native, release: false, verified: true, emit_rs: None, output_path: exe },
        )
        .expect("rust native build");
    let out = Command::new(&art.output_path).output().expect("run binary");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let _ = fs::remove_dir_all(&dir);
    String::from_utf8_lossy(&out.stdout).lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect()
}

#[test]
fn issue2_idea10_generic_functions_verify_and_run() {
    let src = "\
        enum Option<T> { Some(T), None }\n\n\
        #[total]\n\
        pub fn id<T>(a: T) -> T\n\
            ensures { result == a }\n\
        { a }\n\n\
        #[total]\n\
        pub fn first<T, U>(a: T, b: U) -> T\n\
            ensures { result == a }\n\
        { a }\n\n\
        #[total]\n\
        pub fn wrap_some<T>(x: T) -> Option<T> {\n\
            Option::Some(x)\n\
        }\n\n\
        pub fn main() {\n\
            let n: i64 = id(42);\n\
            let b: bool = id(true);\n\
            let f: i64 = first(7, b);\n\
            let w: Option<i64> = wrap_some(n);\n\
            let v: i64 = match w { Option::Some(k) => k, Option::None => 0 };\n\
            println(n);\n\
            println(f);\n\
            println(v);\n\
        }\n";
    let checked = check_source(src).expect("generic fns must typecheck");
    assert!(verify_program(&checked, SolverMode::Builtin).is_ok());
    let out = run_native(src, "generics");
    assert_eq!(out, vec!["42", "7", "42"]);

    // Verify C11 emits cleanly on scalar generic functions.
    let c_prog = "#[total] pub fn id<T>(a: T) -> T ensures { result == a } { a }\n\
                  pub fn main() { println(id(9)); }\n";
    let c_checked = check_source(c_prog).expect("c generic typecheck");
    assert!(verify_program(&c_checked, SolverMode::Builtin).is_ok());
    let c_src = CBackend::try_emit_source(&c_checked, false).expect("C11 emit generic fn");
    assert!(c_src.contains("id__i64"));
}

#[test]
fn issue2_idea9_general_mut_ref_scalar_and_struct() {
    let src = "\
        struct Point { x: i64, y: i64 }\n\n\
        #[total]\n\
        pub fn inc_val(p: &mut i64)\n\
            requires { *p < 1000 }\n\
            ensures { *p == old(*p) + 1 }\n\
        {\n\
            *p = *p + 1;\n\
        }\n\n\
        #[total]\n\
        pub fn translate(p: &mut Point, dx: i64, dy: i64)\n\
            requires { p.x >= -100 && p.x <= 100 && p.y >= -100 && p.y <= 100 && dx >= -10 && dx <= 10 && dy >= -10 && dy <= 10 }\n\
            ensures { p.x == old(p.x) + dx && p.y == old(p.y) + dy }\n\
        {\n\
            p.x = p.x + dx;\n\
            p.y = p.y + dy;\n\
        }\n\n\
        #[total]\n\
        pub fn run_all() -> i64\n\
            ensures { result == 16 }\n\
        {\n\
            let mut n: i64 = 5;\n\
            inc_val(&mut n);\n\
            let mut pt = Point { x: 3, y: 4 };\n\
            translate(&mut pt, 2, 1);\n\
            n + pt.x + pt.y\n\
        }\n\n\
        pub fn main() {\n\
            println(run_all());\n\
        }\n";
    let checked = check_source(src).expect("&mut T must typecheck");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "&mut T failed proof: {:?}", vrep.failures);
    assert_eq!(eval_call(&checked, "run_all", vec![]).unwrap(), Value::Int(16));
    assert_eq!(run_native(src, "mutref"), vec!["16"]);

    // Verify C11 emission supports `&mut T` and `&mut Struct`.
    let c_src = CBackend::try_emit_source(&checked, false).expect("C11 emit &mut T");
    assert!(c_src.contains("->"));

    // Borrow checker must reject aliasing `&mut x, &mut x` (E0261).
    let alias = "fn take_two(a: &mut i64, b: &mut i64) { *a = 1; *b = 2; }\n\
                 pub fn bad() { let mut x: i64 = 0; take_two(&mut x, &mut x); }\n";
    let alias_errs = check_source(alias).expect_err("mutable aliasing must fail");
    assert!(alias_errs.iter().any(|d| d.code == "E0261"), "{:?}", alias_errs);

    // Taking `&mut` of immutable variable must fail (E0207).
    let imm = "fn inc(p: &mut i64) { *p = 1; }\n\
               pub fn bad() { let x: i64 = 0; inc(&mut x); }\n";
    let imm_errs = check_source(imm).expect_err("immutable &mut must fail");
    assert!(imm_errs.iter().any(|d| d.code == "E0207"), "{:?}", imm_errs);
}

#[test]
fn issue2_alpha_renaming_shadowing_parity() {
    let src = "\
        #[total]\n\
        pub fn shadowed(x: i64) -> i64\n\
            requires { x >= 0 && x <= 100 }\n\
            ensures { result == x + 15 }\n\
        {\n\
            let y: i64 = x + 5;\n\
            let z: i64 = if y > 0 {\n\
                let y: i64 = y + 10;\n\
                y\n\
            } else {\n\
                y\n\
            };\n\
            let _unused: i64 = y;\n\
            z\n\
        }\n\n\
        pub fn main() {\n\
            println(shadowed(10));\n\
        }\n";
    let checked = check_source(src).expect("shadowed must typecheck");
    let vrep = verify_program(&checked, SolverMode::Builtin);
    assert!(vrep.is_ok(), "shadowed failed proof: {:?}", vrep.failures);
    assert_eq!(eval_call(&checked, "shadowed", vec![Value::Int(10)]).unwrap(), Value::Int(25));
    assert_eq!(run_native(src, "shadow"), vec!["25"]);
}
