use std::fs;
use std::path::Path;
use std::process::Command;

use fang::bindgen::generate_bindings;
use fang::prover::SolverMode;
use fang::{check_source, verify_program};

#[test]
fn stage9_bindgen_all_7_targets_end_to_end() {
    let src = r#"
#[total]
pub fn safe_add_i64(a: i64, b: i64) -> i64
    requires { a >= -1000000 && a <= 1000000 && b >= -1000000 && b <= 1000000 }
    ensures { result == a + b }
{
    a + b
}

#[total]
pub fn clamp_u8(x: u8, lo: u8, hi: u8) -> u8
    requires { lo <= hi }
    ensures { result >= lo && result <= hi }
{
    if x < lo {
        return lo;
    }
    if x > hi {
        return hi;
    }
    x
}

#[total]
pub fn sum_to_u64(n: u64) -> u64
    requires { n <= 10000 }
{
    let mut i: u64 = 0;
    let mut acc: u64 = 0;
    while i < n
        invariant { i <= n && n <= 10000 && acc <= i * 10000 }
        decreases { n - i }
    {
        i = i + 1;
        acc = acc + i;
    }
    acc
}

#[total]
pub fn is_in_range(x: i64, lo: i64, hi: i64) -> bool
    requires { lo <= hi }
{
    x >= lo && x <= hi
}

#[total]
pub fn avg_f64(a: f64, b: f64) -> f64
    requires { a >= -1000.0 && a <= 1000.0 && b >= -1000.0 && b <= 1000.0 }
{
    (a + b) / 2.0
}

#[total]
pub fn select_i64(flag: bool, a: i64, b: i64) -> i64 {
    if flag {
        a
    } else {
        b
    }
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "bindgen module verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );

    let base_dir = std::env::temp_dir().join(format!("fang_g09_bindgen_{}", std::process::id()));
    let _ = fs::remove_dir_all(&base_dir);
    fs::create_dir_all(&base_dir).unwrap();
    let fake_input = Path::new("mathlib.fg");

    // 1. Rust: generate, compile as lib, link and execute a real test binary.
    let rs_dir = base_dir.join("rust");
    let rs_files = generate_bindings(&checked, fake_input, "rust", &rs_dir).unwrap();
    let rs_path = rs_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("rs")).unwrap();
    let rlib_path = rs_dir.join("libmathlib.rlib");
    let out = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=lib", "--crate-name=mathlib", "-o"])
        .arg(&rlib_path)
        .arg(rs_path)
        .output()
        .expect("rustc must be available");
    assert!(
        out.status.success(),
        "generated Rust lib failed to compile:\n{}\n{}",
        String::from_utf8_lossy(&out.stderr),
        fs::read_to_string(rs_path).unwrap()
    );

    let harness_rs = rs_dir.join("harness.rs");
    let harness_exe = rs_dir.join(if cfg!(windows) { "harness.exe" } else { "harness" });
    fs::write(
        &harness_rs,
        r#"
extern crate mathlib;
fn main() {
    assert_eq!(mathlib::safe_add_i64(19, 23), 42);
    assert_eq!(mathlib::safe_add_i64(-10, 4), -6);
    assert_eq!(mathlib::clamp_u8(5, 10, 20), 10);
    assert_eq!(mathlib::clamp_u8(15, 10, 20), 15);
    assert_eq!(mathlib::clamp_u8(200, 10, 20), 20);
    assert_eq!(mathlib::sum_to_u64(10), 55);
    assert!(mathlib::is_in_range(5, 1, 10));
    assert!(!mathlib::is_in_range(11, 1, 10));
    assert!((mathlib::avg_f64(3.0, 5.0) - 4.0).abs() < 1e-9);
    assert_eq!(mathlib::select_i64(true, 11, 22), 11);
    assert_eq!(mathlib::select_i64(false, 11, 22), 22);
    println!("RUST_OK");
}
"#,
    )
    .unwrap();
    let h_build = Command::new("rustc")
        .args(["--edition=2021", "--extern"])
        .arg(format!("mathlib={}", rlib_path.display()))
        .arg("-o")
        .arg(&harness_exe)
        .arg(&harness_rs)
        .output()
        .unwrap();
    assert!(h_build.status.success(), "Rust harness compile failed: {}", String::from_utf8_lossy(&h_build.stderr));
    let h_run = Command::new(&harness_exe).output().unwrap();
    assert!(h_run.status.success());
    assert!(String::from_utf8_lossy(&h_run.stdout).contains("RUST_OK"));

    // 2. C11: verify header prototypes & proper C control flow (no ternary stub for if-stmt).
    let c_dir = base_dir.join("c");
    let c_files = generate_bindings(&checked, fake_input, "c", &c_dir).unwrap();
    let h_src = fs::read_to_string(c_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("h")).unwrap()).unwrap();
    let c_src = fs::read_to_string(c_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("c")).unwrap()).unwrap();
    assert!(h_src.contains("int64_t safe_add_i64(int64_t a, int64_t b);"), "h:\n{}", h_src);
    assert!(h_src.contains("uint8_t clamp_u8(uint8_t x, uint8_t lo, uint8_t hi);"), "h:\n{}", h_src);
    assert!(h_src.contains("uint64_t sum_to_u64(uint64_t n);"), "h:\n{}", h_src);
    assert!(h_src.contains("bool is_in_range(int64_t x, int64_t lo, int64_t hi);"), "h:\n{}", h_src);
    assert!(h_src.contains("double avg_f64(double a, double b);"), "h:\n{}", h_src);
    assert!(c_src.contains("if (") && c_src.contains("return __fang_p_lo;"), "C11 backend dropped if-statement control flow:\n{}", c_src);
    assert!(c_src.contains("while ("), "C11 backend missing while loop:\n{}", c_src);

    // Optional real C compile if gcc/clang is installed
    for cc in ["gcc", "clang"] {
        if Command::new(cc).arg("--version").output().is_ok() {
            let obj = c_dir.join("mathlib.o");
            let c_path = c_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("c")).unwrap();
            let co = Command::new(cc).args(["-std=c11", "-Wall", "-Wextra", "-c", "-o"]).arg(&obj).arg(c_path).output().unwrap();
            assert!(co.status.success(), "{} failed:\n{}", cc, String::from_utf8_lossy(&co.stderr));
            break;
        }
    }

    // 3. TypeScript + WASM32
    let ts_dir = base_dir.join("ts");
    let ts_files = generate_bindings(&checked, fake_input, "ts", &ts_dir).unwrap();
    let ts_wasm = fs::read(ts_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("wasm")).unwrap()).unwrap();
    assert_eq!(&ts_wasm[0..4], b"\0asm", "TS wasm missing magic header");
    let ts_src = fs::read_to_string(ts_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("ts")).unwrap()).unwrap();
    assert!(ts_src.contains("export interface MathlibExports"));
    assert!(ts_src.contains("safe_add_i64(a: bigint, b: bigint): bigint;"), "ts:\n{}", ts_src);
    assert!(ts_src.contains("clamp_u8(x: number, lo: number, hi: number): number;"));
    assert!(ts_src.contains("avg_f64(a: number, b: number): number;"));
    assert!(ts_src.contains("export async function loadMathlib"));

    // 4. JavaScript ES module + WASM32 + .d.ts (and real Node.js execution!)
    let js_dir = base_dir.join("js");
    let js_files = generate_bindings(&checked, fake_input, "js", &js_dir).unwrap();
    let js_wasm_path = js_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("wasm")).unwrap();
    let js_mjs_path = js_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("mjs")).unwrap();
    let js_dts_path = js_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("ts")).unwrap();
    assert_eq!(&fs::read(js_wasm_path).unwrap()[0..4], b"\0asm");
    let mjs_src = fs::read_to_string(js_mjs_path).unwrap();
    let dts_src = fs::read_to_string(js_dts_path).unwrap();
    assert!(mjs_src.contains("export async function loadMathlib"));
    assert!(dts_src.contains("export interface MathlibExports"));
    if Command::new("node").arg("--version").output().is_ok() {
        let mjs_url = format!("file:///{}", js_mjs_path.display().to_string().replace('\\', "/"));
        let wasm_fs = js_wasm_path.display().to_string().replace('\\', "/");
        let script = format!(
            "import fs from 'node:fs'; import {{ loadMathlib }} from '{mjs}';\n\
             const bytes = fs.readFileSync('{wasm}');\n\
             const lib = await loadMathlib(bytes);\n\
             if (lib.safe_add_i64(19n, 23n) !== 42n) throw new Error('add');\n\
             if (lib.clamp_u8(5, 10, 20) !== 10) throw new Error('clamp lo');\n\
             if (lib.clamp_u8(200, 10, 20) !== 20) throw new Error('clamp hi');\n\
             if (lib.sum_to_u64(10n) !== 55n) throw new Error('sum');\n\
             if (lib.is_in_range(5n, 1n, 10n) !== true) throw new Error('range true');\n\
             if (lib.is_in_range(11n, 1n, 10n) !== false) throw new Error('range false');\n\
             if (Math.abs(lib.avg_f64(3.0, 5.0) - 4.0) > 1e-9) throw new Error('avg');\n\
             if (lib.select_i64(1, 11n, 22n) !== 11n) throw new Error('select true');\n\
             if (lib.select_i64(0, 11n, 22n) !== 22n) throw new Error('select false');\n\
             console.log('NODE_WASM_OK');",
            mjs = mjs_url,
            wasm = wasm_fs
        );
        let no = Command::new("node").args(["--input-type=module", "-e", &script]).output().unwrap();
        assert!(no.status.success(), "Node WASM test failed:\n{}", String::from_utf8_lossy(&no.stderr));
        assert!(String::from_utf8_lossy(&no.stdout).contains("NODE_WASM_OK"));
    }

    // 5. Python ctypes + compiled cdylib (and real Python execution!)
    let py_dir = base_dir.join("python");
    let py_files = generate_bindings(&checked, fake_input, "python", &py_dir).unwrap();
    let py_path = py_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("py")).unwrap();
    let py_src = fs::read_to_string(py_path).unwrap();
    assert!(py_src.contains("def safe_add_i64(a, b):"));
    assert!(py_src.contains("ctypes.c_double"));
    if let Some(py) = ["python3", "python"].iter().copied().find(|p| {
        Command::new(p)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    }) {
        let py_check = Command::new(py)
            .args([
                "-c",
                &format!(
                    "import sys; sys.path.insert(0, r'{}'); import mathlib;\n\
                     assert mathlib.safe_add_i64(19, 23) == 42\n\
                     assert mathlib.clamp_u8(5, 10, 20) == 10\n\
                     assert mathlib.clamp_u8(200, 10, 20) == 20\n\
                     assert mathlib.sum_to_u64(10) == 55\n\
                     assert mathlib.is_in_range(5, 1, 10) is True\n\
                     assert mathlib.is_in_range(11, 1, 10) is False\n\
                     assert abs(mathlib.avg_f64(3.0, 5.0) - 4.0) < 1e-9\n\
                     assert mathlib.select_i64(True, 11, 22) == 11\n\
                     assert mathlib.select_i64(False, 11, 22) == 22\n\
                     print('PY_OK')",
                    py_dir.display()
                ),
            ])
            .output()
            .unwrap();
        assert!(py_check.status.success(), "Python ctypes test failed:\n{}", String::from_utf8_lossy(&py_check.stderr));
        assert!(String::from_utf8_lossy(&py_check.stdout).contains("PY_OK"));
    }

    // 6. Go cgo wrapper + header + C source (and real gofmt syntax check!)
    let go_dir = base_dir.join("go");
    let go_files = generate_bindings(&checked, fake_input, "go", &go_dir).unwrap();
    let go_path = go_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("go")).unwrap();
    let go_src = fs::read_to_string(go_path).unwrap();
    assert!(go_src.contains("#include \"mathlib.h\""));
    assert!(go_src.contains("func Safe_add_i64(a int64, b int64) int64"));
    assert!(go_src.contains("func Avg_f64(a float64, b float64) float64"));
    if Command::new("gofmt").arg("-e").arg(go_path).output().is_ok() {
        let gf = Command::new("gofmt").arg("-e").arg(go_path).output().unwrap();
        assert!(gf.status.success(), "gofmt syntax check failed:\n{}", String::from_utf8_lossy(&gf.stderr));
    }

    // 7. LLM tool schema JSON
    let sc_dir = base_dir.join("schema");
    let sc_files = generate_bindings(&checked, fake_input, "schema", &sc_dir).unwrap();
    let sc_src = fs::read_to_string(&sc_files[0]).unwrap();
    assert!(sc_src.contains("\"schema\":\"fang.tool-schema/v1\""), "schema:\n{}", sc_src);
    assert!(sc_src.contains("\"module\":\"mathlib\""));
    assert!(sc_src.contains("\"name\":\"safe_add_i64\""));
    assert!(sc_src.contains("\"name\":\"clamp_u8\""));
    assert!(sc_src.contains("\"name\":\"sum_to_u64\""));
    assert!(sc_src.contains("\"name\":\"is_in_range\""));
    assert!(sc_src.contains("\"name\":\"avg_f64\""));
    assert!(sc_src.contains("\"type\":\"number\""));
    assert!(sc_src.contains("\"type\":\"boolean\""));
    assert!(sc_src.contains("\"type\":\"integer\""));

    let _ = fs::remove_dir_all(&base_dir);
}
