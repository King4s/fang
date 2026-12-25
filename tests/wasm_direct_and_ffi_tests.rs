use std::fs;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use fang::backend_wasm::compile_to_wasm_bytes;
use fang::bindgen::generate_bindings;
use fang::prover::SolverMode;
use fang::{check_source, verify_program};

fn tmp_dir(tag: &str) -> std::path::PathBuf {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let d = std::env::temp_dir().join(format!("fang_wasm_ffi_{}_{}", tag, nanos));
    fs::create_dir_all(&d).expect("mkdir");
    d
}

#[test]
fn direct_wasm_and_js_bindgen_with_bytes_and_structs() {
    let src = r#"
pub struct Point {
    x: i32,
    y: i32,
}

#[total]
pub fn add_i64(a: i64, b: i64) -> i64
    requires { a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000 }
{
    a + b
}

#[total]
pub fn sum_bytes(buf: &[u8]) -> u32
    requires { buf.len() <= 256 }
    ensures { result <= 65280 }
{
    let mut s: u32 = 0;
    for b in buf
        invariant { s <= 65280 }
    {
        if s <= 65025 {
            s = s + (b as u32);
        }
    }
    s
}

#[total]
pub fn manhattan(p: Point) -> i32
    requires { p.x >= 0 && p.x <= 1000 && p.y >= 0 && p.y <= 1000 }
    ensures { result >= 0 }
{
    p.x + p.y
}

#[total]
pub fn shift_point(p: Point, dx: i32, dy: i32) -> Point
    requires { p.x >= 0 && p.x <= 100 && p.y >= 0 && p.y <= 100 && dx >= 0 && dx <= 100 && dy >= 0 && dy <= 100 }
{
    Point { x: p.x + dx, y: p.y + dy }
}
"#;
    let checked = check_source(src).expect("typecheck");
    let report = verify_program(&checked, SolverMode::Builtin);
    assert!(report.is_ok(), "verify failed: {:?}", report.failures);

    // 1. Direct WASM compilation without rustc
    let wasm = compile_to_wasm_bytes(&checked).expect("direct wasm compile");
    assert_eq!(&wasm[0..4], b"\0asm");

    // 2. Bindgen JS (uses WasmDirectBackend automatically!) + C + TS
    let dir = tmp_dir("js");
    let fg_path = dir.join("geom.fg");
    fs::write(&fg_path, src).unwrap();
    let js_files = generate_bindings(&checked, &fg_path, "js", &dir).expect("bindgen js");
    assert!(js_files.iter().any(|p| p.extension().and_then(|s| s.to_str()) == Some("mjs")));
    let ts_files = generate_bindings(&checked, &fg_path, "ts", &dir).expect("bindgen ts");
    let ts_text = fs::read_to_string(&ts_files[1]).unwrap();
    assert!(ts_text.contains("export interface Point"));
    assert!(ts_text.contains("Uint8Array"));

    let c_files = generate_bindings(&checked, &fg_path, "c", &dir).expect("bindgen c");
    let hdr = fs::read_to_string(&c_files[0]).unwrap();
    assert!(hdr.contains("typedef struct {"));
    assert!(hdr.contains("Point"));

    // 3. Execute generated JS/WASM module live in Node.js
    let runner = dir.join("run.mjs");
    fs::write(
        &runner,
        r#"
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { loadGeom } from './geom.mjs';

const bytes = fs.readFileSync(new URL('./geom.wasm', import.meta.url));
const mod = await loadGeom(bytes);
assert.equal(mod.add_i64(40n, 2n), 42n);
assert.equal(mod.sum_bytes(new Uint8Array([10, 20, 30, 40])), 100);
assert.equal(mod.sum_bytes(new Uint8Array([])), 0);
assert.equal(mod.manhattan({ x: 3, y: 4 }), 7);
const p2 = mod.shift_point({ x: 10, y: 20 }, 5, 6);
assert.deepEqual(p2, { x: 15, y: 26 });
console.log('NODE_OK');
"#,
    )
    .unwrap();
    let out = Command::new("node")
        .arg(&runner)
        .output()
        .expect("run node");
    assert!(
        out.status.success(),
        "node failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("NODE_OK"));

    // 4. Python ctypes.Structure end-to-end test
    let py_dir = tmp_dir("py");
    let _py_files = generate_bindings(&checked, &fg_path, "python", &py_dir).expect("bindgen python");
    let py_test = py_dir.join("run.py");
    fs::write(
        &py_test,
        r#"
import geom
assert geom.add_i64(19, 23) == 42
assert geom.sum_bytes(b"\x01\x02\x03\x04") == 10
p = geom.Point(x=3, y=7)
assert geom.manhattan(p) == 10
p2 = geom.shift_point(p, 4, 5)
assert (p2.x, p2.y) == (7, 12)
print("PY_OK")
"#,
    )
    .unwrap();
    let py = ["python3", "python"]
        .iter()
        .copied()
        .find(|p| {
            Command::new(p)
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        })
        .expect("python3 or python not found on PATH");
    let py_out = Command::new(py)
        .arg(&py_test)
        .output()
        .expect("run python");
    assert!(
        py_out.status.success(),
        "python failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("PY_OK"));

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&py_dir);
}
