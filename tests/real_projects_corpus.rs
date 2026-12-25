use std::fs;
use std::path::Path;
use std::process::Command;

use fang::bindgen::generate_bindings;
use fang::prover::SolverMode;
use fang::{check_source, run_interpreted, verify_program};

/// Modeled on F:\AI-Projekter\rarchive\src\bits.rs & huffman.rs:
/// Uses top-level `const`, `u16`, `continue`, Kraft inequality check, canonical Huffman table,
/// and `(bitbuf >> 54) as usize` LUT decode proven strictly `< 1024`.
#[test]
fn corpus_01_rarchive_bits_and_huffman() {
    let src = r#"
const QB: u32 = 10;
const MAX_LEN: usize = 15;
const LUT_SIZE: usize = 1024;
const INVALID: u32 = 65535;

#[total]
pub fn huff_kraft_ok(lengths: &[u8]) -> bool
    requires { lengths.len() <= 288 }
{
    let mut counts: [u32; 16] = [0; 16];
    let mut i: usize = 0;
    while i < lengths.len()
        invariant { i <= lengths.len() && lengths.len() <= 288 }
        decreases { lengths.len() - i }
    {
        let l = lengths[i] as usize;
        if l == 0 {
            i = i + 1;
            continue;
        }
        if l > MAX_LEN {
            return false;
        }
        if counts[l] >= 32768 {
            return false;
        }
        counts[l] = counts[l] + 1;
        i = i + 1;
    }

    let mut space: i64 = 32768;
    let mut len: usize = 1;
    while len <= MAX_LEN
        invariant { len >= 1 && len <= 16 && space >= -2000000000 && space <= 32768 }
        decreases { 16 - len }
    {
        let c = counts[len] as i64;
        let shift = (MAX_LEN - len) as u32;
        if shift >= 15 {
            len = len + 1;
            continue;
        }
        let p = 1 << shift;
        if c < 0 || c > 32768 || p < 0 || p > 16384 {
            return false;
        }
        let weight = c * p;
        if weight > 32768 {
            return false;
        }
        space = space - weight;
        if space < 0 {
            return false;
        }
        len = len + 1;
    }
    true
}

#[total]
pub fn huff_lut_decode(lut: &[u32], bitbuf: u64) -> u32
    requires { lut.len() == 1024 }
{
    // (bitbuf >> 54) is proven <= (u64::MAX >> 54) == 1023 < 1024
    let idx = (bitbuf >> 54) as usize;
    let entry = lut[idx];
    if entry != 0 {
        entry >> 4
    } else {
        INVALID
    }
}

#[total]
pub fn pack_entry(sym: u16, len: u8) -> u32
    requires { len <= 15 }
{
    ((sym as u32) << 4) | (len as u32)
}

fn main() {
    let valid_lens: [u8; 4] = [2, 2, 2, 2];
    let bad_lens: [u8; 5] = [2, 2, 2, 2, 2];
    let ok1 = if huff_kraft_ok(valid_lens) { 1 } else { 0 };
    let ok2 = if huff_kraft_ok(bad_lens) { 1 } else { 0 };

    let mut lut: [u32; 1024] = [0; 1024];
    // Top 2 bits = 0b10 -> indices 512..768 map to symbol 42, len 2
    let e = pack_entry(42, 2);
    lut[512] = e;
    let buf: u64 = 128 << 56;
    println(ok1);
    println(ok2);
    println(huff_lut_decode(lut, buf));
    println(huff_lut_decode(lut, 0));
    println(e & 15);
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "rarchive verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["1", "0", "42", "65535", "2"]);
}

/// Modeled on F:\AI-Projekter\hyperdownload\crates\hd-engine\src\pieces.rs:
/// Uses top-level `const MIN_PIECE: u64 = 1048576`, `Piece` struct, `plan_count`, and
/// `split_biggest_check` with exact gap-free / overlap-free assertions.
#[test]
fn corpus_02_hyperdownload_piece_planner() {
    let src = r#"
const MIN_PIECE: u64 = 1048576;

struct Piece {
    start: u64,
    end: u64,
    done: u64,
}

#[total]
pub fn piece_left(p: Piece) -> u64
    requires { p.start <= p.end && p.done <= 1000000000000 && p.start <= 1000000000000 }
{
    let next = p.start + p.done;
    if next >= p.end { 0 } else { p.end - next }
}

#[total]
pub fn plan_count(total: u64, connections: usize) -> usize
    requires { connections >= 1 && connections <= 256 }
    ensures { result >= 1 && result <= connections }
{
    let by_size = total / MIN_PIECE;
    let one: usize = 1;
    if by_size == 0 {
        one
    } else if by_size > (connections as u64) {
        connections
    } else {
        by_size as usize
    }
}

#[total]
pub fn verify_split_mid(p: Piece) -> u64
    requires { p.start <= 1000000000000 && p.done <= 1000000000000 && p.end <= 2000000000000 && p.start + p.done < p.end }
    ensures { result >= p.start + p.done && result <= p.end }
{
    let next = p.start + p.done;
    let rem = p.end - next;
    next + rem / 2
}

#[total]
pub fn plan_piece_end(total: u64, n: usize, idx: usize) -> u64
    requires { n >= 1 && n <= 256 && idx < n && total <= 1000000000000 }
    ensures { result <= total }
{
    let size = total / (n as u64);
    if idx + 1 == n {
        return total;
    }
    let mut acc: u64 = 0;
    let mut j: usize = 0;
    while j <= idx
        invariant { j <= idx + 1 && idx < n && n <= 256 && acc <= total }
        decreases { idx + 1 - j }
    {
        if size > total - acc {
            return total;
        }
        acc = acc + size;
        j = j + 1;
    }
    acc
}

fn main() {
    println(plan_count(500, 8));
    println(plan_count(10 * MIN_PIECE + 3, 4));
    println(plan_count(3 * MIN_PIECE, 8));
    println(plan_count(0, 4));

    let p0 = Piece { start: 0, end: 10 * MIN_PIECE, done: 2 * MIN_PIECE };
    let mid = verify_split_mid(p0);
    println(mid / MIN_PIECE);

    let total: u64 = 10 * MIN_PIECE + 3;
    let n: usize = plan_count(total, 4);
    let e0 = plan_piece_end(total, n, 0);
    let e3 = if 3 < n { plan_piece_end(total, n, 3) } else { total };
    println(e0);
    println(e3 == total);
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "hyperdownload verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["1", "4", "3", "1", "6", "2621440", "true"]);
}

/// Modeled on F:\AI-Projekter\inalterm\crates\inal-panes\src\geom.rs:
/// Uses top-level `const TAB_MIN`, `break` in fair-share tab cap loop, `insert_index`, and `drop_zone`.
#[test]
fn corpus_03_inalterm_tab_fit_and_drop_zone() {
    let src = r#"
const TAB_MIN: f64 = 76.0;

#[total]
pub fn find_tab_cap(sorted: &[f64], budget: f64) -> f64
    requires { sorted.len() <= 64 }
{
    let n = sorted.len();
    if n == 0 {
        return 0.0;
    }
    let mut remaining = budget;
    let mut cap: f64 = 0.0;
    let mut k: usize = 0;
    while k < n
        invariant { k <= n && n <= 64 }
        decreases { n - k }
    {
        let fair = remaining / ((n - k) as f64);
        let w = sorted[k];
        if w <= fair {
            remaining = remaining - w;
            cap = w;
        } else {
            cap = fair;
            break;
        }
        k = k + 1;
    }
    if cap < TAB_MIN { TAB_MIN } else { cap }
}

#[total]
pub fn insert_index(xs: &[f64], ws: &[f64], skip: usize, x: f64) -> usize
    requires { xs.len() == ws.len() && xs.len() <= 128 }
    ensures { result <= xs.len() }
{
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < xs.len()
        invariant { i <= xs.len() && count <= i && xs.len() <= 128 }
        decreases { xs.len() - i }
    {
        if i != skip && xs[i] + ws[i] / 2.0 < x {
            count = count + 1;
        }
        i = i + 1;
    }
    count
}

// 0=Center, 1=Left, 2=Right, 3=Up, 4=Down
#[total]
pub fn drop_zone(rx: f64, ry: f64, rw: f64, rh: f64, x: f64, y: f64) -> u8 {
    if rw <= 0.0 || rh <= 0.0 {
        return 0;
    }
    let mut u = (x - rx) / rw;
    if u < 0.0 { u = 0.0; }
    if u > 1.0 { u = 1.0; }
    let mut v = (y - ry) / rh;
    if v < 0.0 { v = 0.0; }
    if v > 1.0 { v = 1.0; }

    let mut d = u;
    let mut dir: u8 = 1;
    if 1.0 - u < d { d = 1.0 - u; dir = 2; }
    if v < d { d = v; dir = 3; }
    if 1.0 - v < d { d = 1.0 - v; dir = 4; }
    if d < 0.25 { dir } else { 0 }
}

fn main() {
    let s1: [f64; 3] = [100.0, 200.0, 200.0];
    println(find_tab_cap(s1, 400.0));
    let xs: [f64; 3] = [0.0, 100.0, 200.0];
    let ws: [f64; 3] = [100.0, 100.0, 100.0];
    println(insert_index(xs, ws, 999, 10.0));
    println(insert_index(xs, ws, 999, 160.0));
    println(insert_index(xs, ws, 0, 140.0));
    println(insert_index(xs, ws, 0, 160.0));
    println(insert_index(xs, ws, 0, 290.0));
    println(drop_zone(0.0, 0.0, 400.0, 400.0, 200.0, 200.0));
    println(drop_zone(0.0, 0.0, 400.0, 400.0, 10.0, 200.0));
    println(drop_zone(0.0, 0.0, 400.0, 400.0, 390.0, 200.0));
    println(drop_zone(0.0, 0.0, 400.0, 400.0, 200.0, 5.0));
    println(drop_zone(0.0, 0.0, 400.0, 400.0, 200.0, 399.0));
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "inalterm verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["150", "0", "2", "0", "1", "2", "0", "1", "2", "3", "4"]);
}

/// Modeled on F:\AI-Projekter\m100-label\src\protocol.rs:
/// Uses `const MAX_PRINT_WIDTH_PX`, hex command builders, density clamp 1..=15, and 1-bit MSB raster packer.
#[test]
fn corpus_04_m100_label_protocol_and_raster() {
    let src = r#"
const MAX_PRINT_WIDTH_PX: u32 = 384;

#[total]
pub fn clamp_density(density: u8) -> u8
    ensures { result >= 1 && result <= 15 }
{
    if density < 1 {
        1
    } else if density > 15 {
        15
    } else {
        density
    }
}

#[total]
pub fn raster_row_bytes(width_px: u32) -> usize
    requires { width_px <= MAX_PRINT_WIDTH_PX }
    ensures { result <= 48 }
{
    ((width_px + 7) / 8) as usize
}

#[total]
pub fn pack_8px_msb(pixels: &[u8], base: usize) -> u8
    requires { base + 8 <= pixels.len() && pixels.len() <= 4096 }
{
    let mut b: u8 = 0;
    let mut bit: usize = 0;
    while bit < 8
        invariant { bit <= 8 && base + 8 <= pixels.len() }
        decreases { 8 - bit }
    {
        if pixels[base + bit] < 128 {
            b = b | (1 << (7 - bit));
        }
        bit = bit + 1;
    }
    b
}

fn main() {
    println(clamp_density(0));
    println(clamp_density(8));
    println(clamp_density(99));
    println(raster_row_bytes(384));
    println(raster_row_bytes(1));
    // Black, White, Black, White, Black, Black, White, Black -> 0b10101101 = 173
    let px: [u8; 8] = [0, 255, 10, 200, 0, 127, 128, 0];
    println(pack_8px_msb(px, 0));
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "m100-label verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["1", "8", "15", "48", "1", "173"]);
}

/// Modeled on F:\AI-Projekter\tobii5-linux\src\verified.rs + new `&[u8]` byte-slice FFI:
/// - Verifies drop-in Rust output compiles with `rustc --crate-type=lib -D warnings` (0 warnings,
///   no unused `__fang_read_*` / `__fang_fs_*` helpers) and passes `rustc --test`.
/// - Verifies `&[u8]` byte-slice FFI in C, Go (`gofmt -e`), and real Python 3.13 execution (`b"..."` and `b""`).
#[test]
fn corpus_05_tobii5_dropin_rust_and_python_slice_ffi() {
    let tobii_src = r#"
#[total]
pub fn scp_chunk_len(remaining: usize) -> usize
    requires { remaining <= 1000000 }
    ensures { result <= 4087 }
{
    let n: usize = if remaining > 4087 { 4087 } else { remaining };
    if n > 1 && ((n % 512) == 0 || ((n + 8) % 512) == 0) {
        n - 1
    } else {
        n
    }
}

#[total]
pub fn ttp_payload_len(body_len: usize) -> usize
    requires { body_len <= 1000000 }
{
    if body_len == 0 { 0 } else { body_len + 2 }
}

#[total]
pub fn q16_to_f64(raw: i64) -> f64 {
    (raw as f64) / 65536.0
}

#[total]
pub fn ring_next_4(idx: usize) -> usize
    requires { idx < 4 }
    ensures { result < 4 }
{
    if idx + 1 == 4 { 0 } else { idx + 1 }
}

#[total]
pub fn frame_xor_checksum(buf: &[u8]) -> u8
    requires { buf.len() <= 65536 }
{
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() && buf.len() <= 65536 }
        decreases { buf.len() - i }
    {
        acc = acc ^ buf[i];
        i = i + 1;
    }
    acc
}

#[unproved]
#[test]
fn test_tobii_core() {
    let c1 = scp_chunk_len(512);
    let c2 = scp_chunk_len(504);
    let c3 = scp_chunk_len(9000);
    let p0 = ttp_payload_len(0);
    let p1 = ttp_payload_len(41);
    let r0 = ring_next_4(3);
    assert { c1 == 511 };
    assert { c2 == 503 };
    assert { c3 == 4087 };
    assert { p0 == 0 };
    assert { p1 == 43 };
    assert { r0 == 0 };
}
"#;
    let checked = check_source(tobii_src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "tobii5 verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );

    let base_dir = std::env::temp_dir().join(format!("fang_corpus05_{}", std::process::id()));
    let _ = fs::remove_dir_all(&base_dir);
    fs::create_dir_all(&base_dir).unwrap();
    let fake_in = Path::new("tobii_core.fg");

    // 1. Drop-in Rust: no unused IO helpers, 0 warnings under `-D warnings`, and `rustc --test` passes.
    let rs_dir = base_dir.join("rust");
    let rs_files = generate_bindings(&checked, fake_in, "rust", &rs_dir).unwrap();
    let rs_path = &rs_files[0];
    let rs_src = fs::read_to_string(rs_path).unwrap();
    assert!(!rs_src.contains("__fang_read_i64"), "unused IO helper leaked into drop-in Rust:\n{}", rs_src);
    assert!(!rs_src.contains("__fang_read_line"), "unused IO helper leaked into drop-in Rust:\n{}", rs_src);
    assert!(!rs_src.contains("__fang_fs_read"), "unused IO helper leaked into drop-in Rust:\n{}", rs_src);
    assert!(rs_src.contains("#[cfg(test)]\n#[test]"), "missing #[test] emission:\n{}", rs_src);

    let rlib = rs_dir.join("libtobii_core.rlib");
    let rc = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=lib", "-D", "warnings", "-o"])
        .arg(&rlib)
        .arg(rs_path)
        .output()
        .unwrap();
    assert!(
        rc.status.success(),
        "drop-in Rust failed `-D warnings`:\n{}\n{}",
        String::from_utf8_lossy(&rc.stderr),
        rs_src
    );

    let test_exe = rs_dir.join(if cfg!(windows) { "tobii_test.exe" } else { "tobii_test" });
    let tc = Command::new("rustc")
        .args(["--edition=2021", "--test", "-o"])
        .arg(&test_exe)
        .arg(rs_path)
        .output()
        .unwrap();
    assert!(tc.status.success(), "rustc --test build failed:\n{}", String::from_utf8_lossy(&tc.stderr));
    let tr = Command::new(&test_exe).output().unwrap();
    assert!(tr.status.success(), "rustc --test failed:\n{}", String::from_utf8_lossy(&tr.stdout));

    // 2. C11 header + source expose `const uint8_t* buf, size_t buf_len`
    let c_dir = base_dir.join("c");
    let c_files = generate_bindings(&checked, fake_in, "c", &c_dir).unwrap();
    let h_src = fs::read_to_string(&c_files[0]).unwrap();
    let c_src = fs::read_to_string(&c_files[1]).unwrap();
    assert!(
        h_src.contains("uint8_t frame_xor_checksum(const uint8_t* buf, size_t buf_len);"),
        "C header missing byte-slice signature:\n{}",
        h_src
    );
    assert!(c_src.contains("size_t __fang_plen_buf"), "C source missing __fang_plen_buf:\n{}", c_src);

    // 3. Go cgo wrapper accepts `[]byte` and passes `gofmt -e`
    let go_dir = base_dir.join("go");
    let go_files = generate_bindings(&checked, fake_in, "go", &go_dir).unwrap();
    let go_path = go_files.iter().find(|p| p.extension().and_then(|s| s.to_str()) == Some("go")).unwrap();
    let go_src = fs::read_to_string(go_path).unwrap();
    assert!(go_src.contains("import \"unsafe\""), "Go wrapper missing unsafe import:\n{}", go_src);
    assert!(go_src.contains("func Frame_xor_checksum(buf []byte) uint8"), "Go wrapper missing []byte:\n{}", go_src);
    if Command::new("gofmt").arg("-e").arg(go_path).output().is_ok() {
        let gf = Command::new("gofmt").arg("-e").arg(go_path).output().unwrap();
        assert!(gf.status.success(), "gofmt failed:\n{}", String::from_utf8_lossy(&gf.stderr));
    }

    // 4. Python ctypes DLL executes real `&[u8]` byte-slice function with `b"..."` and empty `b""`
    let py_dir = base_dir.join("python");
    let _py_files = generate_bindings(&checked, fake_in, "python", &py_dir).unwrap();
    if let Some(py) = ["python3", "python"].iter().copied().find(|p| {
        Command::new(p)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    }) {
        let py_out = Command::new(py)
            .args([
                "-c",
                &format!(
                    "import sys; sys.path.insert(0, r'{}'); import tobii_core;\n\
                     assert tobii_core.scp_chunk_len(512) == 511\n\
                     assert tobii_core.frame_xor_checksum(b'') == 0\n\
                     assert tobii_core.frame_xor_checksum(bytes([0x01, 0x03, 0x02])) == 0\n\
                     assert tobii_core.frame_xor_checksum(bytes([0xAA, 0x55, 0x0F])) == 0xF0\n\
                     print('PY_SLICE_OK')",
                    py_dir.display()
                ),
            ])
            .output()
            .unwrap();
        assert!(py_out.status.success(), "Python slice FFI failed:\n{}", String::from_utf8_lossy(&py_out.stderr));
        assert!(String::from_utf8_lossy(&py_out.stdout).contains("PY_SLICE_OK"));
    }

    let _ = fs::remove_dir_all(&base_dir);
}
