/// Embedded verified Fang standard library modules (importable via `import "std/...";`).
pub fn lookup(path: &str) -> Option<&'static str> {
    match path {
        "std/core.fg" => Some(STD_CORE),
        "std/math.fg" => Some(STD_MATH),
        "std/option.fg" => Some(STD_OPTION),
        "std/slice.fg" => Some(STD_SLICE),
        "std/io.fg" => Some(STD_IO),
        "std/ui.fg" => Some(STD_UI),
        _ => None,
    }
}

pub fn list_modules() -> &'static [&'static str] {
    &[
        "std/core.fg",
        "std/math.fg",
        "std/option.fg",
        "std/slice.fg",
        "std/io.fg",
        "std/ui.fg",
    ]
}

const STD_CORE: &str = r#"// Generic core enums (Fang std/core.fg)
pub enum Option<T> {
    None,
    Some(T),
}

pub enum Result<T, E> {
    Ok(T),
    Err(E),
}
"#;

const STD_MATH: &str = r#"// Verified standard math helpers (Fang std/math.fg)
#[total]
pub fn min_i64(a: i64, b: i64) -> i64
    ensures { result <= a && result <= b && (result == a || result == b) }
{
    if a < b { a } else { b }
}

#[total]
pub fn max_i64(a: i64, b: i64) -> i64
    ensures { result >= a && result >= b && (result == a || result == b) }
{
    if a > b { a } else { b }
}

#[total]
pub fn clamp_i64(x: i64, lo: i64, hi: i64) -> i64
    requires { lo <= hi }
    ensures { lo <= result && result <= hi }
{
    let a = max_i64(x, lo);
    min_i64(a, hi)
}

#[total]
pub fn abs_i64(x: i64) -> i64
    requires { x > -9223372036854775807 }
    ensures { result >= 0 }
{
    if x < 0 { 0 - x } else { x }
}

#[total]
pub fn midpoint_usize(lo: usize, hi: usize) -> usize
    requires { lo < hi }
    ensures { lo <= result && result < hi }
{
    lo + (hi - lo) / 2
}

#[total]
pub fn safe_div_f64(a: f64, b: f64) -> f64
    requires { b != 0.0 }
{
    a / b
}
"#;

const STD_OPTION: &str = r#"// Verified Option enums and helpers (Fang std/option.fg)
pub enum OptionI64 {
    None,
    Some(i64),
}

pub enum OptionUsize {
    None,
    Some(usize),
}

#[total]
pub fn unwrap_or_i64(opt: OptionI64, fallback: i64) -> i64 {
    match opt {
        OptionI64::Some(v) => v,
        OptionI64::None => fallback,
    }
}

#[total]
pub fn is_some_i64(opt: OptionI64) -> bool {
    match opt {
        OptionI64::Some(_) => true,
        OptionI64::None => false,
    }
}

#[total]
pub fn unwrap_or_usize(opt: OptionUsize, fallback: usize) -> usize {
    match opt {
        OptionUsize::Some(v) => v,
        OptionUsize::None => fallback,
    }
}
"#;

const STD_SLICE: &str = r#"// Verified slice helpers (Fang std/slice.fg)
#[total]
pub fn slice_at_i64(buf: &[i64], index: usize) -> i64
    requires { index < buf.len() }
{
    buf[index]
}

#[total]
pub fn slice_fill_i64(buf: &mut [i64], value: i64)
    ensures { forall k in 0..buf.len() { buf[k] == value } }
{
    for i in 0..buf.len()
        invariant { forall k in 0..i { buf[k] == value } }
    {
        buf[i] = value;
    }
}
"#;

const STD_IO: &str = r#"// Safe I/O wrappers (Fang std/io.fg)
// Built-ins available directly:
//   read_i64() -> i64
//   read_line() -> String
//   fs_read(path: &str) -> String
//   fs_write(path: &str, data: &str) -> bool
pub fn save_text(path: &str, content: &str) -> bool {
    fs_write(path, content)
}
"#;

const STD_UI: &str = r#"// Simple cross-platform UI report/window helper (Fang std/ui.fg)
// Writes a self-contained modern HTML view using built-in `ui_write_html`.
pub fn render_report_html(path: &str, title: &str, body: &str) -> bool {
    ui_write_html(path, title, body)
}
"#;
