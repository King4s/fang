/// Embedded verified Fang standard library modules (importable via `import "std/...";`).
pub fn lookup(path: &str) -> Option<&'static str> {
    match path {
        "std/core.fg" => Some(STD_CORE),
        "std/math.fg" => Some(STD_MATH),
        "std/option.fg" => Some(STD_OPTION),
        "std/slice.fg" => Some(STD_SLICE),
        "std/io.fg" => Some(STD_IO),
        "std/bits.fg" => Some(STD_BITS),
        "std/search.fg" => Some(STD_SEARCH),
        "std/stats.fg" => Some(STD_STATS),
        "std/ring.fg" => Some(STD_RING),
        "std/finance.fg" => Some(STD_FINANCE),
        "std/encoding.fg" => Some(STD_ENCODING),
        "std/fixed.fg" => Some(STD_FIXED),
        "std/crc.fg" => Some(STD_CRC),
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
        "std/bits.fg",
        "std/search.fg",
        "std/stats.fg",
        "std/ring.fg",
        "std/finance.fg",
        "std/encoding.fg",
        "std/fixed.fg",
        "std/crc.fg",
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

#[total]
pub fn slice_starts_with(buf: &[u8], prefix: &[u8]) -> bool {
    if prefix.len() > buf.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < prefix.len()
        invariant { i <= prefix.len() && prefix.len() <= buf.len() }
        decreases { prefix.len() - i }
    {
        if buf[i] != prefix[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[total]
pub fn slice_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant { i <= a.len() && a.len() == b.len() }
        decreases { a.len() - i }
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[total]
pub fn count_byte(buf: &[u8], target: u8) -> usize
    ensures { result <= buf.len() }
{
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() && count <= i }
        decreases { buf.len() - i }
    {
        if buf[i] == target {
            count = count + 1;
        }
        i = i + 1;
    }
    count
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

const STD_BITS: &str = r#"// Verified bit-manipulation helpers (Fang std/bits.fg)
#[total]
pub fn mask_u64(bits: u64) -> u64
    requires { bits < 64 }
{
    (1 as u64) << bits
}

#[total]
pub fn get_bit_u64(x: u64, bit: u64) -> bool
    requires { bit < 64 }
{
    ((x >> bit) & 1) != 0
}

#[total]
pub fn set_bit_u64(x: u64, bit: u64) -> u64
    requires { bit < 64 }
{
    x | ((1 as u64) << bit)
}

#[total]
pub fn clear_bit_u64(x: u64, bit: u64) -> u64
    requires { bit < 64 }
{
    x & (((1 as u64) << bit) ^ 18446744073709551615)
}

#[total]
pub fn is_power_of_two_u64(x: u64) -> bool {
    x > 0 && (x & (x - 1)) == 0
}
"#;

const STD_SEARCH: &str = r#"// Verified slice search helpers (Fang std/search.fg)
#[total]
pub fn find_i64(buf: &[i64], target: i64) -> usize
    ensures { result <= buf.len() }
{
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() }
        decreases { buf.len() - i }
    {
        if buf[i] == target {
            return i;
        }
        i = i + 1;
    }
    buf.len()
}

#[total]
pub fn count_eq_i64(buf: &[i64], target: i64) -> usize
    ensures { result <= buf.len() }
{
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() && count <= i }
        decreases { buf.len() - i }
    {
        if buf[i] == target {
            count = count + 1;
        }
        i = i + 1;
    }
    count
}

#[total]
pub fn binary_search_i64(buf: &[i64], target: i64) -> i64
    requires { buf.len() <= 1000000 }
    ensures { result >= -1 }
{
    let mut lo: usize = 0;
    let mut hi: usize = buf.len();
    while lo < hi
        invariant { lo <= hi && hi <= buf.len() }
        decreases { hi - lo }
    {
        let mid = lo + (hi - lo) / 2;
        if buf[mid] == target {
            return mid as i64;
        } else if buf[mid] < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    -1
}
"#;

const STD_STATS: &str = r#"// Verified slice statistics & normalization (Fang std/stats.fg)
#[total]
pub fn slice_min_i64(buf: &[i64]) -> i64
    requires { buf.len() > 0 }
{
    let mut best = buf[0];
    let mut i: usize = 1;
    while i < buf.len()
        invariant { i >= 1 && i <= buf.len() }
        decreases { buf.len() - i }
    {
        if buf[i] < best {
            best = buf[i];
        }
        i = i + 1;
    }
    best
}

#[total]
pub fn slice_max_i64(buf: &[i64]) -> i64
    requires { buf.len() > 0 }
{
    let mut best = buf[0];
    let mut i: usize = 1;
    while i < buf.len()
        invariant { i >= 1 && i <= buf.len() }
        decreases { buf.len() - i }
    {
        if buf[i] > best {
            best = buf[i];
        }
        i = i + 1;
    }
    best
}

#[total]
pub fn slice_clamp_all(buf: &mut [i64], lo: i64, hi: i64)
    requires { lo <= hi }
    ensures { forall k in 0..buf.len() { lo <= buf[k] && buf[k] <= hi } }
{
    for i in 0..buf.len()
        invariant { forall k in 0..i { lo <= buf[k] && buf[k] <= hi } }
    {
        if buf[i] < lo {
            buf[i] = lo;
        } else if buf[i] > hi {
            buf[i] = hi;
        }
    }
}
"#;

const STD_RING: &str = r#"// Verified ring-buffer helpers (Fang std/ring.fg)
#[total]
pub fn ring_next(idx: usize, cap: usize) -> usize
    requires { cap > 0 && idx < cap }
    ensures { result < cap }
{
    if idx + 1 == cap { 0 } else { idx + 1 }
}

#[total]
pub fn ring_prev(idx: usize, cap: usize) -> usize
    requires { cap > 0 && idx < cap }
    ensures { result < cap }
{
    if idx == 0 { cap - 1 } else { idx - 1 }
}

#[total]
pub fn ring_at_16(buf: &[i64], i: usize) -> i64
    requires { buf.len() == 16 }
{
    buf[i % 16]
}

#[total]
pub fn ring_distance(head: usize, tail: usize, cap: usize) -> usize
    requires { cap > 0 && head < cap && tail < cap }
    ensures { result < cap }
{
    if head >= tail { head - tail } else { (cap - tail) + head }
}
"#;

const STD_FINANCE: &str = r#"// Verified integer cents / basis-points finance helpers (Fang std/finance.fg)
#[total]
pub fn add_cents_i64(a: i64, b: i64) -> i64
    requires { a >= -1000000000000 && a <= 1000000000000 && b >= -1000000000000 && b <= 1000000000000 }
{
    a + b
}

#[total]
pub fn apply_bps_i64(amount: i64, bps: i64) -> i64
    requires { amount >= 0 && amount <= 1000000000 && bps >= 0 && bps <= 10000 }
    ensures { result >= 0 }
{
    (amount * bps) / 10000
}

#[total]
pub fn split_quota_i64(total: i64, parts: i64) -> i64
    requires { total >= 0 && parts > 0 }
    ensures { result >= 0 }
{
    total / parts
}

#[total]
pub fn split_remainder_i64(total: i64, parts: i64) -> i64
    requires { total >= 0 && parts > 0 }
    ensures { result >= 0 }
{
    total % parts
}
"#;

const STD_ENCODING: &str = r#"// Verified ASCII/hex and big-endian encoding helpers (Fang std/encoding.fg)
#[total]
pub fn is_ascii_digit(b: u8) -> bool {
    b >= 48 && b <= 57
}

#[total]
pub fn is_ascii_hex(b: u8) -> bool {
    (b >= 48 && b <= 57) || (b >= 65 && b <= 70) || (b >= 97 && b <= 102)
}

#[total]
pub fn hex_nibble_to_ascii(n: u8) -> u8
    requires { n < 16 }
    ensures { (result >= 48 && result <= 57) || (result >= 97 && result <= 102) }
{
    if n < 10 { 48 + n } else { 87 + n }
}

#[total]
pub fn pack_be_u16(hi: u8, lo: u8) -> u64
    ensures { result <= 65535 }
{
    (hi as u64) * 256 + (lo as u64)
}

#[total]
pub fn read_be_u16(buf: &[u8], off: usize) -> u64
    requires { off + 2 <= buf.len() }
    ensures { result <= 65535 }
{
    (buf[off] as u64) * 256 + (buf[off + 1] as u64)
}
"#;

const STD_FIXED: &str = r#"// Verified Q16.16 fixed-point arithmetic helpers (Fang std/fixed.fg)
#[total]
pub fn q16_from_int(x: i64) -> i64
    requires { x >= -32768 && x <= 32767 }
    ensures { result == x * 65536 }
{
    x * 65536
}

#[total]
pub fn q16_to_int(x: i64) -> i64 {
    x / 65536
}

#[total]
pub fn q16_add(a: i64, b: i64) -> i64
    requires { a >= -1000000000 && a <= 1000000000 && b >= -1000000000 && b <= 1000000000 }
{
    a + b
}

#[total]
pub fn q16_mul(a: i64, b: i64) -> i64
    requires { a >= -100000000 && a <= 100000000 && b >= -100000000 && b <= 100000000 }
{
    (a * b) / 65536
}

#[total]
pub fn q16_clamp(x: i64, lo: i64, hi: i64) -> i64
    requires { lo <= hi }
    ensures { lo <= result && result <= hi }
{
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}
"#;

const STD_CRC: &str = r#"// Verified checksum & CRC helpers (Fang std/crc.fg)
#[total]
pub fn fletcher16(buf: &[u8]) -> u64
    requires { buf.len() <= 4096 }
    ensures { result <= 65535 }
{
    let mut sum1: u64 = 0;
    let mut sum2: u64 = 0;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() && sum1 < 255 && sum2 < 255 }
        decreases { buf.len() - i }
    {
        sum1 = (sum1 + (buf[i] as u64)) % 255;
        sum2 = (sum2 + sum1) % 255;
        i = i + 1;
    }
    (sum2 * 256) + sum1
}

#[total]
pub fn crc8_xor_step(acc: u8, b: u8) -> u8 {
    let mut x: u8 = acc ^ b;
    let mut j: usize = 0;
    while j < 8
        invariant { j <= 8 }
        decreases { 8 - j }
    {
        if (x & 128) != 0 {
            x = ((x & 127) << 1) ^ 0x07;
        } else {
            x = (x & 127) << 1;
        }
        j = j + 1;
    }
    x
}

#[total]
pub fn crc8_slice(buf: &[u8]) -> u8
    requires { buf.len() <= 4096 }
{
    let mut crc: u8 = 0;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() }
        decreases { buf.len() - i }
    {
        crc = crc8_xor_step(crc, buf[i]);
        i = i + 1;
    }
    crc
}

#[total]
pub fn crc32_ieee_step(crc: u32, b: u8) -> u32 {
    let mut c: u32 = crc ^ (b as u32);
    let mut j: usize = 0;
    while j < 8
        invariant { j <= 8 }
        decreases { 8 - j }
    {
        if (c & 1) != 0 {
            c = (c >> 1) ^ 0xEDB88320;
        } else {
            c = c >> 1;
        }
        j = j + 1;
    }
    c
}

#[total]
pub fn crc32_ieee(buf: &[u8]) -> u32
    requires { buf.len() <= 65536 }
{
    let mut crc: u32 = 0xFFFFFFFF;
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() && buf.len() <= 65536 }
        decreases { buf.len() - i }
    {
        crc = crc32_ieee_step(crc, buf[i]);
        i = i + 1;
    }
    crc ^ 0xFFFFFFFF
}
"#;
