use std::time::Instant;

use crate::json::JsonValue;
use crate::prover::SolverMode;
use crate::repair::repair_source;
use crate::witness::generate_witnesses;
use crate::{check_source, run_interpreted, verify_program};

pub const SCORECARD_SCHEMA: &str = "fang.scorecard/v1";
const FUZZ_SEED: u64 = 0xF4A6_2026_1221_0001;

#[derive(Debug, Clone)]
pub struct EvalScorecard {
    pub version: String,
    pub proof_passed: usize,
    pub proof_total: usize,
    pub proof_tasks: Vec<(String, bool)>,
    pub repair_passed: usize,
    pub repair_total: usize,
    pub witness_confirmed: usize,
    pub witness_total: usize,
    pub real_world_passed: usize,
    pub real_world_total: usize,
    pub fuzz_total: usize,
    pub fuzz_proved: usize,
    pub fuzz_rejected: usize,
    pub soundness_bugs: usize,
    pub cold_prove_us: u64,
    pub batch_ops_per_sec: u64,
    pub stdlib_modules: usize,
    pub mcp_tools: usize,
    pub bindgen_langs: usize,
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
}

/// Run the locked, deterministic Fang evaluation scorecard (same tasks and seed every version).
pub fn run_scorecard() -> EvalScorecard {
    let proof_suite = proof_tasks();
    let mut proof_results: Vec<(String, bool)> = Vec::with_capacity(proof_suite.len());
    let mut passing_core_checked = Vec::new();
    let mut proof_passed = 0usize;

    for (name, expect_ok, src) in &proof_suite {
        let ok = match check_source(src) {
            Ok(checked) => {
                let rep = verify_program(&checked, SolverMode::Builtin);
                let passed = if *expect_ok { rep.is_ok() } else { !rep.is_ok() };
                if passed && *expect_ok {
                    passing_core_checked.push(checked);
                }
                passed
            }
            Err(_) => false,
        };
        if ok {
            proof_passed += 1;
        }
        proof_results.push((name.to_string(), ok));
    }

    // Median cold-proof time across 5 identical runs of all passing core proof tasks.
    let mut timings_us = Vec::with_capacity(5);
    for _ in 0..5 {
        let t0 = Instant::now();
        for checked in &passing_core_checked {
            let _ = verify_program(checked, SolverMode::Builtin);
        }
        timings_us.push(t0.elapsed().as_micros() as u64);
    }
    timings_us.sort_unstable();
    let cold_prove_us = timings_us[timings_us.len() / 2];

    // Locked 15 auto-repair tasks (12 core + 3 frontier).
    let rep_suite = repair_tasks();
    let mut repair_passed = 0usize;
    for (_, src) in &rep_suite {
        let res = repair_source(src, SolverMode::Builtin);
        if res.repaired {
            if let Ok(checked) = check_source(&res.patched_source) {
                if verify_program(&checked, SolverMode::Builtin).is_ok() {
                    repair_passed += 1;
                }
            }
        }
    }

    // Locked 5 witness confirmation tasks.
    let wit_suite = witness_tasks();
    let mut witness_confirmed = 0usize;
    for (_, src) in &wit_suite {
        if let Ok(entries) = generate_witnesses(src, SolverMode::Builtin) {
            if entries.iter().any(|w| w.confirmed_runtime_bug) {
                witness_confirmed += 1;
            }
        }
    }

    // Locked 4 real-world systems tasks (packet parser, RLE, ledger, ASCII parse + sort).
    let rw_suite = real_world_tasks();
    let mut real_world_passed = 0usize;
    for (_, src) in &rw_suite {
        if let Ok(checked) = check_source(src) {
            if verify_program(&checked, SolverMode::Builtin).is_ok() {
                real_world_passed += 1;
            }
        }
    }

    // Locked 200-program deterministic soundness fuzz.
    let (fuzz_total, fuzz_proved, fuzz_rejected, soundness_bugs) = run_locked_fuzz();

    // Fixed 100-iteration in-process batch throughput benchmark.
    let sample_src = "pub fn inc(x: u8) -> u8 requires { x < 250 } { x + 1 }\n";
    let bt0 = Instant::now();
    for _ in 0..100 {
        if let Ok(checked) = check_source(sample_src) {
            let _ = verify_program(&checked, SolverMode::Builtin);
        }
    }
    let elapsed_us = bt0.elapsed().as_micros().max(1) as u64;
    let batch_ops_per_sec = (100u64 * 1_000_000u64) / elapsed_us;

    EvalScorecard {
        version: env!("CARGO_PKG_VERSION").to_string(),
        proof_passed,
        proof_total: proof_suite.len(),
        proof_tasks: proof_results,
        repair_passed,
        repair_total: rep_suite.len(),
        witness_confirmed,
        witness_total: wit_suite.len(),
        real_world_passed,
        real_world_total: rw_suite.len(),
        fuzz_total,
        fuzz_proved,
        fuzz_rejected,
        soundness_bugs,
        cold_prove_us,
        batch_ops_per_sec,
        stdlib_modules: crate::stdlib::list_modules().len(),
        mcp_tools: 13,
        bindgen_langs: 7,
    }
}

fn run_locked_fuzz() -> (usize, usize, usize, usize) {
    let mut rng = Rng(FUZZ_SEED);
    let total = 200usize;
    let mut proved = 0usize;
    let mut rejected = 0usize;
    let mut soundness_bugs = 0usize;

    for i in 0..total {
        let a = rng.range(-500, 500);
        let b = rng.range(-500, 500);
        let src = match i % 6 {
            0 => {
                if i % 2 == 0 {
                    format!(
                        "pub fn f(x: i64, y: i64) -> i64 requires {{ x >= -1000 && x <= 1000 && y >= -1000 && y <= 1000 }} {{ x + y }}\nfn main() {{ println(f({}, {})); }}",
                        a, b
                    )
                } else {
                    format!("pub fn f(x: u8) -> u8 {{ x + {} }}\nfn main() {{ println(f(250)); }}", (i % 20) + 1)
                }
            }
            1 => {
                if b != 0 && i % 2 == 0 {
                    format!(
                        "pub fn f(x: i64, y: i64) -> i64 requires {{ y > 0 && x >= -10000 && x <= 10000 }} {{ x / y }}\nfn main() {{ println(f({}, {})); }}",
                        a, b.abs().max(1)
                    )
                } else {
                    "pub fn f(x: i64, y: i64) -> i64 { x / y }\nfn main() { println(f(10, 0)); }".into()
                }
            }
            2 => {
                let sh = (rng.next() % 12) as i64;
                format!("pub fn f(x: u8) -> u8 {{ x << {} }}\nfn main() {{ println(f(3)); }}", sh)
            }
            3 => {
                let idx = rng.next() % 6;
                if i % 2 == 0 {
                    format!(
                        "pub fn f(buf: &[i64], k: usize) -> i64 requires {{ k < buf.len() }} {{ buf[k] }}\nfn main() {{ let d: [i64; 4] = [1, 2, 3, 4]; println(f(d, {})); }}",
                        idx % 4
                    )
                } else {
                    format!(
                        "pub fn f(buf: &[i64], k: usize) -> i64 {{ buf[k] }}\nfn main() {{ let d: [i64; 4] = [1, 2, 3, 4]; println(f(d, {})); }}",
                        idx
                    )
                }
            }
            4 => {
                let n = (rng.next() % 5) as usize;
                let mut pushes = String::new();
                for j in 0..n {
                    pushes.push_str(&format!("v.push({}); ", j as i64));
                }
                format!(
                    "pub fn f() -> i64 {{ let mut v: Vec<i64> = vec_new(); {}v.pop() }}\nfn main() {{ println(f()); }}",
                    pushes
                )
            }
            _ => {
                if i % 2 == 0 {
                    format!(
                        "pub fn f(x: f64, y: f64) -> f64 requires {{ x >= 0.0 && y != 0.0 }} {{ sqrt_f64(x) / y }}\nfn main() {{ println(f({}.0, {}.0)); }}",
                        a.abs() + 1, (b.abs() % 50) + 1
                    )
                } else {
                    "pub fn f(x: f64) -> f64 { sqrt_f64(x) }\nfn main() { println(f(-4.0)); }".into()
                }
            }
        };

        let Ok(checked) = check_source(&src) else {
            continue;
        };
        let rep = verify_program(&checked, SolverMode::Builtin);
        if rep.is_ok() {
            if run_interpreted(&src).is_err() {
                soundness_bugs += 1;
            }
            proved += 1;
        } else {
            rejected += 1;
        }
    }

    (total, proved, rejected, soundness_bugs)
}

fn proof_tasks() -> Vec<(&'static str, bool, &'static str)> {
    vec![
        // 16 core tasks
        ("u8_safe_inc", true, "pub fn f(x: u8) -> u8 requires { x < 255 } { x + 1 }"),
        ("i64_safe_div", true, "pub fn f(a: i64, b: i64) -> i64 requires { b != 0 && b != -1 && a > -9223372036854775807 } { a / b }"),
        ("slice_bounds", true, "pub fn f(buf: &[i64], k: usize) -> i64 requires { k < buf.len() } { buf[k] }"),
        ("u64_shift_bounds", true, "pub fn f(x: u64, s: u64) -> u64 requires { s < 64 } { x << s }"),
        ("midpoint_no_overflow", true, "pub fn f(lo: usize, hi: usize) -> usize requires { lo < hi } ensures { lo <= result && result < hi } { lo + (hi - lo) / 2 }"),
        ("ring_buffer_mod_16", true, "pub fn f(buf: &[i64], i: usize) -> i64 requires { buf.len() == 16 } { buf[i % 16] }"),
        ("const_div_bound", true, "pub fn f(x: u8) -> u8 ensures { result <= 25 } { x / 10 }"),
        ("f64_div_and_sqrt", true, "pub fn f(x: f64, y: f64) -> f64 requires { x >= 0.0 && y != 0.0 } { sqrt_f64(x) / y }"),
        ("vec_push_pop_index", true, "pub fn f() -> i64 { let mut v: Vec<i64> = vec_new(); v.push(10); v.push(32); let last = v.pop(); v[0] + last }"),
        ("result_try_propagation", true, "enum Res { Ok(i64), Err(i64) }\nfn inner(x: i64) -> Res { if x > 100 || x < -100 { return Res::Err(1); } Res::Ok(x + 1) }\npub fn f(x: i64) -> Res { let a = inner(x)?; inner(a) }"),
        ("enum_exhaustive_match", true, "enum Opt { None, Some(i64) }\npub fn f(o: Opt) -> i64 { match o { Opt::Some(v) => v, Opt::None => 0 } }"),
        ("for_loop_forall_fill", true, "pub fn f(buf: &mut [i64], v: i64) ensures { forall k in 0..buf.len() { buf[k] == v } } { for i in 0..buf.len() invariant { forall k in 0..i { buf[k] == v } } { buf[i] = v; } }"),
        ("mccarthy_store_select", true, "pub fn f(buf: &mut [i64], v: i64) requires { buf.len() > 2 } ensures { buf[1] == v } { buf[1] = v; }"),
        ("interval_mul_bounds", true, "pub fn f(a: u32, b: u32) -> u32 requires { a <= 1000 && b <= 1000 } { a * b }"),
        ("total_binary_search", true, "#[total]\npub fn f(buf: &[i64], t: i64) -> i64 requires { buf.len() <= 1000000 } ensures { result >= -1 } { let mut lo: usize = 0; let mut hi: usize = buf.len(); while lo < hi invariant { lo <= hi && hi <= buf.len() } decreases { hi - lo } { let m = lo + (hi - lo) / 2; if buf[m] == t { return m as i64; } else if buf[m] < t { lo = m + 1; } else { hi = m; } } -1 }"),
        ("reject_unguarded_div", false, "pub fn f(x: i64, y: i64) -> i64 { x / y }"),
        // 4 locked frontier tasks (hard challenges for future versions)
        ("frontier_square_nonneg", true, "pub fn f(x: i64) -> i64 requires { x >= -1000 && x <= 1000 } ensures { result >= 0 } { x * x }"),
        ("frontier_short_circuit_and", true, "pub fn f(x: u64) -> bool { x > 0 && (x & (x - 1)) == 0 }"),
        ("frontier_var_mod_bounds", true, "pub fn f(buf: &[i64], i: usize) -> i64 requires { buf.len() > 0 } { buf[i % buf.len()] }"),
        ("frontier_forall_swap_order", true, "pub fn f(buf: &mut [i64], i: usize, j: usize) requires { i < buf.len() && j < buf.len() && buf[i] > buf[j] } ensures { buf[i] < buf[j] } { let t = buf[i]; buf[i] = buf[j]; buf[j] = t; }"),
    ]
}

fn repair_tasks() -> Vec<(&'static str, &'static str)> {
    vec![
        // 12 core repair tasks
        ("u8_overflow", "pub fn f(x: u8) -> u8 { x + 7 }"),
        ("i64_div", "pub fn f(a: i64, b: i64) -> i64 { a / b }"),
        ("slice_bounds", "pub fn f(buf: &[i64], k: usize) -> i64 { buf[k] }"),
        ("shift_u8", "pub fn f(x: u8, s: usize) -> u8 { x << s }"),
        ("sqrt_f64", "pub fn f(x: f64) -> f64 { sqrt_f64(x) }"),
        ("f64_div", "pub fn f(a: f64, b: f64) -> f64 { a / b }"),
        ("cast_u8", "pub fn f(x: i64) -> u8 { x as u8 }"),
        ("rev_sub_u8", "pub fn f(x: u8) -> u8 { 100 - x }"),
        ("caller_pre", "pub fn h(d: i64) -> i64 requires { d != 0 && d != -1 } { 100 / d }\npub fn c(d: i64) -> i64 { h(d) }"),
        ("u32_mul", "pub fn f(a: u32, b: u32) -> u32 { a * b }"),
        ("unary_neg", "pub fn f(x: i64) -> i64 { -x }"),
        ("compound_sqrt_div", "pub fn f(x: f64, y: f64) -> f64 { sqrt_f64(x) / y }"),
        // 3 locked frontier repair tasks
        ("frontier_offset_index", "pub fn f(buf: &[i64], i: usize) -> i64 { buf[i + 1] }"),
        ("frontier_expr_divisor", "pub fn f(a: i64, b: i64) -> i64 { a / (b + 1) }"),
        ("frontier_missing_decreases", "#[total]\npub fn f(n: i64) -> i64 requires { n >= 0 } { let mut i: i64 = 0; while i < n invariant { i >= 0 && i <= n } { i = i + 1; } i }"),
    ]
}

fn witness_tasks() -> Vec<(&'static str, &'static str)> {
    vec![
        ("u8_overflow", "pub fn f(x: u8) -> u8 { x + 1 }"),
        ("i64_div_zero", "pub fn f(a: i64, b: i64) -> i64 { a / b }"),
        ("slice_oob", "pub fn f(buf: &[i64], k: usize) -> i64 { buf[k] }"),
        ("sqrt_neg", "pub fn f(x: f64) -> f64 { sqrt_f64(x) }"),
        ("u8_underflow", "pub fn f(x: u8) -> u8 { x - 1 }"),
    ]
}

fn real_world_tasks() -> Vec<(&'static str, &'static str)> {
    vec![
        ("rw_packet_parser", "struct Pkt { ver: u8, kind: u8, len: usize, csum: u32 }\nenum PktRes { Ok(Pkt), Err(u8) }\n#[total]\npub fn parse(buf: &[u8]) -> PktRes { if buf.len() < 6 { return PktRes::Err(1); } if buf[0] != 0xFA || buf[1] != 0x47 { return PktRes::Err(2); } let plen = (buf[4] as usize) * 256 + (buf[5] as usize); if plen > 65535 || 6 + plen > buf.len() { return PktRes::Err(3); } let mut sum: u32 = 0; let mut i: usize = 0; while i < plen invariant { i <= plen && 6 + plen <= buf.len() && sum <= 65535 } decreases { plen - i } { sum = (sum + (buf[6 + i] as u32)) & 0xFFFF; i = i + 1; } PktRes::Ok(Pkt { ver: buf[2], kind: buf[3], len: plen, csum: sum }) }"),
        ("rw_rle_encode", "#[total]\npub fn rle(src: &[u8]) -> Vec<u8> requires { src.len() <= 10000 } { let mut out: Vec<u8> = vec_new(); let mut i: usize = 0; while i < src.len() invariant { i <= src.len() } decreases { src.len() - i } { let val = src[i]; let mut run: usize = 1; while i + run < src.len() && run < 255 && src[i + run] == val invariant { run >= 1 && run <= 255 && i + run <= src.len() } decreases { 255 - run } { run = run + 1; } out.push(run as u8); out.push(val); i = i + run; } out }"),
        ("rw_ledger", "struct Ledger { a: i64, b: i64, tx: u64 }\nenum LRes { Ok(Ledger), Err(i64) }\n#[total]\npub fn xfer(l: Ledger, amt: i64) -> LRes requires { l.a >= 0 && l.a <= 1000000000 && l.b >= 0 && l.b <= 1000000000 && l.tx < 1000000000 } { if amt <= 0 { return LRes::Err(1); } if amt > l.a { return LRes::Err(2); } let n = Ledger { a: l.a - amt, b: l.b + amt, tx: l.tx + 1 }; assert { n.a + n.b == l.a + l.b }; LRes::Ok(n) }"),
        ("rw_parse_sort", "enum URes { Ok(u64), Err(u8) }\n#[total]\npub fn parse_u64(buf: &[u8], s: usize, e: usize) -> URes requires { s <= e && e <= buf.len() } { if s == e { return URes::Err(1); } let mut acc: u64 = 0; let mut i: usize = s; while i < e invariant { i >= s && i <= e && e <= buf.len() } decreases { e - i } { let ch = buf[i]; if ch < 48 || ch > 57 { return URes::Err(2); } let d = (ch - 48) as u64; if acc > (18446744073709551615 - d) / 10 { return URes::Err(3); } acc = acc * 10 + d; i = i + 1; } URes::Ok(acc) }\n#[total]\npub fn sort(buf: &mut [i64]) requires { buf.len() <= 10000 } { if buf.len() < 2 { return; } let mut i: usize = 1; while i < buf.len() invariant { i >= 1 && i <= buf.len() } decreases { buf.len() - i } { let key = buf[i]; let mut j: usize = i; while j > 0 && buf[j - 1] > key invariant { j <= i && i < buf.len() } decreases { j } { buf[j] = buf[j - 1]; j = j - 1; } buf[j] = key; i = i + 1; } }"),
    ]
}

pub fn scorecard_to_json(sc: &EvalScorecard) -> JsonValue {
    let tasks = sc
        .proof_tasks
        .iter()
        .map(|(k, v)| (k.as_str(), JsonValue::Bool(*v)))
        .collect();
    JsonValue::obj(vec![
        ("schema", JsonValue::Str(SCORECARD_SCHEMA.into())),
        ("version", JsonValue::Str(sc.version.clone())),
        ("proof_passed", JsonValue::Int(sc.proof_passed as i64)),
        ("proof_total", JsonValue::Int(sc.proof_total as i64)),
        ("repair_passed", JsonValue::Int(sc.repair_passed as i64)),
        ("repair_total", JsonValue::Int(sc.repair_total as i64)),
        ("witness_confirmed", JsonValue::Int(sc.witness_confirmed as i64)),
        ("witness_total", JsonValue::Int(sc.witness_total as i64)),
        ("real_world_passed", JsonValue::Int(sc.real_world_passed as i64)),
        ("real_world_total", JsonValue::Int(sc.real_world_total as i64)),
        ("fuzz_total", JsonValue::Int(sc.fuzz_total as i64)),
        ("fuzz_proved", JsonValue::Int(sc.fuzz_proved as i64)),
        ("fuzz_rejected", JsonValue::Int(sc.fuzz_rejected as i64)),
        ("soundness_bugs", JsonValue::Int(sc.soundness_bugs as i64)),
        ("cold_prove_us", JsonValue::Int(sc.cold_prove_us as i64)),
        ("batch_ops_per_sec", JsonValue::Int(sc.batch_ops_per_sec as i64)),
        ("stdlib_modules", JsonValue::Int(sc.stdlib_modules as i64)),
        ("mcp_tools", JsonValue::Int(sc.mcp_tools as i64)),
        ("bindgen_langs", JsonValue::Int(sc.bindgen_langs as i64)),
        ("proof_tasks", JsonValue::obj(tasks)),
    ])
}

fn get_i64(v: &JsonValue, key: &str) -> Option<i64> {
    match v.get(key) {
        Some(JsonValue::Int(n)) => Some(*n),
        _ => None,
    }
}

pub fn format_scorecard_text(sc: &EvalScorecard, prev: Option<&JsonValue>) -> String {
    let mut out = String::new();
    let header = match prev.and_then(|p| p.get("version")).and_then(|v| v.as_str()) {
        Some(pv) => format!("Fang Scorecard: {} vs. {}\n", sc.version, pv),
        None => format!("Fang Scorecard: {} (baseline)\n", sc.version),
    };
    out.push_str(&header);

    let row = |label: &str, cur: i64, key: &str, suffix: &str, out: &mut String| {
        if let Some(p) = prev.and_then(|pv| get_i64(pv, key)) {
            let delta = cur - p;
            let sign = if delta > 0 { "+" } else { "" };
            out.push_str(&format!(
                "  {:<20} {}{} -> {}{} ({}{})\n",
                label, p, suffix, cur, suffix, sign, delta
            ));
        } else {
            out.push_str(&format!("  {:<20} {}{}\n", label, cur, suffix));
        }
    };

    row("Proof tasks:", sc.proof_passed as i64, "proof_passed", &format!("/{}", sc.proof_total), &mut out);
    row("Auto-repair:", sc.repair_passed as i64, "repair_passed", &format!("/{}", sc.repair_total), &mut out);
    row("Witness confirmed:", sc.witness_confirmed as i64, "witness_confirmed", &format!("/{}", sc.witness_total), &mut out);
    row("Real-world tasks:", sc.real_world_passed as i64, "real_world_passed", &format!("/{}", sc.real_world_total), &mut out);
    row("Soundness bugs:", sc.soundness_bugs as i64, "soundness_bugs", "", &mut out);
    row("Fuzz proved:", sc.fuzz_proved as i64, "fuzz_proved", &format!("/{}", sc.fuzz_total), &mut out);
    row("Cold prove median:", sc.cold_prove_us as i64, "cold_prove_us", " us", &mut out);
    row("Batch throughput:", sc.batch_ops_per_sec as i64, "batch_ops_per_sec", " ops/s", &mut out);
    row("Stdlib modules:", sc.stdlib_modules as i64, "stdlib_modules", "", &mut out);
    row("MCP tools:", sc.mcp_tools as i64, "mcp_tools", "", &mut out);
    row("Bindgen targets:", sc.bindgen_langs as i64, "bindgen_langs", "", &mut out);

    // Show newly flipped proof tasks when comparing.
    if let Some(pt) = prev.and_then(|p| p.get("proof_tasks")) {
        for (name, cur_ok) in &sc.proof_tasks {
            if let Some(prev_ok) = pt.get(name).and_then(|v| v.as_bool()) {
                if prev_ok != *cur_ok {
                    let tag = if *cur_ok { "NEW PASS" } else { "REGRESSED" };
                    out.push_str(&format!("  [{}] {}\n", tag, name));
                }
            }
        }
    }
    out
}
