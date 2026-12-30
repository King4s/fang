# Fang

[![CI](https://github.com/King4s/fang/actions/workflows/ci.yml/badge.svg)](https://github.com/King4s/fang/actions/workflows/ci.yml)
[![Docs & Live Data](https://img.shields.io/badge/docs%20%26%20data-GitHub%20Pages-2ea44f.svg)](https://king4s.github.io/fang/)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-0-brightgreen.svg)](Cargo.toml)
[![Platforms](https://img.shields.io/badge/platforms-Windows%20%7C%20Linux%20%7C%20macOS%20%7C%20WASM32-lightgrey.svg)](#installation--quick-start)

> **Public Technical Docs & Live Test Data:** [king4s.github.io/fang](https://king4s.github.io/fang/) · [`llms.txt`](https://king4s.github.io/fang/llms.txt) · [`llms-full.txt`](https://king4s.github.io/fang/llms-full.txt) · [`data/scorecard.json`](https://king4s.github.io/fang/data/scorecard.json) · [`docs/TECHNICAL_SPEC.md`](docs/TECHNICAL_SPEC.md) · [`docs/TESTS.md`](docs/TESTS.md)

**Fang** is a **100% headless, zero-GUI, zero-dependency** verified systems language built for **AI agents** across **Windows, Linux, macOS, and WebAssembly**. Inspired by [Anthropic's Rattle](https://github.com/anthropics/rattle), it lets any AI model or pipeline write, auto-repair, formally prove, certify with SHA-256, and export `.fg` modules to **C, TypeScript, JS/WASM, Python, Go, Rust, or LLM tool schemas**.

> **Versioning:** Fang uses date-and-time CalVer (`YYYY.M.D+HHMM`, e.g., `2026.12.30+1513`).

## Example

```rust
#[total]
pub fn clamp(x: i64, lo: i64, hi: i64) -> i64
    requires { lo <= hi }
    ensures { lo <= result && result <= hi }
{
    if x < lo {
        return lo;
    }
    if x > hi {
        return hi;
    }
    x
}
```

```bash
fang check examples/clamp.fg --cache --format json   # formal verification + counterexamples
fang repair my_fn.fg --apply --format json           # synthesize & prove missing preconditions
fang cert examples/clamp.fg -o clamp.cert.json       # tamper-evident SHA-256 proof certificate
fang port selftest --format json                     # 10-scenario anti-cheat porting gate selftest
fang llm-eval demo --format json                     # 4-bucket LLM Verification-Gap benchmark demo
fang rattle audit ./my-rattle-crate --format sarif   # audit Anthropic Rattle (.rt) + AnTT (.antt) projects
fang rattle convert math.rt --verify -o math.fg      # convert .rt -> .fg and verify with Fang SMT
fang bindgen examples/clamp.fg --lang js -o dist/js  # export ES module + .wasm + .d.ts
```

## Benchmarks & Locked Scorecard

Measured by `fang eval` against the locked suite in [`benchmarks/history.jsonl`](benchmarks/history.jsonl):

| Metric | Baseline (`2026.12.21+0314`) | Current (`2026.12.25+2035`) | Change |
|---|---:|---:|---:|
| Median cold proof time (`cold_prove_us`) | 5,504 us | **1,797 us** | **-67.4%** |
| Batch throughput (`batch_ops_per_sec`) | 79,491 ops/s | **197,628 ops/s** | **+148.6%** |
| Core proof suite | 20 / 20 | **20 / 20** | Locked |
| Auto-repair suite | 15 / 15 | **15 / 15** | Locked |
| Real-world suite | 4 / 4 | **4 / 4** | Locked |
| Executable witnesses | 5 / 5 | **5 / 5** | Locked |
| Differential soundness fuzzers | 0 bugs (after `f64` fix) | **0 bugs across 2,700+ programs** | 200 locked + 500 + 2,000 + `f64` regression suite |
| Embedded stdlib modules | 10 | **13** | +3 |
| MCP stdio tools | 12 | **13** | +1 |
| Cross-language `bindgen` targets | 7 | **7** | C, TS, JS/WASM, Python, Go, Rust, JSON |

## Verified Real-World Systems Gauntlet

Every stage below is written in `#[total]` Fang, formally verified with `verify_program`, and executed against real inputs in `tests/` (**200 tests across 50 test files**, including 10 soundness/adversarial regression suites for Reports 1–9, `issue2_pack2_tests.rs` & `issue2_pack3_tests.rs`, `usage_report_improvements_tests.rs` with the [`examples/grid_snap_js_py/`](examples/grid_snap_js_py/) JS/Python 4,003-value integration suite, `float_soundness`, `adversarial_soundness`, the 4-way `specgap` differential soundness fuzzer, and Anthropic Rattle `.rt` / AnTT `.antt` interop — see [`docs/TESTS.md`](docs/TESTS.md) for the full 200-test catalog):

> **Soundness notice (`2026.12.26+1319`):** Earlier versions had soundness bugs in `f64` verification (prior to `2026.12.25+2035`), integer/array VC generation (16 cases in `Fang-raport-2`), `LiftCtx` quantifier-ID collisions, direct WASM `let`-shadowing, 9 harder cases in Issue #1 (`Report 3`), and 8 assignment-order/`str_len` cases in Issue #3 (`Report 4`). In Issue #4 (`Report 5`), ~10,000 random differential trials found **0 false proofs**. In Issue #5 (`Report 6`), 4,000+4,000 random trials and 800 WASM trials found **0 false proofs / 0 mismatches**; `2026.12.25+2330` rewrote the C11 backend to hoist statements. In Issue #6 (`Report 7`), 3,000 random C11 trials and 1,200+2,000 prover trials found **0 failures / 0 mismatches**; `2026.12.25+2345` hardened C11 `u64` loops, `%.17g`, `--unproved` bounds/div-zero/shift/`sqrt_f64` checks, and struct/enum equality. **`2026.12.26+1319` fixes [Issue #7 (Report 8)](https://github.com/King4s/fang/issues/7):** C11 strict left-to-right operand materialization for effectful operands (proved & `--unproved`), UB-free `--unproved` integer overflow/negation checks (`+`, `-`, `*`, `-MIN`), full C11 internal symbol prefixing (`__fang_ty_`, `__fang_f_`, `__fang_u_`, `__fang_c_`, `__fang_fn_`), `bindgen --lang c` exported-name validation + keyword parameter escaping, and `&'static str` emission in Rust structs/enums (`tests/report8_c11_soundness.rs`). All reports are locked in regression tests with live Z3 verification in Ubuntu CI. Thanks to **Tomasz Brodzikowski ([@tomasznonspam-sketch](https://github.com/tomasznonspam-sketch))** for all independent audits and Issue #2 suggestions. Please re-verify prior modules and regenerate proof certificates (`fang cert --verify --reprove`). For exact fixed-point arithmetic proofs, use `std/fixed.fg`.

| Stage | Test File | What It Verifies |
|---:|---|---|
| 1 | [`tests/gauntlet_01_json.rs`](tests/gauntlet_01_json.rs) | Iterative JSON parser/validator (`Result`/`?`, `[u8; 64]` stack, nested objects/arrays/escapes) |
| 2 | [`tests/gauntlet_02_http.rs`](tests/gauntlet_02_http.rs) | Bounds-safe HTTP/1.1 request parser (methods, paths, headers, overflow-safe `Content-Length`) |
| 3 | [`tests/gauntlet_03_base64.rs`](tests/gauntlet_03_base64.rs) | Base64 encoder & decoder with padding, exact `"SGVsbG8h"` check, and roundtrips |
| 4 | [`tests/gauntlet_04_sha256.rs`](tests/gauntlet_04_sha256.rs) | Pure-Fang SHA-256 matching all 8/8 NIST `"abc"` words in both interpreter and native binary |
| 5 | [`tests/gauntlet_05_lz77.rs`](tests/gauntlet_05_lz77.rs) | LZ77 sliding-window compressor/decompressor with real compression and byte-exact roundtrip |
| 6 | [`tests/gauntlet_06_minheap.rs`](tests/gauntlet_06_minheap.rs) | Min-heap priority queue (`is_min_heap`, `heap_push`, `heap_pop_min`) sorting data cleanly |
| 7 | [`tests/gauntlet_07_vm.rs`](tests/gauntlet_07_vm.rs) | 8-opcode stack bytecode VM with stack bounds, overflow guards, and fuel termination |
| 8 | [`tests/gauntlet_08_glob.rs`](tests/gauntlet_08_glob.rs) | ReDoS-proof O(P×T) dynamic-programming glob matcher (`*`, `?`, literals, `[bool; 65]`) |
| 9 | [`tests/gauntlet_09_bindgen_e2e.rs`](tests/gauntlet_09_bindgen_e2e.rs) | End-to-end `fang bindgen` across all 7 targets (compiled/executed in `rustc`, Node.js, Python 3, `gofmt`) |
| 10 | [`tests/gauntlet_10_fuzz2000.rs`](tests/gauntlet_10_fuzz2000.rs) | 2,000-program deterministic differential soundness fuzzer over 16 language categories (0 bugs) |
| 11 | [`tests/gauntlet_11_jwt.rs`](tests/gauntlet_11_jwt.rs) | Verified HS256 JWT policy/base64url/framing kernels (`examples/jwt_hs256_core.fg`, 58/58 VCs) tested against all **224/224** `CuKhoi/provenjwt` attack cases (165 tokens + 59 key sets) |

### Self-Hosted Kernels, Real-Projects Corpus & AI-Broker Policy Kernel

- [`fang_core/self_hosted.fg`](fang_core/self_hosted.fg) → [`src/self_hosted.rs`](src/self_hosted.rs) (`fang_core/self_hosted.cert.json`) — **Fang for Fang**: 7 formally verified `#[total] #[pure] #[no_alloc] #[no_recursion]` kernels (`65/65 VCs` in 27 ms, **7/7 `ONE-LINER`**, **0 surviving mutants**) generated by Fang itself and called directly inside `src/update.rs` and `src/backend_wasm.rs`.
- [`tests/real_projects_corpus.rs`](tests/real_projects_corpus.rs) — 5 verified end-to-end cores modeled on real Rust systems projects (`const`, `u16`/`i16`, `break`/`continue`, constant mask/shift prover bounds, `&[u8]` FFI, and drop-in zero-warning Rust via `rustc -D warnings`).
- [`examples/ai_broker_policy.fg`](examples/ai_broker_policy.fg) + [`tests/ai_broker_policy_test.rs`](tests/ai_broker_policy_test.rs) — formally verified AI-broker validation & delivery state-machine kernel (idempotency key validation, self-send/TTL/reply-depth bounds, terminal-state immutability, safe push-target gate, Fletcher-16 checksum) certified with SHA-256 and exported to Rust, C11, Go, and Python `ctypes`.

### Bare-Metal Showcase: 2012 128 MB ARMv6 NAS (Zero-Libc `svc #0` + Fang)

Real hardware proof on a fanless 2012 **MitraStar STG-212** (Oxford OX820 dual-core ARMv6K, 128 MB RAM, **no VFP/NEON**, Debian 12 `armel`) — **393/393 VCs proved in 48 ms** across 4 SHA-256-certified Fang kernels in [`examples/nas_stg212/`](examples/nas_stg212/) with **zero feature loss**:

| Tool | Original Debian | Rust+Fang (static musl) | C11+Fang (glibc) | **Zero-Libc ARMv6K `svc #0` + Fang** |
|---|---:|---:|---:|---:|
| **`nas-guard`** | `smartd`+`cron` (`1,684 KB`) | `417 KB` bin / `392 KB` RSS | `17.6 KB` bin / `648 KB` RSS* | **`12.2 KB` static / `4 KB` RSS** |
| **`nas-discover`** | Python `wsdd`+`avahi`+`dbus`+`nmbd` (`16.7 MB`) | `352 KB` bin / `252 KB` RSS | `17.7 KB` bin / `680 KB` RSS* | **`10.7 KB` static / `4 KB` RSS** |
| **`nas-verify`** | — | `378 KB` bin (`108 MiB/s` ASM) | `9.5 KB` bin (`96.7 MiB/s` ASM) | **`17.5 KB`** (`104.8` 1c / **`174.3 MiB/s`** 2c CRC32, SHA-256) |

*`-nostdlib` ARMv6K `svc #0` delivers the **10.7 KB static ELF / 4 KB VmRSS** footprint (`ldd`: `not a dynamic executable`, `0 KB` heap/swap); **Fang** provides the zero-overhead formal safety proofs (`393/393 VCs`, zero `malloc`, zero `libc`) for untrusted LAN packet parsing, ATA SMART decoding, and CRC32/SHA-256 oracles — optimize down to the last bit without giving up safety. Full breakdown & honest ARM11 notes: [`docs/SHOWCASE_ARMV6_NAS.md`](docs/SHOWCASE_ARMV6_NAS.md).*

## Key Capabilities

- **Zero-Dependency Direct WebAssembly 1.0 Compiler (`--backend wasm`)**: Emits valid `.wasm` modules directly in pure Rust with **no `rustc` or C compiler required**, including aligned linear-memory allocation (`__fang_alloc` / `__fang_reset`), `&[u8]` byte slices, `for b in buf`, and flat scalar `struct`s.
- **Zero-Dependency SMT Prover**: Built-in LIA/Bool solver with McCarthy array axioms, goal-conjunction splitting, cone-of-influence pruning, zero-clone flat-conjunction fast path, exact `(x * m) / k` & `(x * m) % k` simplification, constant `/` and `%` interval bounds, unsigned shift/mask bounds, Skolemization, mutual recursion detection, parallel `std::thread::scope` VC proving, incremental FNV-1a cache (`--cache`), conservative built-in IEEE-754 `f64` model, and optional Z3 (`--solver z3` / `--solver auto`) with IEEE-754 `Float64` (`(_ FloatingPoint 11 53)`) SMT-LIB2 export.
- **Auto-Repair v4 (`fang repair`)**: Multi-round iterative contract synthesis for arithmetic overflow, reverse subtraction (`k - x`), narrowing casts (`x as u8`), division/modulo by zero, bounds, shifts, `sqrt_f64`, loop-counter `invariant` clauses on `while` loops, compound `while &&` decreases clauses, and caller preconditions.
- **Self-Updater & Popup Notifier (`fang update`)**: Zero-dependency updater checking GitHub Releases, verifying `.sha256` checksums, safely swapping the binary (with `.old` rollback on Windows), syncing `SKILL.md`, and optionally installing a Windows Task Scheduler popup notifier (`--install-notifier`).
- **Executable Counterexample Witnesses (`fang witness`)**: Replays prover counterexamples directly in the checked interpreter to confirm real runtime crashes and emits `#[test]` repro functions.
- **Proof Auditing & Contract Regression Gate (`fang audit` / `fang contract-diff`)**: Flags `#[trusted]`, `#[unproved]`, `assume`, SMT-detected **vacuous `requires`**, trivial `ensures`, missing `pub fn` contracts, and semantically detects weakened `ensures` or strengthened `requires` between versions (even across parameter renames).
- **Tamper-Evident Proof Certificates (`fang cert`)**: Emits `fang.proof-certificate/v1` JSON signed with pure-Rust SHA-256 over all source files, stdlib modules, and proof outcomes (`--verify` detects single-byte tampering; `--reprove` re-runs verification against current compiler rules).
- **Adaptive Improvement Loop (`fang loop`)**: Self-stopping improvement engine with `--plan`, `--judge [--record]`, autonomous `--improve-cmd` + `--test-cmd` gates, plateau detection (`--patience`), `--budget-secs`, `--stop-on-perfect`, and `--git-guard` rollback.
- **High-Throughput Agent Interfaces**:
  - `fang mcp` — 13 stdio MCP tools (`fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`, `fang_repair`, `fang_witness`, `fang_cert`, `fang_bindgen`, `fang_eval`, `fang_loop`).
  - `fang batch` — persistent NDJSON stdio worker with zero per-request spawn overhead.
  - `fang lsp` — headless stdio LSP server.
  - `fang agent-setup [dir]` — drops `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.mcp.json`, and `skills/fang/SKILL.md` into any project.
- **Embedded Standard Library (13 verified modules)**: `std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg`, `std/io.fg`, `std/bits.fg`, `std/search.fg`, `std/stats.fg`, `std/ring.fg`, `std/finance.fg`, `std/encoding.fg`, `std/fixed.fg`, `std/crc.fg`.

## Cross-Language Bindgen (`fang bindgen`)

| Flag | Output | Runtime / Target |
|---|---|---|
| `--lang c` | `.h` + `.c` | Portable C11 header and implementation (`&[u8]` + flat `struct`s) |
| `--lang rust` | `.rs` | Drop-in zero-warning native Rust library (`rustc -D warnings`) |
| `--lang ts` | `.wasm` + `.ts` | Direct zero-`rustc` WebAssembly 1.0 module (`&[u8]` `Uint8Array` + flat `struct`s) |
| `--lang js` | `.wasm` + `.mjs` + `.d.ts` | Direct zero-`rustc` WASM ES module (`&[u8]` `Uint8Array` + flat `struct`s) |
| `--lang python` | `.dll` / `.so` / `.dylib` + `.py` | Native compiled `cdylib` with `ctypes` wrapper (`bytes` + `ctypes.Structure`) |
| `--lang go` | `.h` + `.c` + `.go` | Go `cgo` wrapper (`[]byte` + `C.Struct`) |
| `--lang schema` | `.tools.json` | OpenAI / Anthropic / Gemini / MCP tool schema |

## Installation & Quick Start

Prebuilt binaries for Windows x64, Linux x64, macOS arm64, and macOS x64 are published on [GitHub Releases](https://github.com/King4s/fang/releases).

To build from source (requires Rust 1.75+):

### Linux x64 Prebuilt (Headless Servers, No Rust Required)

```bash
curl -fsSL https://github.com/King4s/fang/releases/latest/download/fang-linux-x64.tar.gz | tar -xz -C /usr/local/bin fang
fang --version
```

### macOS Prebuilt (Apple Silicon & Intel, No Rust Required)

```bash
# Apple Silicon (M1/M2/M3/M4)
curl -fsSL https://github.com/King4s/fang/releases/latest/download/fang-macos-arm64.tar.gz | tar -xz -C /usr/local/bin fang

# Intel Mac (x86_64)
curl -fsSL https://github.com/King4s/fang/releases/latest/download/fang-macos-x64.tar.gz | tar -xz -C /usr/local/bin fang

fang --version
```

### Linux / macOS (`bash`, Build From Source)

```bash
git clone https://github.com/King4s/fang.git
cd fang
cargo install --path . --force

fang doctor
fang agent-setup /path/to/your-project
fang check examples/v1_showcase.fg --cache --format json
fang test examples/v1_showcase.fg
fang eval --format json
```

### Windows (`PowerShell`)

```powershell
git clone https://github.com/King4s/fang.git
cd fang
cargo install --path . --force

fang doctor
fang agent-setup C:\path\to\your-project
fang check examples\v1_showcase.fg --cache --format json
fang test examples\v1_showcase.fg
fang eval --format json
```

### Automatic Updates & Popup Notifier

Fang includes a zero-dependency self-updater that verifies GitHub Release `.sha256` checksums, safely replaces the binary (keeping `.old` rollback on Windows), and syncs `SKILL.md` for Antigravity/Hermes when installed:

```powershell
fang update --check                     # check GitHub Releases for a newer version
fang update                             # interactive prompt to update
fang update --install-notifier          # Windows Scheduled Task popup (every 60 min, no admin)
fang update --test-notify               # preview the popup dialog right now
fang update --uninstall-notifier        # remove the scheduled popup notifier
```

## Documentation

- [Live Technical Docs & Test Data](https://king4s.github.io/fang/) — auto-published GitHub Pages site with [`llms.txt`](https://king4s.github.io/fang/llms.txt), [`llms-full.txt`](https://king4s.github.io/fang/llms-full.txt), and live JSON endpoints
- [Technical Specification](docs/TECHNICAL_SPEC.md) — type rules, VCGen/SMT design, TCB/limitations, and independent audit log (Reports 1–8)
- [Architecture](docs/ARCHITECTURE.md) — complete 55-module compiler pipeline (`<= 750` lines/file, 0 external deps)
- [Bare-Metal ARMv6 NAS Showcase](docs/SHOWCASE_ARMV6_NAS.md) — 2012 128 MB NAS: zero-libc static `svc #0` + Fang (`10.7 KB` / `4 KB` RSS, `393/393 VCs`) & ARMv6K benchmarks
- [Roadmap](docs/ROADMAP.md) — completed milestones and next planned features
- [Contributing](CONTRIBUTING.md) — zero-dependency policy, 750-line file limit, CalVer, and testing gates
- [AGENTS.md](AGENTS.md) — compact agent command reference
- [License](LICENSE) — Apache-2.0
