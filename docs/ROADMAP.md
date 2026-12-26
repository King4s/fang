# Fang Roadmap

> Releases use date-and-time CalVer (`YYYY.M.D+HHMM`, e.g., `2026.12.21+0950`) instead of SemVer major/minor jumps. Historical SemVer milestones remain below for reference.

| Version | Status | Highlights |
|---|---|---|
| **v0.1** | Done | Pure-Rust compiler, LIA/Bool SMT prover, overflow/div/bounds proofs, Windows `.exe` + WASM32 |
| **v0.2** | Done | Multi-agent `fang mcp` + `--format json` with `fix_hint`, `&mut [T]`, bitwise/shift proofs, `#[test]`, multi-file imports, cross-platform CI |
| **v0.3** | Done | `forall` quantifiers, McCarthy arrays, interval multiplication, `enum`/`match`, `for` loops, mutual recursion detection, embedded stdlib, `fang explain`, Release workflow |
| **v1.0** | Done | Headless, pure-AI toolchain: `f64` floats, `Vec<T>`, `String`, generic `Option<T>`/`Result<T, E>` + `?` operator, ownership/borrow checker, incremental FNV-1a proof cache, headless `fang lsp`, MCP v2 (7 tools), universal `fang agent-setup`, `fang doctor`, C11 backend, `fang bindgen` (C / TypeScript WASM / Python DLL / Rust), and differential soundness fuzzer |
| **v1.1** | Done | Verified contract auto-repair (`fang repair`), tamper-evident SHA-256 proof certificates (`fang cert` + `--verify`), universal `bindgen` (`js`, `go`, `schema`), NDJSON batch worker (`fang batch`), MCP v3 (10 tools), and 500-program + 100-program soundness fuzzers |
| **2026.12.21** | Done | Adaptive self-stopping improvement loop (`fang loop`), locked scorecard (`fang eval`), executable witnesses (`fang witness`), auto-repair v4, 13 embedded stdlib modules (`+encoding`, `+fixed`, `+crc`), 13 MCP tools, full 10-stage systems gauntlet (JSON, HTTP/1.1, Base64, pure-Fang NIST SHA-256, LZ77, Min-Heap, Bytecode VM, DP Glob, 7-target Bindgen E2E, 2,000-program fuzzer), C11 `if`-stmt & JS `.mjs` fixes, zero-clone prover fast path (**3,108 us** cold prove, **120,192 ops/s**, **0 soundness bugs across 2,700 fuzz programs**) |
| **2026.12.22** | Done | Byte-string/byte-char literals (`b"..."`, `b'x'`), `&`/`&mut` references, runtime `assert!`/`assert_eq!` distinct from static SMT `assert { ... }`, `std/crc.fg` `crc32_ieee`, mixed-int contract specs, zero-warning `#[cfg(test)]` Rust codegen, zero-dependency `fang update` self-updater + Windows Task Scheduler popup notifier |
| **2026.12.23** | Done | **Self-hosted Fang kernels** (`fang_core/self_hosted.fg` -> `src/self_hosted.rs`, SHA-256 certified), **direct zero-dependency WebAssembly 1.0 compiler** (`src/backend_wasm.rs`, no `rustc` needed!), **`&[u8]` & flat `struct` FFI** across JS/TS WASM, Python `ctypes.Structure`, C11, and Go, **`for x in slice` iteration**, `std/slice.fg` byte helpers (`slice_starts_with`, `slice_eq`, `count_byte`), **auto-repair loop-invariant synthesis**, exact `(x * m) / k` / `(x * m) % k` prover simplification, stronger unsigned shift/bitwise bounds, Rust codegen fixes (nested `while`/`for` in `if`, parenthesized block atoms), `.gitattributes` LF enforcement, ARMv6 NAS showcase |
| **2026.12.24** | Done | Built-in **`fang audit`** (TCB escape hatches, `assume`, SMT vacuity check, trivial `ensures`, `--strict`) and **`fang contract-diff`** (semantic SMT contract regression gate across parameter renames) |
| **2026.12.25** | Done | Independent soundness hardening (**Reports 1–7 / Issues #1, #3–#6**): conservative IEEE-754 `f64` model, Z3 Float64 SMT-LIB2 export (`smtlib_fp.rs`), `LiftCtx` quantifier-ID & WASM `let`-shadowing fixes, `const`-shadowing rejection, `cert --verify --reprove`, interpreter `break`/`continue` & borrow parity, **statement-hoisting C11 backend** (`backend_c_expr.rs`, `u64` `for`, `%.17g`, `--unproved` runtime checks, struct/enum eq), 8 regression test suites + 200-program C11 fuzzer, atomic arm64+x64 macOS releases, **1,797 us** / **197,628 ops/s** |
| **2026.12.26** | Done | Public **GitHub Pages** docs & live CI test data site ([`king4s.github.io/fang`](https://king4s.github.io/fang/)), `llms.txt`, `llms-full.txt`, `TECHNICAL_SPEC.md`, updated 55-module `ARCHITECTURE.md`, and live JSON endpoints (`scorecard`, `test-report`, `history`, `modules`, `audit-self-hosted`) |

## Next Up

- **Close [Issue #7 (Report 8)](https://github.com/King4s/fang/issues/7):** strict operand evaluation order in the C11 backend (also in proved programs).
- **Mutable slice & `enum`/`Result` marshaling** in direct WASM and cross-language FFI.
- **Direct Cranelift native backend** (bypassing both `rustc` and C compilers for native machine code).
- **Package registry & versioned dependency resolution** in `fang.toml`.
- **Expanded self-hosting** (moving more Fang compiler utilities into verified `.fg` modules).
