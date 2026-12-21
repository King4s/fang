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

## Next Up

- **Slices & structs over FFI** in `fang bindgen` so Python, JS/WASM, C, and Go can pass byte buffers and structured records directly.
- **Stronger bitvector & nonlinear arithmetic reasoning** to reduce manual `requires` and loop invariants.
- **Richer language ergonomics** (e.g., `String` manipulation, `for` iteration over slices, sharper diagnostics).
- **Direct Cranelift backend** (bypassing both `rustc` and C compilers).
- **Package registry & versioned dependency resolution** in `fang.toml`.
