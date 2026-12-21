# Fang Roadmap (v0.1 → v1.0)

| Version | Status | Highlights |
|---|---|---|
| **v0.1** | Done | Pure-Rust compiler, LIA/Bool SMT prover, overflow/div/bounds proofs, Windows `.exe` + WASM32 |
| **v0.2** | Done | Multi-agent `fang mcp` + `--format json` with `fix_hint`, `&mut [T]`, bitwise/shift proofs, `#[test]`, multi-file imports, cross-platform CI |
| **v0.3** | Done | `forall` quantifiers, McCarthy arrays, interval multiplication, `enum`/`match`, `for` loops, mutual recursion detection, embedded stdlib, `fang explain`, Release workflow |
| **v1.0** | Done | Headless, pure-AI toolchain: `f64` floats, `Vec<T>`, `String`, generic `Option<T>`/`Result<T, E>` + `?` operator, ownership/borrow checker, incremental FNV-1a proof cache, headless `fang lsp`, MCP v2 (7 tools), universal `fang agent-setup` (`.mcp.json`, `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `SKILL.md`), `fang doctor`, C11 backend, `fang bindgen` (C / TypeScript WASM / Python DLL / Rust), `std/core`, `std/io`, and deterministic differential soundness fuzzer |

## Beyond v1.0 (Optional Future Work)

- Direct Cranelift machine-code backend (bypassing both `rustc` and C compilers).
- Standalone WASM/embedded runtime verification helpers and tighter Z3/SMT-LIB2 coverage.
- Package registry & versioned dependency resolution in `fang.toml`.
