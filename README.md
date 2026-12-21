# Fang

**Fang** is a **100% headless, zero-GUI, zero-dependency** verified systems language built specifically for **AI agents** — portable across **Windows, Linux, macOS, and WebAssembly**, and embeddable anywhere.

Inspired by [Anthropic's Rattle](https://github.com/anthropics/rattle), any AI model or pipeline — **Claude Code, Gemini / Antigravity, Codex, Cursor, Windsurf, or custom orchestrators** — can drop Fang into any project, auto-repair and formally verify `.fg` modules, sign them with SHA-256 proof certificates, and export them to **C, TypeScript, JS/WASM, Python, Go, Rust, or LLM tool JSON**.

> **Versioning:** Fang uses date-and-time CalVer (`YYYY.M.D+HHMM`, e.g. `2026.12.21+0241`).

## Highlights

- **Headless & Pure AI by Design**: Zero GUI libraries, zero editor bloat, zero external Rust crate dependencies. Everything runs over clean CLI, JSON, NDJSON batch, stdio MCP, and stdio LSP interfaces.
- **Executable Counterexample Witnesses (`fang witness`)**: Replays every prover counterexample directly in the checked interpreter to confirm real runtime crashes and generates copy-pasteable `#[test]` regression functions.
- **Adaptive Improvement Loop (`fang loop`)**: Self-stopping improvement loop engine with `--plan`, `--judge [--record]`, or autonomous `--improve-cmd` + optional `--test-cmd` gate, `--patience` plateau detection, `--budget-secs`, `--stop-on-perfect`, and `--git-guard` rollback.
- **Locked Version-to-Version Scorecard (`fang eval`)**: Runs a fixed, deterministic suite (20 proof tasks, 15 auto-repair tasks, 5 witness crash tests, 200-program soundness fuzz, median cold proof time, and batch ops/sec) with `--record` / `--compare` history in `benchmarks/history.jsonl`.
- **Built-in Micro-Benchmark (`fang bench`)**: Measures parse+typecheck, VCGen, cold multi-core proof, and warm cache hit latency in milliseconds.
- **Parallel Multi-Core Proof Engine**: Zero-dependency `std::thread::scope` verification across CPU cores for larger modules, plus O(1) trivial-VC fast-path and **sound constant `/` and `%` interval bounds** (ring buffers like `buf[i % 16]` prove automatically).
- **Verified Contract Auto-Repair v2 (`fang repair`)**: Multi-round iterative synthesis for overflow, reverse subtraction (`k - x`), narrowing casts (`x as u8`), div-by-zero, bounds, shift, `sqrt_f64`, and caller preconditions across function boundaries.
- **Tamper-Evident SHA-256 Proof Certificates (`fang cert`)**: Emits `fang.proof-certificate/v1` JSON signed with pure-Rust SHA-256 over all source files, stdlib modules, and proof results — detectable if a single byte changes.
- **High-Throughput NDJSON Batch Worker (`fang batch`)**: Keeps Fang warm in memory and handles `ping`, `check`, `repair`, `test`, `run`, `explain`, and `cert` requests over stdio with zero per-request process spawn overhead.
- **Drop-in Universal Setup**: `fang agent-setup [dir]` generates `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.mcp.json`, and `skills/fang/SKILL.md` so any AI agent can pick up Fang immediately.
- **Zero-Dependency Proof Engine**: Built-in LIA/Bool SMT solver with McCarthy array axioms, array-index congruence, Skolemization, sound interval multiplication, mutual recursion detection, incremental FNV-1a cache (`--cache`), optional Z3 (`--solver auto`), a **500-program differential soundness fuzzer**, and a **100-program auto-repair soundness fuzzer**.
- **Agent Protocol Support**:
  - `fang mcp` (13 stdio MCP tools: `fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`, `fang_repair`, `fang_witness`, `fang_cert`, `fang_bindgen`, `fang_eval`, `fang_loop`)
  - `fang lsp` (headless stdio LSP server)
  - `--format json` with counterexamples and actionable `fix_hint` suggestions
- **Universal Backends & Cross-Language Export**:
  - `RustNativeBackend` (Windows `.exe`, Linux ELF, macOS, WASM32)
  - `CBackend` (`--backend c` / `--emit-c`) — portable C11 output
  - `fang bindgen <file.fg> --lang c|ts|js|python|go|rust|schema` — export verified modules (including Node/Deno/Bun/Workers ES modules, Go cgo wrappers, and OpenAI/Anthropic/Gemini/MCP tool schemas)
- **Embedded Standard Library (13 verified modules)**: `std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg`, `std/io.fg`, `std/bits.fg`, `std/search.fg`, `std/stats.fg`, `std/ring.fg`, `std/finance.fg`, `std/encoding.fg`, `std/fixed.fg`, `std/crc.fg`.

## Quick Start

```powershell
# Install globally
cargo install --path . --force

# Check toolchain
fang doctor

# Drop universal AI configs into any project
fang agent-setup .

# Verify, auto-repair, certify & run
fang check examples/v1_showcase.fg --cache --format json
fang repair my_fn.fg --apply --format json
fang cert examples/clamp.fg -o clamp.cert.json
fang cert --verify clamp.cert.json
fang test examples/v1_showcase.fg
fang run examples/v1_showcase.fg

# Export verified functions to C, TS, JS/WASM, Python, Go, Rust, or LLM tool JSON
fang bindgen examples/clamp.fg --lang js -o dist/js
fang bindgen examples/clamp.fg --lang go -o dist/go
fang bindgen examples/clamp.fg --lang schema -o dist/schema

# Start MCP (13 tools), NDJSON batch worker, or headless LSP
fang mcp
fang batch
fang lsp
```

See [docs/ROADMAP.md](docs/ROADMAP.md) and [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

## License

Apache-2.0 (see [LICENSE](LICENSE)). Inspired by Anthropic's Rattle research preview.
