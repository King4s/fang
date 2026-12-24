# AGENTS.md — Working with Fang (Headless / Pure AI)

**Fang** is a zero-GUI, zero-dependency, cross-platform (Windows, Linux, macOS, WASM32) verified systems language built for any AI agent and embeddable anywhere.

## Versioning Policy

- **Always use date-and-time CalVer (`YYYY.M.D+HHMM`, e.g. `2026.12.21+0950`).** Never bump major/minor SemVer.

## Commands (Any AI Agent)

- Drop universal AI configs into any project: `fang agent-setup [dir]` (generates `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.mcp.json`, `skills/fang/SKILL.md`)
- Verify (incremental JSON + `fix_hint`): `fang check [file.fg] --cache --format json`
- Auto-repair missing preconditions (v4 iterative + casts + compound `while` decreases + caller preconditions): `fang repair <file.fg> [--apply] --format json`
- Executable counterexample witnesses + `#[test]` repros: `fang witness <file.fg> --format json`
- Performance benchmark: `fang bench [file.fg] --format json`
- Locked version-to-version scorecard: `fang eval [--format json] [--record [file]] [--compare [file]]`
- Adaptive self-stopping improvement loop: `fang loop (--plan | --judge [--record] | --improve-cmd <cmd>) [--test-cmd <cmd>] [--max-rounds <n>] [--patience <n>] [--budget-secs <n>] [--stop-on-perfect] [--git-guard]`
- Proof certificate (SHA-256): `fang cert <file.fg> -o <cert.json>` / `fang cert --verify <cert.json>`
- Proof audit (TCB, `assume`, vacuous `requires`, trivial `ensures`): `fang audit [file.fg] [--strict] [--format json]`
- Semantic contract regression gate: `fang contract-diff <old.fg> <new.fg> [--fail-on-regression] [--format json]`
- NDJSON batch worker (stdio): `fang batch`
- Verify + run `#[test]`: `fang test [file.fg] --format json`
- Explain APIs & proof status: `fang explain [file.fg] --format json`
- Build & run natively: `fang run [file.fg]` (or `--interp`)
- Export to C / TS / JS(WASM) / Python / Go / Rust / LLM tool JSON (with `&[u8]` & flat `struct` FFI): `fang bindgen <file.fg> --lang c|ts|js|python|go|rust|schema -o <dir>`
- Direct zero-`rustc` WebAssembly 1.0, C11, or native Rust build: `fang build <file.fg> --backend wasm|c|rust -o <out>`
- Self-update (SHA-256 verified) & Windows popup notifier: `fang update [--check] [--yes] [--install-notifier]`
- Self-hosted verified kernels: `fang_core/self_hosted.fg` -> `src/self_hosted.rs` (certified with `fang_core/self_hosted.cert.json`)
- Toolchain diagnostics: `fang doctor`
- Headless LSP server: `fang lsp`
- MCP server (13 tools): `fang mcp` (`fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`, `fang_repair`, `fang_witness`, `fang_cert`, `fang_bindgen`, `fang_eval`, `fang_loop`)

## Embedded Stdlib (13 verified modules)

`std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg`, `std/io.fg`, `std/bits.fg`, `std/search.fg`, `std/stats.fg`, `std/ring.fg`, `std/finance.fg`, `std/encoding.fg`, `std/fixed.fg`, `std/crc.fg`
