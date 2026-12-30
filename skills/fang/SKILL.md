---
name: fang
description: Headless, zero-dependency verified systems language for AI agents. Write, auto-repair, formally verify, certify (SHA-256), test, explain, and export Fang (.fg) modules to C, TS/JS/WASM, Python, Go, Rust, or LLM tool JSON via CLI, NDJSON batch, LSP, or the 13-tool fang mcp server.
---

# Fang Language Skill (Headless / Pure AI)

Works with **any AI agent, runtime, or OS** (Claude, Gemini, Codex, Cursor, Windsurf, custom pipelines). Versions use date-and-time CalVer (`YYYY.M.D+HHMM`).

## Key Commands

- `fang agent-setup [dir]` (drops `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.mcp.json`, `skills/fang/SKILL.md` into any project)
- `fang check [file.fg] --cache --format json`
- `fang repair <file.fg> [--apply] --format json`
- `fang witness <file.fg> --format json`
- `fang bench [file.fg] --format json` / `fang bench --compare <base.json> <head.json> [--format json]` (per-function VC profiler & regression diff)
- `fang eval [--format json] [--record [file]] [--compare [file]]`
- `fang loop --plan | --judge [--record] | --improve-cmd <cmd>`
- `fang cert <file.fg> -o <cert.json>` / `fang cert --verify <cert.json>`
- `fang audit [file.fg] [--strict] [--uniqueness] [--mutate] [--no-alloc] [--no-recursion] [--baseline <f>] [--write-baseline <f>] [--format text|json|sarif]` (TCB escape hatches, vacuous `requires`, trivial `ensures`, Couplet uniqueness, contract mutation testing, Trojan Source scan, alloc/recursion gates, baseline & SARIF v2.1.0)
- `fang contract-diff <old.fg> <new.fg> [--fail-on-regression] [--format json]` (semantic SMT contract regression gate)
- `fang port check <file.fg> <fn> <cases.jsonl> [--min-cases <n>] [--format json]` / `fang port mine <cases.jsonl> [--fn <name>]` / `fang port selftest [--format json]` (anti-cheat verified porting gate with explicit `status`/`proof_passed`/`replay_passed`, trace contract miner, 10-scenario selftest; see `examples/grid_snap_js_py/`)
- `fang llm-eval list|grade <submissions.jsonl>|demo [--format json]` (10-task LLM Verification-Gap benchmark: `compile_error`, `test_failed`, `verification_gap`, `proved`)
- `fang rattle inspect|audit|check-antt|convert|emit-antt <path> [--strict] [--verify] [--antt-bin <path>] [--format text|json|sarif]` (Anthropic Rattle `.rt` & AnTT `.antt` parser, auditor, `antt check --no-cache` wrapper, honest `.rt`→`.fg` converter, and zero-axiom `.fg`→`.antt` spec emitter)
- `fang batch` (high-throughput NDJSON stdio worker)
- `fang test [file.fg] --format json` (runs `#[test]` and deterministic `#[prop_test]` with shrinking)
- `fang explain [file.fg] --format json`
- `fang bindgen <file.fg> --lang c|ts|js|python|go|rust|schema -o <dir> [--safe|--unchecked]` (`--lang rust` emits 100% safe, `#![forbid(unsafe_code)]`-compatible Rust by default; `--unchecked` opts in to `unsafe` check-elimination)
- `fang update [--check] [--yes] [--install-notifier [--interval-mins <n>]] [--uninstall-notifier] [--test-notify]`
- `fang build <file.fg> --backend wasm|c|rust [--safe|--hybrid|--unproved] -o <out>` (`--safe` verifies 100% and emits 0 `unsafe` blocks; `--hybrid` keeps runtime checks only on `Unknown` spans, fail-closed on `Refuted`)
- `fang doctor [--format text|json]` (reports always-on vs optional host tools and explicit `executed_targets` / `skipped_targets`)
- `fang lsp` (headless stdio LSP server with inline proof CodeLens & enriched contract hover)
- `fang mcp` (13 tools: `fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`, `fang_repair`, `fang_witness`, `fang_cert`, `fang_bindgen`, `fang_eval`, `fang_loop`)

## Language & Verification Features

- Types: `i64`, `u64`, `i32`, `u32`, `i16`, `u16`, `u8`, `usize`, `f64`, `bool`, `&str`, `String`, `&[T]`, `&mut [T]`, `[T; N]`, `Vec<T>`, `struct`, generic functions/structs/enums (`fn id<T>(...)`, `Option<T>`, `Result<T, E>` + `?` operator), top-level `const`, `break`/`continue`, `for item in slice`, `b"..."`/`b'x'` byte literals, and general `&`/`&mut T` references (`*p = val`)
- Runtime test assertions: `assert!(cond);`, `assert_eq!(a, b);`, `test_assert(cond);` (execute at runtime in `fang test` and `rustc --test`; `assert { spec };` stays static SMT)
- Bindgen FFI: scalars across all 7 targets; `&[u8]` byte-slices and flat scalar `struct`s directly in JS/TS (zero-`rustc` direct WASM + `Uint8Array`), Python (`bytes` + `ctypes.Structure`), C11 (`typedef struct`), Go (`[]byte` + `C.Struct`), and zero-warning Rust (`rustc -D warnings`)
- Embedded stdlib (13 modules): `std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg` (incl. `slice_starts_with`, `slice_eq`, `count_byte`), `std/io.fg`, `std/bits.fg`, `std/search.fg`, `std/stats.fg`, `std/ring.fg`, `std/finance.fg`, `std/encoding.fg`, `std/fixed.fg`, `std/crc.fg` (incl. `crc32_ieee`)
- Self-hosted verified kernels: `fang_core/self_hosted.fg` -> `src/self_hosted.rs` (certified with `fang_core/self_hosted.cert.json`)
- Ownership & borrow checking (`E0260` use-after-move, `E0261` mutable aliasing)
- Effect/capability/safety checking: `#[pure]`, `needs { io, fs }`, `#[no_alloc]`, and `#[no_recursion]` (transitive across call graph, `E0270`–`E0273`, enforced in `fang audit`)
- Property-based testing: `#[prop_test]` functions run 200 deterministic boundary-biased cases filtered by `requires` and shrink counterexamples automatically
- Proofs: overflow, div-by-zero (int + `f64`), `sqrt_f64 >= 0`, shift/mask bounds, exact `(x * m) / k` & `(x * m) % k`, slice/array/`Vec` bounds, `old(x)` in `ensures`, `forall` & `exists`, `decreases` on loops and recursive `#[total]` functions, interval mul, mutual recursion detection
- Auto-repair v4: iterative precondition synthesis, loop-counter `invariant` synthesis, casts, reverse sub, compound `while` decreases, and caller preconditions
