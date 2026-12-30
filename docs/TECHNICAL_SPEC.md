# Fang Technical Specification

Public technical reference for **`King4s/fang`** (Apache-2.0, zero external Rust crate dependencies, 100% headless). Live machine-readable outputs are published automatically at [https://king4s.github.io/fang/](https://king4s.github.io/fang/).

## 1. Language & Type Rules

Fang is a statically typed, Rust-like systems language designed for AI agents and embeddable verification kernels.

- **Primitive scalar types:** `i64`, `u64`, `i32`, `u32`, `i16`, `u16`, `u8`, `usize`, `f64`, `bool`, `()`.
- **String & sequence types:** `&str`, `String`, `[T; N]`, `&[T]`, `&mut [T]`, `Vec<T>`, byte-string literals (`b"..."`) and byte-char literals (`b'x'`).
- **User-defined & generic types:** `struct`, `enum`, monomorphized generic functions (`fn f<T>(...)`), structs, and enums (including `Option<T>`, `Result<T, E>` with `?` early-return propagation), exhaustive `match`, and top-level `const` declarations.
- **Control flow & references:** `if`/`else`, `while`, `for i in start..end`, `for item in slice`, `break`, `continue`, `return`, shared/mutable slice references, and general `&mut T` references (`*p = val`, field mutation via `&mut Struct`, borrow-checked against aliasing and immutability).
- **Specifications & termination:** `requires`, `ensures` (including `old(expr)` pre-state references), `invariant`, `forall` and `exists i in lo..hi { body }` quantifiers, and `decreases { ... }` on both `while` loops and recursive `#[total]` functions.
- **Hygiene (`src/ast_visit.rs`, `src/alpha_rename.rs`):** Exhaustive immutable/mutable AST visitors and post-typecheck unique alpha-renaming of shadowed local bindings (`<name>__s<N>`), keeping parameters, top-level constants, and first bindings untouched.
- **Mixed-integer spec typing:** Inside `requires`/`ensures`/`invariant`/`assert { ... }`, mixed integer widths are permitted without manual casts for cleaner specifications.
- **Static vs runtime assertions:** `assert { expr };` is checked statically by the SMT prover; `assert!(cond);`, `assert_eq!(a, b);`, and `test_assert(cond);` execute at runtime inside `fang test` and `rustc --test`.
- **Ownership & borrow checking (`src/borrow.rs`):** Detects use-after-move (`E0260`) and mutable aliasing (`E0261`) on owned/mutable bindings.
- **Effect & capability checking (`src/effects.rs`):** Opt-in `#[pure]`, `needs { io, fs }`, `#[no_alloc]`, and `#[no_recursion]` declarations are statically checked transitively across the call graph (`E0270` unknown capability, `E0271` undeclared effect, `E0272` heap allocation under `#[no_alloc]`, `E0273` direct/mutual/transitive recursion under `#[no_recursion]`). Unannotated legacy functions stay backwards-compatible; `fang audit --strict` flags public functions with undeclared host effects.
- **Extended contract auditing (`src/audit_extra.rs`, `src/audit_sarif.rs`):** `fang audit` adds Couplet-style contract uniqueness checking (`--uniqueness`, `FA012`), deterministic AST contract mutation testing (`--mutate`, `FA013`, skipping equivalent mutants via sampled input replay), Trojan Source / hidden Unicode scanning (`FA009`), `--no-alloc` / `--no-recursion` repo-wide gates (`FA010`/`FA011`), baseline suppression (`--baseline` / `--write-baseline`), and SARIF v2.1.0 output (`--format sarif`) for GitHub Code Scanning.
- **Property-based testing with shrinking (`src/proptest.rs`):** `#[prop_test]` functions run deterministic, boundary-biased input generation filtered by `requires` inside `fang test`, shrinking failing counterexamples to minimal inputs.
- **Anti-cheat verified porting gate (`src/port.rs`):** `fang port check` combines Trojan Source scanning, strict anti-cheat audit (`#[trusted]`, `#[unproved]`, `assume`, vacuous `requires`, trivial `ensures`, missing `ensures`, non-`#[total]`), 100% SMT proof, and JSONL replay (`eval_requires` + exact outputs). JSON output explicitly separates `verified` / `proof_passed` from `replay_passed`, `status` (`"pass"` / `"fail"`), and overall `ok`. `fang port mine` infers candidate `requires`/`ensures` bounds and pairwise relations from recorded traces; `fang port selftest` verifies 10 scenarios (1 honest pass + 9 deliberate cheats).
- **Executed vs skipped target reporting (`fang doctor [--format json]`):** Reports built-in always-on targets (`builtin_smt`, `interp`, `direct_wasm`) alongside optional host toolchains (`native_rust`, `wasm32_rustc`, `z3_smt`, `c11_exec`, `js_wasm_exec`, `python_ffi_exec`, `go_fmt`, `antt_check`) in explicit `executed_targets` / `skipped_targets` lists. Tests emit `[FANG-SKIP]` notices when skipping optional host-toolchain paths and fail closed when `FANG_REQUIRE_ALL_TARGETS=1` is set.
- **LLM Verification-Gap evaluation (`src/llm_eval.rs`):** `fang llm-eval` ships a deterministic 10-task suite grading submissions into `compile_error`, `test_failed`, `verification_gap` (passed all unit tests but failed SMT proof, audit, or contract fidelity via `diff_contracts`), and `proved`.
- **4-way `specgap` differential soundness fuzzer (`tests/specgap_4way_fuzz.rs`):** 250 deterministic generated programs cross-checked across Interpreter, batched Native Rust, Portable C11 (emit always, execute when `gcc`/`clang` installed), and Direct WASM (50-case subset executed via Node.js when present), plus 15 curated grammar edge cases and 40 `Builtin vs Z3` soundness checks.
- **Rattle `.rt` & AnTT `.antt` interoperability (`src/rattle_rt.rs`, `src/rattle_conv.rs`):** `fang rattle inspect|audit|check-antt|convert|emit-antt` parses real Anthropic Rattle `.rt` and AnTT `.antt`/`.core.antt` files, audits escape hatches/axioms/holes/Trojan Source (`RT001`–`RT006`, text/JSON/SARIF v2.1.0), invokes `antt check --no-cache` when AnTT is installed, honestly converts convertible `.rt` → `.fg` (without silently dropping higher-order/cubical contracts), and emits pure zero-axiom AnTT spec modules from `.fg`.
- **Per-check hybrid fallback (`--hybrid`):** On `fang build --hybrid` / `fang run --hybrid`, proved VCs stay check-eliminated, `Unknown` VCs retain runtime checks *only* at those specific spans (Rust & C11), and any `Refuted` VC still fails closed.
- **Totality & termination (`#[total]`):** Requires explicit `decreases { ... }` measures on `while` loops (or auto-synthesized by `fang repair`), rejects direct unmeasured recursion (`E0234`) and mutual recursion cycles.

## 2. Verification & Proof Engine

Fang uses a classic **Verification Condition Generation (VCGen) + SMT** architecture — not ad-hoc lint rules:

1. **VCGen (`src/vcgen*.rs`):** Translates contracts (`requires`, `ensures`, `invariant`, `decreases`), `forall` quantifiers, and implicit safety obligations into logical VCs (`src/formula.rs`):
   - Integer arithmetic overflow (`+`, `-`, `*`, signed `MIN / -1`, narrowing `as` casts)
   - Division and modulo by zero (integer and `f64`)
   - Shift bounds (`0 <= shift < bit_width`)
   - Slice, array, and `Vec` index bounds
   - `sqrt_f64` non-negativity (`x >= 0.0`)
   - Conservative IEEE-754 `f64` safety checks (`src/vcgen_float.rs`)
   - Caller preconditions, postconditions, loop-invariant initiation/preservation, and loop-termination non-negativity/decrease
2. **Built-in Zero-Dependency SMT Prover (`src/prover.rs`, `src/prover_lift.rs`, `src/linear*.rs`, `src/quant.rs`):**
   - DPLL-style boolean reasoning with Fourier-Motzkin linear integer arithmetic (LIA)
   - McCarthy array axioms (`Select(Store(a, i, v), j)`)
   - Goal-conjunction splitting, cone-of-influence premise pruning, and zero-clone flat-conjunction fast path
   - `forall` instantiation / Skolemization
   - Exact constant-factor `(x * m) / k` and `(x * m) % k` simplification and interval/shift/mask bounds
   - Parallel VC verification via `std::thread::scope` and incremental per-function FNV-1a cache (`--cache`)
3. **Optional External Z3 (`--solver z3` / `--solver auto`):**
   - Full SMT-LIB2 export (`src/smtlib.rs`) including IEEE-754 `Float64` (`(_ FloatingPoint 11 53)`) in `src/smtlib_fp.rs`.
4. **Proof Auditing, Repair & Certification:**
   - `fang audit`: reports `#[trusted]`, `#[unproved]`, `assume { ... }` sites, SMT-detected **vacuous `requires`** (contradictory preconditions), trivial `ensures`, and missing `pub fn` contracts (`--strict`).
   - `fang contract-diff`: semantic SMT comparison of public function contracts across two versions (detects `weakened_ensures`, `strengthened_requires`, `dropped_total`, `added_trusted`, `added_unproved`, `added_assume`, even across parameter renames).
   - `fang repair`: multi-round iterative precondition, cast, `decreases`, and loop-counter `invariant` synthesis, re-verified by the prover.
   - `fang witness`: replays prover counterexamples in the checked interpreter to confirm real runtime failures and emits `#[test]` repro functions.
   - `fang cert`: generates tamper-evident SHA-256 `fang.proof-certificate/v1` JSON over source files, embedded stdlib modules, and proof results (`--verify` and `--reprove`).

## 3. Backends, Self-Hosting & Cross-Language FFI

- **Rust Native (`src/backend.rs`, `src/backend_expr.rs`):** Emits bounds-check-eliminated zero-warning Rust (`rustc -D warnings`) for Windows, Linux, macOS, and `wasm32-unknown-unknown`.
- **Portable C11 (`src/backend_c.rs`, `src/backend_c_expr.rs`, `src/backend_c_helpers.rs`):** Statement-hoisting C11 code generator with strict left-to-right effectful operand materialization, `u64` loop counters, `%.17g` float printing, UB-free `--unproved` / `--hybrid` runtime overflow/bounds/div-zero/shift/`sqrt_f64` checks, full internal symbol prefixing (`__fang_fn_`/`__fang_ty_`/`__fang_f_`/`__fang_u_`/`__fang_c_`), topological struct/enum ordering, and struct/enum equality helpers.
- **Direct WebAssembly 1.0 (`src/backend_wasm.rs`, `src/backend_wasm_emit.rs`):** Pure-Rust direct `.wasm` binary emitter (no `rustc` or C compiler required) with 16-byte-aligned linear-memory allocation (`__fang_alloc` / `__fang_reset`), `&[u8]` byte slices, `for b in buf`, and flat scalar structs.
- **Cross-Language Bindgen (`src/bindgen*.rs`):** Exports verified modules to C, TypeScript, JS/WASM (`Uint8Array` + objects), Python (`ctypes.CDLL` + `ctypes.Structure`), Go (`cgo`), Rust (**100% safe, `#![forbid(unsafe_code)]`-compatible by default**; opt in to `unsafe` check-elimination via `--unchecked`), and LLM JSON tool schemas.
- **Self-Hosted Kernels (`fang_core/self_hosted.fg` -> `src/self_hosted.rs`):** 7 `#[total] #[pure] #[no_alloc] #[no_recursion]` kernels (65/65 VCs proved, 7/7 `ONE-LINER`s, SHA-256 certified) generated by Fang itself and called directly in `src/update.rs` and `src/backend_wasm.rs`.

## 4. Trusted Computing Base & Honest Limitations

- **Not verified to x86 machine code:** Unlike Anthropic's Rattle research preview (which targets end-to-end proofs down to x86 bytes in AnTT), Fang's own Rust compiler, SMT prover, and code generators are **not formally proved**. Trust rests on code review, regression tests, differential fuzzing, independent audits, and optional Z3 cross-checks.
- **Specification gap:** Formal proofs only guarantee that code satisfies its written contracts. Empty, weak, or vacuous contracts — or escape hatches (`#[trusted]`, `#[unproved]`, `assume`) — undermine guarantees. Use `fang audit --strict` and `fang contract-diff --fail-on-regression` to mitigate this.
- **External compiler trust:** When exporting via `rustc`, `gcc`/`clang`, or `z3`, those host toolchains are part of the trusted base for compiled outputs.
- **Conservative built-in `f64` model:** For exact fixed-point arithmetic proofs, use `std/fixed.fg`; for IEEE-754 bit-exact reasoning, use `--solver z3`.

## 5. Independent Audits & Issue Tracker History

All independent audits reported by **Tomasz Brodzikowski (`@tomasznonspam-sketch`)** are tracked openly on GitHub:

| Report | Issue | Focus | Status |
|---|---|---|---|
| Report 1 | (pre-issue) | IEEE-754 `f64` soundness bugs | Fixed + locked in `tests/float_soundness.rs` (`2026.12.25+2035`) |
| Report 2 | (pre-issue) | 16 integer/array VC generation false proofs (`Fang-raport-2`) | Fixed + locked in `tests/raport2_soundness.rs` (`2026.12.25+2125`) |
| Report 3 | [#1](https://github.com/King4s/fang/issues/1) | 9 harder false proofs, 32-bit WASM `usize`, FFI `requires`, `cert --reprove` | Fixed + locked in `tests/report3_soundness.rs` (`2026.12.25+2215`) |
| Suggestions | [#2](https://github.com/King4s/fang/issues/2) | Improvements and feature ideas (Ideas 1–14, AST visitor, alpha-renaming, `old`, `decreases`, `exists`, `&mut T`, generic fns) | Closed (`2026.12.29+1223`) |
| Report 4 | [#3](https://github.com/King4s/fang/issues/3) | 8 assignment-order / `str_len` / `Vec` field push / FFI range bugs | Fixed + locked in `tests/report4_soundness.rs` (`2026.12.25+2235`) |
| Report 5 | [#4](https://github.com/King4s/fang/issues/4) | Interpreter `break`/`continue`, FFI wrappers, borrow parity (0 false proofs in ~10k trials) | Fixed + locked in `tests/report5_soundness.rs` (`2026.12.25+2315`) |
| Report 6 | [#5](https://github.com/King4s/fang/issues/5) | Statement-hoisting C11 backend + 200-program fuzzer | Fixed + locked in `tests/report6_c11_soundness.rs` (`2026.12.25+2330`) |
| Report 7 | [#6](https://github.com/King4s/fang/issues/6) | C11 `u64` range, `%.17g`, `--unproved` checks, naming, ordering, struct/enum eq | Fixed + locked in `tests/report7_c11_soundness.rs` (`2026.12.25+2345`) |
| Report 8 | [#7](https://github.com/King4s/fang/issues/7) | C11 operand eval order, `--unproved` integer overflow, full symbol prefixing, `bindgen --lang c` validation, `&'static str` fields | Fixed + locked in `tests/report8_c11_soundness.rs` (`2026.12.26+1319`) |
| Report 9 | [#8](https://github.com/King4s/fang/issues/8) | `JsonValue::Float` / `port check` fractional rejection, UTF-16 surrogate pairs in JSON/MCP, `borrow.rs` Clippy `almost_swapped` fix | Fixed + locked in `tests/report9_soundness.rs` (`2026.12.29+1123`) |
