# Known Pitfalls & Soundness Lessons (`MISTAKES.md`)

> Concise institutional memory for AI agents and contributors working on Fang's compiler, prover, and backends. Read this before modifying `src/prover*.rs`, `src/smtlib*.rs`, `src/backend*.rs`, or `src/interp.rs`.

## 1. Prover & SMT-LIB2 (`src/prover*.rs`, `src/smtlib*.rs`, `src/linear.rs`)
- **Do NOT rewrite `Len(Store(a, i, v)) -> Len(a)`** in `smtlib.rs` or `prover_lift.rs`: `Vec::push` is modeled as `Store`, which *changes* the length. Keep McCarthy rewriting strictly on `Select(Store(a, i, v), j)`.
- **Never emit unconditional `Select(a, i) == Select(a, j)` congruence** for every index pair in `LiftCtx`: on large array-heavy loops like `gauntlet_01_json`, quadratic implications explode DPLL branches (`branch limit exceeded`). Gate congruence strictly on Skolem variables (`__sk_`).
- **Avoid `__`-prefixed symbols in synthetic VCs** passed to `prove_vc` when you need counterexamples back (e.g., `audit_extra::check_uniqueness`): the solver filters internal `__`-prefixed names out of counterexample models. Use readable names like `result_1` / `result_2`.
- **Keep `f64` reasoning conservative** in the built-in solver: IEEE-754 operations are not real-arithmetic linear inequalities (use Z3 Float64 export via `src/smtlib_fp.rs` when exact IEEE-754 proofs are needed).
- **Non-constant `Div`/`Mod` sets `*approx = true`** in `src/linear.rs`: this guarantees `ProofOutcome::Unknown` instead of unsoundly proving or refuting nonlinear divisibility formulas.

## 2. Backends & Codegen (`src/backend*.rs`, `src/bindgen*.rs`)
- **Always pass `--crate-name <sanitized>` to `rustc`** (`sanitize_crate_name` in `src/backend.rs`): outputs like `unk.generated.rs` contain dots that cause `rustc` to abort with `invalid character '.' in crate name`.
- **C11 left-to-right operand evaluation order**: C11 does not sequence function arguments or binary operands left-to-right. Materialize effectful operands into temporaries in `src/backend_c_expr.rs` (Report 8 / Issue #7).
- **UB-free C11 `--unproved` / `--hybrid` overflow checks**: never perform signed overflow before checking; use widening / unsigned arithmetic helpers in `src/backend_c_helpers.rs`.
- **Internal C11 symbol prefixing**: prefix user/generated functions, structs, fields, enums, and constants (`__fang_fn_`, `__fang_ty_`, etc.) so they cannot collide with C keywords or libc symbols.
- **Rust `bindgen` edge cases**: preserve nested `while`/`for` inside `if` blocks and parenthesize block/unsafe tail expressions before binary operators.

## 3. Fang Language & Contract Ergonomics
- **Quantifier index typing**: inside `forall j in 0..n { ... }`, `j` has type `i64`; index slices with `buf[j as usize]`.
- **Postfix `[` ambiguity after block expressions**: write `return [a, b, c];` instead of a bare `[a, b, c]` tail immediately after an `if { ... }` block.
- **Tight `ensures` vs. bounds-only `ensures`**: run `fang audit --uniqueness --mutate` on critical kernels (`fang_core/self_hosted.fg`, `examples/agent_policy_gate.fg`) to catch under-specified contracts (`COUPLET`) and surviving mutants.
- **In-place byte-validator loops**: for `forall` completeness across disjoint ASCII ranges, branching on the negated gap conditions (`b < 48 || (b > 57 && b < 65) || ...`) avoids DNF branch explosions in the built-in prover.

## 4. Repository Invariants
- **0 external dependencies** in root `Cargo.toml` — std only.
- **Every `src/*.rs` strictly `<= 750` lines** (watch `src/interp.rs` = 750, `src/main.rs` = 746, `src/cli_ai.rs` <= 745). Split cohesive submodules before adding code.
- **Live CalVer only (`YYYY.M.D+HHMM`)** — never jump SemVer and never create unrequested git tags.
- **Run `RUSTFLAGS="-D warnings" cargo test`**, `cert --verify --reprove fang_core/self_hosted.cert.json`, and `loop --judge --record` before shipping.
