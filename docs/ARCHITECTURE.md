# Fang Architecture

## Pipeline

```text
.fg source
  -> lexer.rs      (tokens + line/col spans)
  -> parser.rs     (AST with unique Expr IDs)
  -> typecheck.rs  (CheckedProgram + expr_types + totality & axiom checks)
  -> vcgen.rs      (SSA symbolic execution -> VerificationCondition[])
  -> prover.rs     (Built-in LIA/Bool solver; optional Z3 via smtlib.rs)
  -> backend.rs    (Backend trait -> RustNativeBackend -> native .exe / .wasm)
     or interp.rs  (fast direct AST interpreter)
```

## Module Responsibilities

- `src/ast.rs`: `Span`, `Diagnostic` (with caret rendering), `Type` (exact 64-bit integer bounds), AST nodes, and `CheckedProgram`.
- `src/lexer.rs`: Tokenizes keywords, contracts (`requires`, `ensures`, `invariant`, `decreases`), `==>`, hex/decimal literals with `_`, and comments.
- `src/parser.rs`: Recursive-descent + precedence-climbing parser with `allow_struct_lit` disambiguation (matching `rustc`).
- `src/typecheck.rs`:
  - Checks structs, pure `spec fn`, and runtime `fn` definitions.
  - Enforces `result` only in `ensures`, boolean contracts, and integer `decreases`.
  - Enforces `#[total]` loops have `decreases` and rejects direct unverified recursion.
  - Prevents verified functions from calling `#[unproved]` functions and records `#[trusted]` axiom dependencies.
- `src/formula.rs`: Symbolic `Term`, `Formula`, `VcKind`, `VerificationCondition`, and state-merging helpers (`SymVal`, `merge_sym_val`, `collect_modified_vars`).
- `src/vcgen.rs`:
  - Tracks symbolic environment, path conditions, and type bounds.
  - Inlines `spec fn` definitions cleanly (up to depth 8 before falling back to uninterpreted `Term::App`).
  - Emits VCs for overflow, division/modulo safety, slice/array bounds, preconditions, postconditions, assertions, loop invariant init/preservation, and termination measure non-negativity/decrease.
  - Uses `Term::Ite` to merge modified variables across `if`/`else` branches and havocs modified variables at `while` loop boundaries.
- `src/linear.rs`: Pure-Rust linear integer arithmetic solver (`LinearIneq`, `LinExpr`, GCD normalization, interval propagation, Fourier-Motzkin variable elimination, and witness extraction).
- `src/prover.rs`:
  - Refutes `premises ∧ ¬goal`.
  - Lifts `Ite` terms and axiomatizes truncating integer `Div`/`Mod` exactly for positive constant divisors (`a == k*q + r` with sign-appropriate remainder bounds).
  - Runs NNF conversion, constant folding, and DPLL branch splitting (including `a != b` into `a < b || a > b`), delegating conjunctions to `linear.rs`.
  - Guards every arithmetic step with `checked_mul`/`checked_add`/`checked_sub`; overflow or non-linear/uninterpreted terms safely return `Unknown` rather than unsoundly claiming `Proved` or `Refuted`.
- `src/smtlib.rs`: Emits valid SMT-LIB2 `QF_NIA` scripts and optionally invokes `z3 -in`.
- `src/backend.rs`: Defines the `Backend` trait and implements `RustNativeBackend`:
  - Verified builds emit `unchecked_add`/`unchecked_sub`/`unchecked_mul` and `get_unchecked`, erasing `spec fn` and `assert`.
  - `--unproved` builds retain standard checked Rust operations and emit runtime `assert!` for preconditions/assertions.
  - `wasm32-unknown-unknown` builds export `pub extern "C" fn` functions as a `cdylib`.
- `src/interp.rs`: Checked direct interpreter for fast testing (`fang run --interp`).

## Future Backend: Cranelift (v0.2)

The `Backend` trait isolates codegen behind:
- `fn name(&self) -> &'static str`
- `fn emit_source(&self, checked: &CheckedProgram, opts: &CodegenOptions) -> String`
- `fn build(&self, checked: &CheckedProgram, opts: &CodegenOptions) -> Result<BuildArtifact, String>`

A v0.2 `CraneliftBackend` can lower `CheckedProgram` directly to native machine code (Windows PE/COFF, Linux ELF, macOS Mach-O) without invoking `rustc`, while preserving the exact same verification front-end and proof obligations.
