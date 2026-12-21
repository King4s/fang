# Fang

**Fang** is a lightweight, Windows-first verified systems language inspired by [Anthropic's Rattle](https://github.com/anthropics/rattle).

Where Rattle uses AnTT + a Linux-only Bazel bootstrap, Fang provides a zero-dependency Rust compiler, verification condition generator (VCGen), pure-Rust linear integer arithmetic prover (with optional Z3 fallback), fast interpreter, and a multi-target native backend targeting **Windows x64 (`.exe`)**, **WebAssembly (`wasm32-unknown-unknown`)**, and **Linux x64**.

## Key Features (v0.1)

- **Contracts & specs**: `spec fn`, `requires { ... }`, `ensures { ... }`, `invariant { ... }`, `decreases { ... }`, `assert { ... }`, `assume { ... }`.
- **Automatic safety proofs**:
  - Integer overflow freedom for `+`, `-`, `*`, unary `-`, signed `MIN / -1`, and casts (`as`).
  - Division/modulo by zero freedom.
  - Bounds-check freedom for slice/array indexing (`0 <= idx && idx < buf.len()`).
- **Termination checking**: `#[total]` functions require `decreases { ... }` measures on `while` loops and prove non-negativity and strict decrease on every iteration.
- **Zero-cost verified binaries**: In verified builds, Fang eliminates proven bounds checks (`get_unchecked`) and arithmetic overflow checks (`unchecked_add`/`unchecked_sub`/`unchecked_mul`), and erases `spec fn` and `assert`.
- **Soundness gates**: Verified functions cannot call `#[unproved]` functions. Calling `#[trusted]` functions is explicitly tracked and reported as an axiom dependency.
- **Pure Rust, zero external dependencies**: Builds and tests offline in seconds on Windows, Linux, and macOS.

## Quick Start

```powershell
# Build Fang
cargo build --release

# Verify examples
cargo run -- check examples/clamp.fg
cargo run -- check examples/safe_slice.fg
cargo run -- check examples/binary_search.fg

# See Fang reject unsafe code with a counterexample
cargo run -- check examples/failing_demo.fg

# Verify, compile to native Windows .exe, and run
cargo run -- run examples/clamp.fg

# Cross-compile to WebAssembly
cargo run -- build examples/clamp.fg --target wasm32-unknown-unknown -o target/clamp.wasm

# Inspect generated verified Rust code
cargo run -- build examples/safe_slice.fg --emit-rs -o target/safe_slice.exe

# Run via built-in interpreter (no rustc invocation)
cargo run -- run examples/binary_search.fg --interp

# List installed rustc targets
cargo run -- targets
```

## CLI Commands

| Command | Description |
|---|---|
| `fang check <file.fg> [--solver builtin\|z3\|auto] [--emit-smt] [--verbose]` | Parse, typecheck, generate VCs, and verify contracts. |
| `fang build <file.fg> [-o <out>] [--release] [--target <triple>] [--unproved] [--emit-rs] [--emit-smt]` | Verify and compile to native `.exe`, ELF, or `.wasm`. |
| `fang run <file.fg> [--interp] [--release] [--unproved]` | Verify and run natively or via built-in interpreter. |
| `fang init <dir>` | Scaffold a new Fang project (`fang.toml`, `src/main.fg`, `AGENTS.md`). |
| `fang targets` | List installed `rustc` cross-compilation targets. |

## Example

```rust
spec fn larger(x: i64, y: i64) -> i64 {
    if x < y { y } else { x }
}

#[total]
pub fn max(x: i64, y: i64) -> i64
    ensures { result == larger(x, y) }
    ensures { result >= x && result >= y }
{
    if x < y { y } else { x }
}

#[total]
pub fn at(buf: &[i64], index: usize) -> i64
    requires { index < buf.len() }
{
    buf[index] // Bounds check proved & eliminated in verified native code
}
```

## Comparison with Anthropic's Rattle

| Aspect | Rattle | Fang (v0.1) |
|---|---|---|
| Platform | x86-64 Linux only | Windows x64, WASM32, Linux x64 |
| Build time | 4–6h Bazel bootstrap (32 GiB RAM) | ~2s `cargo build` (0 external crates) |
| Proof engine | AnTT (Cartesian cubical type theory) | Built-in LIA/Bool SMT prover + SMT-LIB2 / optional Z3 |
| Native backend | Verified self-hosted x86-64 O3 | `Backend` trait + `RustNativeBackend` (Cranelift planned v0.2) |

## Roadmap

- **v0.2**: Direct Cranelift native codegen backend (no `rustc` dependency for compiling `.fg` to `.exe`/ELF).
- **v0.3**: Ownership/borrow checking, mutable slice updates, and richer loop invariants.
- **v0.4**: Verified mini-stdlib (`Vec`, `Option`, checked parsing, slice algorithms).

## License

Apache-2.0 (see [LICENSE](LICENSE)). Inspired by Anthropic's Rattle research preview.
