# Fang v1.0

**Fang** is a lightweight, zero-dependency, **cross-platform** (Windows, Linux, macOS, WebAssembly) and **multi-agent** verified systems language inspired by [Anthropic's Rattle](https://github.com/anthropics/rattle).

Any AI model or editor — **Claude Code, Gemini / Antigravity, Codex, Cursor, Windsurf, VS Code**, or custom tools — can write, formally verify, test, explain, and export Fang code to **C, TypeScript (WASM), Python, or Rust**.

## Highlights in v1.0

- **Rich Verified Language**: `i64`/`u64`/`i32`/`u32`/`u8`/`usize`, **`f64`**, **`Vec<T>`**, **`String`/`&str`**, **generics** (`Option<T>`, `Result<T, E>` + `?` operator), `enum` + exhaustive `match`, `struct` mutation, `for` & `while` loops, bitwise/shifts, `forall` bounded quantifiers, `#[total]`, `#[test]`, and **ownership/borrow checking** (`E0260` use-after-move, `E0261` mutable aliasing).
- **Zero-Dependency Proof Engine**: Built-in LIA/Bool SMT solver with McCarthy array axioms, array-index congruence, Skolemization, sound interval multiplication, mutual recursion detection, incremental FNV-1a cache (`--cache`), optional Z3 (`--solver auto`), and a **220-program differential soundness fuzzer**.
- **Best-in-Class Multi-Agent & Editor DX**:
  - `fang lsp` (stdio LSP server + included VS Code/Cursor/Windsurf extension in [`editors/vscode/`](editors/vscode/))
  - `fang mcp` (7 stdio MCP tools: `fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`)
  - `--format json` with counterexamples and actionable `fix_hint` suggestions
- **Portable Backends & Cross-Language Export**:
  - `RustNativeBackend` (Windows `.exe`, Linux ELF, macOS, WASM32)
  - `CBackend` (`--backend c` / `--emit-c`) — portable C11 output
  - `fang bindgen <file.fg> --lang c|ts|python|rust` — export verified modules anywhere!
- **Embedded Standard Library**: `std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg`, `std/io.fg`, `std/ui.fg`.

## Quick Start

```powershell
# Install globally
cargo install --path . --force

# Check toolchain
fang doctor

# Verify, test & run the full v1.0 showcase
fang check examples/v1_showcase.fg --cache
fang test examples/v1_showcase.fg
fang run examples/v1_showcase.fg

# Export verified functions to C, TypeScript/WASM, Python, or Rust
fang bindgen examples/clamp.fg --lang ts -o dist/ts
fang bindgen examples/clamp.fg --lang python -o dist/py
fang bindgen examples/clamp.fg --lang c -o dist/c

# Start LSP (editors) or MCP (any AI assistant)
fang lsp
fang mcp
```

See [docs/ROADMAP.md](docs/ROADMAP.md) and [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

## License

Apache-2.0 (see [LICENSE](LICENSE)). Inspired by Anthropic's Rattle research preview.
