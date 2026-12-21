# Fang v0.2

**Fang** is a lightweight, **cross-platform** (Windows, Linux, macOS, WebAssembly) and **multi-agent** verified systems language inspired by [Anthropic's Rattle](https://github.com/anthropics/rattle).

Any AI model or editor — **Claude Code, Gemini / Antigravity, Codex, Cursor, Windsurf**, or your own scripts — can verify, test, run, and compile Fang code using `--format json` or the built-in stdio MCP server (`fang mcp`).

## Why Fang?

- **Not Linux-only**: Runs natively on **Windows**, **Linux**, and **macOS**, and cross-compiles to **WebAssembly (`wasm32-unknown-unknown`)**.
- **Not Claude-only**: Built-in `fang mcp` (Model Context Protocol over stdio), `--format json` with concrete counterexamples & `fix_hint` repair suggestions, plus `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, and `skills/fang/SKILL.md`.
- **Fast & zero-dependency**: Pure Rust `std` (`0` external crates). Compiles in ~2 seconds.

## What Fang Proves at Compile Time

- **Arithmetic safety**: No overflow on `+`, `-`, `*`, unary `-`, signed `MIN / -1`, or narrowing `as` casts.
- **Division & shift safety**: No divide/modulo by zero and no out-of-range shifts (`0 <= shift < bitwidth`).
- **Bounds safety**: Proves `0 <= i && i < buf.len()` for reads and `&mut [T]` writes, eliminating runtime bounds checks in verified binaries (`get_unchecked`, `get_unchecked_mut`).
- **Contracts & termination**: `spec fn`, `requires`, `ensures`, `invariant`, `decreases`, `#[total]`, `assert`, `assume`, and `#[test]`.
- **Multi-file projects**: `import "other.fg";` and `fang.toml` auto-discovery.
- **Soundness gates**: Verified functions cannot call `#[unproved]`; `#[trusted]` calls are tracked as axiom dependencies.

## Quick Start

```powershell
# Install globally on your machine
cargo install --path . --force

# Verify code (human text or machine JSON for AI agents)
fang check examples/buffer_clamp.fg
fang check examples/failing_demo.fg --format json

# Verify & run #[test] functions (native executable or --interp)
fang test examples/buffer_clamp.fg
fang test examples/checksum.fg --interp

# Multi-file project with imports
fang check examples/multi_file/src/main.fg
fang run examples/multi_file/src/main.fg

# Cross-compile to WebAssembly
fang build examples/clamp.fg --target wasm32-unknown-unknown -o target/clamp.wasm

# Start MCP server for any AI assistant
fang mcp

# Generate AGENTS.md, CLAUDE.md, GEMINI.md for any repo
fang agent-setup .
```

## Connect Any AI Agent (MCP)

Add this to Claude Code, Gemini / Antigravity, Codex, Cursor, or Windsurf:

```json
{
  "mcpServers": {
    "fang": {
      "command": "fang",
      "args": ["mcp"]
    }
  }
}
```

Exposed MCP tools: `fang_check`, `fang_test`, `fang_run`, `fang_build`.

## Comparison with Anthropic's Rattle

| Aspect | Rattle | Fang (v0.2) |
|---|---|---|
| Platforms | x86-64 Linux only | Windows, Linux, macOS, WASM32 |
| AI agent support | Claude-oriented skills | Any AI (`fang mcp`, `--format json`, `AGENTS.md`/`CLAUDE.md`/`GEMINI.md`/`SKILL.md`) |
| Build time | 4–6h Bazel bootstrap (32 GiB RAM) | ~2s `cargo build` (0 external crates) |
| Proof engine | AnTT (cubical type theory) | Built-in LIA/Bool SMT prover + SMT-LIB2 / optional Z3 |
| Native backend | Self-hosted x86-64 O3 | `Backend` trait + `RustNativeBackend` (Cranelift planned v0.3) |

## License

Apache-2.0 (see [LICENSE](LICENSE)). Inspired by Anthropic's Rattle research preview.
