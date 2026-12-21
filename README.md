# Fang v0.3

**Fang** is a lightweight, **cross-platform** (Windows, Linux, macOS, WebAssembly) and **multi-agent** verified systems language inspired by [Anthropic's Rattle](https://github.com/anthropics/rattle).

Any AI model or editor — **Claude Code, Gemini / Antigravity, Codex, Cursor, Windsurf**, or your own scripts — can verify, test, explain, run, and compile Fang code via `--format json` or the built-in stdio MCP server (`fang mcp`).

## What's New in v0.3

- **Smarter prover (pure Rust, zero deps)**:
  - **Array read-after-write** (McCarthy `store`/`select` axioms)
  - **Bounded quantifiers**: `forall k in lo..hi { P(k) }` in `requires`/`ensures`/`invariant` (proves properties across entire slices!)
  - **Sound interval multiplication** for `a * b` overflow checks when operands are bounded
  - **Mutual recursion detection** (`a -> b -> a`) on `#[total]` functions
- **Richer language**:
  - `enum` and exhaustive `match` (compile-time error if a variant is missed)
  - `for i in start..end invariant { ... } { ... }` loops
  - Struct field mutation (`c.val = c.val + 1;`)
  - **Embedded verified standard library**: `import "std/math.fg";`, `import "std/option.fg";`, `import "std/slice.fg";`
- **Better tooling & distribution**:
  - `fang explain [file.fg] --format json` and `fang_explain` MCP tool (5 MCP tools total)
  - Automated **Windows / Linux / macOS GitHub Releases** workflow (`.github/workflows/release.yml`)

## Quick Start

```powershell
# Install globally
cargo install --path . --force

# Verify full functional correctness over a whole slice
fang check examples/buffer_clamp.fg

# Verify & test enums, match, stdlib, interval mul, and struct mutation
fang test examples/option_search.fg
fang run examples/option_search.fg

# Machine-readable JSON with counterexamples and fix_hint for any AI
fang check examples/failing_demo.fg --format json
fang explain examples/option_search.fg --format json

# Cross-compile to WebAssembly
fang build examples/clamp.fg --target wasm32-unknown-unknown -o target/clamp.wasm

# Start MCP server for any AI assistant
fang mcp
```

## Connect Any AI Agent (MCP)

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

Exposed MCP tools: `fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_build`.

## License

Apache-2.0 (see [LICENSE](LICENSE)). Inspired by Anthropic's Rattle research preview.
