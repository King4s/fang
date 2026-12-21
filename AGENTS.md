# AGENTS.md — Working with Fang

**Fang v0.3** is a cross-platform, multi-agent verified systems language (Windows, Linux, macOS, WASM32) with zero external Rust dependencies.

## Commands (Works for Any AI Agent)

- Verify (JSON + `fix_hint`): `fang check [file.fg] --format json`
- Verify + run `#[test]` functions: `fang test [file.fg] --format json`
- Inspect APIs, contracts, and proof status: `fang explain [file.fg] --format json`
- Build & run natively: `fang run [file.fg]` (or `--interp`)
- Cross-compile WASM: `fang build [file.fg] --target wasm32-unknown-unknown -o out.wasm`
- Built-in MCP server (5 tools): `fang mcp`

## Embedded Standard Library

- `import "std/math.fg";` (`min_i64`, `max_i64`, `clamp_i64`, `abs_i64`, `midpoint_usize`)
- `import "std/option.fg";` (`OptionI64`, `OptionUsize`, `unwrap_or_i64`, `unwrap_or_usize`, `is_some_i64`)
- `import "std/slice.fg";` (`slice_at_i64`, `slice_fill_i64`)

## MCP Configuration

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

## Repo Rules

- Keep every `.rs` file in `src/` strictly **<= 750 lines**.
- Keep `Cargo.toml` free of external dependencies unless explicitly approved.
- Never make the prover claim `Proved` on overflow or approximation.
