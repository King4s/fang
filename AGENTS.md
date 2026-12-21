# AGENTS.md — Working with Fang

**Fang** is a cross-platform, multi-agent verified systems language (Windows, Linux, macOS, WASM32) with zero external Rust dependencies.

## Commands (Works for Any AI Agent)

- Verify (JSON + `fix_hint`): `fang check [file.fg] --format json`
- Verify + run `#[test]` functions: `fang test [file.fg] --format json`
- Build & run natively: `fang run [file.fg]` (or `--interp` for instant execution)
- Cross-compile WASM: `fang build [file.fg] --target wasm32-unknown-unknown -o out.wasm`
- Built-in MCP server (stdio JSON-RPC 2.0): `fang mcp`
- Generate agent docs in a project: `fang agent-setup [dir]`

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
- Never make the prover claim `Proved` on overflow or approximation; return `Unknown` when uncertain.
- See [skills/fang/SKILL.md](skills/fang/SKILL.md) for contract syntax and repair patterns.
