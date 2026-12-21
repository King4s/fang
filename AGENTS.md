# AGENTS.md — Working with Fang v1.0 (Headless / Pure AI)

**Fang v1.0** is a zero-GUI, zero-dependency, cross-platform (Windows, Linux, macOS, WASM32) verified systems language built for any AI agent and embeddable anywhere.

## Commands (Any AI Agent)

- Drop universal AI configs into any project: `fang agent-setup [dir]` (generates `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.mcp.json`, `skills/fang/SKILL.md`)
- Verify (incremental JSON + `fix_hint`): `fang check [file.fg] --cache --format json`
- Verify + run `#[test]`: `fang test [file.fg] --format json`
- Explain APIs & proof status: `fang explain [file.fg] --format json`
- Build & run natively: `fang run [file.fg]` (or `--interp`)
- Export to C / TS(WASM) / Python / Rust: `fang bindgen <file.fg> --lang c|ts|python|rust -o <dir>`
- Portable C11 emit: `fang build <file.fg> --backend c --emit-c`
- Toolchain diagnostics: `fang doctor`
- Headless LSP server: `fang lsp`
- MCP server (7 tools): `fang mcp` (`fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`)

## Embedded Stdlib

`std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg`, `std/io.fg`
