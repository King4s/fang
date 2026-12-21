# CLAUDE.md

See [AGENTS.md](AGENTS.md) and [skills/fang/SKILL.md](skills/fang/SKILL.md) for full instructions.

Quick commands:
- `fang check [file.fg] --format json` — verify contracts and get structured `fix_hint` output.
- `fang test [file.fg]` — verify and run `#[test]` functions.
- `fang explain [file.fg] --format json` — inspect structs, enums, functions, and proof status.
- `fang run [file.fg]` — verify and run natively (Windows/Linux/macOS).
- `fang mcp` — built-in stdio MCP server (`fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_build`).
