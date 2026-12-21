---
name: fang
description: Write, formally verify, test, debug, and compile Fang (.fg) programs on Windows, Linux, macOS, and WebAssembly using CLI JSON output or the built-in fang mcp server.
---

# Fang Language Skill (Multi-Agent)

Use this skill with **any AI agent** (Claude, Gemini, Codex, Cursor, Windsurf, or custom tools) to write and verify `.fg` programs.

## Key Commands

- `fang check [file.fg] --format json` — verify contracts; returns `ok`, `failures`, `counterexample`, and `fix_hint`.
- `fang test [file.fg] --format json` — verify and execute all `#[test]` functions (add `--interp` for fast interpreted runs).
- `fang run [file.fg]` — verify, compile natively, and execute.
- `fang build [file.fg] --target wasm32-unknown-unknown -o out.wasm` — cross-compile to WebAssembly.
- `fang mcp` — stdio MCP server exposing `fang_check`, `fang_test`, `fang_run`, and `fang_build`.

## v0.2 Syntax Highlights

```rust
import "math.fg";

#[total]
pub fn clamp_all(buf: &mut [i64], lo: i64, hi: i64)
    requires { lo <= hi }
{
    let mut i: usize = 0;
    while i < buf.len()
        invariant { i <= buf.len() }
        decreases { buf.len() - i }
    {
        let v = buf[i];
        if v < lo {
            buf[i] = lo;
        } else if v > hi {
            buf[i] = hi;
        }
        i = i + 1;
    }
}

#[test]
fn test_clamp() {
    let mut data: [i64; 3] = [-5, 50, 200];
    clamp_all(data, 0, 100);
}
```

## Supported Types & Ops

- Integers: `i64`, `u64`, `i32`, `u32`, `u8`, `usize`
- Other: `bool`, `&str`, `()`, `&[T]`, `&mut [T]`, `[T; N]`, `struct`
- Bitwise & shifts (shift bounds proved automatically!): `&`, `|`, `^`, `<<`, `>>`
- Attributes: `#[total]`, `#[test]`, `#[trusted]`, `#[unproved]`

## Repair Loop for Agents

1. Call `fang_check` (MCP) or `fang check <file.fg> --format json`.
2. Read each entry in `failures[]`: inspect `kind`, `counterexample`, and `fix_hint`.
3. Tighten `requires`, strengthen loop `invariant`, adjust `decreases`, or guard shifts/divisions/indexing.
4. Re-run until `"ok": true`, then run `fang test` to confirm behavior.
