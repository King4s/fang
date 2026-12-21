---
name: fang
description: Write, formally verify, test, explain, debug, and compile Fang (.fg) programs on Windows, Linux, macOS, and WebAssembly using CLI JSON output or the built-in fang mcp server.
---

# Fang v0.3 Language Skill (Multi-Agent)

Use this skill with **any AI agent** (Claude, Gemini, Codex, Cursor, Windsurf, or custom tools) to write and verify `.fg` programs.

## Key Commands

- `fang check [file.fg] --format json` — verify contracts; returns `ok`, `failures`, `counterexample`, and `fix_hint`.
- `fang test [file.fg] --format json` — verify and execute all `#[test]` functions (add `--interp` for instant runs).
- `fang explain [file.fg] --format json` — inspect structs, enums, functions, contracts, and proof status.
- `fang run [file.fg]` — verify, compile natively, and execute.
- `fang build [file.fg] --target wasm32-unknown-unknown -o out.wasm` — cross-compile to WebAssembly.
- `fang mcp` — stdio MCP server exposing `fang_check`, `fang_test`, `fang_run`, `fang_explain`, and `fang_build`.

## Embedded Stdlib

- `import "std/math.fg";` — `min_i64`, `max_i64`, `clamp_i64`, `abs_i64`, `midpoint_usize`
- `import "std/option.fg";` — `OptionI64`, `OptionUsize`, `unwrap_or_i64`, `unwrap_or_usize`, `is_some_i64`
- `import "std/slice.fg";` — `slice_at_i64`, `slice_fill_i64`

## v0.3 Syntax Highlights

```rust
import "std/option.fg";

#[total]
pub fn clamp_all(buf: &mut [i64], lo: i64, hi: i64)
    requires { lo <= hi }
    ensures { forall k in 0..buf.len() { lo <= buf[k] && buf[k] <= hi } }
{
    for i in 0..buf.len()
        invariant { forall k in 0..i { lo <= buf[k] && buf[k] <= hi } }
    {
        let v = buf[i];
        if v < lo {
            buf[i] = lo;
        } else if v > hi {
            buf[i] = hi;
        }
    }
}
```

Also supported: `enum`, exhaustive `match`, struct field mutation (`c.val = c.val + 1;`), bitwise `& | ^ << >>`, bounded `a * b` interval proofs, and mutual recursion detection on `#[total]`.
