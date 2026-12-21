---
name: fang
description: Write, formally verify, test, explain, export (C/TS/Python/Rust), and compile Fang v1.0 (.fg) programs on Windows, Linux, macOS, and WebAssembly via CLI, LSP, or the 7-tool fang mcp server.
---

# Fang v1.0 Language Skill (Multi-Agent)

Works with **any AI agent** (Claude, Gemini, Codex, Cursor, Windsurf, VS Code).

## Key Commands

- `fang check [file.fg] --cache --format json`
- `fang test [file.fg] --format json`
- `fang explain [file.fg] --format json`
- `fang bindgen <file.fg> --lang c|ts|python|rust -o <dir>`
- `fang build <file.fg> --backend c --emit-c`
- `fang doctor`
- `fang lsp` (stdio LSP server; VS Code extension in `editors/vscode/`)
- `fang mcp` (7 tools: `fang_check`, `fang_test`, `fang_run`, `fang_explain`, `fang_verify_fn`, `fang_stdlib_docs`, `fang_build`)

## v1.0 Features

- Types: `i64`, `u64`, `i32`, `u32`, `u8`, `usize`, `f64`, `bool`, `&str`, `String`, `&[T]`, `&mut [T]`, `[T; N]`, `Vec<T>`, `struct`, generic `enum`/`struct` (`Option<T>`, `Result<T, E>` + `?` operator)
- Embedded stdlib: `std/core.fg`, `std/math.fg`, `std/option.fg`, `std/slice.fg`, `std/io.fg`, `std/ui.fg`
- Ownership & borrow checking (`E0260` use-after-move, `E0261` mutable aliasing)
- Proofs: overflow, div-by-zero (int + `f64`), `sqrt_f64 >= 0`, shift bounds, slice/array/`Vec` bounds, `forall`, interval mul, mutual recursion detection
