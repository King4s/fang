# Fang v1.0 Architecture

```text
.fg files + fang.toml + embedded stdlib (stdlib.rs)
  -> loader.rs           (multi-file import graph + virtual std/*)
  -> lexer.rs            (ints, f64 floats, strings, contracts, generics, ?)
  -> parser.rs + parser_expr.rs
  -> mono.rs             (monomorphizes generic structs/enums)
  -> typecheck.rs + typecheck_expr.rs + typecheck_resolve.rs
  -> borrow.rs           (move tracking E0260 + mutable alias E0261)
  -> formula.rs + vcgen.rs + vcgen_expr.rs
  -> quant.rs + linear.rs + prover.rs + smtlib.rs
  -> cache.rs            (incremental FNV-1a per-function proof cache)
  -> json.rs             (JSON reports, counterexamples, fix_hint)
  -> lsp.rs              (stdio LSP server for VS Code/Cursor/Windsurf)
  -> mcp.rs              (stdio MCP server — 7 tools for any AI)
  -> backend.rs + backend_expr.rs (RustNativeBackend: Win/Linux/Mac/WASM)
  -> backend_c.rs        (portable C11 backend)
  -> bindgen.rs          (C / TS+WASM / Python ctypes DLL / Rust export)
  -> interp.rs           (checked direct AST interpreter)
```

Every `.rs` file in `src/` is kept strictly **<= 750 lines** with **0 external crate dependencies** in root `Cargo.toml`.
