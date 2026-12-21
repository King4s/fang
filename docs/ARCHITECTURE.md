# Fang Architecture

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
  -> repair.rs           (verified contract auto-repair v2: multi-round + casts + caller preconditions)
  -> witness.rs          (executable counterexample replay + #[test] repro generator)
  -> eval.rs             (locked deterministic version-to-version scorecard)
  -> loop_engine.rs      (adaptive self-stopping improvement loop engine)
  -> cert.rs             (pure-Rust SHA-256 tamper-evident proof certificates)
  -> json.rs             (JSON reports, counterexamples, fix_hint)
  -> batch.rs            (high-throughput NDJSON stdio batch worker)
  -> lsp.rs              (headless stdio LSP server)
  -> mcp.rs + mcp_tools.rs (stdio MCP server — 13 tools for any AI)
  -> backend.rs + backend_expr.rs (RustNativeBackend: Win/Linux/Mac/WASM)
  -> backend_c.rs        (portable C11 backend)
  -> bindgen.rs          (C / TS / JS+WASM / Python / Go / Rust / LLM tool schema)
  -> interp.rs           (checked direct AST interpreter)
```

Every `.rs` file in `src/` is kept strictly **<= 750 lines** with **0 external crate dependencies** in root `Cargo.toml`.
