# Fang Architecture

```text
.fg files + fang.toml + embedded stdlib (stdlib.rs — 13 modules)
  -> loader.rs           (multi-file import graph + virtual std/*)
  -> lexer.rs            (zero-alloc byte lexer: ints, f64, strings, contracts, generics, ?)
  -> parser.rs + parser_expr.rs (AST parser including [val; N] repeat arrays)
  -> mono.rs             (monomorphizes generic structs/enums)
  -> typecheck.rs + typecheck_expr.rs + typecheck_resolve.rs
  -> borrow.rs           (move tracking E0260 + mutable alias E0261)
  -> formula.rs + vcgen.rs + vcgen_call.rs + vcgen_expr.rs
  -> quant.rs + linear.rs + linear_fm.rs + prover.rs + prover_lift.rs + smtlib.rs
     (zero-clone flat-conj fast path, goal splitting, COI pruning, lazy allocations)
  -> cache.rs            (incremental FNV-1a per-function proof cache)
  -> repair.rs + repair_syn.rs (verified contract auto-repair v4)
  -> witness.rs          (executable counterexample replay + #[test] repro generator)
  -> eval.rs             (locked deterministic version-to-version scorecard)
  -> loop_engine.rs      (adaptive self-stopping improvement loop engine)
  -> cert.rs             (pure-Rust SHA-256 tamper-evident proof certificates)
  -> json.rs             (JSON reports, counterexamples, fix_hint)
  -> cli_cmd.rs + cli_ai.rs + main.rs (headless CLI surface)
  -> batch.rs            (high-throughput NDJSON stdio batch worker)
  -> lsp.rs              (headless stdio LSP server)
  -> mcp.rs + mcp_tools.rs (stdio MCP server — 13 tools for any AI)
  -> backend.rs + backend_expr.rs (RustNativeBackend: Win/Linux/Mac/WASM32)
  -> backend_c.rs        (portable C11 backend with full if/else-if/while control flow)
  -> bindgen.rs          (C / TS / JS+WASM / Python / Go / Rust / LLM tool schema)
  -> interp.rs + interp_val.rs (checked direct AST interpreter)
```

Every `.rs` file in `src/` is kept strictly **<= 750 lines** with **0 external crate dependencies** in root `Cargo.toml`.
