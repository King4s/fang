# Fang v0.3 Architecture

## Pipeline

```text
.fg files + fang.toml + embedded stdlib (stdlib.rs)
  -> loader.rs          (multi-file import graph + virtual std/ modules)
  -> lexer.rs           (tokens: contracts, enum, match, for, forall, strings, bitwise)
  -> parser.rs + parser_expr.rs
  -> typecheck.rs + typecheck_expr.rs + typecheck_resolve.rs (exhaustiveness, mutual recursion)
  -> formula.rs + vcgen.rs + vcgen_expr.rs (Store/Select, Tag/Payload, Forall, for-loops, field updates)
  -> quant.rs           (Skolemization & candidate term instantiation for forall)
  -> linear.rs + prover.rs (McCarthy rewrites, interval mul for a*b, GCD/Fourier-Motzkin; Z3 optional via smtlib.rs)
  -> json.rs            (structured JSON reports, counterexamples, actionable fix_hint)
  -> mcp.rs             (stdio JSON-RPC 2.0 MCP server: 5 tools incl. fang_explain)
  -> backend.rs + backend_expr.rs (RustNativeBackend: Windows/Linux/macOS/WASM/tests)
     or interp.rs       (direct AST interpreter + #[test] runner)
```

## Module Size Policy

Every `.rs` file in `src/` is strictly **<= 750 lines** with zero external crate dependencies.

## Soundness Rules

- All solver arithmetic uses checked `i128` operations; overflow degrades to `Unknown`.
- Non-linear multiplication uses sound corner-interval bounds (`checked_mul`) and keeps `approx = true` when exactness isn't guaranteed.
- Positive `forall` quantifiers over symbolic ranges keep `approx = true` so incomplete instantiation can prove UNSAT safely without producing false `Refuted` results.
