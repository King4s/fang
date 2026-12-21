# Fang v0.2 Architecture

## Pipeline

```text
.fg files + fang.toml
  -> loader.rs       (multi-file import graph + file_id spans)
  -> lexer.rs        (tokens: contracts, strings, bitwise, shifts, imports)
  -> parser.rs + parser_expr.rs
  -> typecheck.rs + typecheck_expr.rs (&mut [T], &str, bitwise, #[test], totality)
  -> formula.rs + vcgen.rs + vcgen_expr.rs (SSA symbolic execution -> VCs)
  -> linear.rs + prover.rs (pure-Rust LIA/Bool SMT solver; optional Z3 via smtlib.rs)
  -> json.rs         (structured JSON reports, counterexamples, actionable fix_hint)
  -> mcp.rs          (stdio JSON-RPC 2.0 MCP server for any AI client)
  -> backend.rs      (Backend trait -> RustNativeBackend: Windows/Linux/macOS/WASM/tests)
     or interp.rs    (fast direct AST interpreter + #[test] runner)
```

## Module Size Policy

Every source file under `src/` is kept strictly `<= 750` lines with zero external crate dependencies.

## Multi-Agent Design

- **`fang check --format json`** emits machine-readable `ok`, `functions`, `failures`, `counterexample`, and `fix_hint` fields so any LLM loop can self-repair failing proofs without scraping terminal text.
- **`fang mcp`** exposes `fang_check`, `fang_test`, `fang_run`, and `fang_build` over standard MCP stdio JSON-RPC 2.0.
- **Universal docs**: `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, and `skills/fang/SKILL.md`.

## Future Roadmap

- **v0.3**: Direct Cranelift native codegen backend (removing the `rustc` dependency for native builds).
- **v0.4**: Verified mini-stdlib (`Vec`, `Option`, checked parsing, sorting/searching).
