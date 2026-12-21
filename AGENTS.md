# AGENTS.md — Working with Fang

This repository contains **Fang**, a lightweight, zero-dependency Rust compiler and formal verifier for `.fg` programs.

## Essential Commands

- Build & test: `cargo test`
- Check a program: `cargo run -- check examples/clamp.fg`
- Run natively (Windows `.exe`): `cargo run -- run examples/clamp.fg`
- Run via interpreter: `cargo run -- run examples/safe_slice.fg --interp`
- Build WASM: `cargo run -- build examples/clamp.fg --target wasm32-unknown-unknown -o target/clamp.wasm`

## Rules

- Keep every source file in `src/` strictly under **750 lines**.
- Keep `Cargo.toml` free of external dependencies unless explicitly approved.
- Never make the prover claim `Proved` on overflow or approximation; return `Unknown` when uncertain.
- See [skills/fang/SKILL.md](skills/fang/SKILL.md) for writing and verifying `.fg` contracts.
