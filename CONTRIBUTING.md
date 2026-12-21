# Contributing to Fang

Thank you for contributing to Fang. All contributions, issues, docs, and commit messages should be written in **English**.

## Hard Repository Invariants

1. **Zero external crate dependencies** in root `Cargo.toml` (`[dependencies]` must stay empty).
2. **100% headless / zero-GUI** — no windowing, editor UI, or desktop toolkit code.
3. **File size limit**: every `.rs` file under `src/` must be **<= 750 lines**. Split cohesive submodules instead of growing a file past 750 lines.
4. **CalVer versioning**: update `Cargo.toml` using date-and-time CalVer (`YYYY.M.D+HHMM`, e.g., `2026.12.21+0950`). Never bump major/minor SemVer.
5. **Never weaken locked benchmarks or tests**: do not weaken existing contracts, fuzzers, or locked scorecard tasks in `src/eval.rs`.

## Verification Gates

Run these before opening a pull request:

```bash
# Full test & soundness fuzz suite (must pass 100% with 0 warnings)
cargo test

# Release build + locked scorecard check (must report soundness_bugs: 0)
cargo build --release
./target/release/fang eval --format json

# Compare against recorded history
./target/release/fang loop --judge
```

On Windows PowerShell, invoke `.\target\release\fang.exe` instead of `./target/release/fang`.
When benchmarking a performance change, run one warm-up pass before recording (`fang loop --judge` followed by `fang loop --judge --record`) so OS executable scanning does not skew measurements.

## Adding a Systems Test or Stdlib Module

- New end-to-end verified systems tests belong in `tests/` and should be written as `#[total]` Fang code verified by `verify_program` and executed against real inputs via `run_interpreted` (and native builds where relevant).
- Only add new embedded `std/*.fg` modules when actively used by real programs and verified clean by CI.
- Check line counts across `src/*.rs`:
  - **Linux/macOS**: `wc -l src/*.rs | sort -n`
  - **PowerShell**: `Get-ChildItem src\*.rs | ForEach-Object { [PSCustomObject]@{ Lines = (Get-Content $_.FullName).Count; File = $_.Name } } | Sort-Object Lines -Descending`

## License

By contributing, you agree that your contributions will be licensed under the [Apache-2.0 License](LICENSE).
