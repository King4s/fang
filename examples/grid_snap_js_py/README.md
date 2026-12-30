# Grid-Snap Integration Example (JS & Python)

A self-contained, zero-dependency integration example inspired by a real 3D configurator field report:
snap integer coordinates in `[-1_000_000, 1_000_000]` (mm) to a multiple of `248` within `[x - 123, x + 124]`.

## Files

- `grid_snap.fg` — verified `#[total] #[pure] #[no_alloc] #[no_recursion]` Fang kernel + `#[test]` boundary checks.
- `grid_snap_bug.fg` — intentional off-by-one regression (`+ 123` instead of `+ 124`) that Fang rejects.
- `cases.jsonl` — 15 boundary and interior recorded cases.
- `cases_bad_float.jsonl` — demonstrates `verified: true`, `replay_passed: false`, `ok: false`, exit code `1`.
- `check_js.mjs` — Node.js gate + direct-WASM differential check over all **4,003 values** (`-2000..=2000` plus both domain endpoints).
- `check_py.py` — Python gate + optional `ctypes` C11 differential check over all **4,003 values** (prints `[FANG-SKIP]` cleanly if `gcc`/`clang` is absent).

## Strict CI Gate Condition

Always check **exit code, proof status, replay status, and minimum case count** together — `verified: true` alone only proves the `.fg` code satisfies its own contracts, not that replay matched your JSONL oracle:

```bash
fang port check grid_snap.fg snap_248 cases.jsonl --min-cases 15 --format json
```

Pass condition:

```text
exit_code == 0 && ok == true && status == "pass" && verified == true && proof_passed == true && replay_passed == true && cases_passed >= 15
```

## Run

```bash
# Happy path & regression rejection
fang check grid_snap.fg --format json
fang test grid_snap.fg --format json
fang check grid_snap_bug.fg --format json   # expected: non-zero exit + counterexample

# End-to-end JS and Python runners (override binary path with FANG_BIN if needed)
node check_js.mjs
python3 check_py.py
```
