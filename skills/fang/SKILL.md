---
name: fang
description: Write, verify, debug, and compile Fang (.fg) programs with formal contracts, loop invariants, termination proofs, and native Windows/WASM builds.
---

# Fang Language Skill

Use this skill when creating, verifying, or debugging `.fg` files in a Fang project.

## Contract Syntax

```rust
spec fn helper(x: i64) -> i64 { x + 1 }

#[total]
pub fn example(buf: &[i64], i: usize, n: i64) -> i64
    requires { i < buf.len() && n >= 0 && n <= 100 }
    ensures { result >= buf[i] || result < buf[i] }
{
    let mut k: i64 = 0;
    while k < n
        invariant { 0 <= k && k <= n }
        decreases { n - k }
    {
        k = k + 1;
    }
    buf[i]
}
```

## Verification Workflow

1. Run `fang check <file.fg> --verbose` to inspect per-function VCs.
2. On **overflow** failures: tighten `requires` bounds or rewrite expressions (e.g. `lo + (hi - lo) / 2` instead of `(lo + hi) / 2`).
3. On **bounds-check** failures: add `requires { index < buf.len() }` or prove `index < buf.len()` via a loop `invariant`.
4. On **invariant-preserved** or **decreases** failures: strengthen loop invariants to capture the exact relationship between loop variables.
5. For non-linear obligations where the built-in LIA solver returns `unknown`, run `fang check <file.fg> --solver auto` (uses Z3 if installed) or inspect with `--emit-smt`.
6. Build verified native binaries with `fang build <file.fg> --release`.
