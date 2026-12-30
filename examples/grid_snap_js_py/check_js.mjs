// Zero-dependency Node.js integration example for Fang.
// Demonstrates:
//   1. Strict `fang port check` gate (exit code + ok + verified + replay_passed + cases_passed)
//   2. Distinguishing verified=true vs replay_passed=false / ok=false on mismatched float expected value
//   3. Catching an intentional off-by-one regression (+123 vs +124) via `fang check`
//   4. Exporting `snap_248` to direct WASM (no rustc needed) and checking 4,003 values against JS.

import { execFileSync, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const FANG = process.env.FANG_BIN || 'fang';
const DIR = path.dirname(new URL(import.meta.url).pathname.replace(/^\/([A-Za-z]:)/, '$1'));
const GOOD_FG = path.join(DIR, 'grid_snap.fg');
const BUG_FG = path.join(DIR, 'grid_snap_bug.fg');
const CASES = path.join(DIR, 'cases.jsonl');
const BAD_FLOAT = path.join(DIR, 'cases_bad_float.jsonl');

function runFang(args) {
  return spawnSync(FANG, args, { encoding: 'utf8' });
}

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

// 1. Strict gate check on valid rule + 15 boundary cases.
const okRes = runFang(['port', 'check', GOOD_FG, 'snap_248', CASES, '--min-cases', '15', '--format', 'json']);
const okJson = JSON.parse(okRes.stdout);
assert(
  okRes.status === 0 &&
    okJson.ok === true &&
    okJson.status === 'pass' &&
    okJson.verified === true &&
    okJson.proof_passed === true &&
    okJson.replay_passed === true &&
    okJson.cases_passed >= 15,
  `expected strict port gate pass, got status=${okRes.status} body=${okRes.stdout}`
);
console.log(`PASS port check: ${okJson.proved_vcs}/${okJson.total_vcs} VCs, ${okJson.cases_passed}/${okJson.cases_total} cases`);

// 2. Float mismatch: code IS proved (verified=true), replay FAILS (replay_passed=false, ok=false, exit!=0).
const badRes = runFang(['port', 'check', GOOD_FG, 'snap_248', BAD_FLOAT, '--format', 'json']);
const badJson = JSON.parse(badRes.stdout);
assert(
  badRes.status !== 0 &&
    badJson.ok === false &&
    badJson.status === 'fail' &&
    badJson.verified === true &&
    badJson.proof_passed === true &&
    badJson.replay_passed === false,
  `expected verified=true & replay_passed=false & exit!=0, got status=${badRes.status} body=${badRes.stdout}`
);
console.log('PASS bad-float rejection: verified=true, replay_passed=false, ok=false, exit=' + badRes.status);

// 3. Intentional off-by-one bug (+123 vs +124) must be rejected by Fang SMT.
const bugRes = runFang(['check', BUG_FG, '--format', 'json']);
assert(bugRes.status !== 0, `expected grid_snap_bug.fg to fail verification, got exit=${bugRes.status}`);
console.log('PASS bug rejection: grid_snap_bug.fg rejected with exit=' + bugRes.status);

// 4. Direct WASM JS bindgen + 4,003-value differential check (-2000..=2000 plus both domain bounds).
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'fang_grid_snap_js_'));
try {
  execFileSync(FANG, ['bindgen', GOOD_FG, '--lang', 'js', '-o', tmp], { stdio: 'pipe' });
  const mjsFile = fs.readdirSync(tmp).find((f) => f.endsWith('.mjs'));
  const wasmFile = fs.readdirSync(tmp).find((f) => f.endsWith('.wasm'));
  assert(Boolean(mjsFile) && Boolean(wasmFile), `expected .mjs and .wasm output in ${tmp}`);
  const mod = await import(pathToFileURL(path.join(tmp, mjsFile)).href);
  const loader = mod.loadGrid_snap;
  assert(typeof loader === 'function', 'expected exported loadGrid_snap loader');
  const wasm = await loader(fs.readFileSync(path.join(tmp, wasmFile)));
  const wasmFn = wasm.snap_248;
  assert(typeof wasmFn === 'function', 'expected exported snap_248 function');

  const jsSnap = (x) => {
    const r = Math.floor((x + 124) / 248) * 248;
    return r === 0 ? 0 : r;
  };
  const xs = [-1000000, 1000000];
  for (let x = -2000; x <= 2000; x++) xs.push(x);

  for (const x of xs) {
    const got = Number(wasmFn(BigInt(x)));
    const exp = jsSnap(x);
    assert(got === exp, `mismatch at x=${x}: wasm=${got} js=${exp}`);
  }
  console.log(`PASS JS/WASM differential check: ${xs.length}/${xs.length} exact matches`);
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
