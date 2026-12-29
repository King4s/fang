#!/usr/bin/env python3
"""Zero-dependency generator for King4s/fang public technical docs and live test data."""

from __future__ import annotations

import argparse
import datetime as dt
import html
import json
import re
import shutil
from pathlib import Path

REPO_URL = "https://github.com/King4s/fang"

AUDIT_HISTORY = [
    ("Report 1", None, "IEEE-754 f64 soundness bugs", "Fixed (2026.12.25+2035)", "tests/float_soundness.rs"),
    ("Report 2", None, "16 integer/array VC generation false proofs", "Fixed (2026.12.25+2125)", "tests/raport2_soundness.rs"),
    ("Report 3", 1, "9 harder false proofs, 32-bit WASM usize, FFI requires, cert reprove", "Fixed (2026.12.25+2215)", "tests/report3_soundness.rs"),
    ("Suggestions", 2, "Improvements and feature ideas", "Open", "-"),
    ("Report 4", 3, "8 assignment-order, str_len, Vec field push, and FFI range bugs", "Fixed (2026.12.25+2235)", "tests/report4_soundness.rs"),
    ("Report 5", 4, "Interpreter break/continue, FFI wrappers, borrow parity (0 false proofs in ~10k trials)", "Fixed (2026.12.25+2315)", "tests/report5_soundness.rs"),
    ("Report 6", 5, "Statement-hoisting C11 backend and 200-program fuzzer", "Fixed (2026.12.25+2330)", "tests/report6_c11_soundness.rs"),
    ("Report 7", 6, "C11 u64 range, %.17g, --unproved checks, naming, ordering, struct/enum eq", "Fixed (2026.12.25+2345)", "tests/report7_c11_soundness.rs"),
    ("Report 8", 7, "C11 operand eval order, --unproved integer overflow, full symbol prefixing, bindgen --lang c validation, &'static str fields", "Fixed (2026.12.26+1319)", "tests/report8_c11_soundness.rs"),
    ("Report 9", 8, "JsonValue::Float / port check fractional rejection, UTF-16 surrogate pairs in JSON/MCP, borrow.rs Clippy almost_swapped fix", "Fixed (2026.12.29+1123)", "tests/report9_soundness.rs"),
]


def read_version_and_deps(cargo_toml: Path) -> tuple[str, int]:
    text = cargo_toml.read_text(encoding="utf-8")
    m = re.search(r'^version\s*=\s*"([^"]+)"', text, re.MULTILINE)
    version = m.group(1) if m else "unknown"
    ext_deps = 0
    if "[dependencies]" in text:
        after = text.split("[dependencies]", 1)[1]
        for raw in after.splitlines():
            line = raw.split("#", 1)[0].strip()
            if not line:
                continue
            if line.startswith("["):
                break
            ext_deps += 1
    return version, ext_deps


def scan_src_modules(src_dir: Path) -> list[dict]:
    mods = []
    for p in sorted(src_dir.glob("*.rs")):
        lines = sum(1 for _ in p.open("r", encoding="utf-8"))
        mods.append({
            "file": f"src/{p.name}",
            "lines": lines,
            "within_750_limit": lines <= 750,
            "url": f"{REPO_URL}/blob/main/src/{p.name}",
        })
    return mods


def scan_test_files(tests_dir: Path) -> list[dict]:
    suites = []
    for p in sorted(tests_dir.glob("*.rs")):
        text = p.read_text(encoding="utf-8")
        fns = re.findall(r"#\[test\]\s*(?:#\[[^\]]*\]\s*)*fn\s+([A-Za-z0-9_]+)", text)
        suites.append({
            "file": f"tests/{p.name}",
            "name": p.stem,
            "test_count": len(fns),
            "tests": fns,
            "url": f"{REPO_URL}/blob/main/tests/{p.name}",
        })
    return suites


def parse_cargo_test_log(log_path: Path | None) -> dict | None:
    if not log_path or not log_path.exists():
        return None
    text = log_path.read_text(encoding="utf-8", errors="replace")
    current_target = "unit"
    results = []
    total_passed = 0
    total_failed = 0
    for line in text.splitlines():
        rm = re.search(r"Running\s+(?:unittests\s+)?(\S+\.rs|\S+)", line)
        if rm:
            current_target = rm.group(1).replace("\\", "/")
        sm = re.search(r"test result:\s+(\w+)\.\s+(\d+)\s+passed;\s+(\d+)\s+failed;\s+(\d+)\s+ignored", line)
        if sm:
            status, passed, failed, ignored = sm.group(1), int(sm.group(2)), int(sm.group(3)), int(sm.group(4))
            total_passed += passed
            total_failed += failed
            results.append({
                "target": current_target,
                "status": status,
                "passed": passed,
                "failed": failed,
                "ignored": ignored,
            })
    return {
        "total_passed": total_passed,
        "total_failed": total_failed,
        "binaries": results,
    }


def load_history(history_path: Path) -> list[dict]:
    rows = []
    if history_path.exists():
        for raw in history_path.read_text(encoding="utf-8").splitlines():
            line = raw.strip()
            if line:
                rows.append(json.loads(line))
    return rows


def render_index_html(
    site_url: str,
    version: str,
    commit: str,
    generated_at: str,
    ext_deps: int,
    modules: list[dict],
    suites: list[dict],
    scorecard: dict,
    history: list[dict],
    audit_data: dict,
    test_summary: dict | None,
) -> str:
    total_src_lines = sum(m["lines"] for m in modules)
    max_src_lines = max((m["lines"] for m in modules), default=0)
    static_test_total = sum(s["test_count"] for s in suites)
    passed_display = (
        f"{test_summary['total_passed']} / {test_summary['total_passed'] + test_summary['total_failed']} passed"
        if test_summary
        else f"{static_test_total} integration tests (+ unit tests)"
    )

    ld_json = json.dumps({
        "@context": "https://schema.org",
        "@type": "SoftwareSourceCode",
        "name": "Fang",
        "description": "A 100% headless, zero-dependency verified systems language for AI agents (Windows, Linux, macOS, WASM32).",
        "url": f"{site_url}/",
        "codeRepository": REPO_URL,
        "license": "https://www.apache.org/licenses/LICENSE-2.0",
        "programmingLanguage": "Rust",
        "version": version,
    })

    def esc(s: object) -> str:
        return html.escape(str(s), quote=True)

    hist_rows = []
    for row in history[-15:][::-1]:
        cold_s = f"{int(row.get('cold_prove_us', 0)):,}"
        batch_s = f"{int(row.get('batch_ops_per_sec', 0)):,}"
        hist_rows.append(
            f"<tr><td><code>{esc(row.get('version',''))}</code></td>"
            f"<td>{esc(row.get('proof_passed',0))}/{esc(row.get('proof_total',0))}</td>"
            f"<td>{esc(row.get('repair_passed',0))}/{esc(row.get('repair_total',0))}</td>"
            f"<td>{esc(row.get('witness_confirmed',0))}/{esc(row.get('witness_total',0))}</td>"
            f"<td>{esc(row.get('soundness_bugs',0))}</td>"
            f"<td>{esc(cold_s)} us</td>"
            f"<td>{esc(batch_s)}</td></tr>"
        )

    audit_rows = []
    for report, issue, focus, status, test_file in AUDIT_HISTORY:
        issue_cell = (
            f'<a href="{REPO_URL}/issues/{issue}">#{issue}</a>'
            if issue is not None
            else "-"
        )
        cls = "badge-open" if status == "Open" else "badge-ok"
        tf_cell = f'<a href="{REPO_URL}/blob/main/{esc(test_file)}"><code>{esc(test_file)}</code></a>' if test_file != "-" else "-"
        audit_rows.append(
            f"<tr><td><strong>{esc(report)}</strong></td><td>{issue_cell}</td>"
            f"<td>{esc(focus)}</td><td><span class='{cls}'>{esc(status)}</span></td><td>{tf_cell}</td></tr>"
        )

    suite_rows = []
    for s in suites:
        suite_rows.append(
            f"<tr><td><a href='{esc(s['url'])}'><code>{esc(s['file'])}</code></a></td>"
            f"<td>{esc(s['test_count'])}</td>"
            f"<td><code>{esc(', '.join(s['tests'][:6]))}{' ...' if len(s['tests']) > 6 else ''}</code></td></tr>"
        )

    mod_rows = []
    for m in modules:
        mod_rows.append(
            f"<tr><td><a href='{esc(m['url'])}'><code>{esc(m['file'])}</code></a></td>"
            f"<td>{esc(m['lines'])}</td><td>{'OK' if m['within_750_limit'] else 'OVER'}</td></tr>"
        )

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Fang ({esc(version)}) — Technical Spec, Prover Architecture &amp; Live Test Data</title>
<meta name="description" content="Public technical documentation, type rules, SMT prover architecture, independent audit log, benchmark history, and live machine-readable test data for King4s/fang.">
<meta property="og:title" content="Fang — Verified Systems Language Technical Reference">
<meta property="og:description" content="Zero-dependency SMT prover, VCGen, C11/WASM/Rust backends, independent audits, and live CI test data.">
<meta property="og:url" content="{esc(site_url)}/">
<link rel="canonical" href="{esc(site_url)}/">
<script type="application/ld+json">{ld_json}</script>
<style>
  :root {{ --bg:#0d1117; --card:#161b22; --fg:#e6edf3; --muted:#8b949e; --line:#30363d; --accent:#58a6ff; --ok:#3fb950; --warn:#d29922; }}
  * {{ box-sizing:border-box; }}
  body {{ margin:0; font:15px/1.6 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif; background:var(--bg); color:var(--fg); }}
  main {{ max-width:1100px; margin:0 auto; padding:2rem 1.2rem 4rem; }}
  a {{ color:var(--accent); text-decoration:none; }} a:hover {{ text-decoration:underline; }}
  h1 {{ margin:.2rem 0 .5rem; font-size:2rem; }} h2 {{ margin:2.2rem 0 .8rem; border-bottom:1px solid var(--line); padding-bottom:.35rem; }}
  .sub {{ color:var(--muted); margin:0 0 1.4rem; }}
  .grid {{ display:grid; grid-template-columns:repeat(auto-fit,minmax(175px,1fr)); gap:.8rem; margin:1.2rem 0; }}
  .card {{ background:var(--card); border:1px solid var(--line); border-radius:8px; padding:.9rem 1rem; }}
  .kpi {{ font-size:1.35rem; font-weight:700; color:#fff; }} .lbl {{ font-size:.82rem; color:var(--muted); }}
  .links {{ display:flex; flex-wrap:wrap; gap:.6rem; margin:1rem 0 1.6rem; }}
  .pill {{ background:var(--card); border:1px solid var(--line); padding:.35rem .75rem; border-radius:999px; font-size:.88rem; }}
  table {{ width:100%; border-collapse:collapse; margin:.7rem 0 1.2rem; font-size:.9rem; }}
  th, td {{ text-align:left; border-bottom:1px solid var(--line); padding:.48rem .6rem; vertical-align:top; }}
  th {{ color:var(--muted); font-weight:600; background:var(--card); }}
  code {{ background:#1f242c; padding:.1rem .32rem; border-radius:4px; font-size:.86em; }}
  .badge-ok {{ color:var(--ok); font-weight:600; }} .badge-open {{ color:var(--warn); font-weight:600; }}
  .note {{ background:var(--card); border-left:3px solid var(--warn); padding:.8rem 1rem; border-radius:4px; }}
  footer {{ margin-top:3rem; color:var(--muted); font-size:.85rem; border-top:1px solid var(--line); padding-top:1rem; }}
</style>
</head>
<body>
<main>
  <h1>Fang Technical Reference &amp; Public Test Data</h1>
  <p class="sub">Version <code>{esc(version)}</code> · Commit <code>{esc(commit[:7])}</code> · Generated <code>{esc(generated_at)}</code> · <a href="{REPO_URL}">github.com/King4s/fang</a> (Apache-2.0)</p>

  <div class="links">
    <a class="pill" href="llms.txt">llms.txt</a>
    <a class="pill" href="llms-full.txt">llms-full.txt</a>
    <a class="pill" href="data/scorecard.json">data/scorecard.json</a>
    <a class="pill" href="data/test-report.json">data/test-report.json</a>
    <a class="pill" href="data/history.jsonl">data/history.jsonl</a>
    <a class="pill" href="data/modules.json">data/modules.json</a>
    <a class="pill" href="data/audit-self-hosted.json">data/audit-self-hosted.json</a>
    <a class="pill" href="{REPO_URL}/blob/main/docs/TECHNICAL_SPEC.md">TECHNICAL_SPEC.md</a>
    <a class="pill" href="{REPO_URL}/blob/main/docs/ARCHITECTURE.md">ARCHITECTURE.md</a>
  </div>

  <div class="grid">
    <div class="card"><div class="kpi">{ext_deps}</div><div class="lbl">External Cargo Dependencies</div></div>
    <div class="card"><div class="kpi">{len(modules)} files</div><div class="lbl">{total_src_lines:,} lines (max {max_src_lines}/750)</div></div>
    <div class="card"><div class="kpi">{esc(passed_display)}</div><div class="lbl">{len(suites)} test files in tests/</div></div>
    <div class="card"><div class="kpi">{esc(f"{int(scorecard.get('cold_prove_us', 0)):,}")} us</div><div class="lbl">Median cold prove time</div></div>
    <div class="card"><div class="kpi">{esc(f"{int(scorecard.get('batch_ops_per_sec', 0)):,}")} ops/s</div><div class="lbl">Batch verify throughput</div></div>
    <div class="card"><div class="kpi">{esc(scorecard.get('soundness_bugs', 0))}</div><div class="lbl">Locked fuzz soundness bugs</div></div>
  </div>

  <h2>Architecture &amp; Proof Engine</h2>
  <ul>
    <li><strong>Type System:</strong> Static Rust-like types (<code>i64/u64/i32/u32/i16/u16/u8/usize</code>, <code>f64</code>, <code>bool</code>, <code>&amp;str</code>, <code>String</code>, <code>[T; N]</code>, <code>&amp;[T]</code>, <code>&amp;mut [T]</code>, <code>Vec&lt;T&gt;</code>, <code>struct</code>, generic <code>enum</code>/<code>struct</code> + <code>?</code>, <code>b"..."</code>, <code>for item in slice</code>), ownership/borrow checking (<code>E0260</code>/<code>E0261</code>), and <code>#[total]</code> termination checking.</li>
    <li><strong>VCGen + SMT Prover:</strong> Translates <code>requires</code>/<code>ensures</code>/<code>invariant</code>/<code>decreases</code> and overflow, div-by-zero, shift, slice/array/<code>Vec</code> bounds, and <code>sqrt_f64</code> obligations into Verification Conditions. Built-in zero-dependency DPLL + Fourier-Motzkin LIA solver with McCarthy array axioms, Skolemization, and conservative IEEE-754 <code>f64</code> modeling. Optional Z3 backend (<code>--solver z3|auto</code>) exports IEEE-754 <code>Float64</code> SMT-LIB2.</li>
    <li><strong>Assurance Tools:</strong> <code>fang audit</code> (TCB, <code>assume</code>, vacuous <code>requires</code>, trivial <code>ensures</code>), <code>fang contract-diff</code> (semantic SMT contract regression gate), <code>fang repair</code> (auto-repair v4), <code>fang witness</code> (executable counterexamples), and <code>fang cert --verify --reprove</code> (SHA-256 certificates).</li>
    <li><strong>Backends &amp; Self-Hosting:</strong> Native Rust, statement-hoisting C11, direct zero-<code>rustc</code> WebAssembly 1.0, 7-target <code>bindgen</code>, and 6 self-hosted kernels in <code>fang_core/self_hosted.fg</code> (audit <code>ok={esc(audit_data.get('ok'))}</code>, 50/50 VCs).</li>
  </ul>

  <div class="note">
    <strong>Honest Limitations &amp; Trust Boundary:</strong> Fang's own compiler, prover, and code generators are <em>not</em> formally proved down to x86 machine code (unlike Anthropic's Rattle research preview). Trust rests on the Rust implementation, regression suites, differential fuzzing, independent audits, and optional Z3 cross-checks. Open issue <a href="{REPO_URL}/issues/7">#7 (Report 8)</a> tracks C backend operand evaluation order edge cases.
  </div>

  <h2>Independent Audits (by @tomasznonspam-sketch)</h2>
  <table>
    <thead><tr><th>Report</th><th>Issue</th><th>Focus</th><th>Status</th><th>Regression Suite</th></tr></thead>
    <tbody>{''.join(audit_rows)}</tbody>
  </table>

  <h2>Locked Benchmark History (latest {min(len(history), 15)} of {len(history)} entries)</h2>
  <table>
    <thead><tr><th>Version</th><th>Proof</th><th>Repair</th><th>Witness</th><th>Bugs</th><th>Cold Prove</th><th>Batch ops/s</th></tr></thead>
    <tbody>{''.join(hist_rows)}</tbody>
  </table>

  <h2>Integration Test Suites ({len(suites)} files)</h2>
  <table>
    <thead><tr><th>File</th><th>#[test] Count</th><th>Test Names (sample)</th></tr></thead>
    <tbody>{''.join(suite_rows)}</tbody>
  </table>

  <h2>Source Modules ({len(modules)} files, {total_src_lines:,} lines)</h2>
  <table>
    <thead><tr><th>Module</th><th>Lines</th><th>&le; 750 Limit</th></tr></thead>
    <tbody>{''.join(mod_rows)}</tbody>
  </table>

  <footer>
    Auto-published by <code>.github/workflows/pages.yml</code> from live CI builds on every push to <code>main</code>.
    Machine-readable index: <a href="llms.txt">llms.txt</a> · Complete text dump: <a href="llms-full.txt">llms-full.txt</a>.
  </footer>
</main>
</body>
</html>
"""


def render_llms_txt(site_url: str, version: str, commit: str) -> str:
    return f"""# Fang ({version})

> King4s/fang is a 100% headless, zero-dependency verified systems programming language for AI agents (Windows, Linux, macOS, WASM32), licensed Apache-2.0.

Commit: `{commit}`
Repository: {REPO_URL}

## Machine-Readable Endpoints & Technical Docs

- [Full Technical Reference & Live Test Data]({site_url}/llms-full.txt): Single-file Markdown containing type rules, SMT prover design, backends, benchmark history, test suites, module map, independent audit log, and honest limitations.
- [Live Eval Scorecard JSON]({site_url}/data/scorecard.json): Latest locked `fang eval --format json` metrics.
- [Live Test Report JSON]({site_url}/data/test-report.json): All test suites and CI pass/fail counts.
- [Benchmark History JSONL]({site_url}/data/history.jsonl): Verbatim version-to-version history.
- [Source Module Map JSON]({site_url}/data/modules.json): Every `src/*.rs` file with line counts and 0-dependency check.
- [Self-Hosted Kernel Audit JSON]({site_url}/data/audit-self-hosted.json): Live `fang audit fang_core/self_hosted.fg --format json` + SHA-256 certificate metadata.
- [Technical Specification]({REPO_URL}/blob/main/docs/TECHNICAL_SPEC.md): Type rules, VCGen/SMT design, TCB, and audits.
- [Architecture Overview]({REPO_URL}/blob/main/docs/ARCHITECTURE.md): Complete 55-module compiler pipeline.
- [ARMv6 NAS Showcase]({REPO_URL}/blob/main/docs/SHOWCASE_ARMV6_NAS.md): Real hardware proof case study on 128 MB RAM ARMv6K.
"""


def render_llms_full_txt(
    site_url: str,
    version: str,
    commit: str,
    generated_at: str,
    ext_deps: int,
    modules: list[dict],
    suites: list[dict],
    scorecard: dict,
    history: list[dict],
    audit_data: dict,
    test_summary: dict | None,
    tech_spec: str,
) -> str:
    total_src_lines = sum(m["lines"] for m in modules)
    max_src_lines = max((m["lines"] for m in modules), default=0)
    out = [
        f"# Fang — Complete Public Technical Reference & Live Data ({version})",
        "",
        f"- Repository: {REPO_URL}",
        f"- Public Docs Site: {site_url}/",
        f"- Commit: `{commit}`",
        f"- Generated: `{generated_at}`",
        f"- External Cargo dependencies: `{ext_deps}`",
        f"- Source files: `{len(modules)}` (`{total_src_lines}` total lines, max `{max_src_lines}` <= 750)",
        f"- Test files in `tests/`: `{len(suites)}`",
    ]
    if test_summary:
        out.append(f"- Live `cargo test` result: `{test_summary['total_passed']} passed, {test_summary['total_failed']} failed`")
    out += [
        "",
        "## Live Eval Scorecard",
        "```json",
        json.dumps(scorecard, indent=2),
        "```",
        "",
        "## Self-Hosted Kernel Audit (`fang_core/self_hosted.fg`)",
        "```json",
        json.dumps(audit_data, indent=2),
        "```",
        "",
        "## Technical Specification",
        "",
        tech_spec.strip(),
        "",
        "## Source Module Inventory",
        "",
        "| File | Lines | <= 750 |",
        "|---|---:|---|",
    ]
    for m in modules:
        out.append(f"| `{m['file']}` | {m['lines']} | {'OK' if m['within_750_limit'] else 'OVER'} |")
    out += [
        "",
        "## Test Suite Inventory",
        "",
        "| File | #[test] Count | Tests |",
        "|---|---:|---|",
    ]
    for s in suites:
        out.append(f"| `{s['file']}` | {s['test_count']} | {', '.join(s['tests'])} |")
    out += [
        "",
        f"## Benchmark History ({len(history)} records)",
        "",
        "```jsonl",
        "\n".join(json.dumps(r, separators=(",", ":")) for r in history),
        "```",
        "",
    ]
    return "\n".join(out)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--eval-json")
    ap.add_argument("--audit-json")
    ap.add_argument("--test-log")
    ap.add_argument("--commit", default="local")
    ap.add_argument("--site-url", default="https://king4s.github.io/fang")
    args = ap.parse_args()

    root = Path.cwd()
    out_dir = Path(args.out)
    data_dir = out_dir / "data"
    if out_dir.exists():
        shutil.rmtree(out_dir)
    data_dir.mkdir(parents=True, exist_ok=True)

    site_url = args.site_url.rstrip("/")
    generated_at = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    version, ext_deps = read_version_and_deps(root / "Cargo.toml")
    modules = scan_src_modules(root / "src")
    suites = scan_test_files(root / "tests")
    history = load_history(root / "benchmarks" / "history.jsonl")
    test_summary = parse_cargo_test_log(Path(args.test_log) if args.test_log else None)

    if args.eval_json and Path(args.eval_json).exists():
        scorecard = json.loads(Path(args.eval_json).read_text(encoding="utf-8"))
    elif history:
        scorecard = history[-1]
    else:
        scorecard = {"version": version}

    cert_meta = {}
    cert_path = root / "fang_core" / "self_hosted.cert.json"
    if cert_path.exists():
        cert_meta = json.loads(cert_path.read_text(encoding="utf-8"))

    if args.audit_json and Path(args.audit_json).exists():
        audit_data = json.loads(Path(args.audit_json).read_text(encoding="utf-8"))
    else:
        audit_data = {"note": "generated without live fang audit invocation"}
    audit_payload = {
        "generated_at": generated_at,
        "commit": args.commit,
        "audit": audit_data,
        "certificate": cert_meta,
    }

    modules_payload = {
        "version": version,
        "commit": args.commit,
        "external_dependencies": ext_deps,
        "file_count": len(modules),
        "total_lines": sum(m["lines"] for m in modules),
        "max_lines": max((m["lines"] for m in modules), default=0),
        "all_within_750_limit": all(m["within_750_limit"] for m in modules),
        "modules": modules,
    }

    test_payload = {
        "version": version,
        "commit": args.commit,
        "generated_at": generated_at,
        "suite_file_count": len(suites),
        "static_test_fn_count": sum(s["test_count"] for s in suites),
        "cargo_test_summary": test_summary,
        "suites": suites,
    }

    tech_spec = (root / "docs" / "TECHNICAL_SPEC.md").read_text(encoding="utf-8")

    (data_dir / "scorecard.json").write_text(json.dumps(scorecard, indent=2) + "\n", encoding="utf-8")
    (data_dir / "modules.json").write_text(json.dumps(modules_payload, indent=2) + "\n", encoding="utf-8")
    (data_dir / "test-report.json").write_text(json.dumps(test_payload, indent=2) + "\n", encoding="utf-8")
    (data_dir / "audit-self-hosted.json").write_text(json.dumps(audit_payload, indent=2) + "\n", encoding="utf-8")
    shutil.copy2(root / "benchmarks" / "history.jsonl", data_dir / "history.jsonl")

    (out_dir / "index.html").write_text(
        render_index_html(site_url, version, args.commit, generated_at, ext_deps, modules, suites, scorecard, history, audit_data, test_summary),
        encoding="utf-8",
    )
    (out_dir / "llms.txt").write_text(render_llms_txt(site_url, version, args.commit), encoding="utf-8")
    (out_dir / "llms-full.txt").write_text(
        render_llms_full_txt(site_url, version, args.commit, generated_at, ext_deps, modules, suites, scorecard, history, audit_payload, test_summary, tech_spec),
        encoding="utf-8",
    )
    (out_dir / "robots.txt").write_text(f"User-agent: *\nAllow: /\nSitemap: {site_url}/sitemap.xml\n", encoding="utf-8")
    urls = [
        f"{site_url}/",
        f"{site_url}/llms.txt",
        f"{site_url}/llms-full.txt",
        f"{site_url}/data/scorecard.json",
        f"{site_url}/data/test-report.json",
        f"{site_url}/data/history.jsonl",
        f"{site_url}/data/modules.json",
        f"{site_url}/data/audit-self-hosted.json",
    ]
    sitemap = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "".join(f"  <url><loc>{u}</loc><lastmod>{generated_at[:10]}</lastmod></url>\n" for u in urls)
        + "</urlset>\n"
    )
    (out_dir / "sitemap.xml").write_text(sitemap, encoding="utf-8")
    (out_dir / ".nojekyll").write_text("", encoding="utf-8")
    print(f"Built public docs site in {out_dir} ({len(modules)} modules, {len(suites)} test suites, {len(history)} history rows)")


if __name__ == "__main__":
    main()
