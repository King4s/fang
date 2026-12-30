"""Zero-dependency Python integration example for Fang.

Demonstrates:
  1. Strict `fang port check` gate (exit code + ok + verified + replay_passed + cases_passed)
  2. Distinguishing verified=true vs replay_passed=false / ok=false on mismatched float expected value
  3. Catching an intentional off-by-one regression (+123 vs +124) via `fang check`
  4. Exporting `snap_248` via `fang bindgen --lang python` and checking 4,003 values when gcc/clang exists.
"""

import ctypes
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

FANG = os.environ.get("FANG_BIN", "fang")
DIR = Path(__file__).resolve().parent
GOOD_FG = DIR / "grid_snap.fg"
BUG_FG = DIR / "grid_snap_bug.fg"
CASES = DIR / "cases.jsonl"
BAD_FLOAT = DIR / "cases_bad_float.jsonl"


def run_fang(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run([FANG, *args], capture_output=True, text=True, encoding="utf-8")


def py_snap(x: int) -> int:
    return ((x + 124) // 248) * 248


def main() -> int:
    # 1. Strict gate check on valid rule + 15 boundary cases.
    ok_res = run_fang(["port", "check", str(GOOD_FG), "snap_248", str(CASES), "--min-cases", "15", "--format", "json"])
    ok_json = json.loads(ok_res.stdout)
    assert (
        ok_res.returncode == 0
        and ok_json["ok"] is True
        and ok_json["status"] == "pass"
        and ok_json["verified"] is True
        and ok_json["proof_passed"] is True
        and ok_json["replay_passed"] is True
        and ok_json["cases_passed"] >= 15
    ), f"expected strict pass, got rc={ok_res.returncode} body={ok_res.stdout}"
    print(f"PASS port check: {ok_json['proved_vcs']}/{ok_json['total_vcs']} VCs, {ok_json['cases_passed']}/{ok_json['cases_total']} cases")

    # 2. Float mismatch: code IS proved (verified=true), replay FAILS (replay_passed=false, ok=false, rc!=0).
    bad_res = run_fang(["port", "check", str(GOOD_FG), "snap_248", str(BAD_FLOAT), "--format", "json"])
    bad_json = json.loads(bad_res.stdout)
    assert (
        bad_res.returncode != 0
        and bad_json["ok"] is False
        and bad_json["status"] == "fail"
        and bad_json["verified"] is True
        and bad_json["proof_passed"] is True
        and bad_json["replay_passed"] is False
    ), f"expected verified=true & replay_passed=false & rc!=0, got rc={bad_res.returncode} body={bad_res.stdout}"
    print(f"PASS bad-float rejection: verified=true, replay_passed=false, ok=false, exit={bad_res.returncode}")

    # 3. Intentional off-by-one bug (+123 vs +124) must be rejected by Fang SMT.
    bug_res = run_fang(["check", str(BUG_FG), "--format", "json"])
    assert bug_res.returncode != 0, f"expected grid_snap_bug.fg to fail, got rc={bug_res.returncode}"
    print(f"PASS bug rejection: grid_snap_bug.fg rejected with exit={bug_res.returncode}")

    # 4. Bindgen Python export + ctypes 4,003-value differential check.
    with tempfile.TemporaryDirectory(prefix="fang_grid_snap_py_") as tmp:
        tmp_path = Path(tmp)
        bg = run_fang(["bindgen", str(GOOD_FG), "--lang", "python", "-o", str(tmp_path)])
        assert bg.returncode == 0, f"bindgen --lang python failed: {bg.stderr}"
        py_file = tmp_path / "grid_snap.py"
        assert py_file.exists(), f"missing grid_snap.py in {list(tmp_path.iterdir())}"
        libs = [p for p in tmp_path.iterdir() if p.suffix in (".dll", ".so", ".dylib")]
        if not libs:
            print("[FANG-SKIP] no native shared library emitted; bindgen --lang python emitted grid_snap.py")
            return 0

        spec = importlib.util.spec_from_file_location("grid_snap_mod", py_file)
        assert spec and spec.loader
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)

        xs = [-1000000, 1000000, *range(-2000, 2001)]
        for x in xs:
            got = int(mod.snap_248(x))
            exp = py_snap(x)
            assert got == exp, f"mismatch at x={x}: fang={got} py={exp}"
        if sys.platform == "win32" and hasattr(mod, "_LIB") and mod._LIB is not None:
            handle = mod._LIB._handle
            mod._LIB = None
            ctypes.windll.kernel32.FreeLibrary(ctypes.c_void_p(handle))
        print(f"PASS Python ctypes differential check: {len(xs)}/{len(xs)} exact matches")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
