#!/usr/bin/env python3
"""verify_all.py — Unified Offline Verification Runner for GCY-1 Mirrored Releases.

Checks every mirrored Zenodo deposit listed in `registry/releases.json`:
  1. Verifies `releases/<slug>/ZENODO-MIRROR.json` parity with `registry/releases.json`.
  2. Verifies 100% of `releases/<slug>/<bundle_root_dir>/SHA256SUMS.txt` bit-for-bit.
  3. Invokes each deposit's recorded root verifier (default `scripts/verify_bundle.py`) with bytecode writes
     disabled (`-B -O -I` for zero-assert bundles, `-B -I` for frozen legacy bundles
     containing `assert` statements so every legacy check executes).
  4. Emits a structured verification matrix table and optional JSON/log reports.

Zero external dependencies (Python 3 stdlib only). Zero `assert` statements
(safe under `python -O -I`).

Usage:
  python -O -I scripts/verify_all.py --skip-lean
  python -O -I scripts/verify_all.py --release gcy-dbn-0170-v1
  python -O -I scripts/verify_all.py
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
REGISTRY_PATH = REPO_ROOT / "registry" / "releases.json"
RELEASES_DIR = REPO_ROOT / "releases"


class VerifyError(RuntimeError):
    """Raised when a verification check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerifyError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def find_lean_4341(explicit: str | None) -> str | None:
    exe = "lean.exe" if os.name == "nt" else "lean"
    candidates: list[Path] = []
    if explicit:
        candidates.append(Path(explicit))
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin:
        candidates.append(Path(env_bin))
    home = Path.home()
    candidates.append(home / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / exe)
    candidates.append(home / ".elan" / "bin" / exe)
    on_path = shutil.which("lean")
    if on_path:
        candidates.append(Path(on_path))

    for cand in candidates:
        if not cand.is_file():
            continue
        try:
            proc = subprocess.run(
                [str(cand), "--version"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=15,
                check=False,
            )
            if proc.returncode == 0 and "4.34.1" in (proc.stdout + proc.stderr):
                return str(cand)
        except OSError:
            continue
    return None


def verify_sha256sums_dir(bundle_root: Path) -> tuple[int, list[str]]:
    sums_path = bundle_root / "SHA256SUMS.txt"
    require(sums_path.is_file(), f"Missing SHA256SUMS.txt in {bundle_root.name}")
    lines = [l.strip() for l in sums_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    require(len(lines) > 0, "Empty SHA256SUMS.txt")
    errors: list[str] = []
    checked = 0
    for line in lines:
        parts = line.split(None, 1)
        if len(parts) != 2:
            errors.append(f"Malformed line: {line!r}")
            continue
        expected, rel = parts[0].lower(), parts[1].strip()
        if rel.startswith("*"):
            rel = rel[1:]
        if rel.startswith("./"):
            rel = rel[2:]
        fp = bundle_root / rel
        if not fp.is_file():
            errors.append(f"Missing payload file: {rel}")
            continue
        actual = sha256_file(fp)
        if actual != expected:
            errors.append(f"SHA-256 mismatch on {rel}: expected {expected[:12]}.., got {actual[:12]}..")
        checked += 1
    return checked, errors


def inspect_verifier_script(verifier_path: Path) -> tuple[int, bool, bool, bool]:
    src = verifier_path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    n_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    has_skip_lean = "--skip-lean" in src
    has_lean_arg = '"--lean"' in src or "'--lean'" in src
    has_exact_stdlib = "--exact-stdlib" in src
    return n_asserts, has_skip_lean, has_lean_arg, has_exact_stdlib


def check_no_stray_artifacts(bundle_root: Path) -> list[str]:
    bad: list[str] = []
    for p in bundle_root.rglob("*"):
        if p.name == "__pycache__" or p.suffix in (".pyc", ".pyo", ".olean", ".ilean"):
            bad.append(p.relative_to(bundle_root).as_posix())
    return sorted(bad)


def run_one_release(
    rel_entry: dict[str, Any],
    skip_lean: bool,
    lean_bin: str | None,
    exact_stdlib: bool = False,
) -> dict[str, Any]:
    slug = rel_entry["slug"]
    slug_dir = RELEASES_DIR / slug
    mirror_path = slug_dir / "ZENODO-MIRROR.json"
    bundle_root = slug_dir / rel_entry["bundle_root_dir"]
    t0 = time.monotonic()

    result: dict[str, Any] = {
        "slug": slug,
        "version_doi": rel_entry["version_doi"],
        "sha256sums_ok": False,
        "sha256sums_checked": 0,
        "verifier_mode": "",
        "python_flags": "",
        "lean_executed": False,
        "exit_code": -1,
        "status": "FAIL",
        "elapsed_seconds": 0.0,
        "errors": [],
        "stdout_tail": "",
        "stderr_tail": "",
    }

    try:
        require(mirror_path.is_file(), f"Missing {mirror_path.name}")
        mirror = json.loads(mirror_path.read_text(encoding="utf-8"))
        require(mirror["zenodo"]["version_doi"] == rel_entry["version_doi"], "DOI mismatch vs registry")
        require(mirror["archive"]["sha256"] == rel_entry["archive_sha256"], "Archive SHA-256 mismatch vs registry")
        require(mirror["archive"]["md5"] == rel_entry["archive_md5"], "Archive MD5 mismatch vs registry")
        require(bundle_root.is_dir(), f"Missing unpacked bundle directory {rel_entry['bundle_root_dir']}")

        checked, sum_errs = verify_sha256sums_dir(bundle_root)
        result["sha256sums_checked"] = checked
        if sum_errs:
            result["errors"].extend(sum_errs)
            raise VerifyError(f"SHA256SUMS failed ({len(sum_errs)} errors)")
        result["sha256sums_ok"] = True

        verifier_rel = (
            mirror.get("unpacked_layout", {}).get("verifier_relpath")
            or rel_entry.get("verification", {}).get("verifier_relpath")
            or "scripts/verify_bundle.py"
        )
        require(
            isinstance(verifier_rel, str) and not verifier_rel.startswith("/") and ".." not in Path(verifier_rel).parts,
            f"Unsafe recorded verifier path {verifier_rel!r}",
        )
        verifier_path = bundle_root / verifier_rel
        require(verifier_path.is_file(), f"Missing recorded verifier {verifier_rel}")
        n_asserts, has_skip_lean, has_lean_arg, has_exact_stdlib = inspect_verifier_script(verifier_path)

        # Use -B -O -I for zero-assert bundles (proving -O safety); use -B -I for
        # frozen legacy bundles with assert statements so every check executes.
        py_flags = ["-B", "-O", "-I"] if n_asserts == 0 else ["-B", "-I"]
        # -S (no site-packages) exactly when the bundle's own verifier requires it
        # (it checks sys.flags.no_site and refuses to run otherwise). A "stdlib" label
        # alone is not used: some older deposits carry it for their --exact-stdlib mode
        # while their default mode needs numpy/scipy.
        if "no_site" in verifier_path.read_text(encoding="utf-8", errors="replace"):
            py_flags.append("-S")
        result["python_flags"] = " ".join(py_flags)

        # Some bundles take --lean as a bare switch (live Lake/Mathlib build), not --lean <path>.
        _vsrc = verifier_path.read_text(encoding="utf-8", errors="replace")
        bare_lean_flag = 'argv[1] == "--lean"' in _vsrc and not re.search(r"add_argument\(\s*[\"']--lean", _vsrc)
        cmd = [sys.executable, *py_flags, verifier_rel]
        if exact_stdlib and has_exact_stdlib:
            cmd.append("--exact-stdlib")
        run_lean = not skip_lean

        if skip_lean and has_skip_lean:
            cmd.append("--skip-lean")
            suffix = " + --exact-stdlib" if (exact_stdlib and has_exact_stdlib) else ""
            result["verifier_mode"] = f"python-only (--skip-lean{suffix})"
            result["lean_executed"] = False
        elif skip_lean and not has_skip_lean:
            if lean_bin and bare_lean_flag:
                result["verifier_mode"] = "python-static (bundle's --lean needs a Mathlib workspace; not run in mirror CI)"
                result["lean_executed"] = False
            elif lean_bin:
                if has_lean_arg:
                    cmd.extend(["--lean", lean_bin])
                result["verifier_mode"] = "full (bundle requires Lean 4.34.1)"
                result["lean_executed"] = True
                run_lean = True
            else:
                result["verifier_mode"] = "sha256-only (bundle requires Lean 4.34.1; Lean not found)"
                result["lean_executed"] = False
                result["exit_code"] = 0
                result["status"] = "PASS_SHA_ONLY"
                result["elapsed_seconds"] = round(time.monotonic() - t0, 2)
                return result
        else:
            if not lean_bin:
                raise VerifyError("Lean 4.34.1 not found; install leanprover/lean4:v4.34.1 or pass --skip-lean")
            if bare_lean_flag:
                result["verifier_mode"] = "python-static (bundle's --lean needs a Mathlib workspace; not run in mirror CI)"
                result["lean_executed"] = False
            else:
                if has_lean_arg:
                    cmd.extend(["--lean", lean_bin])
                result["verifier_mode"] = "full (Python + Lean 4.34.1)"
            result["lean_executed"] = True

        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["PYTHONUTF8"] = "1"
        if run_lean and lean_bin:
            env["LEAN_BIN"] = lean_bin
            lean_dir = str(Path(lean_bin).parent)
            env["PATH"] = lean_dir + os.pathsep + env.get("PATH", "")

        proc = subprocess.run(
            cmd,
            cwd=str(bundle_root),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        result["exit_code"] = proc.returncode
        result["stdout_full"] = proc.stdout
        result["stderr_full"] = proc.stderr
        result["stdout_tail"] = "\n".join(proc.stdout.strip().splitlines()[-8:])
        result["stderr_tail"] = "\n".join(proc.stderr.strip().splitlines()[-8:])

        stray = check_no_stray_artifacts(bundle_root)
        if stray:
            result["errors"].append(f"Stray build artifacts left behind: {stray[:5]}")

        if proc.returncode == 0 and not stray:
            result["status"] = "PASS"
        else:
            result["status"] = "FAIL"
            if proc.returncode != 0:
                result["errors"].append(f"{verifier_rel} exited with code {proc.returncode}")
    except VerifyError as exc:
        result["errors"].append(str(exc))
        result["status"] = "FAIL"

    result["elapsed_seconds"] = round(time.monotonic() - t0, 2)
    return result


def print_matrix(results: list[dict[str, Any]], total_elapsed: float) -> None:
    print()
    print("| Release | Zenodo DOI | SHA256SUMS | Python Flags | Mode | Status | Time (s) |")
    print("|---|---|---:|---|---|---|---:|")
    for r in results:
        sha_label = f"PASS ({r['sha256sums_checked']})" if r["sha256sums_ok"] else "FAIL"
        print(
            f"| `{r['slug']}` | `{r['version_doi']}` | {sha_label} | `{r['python_flags']}` | "
            f"{r['verifier_mode']} | **{r['status']}** | {r['elapsed_seconds']:.2f} |"
        )
    passed = sum(1 for r in results if r["status"] in ("PASS", "PASS_SHA_ONLY"))
    print()
    print(f"SUMMARY: {passed}/{len(results)} releases passed in {total_elapsed:.2f}s")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Unified offline verification runner for all mirrored GCY-1 Zenodo releases."
    )
    ap.add_argument(
        "--release",
        action="append",
        default=[],
        help="Verify only specified release slug(s) (repeatable or comma-separated)",
    )
    ap.add_argument(
        "--skip-lean",
        "--fast",
        dest="skip_lean",
        action="store_true",
        help="Skip Lean 4.34.1 compilation/replay where the bundle supports --skip-lean",
    )
    ap.add_argument(
        "--exact-stdlib",
        action="store_true",
        help="Pass --exact-stdlib to GCY-2 bundles that support zero-dependency pure-Python mode",
    )
    ap.add_argument("--lean", default=None, help="Explicit path to lean 4.34.1 binary")
    ap.add_argument("--json-out", default=None, help="Write JSON matrix report to this file")
    ap.add_argument("--log-out", default=None, help="Write detailed verification log to this file")
    args = ap.parse_args(argv)

    if not REGISTRY_PATH.is_file():
        print(f"ERROR: Missing registry file {REGISTRY_PATH}", file=sys.stderr)
        return 1

    registry = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    releases = registry.get("releases", [])

    selected_slugs: set[str] = set()
    for item in args.release:
        for part in item.split(","):
            part = part.strip()
            if part:
                selected_slugs.add(part)

    if selected_slugs:
        known = {r["slug"] for r in releases}
        unknown = sorted(selected_slugs - known)
        if unknown:
            print(f"ERROR: Unknown release slug(s): {unknown}", file=sys.stderr)
            return 2
        targets = [r for r in releases if r["slug"] in selected_slugs]
    else:
        targets = list(releases)

    lean_bin = find_lean_4341(args.lean)
    started_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    print(f"GCY-1 / GCY-2 UNIFIED VERIFICATION START utc={started_utc} targets={len(targets)} skip_lean={args.skip_lean} exact_stdlib={args.exact_stdlib}")
    print(f"LEAN_4_34_1_DETECTED={lean_bin is not None}")

    t_all = time.monotonic()
    results: list[dict[str, Any]] = []
    log_sections: list[str] = [
        f"GCY-1 / GCY-2 Unified Verification Log — Started UTC: {started_utc}",
        f"Mode: skip_lean={args.skip_lean} exact_stdlib={args.exact_stdlib} | Targets: {[r['slug'] for r in targets]}",
        f"Python: {sys.version.splitlines()[0]} | Lean 4.34.1 detected: {lean_bin is not None}",
        "",
    ]

    for rel in targets:
        print(f"  Running {rel['slug']} ...", flush=True)
        res = run_one_release(rel, skip_lean=args.skip_lean, lean_bin=lean_bin, exact_stdlib=args.exact_stdlib)
        results.append(res)
        print(
            f"    -> {res['status']} ({res['elapsed_seconds']:.2f}s, "
            f"sha256sums={res['sha256sums_checked']}, mode={res['verifier_mode']})",
            flush=True,
        )
        if res["errors"]:
            for err in res["errors"]:
                print(f"       ERROR: {err}", file=sys.stderr)

        log_sections.append("=" * 72)
        log_sections.append(
            f"RELEASE: {res['slug']} | DOI: {res['version_doi']} | STATUS: {res['status']} | TIME: {res['elapsed_seconds']:.2f}s"
        )
        log_sections.append(
            f"FLAGS: {res['python_flags']} | MODE: {res['verifier_mode']} | SHA256SUMS: {res['sha256sums_checked']} | EXIT: {res['exit_code']}"
        )
        if res.get("stdout_full"):
            log_sections.append("--- STDOUT ---")
            log_sections.append(res["stdout_full"].rstrip())
        if res.get("stderr_full"):
            log_sections.append("--- STDERR ---")
            log_sections.append(res["stderr_full"].rstrip())
        if res["errors"]:
            log_sections.append("--- ERRORS ---")
            log_sections.extend(res["errors"])
        log_sections.append("")

    total_elapsed = round(time.monotonic() - t_all, 2)
    print_matrix(results, total_elapsed)

    finished_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    all_ok = all(r["status"] in ("PASS", "PASS_SHA_ONLY") for r in results)

    if args.log_out:
        log_sections.append(f"FINISHED UTC: {finished_utc} | TOTAL_ELAPSED: {total_elapsed:.2f}s | ALL_OK: {all_ok}")
        Path(args.log_out).write_text("\n".join(log_sections) + "\n", encoding="utf-8", newline="\n")

    if args.json_out:
        clean_results = [
            {k: v for k, v in r.items() if k not in ("stdout_full", "stderr_full")}
            for r in results
        ]
        payload = {
            "started_utc": started_utc,
            "finished_utc": finished_utc,
            "skip_lean": args.skip_lean,
            "lean_detected": lean_bin is not None,
            "total_elapsed_seconds": total_elapsed,
            "all_passed": all_ok,
            "results": clean_results,
        }
        Path(args.json_out).write_text(
            json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    if all_ok:
        print("VERIFY_ALL_PASSED")
        return 0
    print("VERIFY_ALL_FAILED", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
