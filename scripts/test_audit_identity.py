#!/usr/bin/env python3
"""Kill-test: the audit must still fail when a private-identity token is planted inside an
immutable bundle (fails closed), and must pass on an untouched copy (control)."""

from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def run_audit(root: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", "-O", "-I", str(root / "scripts" / "audit_repo.py")],
        cwd=str(root), capture_output=True, text=True, check=False,
    )


def main() -> int:
    token = "".join(("/ho", "me/", "son", "ny/x"))
    allowed = "".join(("Ba", "uer", "schmidt"))
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "repo"
        shutil.copytree(REPO_ROOT, root, ignore=shutil.ignore_patterns(".git", "__pycache__"))
        control = run_audit(root)
        if control.returncode != 0:
            print("KILL_TEST_FAIL: control copy does not pass audit\n" + control.stderr[-800:])
            return 1
        bundles = sorted(p for p in (root / "releases").glob("*/*") if p.is_dir())
        if not bundles:
            print("KILL_TEST_FAIL: no bundle found to plant into")
            return 1
        target = bundles[0] / "README.md"
        original = target.read_text(encoding="utf-8")
        # 1. allow-listed cited author must NOT trip the identity check
        target.write_text(original + f"\nSee {allowed} (cited author).\n", encoding="utf-8", newline="\n")
        ok_allow = "PRIVATE_IDENTITY" not in run_audit(root).stderr
        # 2. planted identity inside a sealed bundle must fail the audit
        target.write_text(original + f"\nplanted {token}\n", encoding="utf-8", newline="\n")
        planted = run_audit(root)
        if planted.returncode == 0 or "PRIVATE_IDENTITY" not in planted.stderr:
            print("KILL_TEST_FAIL: planted identity inside bundle was not rejected")
            return 1
        if not ok_allow:
            print("KILL_TEST_FAIL: allow-listed cited author wrongly rejected")
            return 1
    print("KILL_TEST_PASS: planted identity in bundle rejected; allow-list and control behave")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
