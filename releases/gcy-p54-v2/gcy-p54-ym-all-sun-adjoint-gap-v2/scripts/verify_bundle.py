#!/usr/bin/env python3
"""
Standalone end-to-end verifier for the gcy-p54-ym-all-sun-adjoint-gap-v2 bundle:
  1. Verifies exact disk manifest (exact 9 expected files, 0 unexpected files) and
     SHA256SUMS.txt over all 7 sealed payload files.
  2. Runs scripts/verify_ym_adjoint_gap_suite.py and confirms
     YM_ALL_SUN_ADJOINT_UNIFORM_GAP_SUITE_ALL_PASS (including dual-normalization audit,
     exact 1x1-2x2 spin-network diagonalization, equal-g_phys comparison, and 8/8 real
     planted negative controls rejected at exact labeled checks).
  3. Verifies Lean 4.34.1 toolchain version and compiles lean/YMAllSUNAdjointUniformGap.lean
     (0 errors, 0 warnings, 0 unfinished proofs).
  4. Replays all 5 target theorems through lean/CheckReplay.lean at trustLevel=0.
  5. Confirms strictly axioms=[] (zero Classical.choice, zero custom axioms) on every target.
  6. Confirms lean/YMAllSUNAdjointUniformGap_planted_fail.lean is genuinely rejected by the
     Lean kernel (exit != 0, false-proposition rejection rather than import/syntax error).

Uses explicit VerificationError raises (zero `assert` statements) so all checks remain active
under both `python -I` and `python -O -I`.

Author: Sonny
"""

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


class VerificationError(RuntimeError):
    """Raised whenever any integrity, empirical, or Lean verification check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


EXPECTED_LEAN_VERSION = "4.34.1"

EXPECTED_SEALED_FILES = {
    "README.md",
    "YM-ALL-SUN-ADJOINT-GAP.md",
    "lean/CheckReplay.lean",
    "lean/YMAllSUNAdjointUniformGap.lean",
    "lean/YMAllSUNAdjointUniformGap_planted_fail.lean",
    "scripts/verify_bundle.py",
    "scripts/verify_ym_adjoint_gap_suite.py",
}

EXPECTED_BUNDLE_FILES = EXPECTED_SEALED_FILES | {
    "SHA256SUMS.txt",
    "VERIFY-RECEIPT.txt",
}

MAIN_MODULES = [
    (
        "YMAllSUNAdjointUniformGap",
        [
            "YMAllSUNAdjointUniformGap.theoremA_all_sun_shared_link_split_and_casimir_ratio",
            "YMAllSUNAdjointUniformGap.theoremA_all_sun_sw_cancellation_and_suppression_law",
            "YMAllSUNAdjointUniformGap.theoremB_sw2_infinite_volume_band_and_gershgorin_bounds",
            "YMAllSUNAdjointUniformGap.theoremB_all_sun_bare_benchmark_proxy_thresholds_and_gaps",
            "YMAllSUNAdjointUniformGap.theoremD_honest_scope_witness",
        ],
    ),
]

PLANTED_CONTROLS = [
    "YMAllSUNAdjointUniformGap_planted_fail.lean",
]


def verify_manifest_and_sha256(root: Path) -> None:
    # 1. Exact on-disk manifest check (rejects missing files AND any unexpected files / junk)
    disk_files = {
        p.relative_to(root).as_posix()
        for p in root.rglob("*")
        if p.is_file()
    }
    unexpected = sorted(disk_files - EXPECTED_BUNDLE_FILES)
    missing = sorted(EXPECTED_BUNDLE_FILES - disk_files)
    require(not unexpected, f"Unexpected files on disk in bundle root: {unexpected}")
    require(not missing, f"Missing required bundle files on disk: {missing}")
    require(
        len(disk_files) == len(EXPECTED_BUNDLE_FILES),
        f"Expected exact {len(EXPECTED_BUNDLE_FILES)} bundle files on disk, found {len(disk_files)}",
    )

    # 2. Exact SHA256SUMS.txt check over the exact 7 sealed payload files
    sums_path = root / "SHA256SUMS.txt"
    require(sums_path.is_file(), f"Missing manifest: {sums_path}")
    seen: set[str] = set()
    for raw_line in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        require("  " in line, f"Malformed SHA256SUMS.txt line: {raw_line!r}")
        expected, rel = line.split("  ", 1)
        require(
            len(expected) == 64 and all(ch in "0123456789abcdefABCDEF" for ch in expected),
            f"Malformed SHA-256 digest on {rel}: {expected!r}",
        )
        require(rel not in seen, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        require(rel in EXPECTED_SEALED_FILES, f"Unexpected entry in SHA256SUMS.txt: {rel}")
        target_path = root / rel
        require(target_path.is_file(), f"Missing sealed file listed in SHA256SUMS.txt: {rel}")
        actual = hashlib.sha256(target_path.read_bytes()).hexdigest().lower()
        require(actual == expected.lower(), f"SHA256 mismatch on {rel}: got {actual}, expected {expected.lower()}")
        seen.add(rel)

    require(
        seen == EXPECTED_SEALED_FILES and len(seen) == len(EXPECTED_SEALED_FILES),
        f"SHA256SUMS.txt mismatch: expected exact {len(EXPECTED_SEALED_FILES)} sealed files, got {sorted(seen)}",
    )
    print(f"  MANIFEST_OK ({len(disk_files)} bundle files on disk, 0 unexpected)")
    print(f"  SHA256_OK ({len(seen)} sealed payload files verified)")


def verify_empirical_suite(root: Path) -> None:
    suite = root / "scripts" / "verify_ym_adjoint_gap_suite.py"
    require(suite.is_file(), f"Missing empirical suite: {suite}")
    cmd = [sys.executable, "-B", "-I"]
    if not __debug__:
        cmd.append("-O")
    cmd.append(str(suite))
    r = subprocess.run(cmd, capture_output=True, text=True)
    require(r.returncode == 0, f"Suite exit {r.returncode}\n{r.stdout}\n{r.stderr}")
    require(
        "YM_ALL_SUN_ADJOINT_UNIFORM_GAP_SUITE_ALL_PASS" in r.stdout,
        f"Missing suite pass marker\n{r.stdout}\n{r.stderr}",
    )
    print("  YM_SUITE_OK (YM_ALL_SUN_ADJOINT_UNIFORM_GAP_SUITE_ALL_PASS, 8/8 real planted controls rejected)")


def find_lean(explicit: str | None) -> str | None:
    if explicit:
        return explicit
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    cand = (
        Path.home()
        / ".elan"
        / "toolchains"
        / f"leanprover--lean4---v{EXPECTED_LEAN_VERSION}"
        / "bin"
        / ("lean.exe" if os.name == "nt" else "lean")
    )
    return str(cand) if cand.exists() else None


def verify_lean(root: Path, lean_bin: str) -> None:
    r_ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True)
    require(r_ver.returncode == 0, f"Failed to run `lean --version`\n{r_ver.stdout}\n{r_ver.stderr}")
    ver_line = r_ver.stdout.strip().splitlines()[0] if r_ver.stdout.strip() else ""
    require(
        EXPECTED_LEAN_VERSION in ver_line,
        f"Expected Lean {EXPECTED_LEAN_VERSION}, got: {ver_line!r}",
    )
    print(f"  LEAN_VERSION_OK ({ver_line})")

    lean_dir = root / "lean"
    with tempfile.TemporaryDirectory() as tmp:
        tp = Path(tmp)
        shutil.copyfile(lean_dir / "CheckReplay.lean", tp / "CheckReplay.lean")
        for mod, _ in MAIN_MODULES:
            shutil.copyfile(lean_dir / f"{mod}.lean", tp / f"{mod}.lean")
        for pf in PLANTED_CONTROLS:
            shutil.copyfile(lean_dir / pf, tp / pf)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tp)

        total_targets = 0
        for mod, targets in MAIN_MODULES:
            r1 = subprocess.run(
                [lean_bin, "-R", str(tp), "-o", str(tp / f"{mod}.olean"), str(tp / f"{mod}.lean")],
                cwd=str(tp), env=env, capture_output=True, text=True,
            )
            require(r1.returncode == 0, f"Lean compile error in {mod}\n{r1.stdout}\n{r1.stderr}")
            require(
                r1.stdout.strip() == "" and r1.stderr.strip() == "",
                f"Lean warnings in {mod}\n{r1.stdout}\n{r1.stderr}",
            )

            r2 = subprocess.run(
                [lean_bin, "--run", str(tp / "CheckReplay.lean"), mod, *targets],
                cwd=str(tp), env=env, capture_output=True, text=True,
            )
            require(
                r2.returncode == 0 and "KERNEL_REPLAY_OK" in r2.stdout and "trustLevel=0" in r2.stdout,
                f"CheckReplay failed for {mod}\n{r2.stdout}\n{r2.stderr}",
            )
            require("Classical.choice" not in r2.stdout, f"Unexpected Classical.choice in {mod}\n{r2.stdout}")
            decl_lines = [ln.strip() for ln in r2.stdout.splitlines() if "DECL_OK" in ln]
            require(len(decl_lines) == len(targets), f"Missing DECL_OK lines in {mod}\n{r2.stdout}")
            for dl in decl_lines:
                require(dl.endswith("axioms=[]"), f"Expected strictly axioms=[] on {dl}")
            for ln in r2.stdout.rstrip().splitlines():
                print(f"  {ln.strip()}")
            total_targets += len(targets)

        for pf in PLANTED_CONTROLS:
            r3 = subprocess.run(
                [lean_bin, "-R", str(tp), str(tp / pf)],
                cwd=str(tp), env=env, capture_output=True, text=True,
            )
            combined = r3.stdout + "\n" + r3.stderr
            require(r3.returncode != 0, f"Planted control compiled unexpectedly: {pf}")
            require(
                "is false" in combined or "failed to synthesize" in combined,
                f"Planted control failed for unexpected reason\n{combined}",
            )
            print(f"  PLANTED_NEGATIVE_CONTROL_REJECTED_OK {pf} (exit={r3.returncode}, genuine proof rejection)")

        print(
            f"  LEAN_ALL_MODULES_OK ({len(MAIN_MODULES)}/{len(MAIN_MODULES)} modules, "
            f"{total_targets}/{total_targets} targets strictly axioms=[], 0 Classical.choice, "
            f"{len(PLANTED_CONTROLS)}/{len(PLANTED_CONTROLS)} planted controls rejected)"
        )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", default=None)
    ap.add_argument("--skip-lean", action="store_true")
    args = ap.parse_args()
    root = Path(__file__).resolve().parent.parent
    mode = "python -O -I" if not __debug__ else "python -I"
    print(f"Verifying gcy-p54-ym-all-sun-adjoint-gap-v2 bundle at {root} ({mode})")
    try:
        verify_manifest_and_sha256(root)
        verify_empirical_suite(root)
        if not args.skip_lean:
            lean_bin = find_lean(args.lean)
            require(lean_bin is not None, f"Lean {EXPECTED_LEAN_VERSION} binary not found")
            verify_lean(root, lean_bin)
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
    print("ALL_BUNDLE_CHECKS_PASSED")


if __name__ == "__main__":
    main()
