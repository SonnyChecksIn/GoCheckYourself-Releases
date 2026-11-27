#!/usr/bin/env python3
"""
Standalone end-to-end verifier for the Erdos Problem #36 (gcy-p41-erdos36-minimum-overlap-v1) bundle:
  1. SHA-256 integrity verification over all sealed bundle files.
  2. Pure-stdlib exact certificate verification (zero third-party packages):
       - 600-step asymmetric rational upper bound (0.380873604599 < 0.3808737)
       - Exact 3D elementary-cell cover (29,520 cells, 0 gaps) + 9 exact R^2 (c_8, d_8) harmonic covers
       - Global lower bound strictly exceeding 0.380600 (width < 0.000274)
       - Direct 512-bit dyadic Machin-pi + exact Z[i] Hermitian Sylvester/Bareiss replay of the
         bundled global limiting dual certificate + 5/5 planted faults rejected.
       - Optional complete 413/413 leaf companion archive verification (--full-413-tar / --full-413-dir,
         with optional --sample-413, --workers, and --use-arb).
  3. Standalone zero-Mathlib Lean 4.34.1 verification:
       - Compiles both Erdos #36 Lean modules (0 errors, 0 warnings, 0 sorry).
       - Replays all 14/14 target theorems through CheckReplay.lean at trustLevel=0 (0 Classical.choice).
       - Confirms both paired *_planted_fail.lean negative controls fail compilation (exit != 0).
"""

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


MAIN_MODULES = [
    (
        "Erdos36Paper41Foundations",
        [
            "Erdos36Paper41Foundations.theorem1_piecewise_linear_max_principle",
            "Erdos36Paper41Foundations.theorem2_lorentz_cone_self_duality",
            "Erdos36Paper41Foundations.theorem3_lp_weak_duality_soundness",
            "Erdos36Paper41Foundations.theorem4_concave_8vertex_minimum_principle",
            "Erdos36Paper41Foundations.theorem5_fourier_cones_and_symmetry_reduction",
            "Erdos36Paper41Foundations.theorem6_separable_concave_5d_minimum",
            "Erdos36Paper41Foundations.theorem7_r2_harmonic_cover_tautology",
            "Erdos36Paper41Foundations.theorem8_parseval_overlap_sum_soundness",
        ],
    ),
    (
        "Erdos36Paper41CertifiedBounds",
        [
            "Erdos36Paper41Bounds.kronecker_no_carry_digit_extract",
            "Erdos36Paper41Bounds.theorem9_sharp600_p41_kronecker_ub",
            "Erdos36Paper41Bounds.theorem10_domain_19roots_exact_cover",
            "Erdos36Paper41Bounds.theorem11_p41_progression_past_038060_and_bracket",
            "Erdos36Paper41Bounds.theorem12_limiter_p41_exact_28_lorentz_cones",
            "Erdos36Paper41Bounds.theorem13_limiter_r2_harmonic_cover_check",
        ],
    ),
]

PLANTED_CONTROLS = {
    "Erdos36Paper41Foundations": "Erdos36Paper41Foundations_planted_fail.lean",
    "Erdos36Paper41CertifiedBounds": "Erdos36Paper41CertifiedBounds_planted_fail.lean",
}


def verify_sha256(root: Path):
    sums_path = root / "SHA256SUMS.txt"
    if not sums_path.exists():
        raise FileNotFoundError(f"Missing {sums_path}")
    checked = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split("  ", 1)
        actual = hashlib.sha256((root / rel).read_bytes()).hexdigest().lower()
        assert actual == expected.lower(), f"SHA256 mismatch on {rel}"
        checked += 1
    print(f"  SHA256_OK ({checked} files verified)", flush=True)


def verify_certificates(root: Path, args):
    script = root / "scripts" / "verify_erdos36_certificates.py"
    cmd = [sys.executable, "-I", str(script)]
    if args.full_413_tar:
        cmd.extend(["--full-413-tar", args.full_413_tar])
    if args.full_413_dir:
        cmd.extend(["--full-413-dir", args.full_413_dir])
    if args.sample_413:
        cmd.extend(["--sample-413", str(args.sample_413)])
    if args.workers and args.workers > 1:
        cmd.extend(["--workers", str(args.workers)])
    if args.use_arb:
        cmd.append("--use-arb")

    lines = []
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert proc.stdout is not None
    for line in proc.stdout:
        line_s = line.rstrip("\r\n")
        print(line_s, flush=True)
        lines.append(line_s)
    rc = proc.wait()
    joined = "\n".join(lines)
    assert rc == 0, f"Certificate verifier failed (exit={rc})"
    assert "ERDOS36_CERTIFICATES_ALL_PASS" in joined, "Missing ERDOS36_CERTIFICATES_ALL_PASS marker"


def find_lean(explicit):
    if explicit:
        return explicit
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    cand = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.34.1"
        / "bin"
        / ("lean.exe" if os.name == "nt" else "lean")
    )
    return str(cand) if cand.exists() else None


def verify_lean(root: Path, lean_bin: str):
    lean_dir = root / "lean"
    with tempfile.TemporaryDirectory() as tmp:
        tp = Path(tmp)
        shutil.copyfile(lean_dir / "CheckReplay.lean", tp / "CheckReplay.lean")
        for mod, _ in MAIN_MODULES:
            shutil.copyfile(lean_dir / f"{mod}.lean", tp / f"{mod}.lean")
            planted = PLANTED_CONTROLS[mod]
            shutil.copyfile(lean_dir / planted, tp / planted)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tp)

        total_targets = 0
        for mod, targets in MAIN_MODULES:
            r1 = subprocess.run(
                [lean_bin, "-R", str(tp), "-o", str(tp / f"{mod}.olean"), str(tp / f"{mod}.lean")],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            assert r1.returncode == 0, f"Lean compile error in {mod} --\n{r1.stdout}\n{r1.stderr}"
            assert r1.stdout.strip() == "" and r1.stderr.strip() == "", (
                f"Lean warnings in {mod} --\n{r1.stdout}\n{r1.stderr}"
            )

            r2 = subprocess.run(
                [lean_bin, "--run", str(tp / "CheckReplay.lean"), mod, *targets],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            assert r2.returncode == 0 and "KERNEL_REPLAY_OK" in r2.stdout and "trustLevel=0" in r2.stdout, (
                f"CheckReplay failed for {mod} --\n{r2.stdout}\n{r2.stderr}"
            )
            assert "Classical.choice" not in r2.stdout, f"Unexpected Classical.choice in {mod} --\n{r2.stdout}"
            print(f"  {r2.stdout.strip().splitlines()[-1]}", flush=True)
            total_targets += len(targets)

            planted = PLANTED_CONTROLS[mod]
            r3 = subprocess.run(
                [lean_bin, "-R", str(tp), str(tp / planted)],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            assert r3.returncode != 0, f"Planted negative control compiled unexpectedly: {planted}"
            print(f"  PLANTED_NEGATIVE_CONTROL_REJECTED_OK {planted} (exit={r3.returncode})", flush=True)

        print(
            f"  LEAN_ALL_MODULES_OK ({len(MAIN_MODULES)}/{len(MAIN_MODULES)} modules, "
            f"{total_targets}/{total_targets} targets, 0 Classical.choice, "
            f"{len(PLANTED_CONTROLS)}/{len(PLANTED_CONTROLS)} planted controls rejected)",
            flush=True,
        )


def main():
    ap = argparse.ArgumentParser(description="End-to-end offline verifier for Erdos #36 standalone bundle.")
    ap.add_argument("--lean", default=None)
    ap.add_argument("--skip-lean", action="store_true")
    ap.add_argument("--full-413-tar", default=None)
    ap.add_argument("--full-413-dir", default=None)
    ap.add_argument("--sample-413", type=int, default=0)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--use-arb", action="store_true")
    args = ap.parse_args()
    root = Path(__file__).resolve().parent.parent
    print(f"Verifying Erdos #36 standalone bundle at {root}", flush=True)
    verify_sha256(root)
    verify_certificates(root, args)
    if not args.skip_lean:
        lean_bin = find_lean(args.lean)
        if not lean_bin:
            raise RuntimeError("Lean binary not found; pass --lean /path/to/lean or --skip-lean")
        verify_lean(root, lean_bin)
    print("ALL_BUNDLE_CHECKS_PASSED", flush=True)


if __name__ == "__main__":
    main()
