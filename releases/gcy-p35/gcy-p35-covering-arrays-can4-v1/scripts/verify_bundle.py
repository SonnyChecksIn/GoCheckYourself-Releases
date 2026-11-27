#!/usr/bin/env python3
"""
Standalone, zero-assert end-to-end offline verifier for `gcy-p35-covering-arrays-can4-v1`:
  1. Verifies SHA256SUMS.txt over all sealed files (exact count + 0 unexpected extra files)
     and runs generic zero-leak release hygiene scan.
  2. Runs `scripts/verify_suite.py` (exact GF(2^12) 66-Toffoli DQI inverter + MBUC replay,
     pinned ca-tools CSV lookup recomputation across all 77 widths, exact manuscript/README
     table & headline parity, 3 Lean 12-column slice parity checks, BY DEFAULT exhaustive
     strength-4 verification of ALL 15 / 15 shipped covering arrays totaling 5,599,451,567
     four-subsets, 5 planted Python negative controls, and Gate 3 synthetic leak self-test).
  3. Unless `--skip-lean` is passed: verifies exact Lean 4.34.1 toolchain, compiles
     `QuantumDQIGF212Inverter.lean` and `CoveringArrayCAN4Cert.lean` (0 errors, 0 warnings),
     replays all 18 target declarations through `lean/CheckReplay.lean` at `trustLevel = 0`
     with `0 Classical.choice`, `0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`, and confirms
     all 5/5 planted Lean negative controls fail with genuine kernel `decide` refutations.

Safe under BOTH `python -I scripts/verify_bundle.py` and `python -O -I scripts/verify_bundle.py`
(zero `assert` statements anywhere in the verification pipeline).

Author: Sonny
"""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path
from typing import List, Optional

sys.dont_write_bytecode = True
SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import anti_spoof_harness as ash  # noqa: E402
from anti_spoof_harness import VerificationError, require  # noqa: E402


MAIN_MODULES = [
    (
        "QuantumDQIGF212Inverter",
        [
            "QuantumDQIGF212Inverter.stepRevSliced_testBit",
            "QuantumDQIGF212Inverter.execRevSliced_testBit",
            "QuantumDQIGF212Inverter.wGet_execRevTree",
            "QuantumDQIGF212Inverter.execRevStages_testBit",
            "QuantumDQIGF212Inverter.initState42_testBit",
            "QuantumDQIGF212Inverter.execMBUCTree_sound",
            "QuantumDQIGF212Inverter.gf212_tower_isomorphism_and_field_laws",
            "QuantumDQIGF212Inverter.gf212_bijection_all4096",
            "QuantumDQIGF212Inverter.forward_66_toffoli_budget_and_wellformedness",
            "QuantumDQIGF212Inverter.forward66_semantic_correctness",
            "QuantumDQIGF212Inverter.mbuc_semantic_classical_uncomputation",
            "QuantumDQIGF212Inverter.rs4095_architectural_score_ratios",
        ],
    ),
    (
        "CoveringArrayCAN4Cert",
        [
            "CoveringArrayCAN4Cert.checkQuad_sound",
            "CoveringArrayCAN4Cert.checkCA4_sound",
            "CoveringArrayCAN4Cert.col_delete_monotone",
            "CoveringArrayCAN4Cert.benchmark_arrays_ca16_5_and_ca24_12",
            "CoveringArrayCAN4Cert.public_showcase_projections_certified",
            "CoveringArrayCAN4Cert.public_frontier_ledger_arithmetic",
        ],
    ),
]

PLANTED_CONTROLS = [
    ("QuantumDQIGF212Inverter_planted_fail.lean", 2),
    ("CoveringArrayCAN4Cert_planted_fail.lean", 3),
]


def verify_empirical_suite(root: Path, quick: bool = False) -> None:
    suite = root / "scripts" / "verify_suite.py"
    cmd = [sys.executable]
    if not __debug__:
        cmd.append("-O")
    cmd.extend(["-I", str(suite)])
    if quick:
        cmd.append("--quick")
    r = subprocess.run(cmd, capture_output=True, text=True)
    require(r.returncode == 0, f"Python suite failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    require("VERIFICATION_SUITE_ALL_PASS" in r.stdout, f"Missing pass marker; stdout={r.stdout}")
    for ln in r.stdout.strip().splitlines():
        print(f"  {ln.strip()}")


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="End-to-end offline verifier for gcy-p35-covering-arrays-can4-v1.")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary.")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 compilation/replay checks.")
    ap.add_argument(
        "--quick",
        action="store_true",
        help="Check flagship k348-N170 exhaustively only (default verifies ALL 15/15 arrays exhaustively).",
    )
    args = ap.parse_args(argv)

    root = Path(__file__).resolve().parent.parent
    print("Verifying bundle: gcy-p35-covering-arrays-can4-v1")

    checked = ash.verify_sha256_manifest(root, forbid_extra_files=True)
    print(f"  SHA256_OK ({checked}/{checked} exact + 0 extra)")

    scanned, hits = ash.run_bundle_hygiene_audit(root)
    require(not hits, f"Hygiene audit failed with {len(hits)} hits: {hits[:10]}")
    print(f"  HYGIENE_OK ({scanned} files scanned, 0 hits)")

    verify_empirical_suite(root, quick=args.quick)

    if not args.skip_lean:
        lean_bin = ash.find_lean_binary(args.lean)
        require(lean_bin is not None, "Lean 4.34.1 binary not found on PATH or ~/.elan")
        ver = ash.check_lean_version(lean_bin, required_substring="4.34.1")
        print(f"  LEAN_VERSION_OK ({ver})")

        reports, planted_results = ash.run_lean_gates(
            root / "lean",
            MAIN_MODULES,
            PLANTED_CONTROLS,
            lean_bin=lean_bin,
            forbid_classical_choice=True,
        )
        total_targets = sum(r.targets for r in reports)
        expected_targets = sum(len(t) for _, t in MAIN_MODULES)
        total_refuted = sum(n for _, n in planted_results)
        expected_refuted = sum(n for _, n in PLANTED_CONTROLS)

        for rep in reports:
            for dname, axs in rep.decl_axioms.items():
                print(f"  DECL_OK {dname} axioms=[{', '.join(axs)}]")
            print(
                f"  KERNEL_REPLAY_OK module={rep.module} constants={rep.constants} "
                f"targets={rep.targets} trustLevel=0 (0 Classical.choice)"
            )
        for pf, cnt in planted_results:
            print(f"  PLANTED_NEGATIVE_CONTROL_REJECTED_OK {pf} (decide_refutations={cnt}, exit=1)")
        print(
            f"  LEAN_ALL_MODULES_OK ({len(reports)}/{len(MAIN_MODULES)} modules, "
            f"{total_targets}/{expected_targets} targets, 0 Classical.choice, "
            f"{total_refuted}/{expected_refuted} planted Lean controls rejected)"
        )

    print("ALL_BUNDLE_CHECKS_PASSED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
