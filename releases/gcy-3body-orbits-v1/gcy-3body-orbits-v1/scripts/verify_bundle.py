#!/usr/bin/env python3
"""
Standalone Offline Zero-Assert Verifier for `gcy-3body-orbits-v1` (GCY-2 Standard)
==================================================================================
Self-contained 256/384-bit Arb (`python-flint`) + standalone zero-Mathlib Lean 4.34.1
offline verification suite (0 Python `assert` statements; identical behavior under
`python -I` and `python -O -I`; writes 0 bytes inside the unpacked bundle directory):

  Stage 0 (Integrity): AST zero-`assert` check across all Python files, exact 11-file
          and 3-directory disk manifest check (rejecting stray files, empty stray
          directories, and symlinks), bit-exact SHA-256 verification of all 10 sealed
          payload files in `SHA256SUMS.txt`, and static Lean proof-escape scan.
  Stage 1 (35-Orbit & 3-KAM Arb Certificate Audit + Proposition 33 + Monodromy Order-4):
          Strict RFC-8259 JSON parsing, full gate verification across all 35 orbit boxes
          (`34/35` Krawczyk-certified strictly inside published rational boxes for vx, vy,
          and T; `34/34` exact Morse indices; `32/34` decided linear stabilities checked
          against rigorous cosine / Krein intervals with `0` conflicts; honest limits on
          `#10 butterfly-IV` and `#15/#16 yin-yang-II`), exact 256-bit Arb recomputation
          of energy `H`, scale invariant `Q = T^2 |H|^3`, Proposition 33 pairwise
          distinctness (`31` certified equal-mass boxes -> at least `29` distinct + `3`
          unequal-mass = at least `32` pairwise distinct certified orbits), rigorous
          orientation-independent order-4 linear non-resonance derived directly from the
          256/384-bit Arb monodromy cosine intervals (`PROVED`), exact Newtonian Kepler
          homogeneity rescaling of figure-eight twist to Kapela & Simo (2017, p. 14)
          energy `h_KS = -1.2929708570`, transparent inspection of all 4 Cartesian Darboux
          KAM diagnostic flags (`COMPUTED`), and stored `NC01`-`NC12` control parity.
  Stage 2 (Live 256-Bit Arb ODE, Krawczyk, Monodromy & Broken-Geodesic Morse Replay):
          Clean-room live 256-bit Arb Picard-Lindelof + Krawczyk contraction + monodromy
          + exact broken-geodesic Morse index replay on `figure-eight` (`m3 = 1`, fast
          single-shooting `order=32, tol=1e-36`; full `M=4, order=36` via `--orbit figure-eight`),
          plus live 256-bit Arb `C^1` validated Taylor monodromy symplecticity/stability
          replays on `masses-1-1-97-80`, `moth-I`, and `masses-1-1-3-2` directly from
          `data/orbit_catalog_35.json` (plus optional `--orbit <slug>`,
          `--recertify-all-orbits`, and `--recertify-kam` flags).
  Stage 3 (Structured Parity): Exact `MANUSCRIPT.md` / `README.md` title equality,
          forbidden-overclaim guards, row-by-row parsing of the 35-orbit table, 3-orbit
          KAM table, and 3-orbit KAM diagnostic flags table against
          `data/three_body_arb_certificates.json`, exact `NC01`-`NC12` ID/name parity,
          zero `>= 1.0000` round-up enforcement on `< 1` bounds/cosines, 40/40 Lean
          bridge parity, and explicit published archive SHA-256 integrity anchor checks.
  Stage 4 (12 Unified Built-in Planted Negative Controls): `NC01`-`NC12` exercising the
          live 256-bit Arb integrator, invariants, monodromy, Morse Sylvester/Rump checker,
          and real Stage 1 certificate auditor (all 12/12 must be rejected, matching
          `data/three_body_arb_certificates.json` and `MANUSCRIPT.md` identically).
  Stage 5 (Lean 4.34.1 B3+ / B4+ Verification): Fail-closed `--lean` / `LEAN_BIN`
          resolution with exact semantic `lean --version` regex (`== 4.34.1`), printed
          binary path + SHA-256 digest, `PATH` prepend, and `LEAN_SYSROOT` export;
          `-DwarningAsError=true` compilation in an OS temp dir; `trustLevel = 0` kernel
          replay via `CheckReplay.lean` with exact (`==`) axiom sets (`0 Classical.choice`
          across all 322 local constants; `3 []`, `3 [propext]`, `34 [Quot.sound, propext]`),
          cryptographically pinned canonical `(levelParams, Expr)` SHA-256 digests on all
          `40/40` target theorem types and all `29/29` transitive local helper definitions
          independently re-hashed in Python (`69/69`), and `6/6` planted Lean controls
          refuted by kernel `decide` (pass `--skip-lean` to skip Stage 5).

Note on cryptographic integrity: the published archive SHA-256 is the root cryptographic
integrity anchor; Stage 3 parity checks catch unintentional drift across local files.

Author: Sonny
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from flint import acb, arb, arb_mat, ctx

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
LEAN_DIR = ROOT / "lean"
SCRIPTS_DIR = ROOT / "scripts"
MANUSCRIPT_PATH = ROOT / "MANUSCRIPT.md"
README_PATH = ROOT / "README.md"
CATALOG_PATH = DATA_DIR / "orbit_catalog_35.json"
CERT_PATH = DATA_DIR / "three_body_arb_certificates.json"

EXPECTED_LEAN_VERSION = "4.34.1"
LEAN_VERSION_EXACT_RX = re.compile(r"\bversion\s+4\.34\.1(?=[,\s\)]|$)")
EXPECTED_LEAN_CONSTANTS = 322

EXPECTED_SEALED_FILES = {
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "data/orbit_catalog_35.json",
    "data/three_body_arb_certificates.json",
    "lean/CheckReplay.lean",
    "lean/ThreeBodyCertified.lean",
    "lean/ThreeBodyCertified_planted_fail.lean",
    "scripts/three_body_arb_engine.py",
    "scripts/verify_bundle.py",
}
EXPECTED_BUNDLE_FILES = EXPECTED_SEALED_FILES | {"SHA256SUMS.txt"}
EXPECTED_BUNDLE_DIRS = {"data", "lean", "scripts"}

EXPECTED_CONTROLS = [
    ("NC01", "perturbed_ic_figure8_vx_plus_1e-5"),
    ("NC02", "perturbed_period_figure8_tau_plus_1e-5"),
    ("NC03", "wrong_mass_97_80_to_98_80_shooting_residual"),
    ("NC04", "broken_reversing_symmetry_Rx_neq_x"),
    ("NC05", "broken_zero_angular_momentum"),
    ("NC06", "collision_box_straddling_singularity"),
    ("NC07", "non_symplectic_monodromy_perturbation"),
    ("NC08", "non_unit_determinant_monodromy"),
    ("NC09", "unstable_orbit_3_2_rejected_as_elliptic"),
    ("NC10", "singular_morse_block_rejected_by_sylvester_gershgorin"),
    ("NC11", "mutated_cert_krawczyk_theta_ge_1"),
    ("NC12", "mutated_kam_97_80_positive_twist_det"),
]

LEAN_TARGETS_EMPTY_AXIOMS = {
    "ThreeBodyCertified.conditional_kam_implication",
    "ThreeBodyCertified.twist_alone_insufficient",
    "ThreeBodyCertified.certified_orbit_count_ledger",
}

LEAN_TARGETS_PROPEXT_ONLY = {
    "ThreeBodyCertified.reversorR_involutive",
    "ThreeBodyCertified.eulerStart_is_R_fixed",
    "ThreeBodyCertified.sylvester_kernel_pinning_2x2",
}

PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "ThreeBodyCertified.iabs_nonneg":
        "b6301a2cd2895b052247609fcad4c09e34393733d1338d6df9474950417881ea",
    "ThreeBodyCertified.iabs_zero_iff":
        "691d56dbe0819570f891cb59708a05667960605a4cc30901de3d5058c126cb3f",
    "ThreeBodyCertified.iabs_sub_comm":
        "ab76a4d971c8885ffaae83f7ede226bfff502fe4fe56312028eaad770d730330",
    "ThreeBodyCertified.iabs_triangle":
        "3551062a2652b8923f31defea83a487e63eb662e4c242e0020aa4e9a2f5ad489",
    "ThreeBodyCertified.iabs_sub_triangle":
        "c8d5fbae8df481d050d13f46faf35ac2865308434072954fc93bcae405a2cf4b",
    "ThreeBodyCertified.iabs_le_iff":
        "2d4ee61146ea7def50c3cd6e770181adca7c372f2614f194a14bc5b0c457c791",
    "ThreeBodyCertified.iabs_lt_iff":
        "c73a0534834b4398a25275084d2a2237a06bcedfc6d99f6408a4b1869075b3d5",
    "ThreeBodyCertified.krawczyk_1d_strict_inclusion":
        "cdb13a76939cd40006faa04c619ff99d1ac6b23cc80235dd410dbe696902a6d1",
    "ThreeBodyCertified.krawczyk_1d_uniqueness":
        "5ea676da1a58a228fa7562d26af1c2d6043a4fc47cef511084a7a2f5f59fef08",
    "ThreeBodyCertified.krawczyk_1d_root_bound":
        "66e335cba2789fd533f3983b5e6f98424f83a35e44e8bdc76ce897d34fd41020",
    "ThreeBodyCertified.normInf2_nonneg":
        "9f14df32b8737f956b3317f1c0c03f32d630d2969eda13d302fbe0cd2e202caa",
    "ThreeBodyCertified.normInf2_zero_iff":
        "e54c589638673059f8e6a7b0a1b486047febcb224dcdde197879b89b1419a2a4",
    "ThreeBodyCertified.normInf2_sub_triangle":
        "d9aade3599064cd7d42234412ca235b08452f0f421d4e9842057c0145d292da7",
    "ThreeBodyCertified.krawczyk_2d_strict_inclusion":
        "9aedf116e5032eb26c1a0a5d7b077acd4ba91d24ba53756eddbd22c739c9d3ae",
    "ThreeBodyCertified.krawczyk_2d_uniqueness":
        "5d096b1808abc719f53fc621892fe86d75e14376b2a7d35eda6d34b21682f6ff",
    "ThreeBodyCertified.symplectic2_identity":
        "5b126bf28fceb5391c9cfb9f6c3445dbb0b9cd6f254a0eeba34c5ed3a247a2aa",
    "ThreeBodyCertified.symplectic2_elliptic_disc_neg":
        "2934833f3be5d26e80936107870126f21fd9b15f3d00178c3275cbe741208701",
    "ThreeBodyCertified.symplectic2_hyperbolic_disc_pos":
        "62b301469c549d96289ac41a40ecb3e648a3c0c342a6d1ca8a95bfa64a809132",
    "ThreeBodyCertified.monodromy_quartic_discriminant":
        "2ab74060caffdc5bcad40d89e36d30894c52241db33840227dd3db6d5bba31a0",
    "ThreeBodyCertified.monodromy_trace_bound_of_elliptic":
        "d1359db648f42b41bcd8559f230748e9cfe5751aa5230345f89b676047c4baed",
    "ThreeBodyCertified.quartic_roots_strictly_elliptic":
        "aff4eb94969d938b4298ed4c2d5a5905f7ae5fe0ee2a512f2f2e2858a430f713",
    "ThreeBodyCertified.reversorR_involutive":
        "002cb55ab876035d05c963feafb5d4358d464155df8adce346b4a78c42697289",
    "ThreeBodyCertified.eulerStart_is_R_fixed":
        "ad065206b5cb3d9d81851e624283d41c8d4b663a8d6665abaf847554e2e8fb38",
    "ThreeBodyCertified.eulerStart_conservation":
        "ee41eeab03efe8efc04d37c5e01c05596fa6d825e5e889c53ad384ec3f43f3da",
    "ThreeBodyCertified.sq_nonneg_int":
        "c681f5909c194901238b1ad3f59bb964c76686cc9d41fc45fa623f7e0793c685",
    "ThreeBodyCertified.lagrange_2d_int":
        "a959108afbe8cd1e8b589a3943d33372ec2c7247ba73b4a8489ba8d1d7c2a29f",
    "ThreeBodyCertified.three_eq_shooting_implies_R_fixed":
        "a450b81569e72ece0eb61b5c441d99ec56bab90b7794aa13afb8b9355fcc3c83",
    "ThreeBodyCertified.eulerStart_energy_rational_m3":
        "377cff51d4bce63c282edc7973ff469158903b40c365e681082650d6cccfd76e",
    "ThreeBodyCertified.energy_identity_m3_97_80":
        "be18bf2cc82309707265207d69c7374fdbda1c2e97b1e82d7ca5274fd8c4dac4",
    "ThreeBodyCertified.energy_identity_equal_mass":
        "d27ee7bc28d7ce11b273312de0e9e8339f5c56a43ccddfd709450b0b8dc34bed",
    "ThreeBodyCertified.sylvester_kernel_pinning_2x2":
        "63aa7510ad44f2c23cf941e0ad9433bf70219979e3a7f0b764fe6e2a0663b480",
    "ThreeBodyCertified.iabs_mul":
        "67cc51363f2a460218e1d3bc7d4532958c03e74f87ed8e1bf49d694fe5fe6fd4",
    "ThreeBodyCertified.strict_diag_dom_2x2_injective":
        "a621dd85aa703bc47fca38527cf2b57cfd4b9452444ad76667559f9dd7e8aad9",
    "ThreeBodyCertified.rump_homotopy_strict_diag_dom_2x2":
        "954f9a78f0b72cd27cd79cad5f5825fdb7b0d536631e03fd09e81fb3c3989283",
    "ThreeBodyCertified.conditional_kam_implication":
        "59d1626c2c4720aa5bfb1cd638a0eb905b9fc09c232e4f7b8833834bdc710a3c",
    "ThreeBodyCertified.twist_alone_insufficient":
        "70de64c90cf01b5006cdb49cb369e6421c0bdd3c51f411615123a223d1afa40e",
    "ThreeBodyCertified.rational_strict_neg_interval":
        "24f0da3f964e440c67e5c94688889277eae374752a29111f8739507a80b1c857",
    "ThreeBodyCertified.moth_97_80_twist_outward_neg":
        "bf5a6b4fc3f457cc59906a5c798a61a6658319c39e64e59d7c6e17045b7bfd43",
    "ThreeBodyCertified.moth_equal_mass_twist_outward_neg":
        "6264a6975b039520caae6d142b23a27c0aebaed6d5c846c31c1c1f4d037e60f0",
    "ThreeBodyCertified.certified_orbit_count_ledger":
        "c97f5317760b4827197f1284a5b26291f99d4bbd31b19d8cd0a6173fc8a30c4d",
}

LEAN_TARGETS = list(PINNED_LEAN_TARGET_TYPE_SHA256.keys())

PINNED_LEAN_HELPER_DEF_SHA256 = {
    "ThreeBodyCertified.J2":
        "01fdc79de34ea0a5719b9f5c537b0904825c2bf79b2d7f1a0e1b81e8fd3e889c",
    "ThreeBodyCertified.KAMHypotheses":
        "e6a633f8910a3227eb772763b3cd019a643ab2181fbdfab148d0c30e3578657a",
    "ThreeBodyCertified.KAMHypotheses.mk":
        "15469c91df5525a0581193cf2101de44747614e8fa6bf9e063dcf9e9ac92e9bd",
    "ThreeBodyCertified.Mat2":
        "ffda27ea5496c0d879bf24f6fcf7af2faec4f1c4c7a7db032ff935ddad1a6c4b",
    "ThreeBodyCertified.Mat2.a":
        "e6f5d863000933555c48a6cb534f5420e65f3defff1263ffb59449752ad59ce8",
    "ThreeBodyCertified.Mat2.b":
        "66a605fbb00d741fc16333621dd218ef6b0ed4c90d71d7c15a914419efdb2b30",
    "ThreeBodyCertified.Mat2.c":
        "6385e848279e890248b8ec6f2bb66ab0fd859d8029741b03ef33605dc3538eb6",
    "ThreeBodyCertified.Mat2.d":
        "f52c2b266c74cbf5d28e2d2f32279fc805fdc5f672e5250eaf39b430612776b0",
    "ThreeBodyCertified.Mat2.det":
        "c48d071445c540dafccf5a8b0015b8779801dd265a3db4737e277e978e0c68f0",
    "ThreeBodyCertified.Mat2.mk":
        "404ff74c5e023b5bbe83762720a3ac4c37a3223497b2bead849d924000f1b032",
    "ThreeBodyCertified.Mat2.mul":
        "62a794c23e87aedacd4cf8f25a2bcb51d7c396e8f9468a3581e937a0d6900b94",
    "ThreeBodyCertified.Mat2.scale":
        "88382cac2956c835092e5f293ee24ce3a741e24cebd10f6bbf8bc52ca2177b30",
    "ThreeBodyCertified.Mat2.trace":
        "7c5d7dd39dab7b64470fbc978ec3d8f003fb6b080a7cd000d5bd69362cadb0c2",
    "ThreeBodyCertified.Mat2.transpose":
        "70b0d25f9e8ecb350cb287adad388e3abef56f162d5fa48b5e95b1e92444d913",
    "ThreeBodyCertified.State8":
        "e9661817bece6294aa53b39db7d1fdadceb25028a26df8764a235d6f027896a4",
    "ThreeBodyCertified.State8.mk":
        "4bf8f10fefebe9c38ea6cc1bd82e8e8167540c300718000a3578420c28d19beb",
    "ThreeBodyCertified.State8.q1x":
        "e1ecb1760cae4e0895509801baefd2800c8a7cd0b092a2ba699b7ffa54848efd",
    "ThreeBodyCertified.State8.q1y":
        "679b4dfd4a8a9b5c97c73f286d6a8264fc367de6b65c7b878637e2a33663281a",
    "ThreeBodyCertified.State8.q2x":
        "401dda103cd57fe7ebf4714c775eafa211234eacf91a5bfb5e387505ae6b68c3",
    "ThreeBodyCertified.State8.q2y":
        "68a8a3ec49b071cad158cb92b541216f79e6636ecfa2cf67e6709a189eb31f77",
    "ThreeBodyCertified.State8.v1x":
        "b77178c038177350d5de40fbc71ce6d09abdb9862cd1d28ac198b6391fff5e3a",
    "ThreeBodyCertified.State8.v1y":
        "176f6811b222c3f8465f9a272f0c77933601d8d3441346eb1cd10069dae94d14",
    "ThreeBodyCertified.State8.v2x":
        "b5c4b7b974fdbafc3dcf55c76754506d0f8fa567bf8fb518e94dfc0f0fd1aac8",
    "ThreeBodyCertified.State8.v2y":
        "60a48fdf824c699d1aa14adc7acbe9579b8c6e54e271de06b35142d319905f56",
    "ThreeBodyCertified.eulerStart":
        "547bbe6373c74ef376a458c45bcd68cbf5997b6c006a258aba9ac867f7ccdb45",
    "ThreeBodyCertified.iabs":
        "2c14cade1bb30139ef14d82c8f95e96383174553685892dedb559d5da3ef83f7",
    "ThreeBodyCertified.normInf2":
        "d701a09cf8ccf6ffffaca31a3462c63ddfdf56825313097d43521c5780301b69",
    "ThreeBodyCertified.reversorR":
        "2fd4ac58cec3a5a037f54ebae8fe7eb24a0e0089e7bf281e67496272472ad423",
    "ThreeBodyCertified.sub2":
        "895e61c3d1652cc4754260699530077b16f34e907b0ae3cce925b94b39815e19",
}


class VerificationError(RuntimeError):
    """Explicit runtime verification failure (never stripped under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def _reject_nonfinite_json(tok: str) -> None:
    raise VerificationError(f"Non-RFC-8259 JSON token rejected: {tok!r}")


def load_strict_json(path: Path) -> dict:
    require(path.is_file(), f"Missing JSON file: {path}")
    return json.loads(path.read_text(encoding="utf-8"), parse_constant=_reject_nonfinite_json)


def load_engine():
    """Load scripts/three_body_arb_engine.py without writing bytecode inside bundle."""
    sys.dont_write_bytecode = True
    engine_path = SCRIPTS_DIR / "three_body_arb_engine.py"
    require(engine_path.is_file(), f"Missing Arb engine: {engine_path}")
    spec = importlib.util.spec_from_file_location("three_body_arb_engine", str(engine_path))
    require(spec is not None and spec.loader is not None, "Failed to create engine module spec")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def parse_arb_box_str(box_str: str) -> arb:
    """Parse '[[lo +/- r1], [hi +/- r2]]' into a rigorous enclosing Arb ball."""
    s = box_str.strip()
    require(s.startswith("[[") and s.endswith("]]"), f"Malformed Arb box string: {box_str!r}")
    inner = s[1:-1]
    parts = inner.split("], [")
    require(len(parts) == 2, f"Expected two bracketed endpoints in Arb box string: {box_str!r}")
    p0 = parts[0].strip()
    if not p0.endswith("]"):
        p0 = p0 + "]"
    p1 = parts[1].strip()
    if not p1.startswith("["):
        p1 = "[" + p1
    a0 = arb(p0)
    a1 = arb(p1)
    require(a0.is_finite() and a1.is_finite(), f"Non-finite Arb endpoints in: {box_str!r}")
    return a0.lower().union(a1.upper())


def prove_order4_nonresonance_from_monodromy(c1_iv: arb, c2_iv: arb) -> tuple[float, list[int]]:
    """
    Rigorously prove order-4 linear non-resonance (0 < |k1| + |k2| <= 4) directly from
    the certified 256/384-bit Arb monodromy reduced cosine intervals c1_iv, c2_iv in (-1, 1).
    Checks all 40 integer pairs over both relative imaginary-part sign orientations
    (lam1 = c1 + i*s1, lam2 = c2 +/- i*s2), so the lower bound is 100% orientation-independent.
    """
    require(
        bool(c1_iv > arb(-1)) and bool(c1_iv < arb(1))
        and bool(c2_iv > arb(-1)) and bool(c2_iv < arb(1)),
        "Monodromy cosine intervals are not strictly inside (-1, 1)",
    )
    s1_iv = (arb(1) - c1_iv * c1_iv).sqrt()
    s2_iv = (arb(1) - c2_iv * c2_iv).sqrt()
    lam1 = acb(c1_iv, s1_iv)
    min_lo = float("inf")
    closest_k = [0, 0]
    for sgn2 in (1, -1):
        lam2 = acb(c2_iv, s2_iv if sgn2 > 0 else -s2_iv)
        for k1 in range(-4, 5):
            for k2 in range(-4, 5):
                if 0 < abs(k1) + abs(k2) <= 4:
                    val = (lam1 ** k1) * (lam2 ** k2) - acb(1)
                    lo = float(abs(val).lower())
                    require(math.isfinite(lo) and lo > 0.0, f"Order-4 resonance not excluded at k=({k1},{k2}): lo={lo}")
                    if lo < min_lo:
                        min_lo = lo
                        closest_k = [k1, k2]
    return min_lo, closest_k


# =============================================================================
# STAGE 0: ZERO-ASSERT AST CHECK, DISK MANIFEST, SHA-256, & STATIC LEAN AUDIT
# =============================================================================
def check_zero_asserts() -> int:
    py_files = sorted(SCRIPTS_DIR.glob("*.py"))
    require(len(py_files) == 2, f"Expected 2 Python files in scripts/, found {len(py_files)}")
    total_asserts = 0
    for pf in py_files:
        tree = ast.parse(pf.read_text(encoding="utf-8"), filename=str(pf))
        n_assert = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
        require(n_assert == 0, f"Forbidden Python assert statement count in {pf.name}: {n_assert}")
        total_asserts += n_assert
    return total_asserts


def check_manifest_and_sha256() -> int:
    disk_files: set[str] = set()
    disk_dirs: set[str] = set()
    for p in ROOT.rglob("*"):
        rel = p.relative_to(ROOT).as_posix()
        require(not p.is_symlink(), f"Unexpected symlink in bundle root: {rel}")
        if p.is_dir():
            disk_dirs.add(rel)
        elif p.is_file():
            disk_files.add(rel)
        else:
            raise VerificationError(f"Unexpected non-regular filesystem entry: {rel}")

    unexpected_files = sorted(disk_files - EXPECTED_BUNDLE_FILES)
    missing_files = sorted(EXPECTED_BUNDLE_FILES - disk_files)
    require(not unexpected_files, f"Unexpected files on disk in bundle root: {unexpected_files}")
    require(not missing_files, f"Missing required bundle files on disk: {missing_files}")

    unexpected_dirs = sorted(disk_dirs - EXPECTED_BUNDLE_DIRS)
    missing_dirs = sorted(EXPECTED_BUNDLE_DIRS - disk_dirs)
    require(not unexpected_dirs, f"Unexpected directories on disk in bundle root: {unexpected_dirs}")
    require(not missing_dirs, f"Missing required bundle directories on disk: {missing_dirs}")

    sums_path = ROOT / "SHA256SUMS.txt"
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
        target = ROOT / rel
        require(target.is_file(), f"Missing sealed file listed in SHA256SUMS.txt: {rel}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest().lower()
        require(actual == expected.lower(), f"SHA256 mismatch on {rel}: got {actual}, expected {expected.lower()}")
        seen.add(rel)
    require(seen == EXPECTED_SEALED_FILES, f"SHA256SUMS.txt coverage mismatch: {sorted(seen)}")
    return len(seen)


def check_lean_static_hygiene() -> None:
    lean_src = (LEAN_DIR / "ThreeBodyCertified.lean").read_text(encoding="utf-8")
    escape_rx = re.compile(r"\bsorry\b|\badmit\b|native_decide|ofReduceBool|implemented_by|@\[extern|\baxiom\b|\bunsafe\b")
    m_esc = escape_rx.search(lean_src)
    require(
        m_esc is None,
        f"Forbidden Lean proof-escape token in ThreeBodyCertified.lean: {m_esc.group(0) if m_esc else ''}",
    )
    for full_nm in LEAN_TARGETS:
        short_nm = full_nm.split(".", 1)[1]
        require(
            re.search(rf"^theorem\s+{re.escape(short_nm)}\b", lean_src, re.M) is not None,
            f"Missing target Lean theorem declaration: {short_nm}",
        )


# =============================================================================
# STAGE 1: 35-ORBIT & 3-KAM ARB CERTIFICATE AUDIT + PROPOSITION 33 + ORDER-4
# =============================================================================
def audit_certificate_bundle(catalog_data: dict, cert_data: dict, engine) -> dict:
    ctx.prec = 256
    require(catalog_data.get("bundle_id") == "gcy-3body-orbits-v1", "Catalog bundle_id mismatch")
    require(cert_data.get("bundle_id") == "gcy-3body-orbits-v1", "Certificate bundle_id mismatch")
    require(cert_data.get("ast_assert_count") == 0, "Certificate ast_assert_count != 0")

    cat_orbits = catalog_data.get("orbits", [])
    cert_orbits = cert_data.get("orbits", [])
    require(len(cat_orbits) == 35, f"Expected 35 catalog orbits, got {len(cat_orbits)}")
    require(len(cert_orbits) == 35, f"Expected 35 certificate orbits, got {len(cert_orbits)}")

    cat_by_slug = {row["slug"]: row for row in cat_orbits}
    require(len(cat_by_slug) == 35, "Duplicate orbit slug in catalog")
    cert_by_slug = {row["slug"]: row for row in cert_orbits}

    for row in cat_orbits:
        require(
            row.get("name") != "certified (computer-assisted)",
            f"Catalog name field on {row['slug']} still holds placeholder 'certified (computer-assisted)'",
        )

    n_cert = 0
    n_in_pub = 0
    n_eq_cert = 0
    n_unequal_cert = 0
    n_stab_dec = 0
    n_stab_base_match = 0
    n_stab_conflict = 0
    n_stab_new = 0
    n_stab_undet = 0
    n_morse_cert = 0
    n_morse_match = 0
    n_morse_new = 0
    max_symp_mid = 0.0
    max_det_mid = 0.0
    max_kraw_theta = 0.0
    max_rump_res = 0.0
    max_wirt = 0.0
    max_H_drift_all = 0.0
    max_H_drift_384 = 0.0
    min_clearance_cert = float("inf")

    hristov_verdicts: dict[str, str] = {}
    fig8_power_verdicts: dict[str, str] = {}
    unequal_morse: dict[str, tuple[int, int, int]] = {}
    monodromy_order4_proved: dict[str, dict] = {}

    for row in cert_orbits:
        slug = row.get("slug")
        require(slug in cat_by_slug, f"Unknown orbit slug in certificate: {slug!r}")
        cat = cat_by_slug[slug]
        require(int(row["item_num"]) == int(cat["item_num"]), f"Item number mismatch on {slug}")
        require(row["m3"] == cat["m3"], f"Mass m3 mismatch on {slug}")
        require(row["name"] == cat["name"], f"Catalog/certificate name mismatch on {slug}")
        require(row["legacy_rerun"] == cat["legacy_rerun"], f"Legacy status mismatch on {slug}")

        if slug == "butterfly-IV":
            require(row.get("krawczyk_certified") is False, "butterfly-IV must remain honestly uncertified (unregularized)")
            require(
                isinstance(row.get("krawczyk_theta"), (int, float)) and row["krawczyk_theta"] > 1e15,
                f"butterfly-IV expected unregularized Krawczyk failure theta > 1e15, got {row.get('krawczyk_theta')}",
            )
            require(
                isinstance(row.get("collision_clearance_lower"), (int, float))
                and 2.0e-5 < row["collision_clearance_lower"] < 3.5e-5,
                f"butterfly-IV clearance out of expected range: {row.get('collision_clearance_lower')}",
            )
            require(row.get("morse") is None, "butterfly-IV Morse must be null when uncertified")
            continue

        require(row.get("krawczyk_certified") is True, f"Orbit {slug} expected krawczyk_certified=True")
        n_cert += 1
        theta = float(row["krawczyk_theta"])
        ratio = float(row["krawczyk_ratio"])
        require(math.isfinite(theta) and 0.0 <= theta < 1.0, f"Orbit {slug} failed Krawczyk theta < 1 gate: {theta}")
        require(math.isfinite(ratio) and 0.0 <= ratio < 1.0, f"Orbit {slug} failed Krawczyk ratio < 1 gate: {ratio}")
        max_kraw_theta = max(max_kraw_theta, theta)

        require(row.get("inside_published_box") is True, f"Orbit {slug} not inside published box")
        n_in_pub += 1
        if row["m3"] == "1":
            n_eq_cert += 1
        else:
            n_unequal_cert += 1

        require(row.get("collision_free") is True, f"Orbit {slug} failed collision_free gate")
        cl_lo = float(row["collision_clearance_lower"])
        require(math.isfinite(cl_lo) and cl_lo > 0.0, f"Orbit {slug} failed collision_clearance_lower > 0: {cl_lo}")
        min_clearance_cert = min(min_clearance_cert, cl_lo)

        h_drift = float(row["max_H_drift_upper"])
        require(math.isfinite(h_drift) and h_drift >= 0.0, f"Orbit {slug} invalid max_H_drift_upper")
        max_H_drift_all = max(max_H_drift_all, h_drift)
        if int(row["prec_bits"]) >= 384:
            max_H_drift_384 = max(max_H_drift_384, h_drift)

        # Exact 256-bit Arb cross-check of STRICT box containment (vx, vy, AND T), H, and Q = T^2 |H|^3
        m3_f = Fraction(cat["m3"])
        m3_a = arb(m3_f.numerator) / arb(m3_f.denominator)
        vx_cert = parse_arb_box_str(row["vx_certified"])
        vy_cert = parse_arb_box_str(row["vy_certified"])
        T_cert = parse_arb_box_str(row["T_certified"])
        H_cert = parse_arb_box_str(row["H_certified"])
        Q_cert = parse_arb_box_str(row["Q_certified"])

        vx_pub = engine.interval_to_arb(Fraction(cat["vx_box"][0]), Fraction(cat["vx_box"][1]))
        vy_pub = engine.interval_to_arb(Fraction(cat["vy_box"][0]), Fraction(cat["vy_box"][1]))
        T_pub = engine.interval_to_arb(Fraction(cat["T_box"][0]), Fraction(cat["T_box"][1]))
        require(vx_pub.contains(vx_cert), f"Orbit {slug} certified vx escapes published box")
        require(vy_pub.contains(vy_cert), f"Orbit {slug} certified vy escapes published box")
        require(T_pub.contains(T_cert), f"Orbit {slug} certified T escapes published box (strict containment required)")
        require(
            float(row["root_error_upper"]) * 2.0 < float(T_pub.rad()),
            f"Orbit {slug} certified root error exceeds published period box half-width",
        )

        H_calc = (arb(1) + arb(2) / m3_a) * (vx_cert * vx_cert + vy_cert * vy_cert) - (arb("0.5") + arb(2) * m3_a)
        require(bool(H_calc < arb(0)), f"Orbit {slug} energy not strictly negative")
        require(H_cert.overlaps(H_calc), f"Orbit {slug} H_certified inconsistent with exact formula")
        Q_calc = T_cert * T_cert * ((-H_calc) ** 3)
        require(Q_cert.overlaps(Q_calc), f"Orbit {slug} Q_certified inconsistent with T^2 |H|^3")

        # Monodromy & linear stability gates (verify BOTH stable AND unstable verdicts rigorously)
        stab = row.get("stability", {})
        require(stab.get("symplectic_contains_zero") is True, f"Orbit {slug} failed 0 in M^T Omega M - Omega")
        require(stab.get("det_contains_one") is True, f"Orbit {slug} failed 1 in det M(B)")
        sm = float(stab["symplectic_mid_residual_max"])
        dm = float(stab["det_mid_err_upper"])
        require(math.isfinite(sm) and sm < 1e-20, f"Orbit {slug} failed symplectic_mid_residual_max < 1e-20: {sm}")
        require(math.isfinite(dm) and dm < 1e-20, f"Orbit {slug} failed det_mid_err_upper < 1e-20: {dm}")
        max_symp_mid = max(max_symp_mid, sm)
        max_det_mid = max(max_det_mid, dm)

        verdict = stab.get("verdict")
        base_stab = cat["baseline_stability"]
        if verdict in ("stable", "unstable"):
            n_stab_dec += 1
            if base_stab in ("stable", "unstable"):
                if verdict == base_stab:
                    n_stab_base_match += 1
                else:
                    n_stab_conflict += 1
            elif base_stab == "NOT SHOWN":
                n_stab_new += 1
            if verdict == "stable":
                c1_iv = parse_arb_box_str(stab["c1"])
                c2_iv = parse_arb_box_str(stab["c2"])
                require(
                    bool(c1_iv > arb(-1)) and bool(c1_iv < arb(1))
                    and bool(c2_iv > arb(-1)) and bool(c2_iv < arb(1)),
                    f"Orbit {slug} claimed stable without strict (-1, 1) cosine intervals",
                )
                if slug in ("figure-eight", "moth-I", "masses-1-1-97-80"):
                    min_rel_lo, best_k = prove_order4_nonresonance_from_monodromy(c1_iv, c2_iv)
                    monodromy_order4_proved[slug] = {
                        "min_order4_lower": min_rel_lo,
                        "closest_k": best_k,
                        "c1_rad": float(c1_iv.rad()),
                        "c2_rad": float(c2_iv.rad()),
                    }
            else:
                # Explicit rigorous unstable check: Krein quadruplet (D_stab < 0) OR |c1| > 1 OR |c2| > 1
                D_iv = parse_arb_box_str(stab["D_stab"])
                if bool(D_iv < arb(0)):
                    pass
                else:
                    require(
                        stab.get("c1") is not None and stab.get("c2") is not None,
                        f"Orbit {slug} claimed unstable without D_stab < 0 or cosine intervals",
                    )
                    c1_iv = parse_arb_box_str(stab["c1"])
                    c2_iv = parse_arb_box_str(stab["c2"])
                    require(
                        bool(abs(c1_iv) > arb(1)) or bool(abs(c2_iv) > arb(1)),
                        f"Orbit {slug} claimed unstable without |c1| > 1 or |c2| > 1 outside [-1, 1]",
                    )
        else:
            require(
                verdict == "UNDETERMINED" and slug in ("yin-yang-II-3a", "yin-yang-II-3b"),
                f"Unexpected UNDETERMINED stability on {slug}: {verdict}",
            )
            n_stab_undet += 1
            c1_iv = parse_arb_box_str(stab["c1"])
            require(c1_iv.contains(arb(1)), f"yin-yang-II {slug} box should straddle 1.0")
            c1_mid = float(stab["c1_mid"])
            if slug == "yin-yang-II-3a":
                require(2.5e-9 < (1.0 - c1_mid) < 3.2e-9, f"Unexpected yin-yang-II-3a 1-c1_mid: {1.0 - c1_mid}")
            else:
                require(5.0e-9 < (1.0 - c1_mid) < 6.2e-9, f"Unexpected yin-yang-II-3b 1-c1_mid: {1.0 - c1_mid}")

        if slug in ("hristov-29", "hristov-67", "hristov-87"):
            hristov_verdicts[slug] = verdict
        if row["group"] == "figure_eight_powers":
            fig8_power_verdicts[slug] = verdict

        # Exact broken-geodesic Morse index gates
        morse = row.get("morse")
        require(isinstance(morse, dict), f"Orbit {slug} missing Morse certificate")
        m_plus = int(morse["plus"])
        m_minus = int(morse["minus"])
        m_tot = int(morse["total"])
        require(m_plus >= 0 and m_minus >= 0 and m_plus + m_minus == m_tot, f"Orbit {slug} Morse sum mismatch")
        pr = float(morse["plus_rump_residual"])
        mr = float(morse["minus_rump_residual"])
        wr = float(morse["max_wirtinger_ratio"])
        require(math.isfinite(pr) and 0.0 <= pr < 1.0, f"Orbit {slug} Rump + residual >= 1: {pr}")
        require(math.isfinite(mr) and 0.0 <= mr < 1.0, f"Orbit {slug} Rump - residual >= 1: {mr}")
        require(math.isfinite(wr) and 0.0 < wr < 1.0, f"Orbit {slug} Wirtinger ratio >= 1: {wr}")
        max_rump_res = max(max_rump_res, pr, mr)
        max_wirt = max(max_wirt, wr)
        n_morse_cert += 1
        base_m = cat["baseline_morse"]
        if base_m is not None:
            require(
                m_plus == int(base_m["plus"]) and m_minus == int(base_m["minus"]) and m_tot == int(base_m["total"]),
                f"Orbit {slug} Morse mismatch vs baseline: got {m_tot}={m_plus}+{m_minus}, base={base_m}",
            )
            n_morse_match += 1
        else:
            n_morse_new += 1

        if row["m3"] != "1":
            unequal_morse[slug] = (m_tot, m_plus, m_minus)

    # Exact global counts
    require(n_cert == 34 and n_in_pub == 34, f"Expected 34/35 certified orbits inside published boxes, got {n_cert}/{n_in_pub}")
    require(n_eq_cert == 31 and n_unequal_cert == 3, f"Expected 31 equal-mass + 3 unequal-mass, got {n_eq_cert} + {n_unequal_cert}")
    require(n_stab_dec == 32 and n_stab_base_match == 23 and n_stab_conflict == 0 and n_stab_new == 9 and n_stab_undet == 2,
            f"Stability summary mismatch: dec={n_stab_dec} match={n_stab_base_match} conf={n_stab_conflict} new={n_stab_new} undet={n_stab_undet}")
    require(hristov_verdicts == {"hristov-29": "stable", "hristov-67": "stable", "hristov-87": "stable"},
            f"Hristov #29/#67/#87 verdicts mismatch: {hristov_verdicts}")
    require(len(fig8_power_verdicts) == 6 and all(v == "unstable" for v in fig8_power_verdicts.values()),
            f"Figure-eight-powers stability mismatch: {fig8_power_verdicts}")
    require(n_morse_cert == 34 and n_morse_match == 15 and n_morse_new == 19,
            f"Morse summary mismatch: cert={n_morse_cert} match={n_morse_match} new={n_morse_new}")
    require(
        unequal_morse == {
            "masses-1-1-3-2": (10, 5, 5),
            "masses-1-1-31-16": (9, 4, 5),
            "masses-1-1-97-80": (10, 5, 5),
        },
        f"Unequal-mass Morse indices mismatch: {unequal_morse}",
    )

    # Verify rigorous monodromy-derived order-4 linear non-resonance (PROVED from 256/384-bit Arb monodromy boxes)
    require(set(monodromy_order4_proved.keys()) == {"figure-eight", "moth-I", "masses-1-1-97-80"},
            "Missing monodromy-derived order-4 non-resonance proofs")
    require(monodromy_order4_proved["figure-eight"]["min_order4_lower"] >= 0.052915,
            f"figure-eight monodromy order-4 bound too small: {monodromy_order4_proved['figure-eight']}")
    require(monodromy_order4_proved["moth-I"]["min_order4_lower"] >= 0.093224,
            f"moth-I monodromy order-4 bound too small: {monodromy_order4_proved['moth-I']}")
    require(monodromy_order4_proved["masses-1-1-97-80"]["min_order4_lower"] >= 0.093063,
            f"97/80 monodromy order-4 bound too small: {monodromy_order4_proved['masses-1-1-97-80']}")

    # Exact 256-bit Arb recomputation of Proposition 33 pairwise distinctness (lower bound >= 29 equal-mass)
    prop33 = engine.check_equal_mass_distinctness(cert_orbits)
    require(prop33["equal_mass_boxes_checked"] == 31, f"Prop 33 expected 31 equal-mass boxes, got {prop33['equal_mass_boxes_checked']}")
    require(prop33["total_pairs_checked"] == 465, f"Prop 33 expected 465 pairs, got {prop33['total_pairs_checked']}")
    require(prop33["distinct_orbits_certified"] == 29, f"Prop 33 expected >= 29 distinct equal-mass orbits, got {prop33['distinct_orbits_certified']}")
    ov_set = {tuple(sorted(p)) for p in prop33["overlapping_pairs"]}
    require(
        ov_set == {("yin-yang-I-2a", "yin-yang-I-2b"), ("yin-yang-II-3a", "yin-yang-II-3b")},
        f"Unexpected Prop 33 overlapping pairs: {ov_set}",
    )
    require(prop33["min_disjoint_Q_gap_lower"] > 0.04615, f"Prop 33 min Q gap too small: {prop33['min_disjoint_Q_gap_lower']}")

    # Audit all 3 Cartesian Darboux KAM entries (COMPUTED numerical cross-checks) + exact Kepler scaling + 4 diagnostic flags
    kam_list = cert_data.get("kam_verifications", [])
    require(len(kam_list) == 3, f"Expected 3 KAM verifications, got {len(kam_list)}")
    kam_by_slug = {k["slug"]: k for k in kam_list}
    require(set(kam_by_slug.keys()) == {"figure-eight", "moth-I", "masses-1-1-97-80"}, "Unexpected KAM slugs")

    two_pi = arb(2) * arb.pi()
    two_pi_sq = two_pi * two_pi
    kam_summary: dict[str, dict] = {}
    for slug in ("figure-eight", "moth-I", "masses-1-1-97-80"):
        kr = kam_by_slug[slug]
        nf = kr["normal_form"]
        require("kapela_simo_energy_scale_ratio" not in nf,
                f"Legacy undocumented key kapela_simo_energy_scale_ratio must be absent on {slug}")
        require(nf["relations_checked"] == 40, f"KAM {slug} relations_checked != 40")
        require(nf["n_structural_divisors"] == 8 and nf["n_nonstructural_divisors"] == 112, f"KAM {slug} divisor split mismatch")
        require(nf["structural_all_contain_zero"] is True, f"KAM {slug} structural divisors failed zero containment")
        require(nf["nonstructural_all_above_1e10"] is True, f"KAM {slug} non-structural divisors failed > 1e-10 gate")
        require(nf["det_D_sign"] == "negative", f"KAM {slug} det_D_sign != negative")
        det_lo = float(nf["det_D_ks_2pi_lo"])
        det_hi = float(nf["det_D_ks_2pi_hi"])
        require(math.isfinite(det_lo) and math.isfinite(det_hi) and det_lo <= det_hi < 0.0,
                f"KAM {slug} det_D_ks_2pi not strictly negative: [{det_lo}, {det_hi}]")

        # Explicitly inspect all 4 KAM rigor-diagnostic flags (transparently tracked as COMPUTED diagnostics)
        for fk in (
            "symplectic_contains_zero",
            "quadratic_removed_contains_zero",
            "det_D_imag_contains_zero",
            "twist_symmetry_d01_eq_d10",
        ):
            require(isinstance(nf.get(fk), bool), f"KAM {slug} missing boolean diagnostic flag {fk}")
        symp_res = float(nf["symplectic_residual_max"])
        quad_err = float(nf["quadratic_removed_max_err"])
        im_abs = float(nf["det_D_ks_2pi_imag_abs"])
        sym_err = float(nf["twist_symmetry_abs_err"])
        require(math.isfinite(symp_res) and symp_res < 1e-24, f"KAM {slug} symplectic_residual_max too large: {symp_res}")
        require(math.isfinite(quad_err) and quad_err < 1e-20, f"KAM {slug} quadratic_removed_max_err too large: {quad_err}")
        require(math.isfinite(im_abs) and im_abs < 1e-17, f"KAM {slug} det_D_ks_2pi_imag_abs too large: {im_abs}")
        require(math.isfinite(sym_err) and sym_err < 1e-70, f"KAM {slug} twist_symmetry_abs_err too large: {sym_err}")

        # Independent 256-bit Arb cross-check of det(D) / (2*pi)^2 from det_D_real_box and D_real_mid
        det_raw_iv = parse_arb_box_str(nf["det_D_real_box"])
        det_ks_calc = det_raw_iv / two_pi_sq
        require(bool(det_ks_calc < arb(0)), f"KAM {slug} Arb det_D/(2pi)^2 not strictly negative")
        require(
            abs(float(det_ks_calc.mid()) - det_lo) < 1e-6,
            f"KAM {slug} det_D_ks_2pi inconsistent with det_D_real_box/(2pi)^2",
        )
        D_mid = nf["D_real_mid"]
        det_from_D = (arb(str(D_mid[0][0])) * arb(str(D_mid[1][1])) - arb(str(D_mid[0][1])) * arb(str(D_mid[1][0]))) / two_pi_sq
        require(
            abs(float(det_from_D.mid()) - det_lo) < 1e-5,
            f"KAM {slug} det(D_real_mid)/(2pi)^2 inconsistent with det_D_ks_2pi",
        )

        # Verify exact Newtonian Kepler homogeneity scaling on figure-eight vs Kapela & Simo (2017, p. 14)
        ks_check = None
        if slug == "figure-eight":
            require(
                nf.get("kepler_scaling_target_H") == "-1.2929708570",
                f"figure-eight kepler_scaling_target_H mismatch: {nf.get('kepler_scaling_target_H')!r}",
            )
            H_sd = parse_arb_box_str(kr["H_energy"])
            scaled = engine.kepler_scale_twist_to_energy(nf, H_sd, "-1.2929708570", prec_bits=256)
            alpha_calc = scaled["kepler_energy_scale_alpha"]
            require(
                abs(alpha_calc - float(nf["kepler_energy_scale_alpha"])) < 1e-12,
                f"figure-eight kepler_energy_scale_alpha drift: {nf['kepler_energy_scale_alpha']} vs {alpha_calc}",
            )
            D_ks = scaled["D_ks_2pi_at_h_KS_mid"]
            require(-37.610 < D_ks[0][0] < -37.609, f"figure-eight scaled d11 outside KS 2017 [-37.610,-37.609]: {D_ks[0][0]}")
            require(3.510 < D_ks[0][1] < 3.511 and 3.510 < D_ks[1][0] < 3.511,
                    f"figure-eight scaled d12/d21 outside KS 2017 [3.510,3.511]: {D_ks[0][1]}, {D_ks[1][0]}")
            require(0.081 < D_ks[1][1] < 0.082, f"figure-eight scaled d22 outside KS 2017 [0.081,0.082]: {D_ks[1][1]}")
            det_hks = scaled["det_D_ks_2pi_at_h_KS_lo"]
            require(-15.373 < det_hks < -15.372, f"figure-eight scaled det_D outside KS 2017 [-15.373,-15.372]: {det_hks}")
            require(
                abs(det_hks - float(nf["det_D_ks_2pi_at_h_KS_lo"])) < 1e-9,
                f"figure-eight stored det_D_ks_2pi_at_h_KS_lo mismatch: {nf['det_D_ks_2pi_at_h_KS_lo']} vs {det_hks}",
            )
            ks_check = {
                "alpha": alpha_calc,
                "D_ks_mid": D_ks,
                "det_ks_h": det_hks,
            }

        kam_summary[slug] = {
            "det_ks_mid": float(det_ks_calc.mid()),
            "min_rel_jet": float(nf["min_relation_abs_lower"]),
            "min_rel_monodromy_proved": monodromy_order4_proved[slug]["min_order4_lower"],
            "closest_k": nf["closest_resonance_k"],
            "im_abs": im_abs,
            "sym_err": sym_err,
            "flags": {
                "symplectic_contains_zero": nf["symplectic_contains_zero"],
                "quadratic_removed_contains_zero": nf["quadratic_removed_contains_zero"],
                "det_D_imag_contains_zero": nf["det_D_imag_contains_zero"],
                "twist_symmetry_d01_eq_d10": nf["twist_symmetry_d01_eq_d10"],
            },
            "kepler_scaled": ks_check,
        }

    # Check clean-room Darboux values land strictly inside archival reference enclosures
    m1_det = kam_summary["moth-I"]["det_ks_mid"]
    require(-1230.08884821 < m1_det < -1230.08833806, f"moth-I det_D/(2pi)^2 outside reference enclosure: {m1_det}")
    m97_det = kam_summary["masses-1-1-97-80"]["det_ks_mid"]
    require(-232948.90023120 < m97_det < -232948.90022872, f"97/80 det_D/(2pi)^2 outside reference enclosure: {m97_det}")
    require(
        kam_summary["masses-1-1-97-80"]["min_rel_monodromy_proved"] >= 0.093063,
        f"97/80 monodromy order-4 non-resonance mismatch: {kam_summary['masses-1-1-97-80']}",
    )

    # Audit unified NC01-NC12 planted controls stored in certificate JSON
    stored_ctrls = cert_data.get("planted_negative_controls", [])
    require(len(stored_ctrls) == 12, f"Expected 12 stored planted controls, got {len(stored_ctrls)}")
    got_pairs = [(c.get("id"), c.get("name")) for c in stored_ctrls]
    require(
        got_pairs == EXPECTED_CONTROLS,
        f"Stored planted_negative_controls mismatch vs unified NC01-NC12 suite: {got_pairs}",
    )
    require(
        all(c.get("rejected_as_expected") is True for c in stored_ctrls),
        "One or more stored planted negative controls is not marked rejected_as_expected=True",
    )

    return {
        "n_cert": n_cert,
        "n_eq_cert": n_eq_cert,
        "n_unequal_cert": n_unequal_cert,
        "n_distinct_eq": prop33["distinct_orbits_certified"],
        "n_distinct_total": prop33["distinct_orbits_certified"] + n_unequal_cert,
        "min_Q_gap": prop33["min_disjoint_Q_gap_lower"],
        "n_stab_dec": n_stab_dec,
        "n_stab_base_match": n_stab_base_match,
        "n_stab_new": n_stab_new,
        "n_stab_undet": n_stab_undet,
        "n_morse_cert": n_morse_cert,
        "n_morse_match": n_morse_match,
        "n_morse_new": n_morse_new,
        "max_symp_mid": max_symp_mid,
        "max_det_mid": max_det_mid,
        "max_kraw_theta": max_kraw_theta,
        "max_rump_res": max_rump_res,
        "max_wirtinger": max_wirt,
        "max_H_drift_all": max_H_drift_all,
        "max_H_drift_384": max_H_drift_384,
        "min_clearance_cert": min_clearance_cert,
        "monodromy_order4_proved": monodromy_order4_proved,
        "kam": kam_summary,
    }


# =============================================================================
# STAGE 2: LIVE 256-BIT ARB KRAWCZYK, MONODROMY, & MORSE REPLAY
# =============================================================================
def run_live_arb_replays(specs_by_slug: dict, cert_by_slug: dict, engine) -> dict:
    """
    Live from-scratch 256-bit Arb replays directly from data/orbit_catalog_35.json:
      1. Fast single-shooting (M=1, order=32, tol=1e-36) rigorous 256-bit Arb Picard-Lindelof
         + Krawczyk contraction + monodromy symplecticity/stability + exact broken-geodesic
         Morse index replay on `figure-eight` (use `--orbit figure-eight` for the full M=4,
         order=36, tol=1e-44 certificate configuration).
      2. Live 256-bit Arb C^1 validated Taylor monodromy symplecticity/det/stability
         cross-checks on `masses-1-1-97-80`, `moth-I`, and `masses-1-1-3-2`.
    """
    ctx.prec = 256

    sp_f8 = specs_by_slug["figure-eight"]
    m3_1 = arb(1)
    vx_f8 = engine.frac_to_arb((sp_f8["vx_box"][0] + sp_f8["vx_box"][1]) / 2).mid()
    vy_f8 = engine.frac_to_arb((sp_f8["vy_box"][0] + sp_f8["vy_box"][1]) / 2).mid()
    tau_f8 = engine.frac_to_arb((sp_f8["tau_box"][0] + sp_f8["tau_box"][1]) / 2).mid()

    vx_hat, vy_hat, tau_hat, _, _, polish_res, _ = engine.polish_orbit_multiple_shooting(
        vx_f8, vy_f8, tau_f8, m3_1, prec_bits=256
    )
    require(polish_res < 1e-60, f"Live figure-eight polish residual too large: {polish_res}")

    res_pt = engine.validated_integrate_segment(
        engine.initial_state_from_v(vx_hat, vy_hat), tau_hat, m3_1, order=32, tol_float=1e-36, collect_morse_substeps=False
    )

    def eval_G_B(x_end):
        q1x, q1y, q2x, q2y, v1x, v1y, v2x, v2y = x_end
        G = [-(q1x + q2x), -(q1y + q2y), (v1x - v2x) * q1x + (v1y - v2y) * q1y]
        B = arb_mat(3, 8)
        B[0, 0] = arb(-1); B[0, 2] = arb(-1)
        B[1, 1] = arb(-1); B[1, 3] = arb(-1)
        B[2, 0] = v1x - v2x; B[2, 1] = v1y - v2y
        B[2, 4] = q1x; B[2, 5] = q1y; B[2, 6] = -q1x; B[2, 7] = -q1y
        return G, B

    def build_J(B, V, x_end):
        BV = B * V
        f_e, _ = engine.eval_field_and_min_dist(x_end, m3_1)
        require(f_e is not None, "Live figure-eight endpoint hit collision singularity")
        bf = B * arb_mat(8, 1, f_e)
        J = arb_mat(3, 3)
        for r in range(3):
            J[r, 0] = BV[r, 4] + BV[r, 6]
            J[r, 1] = BV[r, 5] + BV[r, 7]
            J[r, 2] = bf[r, 0]
        return J

    G_pt, B_pt = eval_G_B(res_pt["x_end"])
    J_pt = build_J(B_pt, res_pt["V_end"], res_pt["x_end"])
    C_inv = engine.arb_mat_mid(J_pt.inv())
    CG_inf = engine.arb_vec_inf_norm_upper([(C_inv * arb_mat(3, 1, G_pt))[i, 0] for i in range(3)])
    r_box = max(float(CG_inf) * 1e4, 1e-44)
    r_a = arb(r_box)

    vx_b = engine.arb_add_error(vx_hat, r_a)
    vy_b = engine.arb_add_error(vy_hat, r_a)
    tau_b = engine.arb_add_error(tau_hat, r_a)
    res_bx = engine.validated_integrate_segment(
        engine.initial_state_from_v(vx_b, vy_b), tau_b, m3_1, order=32, tol_float=1e-36, collect_morse_substeps=True
    )
    _, B_bx = eval_G_B(res_bx["x_end"])
    J_bx = build_J(B_bx, res_bx["V_end"], res_bx["x_end"])
    id3 = arb_mat(3, 3, [arb(1) if i == j else arb(0) for i in range(3) for j in range(3)])
    theta = float(engine.arb_mat_inf_norm_upper(id3 - C_inv * J_bx).upper())
    kraw_ratio = float(((CG_inf / r_a) + arb(theta)).upper())
    require(theta < 1.0 and kraw_ratio < 1.0, f"Live figure-eight Krawczyk failed: theta={theta}, ratio={kraw_ratio}")

    vx_pub = engine.interval_to_arb(sp_f8["vx_box"][0], sp_f8["vx_box"][1])
    vy_pub = engine.interval_to_arb(sp_f8["vy_box"][0], sp_f8["vy_box"][1])
    T_pub = engine.interval_to_arb(sp_f8["T_box"][0], sp_f8["T_box"][1])
    require(vx_pub.contains(vx_b) and vy_pub.contains(vy_b) and T_pub.contains(arb(2) * tau_b),
            "Live figure-eight certified box escapes published rational box")

    Omega_1, Omega_inv_1, R_1, T8_1, T8_inv_1 = engine.build_symplectic_matrices(m3_1)
    st_f8 = engine.analyze_monodromy_stability(res_bx["V_end"], Omega_1, Omega_inv_1, R_1)
    require(st_f8["verdict"] == "stable" and st_f8["symplectic_contains_zero"] and st_f8["det_contains_one"],
            f"Live figure-eight monodromy stability failed: {st_f8['verdict']}")

    morse_f8 = engine.compute_exact_morse_index(
        res_bx["morse_substeps"], T8_1, T8_inv_1, prec_bits=256
    )
    require(
        morse_f8["total"] == 2 and morse_f8["plus"] == 1 and morse_f8["minus"] == 1
        and morse_f8["plus_rump_residual"] < 1.0 and morse_f8["minus_rump_residual"] < 1.0,
        f"Live figure-eight Morse index mismatch: {morse_f8}",
    )

    mid_checks: dict[str, dict] = {}
    for slug in ("masses-1-1-97-80", "moth-I", "masses-1-1-3-2"):
        sp = specs_by_slug[slug]
        m3_a = engine.frac_to_arb(sp["m3"])
        vx0 = engine.frac_to_arb((sp["vx_box"][0] + sp["vx_box"][1]) / 2).mid()
        vy0 = engine.frac_to_arb((sp["vy_box"][0] + sp["vy_box"][1]) / 2).mid()
        tau0 = engine.frac_to_arb((sp["tau_box"][0] + sp["tau_box"][1]) / 2).mid()
        Omega, Omega_inv, R, _, _ = engine.build_symplectic_matrices(m3_a)
        _, A_mid, _, _, _ = engine.integrate_point_c1(
            engine.initial_state_from_v(vx0, vy0), tau0, m3_a, order=30, tol_float=1e-36, trace_nodes=False
        )
        M_mid = R * Omega_inv * A_mid.transpose() * Omega * R * A_mid
        symp_mid = float(engine.arb_mat_inf_norm_upper(M_mid.transpose() * Omega * M_mid - Omega))
        det_mid = float(abs(M_mid.det() - arb(1)).upper())
        st = engine.analyze_monodromy_stability(A_mid, Omega, Omega_inv, R)
        cert_st = cert_by_slug[slug]["stability"]
        require(symp_mid < 1e-30, f"Live {slug} midpoint symplecticity failed: {symp_mid}")
        require(det_mid < 1e-35, f"Live {slug} midpoint det=1 failed: {det_mid}")
        require(st["verdict"] == cert_st["verdict"], f"Live {slug} stability mismatch: {st['verdict']} != {cert_st['verdict']}")
        require(abs(st["c1_mid"] - cert_st["c1_mid"]) < 1e-12 and abs(st["c2_mid"] - cert_st["c2_mid"]) < 1e-12,
                f"Live {slug} reduced cosines drifted from certificate")
        mid_checks[slug] = {
            "verdict": st["verdict"],
            "c1_mid": st["c1_mid"],
            "c2_mid": st["c2_mid"],
            "symp_mid": symp_mid,
            "det_mid": det_mid,
        }

    return {
        "figure_eight": {
            "krawczyk_theta": theta,
            "krawczyk_ratio": kraw_ratio,
            "clearance_lower": float(res_bx["min_clearance"].lower()),
            "verdict": st_f8["verdict"],
            "morse": f"{morse_f8['total']}={morse_f8['plus']}+{morse_f8['minus']}",
            "rump_max": max(morse_f8["plus_rump_residual"], morse_f8["minus_rump_residual"]),
        },
        "midpoint_monodromy": mid_checks,
    }


# =============================================================================
# STAGE 3: HARDENED CERTIFICATE <-> LEAN <-> MANUSCRIPT.md <-> README.md PARITY
# =============================================================================
FORBIDDEN_PROSE_PATTERNS = [
    re.compile(r"\b35/35\s+(?:orbit\s+)?boxes?\s+certified", re.I),
    re.compile(r"butterfly-IV\s+is\s+(?:rigorously\s+)?certified", re.I),
    re.compile(r"yin-yang-II\s+stability\s+(?:is\s+)?(?:proved|certified)\s+at\s+384", re.I),
    re.compile(r"unconditional\s+KAM", re.I),
    re.compile(r"arnold\s+diffusion\s+(?:is\s+)?(?:ruled\s+out|proved|closed)", re.I),
    re.compile(r"Open\s+Question\s+2\s+closed", re.I),
    re.compile(r"\b1\.00453317", re.I),
    re.compile(r"\(1\.032,\s*1\.194\)", re.I),
    re.compile(r"2\.30\s*\\times\s*10\^\{-9\}|2\.30e-9", re.I),
    re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.I),
]


def extract_section(text: str, start_heading: str, end_heading: str | None) -> str:
    idx = text.find(start_heading)
    require(idx != -1, f"Missing required heading: {start_heading!r}")
    sub = text[idx:]
    if end_heading is not None:
        eidx = sub.find(end_heading, len(start_heading))
        require(eidx != -1, f"Missing terminating heading {end_heading!r} after {start_heading!r}")
        sub = sub[:eidx]
    return sub


def parse_all_markdown_tables(section_text: str) -> list[list[list[str]]]:
    tables: list[list[list[str]]] = []
    cur: list[str] = []
    for ln in section_text.splitlines():
        s = ln.strip()
        if s.startswith("|"):
            cur.append(s)
        else:
            if cur:
                tables.append(_parse_table_lines(cur))
                cur = []
    if cur:
        tables.append(_parse_table_lines(cur))
    return tables


def _parse_table_lines(table_lines: list[str]) -> list[list[str]]:
    require(len(table_lines) >= 3, "Incomplete Markdown table")
    sep_cells = [c.strip() for c in table_lines[1].strip("|").split("|")]
    require(all(re.fullmatch(r":?-{3,}:?", c) for c in sep_cells), f"Malformed separator: {table_lines[1]!r}")
    expected_cols = len(sep_cells)
    rows: list[list[str]] = []
    for ln in table_lines[2:]:
        cells = [c.strip() for c in ln.strip("|").split("|")]
        require(len(cells) == expected_cols, f"Column count mismatch in row {ln!r}")
        rows.append(cells)
    return rows


def verify_manuscript_and_readme_parity(
    cert_data: dict,
    audit_res: dict,
    ms_override: str | None = None,
    readme_override: str | None = None,
) -> None:
    ms_txt = MANUSCRIPT_PATH.read_text(encoding="utf-8") if ms_override is None else ms_override
    rm_txt = README_PATH.read_text(encoding="utf-8") if readme_override is None else readme_override
    lean_txt = (LEAN_DIR / "ThreeBodyCertified.lean").read_text(encoding="utf-8")
    check_txt = (LEAN_DIR / "CheckReplay.lean").read_text(encoding="utf-8")

    # 1. Exact title equality
    ms_title, _, ms_body = ms_txt.partition("\n")
    rm_title = rm_txt.splitlines()[0].strip()
    ms_title = ms_title.strip()
    require(ms_title.startswith("# ") and ms_title == rm_title, "Title mismatch between MANUSCRIPT.md and README.md")

    # 2. Forbidden overclaim / restricted word scan
    for doc_name, txt in (("MANUSCRIPT.md", ms_txt), ("README.md", rm_txt)):
        for rx in FORBIDDEN_PROSE_PATTERNS:
            m = rx.search(txt)
            if m is not None:
                raise VerificationError(f"Forbidden overclaim or restricted token in {doc_name}: {m.group(0)!r}")
        require(
            re.search(r"\b1\.0000000(?![0-9])", txt) is None,
            f"False 1.0000000 round-up token found in {doc_name}",
        )

    # 3. Verify all 40 Lean target theorem names across Lean source, CheckReplay.lean, and MANUSCRIPT.md
    for full_nm in LEAN_TARGETS:
        short_nm = full_nm.split(".", 1)[1]
        require(f"theorem {short_nm}" in lean_txt, f"Lean theorem missing from source: {short_nm}")
        require(full_nm in check_txt, f"Lean theorem missing from CheckReplay.lean: {full_nm}")
        require(short_nm in ms_body, f"Lean theorem missing from MANUSCRIPT.md Formal-to-Informal Bridge: {short_nm}")

    # 4. Exact required scope, bridge, integrity anchor, and honest-limit tokens
    required_both = [
        "34/35",
        "at least 29",
        "at least 32",
        "34/34",
        "32/34",
        "40/40",
        "29/29",
        "322",
        "70F07",
        "37J40",
        "65G20",
        "-232948.9002299600",
        "-1230.088593134349",
        "-15.372380",
        "butterfly-IV",
        "2.869",
        "yin-yang-II",
        "0.9999999972",
        "0.9999999944",
        "UNDETERMINED",
        "FAIL",
        "CONDITIONAL",
        "OPEN",
        "symplectic_contains_zero",
        "published archive SHA-256",
        "PROVED (paper + 256/384-bit Arb) + Lean-checked algebraic/symplectic/index core",
    ]
    for tok in required_both:
        require(tok in ms_body, f"Required parity token missing from MANUSCRIPT.md: {tok!r}")
        require(tok in rm_txt, f"Required parity token missing from README.md: {tok!r}")

    # 5. Parse complete 35-orbit Markdown table in MANUSCRIPT.md and verify every row against JSON
    sec_orbits = extract_section(ms_txt, "## 4. Complete 35-Orbit", "## 5.")
    orbit_tables = parse_all_markdown_tables(sec_orbits)
    require(len(orbit_tables) >= 1, "Missing 35-orbit table in Section 4")
    orbit_rows = orbit_tables[0]
    require(len(orbit_rows) == 35, f"Expected 35 rows in Section 4 table, got {len(orbit_rows)}")

    cert_orbits = cert_data["orbits"]
    for idx, (tbl_row, cert_row) in enumerate(zip(orbit_rows, cert_orbits), 1):
        slug = cert_row["slug"]
        require(len(tbl_row) == 12, f"Expected 12 cols in Section 4 row {idx}")
        require(int(tbl_row[0]) == int(cert_row["item_num"]), f"Table row {idx} item_num mismatch for {slug}")
        require(f"`{slug}`" == tbl_row[1], f"Table row {idx} slug mismatch: got {tbl_row[1]!r}, expected `{slug}`")
        require(f"`{cert_row['m3']}`" == tbl_row[2], f"Table row {idx} mass m3 mismatch on {slug}")
        require(str(cert_row["prec_bits"]) == tbl_row[3], f"Table row {idx} prec_bits mismatch on {slug}")
        if cert_row["krawczyk_certified"]:
            require(tbl_row[4].startswith("**PASS**"), f"Table row {idx} ({slug}) expected Krawczyk PASS")
            verdict = cert_row["stability"]["verdict"]
            require(verdict in tbl_row[8], f"Table row {idx} ({slug}) stability verdict {verdict!r} missing from {tbl_row[8]!r}")
            m = cert_row["morse"]
            m_tok = f"`{m['total']} = {m['plus']} + {m['minus']}`"
            require(m_tok in tbl_row[10], f"Table row {idx} ({slug}) Morse {m_tok!r} missing from {tbl_row[10]!r}")
        else:
            require(tbl_row[4].startswith("**FAIL**"), f"Table row {idx} ({slug}) expected Krawczyk FAIL")
            require("UNDETERMINED" in tbl_row[8], f"Table row {idx} ({slug}) expected UNDETERMINED stability")
            require("NOT CERTIFIED" in tbl_row[10], f"Table row {idx} ({slug}) expected NOT CERTIFIED Morse")

    # 6. Parse 3-orbit KAM table AND 3-orbit KAM diagnostic flags table in Section 5
    sec_kam = extract_section(ms_txt, "## 5.", "## 6.")
    kam_tables = parse_all_markdown_tables(sec_kam)
    require(len(kam_tables) >= 2, "Section 5 must include both the 3-orbit KAM table and the 4-flag KAM diagnostic table")
    kam_rows = kam_tables[0]
    require(len(kam_rows) == 3, f"Expected 3 rows in Section 5 KAM table, got {len(kam_rows)}")
    require("figure-eight" in kam_rows[0][0] and "-15.303079316589" in kam_rows[0][4] and "-15.372380" in kam_rows[0][4],
            "KAM row 0 mismatch")
    require("moth I" in kam_rows[1][0] and "-1230.088593134349" in kam_rows[1][4], "KAM row 1 mismatch")
    require("97/80" in kam_rows[2][0] and "-232948.9002299600" in kam_rows[2][4] and "0.0930635" in kam_rows[2][7],
            "KAM row 2 (97/80) mismatch")
    for kr_row in kam_rows:
        require("112/112" in kr_row[8], f"KAM row missing 112/112 divisor check: {kr_row[8]!r}")

    diag_rows = kam_tables[1]
    require(len(diag_rows) == 3, f"Expected 3 rows in Section 5 KAM diagnostic flags table, got {len(diag_rows)}")
    for drow, slug in zip(diag_rows, ("figure-eight", "moth-I", "masses-1-1-97-80")):
        flags = audit_res["kam"][slug]["flags"]
        require(slug in drow[0], f"KAM diagnostic row mismatch for {slug}: {drow[0]!r}")
        require(str(flags["symplectic_contains_zero"]) in drow[1], f"KAM diag symplectic flag mismatch on {slug}")
        require(str(flags["quadratic_removed_contains_zero"]) in drow[2], f"KAM diag quadratic flag mismatch on {slug}")
        require(str(flags["det_D_imag_contains_zero"]) in drow[3], f"KAM diag det_D_imag flag mismatch on {slug}")
        require(str(flags["twist_symmetry_d01_eq_d10"]) in drow[4], f"KAM diag twist_sym flag mismatch on {slug}")

    # 7. Verify bridge header and non-goals section exist
    sec_bridge = extract_section(ms_txt, "## 6.", "## 7.")
    require("Formal-to-Informal Bridge" in sec_bridge, "Missing Formal-to-Informal Bridge in Section 6")
    require("PROVED (paper + 256/384-bit Arb) + Lean-checked algebraic/symplectic/index core" in sec_bridge,
            "Missing exact bridge label in Section 6")

    # 8. Verify exact unified NC01-NC12 control ID/name parity in Section 7
    sec_ctrl = extract_section(ms_txt, "## 7.", "## 8.")
    for cid, cname in EXPECTED_CONTROLS:
        require(cid in sec_ctrl and cname in sec_ctrl,
                f"Unified control ({cid}, {cname}) missing from MANUSCRIPT.md Section 7")


# =============================================================================
# STAGE 4: 12 UNIFIED BUILT-IN LIVE 256-BIT ARB & VERIFIER NEGATIVE CONTROLS
# =============================================================================
def run_stage_4_planted_controls(
    specs_by_slug: dict,
    catalog_data: dict,
    cert_data: dict,
    audit_res: dict,
    engine,
) -> list[dict]:
    """
    Runs the unified NC01-NC12 suite via scripts/three_body_arb_engine.py, supplying
    real Stage 1 audit_certificate_bundle mutations for NC11 and NC12, and checks exact
    1-to-1 ID/name parity with data/three_body_arb_certificates.json.
    """
    def _audit_mutator(cid: str) -> bool:
        cert_mut = copy.deepcopy(cert_data)
        if cid == "NC11":
            cert_mut["orbits"][0]["krawczyk_theta"] = 1.05
        elif cid == "NC12":
            cert_mut["kam_verifications"][-1]["normal_form"]["det_D_ks_2pi_hi"] = 1.25
        else:
            raise VerificationError(f"Unknown mutation control id: {cid}")
        try:
            audit_certificate_bundle(catalog_data, cert_mut, engine)
        except VerificationError:
            return True
        return False

    controls = engine.run_planted_negative_controls(specs_by_slug, cert_audit_fn=_audit_mutator)
    require(len(controls) == 12, f"Expected 12 controls, ran {len(controls)}")
    got_pairs = [(c["id"], c["name"]) for c in controls]
    require(got_pairs == EXPECTED_CONTROLS, f"Live Stage 4 controls mismatch unified suite: {got_pairs}")
    for c in controls:
        require(c["rejected_as_expected"] is True, f"Planted control {c['id']} ({c['name']}) was not rejected")
    return controls


# =============================================================================
# STAGE 5: STANDALONE ZERO-MATHLIB LEAN 4.34.1 (B3+ & B4+ STANDARD)
# =============================================================================
def _build_lean_env(lean_bin: str, lean_path: Path) -> dict[str, str]:
    lean_exe = Path(lean_bin).resolve()
    lean_dir = str(lean_exe.parent)
    env = os.environ.copy()
    existing_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{existing_path}" if existing_path else lean_dir
    env["LEAN_PATH"] = str(lean_path)
    pref = subprocess.run(
        [str(lean_exe), "--print-prefix"],
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if pref.returncode == 0 and pref.stdout.strip():
        env["LEAN_SYSROOT"] = pref.stdout.strip()
    return env


def _is_exact_lean_4341(ver_line: str) -> bool:
    return ("Lean" in ver_line) and (LEAN_VERSION_EXACT_RX.search(ver_line) is not None)


def _validate_explicit_lean(path_str: str, source_label: str) -> tuple[str, str]:
    """Fail-closed validator for explicitly supplied --lean or LEAN_BIN (ZERO fallback)."""
    lean_abs: str | None = None
    p = Path(path_str)
    if p.is_file():
        lean_abs = str(p.resolve())
    elif not p.is_absolute() and os.sep not in path_str and "/" not in path_str:
        w = shutil.which(path_str)
        if w and Path(w).is_file():
            lean_abs = str(Path(w).resolve())
    if lean_abs is None:
        raise VerificationError(f"{source_label} binary not found (fail-closed, no fallback): {path_str!r}")
    cdir = str(Path(lean_abs).parent)
    env = os.environ.copy()
    env["PATH"] = f"{cdir}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else cdir
    try:
        proc = subprocess.run(
            [lean_abs, "--version"],
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
    except OSError as exc:
        raise VerificationError(f"{source_label} failed to execute ({lean_abs}): {exc}") from exc
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    ver = combined.splitlines()[0] if combined else ""
    if proc.returncode != 0 or not _is_exact_lean_4341(ver):
        raise VerificationError(
            f"{source_label} is not exact Lean {EXPECTED_LEAN_VERSION} "
            f"(rc={proc.returncode}, version={ver!r}, path={lean_abs})"
        )
    return lean_abs, ver


def locate_lean_4341(explicit: str | None) -> tuple[str, str]:
    # B4 fail-closed: when --lean or LEAN_BIN is explicitly provided, never fall back to ~/.elan or PATH
    if explicit is not None:
        res_exp = _validate_explicit_lean(explicit, "--lean")
        require(bool(res_exp[0]), "Fail-closed --lean validation returned empty path")
        return res_exp
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin is not None and env_bin != "":
        res_env = _validate_explicit_lean(env_bin, "LEAN_BIN")
        require(bool(res_env[0]), "Fail-closed LEAN_BIN validation returned empty path")
        return res_env

    candidates: list[Path] = []
    home = Path.home()
    for rel in (
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean.exe",
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean",
        ".elan/bin/lean.exe",
        ".elan/bin/lean",
    ):
        candidates.append(home / rel)
    w = shutil.which("lean")
    if w:
        candidates.append(Path(w))

    seen: set[str] = set()
    for cand in candidates:
        if not cand.is_file():
            continue
        cstr = str(cand.resolve())
        if cstr in seen:
            continue
        seen.add(cstr)
        cdir = str(Path(cstr).parent)
        env = os.environ.copy()
        env["PATH"] = f"{cdir}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else cdir
        try:
            proc = subprocess.run(
                [cstr, "--version"],
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
        except OSError:
            continue
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        ver = combined.splitlines()[0] if combined else ""
        if proc.returncode == 0 and _is_exact_lean_4341(ver):
            return cstr, ver
    raise VerificationError(
        f"Pinned Lean {EXPECTED_LEAN_VERSION} binary not found (pass --lean /path/to/lean or set LEAN_BIN)"
    )


def verify_lean_4341(explicit_lean: str | None) -> dict:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_sha256 = hashlib.sha256(Path(lean_bin).read_bytes()).hexdigest()
    print(f"  [Stage 5 Lean] LEAN_VERSION_OK ({ver_str} | binary={lean_bin} | sha256={lean_sha256})", flush=True)

    with tempfile.TemporaryDirectory(prefix="gcy_3body_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in ("ThreeBodyCertified.lean", "ThreeBodyCertified_planted_fail.lean", "CheckReplay.lean"):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = _build_lean_env(lean_bin, tmp)

        # 5A. Compile ThreeBodyCertified.lean with -DwarningAsError=true
        comp = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "ThreeBodyCertified.olean"),
                str(tmp / "ThreeBodyCertified.lean"),
            ],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
        require(
            (comp.stdout + comp.stderr).strip() == "",
            f"Lean compile emitted unexpected warnings/output: {comp.stdout}\n{comp.stderr}",
        )
        print("  [Stage 5 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings)", flush=True)

        # 5B. trustLevel=0 kernel replay + B3+ canonical target & helper SHA-256 pinning
        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "--emit-canonical", "ThreeBodyCertified", *LEAN_TARGETS],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Unexpected Classical.choice in replay output: {rep.stdout}")

        decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")

        empty_cnt = 0
        propext_only_cnt = 0
        propext_quot_cnt = 0
        seen_decls: set[str] = set()
        for dl in decl_lines:
            m = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*?)\] type_sha256=([0-9a-f]{64})", dl)
            require(m is not None, f"Malformed DECL_OK line: {dl}")
            decl_name, ax_str, type_hash = m.group(1), m.group(2), m.group(3)
            require(decl_name in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected target declaration: {decl_name}")
            require(
                type_hash == PINNED_LEAN_TARGET_TYPE_SHA256[decl_name],
                f"Pinned type hash mismatch on {decl_name}: got {type_hash}, expected {PINNED_LEAN_TARGET_TYPE_SHA256[decl_name]}",
            )
            seen_decls.add(decl_name)
            actual_axs = [] if ax_str == "" else [x.strip() for x in ax_str.split(",")]
            if decl_name in LEAN_TARGETS_EMPTY_AXIOMS:
                require(actual_axs == [], f"Expected exact axioms=[] on {decl_name}, got {actual_axs}")
                empty_cnt += 1
            elif decl_name in LEAN_TARGETS_PROPEXT_ONLY:
                require(actual_axs == ["propext"], f"Expected exact axioms=[propext] on {decl_name}, got {actual_axs}")
                propext_only_cnt += 1
            else:
                require(
                    actual_axs == ["Quot.sound", "propext"],
                    f"Expected exact axioms=[Quot.sound, propext] on {decl_name}, got {actual_axs}",
                )
                propext_quot_cnt += 1

        require(seen_decls == set(LEAN_TARGETS), f"Target set mismatch: {sorted(seen_decls)}")
        require(
            empty_cnt == 3 and propext_only_cnt == 3 and propext_quot_cnt == 34,
            f"Unexpected exact axiom breakdown: empty={empty_cnt} propext={propext_only_cnt} propextQuot={propext_quot_cnt}",
        )

        # Independently re-hash ALL 40 canonical target types AND ALL 29 local helper definitions in Python
        seen_canon_targets: set[str] = set()
        seen_canon_helpers: set[str] = set()
        for raw_ln in rep.stdout.splitlines():
            ln = raw_ln.strip()
            if ln.startswith("CANONICAL_TARGET "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected canonical target: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                require(
                    py_h == PINNED_LEAN_TARGET_TYPE_SHA256[nm],
                    f"Python canonical target SHA-256 mismatch on {nm}: got {py_h}",
                )
                seen_canon_targets.add(nm)
            elif ln.startswith("CANONICAL_HELPER "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_HELPER_DEF_SHA256, f"Unexpected canonical helper: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                require(
                    py_h == PINNED_LEAN_HELPER_DEF_SHA256[nm],
                    f"Python canonical helper SHA-256 mismatch on {nm}: got {py_h}",
                )
                seen_canon_helpers.add(nm)

        require(
            seen_canon_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256.keys()),
            f"Missing canonical target emissions: {sorted(set(PINNED_LEAN_TARGET_TYPE_SHA256) - seen_canon_targets)}",
        )
        require(
            seen_canon_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256.keys()),
            f"Missing canonical helper emissions: {sorted(set(PINNED_LEAN_HELPER_DEF_SHA256) - seen_canon_helpers)}",
        )

        replay_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK in CheckReplay output: {rep.stdout}")
        rl = replay_lines[0]
        expected_rl = (
            f"KERNEL_REPLAY_OK module=ThreeBodyCertified constants={EXPECTED_LEAN_CONSTANTS} "
            f"targets=40 pinnedTypes=40 pinnedHelpers=29 emptyAxioms=3 propextOnly=3 propextQuot=34 "
            f"classicalChoice=0 trustLevel=0"
        )
        require(rl == expected_rl, f"Unexpected KERNEL_REPLAY_OK summary -- got={rl!r} expected={expected_rl!r}")
        print(
            f"  [Stage 5 Lean] {rl} "
            f"(Python SHA-256 cross-check 40+29/69 OK)",
            flush=True,
        )

        # 5C. Verify 6/6 planted Lean negative controls are refuted by kernel `decide`
        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), "-DwarningAsError=true", str(tmp / "ThreeBodyCertified_planted_fail.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(plant_proc.returncode != 0, "Planted Lean negative controls unexpectedly compiled with exit 0")
        p_out = plant_proc.stdout + "\n" + plant_proc.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(refuted == 6, f"Expected 6/6 planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        for frag in (
            "0 + 10 * 5 < 10 * 5",
            ".trace < 2 * 1",
            "40 * (98 + 160) - 10280",
            "iabs (-421)",
            "1 < 0",
            "reversorR { q1x := -1, q1y := 0, q2x := 2",
        ):
            require(frag in p_out, f"Expected planted Lean refutation diagnostic missing: {frag!r}")
        print(f"  [Stage 5 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (6/6 refuted by kernel decide, exit={plant_proc.returncode})", flush=True)

        return {
            "version": ver_str,
            "binary": lean_bin,
            "sha256": lean_sha256,
            "constants": EXPECTED_LEAN_CONSTANTS,
            "targets": 40,
            "helpers": 29,
            "empty_axioms": empty_cnt,
            "propext_only": propext_only_cnt,
            "propext_quot": propext_quot_cnt,
            "planted_refuted": refuted,
        }


# =============================================================================
# CLI ENTRY POINT
# =============================================================================
def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert offline verifier for gcy-3body-orbits-v1 (GCY-2 Standard)."
    )
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation and replay stage")
    ap.add_argument("--skip-controls", action="store_true", help="Skip built-in planted Python/Arb negative controls")
    ap.add_argument("--lean", default=None, help="Explicit path to pinned Lean 4.34.1 binary (fails closed if invalid)")
    ap.add_argument("--orbit", default=None, help="Optional single orbit slug for full from-scratch Krawczyk+Morse replay")
    ap.add_argument("--recertify-all-orbits", action="store_true", help="Re-certify all 35 orbits from scratch (multi-hour CPU run)")
    ap.add_argument("--recertify-kam", action="store_true", help="Re-run all 3 Cartesian Darboux 3rd-order jet KAM checks from scratch (~28 min)")
    args = ap.parse_args()

    t_total = time.perf_counter()
    timings: dict[str, float] = {}

    try:
        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-3body-orbits-v1 ({mode})", flush=True)

        # Fail closed immediately on invalid explicit --lean or LEAN_BIN before expensive Arb stages
        if not args.skip_lean and (args.lean is not None or bool(os.environ.get("LEAN_BIN"))):
            locate_lean_4341(args.lean)

        # Stage 0: Integrity
        t0 = time.perf_counter()
        n_asserts = check_zero_asserts()
        n_sealed = check_manifest_and_sha256()
        check_lean_static_hygiene()
        timings["stage0_integrity_s"] = time.perf_counter() - t0
        print(
            f"  [Stage 0 Integrity] PASS ({timings['stage0_integrity_s']:.2f}s): AST_ASSERTS={n_asserts} | "
            f"exact {len(EXPECTED_BUNDLE_FILES)} files / {len(EXPECTED_BUNDLE_DIRS)} dirs | "
            f"SHA256_OK ({n_sealed}/{n_sealed} sealed) | Lean static 40/40 OK",
            flush=True,
        )

        engine = load_engine()
        catalog_data = load_strict_json(CATALOG_PATH)
        cert_data = load_strict_json(CERT_PATH)
        specs = engine.load_all_35_orbits(str(CATALOG_PATH))
        specs_by_slug = {sp["slug"]: sp for sp in specs}
        cert_by_slug = {row["slug"]: row for row in cert_data["orbits"]}

        # Stage 1: Full 35-orbit & 3-KAM certificate audit + Prop 33 + monodromy order-4 non-resonance
        t1 = time.perf_counter()
        audit_res = audit_certificate_bundle(catalog_data, cert_data, engine)
        timings["stage1_audit_s"] = time.perf_counter() - t1
        o4 = audit_res["monodromy_order4_proved"]
        f8_ks = audit_res["kam"]["figure-eight"]["kepler_scaled"]["det_ks_h"]
        print(
            f"  [Stage 1 Certificate & Prop 33 Audit] PASS ({timings['stage1_audit_s']:.2f}s): "
            f"Krawczyk={audit_res['n_cert']}/35 ({audit_res['n_eq_cert']} equal-mass + {audit_res['n_unequal_cert']} unequal-mass, strict vx/vy/T box containment) | "
            f"Distinct>={audit_res['n_distinct_eq']}+3={audit_res['n_distinct_total']} (min_Q_gap>{audit_res['min_Q_gap']:.5f}) | "
            f"Stability={audit_res['n_stab_dec']}/34 (0 conflicts, {audit_res['n_stab_new']} new, {audit_res['n_stab_undet']} undet) | "
            f"Morse={audit_res['n_morse_cert']}/34 ({audit_res['n_morse_match']} base + {audit_res['n_morse_new']} new) | "
            f"Monodromy Order-4 PROVED: f8>={o4['figure-eight']['min_order4_lower']:.6f}, mI>={o4['moth-I']['min_order4_lower']:.6f}, 97/80>={o4['masses-1-1-97-80']['min_order4_lower']:.6f} | "
            f"KAM COMPUTED 3/3 OK (f8 KS={f8_ks:.6f}, 97/80={audit_res['kam']['masses-1-1-97-80']['det_ks_mid']:.6f})",
            flush=True,
        )

        # Stage 2: Live 256-bit Arb replays
        t2 = time.perf_counter()
        live_res = run_live_arb_replays(specs_by_slug, cert_by_slug, engine)
        if args.orbit is not None:
            require(args.orbit in specs_by_slug, f"Unknown --orbit slug: {args.orbit!r}")
            sp_opt = specs_by_slug[args.orbit]
            prec_opt = int(cert_by_slug[args.orbit]["prec_bits"])
            r_opt = engine.certify_single_orbit(sp_opt, prec_bits=prec_opt, run_full_period_check=False, compute_morse=True)
            require(r_opt.get("krawczyk_certified") == cert_by_slug[args.orbit]["krawczyk_certified"],
                    f"Full --orbit replay status mismatch on {args.orbit}")
            print(f"    [Stage 2 --orbit {args.orbit}] PASS (prec={prec_opt}, kraw={r_opt['krawczyk_certified']})", flush=True)
        if args.recertify_all_orbits:
            for sp in specs:
                prec_i = int(cert_by_slug[sp["slug"]]["prec_bits"])
                r_i = engine.certify_single_orbit(sp, prec_bits=prec_i, run_full_period_check=False, compute_morse=True)
                require(r_i.get("krawczyk_certified") == cert_by_slug[sp["slug"]]["krawczyk_certified"],
                        f"Recertification status mismatch on {sp['slug']}")
        if args.recertify_kam:
            for kslug in ("figure-eight", "moth-I", "masses-1-1-97-80"):
                kr_live = engine.run_kam_verification(specs_by_slug[kslug], prec_bits=256, order=22)
                require(kr_live["normal_form"]["det_D_sign"] == "negative", f"KAM recertification failed on {kslug}")
        timings["stage2_live_arb_s"] = time.perf_counter() - t2
        f8_r = live_res["figure_eight"]
        m97_r = live_res["midpoint_monodromy"]["masses-1-1-97-80"]
        print(
            f"  [Stage 2 Live 256-Bit Arb Replay] PASS ({timings['stage2_live_arb_s']:.2f}s): "
            f"figure-eight live Krawczyk (M=1, ord=32) theta={f8_r['krawczyk_theta']:.2e}, Morse={f8_r['morse']}, stab={f8_r['verdict']} | "
            f"97/80 live C^1 monodromy stab={m97_r['verdict']} symp={m97_r['symp_mid']:.2e} | moth-I & 3/2 live C^1 OK",
            flush=True,
        )

        # Stage 3: Structured Parity
        t3 = time.perf_counter()
        verify_manuscript_and_readme_parity(cert_data, audit_res)
        timings["stage3_parity_s"] = time.perf_counter() - t3
        print(
            f"  [Stage 3 Parity] PASS ({timings['stage3_parity_s']:.2f}s): "
            f"Certificate <-> Live Arb <-> Lean (40/40) <-> Unified NC01-NC12 <-> MANUSCRIPT.md (35+3+3 tables) <-> README.md exact parity OK",
            flush=True,
        )

        # Stage 4: 12 Unified Built-in Planted Negative Controls
        t4 = time.perf_counter()
        n_ctrl = 0
        if not args.skip_controls:
            ctrls = run_stage_4_planted_controls(specs_by_slug, catalog_data, cert_data, audit_res, engine)
            n_ctrl = len(ctrls)
            timings["stage4_controls_s"] = time.perf_counter() - t4
            print(
                f"  [Stage 4 Planted Arb Controls] PASS ({timings['stage4_controls_s']:.2f}s): "
                f"{n_ctrl}/{n_ctrl} unified NC01-NC12 planted negative controls cleanly rejected",
                flush=True,
            )
        else:
            timings["stage4_controls_s"] = 0.0
            print("  [Stage 4 Planted Arb Controls] SKIPPED (--skip-controls)", flush=True)

        # Stage 5: Lean 4.34.1
        t5 = time.perf_counter()
        if args.skip_lean:
            timings["stage5_lean_s"] = 0.0
            elapsed = time.perf_counter() - t_total
            print(
                f"  [Timings] stage0={timings['stage0_integrity_s']:.2f}s | stage1={timings['stage1_audit_s']:.2f}s | "
                f"stage2={timings['stage2_live_arb_s']:.2f}s | stage3={timings['stage3_parity_s']:.2f}s | "
                f"stage4={timings['stage4_controls_s']:.2f}s | stage5=skipped | total={elapsed:.2f}s",
                flush=True,
            )
            print(
                f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; planted_python={n_ctrl} "
                f"elapsed={elapsed:.2f}s optimize_flag={int(not __debug__)})",
                flush=True,
            )
            return 0

        lean_res = verify_lean_4341(args.lean)
        timings["stage5_lean_s"] = time.perf_counter() - t5
        elapsed = time.perf_counter() - t_total
        print(
            f"  [Timings] stage0={timings['stage0_integrity_s']:.2f}s | stage1={timings['stage1_audit_s']:.2f}s | "
            f"stage2={timings['stage2_live_arb_s']:.2f}s | stage3={timings['stage3_parity_s']:.2f}s | "
            f"stage4={timings['stage4_controls_s']:.2f}s | stage5={timings['stage5_lean_s']:.2f}s | total={elapsed:.2f}s",
            flush=True,
        )
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (planted_python={n_ctrl} planted_lean={lean_res['planted_refuted']} "
            f"lean_pinned={lean_res['targets']}+{lean_res['helpers']} elapsed={elapsed:.2f}s optimize_flag={int(not __debug__)})",
            flush=True,
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
