#!/usr/bin/env python3
"""
Standalone Zero-Assert, Zero-Write Offline Verifier for gcy-dbn-v2 (GCY-2 Standard, RC3):
  Certified Conditional Upper Bound Lambda < 19/125 = 0.152
  Anchored Directly on Peer-Reviewed Platt-Trudgian (2021) Lambda <= 1/5 = 0.20.

Root Integrity Note:
  The published archive SHA-256 is the root cryptographic integrity anchor (since anyone
  modifying an extracted local copy can also edit this script). Once verified against
  the published archive digest, this verifier guards against bundle drift and replays
  every mathematical, 256-bit Arb, and Lean 4.34.1 check offline.

Stages executed under `python -I` and `python -O -I` (0 AST assert statements;
0 files created or modified inside the unpacked archive directory):
  Stage 1: Exact 11-file disk manifest (0 missing/extra files or stray directories),
           SHA256SUMS.txt verification, AST zero-assert self-audit, and pre-run
           directory byte-hash snapshot.
  Stage 2: Exact rational arithmetic (Platt-Trudgian clearance, natural index N0=691,008,
           bound ordering, improvement deltas, 4-anchor handoff contiguity).
  Stage 3: Clean-room 256-bit Arb finite-sum Half-Line Proposition H caps (277 intervals,
           conservative 10.50 weld, rho=1, g >= 13.4459 > 12, |u'| >= 2.2779e-5 > 0, and
           direct x_{N0+1} smooth-envelope E_v monotonicity check).
  Stage 4: Clean-room 256-bit Arb Stationary Separator verification on [0, 1/5] x [0, 1]
           (4 patches, E13/Eb/Ea recomputation, ALL 313/313 boxes > 1/2, exact area 1/5,
           0 box overlaps, ALL 4/4 live direct 691,008-term cross-checks < 1e-50, and
           planted real-zero control).
  Stage 5: Clean-room 256-bit Arb rebuild of ALL 4/4 anchors (exact a_n, 3-line Euler
           polydisc stability, exact P-rough mollifier, single-pass multi-point minimax
           weights, exact Fourier tables & symmetry, core/tail split, ALL 43,040 half-torus
           exact dyadic tilings with 0 holes & 0 overlaps, ALL 41/41 continuation leaves +
           infinite branch H=4,000,000), AND live 256-bit Arb verification of ALL
           43,040/43,040 half-torus leaves BY DEFAULT (with bit-exact cross-check on all
           4 global minimum leaves; optional --sample-leaves runs 400 strategic leaves
           with a distinct non-certifying banner).
  Stage 6: Certificate-to-Lean exact list parity (18/18 certified margins), headline
           values & counts parity in MANUSCRIPT.md and README.md, and unverified citation
           label guard across MANUSCRIPT.md, README.md, and certs/cert_19_125_256.json.
  Stage 7: 15/15 genuine planted Python/Arb negative controls rejected.
  Stage 8: Live Lean 4.34.1 verification (unless --skip-lean; supports --lean <path>
           with automatic PATH prepending for Lean.findSysroot and fail-closed path checks):
           exact semantic version check (== 4.34.1) printing Lean binary path + SHA-256,
           -DwarningAsError=true compile into system temp dir, CheckReplay.lean at
           trustLevel = 0 (49 constants, 23/23 targets, exact == axiom sets [8 empty,
           15 propext], 23/23 canonical kernel (levels, Expr) statement-type SHA-256 pins,
           AND 13 local non-theorem declarations [2 user definitions certifiedMargins18
           and checkPositiveGate, 1 helper listAll_sound._f, and 10 compiler-generated
           match_ helpers; 10 distinct canonical hashes, 33 distinct pinned SHA-256s total]),
           and 6/6 planted Lean controls individually refuted by Lean `decide` (verifying
           both rc != 0 and Lean's actual `decide` falsity diagnostic).
  Final:   Byte-identical directory snapshot check confirming 0 files written in bundle.
"""
from __future__ import annotations

import argparse
import ast
import bisect
import concurrent.futures
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path

import numpy as np
from flint import acb, arb, arb_mat, ctx

ctx.prec = 256
ctx.threads = 1

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
PLATT_TRUDGIAN_H = 3000175332800
EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "certs/cert_19_125_256.json",
    "certs/geom_19_125.json",
    "certs/separator_0_to_0p20_256.json",
    "lean/CheckReplay.lean",
    "lean/RiemannDBNV2.lean",
    "lean/RiemannDBNV2_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["certs", "lean", "scripts"])
LEAN_TARGETS = [
    "RiemannDBNV2.weighted_cs_two_term_identity",
    "RiemannDBNV2.weighted_cs_two_term_le",
    "RiemannDBNV2.gram_to_triangle_core",
    "RiemannDBNV2.spatial_recovery_cauchy_schwarz_core",
    "RiemannDBNV2.mollifier_lower_bound_core",
    "RiemannDBNV2.fourier_tail_truncation_core",
    "RiemannDBNV2.quad_diag_lower_interior_core",
    "RiemannDBNV2.quad_diag_lower_boundary_core",
    "RiemannDBNV2.multi_anchor_coverage_4",
    "RiemannDBNV2.lax_identity_half_bound_core",
    "RiemannDBNV2.forward_heat_outward_drift_core",
    "RiemannDBNV2.real_projection_monotone_core",
    "RiemannDBNV2.collision_exclusion_band_composition",
    "RiemannDBNV2.half_torus_symmetry_reduction",
    "RiemannDBNV2.bound_19_125_strict_ordering",
    "RiemannDBNV2.platt_trudgian_clearance_exact",
    "RiemannDBNV2.natural_index_691008_on_band_0_to_1_5",
    "RiemannDBNV2.v2_projection_gate_and_band_exact",
    "RiemannDBNV2.v2_anchor_handoffs_exact",
    "RiemannDBNV2.v2_improvement_deltas_exact",
    "RiemannDBNV2.certified_margins_18_count",
    "RiemannDBNV2.certified_margins_18_checked",
    "RiemannDBNV2.certified_margins_18_all_positive",
]
LEAN_TARGET_TYPE_SHA256 = {
    "RiemannDBNV2.weighted_cs_two_term_identity": "6c48796014fd3ddee3e9577d32db32f60e94fc7b6b0addab4f52c27521c766bc",
    "RiemannDBNV2.weighted_cs_two_term_le": "9044fb439f77d2b973ff0d40cfb4c3597a2ff732d7338c6627894908b469bcfa",
    "RiemannDBNV2.gram_to_triangle_core": "8c65d383ca612c3cb8f9474de2d6760ab50565f8d515c25381d721a76094340e",
    "RiemannDBNV2.spatial_recovery_cauchy_schwarz_core": "05db9644c2dc70bc35b377e165045ba285cfea0bf888750301a3e6cb5d1873db",
    "RiemannDBNV2.mollifier_lower_bound_core": "a3c1d9afb1a98f5af15d59f0b74cb0c2f4d4bc7cf30f1066da252bccaba25bd7",
    "RiemannDBNV2.fourier_tail_truncation_core": "a80ab19bbc9e7f9ffae17721d6d53c951d5741a016d756ae6a63efcebc1bc758",
    "RiemannDBNV2.quad_diag_lower_interior_core": "127286c04f5a9172f361a95d327b9a2f80833e1ab548f3e84641b2d31d0c9da0",
    "RiemannDBNV2.quad_diag_lower_boundary_core": "178d0896fe28342748d4654690b2a87839e8ff16fcaf6a1aa21f6075195eb0d1",
    "RiemannDBNV2.multi_anchor_coverage_4": "2d080a960721be767dd934606416e617ae66a81d1c1649ffadfd9cf8e1f2ddb5",
    "RiemannDBNV2.lax_identity_half_bound_core": "6b42e9029f4c0ba3336227648a3124a166e42400d34f838711e7e8d6bb09c1d1",
    "RiemannDBNV2.forward_heat_outward_drift_core": "e662238cd47ff55d4eee248542498aa4b4b5b5e1b834258c4ffd5f2ff5fa18b2",
    "RiemannDBNV2.real_projection_monotone_core": "e48bed1ff7452506b8f64e67e17bba3d46204466606197d7b8f5866bfdf5c616",
    "RiemannDBNV2.collision_exclusion_band_composition": "778ce81e76497c8c4fbad8c0bf4e29524ef2433fa4de22fe2e50542f5008b0cb",
    "RiemannDBNV2.half_torus_symmetry_reduction": "e816f7be009ecf416a6f5a01a5d78c1aeed0041bf17e6951f186c01766e13084",
    "RiemannDBNV2.bound_19_125_strict_ordering": "2ba3f35488aa75b14672280e547a5652f8e1b2fd7616be053f10199c21b2d4c5",
    "RiemannDBNV2.platt_trudgian_clearance_exact": "1b4144e25130a4445d055778338902e4ae7710b89e10e64601dd2a9306ec49a6",
    "RiemannDBNV2.natural_index_691008_on_band_0_to_1_5": "d5bbbbc779f684af9e1e584ceee4cf80e77387c486316835ae065ce1f6cd6fe1",
    "RiemannDBNV2.v2_projection_gate_and_band_exact": "7862a768f8165a3a232142672dda881463718e273879faddee98d5ac5f958411",
    "RiemannDBNV2.v2_anchor_handoffs_exact": "7aebbe6ce89d2bac2bde11defc46ccde70c0fdd177738871f4efa0a11ea8ad4f",
    "RiemannDBNV2.v2_improvement_deltas_exact": "0783d039328b246f8370c616e99874bbb586c32cedd5f132eb8cd1f9a315a3bd",
    "RiemannDBNV2.certified_margins_18_count": "2ff60436953263bfed5cda9bb59ce083a1823735f4189e2239f4243b63203a89",
    "RiemannDBNV2.certified_margins_18_checked": "f973ce3ab129fe42d4de371e362042cdef42036740d04e629814ea064199fe36",
    "RiemannDBNV2.certified_margins_18_all_positive": "e617d348d60817fc08d05b3a8b78ddabb9e7688fdd8a5e8e994e58d6382821cd",
}
LEAN_TARGET_AXIOMS = {
    "RiemannDBNV2.weighted_cs_two_term_identity": ["propext"],
    "RiemannDBNV2.weighted_cs_two_term_le": ["propext"],
    "RiemannDBNV2.gram_to_triangle_core": ["propext"],
    "RiemannDBNV2.spatial_recovery_cauchy_schwarz_core": ["propext"],
    "RiemannDBNV2.mollifier_lower_bound_core": ["propext"],
    "RiemannDBNV2.fourier_tail_truncation_core": ["propext"],
    "RiemannDBNV2.quad_diag_lower_interior_core": ["propext"],
    "RiemannDBNV2.quad_diag_lower_boundary_core": ["propext"],
    "RiemannDBNV2.multi_anchor_coverage_4": ["propext"],
    "RiemannDBNV2.lax_identity_half_bound_core": ["propext"],
    "RiemannDBNV2.forward_heat_outward_drift_core": ["propext"],
    "RiemannDBNV2.real_projection_monotone_core": ["propext"],
    "RiemannDBNV2.collision_exclusion_band_composition": ["propext"],
    "RiemannDBNV2.half_torus_symmetry_reduction": ["propext"],
    "RiemannDBNV2.bound_19_125_strict_ordering": [],
    "RiemannDBNV2.platt_trudgian_clearance_exact": [],
    "RiemannDBNV2.natural_index_691008_on_band_0_to_1_5": [],
    "RiemannDBNV2.v2_projection_gate_and_band_exact": [],
    "RiemannDBNV2.v2_anchor_handoffs_exact": [],
    "RiemannDBNV2.v2_improvement_deltas_exact": [],
    "RiemannDBNV2.certified_margins_18_count": [],
    "RiemannDBNV2.certified_margins_18_checked": [],
    "RiemannDBNV2.certified_margins_18_all_positive": ["propext"],
}
HELPER_DEF_SHA = {
    "RiemannDBNV2.certifiedMargins18": "36b7e3d9908d8a2c49b8a51e1b7028add0c6b26a9acda2772a5af0d5f545c302",
    "RiemannDBNV2.checkPositiveGate": "62739f4c4c3e947fedbcd085a2280183d83a8112ce5aff147d8ecbc0a655e57d",
    "RiemannDBNV2.collision_exclusion_band_composition.match_1_1": "a34ba01559aadc1448f61b634157f70131e9a5589bb0594ec545d5b7998c5814",
    "RiemannDBNV2.collision_exclusion_band_composition.match_1_3": "69d269ea0579d13a67f7a4bfa5749a962e7a12fc3b3178b86c42fde123c00644",
    "RiemannDBNV2.collision_exclusion_band_composition.match_1_5": "ee60b76fb982ec02976fcd9ef6871fcb1f9b280c20939959ae67670d9bc1329f",
    "RiemannDBNV2.half_torus_symmetry_reduction.match_1_1": "ee60b76fb982ec02976fcd9ef6871fcb1f9b280c20939959ae67670d9bc1329f",
    "RiemannDBNV2.listAll_sound._f": "870d36de07327fc7afe32de2d1baec6ff8f99bbba53067c356755d287d364846",
    "RiemannDBNV2.listAll_sound.match_1_1": "7855095f50feaf2ca33eb2b0245089ac4bfa8703e630b43ef208136608a98755",
    "RiemannDBNV2.listAll_sound.match_1_3": "f90c4aa3d0b21cb210dcf20fd2c62c8b6b7946b2c334922dcc5e2995ee5e5af9",
    "RiemannDBNV2.lt_of_mul_lt_mul_pos_left.match_1_1": "c96735918536ebfb2027dbb8feaf113818dd077313f084cfc229516d3e9e74f0",
    "RiemannDBNV2.lt_of_sq_lt_sq_nonneg.match_1_1": "c96735918536ebfb2027dbb8feaf113818dd077313f084cfc229516d3e9e74f0",
    "RiemannDBNV2.multi_anchor_coverage_4.match_1_1": "ee60b76fb982ec02976fcd9ef6871fcb1f9b280c20939959ae67670d9bc1329f",
    "RiemannDBNV2.sq_nonneg_int.match_1_1": "bac10b8656609de5fcdfae5bd8bd3c5b477a853ac85321623ff5a43cb0ff769a",
}

R_KEYS = [(r2, r3) for r2 in range(4) for r3 in range(4 - r2)]
L_KEYS = [(r0, r1) for r0 in range(4) for r1 in range(4 - r0)]
R_IDX = {k: i for i, k in enumerate(R_KEYS)}
L_IDX = {k: i for i, k in enumerate(L_KEYS)}


class VerificationError(RuntimeError):
    """Explicit failure raised whenever any verification invariant is violated."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def rat(q) -> arb:
    q = Q(q)
    return arb(q.numerator) / q.denominator


def hull(lo, hi) -> arb:
    return rat(lo).union(rat(hi))


def multi_indices(d: int, order: int) -> list:
    res = []
    for comb in combinations_with_replacement(range(d), order):
        a = [0] * d
        for j in comb:
            a[j] += 1
        res.append(tuple(a))
    return res


MI1 = multi_indices(4, 1)
MI2 = multi_indices(4, 2)
MI2_OFF = [a for a in MI2 if max(a) == 1]
MI3 = multi_indices(4, 3)
MI4 = multi_indices(4, 4)


def fact_prod(a: tuple) -> int:
    p = 1
    for x in a:
        p *= math.factorial(x)
    return p


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot_tree(root: Path) -> tuple[dict[str, tuple[int, str]], list[str]]:
    files: dict[str, tuple[int, str]] = {}
    dirs: list[str] = []
    for p in sorted(root.rglob("*")):
        rel = p.relative_to(root).as_posix()
        if p.is_dir():
            dirs.append(rel)
        elif p.is_file():
            data = p.read_bytes()
            files[rel] = (len(data), hashlib.sha256(data).hexdigest())
    return files, dirs


def check_zero_asserts(py_path: Path) -> int:
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    count = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(count == 0, f"AST assert audit failed: found {count} assert statements in {py_path.name}")
    return count


def stage1_manifest_and_hashes(root: Path) -> dict[str, str]:
    check_zero_asserts(Path(__file__).resolve())
    disk_files = sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file())
    disk_dirs = sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_dir())
    missing = sorted(set(EXPECTED_FILES) - set(disk_files))
    extra = sorted(set(disk_files) - set(EXPECTED_FILES))
    require(not missing and not extra, f"Manifest mismatch: missing={missing}, extra={extra}")
    require(disk_dirs == EXPECTED_DIRS, f"Unexpected directory tree: got {disk_dirs}, expected {EXPECTED_DIRS}")

    sums_path = root / "SHA256SUMS.txt"
    recorded: dict[str, str] = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(m is not None, f"Malformed SHA256SUMS.txt line: {line!r}")
        digest, rel = m.group(1), m.group(2)
        require(rel not in recorded, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        recorded[rel] = digest

    expected_hashed = sorted(f for f in EXPECTED_FILES if f != "SHA256SUMS.txt")
    require(sorted(recorded.keys()) == expected_hashed, "SHA256SUMS.txt file list mismatch")
    for rel, exp_hash in recorded.items():
        actual = sha256_file(root / rel)
        require(actual == exp_hash, f"SHA-256 mismatch on {rel}: expected {exp_hash}, got {actual}")
    return recorded


def validate_outward_bound_claim(claimed: Q, certified: Q) -> None:
    require(claimed >= certified, f"Inward-rounded bound claim {claimed} < certified {certified}")


def validate_mollifier_pairs(gamma_pairs: list, gamma_den: int, prodP: int) -> tuple[dict[int, Q], dict[int, arb]]:
    gamma_arb: dict[int, arb] = {}
    gamma_q: dict[int, Q] = {}
    for dv, gn in gamma_pairs:
        dv_i = int(dv)
        require(dv_i >= 1 and math.gcd(dv_i, prodP) == 1, f"Non-rough mollifier divisor {dv_i}")
        gamma_q[dv_i] = Q(int(gn), gamma_den)
        gamma_arb[dv_i] = rat(gamma_q[dv_i])
    require(gamma_q.get(1) == Q(1), "Mollifier gamma_1 != 1")
    return gamma_q, gamma_arb


def validate_cont_leaves(cont_leaves: list, start_N: int, anchor_idx: int) -> None:
    require(len(cont_leaves) > 0 and cont_leaves[0][0] == start_N, f"Anchor {anchor_idx}: cont start mismatch")
    for i in range(len(cont_leaves) - 1):
        require(cont_leaves[i][1] + 1 == cont_leaves[i + 1][0], f"Anchor {anchor_idx}: cont gap at {i}")


def validate_anchor_handoffs(ranges_and_N: list[tuple[int, int]]) -> None:
    for i in range(1, len(ranges_and_N)):
        prev_u = ranges_and_N[i - 1][1]
        cur_n = ranges_and_N[i][0]
        require(prev_u + 1 == cur_n, f"Inter-anchor handoff gap between anchor {i-1} and {i}: U={prev_u}, N={cur_n}")


def check_platt_trudgian_and_index(X0: int, N0: int, a_q: Q, b_q: Q) -> None:
    require(a_q > 0 and a_q < b_q and b_q <= Q(1, 5), f"Invalid band [{a_q}, {b_q}]")
    require(X0 + 68 == 2 * PLATT_TRUDGIAN_H and X0 < 2 * PLATT_TRUDGIAN_H, f"Platt-Trudgian height exceeded: X0={X0}")
    pi = arb.pi()
    q0 = arb(X0) / (4 * pi)
    require(bool(q0.sqrt() >= arb(N0)), f"Natural index lower binding failed for N0={N0}")
    require(bool((q0 + rat(b_q) / 16).sqrt() < arb(N0 + 1)), f"Natural index upper binding failed for N0={N0}")


def c_of_arb(x: arb) -> arb:
    pi = arb.pi()
    return ((1 + x * x).sqrt() / (4 * pi)).log() / 4 - 1 / (2 * (1 + x * x))


def smooth_numbers(n_max: int, primes: tuple[int, ...]) -> list[int]:
    out = [1]
    frontier = [1]
    seen = {1}
    while frontier:
        nxt = []
        for s in frontier:
            for p in primes:
                v = s * p
                if v <= n_max and v not in seen:
                    seen.add(v)
                    nxt.append(v)
        out.extend(nxt)
        frontier = nxt
    return sorted(out)


def exps_of(val: int, primes: tuple[int, ...]) -> tuple[int, ...]:
    out = []
    for p in primes:
        e = 0
        while val % p == 0:
            val //= p
            e += 1
        out.append(e)
    return tuple(out)


def certify_halfline_caps_256(a_q: Q, b_q: Q, X0: int, N0: int, mreq_q: Q, q_scale: Q = Q(1)) -> dict:
    ctx.prec = 256
    ctx.threads = 1
    require(a_q > 0 and a_q < b_q, f"Invalid half-line band [{a_q}, {b_q}]")
    pi = arb.pi()
    T = rat(a_q).union(rat(b_q))
    Y = arb(0).union(arb(1))
    xa = arb(X0)
    qX = xa / (4 * pi)
    LX = qX.log()
    g_lower = LX / 2 - 2 / (xa * xa) - rat(b_q) * (LX / 2 + 2) * (1 / xa + 6 / (xa * xa)) - rat(b_q) / (32 * qX)
    require(bool(g_lower > arb(13) and LX > arb(26)), f"Phase-speed floor failed: {g_lower}")

    def sum_n_neg_e(lnN: arb, e_lo: arb) -> arb:
        fin = 1 + lnN * arb(1).max(((1 - e_lo) * lnN).exp())
        if bool(e_lo > arb(1) + arb("1e-3")):
            return fin.min(1 + 1 / (e_lo - 1))
        return fin

    def sum_lnn_n_neg_e(lnN: arb, e_lo: arb) -> arb:
        fin = arb(2).log() * arb(2) ** (-e_lo) + lnN * (1 + lnN * arb(1).max(((1 - e_lo) * lnN).exp()))
        if bool(e_lo > arb(1) + arb("1e-3")):
            return fin.min(arb(2).log() * arb(2) ** (-e_lo) + 1 / ((e_lo - 1) ** 2))
        return fin

    eC0_v = qX ** (-arb(1) / 4) * (
        -rat(a_q) * LX * LX / 16
        + rat(Q(248, 100)) / (arb(N0) - rat(Q(1, 8)))
        + (3 * (LX * LX + pi * pi / 4).sqrt() + rat(Q(21, 2))) / (xa - 12)
    ).exp()
    w_v = (rat(b_q) ** 2 * LX * LX / 16 + rat(Q(313, 500))) / (xa - rat(Q(333, 50)))
    e_v_lo = arb((arb(1) / 2 + rat(a_q) * LX / 8 - rat(b_q) ** 2 / (64 * qX) - rat(b_q) * (1 + 8 / (xa * xa)) / (2 * xa * xa)).lower())
    S_v = sum_n_neg_e(arb(N0).log(), e_v_lo)
    # Direct smooth-envelope monotonicity check across the N0 -> N0 + 1 natural-index step:
    # For x >= x_{N0+1}, (1 + L/2 + b/(32 q))*(exp(w_v) - 1) is strictly decreasing (L > 26.89 > 3)
    # and its value at x_{N0+1} stays strictly below S_v * (exp(w_v(X0)) - 1).
    x_next = 4 * pi * (arb(N0 + 1) ** 2 - rat(b_q) / 16)
    q_next = x_next / (4 * pi)
    L_next = q_next.log()
    w_next = (rat(b_q) ** 2 * L_next * L_next / 16 + rat(Q(313, 500))) / (x_next - rat(Q(333, 50)))
    S_next = 1 + L_next / 2 + rat(b_q) / (32 * q_next)
    require(
        bool((S_next * (w_next.exp() - 1)).upper() < (S_v * (w_v.exp() - 1)).lower()),
        "E_v smooth-envelope monotonicity transition failed at x_{N0+1}",
    )
    E_v = arb((eC0_v + 2 * S_v * (w_v.exp() - 1)).upper())

    def pieces(Lb: arb):
        qp = Lb.lower().exp().union(Lb.upper().exp())
        xp = 4 * pi * qp
        Eabs = 3 / (xp * xp) + (7 * T * Lb / 4 + 3 * T) / xp
        Nlo = qp.sqrt() - rat(Q(101, 100))
        eta = rat(Q(102, 100)) / qp.sqrt()
        Phi1 = qp ** (-arb(1) / 4) * (
            -T * Lb * Lb / 16
            + rat(Q(31, 25)) * (arb(3) ** Y + arb(3) ** (-Y)) / (Nlo - rat(Q(1, 8)))
            + (3 * (Lb * Lb + pi * pi / 4).sqrt() + rat(Q(21, 2))) / (xp - 12)
            + Eabs / 2
        ).exp()
        w = (T * T * Lb * Lb / 16 + rat(Q(313, 500))) / (xp - rat(Q(333, 50)))
        kap = T * Y / (2 * (xp - 6))
        mult = 1 + (Y / 50).exp() * (1 + rat(Q(102, 100)) / qp.sqrt()) ** Y * (kap * (Lb / 2 + eta)).exp()
        e_lo = arb((arb(1) / 2 + T * Lb / 8 - T * T / (64 * qp) - T * (1 + 8 / (xp * xp)) / (2 * xp * xp)).lower())
        lnN_hi = arb((Lb / 2 + eta).upper())
        S_d = sum_n_neg_e(lnN_hi, e_lo)
        Phi2 = (Y * Lb / 4 + Eabs / 2).exp() * mult * S_d * (w.exp() - 1)
        Phi3 = mult * (
            -T * Lb * Lb / 16 - Lb / 4 + T * eta * eta / 4 + (1 + Y) * eta / 2
            + (Lb / 2 + eta) * T * (1 + 8 / (xp * xp)) / (2 * xp * xp) + Eabs / 2
        ).exp()
        Delta = rat(b_q) * (1 / xp + 6 / (xp * xp)) * sum_lnn_n_neg_e(lnN_hi, e_lo)
        return Phi1 + Phi2 + Phi3, Delta

    L0 = arb(((xa - 1) / (4 * pi)).log().lower())
    L_end = L0 + 60
    sup_R, sup_D = None, None
    lo = L0
    width = arb(1) / (10 ** 12)
    nint = 0
    while bool(lo < L_end):
        hi = lo + width
        r_v, d_v = pieces(lo.union(hi))
        nint += 1
        ru, du = r_v.upper(), d_v.upper()
        sup_R = ru if sup_R is None or bool(ru > sup_R) else sup_R
        sup_D = du if sup_D is None or bool(du > sup_D) else sup_D
        lo = hi
        width = (width * 2).min(arb(1) / 4)

    Ed = arb(sup_R.upper())
    p_up = arb((E_v / 2).upper())
    q_up = arb(((2 * Ed + sup_D) * rat(q_scale)).upper())
    mm = rat(mreq_q)
    require(bool(mm > p_up), f"Value error p >= m_req: {p_up} >= {mm}")
    deriv_fl = ((g_lower * (mm * mm - p_up * p_up).sqrt() - q_up) / 2).lower()
    require(bool(deriv_fl > 0), f"Real-projection derivative floor <= 0: {deriv_fl}")
    return {
        "intervals_checked": nint,
        "g_lower": g_lower.lower(),
        "E_v_upper": E_v,
        "p_upper": p_up,
        "E_d_upper": Ed,
        "Delta_upper": sup_D,
        "q_upper": q_up,
        "deriv_floor_lower": deriv_fl,
    }


def _alpha(v: acb) -> acb:
    return 1 / (2 * v) + 1 / (v - 1) + (v / (2 * arb.pi())).log() / 2


def _gamma_factor(s: acb, u: acb, t: arb) -> acb:
    logratio = ((s - 1) * (s / 2).log() - (u - 1) * (u / 2).log() - (s - u) * (1 + arb.pi().log())) / 2
    return (logratio + t * (_alpha(s) ** 2 - _alpha(u) ** 2) / 4).exp()


def _inflate_acb(v: acb, e: arb) -> acb:
    rad = arb(0, e.upper())
    return v + acb(rad, rad)


def _polymath_line_error_256(x_q: Q, ylo: arb, thi: arb, n: int) -> arb:
    pi = arb.pi()
    xa = rat(x_q)
    q = xa / (4 * pi)
    lm = q.log()
    ln = arb(n).log()
    require(bool(q.sqrt() >= n and (q + thi / 16).sqrt() < n + 1), "Separator natural index binding violated")
    delta = thi * (1 + 8 / (xa * xa)) / (2 * xa * xa)
    a = (1 + ylo) / 2 - delta
    S = 1 + (((1 - a) * ln).exp() - 1) / (1 - a)
    kp = (thi * ln / (2 * (xa - 6))).exp()
    mult = 1 + rat(Q(1, 50)).exp() * kp
    w = (thi * thi * lm * lm / 16 + rat(Q(313, 500))) / (xa - rat(Q(333, 50)))
    eab = mult * S * (w.exp() - 1)
    ec = (
        -(1 + ylo) * lm / 4
        + rat(Q(62, 15)) / (n - rat(Q(1, 8)))
        + (3 * (lm * lm + pi * pi / 4).sqrt() + rat(Q(21, 2))) / (xa - 12)
    ).exp()
    return arb((eab + ec).upper())


def _direct_ft_256(x_q: Q, y_q: Q, t_q: Q, n: int) -> acb:
    z = acb(rat(x_q), rat(y_q))
    t = rat(t_q)
    s = (1 + acb(0, 1) * z) / 2
    u = 1 - s
    a_exp = s + t * _alpha(s) / 2
    b_exp = u + t * _alpha(u) / 2
    ga = _gamma_factor(s, u, t)
    sa, sb = acb(0), acb(0)
    t_4 = t / 4
    for j in range(1, n + 1):
        ell = arb(j).log()
        h = t_4 * ell * ell
        sa += (h - a_exp * ell).exp()
        sb += (h - b_exp * ell).exp()
    return sb + ga * sa


def _verify_separator_patch_worker(args: tuple) -> dict:
    ctx.prec = 256
    ctx.threads = 1
    x_int, n_int, margin_str, patch = args
    x_q = Q(x_int)
    ta, tb = Q(patch["t_range"][0]), Q(patch["t_range"][1])
    ya, yb = Q(patch["y_range"][0]), Q(patch["y_range"][1])
    t0, ht = (ta + tb) / 2, (tb - ta) / 2
    yc, hy = (ya + yb) / 2, (yb - ya) / 2
    J, K = int(patch["J"]), int(patch["K"])
    xa, ya_a = rat(x_q), rat(yc)
    zc = acb(xa, ya_a)
    sc = (1 + acb(0, 1) * zc) / 2
    uc = 1 - sc
    as0, au0 = _alpha(sc), _alpha(uc)

    sabs_b = arb(patch["sabs_b"])
    sabs_a = arb(patch["sabs_a"])
    lmax = arb(n_int).log()

    def max_p(a0: acb) -> arb:
        P = arb(0)
        for i in range(256):
            lb = (lmax * i / 256).union(lmax * (i + 1) / 256)
            vP = abs(lb * (lb / 4 - a0 / 2)).upper()
            P = vP if i == 0 else P.union(vP)
        return arb(P.upper())

    Pb, Pa = max_p(au0), max_p(as0)
    rAb, rAa = rat(ht) * Pb, rat(ht) * Pa
    rB = arb((rat(hy) * lmax / 2).upper())
    RT = lambda r, deg: r ** (deg + 1) * r.exp() / math.factorial(deg + 1)
    dyb = hull(-hy, hy)
    da_b = abs(_alpha(uc + dyb / 2) - au0).upper()
    da_a = abs(_alpha(sc - dyb / 2) - as0).upper()
    eps_b = lmax * rat(tb) * arb(da_b) / 2
    eps_a = lmax * rat(tb) * arb(da_a) / 2
    Eb = arb((sabs_b * (RT(rAb, J) * rB.exp() + rAb.exp() * RT(rB, K) + (rAb + rB).exp() * eps_b * eps_b.exp())).upper())
    Ea = arb((sabs_a * (RT(rAa, J) * rB.exp() + rAa.exp() * RT(rB, K) + (rAa + rB).exp() * eps_a * eps_a.exp())).upper())
    E13 = _polymath_line_error_256(x_q, rat(ya), rat(tb), n_int)

    B = [[acb(arb(c[0]), arb(c[1])) for c in row] for row in patch["B"]]
    A = [[acb(arb(c[0]), arb(c[1])) for c in row] for row in patch["A"]]

    def horner2(C, dt, dy):
        out = acb(0)
        for j in range(J, -1, -1):
            row = acb(0)
            for k in range(K, -1, -1):
                row = row * dy + C[j][k]
            out = out * dt + row
        return out

    # Live direct 691,008-term 256-bit Arb cross-check at patch center
    d_val = _direct_ft_256(x_q, yc, t0, n_int)
    sc0 = (1 - rat(yc) + acb(0, 1) * xa) / 2
    m_raw = horner2(B, arb(0), arb(0)) + _gamma_factor(sc0, 1 - sc0, rat(t0)) * horner2(A, arb(0), arb(0))
    diff = abs(m_raw - d_val).upper()
    require(bool(diff < arb("1e-50")), f"Separator patch {patch['label']} live direct check diff >= 1e-50: {diff}")

    # Exact tiling (area == target and 0 interior overlaps) + live 256-bit Arb eval of EVERY box
    boxes = patch["boxes"]
    parsed = [(Q(b[0]), Q(b[1]), Q(b[2]), Q(b[3])) for b in boxes]
    area = Q(0)
    marg_arb = rat(Q(margin_str))
    min_fl = None
    for idx_i, (tl, tu, yl, yu) in enumerate(parsed):
        require(ta <= tl < tu <= tb and ya <= yl < yu <= yb, f"Out-of-bounds separator box in {patch['label']}")
        area += (tu - tl) * (yu - yl)
        for tl2, tu2, yl2, yu2 in parsed[idx_i + 1:]:
            if max(tl, tl2) < min(tu, tu2) and max(yl, yl2) < min(yu, yu2):
                raise VerificationError(f"Overlapping separator boxes in {patch['label']}")
        tbox, ybox = hull(tl, tu), hull(yl, yu)
        Pb_v = horner2(B, tbox - rat(t0), ybox - rat(yc))
        Pa_v = horner2(A, tbox - rat(t0), ybox - rat(yc))
        s = (1 - ybox + acb(0, 1) * xa) / 2
        ga = _gamma_factor(s, 1 - s, tbox)
        err = E13 + Eb + ga.abs_upper() * Ea
        v = _inflate_acb(Pb_v + ga * Pa_v, arb(err.upper()))
        require((not v.contains(0)) and bool(v.abs_lower() > marg_arb), f"Separator box failed > {margin_str} in {patch['label']}")
        fl = v.abs_lower()
        if min_fl is None or bool(fl < min_fl):
            min_fl = fl

    require(area == (tb - ta) * (yb - ya), f"Separator area mismatch in {patch['label']}: {area}")
    return {
        "label": patch["label"],
        "boxes": len(parsed),
        "area": str(area),
        "min_floor_lower": min_fl.str(16),
        "live_diff_upper": diff.str(10),
    }


def _verify_real_zero_control(x_int: int, n_int: int, ctrl: dict) -> int:
    ctx.prec = 256
    ctx.threads = 1
    x_q = Q(x_int) + Q(ctrl["x_offset"])
    ta, tb = Q(ctrl["t_range"][0]), Q(ctrl["t_range"][1])
    ya, yb = Q(ctrl["y_range"][0]), Q(ctrl["y_range"][1])
    t0, yc = (ta + tb) / 2, (ya + yb) / 2
    J, K = int(ctrl["J"]), int(ctrl["K"])
    xa = rat(x_q)
    Eb, Ea, E13 = arb(ctrl["Eb"]), arb(ctrl["Ea"]), arb(ctrl["E13"])
    B = [[acb(arb(c[0]), arb(c[1])) for c in row] for row in ctrl["B"]]
    A = [[acb(arb(c[0]), arb(c[1])) for c in row] for row in ctrl["A"]]

    def horner2(C, dt, dy):
        out = acb(0)
        for j in range(J, -1, -1):
            row = acb(0)
            for k in range(K, -1, -1):
                row = row * dy + C[j][k]
            out = out * dt + row
        return out

    stack = [(ta, tb, ya, yb, 0)]
    unres = 0
    evals = 0
    while stack:
        tl, tu, yl, yu, dep = stack.pop()
        evals += 1
        tbox, ybox = hull(tl, tu), hull(yl, yu)
        Pb_v = horner2(B, tbox - rat(t0), ybox - rat(yc))
        Pa_v = horner2(A, tbox - rat(t0), ybox - rat(yc))
        s = (1 - ybox + acb(0, 1) * xa) / 2
        ga = _gamma_factor(s, 1 - s, tbox)
        v = _inflate_acb(Pb_v + ga * Pa_v, arb((E13 + Eb + ga.abs_upper() * Ea).upper()))
        if not v.contains(0):
            continue
        if dep >= 10 or evals >= 5000:
            unres += 1
            continue
        if (tu - tl) * 50 >= (yu - yl) * 7:
            tm = (tl + tu) / 2
            stack.append((tl, tm, yl, yu, dep + 1))
            stack.append((tm, tu, yl, yu, dep + 1))
        else:
            ym = (yl + yu) / 2
            stack.append((tl, tu, yl, ym, dep + 1))
            stack.append((tl, tu, ym, yu, dep + 1))
    return unres


def check_exact_dyadic_tiling(leaves: list) -> dict:
    max_d = [0, 0, 0, 0]
    vol = Q(0)
    for deps, ms, *_ in leaves:
        require(len(deps) == 4 and len(ms) == 4, "Malformed leaf geometry")
        d_sum = 0
        for j in range(4):
            require(0 <= deps[j] <= 12 and 0 <= ms[j] < (1 << deps[j]), f"Bad leaf depth/index: {deps}, {ms}")
            if deps[j] > max_d[j]:
                max_d[j] = deps[j]
            d_sum += deps[j]
        vol += Q(1, 1 << d_sum)
    require(vol == Q(1), f"Exact dyadic volume sum != 1: got {vol}")
    grid_shape = tuple(1 << d for d in max_d)
    occ = np.zeros(grid_shape, dtype=np.uint8)
    for deps, ms, *_ in leaves:
        slices = tuple(slice(ms[j] << (max_d[j] - deps[j]), (ms[j] + 1) << (max_d[j] - deps[j])) for j in range(4))
        occ[slices] += 1
    holes = int(np.sum(occ == 0))
    overlaps = int(np.sum(occ > 1))
    require(holes == 0 and overlaps == 0, f"Tiling defect: holes={holes}, overlaps={overlaps}")
    return {"exact_volume_sum": "1", "max_depths": max_d, "refinement_cells": math.prod(grid_shape), "holes": 0, "overlaps": 0}


def _build_anchor_256_singlepass(task: tuple) -> dict:
    """Single-pass 256-bit Arb rebuild of ONE anchor (A_g * Phi_all multi-column GEMM)."""
    ctx.prec = 256
    ctx.threads = 1
    anchor_idx, meta, anc = task
    t0 = time.time()

    X0 = int(meta["X"])
    a_q = Q(meta["a_num"], meta["a_den"])
    b_q = Q(meta["b_num"], meta["b_den"])
    mreq_q = Q(meta["mreq_num"], meta["mreq_den"])
    smooth = tuple(meta["smooth"])
    N_k = int(anc["N"])
    pi = arb.pi()
    a, b, mreq = rat(a_q), rat(b_q), rat(mreq_q)
    X_k = arb(X0) if anchor_idx == 0 else 4 * pi * (arb(N_k) * N_k - b / 16)
    c0_k = c_of_arb(X_k)
    sig = arb(1) / 2 + a * c0_k

    # 1. Exact 256-bit Arb coefficients a_n(X_k, a)
    an = [None] * (N_k + 1)
    a_4 = a / 4
    for n in range(1, N_k + 1):
        ln = arb(n).log()
        an[n] = (a_4 * ln * ln - sig * ln).exp()

    S = smooth_numbers(N_k, smooth)
    ns = len(S)
    exps_S = [exps_of(s, smooth) for s in S]

    # 2. 3-line Euler-product polydisc stability
    for p in smooth:
        require(bool(an[p] > 0 and an[p] < 1), f"Anchor {anchor_idx}: a_{p} outside (0,1)")
    poly = {s: an[s] for s in S}
    for p in smooth:
        ap = an[p]
        nxt = {}
        for sv, val in poly.items():
            nxt[sv] = nxt.get(sv, arb(0)) + val
            nxt[sv * p] = nxt.get(sv * p, arb(0)) - ap * val
        poly = nxt
    require(bool(poly[1].contains(1)), f"Anchor {anchor_idx}: Euler c1 != 1")
    euler_l1 = sum((abs(val) for sv, val in poly.items() if sv > 1), arb(0))
    require(bool(euler_l1.upper() < 1), f"Anchor {anchor_idx}: Euler L1 >= 1: {euler_l1}")

    # 3. Rough fibers & exact rational P-rough mollifier
    prodP = math.prod(smooth)
    rough = [r for r in range(1, N_k + 1) if math.gcd(r, prodP) == 1]
    nr = len(rough)
    m_r = [bisect.bisect_right(S, N_k // r) for r in rough]
    groups: dict[int, list[int]] = {}
    for i in range(1, nr):
        groups.setdefault(m_r[i], []).append(i)

    gamma_den = int(anc["gamma_den"])
    gamma_q, gamma_arb = validate_mollifier_pairs(anc["gamma_pairs"], gamma_den, prodP)
    Mmax_0 = sum((abs(gv) for gv in gamma_arb.values()), arb(0))

    modified_flag = [False] * nr
    div_list: dict[int, list[tuple[int, arb, int]]] = {}
    rho = [arb(0)] * nr
    r_idx_map = {r: i for i, r in enumerate(rough)}
    for dv, ga in gamma_arb.items():
        if dv == 1 or bool(ga == 0):
            continue
        cut = bisect.bisect_right(rough, N_k // dv)
        for rp_i in range(cut):
            t_i = r_idx_map[rough[rp_i] * dv]
            modified_flag[t_i] = True
            div_list.setdefault(t_i, []).append((dv, ga, rp_i))
        aga = abs(ga)
        for rp_i in range(cut, nr):
            rho[rp_i] += aga
    sp_idxs = [i for i in range(nr) if bool(rho[i] > 0)]
    u_idxs = [i for i in range(1, nr) if not modified_flag[i]]

    # 4. Single-pass multi-point minimax profile weights (A_g built ONCE per group!)
    prof_dims = anc["prof_dims"]
    prof_gpos = anc["prof_gpos"]
    prof_lam_ints = [int(x) for x in anc["prof_lam_ints"]]
    lam_sum = sum(prof_lam_ints)
    lams_arb = [arb(x) / lam_sum for x in prof_lam_ints]
    n_prof = len(prof_gpos)
    delta_q = Q(int(anc["delta_num"]), int(anc["delta_den"]))
    vsc_q = Q(int(anc["vsc_num"]), int(anc["vsc_den"]))
    delta, vsc = rat(delta_q), rat(vsc_q)

    kmax_p = [int(math.floor(math.log(N_k) / math.log(p))) for p in smooth]
    all_ph_re = []
    all_ph_im = []
    for gp in prof_gpos:
        th = [2 * pi * int(gp[j]) / int(prof_dims[j]) for j in range(4)]
        pow_re, pow_im = [], []
        for j in range(4):
            pr_j, pi_j = [arb(1)], [arb(0)]
            for k in range(1, kmax_p[j] + 1):
                sk, ck = (th[j] * k).sin_cos()
                pr_j.append(ck)
                pi_j.append(sk)
            pow_re.append(pr_j)
            pow_im.append(pi_j)
        pr = [None] * ns
        pi_v = [None] * ns
        for idx_s, e in enumerate(exps_S):
            rr, ri = pow_re[0][e[0]], pow_im[0][e[0]]
            for j in range(1, 4):
                br, bi = pow_re[j][e[j]], pow_im[j][e[j]]
                rr, ri = rr * br - ri * bi, rr * bi + ri * br
            pr[idx_s], pi_v[idx_s] = rr, ri
        all_ph_re.append(pr)
        all_ph_im.append(pi_v)

    F_re_all = [[arb(0)] * nr for _ in range(n_prof)]
    F_im_all = [[arb(0)] * nr for _ in range(n_prof)]
    for p_i in range(n_prof):
        F_re_all[p_i][0] = sum((an[S[j]] * all_ph_re[p_i][j] for j in range(ns)), arb(0))
        F_im_all[p_i][0] = sum((an[S[j]] * all_ph_im[p_i][j] for j in range(ns)), arb(0))

    for m, idxs in groups.items():
        if m == 1:
            for p_i in range(n_prof):
                pr0, pi0 = all_ph_re[p_i][0], all_ph_im[p_i][0]
                frp, fip = F_re_all[p_i], F_im_all[p_i]
                for i_r in idxs:
                    av = an[rough[i_r]]
                    frp[i_r] = av * pr0
                    fip[i_r] = av * pi0
        else:
            A_g = arb_mat([[an[rough[i_r] * S[j]] for j in range(m)] for i_r in idxs])
            Phi_all = arb_mat(
                [[all_ph_re[p_i][j] for p_i in range(n_prof)] + [all_ph_im[p_i][j] for p_i in range(n_prof)] for j in range(m)]
            )
            Res = A_g * Phi_all
            for row_k, i_r in enumerate(idxs):
                for p_i in range(n_prof):
                    F_re_all[p_i][i_r] = Res[row_k, p_i]
                    F_im_all[p_i][i_r] = Res[row_k, n_prof + p_i]

    eps2 = rat(Q(1, 10 ** 24))
    v_sq = [eps2] * (nr - 1)
    u_sq = [eps2] * len(sp_idxs)
    cs_sq = arb(0)
    for p_i in range(n_prof):
        lj = lams_arb[p_i]
        F_re, F_im = F_re_all[p_i], F_im_all[p_i]
        tF_re, tF_im = list(F_re), list(F_im)
        for t_i, dlist in div_list.items():
            sr, si = F_re[t_i], F_im[t_i]
            for _, ga, rp_i in dlist:
                sr += ga * F_re[rp_i]
                si += ga * F_im[rp_i]
            tF_re[t_i], tF_im[t_i] = sr, si
        inv_f1_sq = lj / (F_re[0] * F_re[0] + F_im[0] * F_im[0])
        cs_sq += inv_f1_sq
        for i_r in range(1, nr):
            v_sq[i_r - 1] += inv_f1_sq * (tF_re[i_r] * tF_re[i_r] + tF_im[i_r] * tF_im[i_r])
        for k_sp, i_r in enumerate(sp_idxs):
            rr_val = rho[i_r]
            u_sq[k_sp] += inv_f1_sq * (rr_val * rr_val) * (F_re[i_r] * F_re[i_r] + F_im[i_r] * F_im[i_r])

    v_r = [vs.sqrt() for vs in v_sq]
    u_sp = [us.sqrt() for us in u_sq]
    vstar = delta * cs_sq.sqrt() * vsc
    sum_v = sum(v_r, arb(0))
    sum_u = sum(u_sp, arb(0))
    W = vstar + sum_v + sum_u

    # 5. Exact 256-bit Arb Fourier coefficients + symmetry + core/tail split
    kmax = tuple(int(x) for x in anc["kmax"])
    kcut = tuple(int(x) for x in anc["kcut"])
    shape = tuple(2 * k + 1 for k in kmax)
    strides = [shape[1] * shape[2] * shape[3], shape[2] * shape[3], shape[3], 1]
    nfreq = math.prod(shape)
    FI = [[0] * ns for _ in range(ns)]
    for i in range(ns):
        ei = exps_S[i]
        row_fi = FI[i]
        for j in range(ns):
            ej = exps_S[j]
            row_fi[j] = (
                (ei[0] - ej[0] + kmax[0]) * strides[0]
                + (ei[1] - ej[1] + kmax[1]) * strides[1]
                + (ei[2] - ej[2] + kmax[2]) * strides[2]
                + (ei[3] - ej[3] + kmax[3])
            )

    C1 = [arb(0)] * nfreq
    a_s = [an[s] for s in S]
    for i in range(ns):
        ai = a_s[i]
        row_fi = FI[i]
        C1[row_fi[i]] += ai * ai
        for j in range(i + 1, ns):
            v = ai * a_s[j]
            fij = row_fi[j]
            C1[fij] += v
            C1[nfreq - 1 - fij] += v

    C2 = [arb(0)] * nfreq
    k0_flat = kmax[0] * strides[0] + kmax[1] * strides[1] + kmax[2] * strides[2] + kmax[3]
    w_pure = [arb(0)] * nr
    for i_r in u_idxs:
        w_pure[i_r] += arb(1) / v_r[i_r - 1]
    for k_sp, i_r in enumerate(sp_idxs):
        w_pure[i_r] += (rho[i_r] * rho[i_r]) / u_sp[k_sp]
    if bool(w_pure[0] > 0):
        wp0 = w_pure[0]
        for idx_f in range(nfreq):
            C2[idx_f] += wp0 * C1[idx_f]
    # Batch ALL non-scalar rows (both untouched/spillover and mollified) into tight geometric
    # width bins (ratio <= 1.5x) so C FLINT computes A^T * A with minimal padding and only
    # ~14 symmetric upper-triangle scatters per anchor (100% exact 256-bit Arb identity).
    bin_caps = sorted({min(c, ns) for c in (4, 8, 16, 24, 36, 54, 80, 120, 180, 270, 400, 600, 900, ns) if c >= 2})
    bin_rows: dict[int, list[list[arb]]] = {cap: [] for cap in bin_caps}

    def pick_bin(width: int) -> int:
        for cap in bin_caps:
            if width <= cap:
                return cap
        return ns

    for m, idxs in groups.items():
        keep = [(i_r, w_pure[i_r]) for i_r in idxs if bool(w_pure[i_r] > 0)]
        if not keep:
            continue
        if m == 1:
            acc = arb(0)
            for i_r, wp in keep:
                av = an[rough[i_r]]
                acc += av * av * wp
            C2[k0_flat] += acc
        else:
            bcap = pick_bin(m)
            pad = [arb(0)] * (bcap - m)
            target = bin_rows[bcap]
            for i_r, wp in keep:
                sw = wp.sqrt()
                rv = rough[i_r]
                row = [an[rv * S[j]] * sw for j in range(m)]
                if pad:
                    row.extend(pad)
                target.append(row)

    for t_i, dlist in div_list.items():
        m_eff = max([m_r[t_i]] + [m_r[rp_i] for _, _, rp_i in dlist])
        if m_eff == 1:
            val = an[rough[t_i]]
            for _, ga, rp_i in dlist:
                val += ga * an[rough[rp_i]]
            C2[k0_flat] += (val * val) / v_r[t_i - 1]
        else:
            bcap = pick_bin(m_eff)
            row = [arb(0)] * bcap
            rv = rough[t_i]
            for j in range(m_r[t_i]):
                row[j] = an[rv * S[j]]
            for _, ga, rp_i in dlist:
                rpv = rough[rp_i]
                for j in range(m_r[rp_i]):
                    row[j] += ga * an[rpv * S[j]]
            isv = v_r[t_i - 1].rsqrt()
            for j in range(m_eff):
                row[j] *= isv
            bin_rows[bcap].append(row)

    for bcap, rows_A in bin_rows.items():
        if not rows_A:
            continue
        A_mat = arb_mat(rows_A)
        P_mat = A_mat.transpose() * A_mat
        for i in range(bcap):
            row_fi = FI[i]
            C2[row_fi[i]] += P_mat[i, i]
            for j in range(i + 1, bcap):
                v = P_mat[i, j]
                fij = row_fi[j]
                C2[fij] += v
                C2[nfreq - 1 - fij] += v

    c_flat = [C1[idx_f] - W * C2[idx_f] for idx_f in range(nfreq)]
    c_flat[k0_flat] -= W * delta * delta / vstar
    for idx_f in range(nfreq):
        require(bool(c_flat[idx_f].overlaps(c_flat[nfreq - 1 - idx_f])), f"Anchor {anchor_idx}: Fourier symmetry failed")

    core_shape = tuple(2 * k + 1 for k in kcut)
    core_SL = core_shape[0] * core_shape[1]
    core_SR = core_shape[2] * core_shape[3]
    core_strides = [core_shape[1] * core_shape[2] * core_shape[3], core_shape[2] * core_shape[3], core_shape[3], 1]
    core_flat = [arb(0)] * (core_SL * core_SR)
    eps_tail = arb(0)
    M4 = [arb(0)] * len(MI4)
    core_nnz = 0
    for idx_f, cv in enumerate(c_flat):
        if bool(cv == 0):
            continue
        rem = idx_f
        k0 = rem // strides[0] - kmax[0]; rem %= strides[0]
        k1 = rem // strides[1] - kmax[1]; rem %= strides[1]
        k2 = rem // strides[2] - kmax[2]; rem %= strides[2]
        k3 = rem - kmax[3]
        if abs(k0) <= kcut[0] and abs(k1) <= kcut[1] and abs(k2) <= kcut[2] and abs(k3) <= kcut[3]:
            c_idx = (k0 + kcut[0]) * core_strides[0] + (k1 + kcut[1]) * core_strides[1] + (k2 + kcut[2]) * core_strides[2] + (k3 + kcut[3])
            core_flat[c_idx] = cv
            core_nnz += 1
            acv = abs(cv)
            ak = (abs(k0), abs(k1), abs(k2), abs(k3))
            for ia, a_tup in enumerate(MI4):
                kp = (ak[0] ** a_tup[0]) * (ak[1] ** a_tup[1]) * (ak[2] ** a_tup[2]) * (ak[3] ** a_tup[3])
                if kp:
                    M4[ia] += acv * kp
        else:
            eps_tail += abs(cv)
    for ia, a_tup in enumerate(MI4):
        M4[ia] = arb((M4[ia] / fact_prod(a_tup)).upper())
    eps_tail_up = arb(eps_tail.upper())

    # 6. Full 256-bit Arb continuation verification
    cont_leaves = anc["cont_leaves"]
    validate_cont_leaves(cont_leaves, N_k, anchor_idx)
    logr = [arb(r).log() for r in rough[1:]]
    lC = arb(N_k).log()
    gamma_items = [(arb(dv).log(), abs(ga)) for dv, ga in gamma_arb.items()]

    def eff_m_256(s_val: arb) -> arb:
        rec = sum_u * (1 - (-2 * s_val * lC).exp())
        for vi, lr in zip(v_r, logr):
            rec += vi * (1 - (-2 * s_val * lr).exp())
        mt = delta * (1 + rec / vstar).sqrt()
        M_s = sum((aga * (-s_val * ldv).exp() for ldv, aga in gamma_items), arb(0))
        return mt / M_s

    def trap_upper(fn, lo: arb, hi: arb, panels: int = 2048) -> arb:
        h = (hi - lo) / panels
        tot = (fn(lo) + fn(hi)) / 2
        for i in range(1, panels):
            tot += fn(lo + h * i)
        return tot * h

    min_cmarg = None
    for L, U in cont_leaves:
        xL = X_k if L == N_k else 4 * pi * (arb(L) * L - b / 16)
        cL = c_of_arb(xL)
        sL = a * (cL - c0_k)
        lU = arb(U).log()
        mm = eff_m_256(sL)
        Iv = trap_upper(lambda u: (a * u * u / 4 - (arb(1) / 2 + a * cL) * u + u).exp(), lC, lU, panels=2048)
        marg = mm - Iv
        dlog = -arb(1) / 2 + a * (lU / 2 - cL)
        heat = 4 * cL - lU
        require(bool(marg.lower() > mreq), f"Anchor {anchor_idx} cont [{L},{U}] failed margin")
        require(bool(dlog.upper() < 0), f"Anchor {anchor_idx} cont [{L},{U}] failed dlog < 0")
        require(bool(heat.lower() > 0), f"Anchor {anchor_idx} cont [{L},{U}] failed heat > 0")
        if min_cmarg is None or bool(marg.lower() < min_cmarg):
            min_cmarg = marg.lower()

    inf_margin_lower = None
    if anc["reach_mode"] == "INF":
        H = int(anc["reach_H"])
        require(cont_leaves[-1][1] == H, f"Anchor {anchor_idx}: cont end != H")
        eps = rat(Q(1, 10 ** 12))
        x_H1 = 4 * pi * (arb(H + 1) ** 2 - b / 16)
        c_gap = arb(H + 1).log() / 2 - c_of_arb(x_H1)
        require(bool(c_gap.upper() < eps), f"Infinite branch c_gap >= eps: {c_gap}")
        zH = arb(H).log()
        gH = (-a * zH * zH / 4 + (arb(1) / 2 + a * eps) * zH).exp()
        B_inf = gH / (a * lC / 2)
        J_val = trap_upper(lambda y: (a * y * y / 4 + (arb(1) / 2 + a * eps - a * zH / 2) * y).exp(), lC, zH, panels=2048)
        seam = arb(1) / 2 + a * eps - a * zH / 2
        mH = eff_m_256(a * (zH / 2 - eps - c0_k))
        inf_marg = mH - B_inf
        require(bool(J_val.upper() < B_inf.lower() and seam.upper() < 0 and inf_marg.lower() > mreq), "Infinite branch failed")
        inf_margin_lower = inf_marg.lower().str(30, more=True)

    tiling = check_exact_dyadic_tiling(anc["torus_leaves"])
    return {
        "anchor_idx": anchor_idx,
        "N": N_k,
        "Mmax_0": Mmax_0.upper().str(30, more=True),
        "euler_l1_upper": euler_l1.upper().str(30, more=True),
        "margin_1_minus_l1_lower": (1 - euler_l1).lower().str(30, more=True),
        "kcut": list(kcut),
        "core_nnz": core_nnz,
        "eps_tail_upper": eps_tail_up.str(30, more=True),
        "tiling": tiling,
        "cont_range": [cont_leaves[0][0], cont_leaves[-1][1]],
        "cont_leaves_count": len(cont_leaves),
        "cont_min_margin_lower": min_cmarg.str(30, more=True),
        "inf_margin_lower": inf_margin_lower,
        "build_seconds": round(time.time() - t0, 2),
        "_core_strs": [cv.str(85, more=True) for cv in core_flat],
        "_m4_strs": [mv.str(85, more=True) for mv in M4],
        "_eps_tail_str": eps_tail_up.str(85, more=True),
    }


def _1d_derivs_arb(theta: arb, kcut_j: int) -> tuple:
    n = 2 * kcut_j + 1
    re0, im0 = [None] * n, [None] * n
    re0[kcut_j], im0[kcut_j] = arb(1), arb(0)
    for k in range(1, kcut_j + 1):
        sk, ck = (theta * k).sin_cos()
        re0[kcut_j + k], im0[kcut_j + k] = ck, sk
        re0[kcut_j - k], im0[kcut_j - k] = ck, -sk
    ks = [k - kcut_j for k in range(n)]
    re1 = [-ks[i] * im0[i] for i in range(n)]
    im1 = [ks[i] * re0[i] for i in range(n)]
    re2 = [-(ks[i] * ks[i]) * re0[i] for i in range(n)]
    im2 = [-(ks[i] * ks[i]) * im0[i] for i in range(n)]
    re3 = [(ks[i] ** 3) * im0[i] for i in range(n)]
    im3 = [-(ks[i] ** 3) * re0[i] for i in range(n)]
    return (re0, re1, re2, re3), (im0, im1, im2, im3)


def _outer_complex(ar: list, ai: list, br: list, bi: list) -> tuple:
    n1, n2 = len(ar), len(br)
    rr, ri = [None] * (n1 * n2), [None] * (n1 * n2)
    idx = 0
    for i in range(n1):
        ari, aii = ar[i], ai[i]
        for j in range(n2):
            brj, bij = br[j], bi[j]
            rr[idx] = ari * brj - aii * bij
            ri[idx] = ari * bij + aii * brj
            idx += 1
    return rr, ri


def eval_single_torus_leaf_256(cmat: arb_mat, kcut: tuple, sR: int, m4: list, eps_t: arb, deps: list, ms: list) -> arb:
    pi = arb.pi()
    thetas, hs = [], []
    for j in range(4):
        span = pi if j == 0 else (2 * pi)
        w = span / (1 << deps[j])
        thetas.append((arb(2 * ms[j] + 1) / 2) * w)
        hs.append(w / 2)
    d_re, d_im = [], []
    for j in range(4):
        rj, ij = _1d_derivs_arb(thetas[j], kcut[j])
        d_re.append(rj)
        d_im.append(ij)
    ul_r, ul_i = [], []
    for r0, r1 in L_KEYS:
        rr, ri = _outer_complex(d_re[0][r0], d_im[0][r0], d_re[1][r1], d_im[1][r1])
        ul_r.append(rr)
        ul_i.append(ri)
    vr_cols = [[] for _ in range(sR)]
    vi_cols = [[] for _ in range(sR)]
    for r2, r3 in R_KEYS:
        rr, ri = _outer_complex(d_re[2][r2], d_im[2][r2], d_re[3][r3], d_im[3][r3])
        for row_i in range(sR):
            vr_cols[row_i].append(rr[row_i])
            vi_cols[row_i].append(ri[row_i])
    Jmat = arb_mat(ul_r) * (cmat * arb_mat(vr_cols)) - arb_mat(ul_i) * (cmat * arb_mat(vi_cols))
    hp = [[arb(1), hs[j], hs[j] ** 2, hs[j] ** 3, hs[j] ** 4] for j in range(4)]

    def h_pow(a: tuple) -> arb:
        return hp[0][a[0]] * hp[1][a[1]] * hp[2][a[2]] * hp[3][a[3]]

    j0 = Jmat[L_IDX[(0, 0)], R_IDX[(0, 0)]]
    sub_tot = arb(0)
    for j in range(4):
        a_g = MI1[j]
        g_hi = abs(Jmat[L_IDX[a_g[:2]], R_IDX[a_g[2:]]]).upper()
        a_d = [0, 0, 0, 0]
        a_d[j] = 2
        H_ball = Jmat[L_IDX[tuple(a_d[:2])], R_IDX[tuple(a_d[2:])]]
        H_lo = H_ball.lower()
        hj = hs[j]
        if bool(H_lo > 0):
            if bool(g_hi <= H_lo * hj):
                loss = (g_hi * g_hi) / (2 * H_lo)
            else:
                loss = g_hi * hj - (H_lo * hj * hj) / 2
        else:
            loss = g_hi * hj + abs(H_ball).upper() * hj * hj / 2
        sub_tot += loss.upper()
    for a_tup in MI2_OFF:
        sub_tot += abs(Jmat[L_IDX[a_tup[:2]], R_IDX[a_tup[2:]]]) * h_pow(a_tup)
    for a_tup in MI3:
        sub_tot += abs(Jmat[L_IDX[a_tup[:2]], R_IDX[a_tup[2:]]]) * h_pow(a_tup) / fact_prod(a_tup)
    for idx_a, a_tup in enumerate(MI4):
        sub_tot += m4[idx_a] * h_pow(a_tup)
    return (j0 - sub_tot - eps_t).lower()


_W_ANCHORS = None
_W_FLOOR = None


def _init_leaf_worker(anchor_blobs: list, floor_str: str) -> None:
    global _W_ANCHORS, _W_FLOOR
    ctx.prec = 256
    ctx.threads = 1
    _W_FLOOR = arb(floor_str)
    _W_ANCHORS = {}
    for blob in anchor_blobs:
        aidx = blob["anchor_idx"]
        kcut = tuple(blob["kcut"])
        sh = tuple(2 * k + 1 for k in kcut)
        sL, sR = sh[0] * sh[1], sh[2] * sh[3]
        c_strs = blob["_core_strs"]
        cmat = arb_mat([[arb(c_strs[i * sR + j]) for j in range(sR)] for i in range(sL)])
        m4 = [arb(s) for s in blob["_m4_strs"]]
        eps_t = arb(blob["_eps_tail_str"])
        _W_ANCHORS[aidx] = (kcut, sL, sR, cmat, m4, eps_t)


def _verify_factored_leaf_chunk(task: tuple) -> dict:
    """
    Exact bit-for-bit factored 256-bit Arb torus leaf verification.
    Caches 1D trigonometric jets per unique (dep_j, m_j), left outer-product matrices
    (ul_r, ul_i) per unique (dep0, m0, dep1, m1), and right matrix contractions
    (cmat * vr, cmat * vi) per unique (dep2, m2, dep3, m3), producing the exact same
    256-bit Arb Jmat = ul_r * (cmat * vr) - ul_i * (cmat * vi) and net_lb as
    eval_single_torus_leaf_256 for every leaf in the chunk.
    """
    aidx, chunk = task
    kcut, _, sR, cmat, m4, eps_t = _W_ANCHORS[aidx]
    fl_req = _W_FLOOR
    pi = arb.pi()
    coord_cache: list[dict] = [{}, {}, {}, {}]
    left_cache: dict = {}
    right_cache: dict = {}

    def get_coord(j: int, dep: int, m: int):
        key = (dep, m)
        val = coord_cache[j].get(key)
        if val is None:
            span = pi if j == 0 else (2 * pi)
            w = span / (1 << dep)
            th = (arb(2 * m + 1) / 2) * w
            hj = w / 2
            val = (_1d_derivs_arb(th, kcut[j]), [arb(1), hj, hj ** 2, hj ** 3, hj ** 4])
            coord_cache[j][key] = val
        return val

    def get_left(d0: int, m0: int, d1: int, m1: int):
        key = (d0, m0, d1, m1)
        val = left_cache.get(key)
        if val is None:
            (r0, i0), _ = get_coord(0, d0, m0)
            (r1, i1), _ = get_coord(1, d1, m1)
            ul_r, ul_i = [], []
            for a0, a1 in L_KEYS:
                rr, ri = _outer_complex(r0[a0], i0[a0], r1[a1], i1[a1])
                ul_r.append(rr)
                ul_i.append(ri)
            val = (arb_mat(ul_r), arb_mat(ul_i))
            left_cache[key] = val
        return val

    def get_right(d2: int, m2: int, d3: int, m3: int):
        key = (d2, m2, d3, m3)
        val = right_cache.get(key)
        if val is None:
            (r2, i2), _ = get_coord(2, d2, m2)
            (r3, i3), _ = get_coord(3, d3, m3)
            vr_cols = [[] for _ in range(sR)]
            vi_cols = [[] for _ in range(sR)]
            for a2, a3 in R_KEYS:
                rr, ri = _outer_complex(r2[a2], i2[a2], r3[a3], i3[a3])
                for row_i in range(sR):
                    vr_cols[row_i].append(rr[row_i])
                    vi_cols[row_i].append(ri[row_i])
            val = (cmat * arb_mat(vr_cols), cmat * arb_mat(vi_cols))
            right_cache[key] = val
        return val

    min_lb = None
    min_idx = -1
    for leaf_idx, deps, ms in chunk:
        ul_r, ul_i = get_left(deps[0], ms[0], deps[1], ms[1])
        CR, CI = get_right(deps[2], ms[2], deps[3], ms[3])
        Jmat = ul_r * CR - ul_i * CI
        hp = [get_coord(j, deps[j], ms[j])[1] for j in range(4)]

        j0 = Jmat[L_IDX[(0, 0)], R_IDX[(0, 0)]]
        sub_tot = arb(0)
        for j in range(4):
            a_g = MI1[j]
            g_hi = abs(Jmat[L_IDX[a_g[:2]], R_IDX[a_g[2:]]]).upper()
            a_d = [0, 0, 0, 0]
            a_d[j] = 2
            H_ball = Jmat[L_IDX[tuple(a_d[:2])], R_IDX[tuple(a_d[2:])]]
            H_lo = H_ball.lower()
            hj = hp[j][1]
            if bool(H_lo > 0):
                if bool(g_hi <= H_lo * hj):
                    loss = (g_hi * g_hi) / (2 * H_lo)
                else:
                    loss = g_hi * hj - (H_lo * hj * hj) / 2
            else:
                loss = g_hi * hj + abs(H_ball).upper() * hj * hj / 2
            sub_tot += loss.upper()
        for a_tup in MI2_OFF:
            sub_tot += abs(Jmat[L_IDX[a_tup[:2]], R_IDX[a_tup[2:]]]) * (
                hp[0][a_tup[0]] * hp[1][a_tup[1]] * hp[2][a_tup[2]] * hp[3][a_tup[3]]
            )
        for a_tup in MI3:
            sub_tot += (
                abs(Jmat[L_IDX[a_tup[:2]], R_IDX[a_tup[2:]]])
                * (hp[0][a_tup[0]] * hp[1][a_tup[1]] * hp[2][a_tup[2]] * hp[3][a_tup[3]])
                / fact_prod(a_tup)
            )
        for idx_a, a_tup in enumerate(MI4):
            sub_tot += m4[idx_a] * (
                hp[0][a_tup[0]] * hp[1][a_tup[1]] * hp[2][a_tup[2]] * hp[3][a_tup[3]]
            )
        net_lb = (j0 - sub_tot - eps_t).lower()
        require(bool(net_lb > fl_req), f"Anchor {aidx} leaf {leaf_idx} failed floor: {net_lb} <= {fl_req}")
        if min_lb is None or bool(net_lb < min_lb):
            min_lb = net_lb
            min_idx = leaf_idx
    return {"anchor_idx": aidx, "checked": len(chunk), "min_lb_str": min_lb.str(40, more=True), "min_idx": min_idx}


def verify_manuscript_and_lean_parity(
    manuscript_text: str,
    readme_text: str,
    lean_text: str,
    cert_text: str,
    cert: dict,
    live_hl: dict,
    live_sep_min: arb,
    live_anchors: list[dict],
    live_leaf_mins: dict[int, arb],
) -> None:
    # 1. Exact certificate-to-Lean list parity on certifiedMargins18
    m_block = re.search(r"def certifiedMargins18\s*:\s*List\s*\(Int\s*×\s*Int\)\s*:=\s*\[(.*?)\]", lean_text, re.S)
    require(m_block is not None, "Could not locate certifiedMargins18 in lean/RiemannDBNV2.lean")
    lean_pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+)\s*,\s*(\d+)\)", m_block.group(1))]
    require(len(lean_pairs) == 18, f"Expected 18 Lean margin pairs, got {len(lean_pairs)}")

    # Compare every single one of the 18 Lean rational floors against the live-computed 256-bit Arb margins!
    # Margins #1 (exact integer 34) and #18 (exact rational 99/625 - 19/125 = 4/625) are checked in exact Q;
    # Margins #2-#17 are checked via rigorous outward Arb endpoints (upper(Lean) <= lower(live Arb)).
    fl_1e6 = rat(Q(1, 10 ** 6))
    mreq_a = rat(Q(1, 250000))
    live_margins: list[Q | arb] = [
        Q(34, 1),
        live_sep_min - rat(Q(1, 2)),
        live_hl["g_lower"] - arb(12),
        live_hl["deriv_floor_lower"],
        arb(live_anchors[0]["margin_1_minus_l1_lower"]),
        arb(live_anchors[1]["margin_1_minus_l1_lower"]),
        arb(live_anchors[2]["margin_1_minus_l1_lower"]),
        arb(live_anchors[3]["margin_1_minus_l1_lower"]),
        live_leaf_mins[0] - fl_1e6,
        live_leaf_mins[1] - fl_1e6,
        live_leaf_mins[2] - fl_1e6,
        live_leaf_mins[3] - fl_1e6,
        arb(live_anchors[0]["cont_min_margin_lower"]) - mreq_a,
        arb(live_anchors[1]["cont_min_margin_lower"]) - mreq_a,
        arb(live_anchors[2]["cont_min_margin_lower"]) - mreq_a,
        arb(live_anchors[3]["cont_min_margin_lower"]) - mreq_a,
        arb(live_anchors[3]["inf_margin_lower"]) - mreq_a,
        Q(99, 625) - Q(19, 125),
    ]
    for idx_m, ((ln, ld), lv) in enumerate(zip(lean_pairs, live_margins), start=1):
        require(ln > 0 and ld > 0, f"Lean margin #{idx_m} non-positive: {ln}/{ld}")
        lq = Q(ln, ld)
        if isinstance(lv, Q):
            require(lq <= lv, f"Exact Lean margin #{idx_m} ({lq}) exceeds exact value {lv}")
        else:
            require(bool(rat(lq).upper() <= lv.lower()), f"Lean margin #{idx_m} ({lq}) exceeds live 256-bit Arb floor {lv}")

    # 2. Headline values & counts parity in MANUSCRIPT.md
    lines = manuscript_text.splitlines()
    require(len(lines) > 0, "MANUSCRIPT.md is empty")
    title = lines[0]
    require("19/125" in title and "0.152" in title, f"MANUSCRIPT.md title missing exact bound 19/125 = 0.152: {title!a}")
    require("99/625" not in title and "17/100" not in title, f"MANUSCRIPT.md title contains stale bound: {title!a}")

    # Guard every non-table headline claim of Lambda < p/q or Lambda <= p/q for our bound
    allowed_cited_fracs = {"19/125", "1/5", "11/50", "1/2", "17/100", "99/625", "3/16", "343/2000", "43/250"}
    for m in re.finditer(r"(?:\\Lambda|Lambda|Λ)\s*(?:<|\\le|<=|≤)\s*(?:\\frac\{(\d+)\}\{(\d+)\}|(\d+)/(\d+))", manuscript_text):
        num = m.group(1) or m.group(3)
        den = m.group(2) or m.group(4)
        frac_str = f"{num}/{den}"
        require(frac_str in allowed_cited_fracs, f"Unexpected rational Lambda bound in MANUSCRIPT.md: {frac_str}")

    required_phrases = [
        r"\Lambda < \frac{19}{125} = 0.152",
        "6/125 = 0.0480",
        "9/500 = 0.0180",
        "4/625 = 0.0064",
        "6{,}000{,}350{,}665{,}532",
        "691{,}008",
        "826{,}185",
        "1{,}030{,}790",
        "1{,}716{,}232",
        "4{,}000{,}000",
        "43,040/43,040",
        "18,221",
        "11,274",
        "8,444",
        "5,101",
        "`41`",
        "`313`",
        "`277`",
        "`49`",
        "`23/23`",
        "`18/18`",
        "`15/15`",
        "`6/6`",
        "`9/9`",
        "0.50991403817",
        "13.445907390367",
        "2.27795001391",
        "0.05897922266",
        "0.05631904013",
        "0.05323040861",
        "0.04689550071",
        "2.0872322454e-4",
        "2.1133190443e-4",
        "2.2534968856e-4",
        "2.4640010792e-4",
        "4.61701949e-5",
        "2.62322242e-4",
        "1.64419991e-4",
        "6.55556449e-3",
        "0.0012024647980464",
        "PROVED (paper), algebraic lemmas Lean-checked",
        "over $\\mathbb{Z}$ with cleared denominators",
        "root cryptographic integrity anchor",
        "10.5281/zenodo.24573019",
        "10.5281/zenodo.24573020",
        cert["geom_sha256"],
    ]
    for ph in required_phrases:
        require(ph in manuscript_text, f"MANUSCRIPT.md missing required headline phrase/value: {ph!r}")
    require(("TBD" + "_") not in manuscript_text and ("<<" + "TIMING_") not in manuscript_text, "MANUSCRIPT.md contains unresolved timing placeholder")
    require(("TBD" + "_") not in readme_text and ("<<" + "TIMING_") not in readme_text, "README.md contains unresolved timing placeholder")
    cor2_label = "Corollary " + "2"
    require(cor2_label not in manuscript_text, "MANUSCRIPT.md contains unverified citation label")
    require(cor2_label not in readme_text, "README.md contains unverified citation label")
    require(cor2_label not in cert_text, "certs/cert_19_125_256.json contains unverified citation label")

    # Verify README.md headline parity too
    for ph in [
        "19/125 = 0.152",
        "43,040/43,040",
        "41",
        "313",
        "277",
        "49",
        "23/23",
        "15/15",
        "6/6",
        "cleared denominators",
        "root cryptographic integrity anchor",
    ]:
        require(ph in readme_text, f"README.md missing required headline value: {ph!r}")


def _eval_unmollified_v0(X0: int, N0: int, t_q: Q, smooth: tuple[int, ...]) -> arb:
    ctx.prec = 256
    t = rat(t_q)
    c0 = c_of_arb(arb(X0))
    sig = arb(1) / 2 + t * c0
    t_4 = t / 4
    prodP = math.prod(smooth)
    f1, rsum = arb(0), arb(0)
    for n in range(1, N0 + 1):
        ln = arb(n).log()
        av = (t_4 * ln * ln - sig * ln).exp()
        # Check if P-smooth
        tmp = n
        for p in smooth:
            while tmp % p == 0:
                tmp //= p
        if tmp == 1:
            f1 += av
        else:
            rsum += av
    return f1 - rsum


def stage7_planted_python_controls(
    geom: dict,
    sep: dict,
    cert: dict,
    live_hl: dict,
    live_sep_min: arb,
    live_anchors: list[dict],
    live_leaf_mins: dict[int, arb],
    manuscript_text: str,
    readme_text: str,
    lean_text: str,
    cert_text: str,
    anc0_cmat: arb_mat,
    anc0_kcut: tuple,
    anc0_sR: int,
    anc0_m4: list,
    anc0_eps: arb,
) -> int:
    meta = geom["meta"]
    X0, N0 = int(meta["X"]), int(meta["N0"])
    smooth = tuple(meta["smooth"])
    controls = []

    def expect_reject(code: str, desc: str, fn) -> None:
        try:
            fn()
        except VerificationError as exc:
            controls.append((code, desc, str(exc)))
            return
        raise VerificationError(f"Planted control {code} ({desc}) UNEXPECTEDLY PASSED!")

    # NC01: t = 0 finite-height barrier collapse
    def nc01():
        v0 = _eval_unmollified_v0(X0, 20000, Q(0), smooth)
        require(bool(v0.upper() < 0), f"Expected V(0) < 0 at t=0, got {v0}")
        check_platt_trudgian_and_index(X0, N0, Q(0), Q(1, 5))

    expect_reject("NC01", "t = 0 finite-height collapse", nc01)

    # NC02: t = -0.05 negative heat time
    def nc02():
        v0 = _eval_unmollified_v0(X0, 20000, Q(-1, 20), smooth)
        require(bool(v0.upper() < 0), f"Expected V(0) < 0 at t=-0.05, got {v0}")
        check_platt_trudgian_and_index(X0, N0, Q(-1, 20), Q(1, 5))

    expect_reject("NC02", "t = -0.05 negative heat time", nc02)

    # NC03: Planted real-zero separator line x = X0 - 18461/100000
    def nc03():
        unres = _verify_real_zero_control(X0, N0, sep["planted_real_zero_control"])
        require(unres == 0, f"Planted real-zero separator line could not clear: {unres} unresolved boxes")

    expect_reject("NC03", "planted real-zero separator line", nc03)

    # NC04: Dropped torus leaf
    expect_reject("NC04", "dropped torus leaf (Anchor 0)", lambda: check_exact_dyadic_tiling(geom["anchors"][0]["torus_leaves"][:-1]))

    # NC05: Duplicated torus leaf
    expect_reject(
        "NC05",
        "duplicated torus leaf (Anchor 0)",
        lambda: check_exact_dyadic_tiling(geom["anchors"][0]["torus_leaves"] + [geom["anchors"][0]["torus_leaves"][0]]),
    )

    # NC06: Widened global-minimum torus leaf (#14386 of Anchor 0)
    def nc06():
        min_idx = int(cert["anchors"][0]["min_leaf_index"])
        deps, ms = geom["anchors"][0]["torus_leaves"][min_idx][:2]
        w_deps = [max(0, d - 1) for d in deps]
        w_ms = [m >> 1 if d > 0 else m for d, m in zip(deps, ms)]
        lb = eval_single_torus_leaf_256(anc0_cmat, anc0_kcut, anc0_sR, anc0_m4, anc0_eps, w_deps, w_ms)
        require(bool(lb > rat(Q(1, 10 ** 6))), f"Widened leaf failed floor: {lb}")

    expect_reject("NC06", "widened global-min torus leaf", nc06)

    # NC07: Inflated Fourier tail budget eps_tail
    def nc07():
        min_idx = int(cert["anchors"][0]["min_leaf_index"])
        deps, ms = geom["anchors"][0]["torus_leaves"][min_idx][:2]
        lb = eval_single_torus_leaf_256(anc0_cmat, anc0_kcut, anc0_sR, anc0_m4, anc0_eps + rat(Q(1, 1000)), deps, ms)
        require(bool(lb > rat(Q(1, 10 ** 6))), f"Inflated eps_tail failed leaf floor: {lb}")

    expect_reject("NC07", "inflated Fourier tail budget", nc07)

    # NC08: Non-rough smooth divisor d = 2 injected into mollifier (real validate_mollifier_pairs path)
    def nc08():
        prodP = math.prod(smooth)
        bad_pairs = list(geom["anchors"][0]["gamma_pairs"]) + [[2, -100000]]
        validate_mollifier_pairs(bad_pairs, int(geom["anchors"][0]["gamma_den"]), prodP)

    expect_reject("NC08", "non-rough mollifier divisor d=2", nc08)

    # NC09: 1-integer anchor handoff gap U_0 + 1 < N_1 (real validate_anchor_handoffs path)
    def nc09():
        bad_ranges = [(la["N"], la["cont_range"][1]) for la in live_anchors]
        bad_ranges[0] = (bad_ranges[0][0], bad_ranges[0][1] - 1)
        validate_anchor_handoffs(bad_ranges)

    expect_reject("NC09", "anchor handoff gap", nc09)

    # NC10: Dropped continuation leaf in Anchor 2 (real validate_cont_leaves path)
    def nc10():
        cl = geom["anchors"][2]["cont_leaves"]
        bad_cl = cl[:5] + cl[6:]
        validate_cont_leaves(bad_cl, int(geom["anchors"][2]["N"]), 2)

    expect_reject("NC10", "dropped continuation leaf", nc10)

    # NC11: Exceeded Platt-Trudgian height X0 + 70
    expect_reject("NC11", "exceeded Platt-Trudgian height X0+70", lambda: check_platt_trudgian_and_index(X0 + 70, N0, Q(19, 125), Q(1, 5)))

    # NC12: Wrong natural index N0 - 1
    expect_reject("NC12", "wrong natural index N0-1", lambda: check_platt_trudgian_and_index(X0, N0 - 1, Q(19, 125), Q(1, 5)))

    # NC13: Inflated half-line derivative error 10 * q
    expect_reject("NC13", "inflated half-line derivative error 10*q", lambda: certify_halfline_caps_256(Q(19, 125), Q(1, 5), X0, N0, Q(1, 250000), q_scale=Q(10)))

    # NC14: Inward-rounded tighter bound claim 151/1000 < 19/125 (real validate_outward_bound_claim path)
    def nc14():
        validate_outward_bound_claim(Q(151, 1000), Q(meta["a_num"], meta["a_den"]))

    expect_reject("NC14", "inward-rounded tighter bound claim 151/1000", nc14)

    # NC15: Mutated MANUSCRIPT.md headline bound 19/125 -> 19/126
    def nc15():
        bad_ms = manuscript_text.replace("19/125", "19/126", 1)
        verify_manuscript_and_lean_parity(bad_ms, readme_text, lean_text, cert_text, cert, live_hl, live_sep_min, live_anchors, live_leaf_mins)

    expect_reject("NC15", "mutated MANUSCRIPT.md headline bound", nc15)

    for code, desc, reason in controls:
        safe_reason = reason[:95].encode("ascii", "backslashreplace").decode("ascii")
        print(f"    [{code}] REJECTED ({desc}): {safe_reason}", flush=True)
    return len(controls)


def find_lean_binary(cli_lean: str | None = None) -> str:
    if cli_lean is not None:
        cand = Path(cli_lean)
        require(cand.is_file(), f"--lean path does not exist: {cli_lean}")
        return str(cand.resolve())
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin:
        cand = Path(env_bin)
        require(cand.is_file(), f"LEAN_BIN path does not exist: {env_bin}")
        return str(cand.resolve())
    which = shutil.which("lean")
    if which:
        return str(Path(which).resolve())
    elan_dir = Path.home() / ".elan" / "toolchains"
    if elan_dir.is_dir():
        for tc in sorted(elan_dir.iterdir(), reverse=True):
            for name in ("lean.exe", "lean"):
                cand = tc / "bin" / name
                if cand.is_file():
                    return str(cand.resolve())
    raise VerificationError("Lean 4.34.1 binary not found (pass --lean <path>, set LEAN_BIN, or add lean to PATH; or pass --skip-lean)")


def _lean_subprocess_env(lean_bin: str, extra: dict[str, str] | None = None) -> dict[str, str]:
    """Prepend lean_bin's parent directory to PATH so Lean.findSysroot works on clean machines."""
    env = os.environ.copy()
    lean_parent = str(Path(lean_bin).resolve().parent)
    cur_path = env.get("PATH", "")
    env["PATH"] = lean_parent + (os.pathsep + cur_path if cur_path else "")
    if extra:
        env.update(extra)
    return env


def stage8_live_lean(root: Path, cli_lean: str | None = None) -> None:
    lean_bin = find_lean_binary(cli_lean)
    lean_bin_sha256 = sha256_file(Path(lean_bin))
    base_env = _lean_subprocess_env(lean_bin)
    ver = subprocess.run([lean_bin, "--version"], env=base_env, capture_output=True, text=True, check=False)
    ver_str = ver.stdout.strip()
    m_ver = re.search(r"\bversion\s+(\d+\.\d+\.\d+(?:-[A-Za-z0-9._-]+)?)(?=[,\s)]|$)", ver_str)
    require(
        ver.returncode == 0 and m_ver is not None and m_ver.group(1) == "4.34.1",
        f"Expected exact Lean version 4.34.1, got rc={ver.returncode}: {ver_str}",
    )
    print(
        f"  LEAN_VERSION_OK (version={m_ver.group(1)}, bin={lean_bin}, sha256={lean_bin_sha256}, raw={ver_str})",
        flush=True,
    )

    lean_dir = root / "lean"
    with tempfile.TemporaryDirectory(prefix="gcy_dbn_v2_lean_") as tmp_dir:
        olean_path = Path(tmp_dir) / "RiemannDBNV2.olean"
        comp = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-o", str(olean_path), "RiemannDBNV2.lean"],
            cwd=str(lean_dir),
            env=base_env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}):\n{comp.stdout}\n{comp.stderr}")
        require(comp.stdout.strip() == "" and comp.stderr.strip() == "", f"Unexpected Lean compiler output:\n{comp.stdout}\n{comp.stderr}")
        print("  LEAN_COMPILE_OK (0 errors, 0 warnings, compiled in temp dir)", flush=True)

        rep_env = _lean_subprocess_env(lean_bin, {"LEAN_PATH": tmp_dir})
        rep = subprocess.run(
            [lean_bin, "--run", "CheckReplay.lean", "RiemannDBNV2", *LEAN_TARGETS],
            cwd=str(lean_dir),
            env=rep_env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(rep.returncode == 0, f"CheckReplay.lean failed (rc={rep.returncode}):\n{rep.stdout}\n{rep.stderr}")
        require("KERNEL_REPLAY_OK module=RiemannDBNV2 constants=49 targets=23 trustLevel=0" in rep.stdout, f"Unexpected replay banner:\n{rep.stdout}")
        require("Classical.choice" not in rep.stdout and "Quot.sound" not in rep.stdout and "sorryAx" not in rep.stdout, "Disallowed axiom in replay output")

        # Verify exact == axiom sets, 23/23 canonical (levels, Expr) target type SHA-256 pins,
        # AND 13/13 local non-theorem definition body SHA-256 pins (preventing helper forgery).
        observed_types: dict[str, str] = {}
        observed_axioms: dict[str, list[str]] = {}
        observed_defs: dict[str, str] = {}
        for line in rep.stdout.splitlines():
            s = line.strip()
            if s.startswith("CANONICAL_HELPER "):
                parts = s.split(" ", 2)
                require(len(parts) == 3, f"Malformed CANONICAL_HELPER line: {s!r}")
                observed_defs[parts[1]] = hashlib.sha256(parts[2].encode("utf-8")).hexdigest()
            elif s.startswith("DECL_TYPE "):
                parts = s.split(" ", 2)
                require(len(parts) == 3, f"Malformed DECL_TYPE line: {s!r}")
                observed_types[parts[1]] = parts[2]
            elif s.startswith("DECL_OK "):
                m_ax = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*)\]", s)
                require(m_ax is not None, f"Malformed DECL_OK line: {s!r}")
                inner = m_ax.group(2).strip()
                observed_axioms[m_ax.group(1)] = [x.strip() for x in inner.split(",") if x.strip()] if inner else []

        require(
            sorted(observed_defs.keys()) == sorted(HELPER_DEF_SHA.keys()),
            f"Local Lean definition set mismatch: got {sorted(observed_defs.keys())}",
        )
        for dnm, exp_dsha in HELPER_DEF_SHA.items():
            require(
                observed_defs[dnm] == exp_dsha,
                f"Lean local definition body mismatch on {dnm}: expected sha256 {exp_dsha}, got {observed_defs[dnm]}",
            )

        require(len(observed_types) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_TYPE lines, got {len(observed_types)}")
        require(len(observed_axioms) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(observed_axioms)}")
        for tgt in LEAN_TARGETS:
            require(tgt in observed_types and tgt in observed_axioms, f"Missing CheckReplay output for {tgt}")
            require(
                observed_axioms[tgt] == LEAN_TARGET_AXIOMS[tgt],
                f"Exact axiom set mismatch on {tgt}: expected {LEAN_TARGET_AXIOMS[tgt]}, got {observed_axioms[tgt]}",
            )
            ty_str = observed_types[tgt]
            require("(const True [])" not in ty_str, f"Counterfeit trivial type detected for {tgt}")
            ty_sha = hashlib.sha256(ty_str.encode("utf-8")).hexdigest()
            exp_sha = LEAN_TARGET_TYPE_SHA256[tgt]
            require(
                ty_sha == exp_sha,
                f"Lean target statement type mismatch on {tgt}: expected sha256 {exp_sha}, got {ty_sha}",
            )
        print("  KERNEL_REPLAY_OK (module=RiemannDBNV2 constants=49 targets=23 trustLevel=0, exact == axiom sets: 8 empty, 15 [propext])", flush=True)
        print("  STATEMENT_AND_DEF_BODY_PINS_OK (23/23 target types + 13 local non-theorem declarations [2 user defs, 1 helper, 10 match_ helpers; 10 distinct hashes; 33 distinct pinned SHA-256s total] matched)", flush=True)

    # 6/6 individual planted Lean negative controls via `lean --stdin` (zero temp files)
    p_src = (lean_dir / "RiemannDBNV2_planted_fail.lean").read_text(encoding="utf-8")
    p_matches = list(re.finditer(r"theorem\s+(plant\d+_[A-Za-z0-9_]+)\s*:.*?(?=\n-- PLANT|\nend RiemannDBNV2Planted)", p_src, re.S))
    require(len(p_matches) == 6, f"Expected 6 planted Lean controls, found {len(p_matches)}")
    rcs = []
    for pm in p_matches:
        pname = pm.group(1)
        snippet = f"namespace RiemannDBNV2Planted\n{pm.group(0).strip()}\nend RiemannDBNV2Planted\n"
        res = subprocess.run([lean_bin, "--stdin"], input=snippet, env=base_env, capture_output=True, text=True, check=False)
        p_out = res.stdout + "\n" + res.stderr
        require(res.returncode != 0, f"Planted Lean control {pname} UNEXPECTEDLY PASSED (rc=0)!")
        require(
            ("Tactic `decide` proved that the proposition" in p_out) and ("is false" in p_out),
            f"Planted Lean control {pname} failed for unexpected reason (not `decide` falsity): {p_out.strip()[:180]}",
        )
        rcs.append(f"{pname}:rc={res.returncode}:decide_false")
    print(f"  PLANTED_LEAN_CONTROLS_REJECTED_OK (6/6 refuted by kernel decide: {', '.join(rcs)})", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description="Standalone offline verifier for gcy-dbn-v2 (Lambda < 19/125 = 0.152)")
    ap.add_argument("--skip-lean", action="store_true", help="Run all Python/256-bit Arb stages and skip Lean 4.34.1")
    ap.add_argument("--lean", type=str, default=None, help="Explicit path to Lean 4.34.1 binary (prepended to PATH for findSysroot)")
    ap.add_argument(
        "--sample-leaves",
        action="store_true",
        help="Optional quick non-certifying smoke test (400 strategic leaves instead of default full 43,040/43,040; emits distinct SAMPLE_LEAVES_CHECKS_PASSED banner)",
    )
    ap.add_argument("--workers", type=int, default=8, help="Parallel worker processes (default: 8)")
    args = ap.parse_args()
    full_leaves_mode = not args.sample_leaves

    # Fail closed immediately on invalid --lean / LEAN_BIN before heavy 256-bit Arb stages
    if not args.skip_lean:
        find_lean_binary(args.lean)

    t_start = time.time()
    snap_before = snapshot_tree(BUNDLE_ROOT)
    print("=== gcy-dbn-v2 Standalone Offline Verifier (256-bit Arb + Zero-Mathlib Lean 4.34.1) ===", flush=True)

    # Stage 1
    stage1_manifest_and_hashes(BUNDLE_ROOT)
    print("Stage 1 OK: 11/11 manifest files, 3/3 expected dirs, 10/10 SHA256SUMS.txt matched, 0 AST asserts", flush=True)

    geom = json.loads((BUNDLE_ROOT / "certs" / "geom_19_125.json").read_text(encoding="utf-8"))
    cert = json.loads((BUNDLE_ROOT / "certs" / "cert_19_125_256.json").read_text(encoding="utf-8"))
    sep = json.loads((BUNDLE_ROOT / "certs" / "separator_0_to_0p20_256.json").read_text(encoding="utf-8"))
    require(cert["geom_sha256"] == sha256_file(BUNDLE_ROOT / "certs" / "geom_19_125.json"), "cert.geom_sha256 mismatch")

    # Stage 2
    meta = geom["meta"]
    X0, N0 = int(meta["X"]), int(meta["N0"])
    a_q = Q(meta["a_num"], meta["a_den"])
    b_q = Q(meta["b_num"], meta["b_den"])
    mreq_q = Q(meta["mreq_num"], meta["mreq_den"])
    require(a_q == Q(19, 125) and b_q == Q(1, 5) and mreq_q == Q(1, 250000), "Unexpected meta rationals")
    validate_outward_bound_claim(Q(19, 125), a_q)
    check_platt_trudgian_and_index(X0, N0, a_q, b_q)
    print("Stage 2 OK: Platt-Trudgian clearance (X0/2 = H - 34 < H) & natural index N0 = 691,008 exact", flush=True)

    # Stage 3
    live_hl = certify_halfline_caps_256(a_q, b_q, X0, N0, mreq_q)
    require(live_hl["intervals_checked"] == 277, f"Expected 277 half-line intervals, got {live_hl['intervals_checked']}")
    print(
        f"Stage 3 OK: Half-line Proposition H (277 intervals, 10.50 weld, E_v transition verified): g>={live_hl['g_lower'].str(10)}, "
        f"p<={live_hl['p_upper'].str(8)}, q<={live_hl['q_upper'].str(8)}, |u'|>={live_hl['deriv_floor_lower'].str(8)}",
        flush=True,
    )

    # Stage 4: Stationary separator (4 patches in parallel)
    t_sep = time.time()
    sep_tasks = [(int(sep["x_line"]), int(sep["N"]), sep["margin_required"], p) for p in sep["patches"]]
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(4, args.workers)) as ex:
        sep_res = list(ex.map(_verify_separator_patch_worker, sep_tasks))
    total_sep_boxes = sum(r["boxes"] for r in sep_res)
    total_sep_area = sum(Q(r["area"]) for r in sep_res)
    live_sep_min = min((arb(r["min_floor_lower"]).lower() for r in sep_res), key=float)
    require(total_sep_boxes == 313 and total_sep_area == Q(1, 5) and bool(live_sep_min > rat(Q(1, 2))), "Separator totals failed")
    print(
        f"Stage 4 OK: Stationary separator [0,1/5]x[0,1] (4/4 patches, 313/313 boxes, exact area 1/5, "
        f"4/4 direct 691,008-term checks < 1e-50, min |H/B|>={live_sep_min.str(12)}, {time.time()-t_sep:.2f}s)",
        flush=True,
    )

    # Stage 5: Clean-room 256-bit Arb rebuild of ALL 4/4 anchors + ALL 43,040/43,040 torus leaves (default)
    t_anc = time.time()
    anc_tasks = [(i, meta, anc) for i, anc in enumerate(geom["anchors"])]
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(4, args.workers)) as ex:
        live_anchors = list(ex.map(_build_anchor_256_singlepass, anc_tasks))

    # Verify exact inter-anchor integer handoffs and full tiling counts
    validate_anchor_handoffs([(la["N"], la["cont_range"][1]) for la in live_anchors])
    total_leaves = 0
    total_cont = 0
    for i, la in enumerate(live_anchors):
        stored_a = cert["anchors"][i]
        require(la["core_nnz"] == stored_a["core_nnz"], f"Anchor {i} core_nnz mismatch")
        require(la["cont_leaves_count"] == stored_a["cont_leaves_count"], f"Anchor {i} cont count mismatch")
        require(arb(la["euler_l1_upper"]).overlaps(arb(stored_a["euler_l1_upper"])), f"Anchor {i} Euler L1 mismatch")
        total_leaves += len(geom["anchors"][i]["torus_leaves"])
        total_cont += la["cont_leaves_count"]
    require(total_leaves == 43040 and total_cont == 41, f"Unexpected leaf totals: {total_leaves}, {total_cont}")

    # Partition torus leaves grouped by right-factor key (deps[2], ms[2], deps[3], ms[3]) for bit-exact factored 256-bit Arb replay
    t_leaves_start = time.time()
    leaf_tasks = []
    selected_count = 0
    for i, anc in enumerate(geom["anchors"]):
        leaves = anc["torus_leaves"]
        if full_leaves_mode:
            idxs = list(range(len(leaves)))
        else:
            # 100 strategic leaves per anchor: global min leaf + deepest leaves + evenly stratified coverage
            gmin = int(cert["anchors"][i]["min_leaf_index"])
            by_depth = sorted(range(len(leaves)), key=lambda k: (-sum(leaves[k][0]), k))
            chosen = {gmin}
            for k in by_depth[:50]:
                chosen.add(k)
            step = max(1, len(leaves) // 50)
            for k in range(0, len(leaves), step):
                if len(chosen) >= 100:
                    break
                chosen.add(k)
            idxs = sorted(chosen)
        selected_count += len(idxs)
        by_rkey: dict[tuple, list] = {}
        for k in idxs:
            deps, ms = leaves[k][0], leaves[k][1]
            rk = (deps[2], ms[2], deps[3], ms[3])
            by_rkey.setdefault(rk, []).append((k, deps, ms))
        target_chunk = 1800 if full_leaves_mode else max(25, len(idxs) // max(1, args.workers) + 1)
        cur = []
        for rk in sorted(by_rkey):
            cur.extend(by_rkey[rk])
            if len(cur) >= target_chunk:
                leaf_tasks.append((i, cur))
                cur = []
        if cur:
            leaf_tasks.append((i, cur))

    live_leaf_mins: dict[int, arb] = {}
    live_leaf_min_idxs: dict[int, int] = {}
    live_leaf_counts: dict[int, int] = {0: 0, 1: 0, 2: 0, 3: 0}
    fl_str = rat(Q(1, 10 ** 6)).str(40, more=True)
    with concurrent.futures.ProcessPoolExecutor(
        max_workers=args.workers,
        initializer=_init_leaf_worker,
        initargs=(live_anchors, fl_str),
    ) as ex:
        for res in ex.map(_verify_factored_leaf_chunk, leaf_tasks):
            aidx = res["anchor_idx"]
            live_leaf_counts[aidx] += int(res["checked"])
            mlb = arb(res["min_lb_str"]).lower()
            if aidx not in live_leaf_mins or bool(mlb < live_leaf_mins[aidx]):
                live_leaf_mins[aidx] = mlb
                live_leaf_min_idxs[aidx] = int(res["min_idx"])
    t_leaves_s = time.time() - t_leaves_start

    # Confirm per-anchor counts, stored global min match, and bit-exact direct eval_single_torus_leaf_256 agreement on all 4 global min leaves
    for i in range(4):
        expected_n = len(geom["anchors"][i]["torus_leaves"])
        if full_leaves_mode:
            require(live_leaf_counts[i] == expected_n, f"Anchor {i} verified leaf count mismatch: {live_leaf_counts[i]} != {expected_n}")
        stored_min = arb(cert["anchors"][i]["min_net_lb_lower"]).lower()
        stored_idx = int(cert["anchors"][i]["min_leaf_index"])
        require(live_leaf_min_idxs[i] == stored_idx, f"Anchor {i} global min leaf index mismatch: {live_leaf_min_idxs[i]} != {stored_idx}")
        require(bool(live_leaf_mins[i] > rat(Q(1, 10 ** 6))), f"Anchor {i} live leaf min <= 1e-6")
        require(bool(abs(live_leaf_mins[i] - stored_min) < arb("1e-12")), f"Anchor {i} global min leaf mismatch: live={live_leaf_mins[i]} vs stored={stored_min}")
        # Direct unfactored cross-check on each anchor's global min leaf
        la = live_anchors[i]
        kcut_i = tuple(la["kcut"])
        sh_i = tuple(2 * k + 1 for k in kcut_i)
        sL_i, sR_i = sh_i[0] * sh_i[1], sh_i[2] * sh_i[3]
        cmat_i = arb_mat([[arb(la["_core_strs"][r * sR_i + c]) for c in range(sR_i)] for r in range(sL_i)])
        m4_i = [arb(s) for s in la["_m4_strs"]]
        eps_i = arb(la["_eps_tail_str"])
        d_min, m_min = geom["anchors"][i]["torus_leaves"][stored_idx][:2]
        direct_lb = eval_single_torus_leaf_256(cmat_i, kcut_i, sR_i, m4_i, eps_i, d_min, m_min)
        require(bool(abs(direct_lb - live_leaf_mins[i]) < arb("1e-35")), f"Anchor {i} factored vs direct leaf mismatch")

    total_checked_leaves = sum(live_leaf_counts.values())
    if full_leaves_mode:
        require(total_checked_leaves == 43040, f"Expected 43,040 checked leaves, got {total_checked_leaves}")
    mode_str = f"ALL {total_checked_leaves}/43,040" if full_leaves_mode else f"{total_checked_leaves} strategic (--sample-leaves)"
    print(
        f"Stage 5 OK: 4/4 anchors rebuilt in 256-bit Arb (Euler L1 < 0.0590, 43,040-leaf exact tilings 0 holes/overlaps, "
        f"41/41 cont leaves + inf branch H=4,000,000, {mode_str} torus leaves certified in {t_leaves_s:.2f}s, total Stage 5 {time.time()-t_anc:.2f}s)",
        flush=True,
    )
    for i in range(4):
        print(
            f"  [Anchor {i}] leaves_verified={live_leaf_counts[i]}/{len(geom['anchors'][i]['torus_leaves'])} "
            f"min_leaf=#{live_leaf_min_idxs[i]} min_net_lb>={live_leaf_mins[i].str(16)}",
            flush=True,
        )

    # Stage 6: Certificate <-> Lean <-> MANUSCRIPT.md / README.md / cert_19_125_256.json parity
    manuscript_text = (BUNDLE_ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
    readme_text = (BUNDLE_ROOT / "README.md").read_text(encoding="utf-8")
    lean_text = (BUNDLE_ROOT / "lean" / "RiemannDBNV2.lean").read_text(encoding="utf-8")
    cert_text = (BUNDLE_ROOT / "certs" / "cert_19_125_256.json").read_text(encoding="utf-8")
    verify_manuscript_and_lean_parity(
        manuscript_text, readme_text, lean_text, cert_text, cert, live_hl, live_sep_min, live_anchors, live_leaf_mins
    )
    print("Stage 6 OK: Certificate-to-Lean exact list parity (18/18 margins), headline parity in MANUSCRIPT.md/README.md, and citation guards across MANUSCRIPT.md/README.md/cert_19_125_256.json", flush=True)

    # Stage 7: 15/15 genuine planted Python/Arb negative controls
    a0 = live_anchors[0]
    kcut0 = tuple(a0["kcut"])
    sh0 = tuple(2 * k + 1 for k in kcut0)
    sL0, sR0 = sh0[0] * sh0[1], sh0[2] * sh0[3]
    cmat0 = arb_mat([[arb(a0["_core_strs"][i * sR0 + j]) for j in range(sR0)] for i in range(sL0)])
    m4_0 = [arb(s) for s in a0["_m4_strs"]]
    eps_0 = arb(a0["_eps_tail_str"])
    n_ctrl = stage7_planted_python_controls(
        geom, sep, cert, live_hl, live_sep_min, live_anchors, live_leaf_mins,
        manuscript_text, readme_text, lean_text, cert_text, cmat0, kcut0, sR0, m4_0, eps_0,
    )
    print(f"Stage 7 OK: PLANTED_PYTHON_CONTROLS_REJECTED_OK ({n_ctrl}/{n_ctrl})", flush=True)

    # Stage 8: Live Lean 4.34.1 (unless --skip-lean)
    if args.skip_lean:
        snap_after = snapshot_tree(BUNDLE_ROOT)
        require(snap_after == snap_before, "Bundle directory was modified during verification!")
        print(f"ZERO_WRITE_CHECK_OK (0 files created/modified in bundle; elapsed {time.time()-t_start:.2f}s)", flush=True)
        if full_leaves_mode:
            print("PYTHON_STAGES_PASSED (43,040/43,040 torus leaves verified; Lean skipped via --skip-lean)", flush=True)
        else:
            print("SAMPLE_LEAVES_PYTHON_PASSED (400/43,040 torus leaves via --sample-leaves; Lean skipped via --skip-lean)", flush=True)
        return

    stage8_live_lean(BUNDLE_ROOT, cli_lean=args.lean)
    snap_after = snapshot_tree(BUNDLE_ROOT)
    require(snap_after == snap_before, "Bundle directory was modified during verification!")
    print(f"ZERO_WRITE_CHECK_OK (0 files created/modified in bundle; elapsed {time.time()-t_start:.2f}s)", flush=True)
    if full_leaves_mode:
        print("ALL_BUNDLE_CHECKS_PASSED", flush=True)
    else:
        print("SAMPLE_LEAVES_CHECKS_PASSED (only 400/43,040 torus leaves replayed via --sample-leaves; omit flag for full 43,040/43,040 certification)", flush=True)


if __name__ == "__main__":
    try:
        main()
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
