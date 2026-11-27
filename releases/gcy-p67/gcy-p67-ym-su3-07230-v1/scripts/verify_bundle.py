#!/usr/bin/env python3
"""
Standalone Offline Zero-Assert Verifier for `gcy-p67-ym-su3-07230-v1`
=====================================================================
100% self-contained, zero Python `assert` statements (AST-checked live; identical
behavior under `python -I` and `python -O -I`), and writes ZERO files into the
unpacked bundle directory (all Lean and Rust compilations occur in OS temp dirs).

Verification stages:
  Gate 0 (Integrity): Zero-`assert` AST check, exact 13-file disk manifest, bit-exact
         SHA-256 verification of all 12 sealed files in `SHA256SUMS.txt`, and static
         Lean escape-token & 30-target declaration check.
  Gate 1 (4D SU(3), 256-bit Arb): Positive 48-class rational PF weight validation,
         live 4D TM4 corner & phase cross-check, exact 6x6 `fmpq_mat` `S-P_1 @ 0.6720`,
         `S-P_{150}` iso `@ 0.7110`, `S-P_{150}` PF + `SC_Lip @ 0.7200`, `S-P_{100}` &
         `S-P_{150}` PF + full-block M-matrix `s_full` + Two-Scale `GI` & `UNR_M`
         `@ 0.7230`, and live `0.7240` saturation failure (plus raw upstream parallel
         4D TM4 box re-derivation when `--recompute-boxes` is supplied).
  Gate 2 (4D SU(2), 256-bit Arb): Positive 48-class rational PF weight validation,
         live fine-grid 256-bit Arb coupling replay at `0.5325` and `SC_Lip` at `0.5305`
         (all 6 raw couplings re-derived with `--recompute-boxes`), `SE-P_{150}` PF `@ 0.5085` (-22.2%),
         `SC_Lip @ 0.5305`, `SE-P_{100}` & `SE-P_{150}` PF + full-block M-matrix
         `s_full` + Two-Scale `GI` & `UNR_M @ 0.5325`, and live `0.5330` failure.
  Gate 3 (4D Cluster `c(6..20)` & `FP`/`KP` Witnesses, 256-bit Arb): Live exhaustive
         4D DFS on `c(6..12)` (`c(6)=4, c(10)=60, c(11)=66, c(12)=320`), exact `c(18..20)`
         class total verification (`63,216`, `88,426`, `456,960`), live vertex-link audit
         of self-pinched `c(18)` class `576`, and live 256-bit Arb Bars-Green Toeplitz
         verification of explicit `KP` witnesses at `beta_kp` PLUS explicit `FP` pass and
         live `KP` failure at the certified `FP` witness `beta_fp` across all 12 benchmarks
         (`c(18..20)` x `U(1), SU(2), SU(3), SU(4)`). With `--run-rust-c20`, compiles
         `src/dfs_c20.rs` via `rustc -O` in a temp directory and replays 3-way `c(6..17)`
         and `sym-b2` `c(18..20)` live.
  Gate 4 ((2 x 2) x infty SU(2) Transfer Matrix): Live `T_x, T_y, R_{xy}` symmetries
         (< 1e-14), live 10/10 16-digit `8-6j == finite-m-sum` (< 1e-13), live
         16-subsector 256-bit Arb Sylvester LDL^T + Weyl brackets at `beta = 1/2`
         (and `beta in {1, 3/2, 2}` with `--recompute-boxes`), plus full audit of
         `data/transfer_2x2_cert.json`.
  Gate 5 (Clean-Room Haar MC): Zero-shared-code live Haar-SU(3) at `0.7230` (`all_I`,
         `anti_1_5I`, `rot90_1_5I`, `all_pi3`) and live Haar-S^3 at `0.5325`, confirming
         `MC < Arb` on every bound (`--mc-samples`, default `200000`; `2500000` for raw baseline).
  Gate 6 (Structured Parity): Exact title equality (`MANUSCRIPT.md:1 == README.md:1`),
         global headline mutation guards, and strict outward-rounded table parity across
         Tables 3.1, 3.2, 4.1, 4.2, and 5.1 against live 256-bit Arb & `data/*.json`.
  Gate 7 (Planted Python Controls): 16/16 isolated `python -B -O -I` planted negative
         controls rejected at exact labeled checks (`exit = 1`).
  Gate 8 (Lean 4.34.1): Pinned Lean `4.34.1` compilation (`-DwarningAsError=true`),
         `trustLevel = 0` kernel replay (`CheckReplay.lean`, 30/30 all-quantified
         theorems, 362 constants, 0 `Classical.choice`), and 9/9 planted Lean controls
         refuted (`exit != 0`). Pass `--skip-lean` to skip Gate 8.

Author: Sonny
"""
from __future__ import annotations

import os
import sys

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

sys.dont_write_bytecode = True
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
import ast
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction as Q
import functools
import hashlib
import heapq
import itertools
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
import numpy as np
from scipy.optimize import linprog
from flint import arb, arb_mat, ctx, fmpq, fmpq_mat

ctx.prec = 256

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
LEAN_DIR = ROOT / "lean"
SRC_DIR = ROOT / "src"
EXPECTED_LEAN_VERSION = "4.34.1"

EXPECTED_SEALED_FILES = {
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "data/cluster_c18_c20_cert.json",
    "data/su2_weighted_pf_cert.json",
    "data/su3_weighted_pf_cert.json",
    "data/transfer_2x2_cert.json",
    "lean/CheckReplay.lean",
    "lean/YMWaveKCertified.lean",
    "lean/YMWaveKCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
    "src/dfs_c20.rs",
}
EXPECTED_BUNDLE_FILES = EXPECTED_SEALED_FILES | {"SHA256SUMS.txt"}

LEAN_MODULE = "YMWaveKCertified"
LEAN_TARGET_SHORT = [
    "torus_root_weight_classification",
    "su3_root_block_4x4_spectral_bound",
    "su3_traceless_trace_norm_8_9",
    "lagrange_trace_projection_bound",
    "schur_complement_column_sum_identity",
    "gershgorin_bakry_emery_block_curvature",
    "m_matrix_weighted_glauber_contraction",
    "self_adjoint_pow2_cauchy_schwarz_contraction",
    "overlapping_block_one_step_weighted_contraction",
    "overlapping_block_neumann_geometric_identity",
    "overlapping_block_poincare_volume_cancel",
    "two_scale_variance_complete_combiner",
    "sclip_neumann_perturbation_contraction",
    "transfer_matrix_weyl_two_sided_gap",
    "su3_hermitian_skew_8_9_bound",
    "su3_shifted_root_block_4x4_bound",
    "su3_pythagorean_coupled_hs_bound",
    "cd_k8_lichnerowicz_poincare_boost",
    "adaptive_cover_max_bound",
    "m_matrix_neumann_partial_sum_identity",
    "forbidden_set_disjoint_partition_count",
    "su2_holder_cross_moment_and_fp_tail_monotone",
    "weighted_pf_dobrushin_norm_and_iterated_decay",
    "nonuniform_cover_weighted_glauber_and_poincare_cancel",
    "su3_six_staple_self_hessian_linearization_and_simplex_cap",
    "su3_six_staple_gradient_normal_operator_bound",
    "orbit_holley_stroock_poincare_dominance",
    "orbit_weighted_b2_disjoint_partition_count",
    "multi_order_fp_tail_extraction_and_self_pinch_bound",
    "four_plaquette_checkerboard_triangle_weyl_bound",
]
LEAN_TARGETS = [f"{LEAN_MODULE}.{nm}" for nm in LEAN_TARGET_SHORT]

EXPECTED_BUNDLE_DIRS = {"data", "lean", "scripts", "src"}

EXPECTED_LEAN_LOCAL_DEF_COUNT = 62
PINNED_LEAN_HELPER_DEF_SHA256 = "5b224a3ea19df29880379bd29a6687ad4400d8d7d6d6d6848157069880e67dfe"
EXPECTED_LEAN_PROPEXT_ONLY = {"YMWaveKCertified.adaptive_cover_max_bound"}

EXPECTED_LEAN_TYPE_SHA256 = {
    "YMWaveKCertified.torus_root_weight_classification": "265425c6ff6e36738dd56d00628b6adacd00c397a36bfa3817d20defc8eb503b",
    "YMWaveKCertified.su3_root_block_4x4_spectral_bound": "f0f4358324902497834b6f9372048050aec92863d69186613a7ca89e50100e9f",
    "YMWaveKCertified.su3_traceless_trace_norm_8_9": "a7e89319b73b4caba43bb55e167c4cd1bdde3692bba3ffeb7a87699ff0aa011a",
    "YMWaveKCertified.lagrange_trace_projection_bound": "a1c19ecea06e7502a34346ef252d9ced2b21d2079a1e5ef820b7cfdbcaadc054",
    "YMWaveKCertified.schur_complement_column_sum_identity": "f6c14786d968ea3575f7595809a6d723c6ff09fbc63898cb162bc662219dc7e6",
    "YMWaveKCertified.gershgorin_bakry_emery_block_curvature": "538d22f863b799fe5129c1b1f1cc47d74bd904b540355997da14135e4d7d29a2",
    "YMWaveKCertified.m_matrix_weighted_glauber_contraction": "4fd021c4c3accbf511e19f32b3855522c46a640c7cf8201f1706f695712e91ff",
    "YMWaveKCertified.self_adjoint_pow2_cauchy_schwarz_contraction": "3d0b24cd32baca0e3ed27e8059a632afc2402331b9048b64fc1e971a8ad4331a",
    "YMWaveKCertified.overlapping_block_one_step_weighted_contraction": "fa95d2eef974d874b427512d00bc910777dc9010bc5060c4c47ea41286454785",
    "YMWaveKCertified.overlapping_block_neumann_geometric_identity": "be9712f043d0ef76b0cb18f1c7325db1a4fce1055e25337d0c2faab2e771dce3",
    "YMWaveKCertified.overlapping_block_poincare_volume_cancel": "e6a160a25a9cb088c48af395f265f3e12fff344ff5e32e212f5e7d16e989acc4",
    "YMWaveKCertified.two_scale_variance_complete_combiner": "8d4723d748f083f15c38589be3bdcf30fd99b6a527dcf1921792d9538d6df5ed",
    "YMWaveKCertified.sclip_neumann_perturbation_contraction": "28214d562e622130dd4eed66f68a99ed07901e6a03d3a5036143dbfcbbfddf2b",
    "YMWaveKCertified.transfer_matrix_weyl_two_sided_gap": "08412c8bcc49d2b10df95edba54d436892d10286559efe46ef2531f0c439d9df",
    "YMWaveKCertified.su3_hermitian_skew_8_9_bound": "23b2eac980c55afbabf4024bbc4b0efe40bd0196dcf82882c7f75bb1862dcf3f",
    "YMWaveKCertified.su3_shifted_root_block_4x4_bound": "75fc12ea6786afc3ea1cc1a3a4a629768ea47e3725a0cdf25210d5b8253ebdba",
    "YMWaveKCertified.su3_pythagorean_coupled_hs_bound": "31e2893df77f6c6e75418625bc535191d777b035a6680b3fbcc883844a97f253",
    "YMWaveKCertified.cd_k8_lichnerowicz_poincare_boost": "eb9860651cf028cc364fb3ea1aca028055381a9ad18c639ff9c6382e1b1ba250",
    "YMWaveKCertified.adaptive_cover_max_bound": "0a198ab82bdec6fd34917bf4194d5c00ad25cc2337d1bb6895006f72ef6acd2b",
    "YMWaveKCertified.m_matrix_neumann_partial_sum_identity": "9950c4aef7bf09677334bbe7b33b0d10d8bdc9af3dba12ced424aec2367534cf",
    "YMWaveKCertified.forbidden_set_disjoint_partition_count": "231d7c00c906db41acf9d80b5b44a11557c035f1595c1f2180a618b491cb6f3f",
    "YMWaveKCertified.su2_holder_cross_moment_and_fp_tail_monotone": "337971ef4d61c3475b7406b3f07df4472eb84dd1d2ec1406da6ec9c649ae1ea2",
    "YMWaveKCertified.weighted_pf_dobrushin_norm_and_iterated_decay": "78e937df9ed4c8a64bd81e6cd9be2a215ba5fd98f218b1bcc982faaa37928e10",
    "YMWaveKCertified.nonuniform_cover_weighted_glauber_and_poincare_cancel": "c4f8a7e748d957a24c62d32870115645ccb635a6af20b40dab2b397e0a2edb36",
    "YMWaveKCertified.su3_six_staple_self_hessian_linearization_and_simplex_cap": "5c9bce78f96dbf4b024969a9960f79f475e2d816e722b7638da936ff168f25a8",
    "YMWaveKCertified.su3_six_staple_gradient_normal_operator_bound": "49f5b68409261be066fb0335c4a8fbdc9f8cb1e3eca622dfd654212574f19a9a",
    "YMWaveKCertified.orbit_holley_stroock_poincare_dominance": "e9b7a00a0ec19858d29ced1c17ea7db8a2967ca973ac63a6d5aa5ca6c2c2937f",
    "YMWaveKCertified.orbit_weighted_b2_disjoint_partition_count": "1bfd5edd2608b03a903e80bf25e80a8fffb2ace0bf7764b8c63df1cb76d7e309",
    "YMWaveKCertified.multi_order_fp_tail_extraction_and_self_pinch_bound": "b73b5d6328132f71ce5b705f01a033fc23959ba4dfb1fe0b7c64f86143ddcd42",
    "YMWaveKCertified.four_plaquette_checkerboard_triangle_weyl_bound": "f7253fcbc7ee03afd74c506621d72cda0efcdc027307056ec07a2646e4c22ee5",
}

SU3_SP1_BETA = "6720/10000"
SU3_ISO150_BETA = "7110/10000"
SU3_SCLIP_BETA = "7200/10000"
SU3_HEADLINE_BETA = "7230/10000"


class VerificationError(RuntimeError):
    """Explicit runtime verification failure (never disabled under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def validate_positive_weights(w_nums: list[int], w_den: int, label: str) -> list[tuple[int, int]]:
    require(isinstance(w_den, int) and w_den > 0, f"{label}: non-positive weight denominator {w_den}")
    require(isinstance(w_nums, list) and len(w_nums) == 48, f"{label}: expected 48 positive weights")
    for idx, num in enumerate(w_nums):
        require(isinstance(num, int) and num > 0, f"{label}: non-positive weight entry w[{idx}]={num}")
    return [(int(n), int(w_den)) for n in w_nums]


# =============================================================================
# GATE 0: ZERO-ASSERT AST CHECK, 13-FILE MANIFEST, SHA-256, & STATIC LEAN AUDIT
# =============================================================================
def check_zero_asserts() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    n_assert = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
    require(n_assert == 0, f"Forbidden assert statement count in verify_bundle.py: {n_assert}")


def check_manifest_and_sha256() -> int:
    disk_files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_file()}
    disk_dirs = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_dir()}
    unexpected_dirs = sorted(disk_dirs - EXPECTED_BUNDLE_DIRS)
    unexpected = sorted(disk_files - EXPECTED_BUNDLE_FILES)
    missing = sorted(EXPECTED_BUNDLE_FILES - disk_files)
    require(not unexpected_dirs, f"Unexpected directories on disk in bundle root: {unexpected_dirs}")
    require(not unexpected, f"Unexpected files on disk in bundle root: {unexpected}")
    require(not missing, f"Missing required bundle files on disk: {missing}")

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
    lean_src = (LEAN_DIR / f"{LEAN_MODULE}.lean").read_text(encoding="utf-8")
    escape_rx = re.compile(r"\bsorry\b|\badmit\b|native_decide|ofReduceBool|implemented_by|@\[extern|\baxiom\b|\bunsafe\b")
    m_esc = escape_rx.search(lean_src)
    require(m_esc is None, f"Forbidden Lean proof-escape token detected in {LEAN_MODULE}.lean: {m_esc.group(0) if m_esc else ''}")
    for nm in LEAN_TARGET_SHORT:
        require(
            re.search(rf"^theorem\s+{re.escape(nm)}\b", lean_src, re.M) is not None,
            f"Missing target Lean theorem declaration: {nm}",
        )


# =============================================================================
# SHARED ARB & EXACT 4D TORUS GEOMETRY HELPERS
# =============================================================================
REL_NAMES = ["self_partner", "adj_tri", "adj_opp", "disj_par", "disj_half", "disj_skew"]

K_EDGES = []
K_ADJ = {i: [] for i in range(8)}
for _i in range(8):
    for _j in range(_i + 1, 8):
        if _i // 2 != _j // 2:
            K_EDGES.append((_i, _j))
            K_ADJ[_i].append(_j)
            K_ADJ[_j].append(_i)
require(len(K_EDGES) == 24 and all(len(K_ADJ[i]) == 6 for i in range(8)), "K_{2,2,2,2} graph invalid")

A_SETS = {
    0: {(0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
    1: {(1, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (0, 1, 1, 1)},
    2: {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
    3: {(0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
}

CORNERS_16 = list(itertools.product((-1, 1), repeat=4))
FACT = [math.factorial(k) for k in range(200)]


def A(q_str: str) -> arb:
    if q_str in ("log 4", "log4"):
        return arb(4).log()
    q = Q(q_str)
    return arb(fmpq(q.numerator, q.denominator))


def arb_abs_ub(x: arb) -> arb:
    require(x.is_finite(), f"Non-finite Arb value: {x}")
    return arb((abs(x.mid()) + x.rad()).upper())


def arb_cabs_ub(xr: arb, xi: arb) -> arb:
    ar = arb_abs_ub(xr)
    ai = arb_abs_ub(xi)
    return arb((ar * ar + ai * ai).sqrt().upper())


def upper_fmpq(x: arb, denom: int = 10_000_000) -> fmpq:
    require(x.is_finite(), f"Non-finite Arb in upper_fmpq: {x}")
    u_f = float(x.upper())
    num = math.ceil(u_f * denom)
    if num <= 0:
        num = 1
    q = fmpq(num, denom)
    while not bool(arb(q) >= x):
        num += 1
        q = fmpq(num, denom)
    return q


def In_arb(n: int, x: arb, terms: int = 85) -> arb:
    n = abs(n)
    neg = bool(x < 0)
    xa = -x if neg else x
    if bool(xa == 0):
        return arb(1) if n == 0 else arb(0)
    hx = xa / 2
    hx2 = hx * hx
    term = (hx ** n) / arb(math.factorial(n))
    s = term
    for k in range(1, terms):
        term = term * hx2 / (k * (k + n))
        s += term
    ratio = hx2 / (terms * (terms + n))
    require(bool(ratio < arb(1) / 2), f"In_arb tail ratio >= 1/2: {ratio}")
    tail = abs(term) * ratio / (1 - ratio) * 2
    res = s + arb(0, tail)
    return -res if (neg and (n % 2 == 1)) else res


def shift(v, mu, sgn, n):
    lst = list(v)
    lst[mu] = (lst[mu] + sgn) % n
    return tuple(lst)


def edge_endpoints(e, n):
    v, mu = e
    return v, shift(v, mu, 1, n)


def vertex_star(v, n):
    return [((v, mu) if s == 1 else (shift(v, mu, -1, n), mu)) for mu in range(4) for s in (1, -1)]


def plaquettes_of_edge(e, n):
    v, mu = e
    vp = shift(v, mu, 1, n)
    res = []
    for nu in range(4):
        if nu == mu:
            continue
        v_nu = shift(v, nu, 1, n)
        res.append(tuple(sorted([(v, mu), (vp, nu), (v_nu, mu), (v, nu)])))
        v_m = shift(v, nu, -1, n)
        vp_m = shift(vp, nu, -1, n)
        res.append(tuple(sorted([(v, mu), (vp_m, nu), (v_m, mu), (v_m, nu)])))
    return res


def in_Vcode(v) -> bool:
    return all(x % 2 == 0 for x in v) or all(x % 2 == 1 for x in v)


def in_SE(e, n) -> bool:
    u, v = edge_endpoints(e, n)
    return (not in_Vcode(u)) and (not in_Vcode(v))


def in_U_star(e) -> bool:
    return tuple(c % 2 for c in e[0]) in A_SETS[e[1]]


def edge_type_24(e):
    v, mu = e
    return (v[0] % 2, v[1] % 2, v[2] % 2, v[3] % 2, mu)


def two_scale_global_gap_arb(rho_ab: arb, rho_b: arb, lam_ab: arb) -> arb:
    require(bool(rho_ab > 0) and bool(rho_b > 0) and bool(lam_ab >= 0), "Two-Scale gap requires positive rho_A, rho_B")
    g = lam_ab / rho_ab
    g2 = g * g
    a_term = rho_ab * (arb(1) + g2)
    disc = (a_term - rho_b) ** 2 + arb(4) * rho_ab * rho_b * g2
    res = (arb(2) * rho_ab * rho_b) / (a_term + rho_b + disc.sqrt())
    require(bool(res > 0), "Two-Scale global gap not strictly positive")
    return res


def certify_branching_B_arb(eps: arb, kappa: arb, mu: arb, m_min: int = 4) -> arb:
    a_star = eps * (-m_min * kappa).exp()
    eps_f = float(eps.upper()); kap_f = float(kappa.lower()); mu_f = float(mu.upper()); a_f = float(a_star.upper())
    B_f = 1e-12
    for _ in range(250):
        al_f = kap_f - mu_f - B_f - math.log1p(B_f)
        require(al_f > 0.0, "Branching alpha <= 0")
        val = math.exp(a_f) * eps_f * math.exp(-al_f * m_min) / (1.0 + B_f)
        B_new = math.expm1(val) * 1.0005 + 1e-12
        if abs(B_new - B_f) < 1e-13 * max(1.0, B_f):
            B_f = B_new
            break
        B_f = B_new
        require(B_f < 1.0, "Branching B >= 1")
    B_q = upper_fmpq(arb(B_f * 1.002), 100_000_000)
    B = arb(B_q)
    alpha = kappa - mu - B - (1 + B).log()
    require(bool(alpha > 0), "Branching certified alpha <= 0")
    require(bool(a_star.exp() * eps * (-alpha * m_min).exp() / (1 + B) < (1 + B).log()), "Branching inequality failed")
    return B


def omega_S_exact_arb(kappa_p: arb, eta: arb, m_min: int = 6) -> arb:
    alpha = kappa_p - eta
    require(bool(alpha > 0), "omega_S alpha <= 0")
    N_cut = max(12, int(math.ceil(float((arb(1) / 3 + arb(1) / (alpha.exp() - 1)).upper()))) + 2)
    require(bool(arb(3 * (N_cut + 1) - 1) <= arb(3 * N_cut - 1) * alpha.exp()), "omega_S cutoff invalid")
    best = arb(0)
    for m in range(m_min, N_cut + 1):
        v = arb(min(3 * m, (m * m) // 4) - 1) * (eta * (m - 1) - kappa_p * m).exp()
        if float(v.upper()) > float(best.upper()):
            best = arb(v.upper())
    return best


def omega_S_int_exact_arb(kappa_p: arb, m_min: int = 6) -> arb:
    N_cut = max(m_min, int(math.ceil(float((arb(2) + arb(1) / (kappa_p.exp() - 1)).upper()))) + 2)
    require(bool(arb(N_cut - 1) <= arb(N_cut - 2) * kappa_p.exp()), "omega_S_int cutoff invalid")
    best = arb(0)
    for m in range(m_min, N_cut + 1):
        v = arb(m - 2) * (-kappa_p * m).exp()
        if float(v.upper()) > float(best.upper()):
            best = arb(v.upper())
    return best


def omega_SE_int_exact_arb(kappa: arb, m_min: int = 4) -> arb:
    cut = arb(2) + arb(1) / (kappa.exp() - 1)
    N_cut = max(m_min + 2, int(math.ceil(float(cut.upper()))) + 2)
    require(bool(arb(N_cut - 1) <= arb(N_cut - 2) * kappa.exp()), "omega_SE_int cutoff invalid")
    best = arb(0)
    for m in range(m_min, N_cut + 1):
        v = arb(m - 2) * (-kappa * m).exp()
        if float(v.upper()) > float(best.upper()):
            best = arb(v.upper())
    return best


def omega_SE_out_exact_arb(kappa: arb, eta: arb, m_min: int = 4) -> arb:
    alpha = kappa - eta
    require(bool(alpha > 0), "omega_SE_out alpha <= 0")
    N_cut = max(16, int(math.ceil(float((arb(1) / 4 + arb(1) / (alpha.exp() - 1)).upper()))) + 2)
    require(bool(arb(4 * (N_cut + 1) - 1) <= arb(4 * N_cut - 1) * alpha.exp()), "omega_SE_out cutoff invalid")
    best = arb(0)
    for m in range(m_min, N_cut + 1):
        v = arb(min(4 * m, (m * m) // 4) - 1) * (eta * (m - 1) - kappa * m).exp()
        if float(v.upper()) > float(best.upper()):
            best = arb(v.upper())
    return best


# =============================================================================
# GATE 1: 4D SU(3) 6-STAPLE ALIGNMENT TM4 + 48-CLASS WEIGHTED PF + M-MATRIX
# =============================================================================
P_T_2D = [[(arb(1) / 3 if (a // 3 == b // 3) else arb(0)) for b in range(6)] for a in range(6)]
DELTA_23_VERTS = [(2, 1, 0), (2, 0, 1), (1, 2, 0), (0, 2, 1), (1, 0, 2), (0, 1, 2)]


def make_alpha_projectors_np(alpha: float):
    ca, sa = math.cos(alpha), math.sin(alpha)
    v = np.array([ca, ca, ca, -sa, -sa, -sa], dtype=float) / math.sqrt(3.0)
    PT = np.outer(v, v)
    PK = np.zeros((6, 6), dtype=float)
    for k in range(3):
        PK[k, k] = sa * sa
        PK[k + 3, k + 3] = ca * ca
        PK[k, k + 3] = PK[k + 3, k] = sa * ca
    return PT, PK


def make_alpha_projectors_arb(ca: arb, sa: arb):
    v = [ca, ca, ca, -sa, -sa, -sa]
    PT = [[(v[a] * v[b]) / 3 for b in range(6)] for a in range(6)]
    PK = [[arb(0)] * 6 for _ in range(6)]
    s2 = sa * sa; c2 = ca * ca; sc = sa * ca
    for k in range(3):
        PK[k][k] = s2
        PK[k + 3][k + 3] = c2
        PK[k][k + 3] = PK[k + 3][k] = sc
    return PT, PK


def build_precompiled_schur_tables(Lmax: int = 11, Qmax: int = 6):
    def poly_mul(p1, p2):
        out = defaultdict(Q)
        for (a1, b1, c1), v1 in p1.items():
            for (a2, b2, c2), v2 in p2.items():
                out[(a1 + a2, b1 + b2, c1 + c2)] += v1 * v2
        return {k: v for k, v in out.items() if v != 0}

    def poly_add(p1, p2, scale=Q(1)):
        out = defaultdict(Q, p1)
        for k, v in p2.items():
            out[k] += scale * v
        return {k: v for k, v in out.items() if v != 0}

    h = [{(0, 0, 0): Q(1)}]
    e1_p = {(1, 0, 0): Q(1)}; e2_p = {(0, 1, 0): Q(1)}; e3_p = {(0, 0, 1): Q(1)}
    for k in range(1, Lmax + 2):
        pk = poly_mul(e1_p, h[k - 1])
        if k >= 2:
            pk = poly_add(pk, poly_mul(e2_p, h[k - 2]), Q(-1))
        if k >= 3:
            pk = poly_add(pk, poly_mul(e3_p, h[k - 3]), Q(1))
        h.append(pk)

    fact = [math.factorial(k) for k in range(Lmax + Qmax + 5)]
    s_cache = {}
    for l1 in range(2, Lmax + 1):
        for l2 in range(1, l1):
            for l3 in range(0, l2):
                a, b, c = l1 - 2, l2 - 1, l3
                p, r = a - c, b - c
                sp = poly_mul(h[p], h[r])
                if r >= 1:
                    sp = poly_add(sp, poly_mul(h[p + 1], h[r - 1]), Q(-1))
                if c > 0:
                    sp = {(i1, i2, i3 + c): v for (i1, i2, i3), v in sp.items()}
                s_cache[(l1, l2, l3)] = sp

    Aq_polys = []
    for q in range(Qmax + 1):
        acc = defaultdict(Q)
        for (l1, l2, l3), sp in s_cache.items():
            vand = (l1 - l2) * (l1 - l3) * (l2 - l3)
            den = fact[l1] * fact[l1 + q] * fact[l2] * fact[l2 + q] * fact[l3] * fact[l3 + q]
            coeff = Q(2 * vand, den)
            for mon, mv in sp.items():
                acc[mon] += coeff * mv
        terms = [(i1, i2, i3, arb(fmpq(v.numerator, v.denominator))) for (i1, i2, i3), v in acc.items() if v != 0]
        Aq_polys.append(terms)

    mon_set = set(); tables = []
    for terms in Aq_polys:
        forms = [defaultdict(arb) for _ in range(10)]
        for i1, i2, i3, c in terms:
            forms[0][(i1, i2, i3)] += c
            if i1 >= 1:
                forms[1][(i1 - 1, i2, i3)] += c * i1
                if i1 >= 2:
                    forms[4][(i1 - 2, i2, i3)] += c * (i1 * (i1 - 1))
                if i2 >= 1:
                    forms[5][(i1 - 1, i2 - 1, i3)] += c * (i1 * i2)
                if i3 >= 1:
                    forms[6][(i1 - 1, i2, i3 - 1)] += c * (i1 * i3)
            if i2 >= 1:
                forms[2][(i1, i2 - 1, i3)] += c * i2
                if i2 >= 2:
                    forms[7][(i1, i2 - 2, i3)] += c * (i2 * (i2 - 1))
                if i3 >= 1:
                    forms[8][(i1, i2 - 1, i3 - 1)] += c * (i2 * i3)
            if i3 >= 1:
                forms[3][(i1, i2, i3 - 1)] += c * i3
                if i3 >= 2:
                    forms[9][(i1, i2, i3 - 2)] += c * (i3 * (i3 - 1))
        for f in forms:
            mon_set.update(f.keys())
        tables.append(forms)

    mon_list = sorted(mon_set)
    mon_idx = {m: idx for idx, m in enumerate(mon_list)}
    compiled = [[[(mon_idx[m], c, arb(abs(c).upper())) for m, c in f.items() if not bool(c == 0)] for f in forms] for forms in tables]
    return mon_list, compiled


def compute_cauchy_tail_bounds(xmax_arb: arb, Lmax: int, Qmax: int, force_bad_rho: bool = False):
    Umax = xmax_arb * xmax_arb / 4
    r_e = arb(1) / 8; r_w = arb(1) / 8
    R1 = 3 * Umax + r_e; R2 = 3 * Umax * Umax + r_e; R3 = (Umax ** 3) + r_e
    Rw = (xmax_arb ** 3) / 8 + r_w
    if force_bad_rho:
        rho = arb(1)
        require(
            bool(R1 / rho + R2 / (rho * rho) + R3 / (rho ** 3) < arb(1)),
            "PLANT 2 REJECTED: Cauchy root radius rho=1 violates R1/rho + R2/rho^2 + R3/rho^3 < 1",
        )
    rho_num = 100
    while True:
        rho = arb(fmpq(rho_num, 100))
        if bool(R1 / rho + R2 / (rho * rho) + R3 / (rho ** 3) < arb(1)):
            break
        rho_num += 5
    Rw_u = arb(Rw.upper()); exp_rho = rho.exp()
    L1 = Lmax + 1
    r_step = (arb(L1 + 1) / arb(L1)) ** 6 * rho / (arb(L1 + 1) * arb(L1 + 1))
    require(bool(r_step < arb(1) / 2), f"Schur tail r_step={r_step} >= 1/2")
    part_A = arb(0)
    for q in range(Qmax + 1):
        mult = arb(1) if q == 0 else arb(2) * (Rw_u ** q)
        q_fac = arb(math.factorial(q))
        inner_l23 = (exp_rho / q_fac) ** 2 / 2
        lead_l1 = (arb(L1) ** 6) * (rho ** (L1 - 3)) / (arb(math.factorial(L1)) * arb(math.factorial(L1 + q)))
        part_A += mult * inner_l23 * lead_l1 / (1 - r_step)
    B_l1 = sum(((arb(l1) ** 6) * (rho ** (l1 - 3)) / (arb(math.factorial(l1)) ** 2) for l1 in range(2, 35)), arb(0))
    r35 = (arb(36) / arb(35)) ** 6 * rho / (arb(36) * arb(36))
    require(bool(r35 < arb(1) / 2), "Schur tail r35 >= 1/2")
    B_l1 += ((arb(35) ** 6) * (rho ** 32) / (arb(math.factorial(35)) ** 2)) / (1 - r35)
    S_all_l = B_l1 * (exp_rho ** 2) / 2
    Q1 = Qmax + 1
    r_q = Rw_u / (arb(Q1 + 1) ** 3)
    require(bool(r_q < arb(1) / 2), "Schur tail r_q >= 1/2")
    part_B = 2 * (Rw_u ** Q1) / (arb(math.factorial(Q1)) ** 3) * S_all_l / (1 - r_q)
    M_tail = arb((part_A + part_B).upper())
    return {
        "rho": float(rho.mid()), "M_tail": M_tail, "err_Z": M_tail,
        "err_Ze": M_tail / r_e, "err_Zee": 2 * M_tail / (r_e * r_e),
        "err_Zw": M_tail / r_w, "err_Zww": 2 * M_tail / (r_w * r_w), "err_Zwe": M_tail / (r_w * r_e),
    }


def arb_cholesky_spd(M_arb_list, mu: arb) -> bool:
    n = 6
    L = [[arb(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = sum((L[i][k] * L[j][k] for k in range(j)), arb(0))
            if i == j:
                val = (mu - M_arb_list[i][i]) - s
                if not bool(val > 0):
                    return False
                L[i][i] = val.sqrt()
            else:
                L[i][j] = (-M_arb_list[i][j] - s) / L[j][j]
    return True


class TM4:
    __slots__ = ("v", "g0", "g1", "g2", "g3", "r")

    def __init__(self, v: arb, g0: arb, g1: arb, g2: arb, g3: arb, r: arb):
        rad_leak = v.rad() + g0.rad() + g1.rad() + g2.rad() + g3.rad()
        self.v = arb(v.mid()); self.g0 = arb(g0.mid()); self.g1 = arb(g1.mid())
        self.g2 = arb(g2.mid()); self.g3 = arb(g3.mid())
        self.r = arb((r + rad_leak).upper())

    @staticmethod
    def const(c: arb, r: arb | None = None) -> "TM4":
        z = arb(0)
        return TM4(c, z, z, z, z, z if r is None else r)

    @staticmethod
    def var(idx: int, mid: arb, rad: arb) -> "TM4":
        g = [arb(0)] * 4; g[idx] = rad
        return TM4(mid, g[0], g[1], g[2], g[3], arb(0))

    def add(self, o: "TM4") -> "TM4":
        return TM4(self.v + o.v, self.g0 + o.g0, self.g1 + o.g1, self.g2 + o.g2, self.g3 + o.g3, self.r + o.r)

    def sub(self, o: "TM4") -> "TM4":
        return TM4(self.v - o.v, self.g0 - o.g0, self.g1 - o.g1, self.g2 - o.g2, self.g3 - o.g3, self.r + o.r)

    def scale(self, c: arb) -> "TM4":
        return TM4(c * self.v, c * self.g0, c * self.g1, c * self.g2, c * self.g3, abs(c) * self.r)

    def lin_abs(self) -> arb:
        return abs(self.g0) + abs(self.g1) + abs(self.g2) + abs(self.g3)

    def mul(self, o: "TM4") -> "TM4":
        la = self.lin_abs(); lb = o.lin_abs()
        va = abs(self.v); vb = abs(o.v)
        rem = la * lb + (va + la) * o.r + (vb + lb) * self.r + self.r * o.r
        return TM4(
            self.v * o.v,
            self.v * o.g0 + o.v * self.g0, self.v * o.g1 + o.v * self.g1,
            self.v * o.g2 + o.v * self.g2, self.v * o.g3 + o.v * self.g3, rem,
        )

    def inv(self) -> "TM4":
        a0 = self.v; L = self.lin_abs(); rho = L + self.r
        require(bool(abs(a0) > rho), "TM4.inv interval contains zero")
        q_rem = (L * L / (abs(a0) - rho) + self.r) / (abs(a0) * (abs(a0) - rho))
        ia0 = arb(1) / a0; ia02 = ia0 * ia0
        return TM4(ia0, -self.g0 * ia02, -self.g1 * ia02, -self.g2 * ia02, -self.g3 * ia02, q_rem)

    def cos_tm(self) -> "TM4":
        L = self.lin_abs(); rho = L + self.r
        c0 = self.v.cos(); s0 = self.v.sin()
        return TM4(c0, -s0 * self.g0, -s0 * self.g1, -s0 * self.g2, -s0 * self.g3, self.r + rho * rho / 2)

    def sin_tm(self) -> "TM4":
        L = self.lin_abs(); rho = L + self.r
        c0 = self.v.cos(); s0 = self.v.sin()
        return TM4(s0, c0 * self.g0, c0 * self.g1, c0 * self.g2, c0 * self.g3, self.r + rho * rho / 2)

    def eval_corner(self, s) -> arb:
        return self.v + s[0] * self.g0 + s[1] * self.g1 + s[2] * self.g2 + s[3] * self.g3


def tm_cmul(ar: TM4, ai: TM4, br: TM4, bi: TM4):
    return ar.mul(br).sub(ai.mul(bi)), ar.mul(bi).add(ai.mul(br))


TM4_ZERO = TM4.const(arb(0))
TM4_ONE = TM4.const(arb(1))


def eval_linear_tm4(mon_tms: list[TM4], items: list[tuple[int, arb, arb]]) -> TM4:
    sv = sg0 = sg1 = sg2 = sg3 = sr = arb(0)
    for idx, c, ca in items:
        t = mon_tms[idx]
        sv += c * t.v; sg0 += c * t.g0; sg1 += c * t.g1
        sg2 += c * t.g2; sg3 += c * t.g3; sr += ca * t.r
    return TM4(sv, sg0, sg1, sg2, sg3, sr)


def eval_box_tm4(mon_list, compiled, tails, x1_lo, x1_hi, x2_lo, x2_hi, x3_lo, x3_hi, p_lo, p_hi, gam: arb):
    xs = [
        TM4.var(0, (x1_lo + x1_hi) / 2, (x1_hi - x1_lo) / 2),
        TM4.var(1, (x2_lo + x2_hi) / 2, (x2_hi - x2_lo) / 2),
        TM4.var(2, (x3_lo + x3_hi) / 2, (x3_hi - x3_lo) / 2),
    ]
    phi = TM4.var(3, (p_lo + p_hi) / 2, (p_hi - p_lo) / 2)
    us = [x.mul(x).scale(arb(1) / 4) for x in xs]
    e1 = us[0].add(us[1]).add(us[2])
    e2 = us[0].mul(us[1]).add(us[0].mul(us[2])).add(us[1].mul(us[2]))
    e3 = us[0].mul(us[1]).mul(us[2])
    w_abs = xs[0].mul(xs[1]).mul(xs[2]).scale(arb(1) / 8)
    cphi = phi.cos_tm(); sphi = phi.sin_tm()
    mr = [x.mul(cphi) for x in xs]; mi = [x.mul(sphi) for x in xs]

    max_i1 = max(m[0] for m in mon_list); max_i2 = max(m[1] for m in mon_list); max_i3 = max(m[2] for m in mon_list)
    p1 = [TM4_ONE]; p2 = [TM4_ONE]; p3 = [TM4_ONE]
    for _ in range(max_i1):
        p1.append(p1[-1].mul(e1))
    for _ in range(max_i2):
        p2.append(p2[-1].mul(e2))
    for _ in range(max_i3):
        p3.append(p3[-1].mul(e3))
    p23 = {}; mon_tms = []
    for i1, i2, i3 in mon_list:
        if (i2, i3) not in p23:
            p23[(i2, i3)] = p2[i2] if i3 == 0 else (p3[i3] if i2 == 0 else p2[i2].mul(p3[i3]))
        m23 = p23[(i2, i3)]
        mon_tms.append(m23 if i1 == 0 else (p1[i1] if (i2 == 0 and i3 == 0) else p1[i1].mul(m23)))

    wp = [TM4_ONE]
    for _ in range(len(compiled)):
        wp.append(wp[-1].mul(w_abs))

    Z = TM4.const(arb(0), tails["err_Z"])
    Ze = [TM4.const(arb(0), tails["err_Ze"]) for _ in range(3)]
    Zee = [TM4.const(arb(0), tails["err_Zee"]) for _ in range(6)]
    Zw_re = TM4.const(arb(0), tails["err_Zw"]); Zw_im = TM4.const(arb(0), tails["err_Zw"])
    Zww_re = TM4.const(arb(0), tails["err_Zww"]); Zww_im = TM4.const(arb(0), tails["err_Zww"])
    Zwe_re = [TM4.const(arb(0), tails["err_Zwe"]) for _ in range(3)]
    Zwe_im = [TM4.const(arb(0), tails["err_Zwe"]) for _ in range(3)]

    for q, c_forms in enumerate(compiled):
        vals = [eval_linear_tm4(mon_tms, items) for items in c_forms]
        v = vals[0]; dv = vals[1:4]; ddv = vals[4:10]
        if q == 0:
            Z = Z.add(v)
            for i in range(3):
                Ze[i] = Ze[i].add(dv[i])
            for i in range(6):
                Zee[i] = Zee[i].add(ddv[i])
        else:
            wq_c = wp[q].mul(phi.scale(arb(3 * q)).cos_tm()).scale(arb(2))
            Z = Z.add(wq_c.mul(v))
            for i in range(3):
                Ze[i] = Ze[i].add(wq_c.mul(dv[i]))
            for i in range(6):
                Zee[i] = Zee[i].add(wq_c.mul(ddv[i]))
            p1a = phi.scale(arb(3 * (q - 1))); wm1 = wp[q - 1].scale(arb(q))
            c1t = wm1.mul(p1a.cos_tm()); s1t = wm1.mul(p1a.sin_tm())
            Zw_re = Zw_re.add(c1t.mul(v)); Zw_im = Zw_im.sub(s1t.mul(v))
            for i in range(3):
                Zwe_re[i] = Zwe_re[i].add(c1t.mul(dv[i])); Zwe_im[i] = Zwe_im[i].sub(s1t.mul(dv[i]))
            if q >= 2:
                p2a = phi.scale(arb(3 * (q - 2))); wm2 = wp[q - 2].scale(arb(q * (q - 1)))
                Zww_re = Zww_re.add(wm2.mul(p2a.cos_tm()).mul(v)); Zww_im = Zww_im.sub(wm2.mul(p2a.sin_tm()).mul(v))

    invZ = Z.inv(); invZ2 = invZ.scale(arb(2)); invZ4 = invZ.scale(arb(4))
    He = [[Zee[0], Zee[1], Zee[2]], [Zee[1], Zee[3], Zee[4]], [Zee[2], Zee[4], Zee[5]]]
    vk = [[TM4_ONE, e1.sub(us[k]), us[(k + 1) % 3].mul(us[(k + 2) % 3])] for k in range(3)]
    gk_Z = [vk[k][0].mul(Ze[0]).add(vk[k][1].mul(Ze[1])).add(vk[k][2].mul(Ze[2])) for k in range(3)]
    gk_Zw_re = [vk[k][0].mul(Zwe_re[0]).add(vk[k][1].mul(Zwe_re[1])).add(vk[k][2].mul(Zwe_re[2])) for k in range(3)]
    gk_Zw_im = [vk[k][0].mul(Zwe_im[0]).add(vk[k][1].mul(Zwe_im[1])).add(vk[k][2].mul(Zwe_im[2])) for k in range(3)]
    gkl_Z = [[TM4_ZERO] * 3 for _ in range(3)]
    for k in range(3):
        for l in range(k, 3):
            acc = TM4_ZERO
            for a in range(3):
                for b in range(3):
                    acc = acc.add(vk[k][a].mul(He[a][b]).mul(vk[l][b]))
            gkl_Z[k][l] = gkl_Z[l][k] = acc

    EUr = []; EUi = []
    for k in range(3):
        i, j = [t for t in range(3) if t != k]
        mij_r, mij_i = tm_cmul(mr[i], mi[i], mr[j], mi[j])
        t2_r, t2_i = tm_cmul(mij_r, mij_i, Zw_re, Zw_im)
        zr = mr[k].mul(gk_Z[k]).scale(arb(1) / 4).add(t2_r.scale(arb(1) / 8))
        zi = mi[k].mul(gk_Z[k]).scale(arb(-1) / 4).add(t2_i.scale(arb(1) / 8))
        EUr.append(invZ2.mul(zr)); EUi.append(invZ2.mul(zi))

    alpha_tm = [EUr[k].mul(mr[k]).sub(EUi[k].mul(mi[k])) for k in range(3)]
    dsq_tm = [EUr[k].mul(EUr[k]).add(EUi[k].mul(EUi[k])) for k in range(3)]
    bk_tm = [EUr[k].mul(sphi).scale(arb(-1)).sub(EUi[k].mul(cphi)) for k in range(3)]
    inv_gam = arb(1) / gam
    six_minus_y = [TM4.const(arb(6)).sub(xs[k].scale(inv_gam)) for k in range(3)]
    grad_dw_sq_tm = six_minus_y[0].mul(dsq_tm[0]).add(six_minus_y[1].mul(dsq_tm[1])).add(six_minus_y[2].mul(dsq_tm[2])).scale(arb(2))

    w_r = w_abs.mul(phi.scale(arb(3)).cos_tm()); w_i = w_abs.mul(phi.scale(arb(3)).sin_tm())
    C6 = [[TM4_ZERO] * 6 for _ in range(6)]
    for k in range(3):
        for l in range(k, 3):
            if k == l:
                i, j = [t for t in range(3) if t != k]
                mkc_r, mkc_i = mr[k], mi[k].scale(arb(-1))
                mkc2_r, mkc2_i = tm_cmul(mkc_r, mkc_i, mkc_r, mkc_i)
                mij_r, mij_i = tm_cmul(mr[i], mi[i], mr[j], mi[j])
                p1_r, p1_i = tm_cmul(mkc_r, mkc_i, mij_r, mij_i)
                t2_r, t2_i = tm_cmul(p1_r, p1_i, gk_Zw_re[k], gk_Zw_im[k])
                mij2_r, mij2_i = tm_cmul(mij_r, mij_i, mij_r, mij_i)
                t3_r, t3_i = tm_cmul(mij2_r, mij2_i, Zww_re, Zww_im)
                Zmm_r = mkc2_r.mul(gkl_Z[k][k]).scale(arb(1) / 16).add(t2_r.scale(arb(1) / 16)).add(t3_r.scale(arb(1) / 64))
                Zmm_i = mkc2_i.mul(gkl_Z[k][k]).scale(arb(1) / 16).add(t2_i.scale(arb(1) / 16)).add(t3_i.scale(arb(1) / 64))
                wg_r, _ = tm_cmul(w_r, w_i, gk_Zw_re[k], gk_Zw_im[k])
                Zmmb_r = gk_Z[k].scale(arb(1) / 4).add(us[k].mul(gkl_Z[k][k]).scale(arb(1) / 4)).add(wg_r.scale(arb(1) / 2))
                Zmmb_i = TM4_ZERO
            else:
                r = 3 - k - l
                S_kl = gkl_Z[k][l].add(Ze[1]).add(us[r].mul(Ze[2]))
                mkc_r, mkc_i = mr[k], mi[k].scale(arb(-1)); mlc_r, mlc_i = mr[l], mi[l].scale(arb(-1))
                p_kl_r, p_kl_i = tm_cmul(mkc_r, mkc_i, mlc_r, mlc_i)
                t2k_r, t2k_i = tm_cmul(mr[r], mi[r], gk_Zw_re[k], gk_Zw_im[k])
                t2l_r, t2l_i = tm_cmul(mr[r], mi[r], gk_Zw_re[l], gk_Zw_im[l])
                t3_r, t3_i = tm_cmul(mr[r], mi[r], Zw_re, Zw_im)
                mlr_r, mlr_i = tm_cmul(mr[l], mi[l], mr[r], mi[r])
                mkr_r, mkr_i = tm_cmul(mr[k], mi[k], mr[r], mi[r])
                p4_r, p4_i = tm_cmul(mlr_r, mlr_i, mkr_r, mkr_i)
                t4_r, t4_i = tm_cmul(p4_r, p4_i, Zww_re, Zww_im)
                Zmm_r = p_kl_r.mul(S_kl).scale(arb(1) / 16).add(us[k].mul(t2k_r).scale(arb(1) / 8)).add(us[l].mul(t2l_r).scale(arb(1) / 8)).add(t3_r.scale(arb(1) / 8)).add(t4_r.scale(arb(1) / 64))
                Zmm_i = p_kl_i.mul(S_kl).scale(arb(1) / 16).add(us[k].mul(t2k_i).scale(arb(1) / 8)).add(us[l].mul(t2l_i).scale(arb(1) / 8)).add(t3_i.scale(arb(1) / 8)).add(t4_i.scale(arb(1) / 64))
                q1_r, q1_i = tm_cmul(mkc_r, mkc_i, mr[l], mi[l])
                mkc2_r, mkc2_i = tm_cmul(mkc_r, mkc_i, mkc_r, mkc_i); mrc_r, mrc_i = mr[r], mi[r].scale(arb(-1))
                pk2r_r, pk2r_i = tm_cmul(mkc2_r, mkc2_i, mrc_r, mrc_i)
                q2_r, q2_i = tm_cmul(pk2r_r, pk2r_i, gk_Zw_re[k], gk_Zw_im[k].scale(arb(-1)))
                ml2_r, ml2_i = tm_cmul(mr[l], mi[l], mr[l], mi[l])
                pl2r_r, pl2r_i = tm_cmul(ml2_r, ml2_i, mr[r], mi[r])
                q3_r, q3_i = tm_cmul(pl2r_r, pl2r_i, gk_Zw_re[l], gk_Zw_im[l])
                Zmmb_r = q1_r.mul(S_kl).scale(arb(1) / 16).add(q2_r.scale(arb(1) / 32)).add(q3_r.scale(arb(1) / 32))
                Zmmb_i = q1_i.mul(S_kl).scale(arb(1) / 16).add(q2_i.scale(arb(1) / 32)).add(q3_i.scale(arb(1) / 32))
            Ar = invZ4.mul(Zmm_r); Ai = invZ4.mul(Zmm_i); Br = invZ4.mul(Zmmb_r); Bi = invZ4.mul(Zmmb_i)
            rr = Br.add(Ar).scale(arb(1) / 2).sub(EUr[k].mul(EUr[l]))
            ii = Br.sub(Ar).scale(arb(1) / 2).sub(EUi[k].mul(EUi[l]))
            ri = Ai.sub(Bi).scale(arb(1) / 2).sub(EUr[k].mul(EUi[l]))
            ir = Ai.add(Bi).scale(arb(1) / 2).sub(EUi[k].mul(EUr[l]))
            C6[k][l] = C6[l][k] = rr
            C6[k + 3][l + 3] = C6[l + 3][k + 3] = ii
            C6[k][l + 3] = C6[l + 3][k] = ri
            if k != l:
                C6[l][k + 3] = C6[k + 3][l] = ir

    roots_tm = []
    for (i, j, k) in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        p_ij = invZ.mul(Ze[0].add(us[k].mul(Ze[1])))
        mic_r, mic_i = mr[i], mi[i].scale(arb(-1)); mjc_r, mjc_i = mr[j], mi[j].scale(arb(-1))
        pij_r, pij_i = tm_cmul(mic_r, mic_i, mjc_r, mjc_i)
        s_e = Ze[1].add(us[k].mul(Ze[2])); tw_r, tw_i = tm_cmul(mr[k], mi[k], Zw_re, Zw_im)
        qr = invZ.mul(pij_r.mul(s_e).scale(arb(-1) / 4).sub(tw_r.scale(arb(1) / 2)))
        qi = invZ.mul(pij_i.mul(s_e).scale(arb(-1) / 4).sub(tw_i.scale(arb(1) / 2)))
        roots_tm.append((p_ij, qr, qi))

    rem_eu = max((EUr[k].r * EUr[k].r + EUi[k].r * EUi[k].r).sqrt() for k in range(3))
    R6_row = max(sum((C6[a][b].r for b in range(6)), arb(0)) for a in range(6))
    R6_frob = sum((C6[a][b].r * C6[a][b].r for a in range(6) for b in range(6)), arb(0)).sqrt()
    rem_C6 = R6_row if float(R6_row.upper()) <= float(R6_frob.upper()) else R6_frob
    rem_roots = [arb(((p.r + (qr.r * qr.r + qi.r * qi.r).sqrt()) / 2).upper()) for p, qr, qi in roots_tm]

    M0_np = np.array([[float(C6[a][b].v.mid()) for b in range(6)] for a in range(6)], dtype=float)
    evals0, evecs0 = np.linalg.eigh(M0_np)
    top_v = evecs0[:, -1]
    roots0 = [(float(p.v.mid()), float(qr.v.mid()), float(qi.v.mid())) for p, qr, qi in roots_tm]
    root0_raw = max(0.5 * (p + math.hypot(qr, qi)) for p, qr, qi in roots0)

    u_re_dot = (top_v[0] + top_v[1] + top_v[2]) / math.sqrt(3.0)
    u_im_dot = -(top_v[3] + top_v[4] + top_v[5]) / math.sqrt(3.0)
    alpha_f = math.atan2(u_im_dot, u_re_dot)
    alpha_a = arb(fmpq(round(alpha_f * 10000), 10000))
    ca_a = alpha_a.cos(); sa_a = alpha_a.sin()
    c2a_a = (2 * alpha_a).cos(); s2a_a = (2 * alpha_a).sin()
    alpha_mid = float(alpha_a.mid())
    PT6_np, PK6_np = make_alpha_projectors_np(alpha_mid)
    c2a_f, s2a_f = math.cos(2 * alpha_mid), math.sin(2 * alpha_mid)

    best_tau_v = 0.0; best_val_v = max(evals0[-1], root0_raw)
    if evals0[-1] > 0.18:
        for tf in np.linspace(0.02, 0.24, 12):
            mf = (2.0 / 3.0) * tf
            l6 = float(np.linalg.eigvalsh(M0_np - tf * PT6_np - mf * PK6_np).max())
            lr = max(0.5 * (p - mf) + 0.5 * math.hypot((qr * c2a_f - qi * s2a_f) + mf, qr * s2a_f + qi * c2a_f) for p, qr, qi in roots0)
            val = max(l6, lr) + (8.0 / 9.0) * tf
            if val < best_val_v:
                best_val_v = val; best_tau_v = float(tf)
        for tf in np.linspace(max(0.0, best_tau_v - 0.02), best_tau_v + 0.02, 9):
            mf = (2.0 / 3.0) * tf
            l6 = float(np.linalg.eigvalsh(M0_np - tf * PT6_np - mf * PK6_np).max())
            lr = max(0.5 * (p - mf) + 0.5 * math.hypot((qr * c2a_f - qi * s2a_f) + mf, qr * s2a_f + qi * c2a_f) for p, qr, qi in roots0)
            val = max(l6, lr) + (8.0 / 9.0) * tf
            if val < best_val_v:
                best_val_v = val; best_tau_v = float(tf)

    tau_v = arb(fmpq(round(best_tau_v * 10000), 10000))
    mu_v = (arb(2) / 3) * tau_v
    tau_v_89 = (arb(8) / 9) * tau_v
    PT6_a, PK6_a = make_alpha_projectors_arb(ca_a, sa_a)

    c0_r_f = sum(float(EUr[k].v.mid()) for k in range(3)) / 3.0
    c0_i_f = sum(float(EUi[k].v.mid()) for k in range(3)) / 3.0
    c0_r = arb(fmpq(round(c0_r_f * 100000), 100000))
    c0_i = arb(fmpq(round(c0_i_f * 100000), 100000))
    e0_mag = (c0_r * c0_r + c0_i * c0_i).sqrt()
    gam_f = float(gam.mid()); e0_f = float(e0_mag.mid())
    tau_free_f = e0_f / (2.0 * gam_f) if gam_f > 0 else 0.0
    tau_s_f = min(tau_free_f * 0.99, 0.5) if tau_free_f > 0.01 else 0.0
    tau_s = arb(fmpq(max(0, math.floor(tau_s_f * 10000)), 10000))
    if not bool(2 * gam * tau_s <= e0_mag):
        tau_s = arb(0)
    pen_hs = gam * e0_mag

    d2_mid = [max(1e-8, float(dsq_tm[k].v.mid())) for k in range(3)]
    al_mid = [float(alpha_tm[k].v.mid()) for k in range(3)]
    best_v_score = -1e9; t0_best = max(1e-6, d2_mid[0])
    for w0, w1, w2 in DELTA_23_VERTS:
        tm = (w0 * d2_mid[0] + w1 * d2_mid[1] + w2 * d2_mid[2]) / 3.0
        am = (w0 * al_mid[0] + w1 * al_mid[1] + w2 * al_mid[2]) / 3.0
        sc = 5.0 * gam_f * math.sqrt(max(1e-12, tm)) - am
        if sc > best_v_score:
            best_v_score = sc; t0_best = max(1e-6, tm)
    t0_a = arb(fmpq(max(1, round(t0_best * 1_000_000)), 1_000_000))
    rt0 = t0_a.sqrt()
    inv_2rt0 = arb(1) / (2 * rt0)
    half_rt0 = rt0 / 2
    five_gam = 5 * gam
    lin_k = [dsq_tm[k].scale(five_gam * inv_2rt0).sub(alpha_tm[k]) for k in range(3)]
    self6_tms = []
    for w0, w1, w2 in DELTA_23_VERTS:
        tm_v = TM4_ZERO
        if w0:
            tm_v = tm_v.add(lin_k[0].scale(arb(w0) / 3))
        if w1:
            tm_v = tm_v.add(lin_k[1].scale(arb(w1) / 3))
        if w2:
            tm_v = tm_v.add(lin_k[2].scale(arb(w2) / 3))
        self6_tms.append(tm_v)
    five_gam_half_rt0 = five_gam * half_rt0

    d01 = bk_tm[0].sub(bk_tm[1]); d12 = bk_tm[1].sub(bk_tm[2]); d20 = bk_tm[2].sub(bk_tm[0])
    b_var_tm = d01.mul(d01).add(d12.mul(d12)).add(d20.mul(d20)).scale(arb(1) / 3)
    sqrt_8_3 = (arb(8) / 3).sqrt()

    def cholesky_lam_ub(Ms):
        M_np = np.array([[float(Ms[a][b].mid()) for b in range(6)] for a in range(6)], dtype=float)
        lam_est = float(np.linalg.eigvalsh(M_np).max())
        bump = 1e-11
        while True:
            mu = arb(lam_est + bump)
            if arb_cholesky_spd(Ms, mu):
                return mu
            bump *= 10.0

    eu_ub = arb(0); v_su3_ub = arb(0); hs_same_ub = arb(0); hs_self_ub = arb(0); g_staple_ub = arb(0)
    for s in CORNERS_16:
        eu_s = arb(0); del_e_s = arb(0)
        for k in range(3):
            er_s = EUr[k].eval_corner(s); ei_s = EUi[k].eval_corner(s)
            ek = arb_cabs_ub(er_s, ei_s)
            if float(ek.upper()) > float(eu_s.upper()):
                eu_s = ek
            dk = arb_cabs_ub(er_s - c0_r, ei_s - c0_i)
            if float(dk.upper()) > float(del_e_s.upper()):
                del_e_s = dk
        eu_s_tot = arb((eu_s + rem_eu).upper())
        del_e_tot = arb((del_e_s + rem_eu).upper())
        if float(eu_s_tot.upper()) > float(eu_ub.upper()):
            eu_ub = eu_s_tot

        Ms_v = [[C6[a][b].eval_corner(s) - tau_v * PT6_a[a][b] - mu_v * PK6_a[a][b] for b in range(6)] for a in range(6)]
        v_base = arb((cholesky_lam_ub(Ms_v) + rem_C6).upper())
        root_s_raw = arb(0)
        for idx_r, (p_ij, qr, qi) in enumerate(roots_tm):
            ps = p_ij.eval_corner(s); qrs = qr.eval_corner(s); qis = qi.eval_corner(s)
            q_par = qrs * c2a_a - qis * s2a_a
            q_perp = qrs * s2a_a + qis * c2a_a
            vr_shift = arb(((ps - mu_v) / 2 + arb_cabs_ub(q_par + mu_v, q_perp) / 2 + rem_roots[idx_r]).upper())
            if float(vr_shift.upper()) > float(v_base.upper()):
                v_base = vr_shift
            vr_raw = arb(((ps + arb_cabs_ub(qrs, qis)) / 2 + rem_roots[idx_r]).upper())
            if float(vr_raw.upper()) > float(root_s_raw.upper()):
                root_s_raw = vr_raw

        v_s = arb((v_base + tau_v_89).upper())
        if float(v_s.upper()) > float(v_su3_ub.upper()):
            v_su3_ub = v_s

        hs_unc = arb((gam * eu_s_tot + gam * gam * v_s).upper())
        if bool(tau_s > 0):
            Ms_s = [[C6[a][b].eval_corner(s) - tau_s * P_T_2D[a][b] for b in range(6)] for a in range(6)]
            lam_s = arb((cholesky_lam_ub(Ms_s) + rem_C6).upper())
            c_shift_s = lam_s if float(lam_s.upper()) >= float(root_s_raw.upper()) else root_s_raw
            hs_cpl = arb((pen_hs + gam * del_e_tot + gam * gam * c_shift_s).upper())
            hs_same_s = hs_cpl if float(hs_cpl.upper()) < float(hs_unc.upper()) else hs_unc
        else:
            hs_same_s = hs_unc
        if float(hs_same_s.upper()) > float(hs_same_ub.upper()):
            hs_same_ub = hs_same_s

        dir6_s = arb(-1000)
        for tm_v in self6_tms:
            val_v = arb((five_gam_half_rt0 + tm_v.eval_corner(s) + tm_v.r).upper())
            if float(val_v.upper()) > float(dir6_s.upper()):
                dir6_s = val_v
        hs_self6_s = arb((dir6_s + gam * gam * v_s).upper())
        if bool(hs_self6_s < 0):
            hs_self6_s = arb(0)
        hs_self_s = hs_self6_s if float(hs_self6_s.upper()) < float(hs_same_s.upper()) else hs_same_s
        if float(hs_self_s.upper()) > float(hs_self_ub.upper()):
            hs_self_ub = hs_self_s

        g_raw_s = arb((sqrt_8_3 * eu_s_tot).upper())
        bv_s = arb((b_var_tm.eval_corner(s) + b_var_tm.r).upper())
        if bool(bv_s < 0):
            bv_s = arb(0)
        dw_s = arb((grad_dw_sq_tm.eval_corner(s) + grad_dw_sq_tm.r).upper())
        if bool(dw_s < 0):
            dw_s = arb(0)
        g_6s = arb((bv_s.sqrt() + dw_s.sqrt()).upper())
        g_s = g_6s if float(g_6s.upper()) < float(g_raw_s.upper()) else g_raw_s
        if float(g_s.upper()) > float(g_staple_ub.upper()):
            g_staple_ub = g_s

    return eu_ub, v_su3_ub, hs_same_ub, hs_self_ub, g_staple_ub


_PAR_MON = None
_PAR_COMP = None
_PAR_TAILS = None
_PAR_GAM = None
_PAR_XMAX = None
_PAR_PI3 = None


def _init_su3_par_worker(beta_q: str, Lmax: int, Qmax: int):
    global _PAR_MON, _PAR_COMP, _PAR_TAILS, _PAR_GAM, _PAR_XMAX, _PAR_PI3
    ctx.prec = 128
    _PAR_MON, _PAR_COMP = build_precompiled_schur_tables(Lmax=Lmax, Qmax=Qmax)
    bq = Q(beta_q)
    beta = arb(fmpq(bq.numerator, bq.denominator))
    _PAR_GAM = beta / 3
    _PAR_XMAX = 6 * _PAR_GAM
    _PAR_PI3 = arb.pi() / 3
    _PAR_TAILS = compute_cauchy_tail_bounds(_PAR_XMAX, Lmax, Qmax)


def _eval_su3_par_box(box_q):
    ctx.prec = 128
    fs = [arb(fmpq(n, d)) for (n, d) in box_q]
    eu_u, v_u, hsame_u, hself_u, gs_u = eval_box_tm4(
        _PAR_MON, _PAR_COMP, _PAR_TAILS,
        fs[0] * _PAR_XMAX, fs[1] * _PAR_XMAX, fs[2] * _PAR_XMAX, fs[3] * _PAR_XMAX,
        fs[4] * _PAR_XMAX, fs[5] * _PAR_XMAX, fs[6] * _PAR_PI3, fs[7] * _PAR_PI3, _PAR_GAM,
    )
    return (
        box_q, float(eu_u.upper()), float(v_u.upper()), float(hsame_u.upper()),
        float(hself_u.upper()), float(gs_u.upper()),
        str(upper_fmpq(eu_u, 10 ** 12)), str(upper_fmpq(v_u, 10 ** 12)),
        str(upper_fmpq(hsame_u, 10 ** 12)), str(upper_fmpq(hself_u, 10 ** 12)),
        str(upper_fmpq(gs_u, 10 ** 12)),
    )


def split_dyadic_box(box_q, phi_weight: float = 1.4):
    ws = [((box_q[2 * d + 1][0] / box_q[2 * d + 1][1]) - (box_q[2 * d][0] / box_q[2 * d][1])) * (phi_weight if d == 3 else 1.0) for d in range(4)]
    dim = int(np.argmax(ws))
    n_lo, d_lo = box_q[2 * dim]; n_hi, d_hi = box_q[2 * dim + 1]
    q_mid = (Q(n_lo, d_lo) + Q(n_hi, d_hi)) / 2
    mid = (q_mid.numerator, q_mid.denominator)
    b1 = list(box_q); b1[2 * dim + 1] = mid
    b2 = list(box_q); b2[2 * dim] = mid
    return [b for b in (tuple(b1), tuple(b2)) if Q(*b[4]) <= Q(*b[3]) and Q(*b[2]) <= Q(*b[1])]


def certify_su3_boxes_parallel(beta_q: str, t_v: float, t_hsame: float, t_hself: float, t_gs: float, max_boxes: int = 16000, n_workers: int = 8):
    nx, nphi = 4, 2
    init_boxes = []
    for i1 in range(nx):
        for i2 in range(i1 + 1):
            for i3 in range(i2 + 1):
                for ip in range(nphi):
                    init_boxes.append(((i1, nx), (i1 + 1, nx), (i2, nx), (i2 + 1, nx), (i3, nx), (i3 + 1, nx), (ip, nphi), (ip + 1, nphi)))
    with ProcessPoolExecutor(max_workers=n_workers, initializer=_init_su3_par_worker, initargs=(beta_q, 11, 6)) as pool:
        leaves = list(pool.map(_eval_su3_par_box, init_boxes))

        def refine_target(leaves_list, col_idx, target_val, phi_w, max_add):
            pq = [(-it[col_idx], idx, it) for idx, it in enumerate(leaves_list)]
            heapq.heapify(pq)
            next_id = len(leaves_list); added = 0
            while added < max_add and (-pq[0][0]) > target_val:
                to_split = []
                while pq and len(to_split) < 48 and (-pq[0][0]) > target_val:
                    _, _, it = heapq.heappop(pq)
                    to_split.extend(split_dyadic_box(it[0], phi_weight=phi_w))
                if not to_split:
                    break
                res = list(pool.map(_eval_su3_par_box, to_split))
                added += len(res)
                for nit in res:
                    heapq.heappush(pq, (-nit[col_idx], next_id, nit))
                    next_id += 1
            return [it for _, _, it in pq]

        leaves = refine_target(leaves, 4, t_hself, 1.1, max_boxes // 3)
        leaves = refine_target(leaves, 5, t_gs, 1.1, max_boxes // 4)
        leaves = refine_target(leaves, 3, t_hsame, 1.0, max_boxes // 4)
        leaves = refine_target(leaves, 2, t_v, 1.4, max_boxes)

    ctx.prec = 256
    eu_q = max(Q(it[6]) for it in leaves); EU = arb(fmpq(eu_q.numerator, eu_q.denominator))
    v_q = max(Q(it[7]) for it in leaves); V_su3 = arb(fmpq(v_q.numerator, v_q.denominator))
    hsame_q = max(Q(it[8]) for it in leaves); HS_same = arb(fmpq(hsame_q.numerator, hsame_q.denominator))
    hself_q = max(Q(it[9]) for it in leaves); HS_self = arb(fmpq(hself_q.numerator, hself_q.denominator))
    gs_q = max(Q(it[10]) for it in leaves); G_staple = arb(fmpq(gs_q.numerator, gs_q.denominator))
    ba = A(beta_q); gam = ba / 3
    HD = arb((gam * gam * V_su3).upper())
    Kl = arb(3) / 2 - 6 * HS_self
    G2 = arb(36) * gam * gam * G_staple * G_staple
    kl_f = float(Kl.lower()); g_f = math.sqrt(float(G2.upper()))
    eps_opt = (7.0 * g_f) / (8.0 * (math.sqrt(kl_f) - g_f))
    eps_q = fmpq(max(1, round(eps_opt * 1000)), 1000)
    ea = arb(eps_q)
    rho1 = (arb(8) * (1 + ea) / (7 + 8 * ea)) * (Kl - G2 / (8 * ea))
    require(bool(rho1 > Kl), f"CD(K_l, 8) Lichnerowicz boost did not exceed K_l at {beta_q}")
    return {"EU": EU, "V_su3": V_su3, "HS_same": HS_same, "HS_self": HS_self, "G_staple": G_staple, "HD": HD, "Kl": Kl, "rho1": rho1, "n_boxes": len(leaves)}


_STUBE_CACHE = {}


def build_stube_exact_data(k: int):
    """Exact O(k) star-incidence builder for S-P_k (bit-identical to pairwise active/ext scans)."""
    if k in _STUBE_CACHE:
        return _STUBE_CACHE[k]
    L_tor = max(8, 2 * k + 6)
    V_int = {shift((0, 0, 0, 0), 0, j, L_tor) for j in range(k)}
    B_links = sorted({e for u in V_int for e in vertex_star(u, L_tor) if not in_U_star(e)})
    B_set = set(B_links)
    int_edges = {e for e in B_links if edge_endpoints(e, L_tor)[0] in V_int and edge_endpoints(e, L_tor)[1] in V_int}
    active = sorted(B_set - int_edges)
    nA = len(active); nF = len(B_links)
    idxA = {e: i for i, e in enumerate(active)}
    idxB = {e: i for i, e in enumerate(B_links)}

    local_U = {pe for e in B_links for p in plaquettes_of_edge(e, L_tor) for pe in p if in_U_star(pe)}
    MS = np.zeros((nA, nA), dtype=np.int32)
    MD = np.zeros((nA, nA), dtype=np.int32)
    FS = np.zeros((nF, nF), dtype=np.int32)
    FD = np.zeros((nF, nF), dtype=np.int32)
    ext_S = defaultdict(lambda: defaultdict(int))
    ext_D = defaultdict(lambda: defaultdict(int))

    for u in local_U:
        act_e = []; full_e = []; ext_e = []
        for idx_p, p in enumerate(plaquettes_of_edge(u, L_tor)):
            for pe in p:
                if pe == u:
                    continue
                ia = idxA.get(pe)
                if ia is not None:
                    act_e.append((ia, idx_p))
                ib = idxB.get(pe)
                if ib is not None:
                    full_e.append((ib, idx_p))
                elif not in_U_star(pe):
                    ext_e.append((pe, idx_p))
        for i1, p1 in act_e:
            for i2, p2 in act_e:
                if i1 == i2:
                    continue
                if p1 == p2:
                    MS[i1, i2] += 1
                else:
                    MD[i1, i2] += 1
        for i1, p1 in full_e:
            for i2, p2 in full_e:
                if i1 == i2:
                    continue
                if p1 == p2:
                    FS[i1, i2] += 1
                else:
                    FD[i1, i2] += 1
        for ee, p_ext in ext_e:
            es = ext_S[ee]; ed = ext_D[ee]
            for i1, p1 in act_e:
                if p_ext == p1:
                    es[i1] += 1
                else:
                    ed[i1] += 1

    ext_keys = sorted(set(ext_S.keys()) | set(ext_D.keys()))
    ext_vecs = []
    for ee in ext_keys:
        es = dict(ext_S.get(ee, {}))
        ed = dict(ext_D.get(ee, {}))
        cands = sorted(set(es.keys()) | set(ed.keys()))
        if cands:
            ext_vecs.append((es, ed, cands))
    res = (nF, nA, MS, MD, FS, FD, ext_vecs)
    _STUBE_CACHE[k] = res
    return res


def certify_mmatrix_vector_enclosure_arb(n: int, nz_rows: list[list[tuple[int, arb]]], M_np: np.ndarray, rhs_arb: list[arb], rhs_np: np.ndarray, label: str) -> list[arb]:
    """256-bit Arb exact sparse M-matrix witness: M v_hi >= rhs and M v_lo <= rhs proves G >= 0 and v_lo <= G rhs <= v_hi."""
    ctx.prec = 256
    v_f = np.linalg.solve(M_np, rhs_np)
    require(bool(np.all(np.isfinite(v_f))) and float(v_f.min()) > 0.0, f"{label}: float M-matrix solve non-positive")
    v_hi = None; v_lo = None
    for eps in (1e-10, 1e-9, 1e-8, 1e-7):
        cand_hi = [arb(float(x * (1.0 + eps))) for x in v_f]
        cand_lo = [arb(float(max(0.0, x * (1.0 - eps)))) for x in v_f]
        ok_hi = True; ok_lo = True
        for i in range(n):
            if not bool(cand_hi[i] > 0):
                ok_hi = False; break
            s_hi = cand_hi[i] - sum((a_ij * cand_hi[j] for j, a_ij in nz_rows[i]), arb(0))
            if not bool(s_hi >= rhs_arb[i]):
                ok_hi = False; break
            s_lo = cand_lo[i] - sum((a_ij * cand_lo[j] for j, a_ij in nz_rows[i]), arb(0))
            if not bool(s_lo <= rhs_arb[i]):
                ok_lo = False; break
        if ok_hi and ok_lo:
            v_hi = cand_hi; v_lo = cand_lo; break
    require(v_hi is not None and v_lo is not None, f"{label}: 256-bit Arb M-matrix witness failed")
    return [v_lo[i].union(v_hi[i]) for i in range(n)]


def certify_mmatrix_inverse_rump_arb(n: int, nz_rows: list[list[tuple[int, arb]]], M_np: np.ndarray, label: str):
    """Proves M = I - A is an M-matrix (G >= 0) in 256-bit Arb and encloses every G_ij via Rump's Banach-Neumann theorem in FLINT arb_mat."""
    ones_a = [arb(1) for _ in range(n)]
    col_1 = certify_mmatrix_vector_enclosure_arb(n, nz_rows, M_np, ones_a, np.ones(n, dtype=float), f"{label} col_1")
    R_np = np.linalg.inv(M_np)
    ctx.prec = 80
    M_a = arb_mat(n, n)
    for i in range(n):
        M_a[i, i] = arb(1)
        for j, a_ij in nz_rows[i]:
            M_a[i, j] = -a_ij
    R_a = arb_mat(R_np.tolist())
    P = M_a * R_a
    alpha_ub = arb(0)
    r_inf_ub = arb(0)
    for i in range(n):
        row_e = arb(0); row_r = arb(0)
        for j in range(n):
            eij = P[i, j] - (arb(1) if i == j else arb(0))
            row_e += abs(eij)
            row_r += abs(R_a[i, j])
        if float(row_e.upper()) > float(alpha_ub.upper()):
            alpha_ub = arb(row_e.upper())
        if float(row_r.upper()) > float(r_inf_ub.upper()):
            r_inf_ub = arb(row_r.upper())
    require(bool(alpha_ub < arb("1e-8")), f"{label}: Rump inverse residual too large: {alpha_ub}")
    delta = arb(((alpha_ub * r_inf_ub) / (1 - alpha_ub)).upper())
    ctx.prec = 256
    G_diag = []
    for i in range(n):
        gd = arb(float(R_np[i, i]), delta)
        require(bool(gd > 0), f"{label}: G_diag[{i}] not strictly positive")
        G_diag.append(gd)
    return R_np, delta, G_diag, col_1, float(alpha_ub.upper())


def certify_stube_arb(k: int, cS_q: fmpq, cD_q: fmpq, compute_full_mmat: bool = True):
    m_cov, nA, MS, MD, FS, FD, ext_vecs = build_stube_exact_data(k)
    if k == 1:
        M = fmpq_mat(nA, nA); ones = fmpq_mat(nA, 1)
        for i in range(nA):
            ones[i, 0] = fmpq(1)
            for j in range(nA):
                M[i, j] = (fmpq(1) if i == j else fmpq(0)) - (cS_q * fmpq(int(MS[i, j])) + cD_q * fmpq(int(MD[i, j])))
        y = M.solve(ones)
        require(all(y[i, 0] > 0 for i in range(nA)), "S-P_1 M not M-matrix")
        G = M.inv()
        require(all(G[i, j] >= 0 for i in range(nA) for j in range(nA)), "S-P_1 G negative")
        col_sum = [sum((G[i, j] for i in range(nA)), fmpq(0)) for j in range(nA)]
        s_max_q = max(col_sum); tot = fmpq(0)
        for es, ed, cands in ext_vecs:
            r = {idx: cS_q * fmpq(es.get(idx, 0)) + cD_q * fmpq(ed.get(idx, 0)) for idx in cands}
            base = sum((col_sum[i] * rv for i, rv in r.items()), fmpq(0))
            best = min(base - (col_sum[a] / G[a, a]) * sum((G[a, j] * rv for j, rv in r.items()), fmpq(0)) for a in cands)
            tot += best
        gamma_q = tot / fmpq(m_cov)
        return {"ok": bool(gamma_q < fmpq(1)), "gamma_arb": arb(gamma_q), "s_max": arb(s_max_q), "s_max_full": arb(s_max_q)}

    cS_a = arb(cS_q); cD_a = arb(cD_q)
    cS_f = float(cS_a.mid()); cD_f = float(cD_a.mid())
    M_np = np.eye(nA, dtype=float) - cS_f * MS - cD_f * MD
    nz_rows = [[] for _ in range(nA)]
    for i, j in np.argwhere((MS != 0) | (MD != 0)):
        ii, jj = int(i), int(j)
        nz_rows[ii].append((jj, int(MS[ii, jj]) * cS_a + int(MD[ii, jj]) * cD_a))
    R_np, delta, G_diag, col_sum, _ = certify_mmatrix_inverse_rump_arb(nA, nz_rows, M_np, f"S-P_{k}")
    s_max_a = max(col_sum, key=lambda x: float(x.upper()))
    tot = arb(0)
    for es, ed, cands in ext_vecs:
        r_entries = [(idx, cS_a * es.get(idx, 0) + cD_a * ed.get(idx, 0)) for idx in cands]
        base = sum((col_sum[i] * rv for i, rv in r_entries), arb(0))
        best = min(
            (base - (col_sum[a] / G_diag[a]) * sum((arb(float(R_np[a, j]), delta) * rv for j, rv in r_entries), arb(0)) for a in cands),
            key=lambda x: float(x.upper()),
        )
        tot += best
    gamma_a = tot / m_cov

    s_max_full = None
    if compute_full_mmat:
        s_max_full = certify_su3_full_mmat_arb(k, cS_q, cD_q)
    return {"ok": bool(gamma_a < 1), "gamma_arb": gamma_a, "s_max": s_max_a, "s_max_full": s_max_full}


def certify_su3_full_mmat_arb(k_len: int, cS_q: fmpq, cD_q: fmpq) -> arb:
    m_cov, _, _, _, FS, FD, _ = build_stube_exact_data(k_len)
    cS_a = arb(cS_q); cD_a = arb(cD_q)
    M_np = np.eye(m_cov, dtype=float) - float(cS_a.mid()) * FS - float(cD_a.mid()) * FD
    nz_rows = [[] for _ in range(m_cov)]
    for i, j in np.argwhere((FS != 0) | (FD != 0)):
        ii, jj = int(i), int(j)
        nz_rows[ii].append((jj, int(FS[ii, jj]) * cS_a + int(FD[ii, jj]) * cD_a))
    col_1 = certify_mmatrix_vector_enclosure_arb(m_cov, nz_rows, M_np, [arb(1) for _ in range(m_cov)], np.ones(m_cov, dtype=float), f"SU(3) S-P_{k_len} full")
    return max(col_1, key=lambda x: float(x.upper()))


_SU3_TMPL_CACHE = {}


def build_su3_axis0_templates(k: int, axis: int = 0):
    """Exact O(k) 48-class axis-0 template builder for 4D SU(3) S-P_k."""
    if (k, axis) in _SU3_TMPL_CACHE:
        return _SU3_TMPL_CACHE[(k, axis)]
    all_S_types = []
    for p0 in (0, 1):
        for p1 in (0, 1):
            for p2 in (0, 1):
                for p3 in (0, 1):
                    for mu in range(4):
                        e = ((p0, p1, p2, p3), mu)
                        if not in_U_star(e):
                            all_S_types.append((p0, p1, p2, p3, mu))
    require(len(all_S_types) == 48, "Expected 48 surviving SU(3) edge classes per 2^4 cell")
    t2i = {t: i for i, t in enumerate(all_S_types)}

    L_tor = max(8, 2 * k + 6)
    templates = []
    for p0 in (0, 1):
        for p1 in (0, 1):
            for p2 in (0, 1):
                for p3 in (0, 1):
                    v0 = (p0, p1, p2, p3)
                    v1 = shift(v0, axis, 1, L_tor)
                    if in_U_star((v0, axis)) or in_U_star((v1, axis)):
                        continue
                    V_int = {shift(v0, axis, j, L_tor) for j in range(k)}

                    def rel_key(e):
                        v, mu = e
                        return ((v[0] - p0) % L_tor, (v[1] - p1) % L_tor, (v[2] - p2) % L_tor, (v[3] - p3) % L_tor, mu)

                    B_links = sorted({e for u in V_int for e in vertex_star(u, L_tor) if not in_U_star(e)}, key=rel_key)
                    B_set = set(B_links)
                    int_edges = {e for e in B_links if edge_endpoints(e, L_tor)[0] in V_int and edge_endpoints(e, L_tor)[1] in V_int}
                    active = sorted(B_set - int_edges, key=rel_key)
                    nA = len(active)
                    idxA = {e: i for i, e in enumerate(active)}
                    active_types = [t2i[edge_type_24(e)] for e in active]
                    B_types = [t2i[edge_type_24(e)] for e in B_links]

                    local_U = {pe for e in B_links for p in plaquettes_of_edge(e, L_tor) for pe in p if in_U_star(pe)}
                    MS = np.zeros((nA, nA), dtype=np.int32)
                    MD = np.zeros((nA, nA), dtype=np.int32)
                    ext_S = defaultdict(lambda: defaultdict(int))
                    ext_D = defaultdict(lambda: defaultdict(int))
                    for u in local_U:
                        act_e = []; ext_e = []
                        for idx_p, p in enumerate(plaquettes_of_edge(u, L_tor)):
                            for pe in p:
                                if pe == u:
                                    continue
                                ia = idxA.get(pe)
                                if ia is not None:
                                    act_e.append((ia, idx_p))
                                elif (not in_U_star(pe)) and (pe not in B_set):
                                    ext_e.append((pe, idx_p))
                        for i1, pl1 in act_e:
                            for i2, pl2 in act_e:
                                if i1 == i2:
                                    continue
                                if pl1 == pl2:
                                    MS[i1, i2] += 1
                                else:
                                    MD[i1, i2] += 1
                        for ee, p_ext in ext_e:
                            es = ext_S[ee]; ed = ext_D[ee]
                            for i1, pl1 in act_e:
                                if p_ext == pl1:
                                    es[i1] += 1
                                else:
                                    ed[i1] += 1

                    ext_keys = sorted(set(ext_S.keys()) | set(ext_D.keys()))
                    ext_data = []
                    for ee in ext_keys:
                        es = dict(ext_S.get(ee, {}))
                        ed = dict(ext_D.get(ee, {}))
                        cands = sorted(set(es.keys()) | set(ed.keys()))
                        if cands:
                            ext_data.append((t2i[edge_type_24(ee)], es, ed, np.array(cands, dtype=np.int32)))

                    templates.append({
                        "v0": v0, "nB": len(B_links), "nA": nA,
                        "B_types": B_types, "active_types": active_types,
                        "MS": MS, "MD": MD, "ext_data": ext_data,
                    })
    _SU3_TMPL_CACHE[(k, axis)] = (all_S_types, templates)
    return all_S_types, templates


def certify_su3_weighted_pf_arb(tmpls, cS_a: arb, cD_a: arb, w_rats: list[tuple[int, int]]):
    ctx.prec = 256
    require(len(w_rats) == 48 and all(n > 0 and d > 0 for n, d in w_rats), "SU(3) PF requires 48 strictly positive weights")
    w_arb = [arb(fmpq(n, d)) for (n, d) in w_rats]
    m_cov = [0] * 48
    for tmpl in tmpls:
        for t in tmpl["B_types"]:
            m_cov[t] += 1
    m_min = min(m_cov); m_max = max(m_cov)
    require(m_min > 0, "SU(3) axis-0 cover missed an edge class")

    cS_f = float(cS_a.upper()); cD_f = float(cD_a.upper())
    w_f = np.array([n / d for (n, d) in w_rats], dtype=float)
    row_w_arb = [arb(0) for _ in range(48)]
    row_u_arb = [arb(0) for _ in range(48)]
    smax_pool_arb = arb(0)
    inv_cache = {}
    max_res_pool = 0.0

    for tmpl in tmpls:
        nA = tmpl["nA"]
        sig_key = (tmpl["MS"].tobytes(), tmpl["MD"].tobytes())
        cached = inv_cache.get(sig_key)
        if cached is None:
            M_np = np.eye(nA, dtype=float) - float(cS_a.mid()) * tmpl["MS"] - float(cD_a.mid()) * tmpl["MD"]
            nz_rows = [[] for _ in range(nA)]
            for i, j in np.argwhere((tmpl["MS"] != 0) | (tmpl["MD"] != 0)):
                ii, jj = int(i), int(j)
                nz_rows[ii].append((jj, int(tmpl["MS"][ii, jj]) * cS_a + int(tmpl["MD"][ii, jj]) * cD_a))
            R_np, delta, G_diag, col_1, max_r = certify_mmatrix_inverse_rump_arb(nA, nz_rows, M_np, "SU(3) pool")
            max_res_pool = max(max_res_pool, max_r)
            s_p = max(col_1, key=lambda x: float(x.upper()))
            if float(s_p.upper()) > float(smax_pool_arb.upper()):
                smax_pool_arb = s_p
            cached = (nz_rows, M_np, R_np, delta, G_diag, col_1)
            inv_cache[sig_key] = cached
        else:
            nz_rows, M_np, R_np, delta, G_diag, col_1 = cached

        atypes = tmpl["active_types"]
        w_vec_a = [w_arb[atypes[i]] for i in range(nA)]
        w_vec_f = w_f[atypes]
        u_arb = certify_mmatrix_vector_enclosure_arb(nA, nz_rows, M_np, w_vec_a, w_vec_f, "SU(3) pool u")
        sw_f = w_vec_f @ R_np
        G_diag_f = np.diag(R_np)

        for t_ext, es, ed, cands in tmpl["ext_data"]:
            r_vals_f = np.array([cS_f * es.get(int(ii), 0) + cD_f * ed.get(int(ii), 0) for ii in cands], dtype=float)
            nz_entries = []
            for ii_np in cands:
                ii = int(ii_np)
                val_a = arb(0)
                si = es.get(ii, 0); di = ed.get(ii, 0)
                if si:
                    val_a += si * cS_a
                if di:
                    val_a += di * cD_a
                nz_entries.append((ii, val_a))
            Gr_f = R_np[cands][:, cands] @ r_vals_f
            gains = sw_f[cands] * (Gr_f / G_diag_f[cands])
            ib = int(np.argmax(gains))
            best_a = int(cands[ib]) if gains[ib] > 0.0 else -1

            base_w = sum((u_arb[j] * rj for j, rj in nz_entries), arb(0))
            base_u = sum((col_1[j] * rj for j, rj in nz_entries), arb(0))
            if best_a >= 0:
                Ga_r = sum((arb(float(R_np[best_a, j]), delta) * rj for j, rj in nz_entries), arb(0))
                fac = Ga_r / G_diag[best_a]
                val_w = base_w - u_arb[best_a] * fac
                val_u = base_u - col_1[best_a] * fac
            else:
                val_w = base_w; val_u = base_u
            row_w_arb[t_ext] += val_w
            row_u_arb[t_ext] += val_u

    gamma_pf = arb(0)
    num_iso = arb(0); den_iso = arb(sum(m_cov))
    for t in range(48):
        rat = (row_w_arb[t] / arb(m_cov[t])) / w_arb[t]
        if float(rat.upper()) > float(gamma_pf.upper()):
            gamma_pf = rat
        num_iso += row_u_arb[t]
    gamma_iso = num_iso / den_iso
    w_min = min(w_arb, key=lambda x: float(x.lower()))
    w_max = max(w_arb, key=lambda x: float(x.upper()))
    return {
        "ok": bool(gamma_pf < 1), "gamma_pf_arb": gamma_pf, "gamma_iso_arb": gamma_iso,
        "smax_pool_arb": smax_pool_arb, "m_min": m_min, "m_max": m_max,
        "w_ratio_arb": w_max / w_min, "max_res_pool": max_res_pool,
    }


def eval_su3_sclip_weighted_arb(bq: str, k_len: int, hs_same: arb, hd: arb, rho1: arb, tmpls, w_rats):
    ctx.prec = 256
    b_a = A(bq)
    Ku = arb(3) / 2 - 2 * b_a
    rho_hs = (arb(8) / 3) * (-12 * b_a).exp()
    rho_u = Ku if float(Ku.lower()) >= float(rho_hs.lower()) else rho_hs
    eps = A("1/1000"); L_lip = A("1/1000"); eta = A("1/100000"); sigma = A("1/4"); kp = arb(4).log()
    gie = (b_a / 3) / rho_u.sqrt()
    a_star = eps * (-4 * kp).exp()
    B0 = certify_branching_B_arb(eps, kp, arb(0), 4)
    a_poly = eps * (-6 * kp).exp() + 6 * B0 + (1 + B0) * (1 + B0).log()
    B_int = certify_branching_B_arb(eps, kp, sigma, 4); al_int = kp - sigma - B_int - (1 + B_int).log()
    L_int = omega_S_int_exact_arb(kp, 6) * L_lip + (arb(21) / (arb(1).exp() * sigma)) * (a_star.exp() * L_lip * (-4 * al_int).exp() + 6 * gie * B_int)
    B_out = certify_branching_B_arb(eps, kp, eta + sigma, 4); al_out = kp - (eta + sigma) - B_out - (1 + B_out).log()
    L_out = omega_S_exact_arb(kp, eta, 6) * L_lip + (arb(21) * (2 * eta).exp() / (arb(1).exp() * sigma)) * (a_star.exp() * L_lip * (-4 * al_out).exp() + 6 * gie * B_out)
    e2a = (2 * a_poly).exp()
    r_sc = certify_su3_weighted_pf_arb(tmpls, e2a * (hs_same / rho1), e2a * (hd / rho1), w_rats)
    if not r_sc["ok"]:
        return False, r_sc["gamma_pf_arb"]
    lp = a_poly.exp() / rho1.sqrt()
    wr = r_sc["w_ratio_arb"]; smax = r_sc["smax_pool_arb"]
    den = 1 - wr * lp * L_int * smax
    if float(den.lower()) <= 0.0:
        return False, arb(999)
    G_eta = (((k_len + 3) * eta).exp() * r_sc["gamma_pf_arb"] + ((k_len + 1) * eta).exp() * wr * lp * L_out * smax) / den
    return bool(G_eta < 1), G_eta


def su3_rho1_from_row(row: dict) -> tuple[arb, arb, arb, arb]:
    ba = A(row["beta"]); gam = ba / 3
    hs_same = A(row["hsame_q"])
    hd = arb((gam * gam * A(row["v_q"])).upper())
    kl = arb(3) / 2 - 6 * A(row["hself_q"])
    g2 = arb(36) * gam * gam * (A(row["gs_q"]) ** 2)
    ea = A(row["eps_q"])
    rho1 = (arb(8) * (1 + ea) / (7 + 8 * ea)) * (kl - g2 / (8 * ea))
    return hs_same, hd, kl, rho1


def run_gate_1_su3(plant: int = 0, full_arb: bool = False) -> tuple[int, dict]:
    checks = 0
    cert_rows = json.loads((DATA_DIR / "su3_weighted_pf_cert.json").read_text(encoding="utf-8"))
    by_beta = {r["beta"]: r for r in cert_rows}
    for r in cert_rows:
        if "w_rats_num" in r:
            validate_positive_weights(r["w_rats_num"], r["w_rats_den"], f"SU(3)@{r['beta']}")

    if plant == 1:
        ctx.prec = 128
        mon, comp = build_precompiled_schur_tables(Lmax=11, Qmax=6)
        ba = A(SU3_HEADLINE_BETA); gam = ba / 3; xmax = 6 * gam; pi3 = arb.pi() / 3
        tails = compute_cauchy_tail_bounds(xmax, 11, 6)
        _, _, _, hself_u, _ = eval_box_tm4(
            mon, comp, tails,
            arb(7) / 8 * xmax, xmax, arb(5) / 8 * xmax, arb(3) / 4 * xmax,
            arb(5) / 8 * xmax, arb(3) / 4 * xmax, arb(0), pi3 / 4, gam,
        )
        require(float(hself_u.upper()) <= 0.0500, f"PLANT 1 REJECTED: bogus SU(3) H_S_self<=0.05 refuted live (box ub={float(hself_u.upper()):.6f} > 0.05)")
        return 0, {}

    if plant == 2:
        ba = A(SU3_HEADLINE_BETA); xmax = 2 * ba
        compute_cauchy_tail_bounds(xmax, 11, 6, force_bad_rho=True)
        return 0, {}

    if plant == 5:
        row_h = by_beta[SU3_HEADLINE_BETA]
        bad_w = list(row_h["w_rats_num"]); bad_w[0] = -1000
        try:
            validate_positive_weights(bad_w, row_h["w_rats_den"], "PLANT 5")
        except VerificationError as exc:
            raise VerificationError(f"PLANT 5 REJECTED: {exc}")
        return 0, {}

    if plant == 3:
        row = by_beta["7240/10000"]
        _, tmpls_150 = build_su3_axis0_templates(150)
        w_rats = validate_positive_weights(row["w_rats_num"], row["w_rats_den"], "SU3@7240")
        r_pf = certify_su3_weighted_pf_arb(tmpls_150, A(row["cS_q"]), A(row["cD_q"]), w_rats)
        require(r_pf["ok"], f"PLANT 3 REJECTED: SU(3) S-P_150 PF@7240/10000 failed (G_PF<={float(r_pf['gamma_pf_arb'].upper()):.6f} >= 1)")
        return 0, {}

    if plant == 4:
        row = by_beta["7210/10000"]
        _, tmpls_150 = build_su3_axis0_templates(150)
        w_rats = validate_positive_weights(row["w_rats_num"], row["w_rats_den"], "SU3@7210")
        hs_same, hd, _, rho1 = su3_rho1_from_row(row)
        sc_ok, sc_val = eval_su3_sclip_weighted_arb("7210/10000", 150, hs_same, hd, rho1, tmpls_150, w_rats)
        require(sc_ok, f"PLANT 4 REJECTED: SU(3) S-P_150 SC_Lip@7210/10000 failed (SC<={float(sc_val.upper()):.6f} >= 1)")
        return 0, {}

    # Live TM4 spot-audit at beta = 0.7230 (corner & interior phi) + optional full parallel box replay
    mon, comp = build_precompiled_schur_tables(Lmax=11, Qmax=6)
    ba_h = A(SU3_HEADLINE_BETA); gam_h = ba_h / 3; xmax_h = 6 * gam_h; pi3 = arb.pi() / 3
    tails_h = compute_cauchy_tail_bounds(xmax_h, 11, 6)
    _, v_spot, hsame_spot, hself_spot, gs_spot = eval_box_tm4(
        mon, comp, tails_h,
        arb(15) / 16 * xmax_h, xmax_h, arb(15) / 16 * xmax_h, xmax_h,
        arb(15) / 16 * xmax_h, xmax_h, arb(0), pi3 / 8, gam_h,
    )
    require(float(hsame_spot.upper()) > 0.085 and float(v_spot.upper()) > 0.21, "TM4 all_pi3 corner check anomaly")
    checks += 1

    if full_arb:
        box_specs = [
            (SU3_SP1_BETA, 0.2581, 0.0740, 0.0654, 0.433, 10000),
            (SU3_ISO150_BETA, 0.2628, 0.0831, 0.0745, 0.4646, 12000),
            (SU3_SCLIP_BETA, 0.2639, 0.0853, 0.0764, 0.4708, 16000),
            (SU3_HEADLINE_BETA, 0.2644, 0.0860, 0.0771, 0.4729, 20000),
        ]
        for bq, tv, ths, thself, tgs, mb in box_specs:
            rb = certify_su3_boxes_parallel(bq, tv, ths, thself, tgs, max_boxes=mb, n_workers=8)
            row = by_beta[bq]
            require(bool(rb["HS_same"] / rb["rho1"] <= A(row["cS_q"]) * arb("1.0005")), f"Full-Arb SU(3) cS drift at {bq}")
            require(bool(rb["HD"] / rb["rho1"] <= A(row["cD_q"]) * arb("1.0005")), f"Full-Arb SU(3) cD drift at {bq}")
            checks += 1

    out: dict = {}

    def compute_su3_gaps(bq: str, gamma_a: arb, rho1: arb, smax_pool: arb, s_full: arb, m_fac: arb):
        ba = A(bq)
        Ku = arb(3) / 2 - 2 * ba
        rho_hs = (arb(8) / 3) * (-12 * ba).exp()
        rho_u = Ku if float(Ku.lower()) >= float(rho_hs.lower()) else rho_hs
        lam_ab = 2 * arb(3).sqrt() * ba
        gi = two_scale_global_gap_arb(rho_u, m_fac * (1 - gamma_a) * rho1 / smax_pool, lam_ab)
        unr = two_scale_global_gap_arb(rho_u, m_fac * (1 - gamma_a) * rho1 / s_full, lam_ab)
        return gi, unr

    # 1. Exact 6x6 fmpq_mat S-P_1 @ 0.6720
    row_672 = by_beta[SU3_SP1_BETA]
    hs672, hd672, kl672, rho1_672 = su3_rho1_from_row(row_672)
    cS_672q = upper_fmpq(hs672 / rho1_672, 10_000_000)
    cD_672q = upper_fmpq(hd672 / rho1_672, 10_000_000)
    require(str(cS_672q) == row_672["cS_q"] and str(cD_672q) == row_672["cD_q"], "SU(3) 0.6720 cS/cD mismatch with JSON")
    r_sp1 = certify_stube_arb(1, cS_672q, cD_672q, compute_full_mmat=True)
    require(r_sp1["ok"], f"SU(3) S-P_1@{SU3_SP1_BETA} failed")
    gi_672, unr_672 = compute_su3_gaps(SU3_SP1_BETA, r_sp1["gamma_arb"], rho1_672, r_sp1["s_max"], r_sp1["s_max_full"], arb(1))
    out["6720"] = {"gamma": r_sp1["gamma_arb"], "s_full": r_sp1["s_max_full"], "gi": gi_672, "unr": unr_672, "kl": kl672, "rho1": rho1_672}
    checks += 1

    # 2. Isotropic S-P_150 @ 0.7110
    row_711 = by_beta[SU3_ISO150_BETA]
    hs711, hd711, kl711, rho1_711 = su3_rho1_from_row(row_711)
    cS_711q = fmpq(Q(row_711["cS_q"]).numerator, Q(row_711["cS_q"]).denominator)
    cD_711q = fmpq(Q(row_711["cD_q"]).numerator, Q(row_711["cD_q"]).denominator)
    require(bool(arb(cS_711q) >= hs711 / rho1_711) and bool(arb(cD_711q) >= hd711 / rho1_711), "SU(3) 0.7110 rational cS/cD below Arb")
    r_iso150 = certify_stube_arb(150, cS_711q, cD_711q, compute_full_mmat=True)
    require(r_iso150["ok"], f"SU(3) S-P_150 iso@{SU3_ISO150_BETA} failed")
    gi_711, unr_711 = compute_su3_gaps(SU3_ISO150_BETA, r_iso150["gamma_arb"], rho1_711, r_iso150["s_max"], r_iso150["s_max_full"], arb(1))
    out["7110"] = {"gamma": r_iso150["gamma_arb"], "s_full": r_iso150["s_max_full"], "gi": gi_711, "unr": unr_711}
    checks += 1

    # Build fast O(k) axis-0 templates for k=100, 150
    _, tmpls_100 = build_su3_axis0_templates(100)
    _, tmpls_150 = build_su3_axis0_templates(150)

    # 3. Weighted-PF + SC_Lip @ 0.7200
    row_720 = by_beta[SU3_SCLIP_BETA]
    w720 = validate_positive_weights(row_720["w_rats_num"], row_720["w_rats_den"], "SU3@7200")
    hs720, hd720, _, rho1_720 = su3_rho1_from_row(row_720)
    cS_720a = hs720 / rho1_720; cD_720a = hd720 / rho1_720
    cS_720q = fmpq(Q(row_720["cS_q"]).numerator, Q(row_720["cS_q"]).denominator)
    cD_720q = fmpq(Q(row_720["cD_q"]).numerator, Q(row_720["cD_q"]).denominator)
    require(bool(arb(cS_720q) >= cS_720a) and bool(arb(cD_720q) >= cD_720a), "SU(3) 0.7200 rational cS/cD below Arb")
    r_pf720 = certify_su3_weighted_pf_arb(tmpls_150, cS_720a, cD_720a, w720)
    require(r_pf720["ok"] and r_pf720["m_min"] == 150 and r_pf720["m_max"] == 300, "SU(3) PF@0.7200 failed")
    sc_ok_720, sc_720 = eval_su3_sclip_weighted_arb(SU3_SCLIP_BETA, 150, hs720, hd720, rho1_720, tmpls_150, w720)
    require(sc_ok_720, f"SU(3) SC_Lip@0.7200 failed: {float(sc_720.upper()):.6f}")
    s_full_720 = certify_su3_full_mmat_arb(150, cS_720q, cD_720q)
    gi_720, unr_720 = compute_su3_gaps(SU3_SCLIP_BETA, r_pf720["gamma_pf_arb"], rho1_720, r_pf720["smax_pool_arb"], s_full_720, arb(1) / 2)
    out["7200"] = {"gamma": r_pf720["gamma_pf_arb"], "sc": sc_720, "s_full": s_full_720, "gi": gi_720, "unr": unr_720}
    checks += 1

    # 4. Headline 0.7230: S-P_100 + S-P_150 PF + full-block M-matrix UNR_M
    row_h = by_beta[SU3_HEADLINE_BETA]
    wh = validate_positive_weights(row_h["w_rats_num"], row_h["w_rats_den"], "SU3@7230")
    hs_h, hd_h, kl_h, rho1_h = su3_rho1_from_row(row_h)
    cS_ha = hs_h / rho1_h; cD_ha = hd_h / rho1_h
    cS_hq = fmpq(Q(row_h["cS_q"]).numerator, Q(row_h["cS_q"]).denominator)
    cD_hq = fmpq(Q(row_h["cD_q"]).numerator, Q(row_h["cD_q"]).denominator)
    require(bool(arb(cS_hq) >= cS_ha) and bool(arb(cD_hq) >= cD_ha), "SU(3) 0.7230 rational cS/cD below Arb")
    r100_h = certify_su3_weighted_pf_arb(tmpls_100, cS_ha, cD_ha, wh)
    r150_h = certify_su3_weighted_pf_arb(tmpls_150, cS_ha, cD_ha, wh)
    require(r100_h["ok"] and r150_h["ok"], "SU(3) PF@0.7230 failed")
    require(r150_h["m_min"] == 150 and r150_h["m_max"] == 300, "Unexpected SU(3) S-P_150 cover multiplicities")
    s_full_h = certify_su3_full_mmat_arb(150, cS_hq, cD_hq)
    gi100_h, unr100_h = compute_su3_gaps(SU3_HEADLINE_BETA, r100_h["gamma_pf_arb"], rho1_h, r100_h["smax_pool_arb"], s_full_h, arb(1) / 2)
    gi150_h, unr150_h = compute_su3_gaps(SU3_HEADLINE_BETA, r150_h["gamma_pf_arb"], rho1_h, r150_h["smax_pool_arb"], s_full_h, arb(1) / 2)
    out["7230_100"] = {"gamma": r100_h["gamma_pf_arb"], "s_full": s_full_h, "gi": gi100_h, "unr": unr100_h}
    out["7230_150"] = {"gamma": r150_h["gamma_pf_arb"], "s_full": s_full_h, "gi": gi150_h, "unr": unr150_h, "kl": kl_h, "rho1": rho1_h}
    checks += 2

    # 5. Confirm 0.7240 saturation failure live
    row_f = by_beta["7240/10000"]
    wf = validate_positive_weights(row_f["w_rats_num"], row_f["w_rats_den"], "SU3@7240")
    hs_f, hd_f, _, rho1_f = su3_rho1_from_row(row_f)
    r_fail = certify_su3_weighted_pf_arb(tmpls_150, hs_f / rho1_f, hd_f / rho1_f, wf)
    require(not r_fail["ok"], "Expected SU(3) S-P_150 PF@7240/10000 to fail")
    out["7240_fail"] = r_fail["gamma_pf_arb"]
    checks += 1

    print(
        f"  [Gate 1 4D SU(3)] PASS: S-P_1@0.6720 G0<={float(r_sp1['gamma_arb'].upper()):.6f} | "
        f"S-P_150 iso@0.7110 G0<={float(r_iso150['gamma_arb'].upper()):.6f} | "
        f"SC_Lip@0.7200 SC<={float(sc_720.upper()):.6f} | "
        f"PF150@0.7230 G_PF<={float(r150_h['gamma_pf_arb'].upper()):.6f} "
        f"s_full<={float(s_full_h.upper()):.4f} GI>={float(gi150_h.lower()):.3e} UNR_M>={float(unr150_h.lower()):.3e} (0.7240 FAIL)",
        flush=True,
    )
    return checks, out


# =============================================================================
# GATE 2: 4D SU(2) PARITY-CODE COUPLINGS + 48-CLASS WEIGHTED PF + M-MATRIX
# =============================================================================
SU2_MP = {
    "m1_sq": (12, 100), "m1_6_sq": (12, 100), "star_sq": (15, 100),
    "c5_star": (22, 100), "c6_star": (25, 100),
    "c5_pm": (18, 100), "c6_pm": (22, 100),
    "c5_std": (5, 100), "c6_std": (25, 100),
}


def r1_r2_arb(t: arb):
    if bool(t == 0):
        return arb(1), arb(1)
    s1 = arb(0); s2 = arb(0); s3 = arb(0)
    tk = arb(1); fk = arb(1)
    for k in range(85):
        if k > 0:
            tk = tk * t; fk = fk * k
        d1 = fk * fk * (k + 1)
        s1 += tk / d1; s2 += 2 * tk / (d1 * (k + 2)); s3 += 6 * tk / (d1 * (k + 2) * (k + 3))
    tail = (t ** 85) / (arb(math.factorial(85)) * arb(math.factorial(86))) * 16
    iv = arb(0).union(tail)
    return (s2 + iv) / (s1 + iv), (s3 + iv) / (s1 + iv)


def precompute_boxes_1d(beta: arb, u_max: int, n_grid: int):
    u_pts = [arb(u_max) * k / n_grid for k in range(n_grid + 1)]
    r_pts = [r1_r2_arb((beta * beta * u) / 4) for u in u_pts]
    boxes = []
    for i in range(n_grid):
        u_lo, u_hi = u_pts[i], u_pts[i + 1]
        t_lo = (beta * beta * u_lo) / 4; t_hi = (beta * beta * u_hi) / 4
        r1_iv = r_pts[i + 1][0].union(r_pts[i][0])
        r2_iv = r_pts[i + 1][1].union(r_pts[i][1])
        t_iv = t_lo.union(t_hi)
        g_iv = (beta / 4) * r1_iv
        gpar_iv = beta * (1 - (arb(3) / 4) * r1_iv - (t_iv / 4) * (r1_iv * r1_iv))
        f2_hi = arb(((beta * beta / 24) * r2_iv).upper())
        boxes.append((u_lo, u_hi, g_iv, gpar_iv, f2_hi))
    return boxes


def gronwall_theta_arb(a_tot: arb) -> arb:
    ea = a_tot.exp()
    return ea / 4 + ea * (ea - 1) / arb(12).sqrt()


def solve_poly_majorant_1d(boxes_1d, h_ubs, moments_arb, use_u3: bool = False, plant_bad_box: bool = False):
    A_ub = []; b_ub = []; b_list = []
    for (u_lo, _, _, _, _), h_ub in zip(boxes_1d, h_ubs):
        bs = (arb(1), u_lo, u_lo * u_lo, u_lo ** 3) if use_u3 else (arb(1), u_lo, u_lo * u_lo)
        b_list.append((h_ub, bs))
        A_ub.append([-float(b.lower()) for b in bs])
        b_ub.append(-float(h_ub.upper()))
    c_obj = [1.0] + [float(m.upper()) for m in (moments_arb[:3] if use_u3 else moments_arb[:2])]
    res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=(0, None), method="highs")
    require(bool(res.success), "1D poly majorant LP failed")
    a_arb = [arb(fmpq(math.ceil(max(0.0, x) * 1.0005 * 1e12) + 1, 10 ** 12)) for x in res.x]
    max_slack = arb(0)
    for h_ub, bs in b_list:
        lhs = sum((a * b for a, b in zip(a_arb, bs)), arb(0))
        if bool(h_ub > lhs):
            d = h_ub - lhs
            if bool(d > max_slack):
                max_slack = d
    if bool(max_slack > 0):
        a_arb[0] += max_slack * arb("1.01") + arb("1e-12")
    if plant_bad_box:
        a_arb[0] -= arb("0.01")
    for h_ub, bs in b_list:
        lhs = sum((a * b for a, b in zip(a_arb, bs)), arb(0))
        require(bool(lhs >= h_ub), f"PLANT 10 REJECTED: 1D SU(2) box majorant violated ({lhs} < {h_ub})")
    moms = (arb(1),) + (moments_arb[:3] if use_u3 else moments_arb[:2])
    return sum((a * m for a, m in zip(a_arb, moms)), arb(0)), a_arb


def solve_poly_majorant_2d_cross(boxes_2d, h_ub_fn, M2: arb, M4: arb, M6: arb, symmetric: bool = True):
    n = len(boxes_2d); A_ub = []; b_ub = []; b_list = []
    if symmetric:
        for i in range(n):
            b_i = boxes_2d[i]; u_lo = b_i[0]; u2 = u_lo * u_lo; u3 = u2 * u_lo
            for j in range(i, n):
                b_j = boxes_2d[j]; v_lo = b_j[0]; v2 = v_lo * v_lo; v3 = v2 * v_lo
                h_ub = h_ub_fn(b_i, b_j)
                bs = (arb(1), (u_lo + v_lo) / 2, u_lo * v_lo, (u2 + v2) / 2, (u3 + v3) / 2, (u2 * v_lo + u_lo * v2) / 2)
                b_list.append((h_ub, bs))
                A_ub.append([-float(b.lower()) for b in bs])
                b_ub.append(-float(h_ub.upper()))
        c_obj = [1.0, float(M2.upper()), float(M4.upper()), float(M4.upper()), float(M6.upper()), float(M6.upper())]
        moms = (arb(1), M2, M4, M4, M6, M6)
    else:
        for i in range(n):
            b_i = boxes_2d[i]; u_lo = b_i[0]; u2 = u_lo * u_lo; u3 = u2 * u_lo
            for j in range(n):
                b_j = boxes_2d[j]; v_lo = b_j[0]; v2 = v_lo * v_lo; v3 = v2 * v_lo
                h_ub = h_ub_fn(b_i, b_j)
                bs = (arb(1), u_lo, v_lo, u_lo * v_lo, u2, v2, u3, v3, u2 * v_lo, u_lo * v2)
                b_list.append((h_ub, bs))
                A_ub.append([-float(b.lower()) for b in bs])
                b_ub.append(-float(h_ub.upper()))
        c_obj = [1.0, float(M2.upper()), float(M2.upper()), float(M4.upper()), float(M4.upper()), float(M4.upper()),
                 float(M6.upper()), float(M6.upper()), float(M6.upper()), float(M6.upper())]
        moms = (arb(1), M2, M2, M4, M4, M4, M6, M6, M6, M6)
    res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=(0, None), method="highs")
    require(bool(res.success), "2D cross poly majorant LP failed")
    a_arb = [arb(fmpq(math.ceil(max(0.0, x) * 1.0002 * 1e12) + 1, 10 ** 12)) for x in res.x]
    max_slack = arb(0)
    for h_ub, bs in b_list:
        lhs = sum((a * b for a, b in zip(a_arb, bs)), arb(0))
        if bool(h_ub > lhs):
            d = h_ub - lhs
            if bool(d > max_slack):
                max_slack = d
    if bool(max_slack > 0):
        a_arb[0] += max_slack * arb("1.005") + arb("1e-12")
    for h_ub, bs in b_list:
        lhs = sum((a * b for a, b in zip(a_arb, bs)), arb(0))
        require(bool(lhs >= h_ub), f"2D cross box majorant failed: {lhs} < {h_ub}")
    return sum((a * m for a, m in zip(a_arb, moms)), arb(0)), a_arb


def build_G7_root(root: int, c_q: fmpq):
    verts = [v for v in range(8) if v != root]
    v2i = {v: i for i, v in enumerate(verts)}
    M = fmpq_mat(7, 7)
    for i, v in enumerate(verts):
        for j, w in enumerate(verts):
            if i == j:
                M[i, j] = fmpq(1)
            elif (w in K_ADJ[v]) and not ({v, w} == {0, 2}):
                M[i, j] = -c_q
            else:
                M[i, j] = fmpq(0)
    G = M.inv()
    require(all(G[i, j] >= 0 for i in range(7) for j in range(7)), "G7 negative")
    return verts, v2i, G


def bound_M4_set(S_verts, pair_mean, u2_avg_deg6, t_dist, q2_ub) -> arb:
    t_34 = (arb(3) / 4) * u2_avg_deg6
    M4 = arb(0)
    for a in S_verts:
        for b in S_verts:
            for d in S_verts:
                for e in S_verts:
                    if a == b and d == e:
                        M4 += arb(1)
                    elif a == b:
                        M4 += pair_mean[(d, e)]
                    elif d == e:
                        M4 += pair_mean[(a, b)]
                    elif (a == d and b == e) or (a == e and b == d):
                        M4 += q2_ub
                    elif a == d:
                        M4 += pair_mean[(b, e)] / 4 + t_34
                    elif a == e:
                        M4 += pair_mean[(b, d)] / 4 + t_34
                    elif b == d:
                        M4 += pair_mean[(a, e)] / 4 + t_34
                    elif b == e:
                        M4 += pair_mean[(a, d)] / 4 + t_34
                    else:
                        M4 += t_dist
    cap = arb(len(S_verts) ** 4)
    return M4 if bool(M4 < cap) else cap


def bound_M6_general(S_verts, pair_mean, u2_avg_deg6, t_dist, q2_ub, c_max_1, F1_max_L2, c6_star, F1_6_L2) -> arb:
    t_34 = (arb(3) / 4) * u2_avg_deg6
    M_b4_nonid = q2_ub if bool(q2_ub >= t_dist) else t_dist
    t_34_b4 = M_b4_nonid / 4 + t_34
    M_in_max = M_b4_nonid if bool(M_b4_nonid >= t_34_b4) else t_34_b4
    rem6_max = F1_max_L2 * q2_ub.sqrt()
    rem6_d6 = F1_6_L2 * q2_ub.sqrt()
    cand_hi = (5 * c_max_1 * M_in_max + rem6_max) / (1 - c_max_1)
    cand_lo = (c_max_1 * M_in_max + rem6_max) / (1 - 5 * c_max_1)
    t_deg1_6 = cand_hi if bool(cand_hi >= cand_lo) else cand_lo

    def b4(a, b, d, e):
        if a == b and d == e:
            return arb(1)
        if a == b:
            return pair_mean[(d, e)]
        if d == e:
            return pair_mean[(a, b)]
        if (a == d and b == e) or (a == e and b == d):
            return q2_ub
        if a == d:
            return pair_mean[(b, e)] / 4 + t_34
        if a == e:
            return pair_mean[(b, d)] / 4 + t_34
        if b == d:
            return pair_mean[(a, e)] / 4 + t_34
        if b == e:
            return pair_mean[(a, d)] / 4 + t_34
        return t_dist

    b4_cache = {(a, b, d, e): b4(a, b, d, e) for a in range(8) for b in range(8) for d in range(8) for e in range(8)}
    M6 = arb(0)
    for r1 in S_verts:
        for r2 in S_verts:
            for r3 in S_verts:
                for r4 in S_verts:
                    for r5 in S_verts:
                        for r6 in S_verts:
                            if r1 == r2:
                                M6 += b4_cache[(r3, r4, r5, r6)]; continue
                            if r3 == r4:
                                M6 += b4_cache[(r1, r2, r5, r6)]; continue
                            if r5 == r6:
                                M6 += b4_cache[(r1, r2, r3, r4)]; continue
                            tup = (r1, r2, r3, r4, r5, r6)
                            cnt = {}
                            for x in tup:
                                cnt[x] = cnt.get(x, 0) + 1
                            deg1_v = next((x for x, m in cnt.items() if m == 1), None)
                            if deg1_v is not None:
                                pairs = [(r1, r2), (r3, r4), (r5, r6)]
                                p0 = None; rest = []
                                for pr in pairs:
                                    if deg1_v in pr and p0 is None:
                                        p0 = (deg1_v, pr[1] if pr[0] == deg1_v else pr[0])
                                    else:
                                        rest.append(pr)
                                b_v = p0[1]; (c_v, d_v), (e_v, f_v) = rest[0], rest[1]
                                s = arb(0)
                                for k in K_ADJ[deg1_v]:
                                    if k == b_v:
                                        s += b4_cache[(c_v, d_v, e_v, f_v)]
                                    elif k in (c_v, d_v, e_v, f_v):
                                        occ = (1 if k == c_v else 0) + (1 if k == d_v else 0) + (1 if k == e_v else 0) + (1 if k == f_v else 0)
                                        if occ == 1:
                                            if k == c_v:
                                                s += b4_cache[(b_v, d_v, e_v, f_v)] / 4 + t_34
                                            elif k == d_v:
                                                s += b4_cache[(b_v, c_v, e_v, f_v)] / 4 + t_34
                                            elif k == e_v:
                                                s += b4_cache[(b_v, f_v, c_v, d_v)] / 4 + t_34
                                            else:
                                                s += b4_cache[(b_v, e_v, c_v, d_v)] / 4 + t_34
                                        else:
                                            s += q2_ub
                                    else:
                                        s += t_deg1_6
                                val = c6_star * s + rem6_d6
                                M6 += val if bool(val < t_deg1_6) else t_deg1_6
                                continue
                            deg2_v = next((x for x, m in cnt.items() if m == 2), None)
                            if deg2_v is not None:
                                pairs = [(r1, r2), (r3, r4), (r5, r6)]
                                with_v = [pr for pr in pairs if deg2_v in pr]
                                without_v = [pr for pr in pairs if deg2_v not in pr]
                                if len(with_v) == 2:
                                    o1 = with_v[0][1] if with_v[0][0] == deg2_v else with_v[0][0]
                                    o2 = with_v[1][1] if with_v[1][0] == deg2_v else with_v[1][0]
                                    o3, o4 = without_v[0]
                                    M6 += b4_cache[(o1, o2, o3, o4)] / 4 + t_34
                                    continue
                            M6 += q2_ub
    cap = arb(len(S_verts) ** 6)
    return M6 if bool(M6 < cap) else cap


_SU2_CACHE = {}


def compute_su2_couplings_fine(beta_q: str, a_extra=None, plant_bad_box: bool = False):
    key = (beta_q, None if a_extra is None else str(a_extra.mid()), plant_bad_box)
    if key in _SU2_CACHE:
        return _SU2_CACHE[key]
    a_ext = arb(0) if a_extra is None else a_extra
    b_frac = Q(beta_q); beta = arb(fmpq(b_frac.numerator, b_frac.denominator))
    c = beta / 4; c_q = fmpq(b_frac.numerator, 4 * b_frac.denominator)
    I_vals = [In_arb(nu, beta, terms=75) for nu in range(1, 13)]
    u = [I_vals[n] / I_vals[0] for n in range(12)]
    u1, u2 = u[1], u[2]; four_u1 = 4 * u1
    g5_lo = (beta / 4) * r1_r2_arb((beta * beta * 25) / 4)[0]
    g6_lo = (beta / 4) * r1_r2_arb((beta * beta * 36) / 4)[0]

    def mix_q(lo, hi, num, den):
        fa = arb(fmpq(num, den))
        return (1 - fa) * lo + fa * hi

    c_m1_sq = mix_q(g5_lo * g5_lo, c * c, *SU2_MP["m1_sq"])
    c_m1_6_sq = mix_q(g6_lo * g6_lo, c * c, *SU2_MP["m1_6_sq"])
    c_star_sq = mix_q(g5_lo * g5_lo, c * c, *SU2_MP["star_sq"])
    c5_star = mix_q(g5_lo, c, *SU2_MP["c5_star"])
    c6_star = mix_q(g6_lo, c, *SU2_MP["c6_star"])
    c5_pm = mix_q(g5_lo, c, *SU2_MP["c5_pm"])
    c6_pm = mix_q(g6_lo, c, *SU2_MP["c6_pm"])
    c5_std = mix_q(g5_lo, c, *SU2_MP["c5_std"])
    c6_std = mix_q(g6_lo, c, *SU2_MP["c6_std"])

    boxes_5_1d = precompute_boxes_1d(beta, 25, n_grid=220)
    boxes_6_1d = precompute_boxes_1d(beta, 36, n_grid=220)
    boxes_5_2d = precompute_boxes_1d(beta, 25, n_grid=70)
    boxes_6_2d = precompute_boxes_1d(beta, 36, n_grid=50)

    G7_by_root = {r: build_G7_root(r, c_q) for r in range(8)}

    def disp7(root, v, forced):
        _, v2i7, G7 = G7_by_root[root]
        return c * arb(G7[v2i7[v], v2i7[forced]])

    pair_mean = {}
    for i in range(8):
        for j in range(i + 1, 8):
            best = None
            for r, tgt in ((i, j), (j, i)):
                _, v2i, G = G7_by_root[r]
                nbrs_r = [k for k in K_ADJ[r] if not ({r, k} == {0, 2})]
                val = sum((c * arb(G[v2i[tgt], v2i[k]]) for k in nbrs_r), arb(0))
                if best is None or bool(val < best):
                    best = val
            pair_mean[(i, j)] = pair_mean[(j, i)] = best

    N0 = [3, 4, 5, 6, 7]; N2 = [1, 4, 5, 6, 7]

    def make_1d_hubs(boxes_1d, c_i):
        h_L1, h_L2sq, h_gradsq = [], [], []
        for _, u_hi, g_iv, gpar_iv, _ in boxes_1d:
            d1 = abs(g_iv - c_i).upper(); d2 = abs(gpar_iv - c_i).upper()
            dm = d1 if bool(d1 >= d2) else d2
            h_L1.append(arb(d1) * u_hi.sqrt())
            h_L2sq.append(arb(d1) * arb(d1) * u_hi)
            h_gradsq.append(arb(dm) * arb(dm))
        return h_L1, h_L2sq, h_gradsq

    h5_pm_L1, _, _ = make_1d_hubs(boxes_5_1d, c5_pm)
    h6_pm_L1, _, _ = make_1d_hubs(boxes_6_1d, c6_pm)
    _, h5_std_L2sq, _ = make_1d_hubs(boxes_5_1d, c5_std)
    _, h6_std_L2sq, _ = make_1d_hubs(boxes_6_1d, c6_std)
    _, h5_L2sq, h5_gradsq = make_1d_hubs(boxes_5_1d, c5_star)
    _, h6_L2sq, h6_gradsq = make_1d_hubs(boxes_6_1d, c6_star)
    h6_u2_box = [b[4] * b[1] for b in boxes_6_1d]

    def get_M2s(pm, M4_d6_cur=None, M6_d6_cur=None):
        M2_H0 = arb(5) + sum((2 * pm[(N0[i], N0[j])] for i in range(5) for j in range(i + 1, 5)), arb(0))
        M2_d6 = max([M2_H0] + [arb(6) + sum((2 * pm[(na[i], na[j])] for i in range(6) for j in range(i + 1, 6)), arb(0))
                               for a in (1, 3, 4, 5, 6, 7) for na in [K_ADJ[a]]], key=lambda x: float(x.upper()))
        u2_lin = (beta * beta / 24) * M2_d6
        if M4_d6_cur is not None:
            moms = (M2_d6, M4_d6_cur, M6_d6_cur) if M6_d6_cur is not None else (M2_d6, M4_d6_cur)
            u2_box = solve_poly_majorant_1d(boxes_6_1d, h6_u2_box, moms, use_u3=(M6_d6_cur is not None))[0]
            u2_d6 = u2_box if bool(u2_box < u2_lin) else u2_lin
        else:
            u2_d6 = u2_lin
        q2 = arb(1) / 4 + (arb(3) / 4) * u2_d6
        if bool(q2 > 1):
            q2 = arb(1)
        return M2_H0, M2_d6, u2_d6, q2

    M2_H0, M2_deg6, u2_avg_deg6, q2_ub = get_M2s(pair_mean)
    t_dist = c * M2_deg6.sqrt() * q2_ub.sqrt()
    M4_H0 = bound_M4_set(N0, pair_mean, u2_avg_deg6, t_dist, q2_ub)
    M4_deg6 = max([bound_M4_set(K_ADJ[a], pair_mean, u2_avg_deg6, t_dist, q2_ub) for a in (1, 3, 4, 5, 6, 7)], key=lambda x: float(x.upper()))
    M6_H0 = 25 * M4_H0; M6_deg6 = 36 * M4_deg6
    h_Fstar_m1_L1 = lambda bi, bj: arb(abs(bi[2] * bj[2] - c_m1_sq).upper()) * (bi[1] * bj[1]).sqrt()
    h_Fstar6_m1_L1 = lambda bi, bj: arb(abs(bi[2] * bj[2] - c_m1_6_sq).upper()) * (bi[1] * bj[1]).sqrt()

    for _it in range(7):
        use3_5 = (_it >= 1); use3_6 = (_it >= 2)
        moms5 = (M2_H0, M4_H0, M6_H0) if use3_5 else (M2_H0, M4_H0)
        moms6 = (M2_deg6, M4_deg6, M6_deg6) if use3_6 else (M2_deg6, M4_deg6)
        F1_5_L1, _ = solve_poly_majorant_1d(boxes_5_1d, h5_pm_L1, moms5, use_u3=use3_5, plant_bad_box=(plant_bad_box and _it == 0))
        F1_6_L1, _ = solve_poly_majorant_1d(boxes_6_1d, h6_pm_L1, moms6, use_u3=use3_6)
        F1_5_L2 = solve_poly_majorant_1d(boxes_5_1d, h5_L2sq, moms5, use_u3=use3_5)[0].sqrt()
        F1_6_L2 = solve_poly_majorant_1d(boxes_6_1d, h6_L2sq, moms6, use_u3=use3_6)[0].sqrt()
        Fstar_m1_L1, _ = solve_poly_majorant_2d_cross(boxes_5_2d, h_Fstar_m1_L1, M2_H0, M4_H0, M6_H0, symmetric=True)
        Fstar6_m1_L1, _ = solve_poly_majorant_2d_cross(boxes_6_2d, h_Fstar6_m1_L1, M2_deg6, M4_deg6, M6_deg6, symmetric=True)
        for _p in range(12):
            for i in range(8):
                for j in range(i + 1, 8):
                    best = pair_mean[(i, j)]
                    for integ, other in ((i, j), (j, i)):
                        nbrs_i = [k for k in K_ADJ[integ] if not ({integ, k} == {0, 2})]
                        ci = c5_pm if integ in (0, 2) else c6_pm
                        f1 = F1_5_L1 if integ in (0, 2) else F1_6_L1
                        s = sum((arb(1) if k == other else pair_mean[(k, other)] for k in nbrs_i), arb(0))
                        cand = ci * s + f1
                        if bool(cand < best):
                            best = cand
                    pair_mean[(i, j)] = pair_mean[(j, i)] = best
            m1_2s = c_m1_sq * (arb(4) + sum((pair_mean[(r, t)] for r in N0 for t in N2 if r != t), arb(0))) + Fstar_m1_L1
            if bool(m1_2s < pair_mean[(0, 2)]):
                pair_mean[(0, 2)] = pair_mean[(2, 0)] = m1_2s
            for (i, j) in ((4, 5), (6, 7)):
                ni = K_ADJ[i]; nj = K_ADJ[j]
                val = c_m1_6_sq * (arb(6) + sum((pair_mean[(r, t)] for r in ni for t in nj if r != t), arb(0))) + Fstar6_m1_L1
                if bool(val < pair_mean[(i, j)]):
                    pair_mean[(i, j)] = pair_mean[(j, i)] = val
        M2_H0, M2_deg6, u2_avg_deg6, q2_ub = get_M2s(pair_mean, M4_deg6, M6_deg6 if use3_6 else None)
        pm_max = max(pair_mean.values(), key=lambda x: float(x.upper()))
        t_3 = pm_max / 4 + (arb(3) / 4) * u2_avg_deg6
        rem_4 = F1_6_L2 * q2_ub.sqrt()
        t_fp = max([
            (c6_star * (2 * t_3) + rem_4) / (1 - 4 * c6_star),
            (c6_star * (pm_max + t_3) + rem_4) / (1 - 4 * c6_star),
            (c6_star * (pm_max + 2 * t_3) + rem_4) / (1 - 3 * c6_star),
        ], key=lambda x: float(x.upper()))
        t_raw = c * M2_deg6.sqrt() * q2_ub.sqrt()
        t_dist = t_fp if bool(t_fp < t_raw) else t_raw
        M4_H0 = bound_M4_set(N0, pair_mean, u2_avg_deg6, t_dist, q2_ub)
        M4_deg6 = max([bound_M4_set(K_ADJ[a], pair_mean, u2_avg_deg6, t_dist, q2_ub) for a in (1, 3, 4, 5, 6, 7)], key=lambda x: float(x.upper()))
        c_max_1 = max(c5_star, c6_star, key=lambda x: float(x.upper()))
        F1_max_L2 = max(F1_5_L2, F1_6_L2, key=lambda x: float(x.upper()))
        M6_H0 = bound_M6_general(N0, pair_mean, u2_avg_deg6, t_dist, q2_ub, c_max_1, F1_max_L2, c6_star, F1_6_L2)
        if _it >= 1:
            m6_1 = bound_M6_general(K_ADJ[1], pair_mean, u2_avg_deg6, t_dist, q2_ub, c_max_1, F1_max_L2, c6_star, F1_6_L2)
            m6_4 = bound_M6_general(K_ADJ[4], pair_mean, u2_avg_deg6, t_dist, q2_ub, c_max_1, F1_max_L2, c6_star, F1_6_L2)
            M6_deg6 = m6_1 if bool(m6_1 >= m6_4) else m6_4

    m1_ub = pair_mean[(0, 2)]
    F1_5_L2 = solve_poly_majorant_1d(boxes_5_1d, h5_L2sq, (M2_H0, M4_H0, M6_H0), use_u3=True)[0].sqrt()
    F1_5_grad = solve_poly_majorant_1d(boxes_5_1d, h5_gradsq, (M2_H0, M4_H0, M6_H0), use_u3=True)[0].sqrt()
    F1_6_L2 = solve_poly_majorant_1d(boxes_6_1d, h6_L2sq, (M2_deg6, M4_deg6, M6_deg6), use_u3=True)[0].sqrt()
    F1_6_grad = solve_poly_majorant_1d(boxes_6_1d, h6_gradsq, (M2_deg6, M4_deg6, M6_deg6), use_u3=True)[0].sqrt()
    Fstar_L2 = solve_poly_majorant_2d_cross(
        boxes_5_2d, lambda bi, bj: (arb(abs(bi[2] * bj[2] - c_star_sq).upper()) ** 2) * bi[1] * bj[1],
        M2_H0, M4_H0, M6_H0, symmetric=True,
    )[0].sqrt()

    def h_gradFstar_sq(bi, bj):
        d1 = abs(bi[2] * bj[2] - c_star_sq).upper(); d2 = abs(bi[3] * bj[2] - c_star_sq).upper()
        dm = arb(d1 if bool(d1 >= d2) else d2)
        return dm * dm * bj[1]

    gradFstar_L2 = solve_poly_majorant_2d_cross(boxes_5_2d, h_gradFstar_sq, M2_H0, M4_H0, M6_H0, symmetric=False)[0].sqrt()
    eu2_prod = solve_poly_majorant_2d_cross(boxes_5_2d, lambda bi, bj: bi[4] * bj[4] * bi[1] * bj[1], M2_H0, M4_H0, M6_H0, symmetric=True)[0]
    u2_sq_L2 = solve_poly_majorant_2d_cross(boxes_5_2d, lambda bi, bj: (bi[4] * bj[4] * bi[1] * bj[1]) ** 2, M2_H0, M4_H0, M6_H0, symmetric=True)[0].sqrt()
    u2_dir_L1 = solve_poly_majorant_2d_cross(boxes_5_2d, lambda bi, bj: bi[4] * bi[1].sqrt() * bj[4] * bj[1], M2_H0, M4_H0, M6_H0, symmetric=False)[0]
    u2_grad_L2 = solve_poly_majorant_2d_cross(boxes_5_2d, lambda bi, bj: (bi[4] * bi[4] * bi[1]) * (bj[4] * bj[4] * bi[1] * bj[1]), M2_H0, M4_H0, M6_H0, symmetric=False)[0].sqrt()

    c2_coeff = 3 * u2 * eu2_prod
    R2_n2 = 3 * c2_coeff; gR2_n2_geo = 4 * c2_coeff; gR2_n2_ch = 6 * c2_coeff; HR2_n2_ch = 8 * c2_coeff
    R2_ge3 = arb(0); gR2_ge3 = arb(0); HR2_ge3 = arb(0)
    for n_h in range(3, 10):
        cn = arb(n_h + 1) * u[n_h]
        eun_1 = (beta ** (2 * n_h)) / (arb(4 ** n_h) * arb(math.factorial(n_h + 1) ** 2)) * (arb(25) ** (n_h - 3)) * M6_H0
        un5 = In_arb(n_h + 1, 5 * beta, terms=75) / In_arb(1, 5 * beta, terms=75)
        eun = eun_1 if bool(eun_1 < un5 * un5) else (un5 * un5)
        ms = [abs(n_h - 2 * j) for j in range(n_h + 1)]
        R2_ge3 += cn * eun * arb(n_h + 1); gR2_ge3 += cn * eun * arb(sum(ms)); HR2_ge3 += cn * eun * arb(sum(m * m for m in ms))
    r_geo = beta / 24
    require(bool(arb(3) / 2 * r_geo < arb(1) / 2), "r_geo tail invalid")
    tf = u[9] * r_geo / (1 - (arb(3) / 2) * r_geo)
    R2_ge3 += arb(200) * tf; gR2_ge3 += arb(2000) * tf; HR2_ge3 += arb(25000) * tf

    R2_ub = R2_n2 + R2_ge3; gR2_ub = gR2_n2_geo + gR2_ge3
    q = four_u1 * m1_ub; delta = q + R2_ub
    require(bool(delta < arb(1) / 2), f"delta >= 1/2 at {beta_q}")
    g_hi = (1 + R2_ub / (1 - q)).log()
    g_lo_m = (1 - q - R2_ub).log() + q; g_lo_p = (1 + q - R2_ub).log() - q
    g_lo = g_lo_m if bool(g_lo_m <= g_lo_p) else g_lo_p
    a_two_stars = g_hi - g_lo; a_tot = a_two_stars + a_ext
    b_lin_tot = 4 * beta + 2 * q
    require(bool(b_lin_tot <= arb(5) / 2), f"b_lin_tot > 5/2 at {beta_q}")
    theta_G = gronwall_theta_arb(a_tot); pf_G = (2 * a_tot).exp() / 3
    c_W_chord = theta_G * beta

    d012 = q + R2_n2; inv_d = 1 / (1 - d012)
    L_pure_self = q * q * (inv_d * inv_d + inv_d ** 4).sqrt()
    H_012_ch = L_pure_self + (R2_n2 * q + HR2_n2_ch) * inv_d + (q * gR2_n2_ch + gR2_n2_geo * q + gR2_n2_geo * gR2_n2_ch) * (inv_d * inv_d)
    dA012 = q + gR2_n2_geo; H_A012 = q + HR2_n2_ch
    H_tail_geo = (
        HR2_ge3 / (1 - delta) + R2_ge3 * H_A012 / ((1 - delta) * (1 - d012))
        + (gR2_ge3 * (dA012 + gR2_ge3) + dA012 * gR2_ge3) / ((1 - delta) ** 2)
        + (dA012 * dA012) * 2 * R2_ge3 * (1 + delta) / (((1 - delta) ** 2) * ((1 - d012) ** 2))
    )
    c_self_chord = theta_G * q + pf_G * (H_012_ch + (arb.pi() / 2) * H_tail_geo)

    F1_5_std_L2 = solve_poly_majorant_1d(boxes_5_1d, h5_std_L2sq, (M2_H0, M4_H0, M6_H0), use_u3=True)[0].sqrt()
    F1_6_std_L2 = solve_poly_majorant_1d(boxes_6_1d, h6_std_L2sq, (M2_deg6, M4_deg6, M6_deg6), use_u3=True)[0].sqrt()
    c_std_max = max(c5_std, c6_std, key=lambda x: float(x.upper()))
    F1_std_max = max(F1_5_std_L2, F1_6_std_L2, key=lambda x: float(x.upper()))
    b_q_v = 30 * c_std_max * q2_ub.sqrt()
    c_q_term = 6 * q2_ub + 30 * F1_std_max * q2_ub.sqrt()
    sqrt_Vmax = (b_q_v + (b_q_v * b_q_v + 4 * c_q_term).sqrt()) / 2
    Eh5_sq = 5 * q2_ub + 20 * (c6_std * sqrt_Vmax + F1_6_std_L2) * q2_ub.sqrt()
    std_psi_b = min(c5_std * Eh5_sq.sqrt() + F1_5_std_L2, q2_ub.sqrt(), key=lambda x: float(x.upper()))

    dpsi_t2_mid = beta * std_psi_b * Fstar_L2; dpsi_cs_mid = beta * q2_ub.sqrt() * Fstar_L2

    def bound_dpsi_mid(a, b):
        best = dpsi_cs_mid
        for _, forced in ((a, b), (b, a)):
            ind = (1 if forced in N0 else 0) + (1 if forced in N2 else 0)
            cand = (beta / arb(12).sqrt()) * arb(ind) * gradFstar_L2 + dpsi_t2_mid
            if bool(cand < best):
                best = cand
        return best

    dvec_cache = {}

    def get_dvec(root, forced):
        kdv = (root, forced)
        if kdv in dvec_cache:
            return dvec_cache[kdv]
        dv = {v: disp7(root, v, forced) for v in range(8) if v != root}
        for _ in range(30):
            new_dv = dict(dv)
            for v in range(8):
                if v == root:
                    continue
                nbrs_v = [k for k in K_ADJ[v] if k != root and not ({v, k} == {0, 2})]
                ci = c5_star if v in (0, 2) else c6_star
                f1_l2 = F1_5_L2 if v in (0, 2) else F1_6_L2
                f1_gr = F1_5_grad if v in (0, 2) else F1_6_grad
                s_lin = sum((dv[k] for k in nbrs_v), arb(0))
                if v == forced:
                    rem = min(beta * std_psi_b * f1_l2, beta * q2_ub.sqrt() * f1_l2, key=lambda x: float(x.upper()))
                    cand = c + ci * s_lin + rem
                else:
                    ind = 1 if forced in nbrs_v else 0
                    rem = min((beta / arb(12).sqrt()) * arb(ind) * f1_gr + beta * std_psi_b * f1_l2, beta * q2_ub.sqrt() * f1_l2, key=lambda x: float(x.upper()))
                    cand = ci * s_lin + rem
                if bool(cand < new_dv[v]):
                    new_dv[v] = cand
            dv = new_dv
        dvec_cache[kdv] = dv
        return dv

    def build_dpair_table(a, b):
        da = get_dvec(a, b); db = get_dvec(b, a)
        tbl = {}
        for rho in range(8):
            for tau in range(rho + 1, 8):
                if {rho, tau} == {a, b}:
                    v = min(da[b], db[a], key=lambda x: float(x.upper()))
                elif rho in (a, b):
                    v = da[tau] if rho == a else db[tau]
                elif tau in (a, b):
                    v = da[rho] if tau == a else db[rho]
                else:
                    v = min(da[rho] + da[tau], db[rho] + db[tau], key=lambda x: float(x.upper()))
                tbl[(rho, tau)] = tbl[(tau, rho)] = v
        for _ in range(15):
            new_tbl = dict(tbl)
            for rho in range(8):
                for tau in range(rho + 1, 8):
                    if rho in (a, b) or tau in (a, b):
                        continue
                    best = tbl[(rho, tau)]
                    for integ, other in ((rho, tau), (tau, rho)):
                        nbrs_i = [k for k in K_ADJ[integ] if not ({integ, k} == {0, 2})]
                        ci = c5_star if integ in (0, 2) else c6_star
                        f1_l2 = F1_5_L2 if integ in (0, 2) else F1_6_L2
                        f1_gr = F1_5_grad if integ in (0, 2) else F1_6_grad
                        s_lin = sum((tbl[(k, other)] for k in nbrs_i if k != other), arb(0))
                        rem_best = beta * q2_ub.sqrt() * f1_l2
                        t2_i = beta * std_psi_b * f1_l2
                        for _, forced in ((a, b), (b, a)):
                            ind = 1 if forced in nbrs_i else 0
                            cand_r = (beta / arb(12).sqrt()) * arb(ind) * f1_gr + t2_i
                            if bool(cand_r < rem_best):
                                rem_best = cand_r
                        cand = ci * s_lin + rem_best
                        if bool(cand < best):
                            best = cand
                    new_tbl[(rho, tau)] = new_tbl[(tau, rho)] = best
            tbl = new_tbl
        return tbl

    def bound_dR2_disj(a, b):
        ind_min = min((1 if b in N0 else 0) + (1 if b in N2 else 0), (1 if a in N0 else 0) + (1 if a in N2 else 0))
        t1_R = 3 * u2 * (beta / arb(12).sqrt()) * arb(ind_min) * 6 * u2_grad_L2
        t2_R = 3 * u2 * beta * std_psi_b * 3 * u2_sq_L2
        t1_g = 3 * u2 * (beta / arb(12).sqrt()) * arb(ind_min) * 8 * u2_grad_L2
        t2_g = 3 * u2 * beta * std_psi_b * 4 * u2_sq_L2
        dR_ge3 = arb(0); dg_ge3 = arb(0)
        for n_h in range(3, 10):
            cn = arb(n_h + 1) * u[n_h]
            un5 = In_arb(n_h + 1, 5 * beta, terms=75) / In_arb(1, 5 * beta, terms=75)
            l2_m6 = (beta ** (2 * n_h)) / (arb(4 ** n_h) * arb(math.factorial(n_h + 1) ** 2)) * (arb(5) ** (2 * n_h - 3)) * M6_H0.sqrt()
            eun_l2 = l2_m6 if bool(l2_m6 < un5 * un5) else (un5 * un5)
            ms = [abs(n_h - 2 * j) for j in range(n_h + 1)]
            dR_ge3 += cn * beta * q2_ub.sqrt() * eun_l2 * arb(n_h + 1)
            dg_ge3 += cn * beta * q2_ub.sqrt() * eun_l2 * arb(sum(ms))
        dR_ge3 += beta * arb(200) * tf; dg_ge3 += beta * arb(2000) * tf
        return t1_R + t2_R + dR_ge3, t1_g + t2_g + dg_ge3

    def bound_disj_all(a, b):
        tbl = build_dpair_table(a, b)
        ps = c_star_sq * sum((tbl[(rho, tau)] for rho in N0 for tau in N2 if rho != tau), arb(0))
        dp = bound_dpsi_mid(a, b)
        dR2, dgR2 = bound_dR2_disj(a, b)
        return ps + dp, dR2, dgR2

    dm1_par, dR2_par, dgR2_par = bound_disj_all(1, 3)
    dm1_half, dR2_half, dgR2_half = bound_disj_all(1, 4)
    dm1_skew, dR2_skew, dgR2_skew = bound_disj_all(4, 6)
    w1_adj_tri = get_dvec(0, 4)[2]
    w1_adj_opp = get_dvec(0, 3)[2]

    dR2_adj_dir = 3 * u2 * 6 * u2_dir_L1; dgR2_adj_dir = 3 * u2 * 8 * u2_dir_L1
    for n_h in range(3, 10):
        cn = arb(n_h + 1) * u[n_h]
        ms = [abs(n_h - 2 * j) for j in range(n_h + 1)]
        s1 = arb(sum(ms)); s2 = arb(sum(m * m for m in ms))
        mom_bd = (M6_H0 ** (arb(5) / 6)) if n_h == 3 else ((arb(5) ** (2 * n_h - 7)) * M6_H0)
        pref = (beta ** (2 * n_h)) / (arb(4 ** n_h) * arb(math.factorial(n_h + 1) ** 2)) * mom_bd
        dR2_adj_dir += cn * pref * (arb(n_h) * arb(n_h + 1) + s1)
        dgR2_adj_dir += cn * pref * (arb(n_h) * s1 + s2)
    dR2_adj_dir += arb(2000) * tf; dgR2_adj_dir += arb(25000) * tf

    def bound_dR2_adj_cov(j):
        ind_j = (1 if j in N0 else 0) + (1 if j in N2 else 0)
        t1_R = 3 * u2 * (beta / arb(12).sqrt()) * arb(ind_j) * 6 * u2_grad_L2
        t2_R = 3 * u2 * beta * std_psi_b * 3 * u2_sq_L2
        t1_g = 3 * u2 * (beta / arb(12).sqrt()) * arb(ind_j) * 8 * u2_grad_L2
        t2_g = 3 * u2 * beta * std_psi_b * 4 * u2_sq_L2
        cs_R = 3 * u2 * beta * q2_ub.sqrt() * 3 * u2_sq_L2
        cs_g = 3 * u2 * beta * q2_ub.sqrt() * 4 * u2_sq_L2
        r2c = t1_R + t2_R if bool(t1_R + t2_R < cs_R) else cs_R
        g2c = t1_g + t2_g if bool(t1_g + t2_g < cs_g) else cs_g
        return r2c + beta * arb(200) * tf, g2c + beta * arb(2000) * tf

    dR2_at_c, dgR2_at_c = bound_dR2_adj_cov(4)
    dR2_ao_c, dgR2_ao_c = bound_dR2_adj_cov(3)
    pure_L_fac = q * (1 + q * q).sqrt() / ((1 - q) ** 2)

    def combine_cross_trig(dm1, dR2, dgR2):
        dL = four_u1 * dm1; dA = dL + dR2
        pure_L = dL * pure_L_fac
        r2_piece = (
            dgR2 / (1 - delta) + gR2_ub * dA / ((1 - delta) ** 2)
            + (dR2 * q + R2_ub * dL) / ((1 - delta) * (1 - q))
            + R2_ub * q * (dA / (((1 - delta) ** 2) * (1 - q)) + dL / ((1 - delta) * ((1 - q) ** 2)))
        )
        return theta_G * dL + pf_G * (pure_L + r2_piece)

    c_rels = {
        "self_partner": c_self_chord,
        "adj_tri": combine_cross_trig(w1_adj_tri, dR2_adj_dir + dR2_at_c, dgR2_adj_dir + dgR2_at_c),
        "adj_opp": combine_cross_trig(w1_adj_opp, dR2_adj_dir + dR2_ao_c, dgR2_adj_dir + dgR2_ao_c),
        "disj_par": combine_cross_trig(dm1_par, dR2_par, dgR2_par),
        "disj_half": combine_cross_trig(dm1_half, dR2_half, dgR2_half),
        "disj_skew": combine_cross_trig(dm1_skew, dR2_skew, dgR2_skew),
    }
    res = {
        "c_W": c_W_chord, "c_rels": c_rels, "a_two_stars": a_two_stars, "a_tot": a_tot,
        "c_W_q": upper_fmpq(c_W_chord, 10_000_000),
        "c_rels_q": {k: upper_fmpq(v, 10_000_000) for k, v in c_rels.items()},
    }
    _SU2_CACHE[key] = res
    return res


def rel_type_exact(p1, p2):
    (m1, s1), (m2, s2) = p1
    (n1, t1), (n2, t2) = p2
    if p1 == p2:
        return "self_partner"
    sA = {(m1, s1), (m2, s2)}; sB = {(n1, t1), (n2, t2)}
    shared = sA & sB
    if len(shared) == 1:
        o1 = next(iter(sA - shared)); o2 = next(iter(sB - shared))
        return "adj_opp" if o1[0] == o2[0] else "adj_tri"
    a_ax = {m1, m2}; b_ax = {n1, n2}
    if a_ax == b_ax:
        return "disj_par"
    if len(a_ax & b_ax) == 1:
        return "disj_half"
    return "disj_skew"


_SE_BLK_CACHE = {}


def build_SE_block(k_len: int) -> dict:
    if k_len in _SE_BLK_CACHE:
        return _SE_BLK_CACHE[k_len]
    n = max(10, 2 * k_len + 8)
    V_int = {(j, 1, 0, 0) for j in range(k_len)}
    B_links = sorted({e for v in V_int for e in vertex_star(v, n) if in_SE(e, n)})
    B_set = set(B_links)
    int_edges = {e for e in B_links if edge_endpoints(e, n)[0] in V_int and edge_endpoints(e, n)[1] in V_int}
    require(len(int_edges) == k_len - 1, f"SE_P{k_len} interior tree mismatch")
    pool = sorted(B_set - int_edges)
    idxP = {e: i for i, e in enumerate(pool)}; idxF = {e: i for i, e in enumerate(B_links)}
    nF = len(B_links)
    surv_plaqs = {p for e in B_links for p in plaquettes_of_edge(e, n) if all(in_SE(pe, n) for pe in p)}

    W_full = np.zeros((nF, nF), dtype=np.int32)
    ext_edges = set()
    for p in surv_plaqs:
        in_f = [e for e in p if e in idxF]
        for a in in_f:
            ia = idxF[a]
            for b in in_f:
                if a != b:
                    W_full[ia, idxF[b]] += 1
        for pe in p:
            if pe not in B_set:
                ext_edges.add(pe)

    local_stars = set()
    for e in B_links:
        for p in plaquettes_of_edge(e, n):
            if not all(in_SE(pe, n) for pe in p):
                for pe in p:
                    if not in_SE(pe, n):
                        u, v = edge_endpoints(pe, n)
                        local_stars.add(u if in_Vcode(u) else v)

    S_full = {rn: np.zeros((nF, nF), dtype=np.int32) for rn in REL_NAMES}
    for v in local_stars:
        star_pairs = {}
        for m1 in range(4):
            for s1 in (1, -1):
                for m2 in range(m1 + 1, 4):
                    for s2 in (1, -1):
                        v1 = shift(v, m1, s1, n); v2 = shift(v, m2, s2, n)
                        e1 = (v1, m2) if s2 == 1 else (shift(v1, m2, -1, n), m2)
                        e2 = (v2, m1) if s1 == 1 else (shift(v2, m1, -1, n), m1)
                        star_pairs[((m1, s1), (m2, s2))] = (e1, e2)
        for p1, (e1a, e1b) in star_pairs.items():
            for p2, (e2a, e2b) in star_pairs.items():
                rn = rel_type_exact(p1, p2)
                S_rn = S_full[rn]
                for src in (e1a, e1b):
                    if src in idxF:
                        isrc = idxF[src]
                        for dst in (e2a, e2b):
                            if src == dst:
                                continue
                            if dst in idxF:
                                S_rn[isrc, idxF[dst]] += 1
                            elif src in idxP and dst not in B_set:
                                ext_edges.add(dst)

    # Exact max temporal span max_dt across pool and external edges
    pool_t = {u_p[0] for p_e in pool for u_p in edge_endpoints(p_e, n)}
    ext_t = {u_e[0] for ee in ext_edges for u_e in edge_endpoints(ee, n)}
    max_dt = max(min((t1 - t2) % n, (t2 - t1) % n) for t1 in ext_t for t2 in pool_t)
    blk = {"m_cov": nF, "W_full": W_full, "S_full": S_full, "max_dt": max_dt}
    _SE_BLK_CACHE[k_len] = blk
    return blk


_SU2_TMPL_CACHE = {}


def build_su2_axis0_templates_exact(k: int, axis: int = 0):
    """Exact sparse O(k) 48-class axis-0 template builder for 4D SU(2) SE-P_k."""
    if (k, axis) in _SU2_TMPL_CACHE:
        return _SU2_TMPL_CACHE[(k, axis)]
    all_SE_types = []
    for p0 in (0, 1):
        for p1 in (0, 1):
            for p2 in (0, 1):
                for p3 in (0, 1):
                    for mu in range(4):
                        e = ((p0, p1, p2, p3), mu)
                        if in_SE(e, 4):
                            all_SE_types.append((p0, p1, p2, p3, mu))
    require(len(all_SE_types) == 48, "Expected 48 SE edge classes per 2^4 cell")
    t2i = {t: i for i, t in enumerate(all_SE_types)}

    n = max(10, 2 * k + 8)
    templates = []
    for p0 in (0, 1):
        for p1 in (0, 1):
            for p2 in (0, 1):
                for p3 in (0, 1):
                    v0 = (p0, p1, p2, p3)
                    v1 = shift(v0, axis, 1, n)
                    if in_Vcode(v0) or in_Vcode(v1):
                        continue
                    V_int = {shift(v0, axis, j, n) for j in range(k)}

                    def rel_key(e):
                        v, mu = e
                        return ((v[0] - p0) % n, (v[1] - p1) % n, (v[2] - p2) % n, (v[3] - p3) % n, mu)

                    B_links = sorted({e for v in V_int for e in vertex_star(v, n) if in_SE(e, n)}, key=rel_key)
                    B_set = set(B_links)
                    int_edges = {e for e in B_links if edge_endpoints(e, n)[0] in V_int and edge_endpoints(e, n)[1] in V_int}
                    require(len(int_edges) == k - 1, f"Expected k-1={k-1} spine links, got {len(int_edges)}")
                    pool = sorted(B_set - int_edges, key=rel_key)
                    idxP = {e: i for i, e in enumerate(pool)}
                    nP = len(pool)
                    active_types = [t2i[edge_type_24(e)] for e in pool]
                    B_types = [t2i[edge_type_24(e)] for e in B_links]

                    surv_plaqs = {p for e in B_links for p in plaquettes_of_edge(e, n) if all(in_SE(pe, n) for pe in p)}
                    W_int = np.zeros((nP, nP), dtype=np.int32)
                    ext_W = defaultdict(lambda: defaultdict(int))
                    for p in surv_plaqs:
                        in_p = [e for e in p if e in idxP]
                        ex_p = [e for e in p if e not in B_set]
                        for a in in_p:
                            ia = idxP[a]
                            for b in in_p:
                                if a != b:
                                    W_int[ia, idxP[b]] += 1
                            for ee in ex_p:
                                ext_W[ee][ia] += 1

                    local_stars = set()
                    for e in B_links:
                        for p in plaquettes_of_edge(e, n):
                            if not all(in_SE(pe, n) for pe in p):
                                for pe in p:
                                    if not in_SE(pe, n):
                                        u, v = edge_endpoints(pe, n)
                                        local_stars.add(u if in_Vcode(u) else v)

                    S_int = {rn: np.zeros((nP, nP), dtype=np.int32) for rn in REL_NAMES}
                    ext_S = defaultdict(lambda: defaultdict(lambda: defaultdict(int)))
                    for v in local_stars:
                        star_pairs = {}
                        for m1 in range(4):
                            for s1 in (1, -1):
                                for m2 in range(m1 + 1, 4):
                                    for s2 in (1, -1):
                                        v1s = shift(v, m1, s1, n); v2s = shift(v, m2, s2, n)
                                        e1 = (v1s, m2) if s2 == 1 else (shift(v1s, m2, -1, n), m2)
                                        e2 = (v2s, m1) if s1 == 1 else (shift(v2s, m1, -1, n), m1)
                                        star_pairs[((m1, s1), (m2, s2))] = (e1, e2)
                        for p1s, (e1a, e1b) in star_pairs.items():
                            for p2s, (e2a, e2b) in star_pairs.items():
                                rn = rel_type_exact(p1s, p2s)
                                S_rn = S_int[rn]
                                for src in (e1a, e1b):
                                    isrc = idxP.get(src)
                                    if isrc is None:
                                        continue
                                    for dst in (e2a, e2b):
                                        if src == dst:
                                            continue
                                        idst = idxP.get(dst)
                                        if idst is not None:
                                            S_rn[isrc, idst] += 1
                                        elif dst not in B_set:
                                            ext_S[dst][isrc][rn] += 1

                    all_ext = sorted(set(ext_W.keys()) | set(ext_S.keys()))
                    ext_data = []
                    for ee in all_ext:
                        ew = dict(ext_W.get(ee, {}))
                        es_raw = ext_S.get(ee)
                        es = {idx: dict(rmap) for idx, rmap in es_raw.items()} if es_raw else {}
                        cands = sorted(set(ew.keys()) | set(es.keys()))
                        if cands:
                            ext_data.append((t2i[edge_type_24(ee)], ew, es, np.array(cands, dtype=np.int32)))

                    templates.append({
                        "v0": v0, "nB": len(B_links), "nP": nP,
                        "B_types": B_types, "active_types": active_types,
                        "W_int": W_int, "S_int": S_int, "ext_data": ext_data,
                    })
    _SU2_TMPL_CACHE[(k, axis)] = (all_SE_types, templates)
    return all_SE_types, templates


def certify_su2_weighted_pf_arb(tmpls, cW_a: arb, cr_a: dict[str, arb], w_rats: list[tuple[int, int]]):
    ctx.prec = 256
    require(len(w_rats) == 48 and all(n > 0 and d > 0 for n, d in w_rats), "SU(2) PF requires 48 strictly positive weights")
    w_arb = [arb(fmpq(n, d)) for (n, d) in w_rats]
    m_cov = [0] * 48
    for tmpl in tmpls:
        for t in tmpl["B_types"]:
            m_cov[t] += 1
    m_min = min(m_cov); m_max = max(m_cov)
    require(m_min > 0, "SU(2) axis-0 cover missed an SE edge class")

    cW_f = float(cW_a.upper())
    cr_f = {rn: float(cr_a[rn].upper()) for rn in REL_NAMES}
    w_f = np.array([n / d for (n, d) in w_rats], dtype=float)
    row_w_arb = [arb(0) for _ in range(48)]
    row_u_arb = [arb(0) for _ in range(48)]
    smax_pool_arb = arb(0)
    inv_cache = {}
    max_res_pool = 0.0

    for tmpl in tmpls:
        nP = tmpl["nP"]
        sig_key = (tmpl["W_int"].tobytes(), tuple(tmpl["S_int"][rn].tobytes() for rn in REL_NAMES))
        cached = inv_cache.get(sig_key)
        if cached is None:
            M_np = np.eye(nP, dtype=float) - float(cW_a.mid()) * tmpl["W_int"]
            nz_map = defaultdict(lambda: arb(0))
            for i, j in np.argwhere(tmpl["W_int"] != 0):
                ii, jj = int(i), int(j)
                nz_map[(ii, jj)] += int(tmpl["W_int"][ii, jj]) * cW_a
            for rn in REL_NAMES:
                cr_rn = cr_a[rn]; cr_rn_f = float(cr_rn.mid())
                S_rn = tmpl["S_int"][rn]
                M_np -= cr_rn_f * S_rn
                for i, j in np.argwhere(S_rn != 0):
                    ii, jj = int(i), int(j)
                    nz_map[(ii, jj)] += int(S_rn[ii, jj]) * cr_rn
            nz_rows = [[] for _ in range(nP)]
            for (ii, jj), val_a in nz_map.items():
                nz_rows[ii].append((jj, val_a))
            R_np, delta, G_diag, col_1, max_r = certify_mmatrix_inverse_rump_arb(nP, nz_rows, M_np, "SU(2) pool")
            max_res_pool = max(max_res_pool, max_r)
            s_p = max(col_1, key=lambda x: float(x.upper()))
            if float(s_p.upper()) > float(smax_pool_arb.upper()):
                smax_pool_arb = s_p
            cached = (nz_rows, M_np, R_np, delta, G_diag, col_1)
            inv_cache[sig_key] = cached
        else:
            nz_rows, M_np, R_np, delta, G_diag, col_1 = cached

        atypes = tmpl["active_types"]
        w_vec_a = [w_arb[atypes[i]] for i in range(nP)]
        w_vec_f = w_f[atypes]
        u_arb = certify_mmatrix_vector_enclosure_arb(nP, nz_rows, M_np, w_vec_a, w_vec_f, "SU(2) pool u")
        sw_f = w_vec_f @ R_np
        G_diag_f = np.diag(R_np)

        for t_ext, ew, es, cands in tmpl["ext_data"]:
            r_vals_f = np.empty(len(cands), dtype=float)
            nz_entries = []
            for pos, ii_np in enumerate(cands):
                ii = int(ii_np)
                vf = 0.0; va = arb(0)
                wi = ew.get(ii, 0)
                if wi:
                    vf += wi * cW_f; va += wi * cW_a
                rmap = es.get(ii)
                if rmap:
                    for rn, cnt in rmap.items():
                        vf += cnt * cr_f[rn]; va += cnt * cr_a[rn]
                r_vals_f[pos] = vf
                nz_entries.append((ii, va))
            Gr_f = R_np[cands][:, cands] @ r_vals_f
            gains = sw_f[cands] * (Gr_f / G_diag_f[cands])
            ib = int(np.argmax(gains))
            best_a = int(cands[ib]) if gains[ib] > 0.0 else -1

            base_w = sum((u_arb[j] * rj for j, rj in nz_entries), arb(0))
            base_u = sum((col_1[j] * rj for j, rj in nz_entries), arb(0))
            if best_a >= 0:
                Ga_r = sum((arb(float(R_np[best_a, j]), delta) * rj for j, rj in nz_entries), arb(0))
                fac = Ga_r / G_diag[best_a]
                val_w = base_w - u_arb[best_a] * fac
                val_u = base_u - col_1[best_a] * fac
            else:
                val_w = base_w; val_u = base_u
            row_w_arb[t_ext] += val_w
            row_u_arb[t_ext] += val_u

    gamma_pf = arb(0)
    num_iso = arb(0); den_iso = arb(sum(m_cov))
    for t in range(48):
        rat = (row_w_arb[t] / arb(m_cov[t])) / w_arb[t]
        if float(rat.upper()) > float(gamma_pf.upper()):
            gamma_pf = rat
        num_iso += row_u_arb[t]
    gamma_iso = num_iso / den_iso
    w_min = min(w_arb, key=lambda x: float(x.lower()))
    w_max = max(w_arb, key=lambda x: float(x.upper()))
    return {
        "ok": bool(gamma_pf < 1), "gamma_pf_arb": gamma_pf, "gamma_iso_arb": gamma_iso,
        "smax_pool_arb": smax_pool_arb, "m_min": m_min, "m_max": m_max,
        "w_ratio_arb": w_max / w_min, "max_res_pool": max_res_pool,
    }


def certify_se_full_mmatrix_arb(blk, cW_a: arb, cr_a: dict[str, arb]) -> arb:
    ctx.prec = 256
    nF = blk["m_cov"]
    W_np = blk["W_full"]
    M_np = np.eye(nF, dtype=float) - float(cW_a.mid()) * W_np
    nz_map = defaultdict(lambda: arb(0))
    for i, j in np.argwhere(W_np != 0):
        ii, jj = int(i), int(j)
        nz_map[(ii, jj)] += int(W_np[ii, jj]) * cW_a
    for rn in REL_NAMES:
        S_np = blk["S_full"][rn]; cr_rn = cr_a[rn]
        M_np -= float(cr_rn.mid()) * S_np
        for i, j in np.argwhere(S_np != 0):
            ii, jj = int(i), int(j)
            nz_map[(ii, jj)] += int(S_np[ii, jj]) * cr_rn
    nz_rows = [[] for _ in range(nF)]
    for (ii, jj), val_a in nz_map.items():
        nz_rows[ii].append((jj, val_a))
    col_1 = certify_mmatrix_vector_enclosure_arb(nF, nz_rows, M_np, [arb(1) for _ in range(nF)], np.ones(nF, dtype=float), "SU(2) full")
    return max(col_1, key=lambda x: float(x.upper()))


def run_gate_2_su2(plant: int = 0, full_arb: bool = False) -> tuple[int, dict]:
    checks = 0
    cert_rows = json.loads((DATA_DIR / "su2_weighted_pf_cert.json").read_text(encoding="utf-8"))
    by_beta = {r["beta"]: r for r in cert_rows}
    w_by_beta = {r["beta"]: validate_positive_weights(r["w_rats_num"], r["w_rats_den"], f"SU(2)@{r['beta']}") for r in cert_rows}

    if plant == 8:
        bad_w = list(by_beta["5325/10000"]["w_rats_num"]); bad_w[0] = 0
        try:
            validate_positive_weights(bad_w, 1000, "PLANT 8")
        except VerificationError as exc:
            raise VerificationError(f"PLANT 8 REJECTED: {exc}")
        return 0, {}

    if plant == 10:
        compute_su2_couplings_fine("5085/10000", plant_bad_box=True)
        return 0, {}

    _, tmpls_100 = build_su2_axis0_templates_exact(100)
    _, tmpls_150 = build_su2_axis0_templates_exact(150)

    if plant == 9:
        r_chk = certify_su2_weighted_pf_arb(
            tmpls_100, A(by_beta["5085/10000"]["c_W_q"]),
            {rn: A(by_beta["5085/10000"]["c_rels_q"][rn]) for rn in REL_NAMES}, w_by_beta["5085/10000"],
        )
        require(r_chk["m_min"] == r_chk["m_max"], f"PLANT 9 REJECTED: bogus uniform-cover claim m_min==m_max refuted ({r_chk['m_min']} != {r_chk['m_max']})")
        return 0, {}

    if plant == 6:
        r_f = certify_su2_weighted_pf_arb(
            tmpls_150, A(by_beta["5330/10000"]["c_W_q"]),
            {rn: A(by_beta["5330/10000"]["c_rels_q"][rn]) for rn in REL_NAMES}, w_by_beta["5330/10000"],
        )
        require(r_f["ok"], f"PLANT 6 REJECTED: SU(2) SE-P_150 PF@5330/10000 failed (G_PF<={float(r_f['gamma_pf_arb'].upper()):.6f} >= 1)")
        return 0, {}

    eps = A("1/1000"); L_lip = A("1/1000"); kappa = arb(4).log(); eta = A("1/100000"); sigma = A("1/4")
    a_star = eps * (-4 * kappa).exp()
    B0 = certify_branching_B_arb(eps, kappa, arb(0), 4)
    a_poly = eps * (-4 * kappa).exp() + 2 * B0 + (1 + B0) * (1 + B0).log()
    B_int = certify_branching_B_arb(eps, kappa, sigma, 4); al_int = kappa - sigma - B_int - (1 + B_int).log()
    B_out = certify_branching_B_arb(eps, kappa, eta + sigma, 4); al_out = kappa - (eta + sigma) - B_out - (1 + B_out).log()
    blk150 = build_SE_block(150)

    def eval_sc_su2(bq: str, tmpls):
        cp_sc = compute_su2_couplings_fine(bq, a_extra=a_poly)
        beta_a = A(bq)
        L_int = omega_SE_int_exact_arb(kappa, 4) * L_lip + (arb(36) / (arb(1).exp() * sigma)) * (a_star.exp() * L_lip * (-4 * al_int).exp() + 2 * beta_a * B_int)
        L_out = omega_SE_out_exact_arb(kappa, eta, 4) * L_lip + (arb(36) * (4 * eta).exp() / (arb(1).exp() * sigma)) * (a_star.exp() * L_lip * (-4 * al_out).exp() + 2 * beta_a * B_out)
        r_sc = certify_su2_weighted_pf_arb(tmpls, arb(cp_sc["c_W_q"]), {rn: arb(cp_sc["c_rels_q"][rn]) for rn in REL_NAMES}, w_by_beta[bq])
        if not r_sc["ok"]:
            return False, r_sc["gamma_pf_arb"]
        lp = cp_sc["a_tot"].exp() / arb(3).sqrt()
        wr = r_sc["w_ratio_arb"]; smax = r_sc["smax_pool_arb"]
        den = 1 - wr * lp * L_int * smax
        if float(den.lower()) <= 0.0:
            return False, arb(999)
        G_eta = ((blk150["max_dt"] * eta).exp() * (r_sc["gamma_pf_arb"] + wr * lp * L_out * smax)) / den
        return bool(G_eta < 1), G_eta

    if plant == 7:
        sc_ok, sc_val = eval_sc_su2("5315/10000", tmpls_150)
        require(sc_ok, f"PLANT 7 REJECTED: SU(2) SE-P_150 SC_Lip@5315/10000 failed (SC<={float(sc_val.upper()):.6f} >= 1)")
        return 0, {}

    def su2_gaps(bq: str, gamma_a: arb, a2s_a: arb, smax_pool: arb, s_full: arb):
        b_h = A(bq)
        gam7 = (arb(2) + arb(10).sqrt()) * b_h / 4
        rho7 = 3 * (1 - gam7); tr8 = 8 * rho7 + 3
        rho8 = (tr8 - (tr8 * tr8 - 12 * rho7).sqrt()) / 2
        lam_ab = 4 * arb(3).sqrt() * b_h
        rho1_SE = 3 * (-2 * a2s_a).exp()
        gi = two_scale_global_gap_arb(rho7, (arb(1) / 2) * (1 - gamma_a) * rho1_SE / smax_pool, lam_ab)
        unr = two_scale_global_gap_arb(rho8, (arb(1) / 2) * (1 - gamma_a) * rho1_SE / s_full, lam_ab)
        return gi, unr

    out: dict = {}

    if full_arb:
        for bq in ("5085/10000", "5305/10000", "5315/10000", "5320/10000", "5330/10000"):
            cp_v = compute_su2_couplings_fine(bq)
            require(str(cp_v["c_W_q"]) == by_beta[bq]["c_W_q"], f"Full-Arb SU(2) c_W mismatch at {bq}")
            for rn in REL_NAMES:
                require(str(cp_v["c_rels_q"][rn]) == by_beta[bq]["c_rels_q"][rn], f"Full-Arb SU(2) {rn} mismatch at {bq}")
            checks += 1

    # 1. 0.5085 PF (-22.2% drop) + full-block M-matrix
    r5085 = certify_su2_weighted_pf_arb(tmpls_150, A(by_beta["5085/10000"]["c_W_q"]), {rn: A(by_beta["5085/10000"]["c_rels_q"][rn]) for rn in REL_NAMES}, w_by_beta["5085/10000"])
    require(r5085["ok"] and float(r5085["gamma_pf_arb"].upper()) < 0.78, "Expected >22% PF drop at SU(2) 0.5085")
    s_full_5085 = certify_se_full_mmatrix_arb(blk150, A(by_beta["5085/10000"]["c_W_q"]), {rn: A(by_beta["5085/10000"]["c_rels_q"][rn]) for rn in REL_NAMES})
    gi5085, unr5085 = su2_gaps("5085/10000", r5085["gamma_pf_arb"], A(by_beta["5085/10000"]["a_two_stars_q"]), r5085["smax_pool_arb"], s_full_5085)
    out["5085"] = {"gamma": r5085["gamma_pf_arb"], "s_full": s_full_5085, "gi": gi5085, "unr": unr5085}
    checks += 1

    # 2. 0.5305 live SC_Lip + PF + full-block M-matrix
    r5305 = certify_su2_weighted_pf_arb(tmpls_150, A(by_beta["5305/10000"]["c_W_q"]), {rn: A(by_beta["5305/10000"]["c_rels_q"][rn]) for rn in REL_NAMES}, w_by_beta["5305/10000"])
    sc_ok_5305, sc_5305 = eval_sc_su2("5305/10000", tmpls_150)
    require(r5305["ok"] and sc_ok_5305, f"SU(2) SE-P_150 SC_Lip@0.5305 failed ({float(sc_5305.upper()):.6f})")
    s_full_5305 = certify_se_full_mmatrix_arb(blk150, A(by_beta["5305/10000"]["c_W_q"]), {rn: A(by_beta["5305/10000"]["c_rels_q"][rn]) for rn in REL_NAMES})
    gi5305, unr5305 = su2_gaps("5305/10000", r5305["gamma_pf_arb"], A(by_beta["5305/10000"]["a_two_stars_q"]), r5305["smax_pool_arb"], s_full_5305)
    out["5305"] = {"gamma": r5305["gamma_pf_arb"], "sc": sc_5305, "s_full": s_full_5305, "gi": gi5305, "unr": unr5305}
    checks += 1

    # 3. Headline 0.5325: LIVE fine-grid Arb couplings + SE-P_100 & SE-P_150 PF + full-block M-matrix UNR_M
    cp5325 = compute_su2_couplings_fine("5325/10000")
    require(str(cp5325["c_W_q"]) == by_beta["5325/10000"]["c_W_q"], "Live SU(2)@0.5325 c_W_q mismatch with JSON")
    for rn in REL_NAMES:
        require(str(cp5325["c_rels_q"][rn]) == by_beta["5325/10000"]["c_rels_q"][rn], f"Live SU(2)@0.5325 {rn} mismatch with JSON")
    cW_h = arb(cp5325["c_W_q"]); cr_h = {rn: arb(cp5325["c_rels_q"][rn]) for rn in REL_NAMES}
    r100_5325 = certify_su2_weighted_pf_arb(tmpls_100, cW_h, cr_h, w_by_beta["5325/10000"])
    r150_5325 = certify_su2_weighted_pf_arb(tmpls_150, cW_h, cr_h, w_by_beta["5325/10000"])
    require(r100_5325["ok"] and r150_5325["ok"], "SU(2) PF@0.5325 failed")
    require(r150_5325["m_min"] == 150 and r150_5325["m_max"] == 300, "Unexpected SU(2) cover multiplicities")
    s_full_5325 = certify_se_full_mmatrix_arb(blk150, cW_h, cr_h)
    gi100_5325, unr100_5325 = su2_gaps("5325/10000", r100_5325["gamma_pf_arb"], cp5325["a_two_stars"], r100_5325["smax_pool_arb"], s_full_5325)
    gi150_5325, unr150_5325 = su2_gaps("5325/10000", r150_5325["gamma_pf_arb"], cp5325["a_two_stars"], r150_5325["smax_pool_arb"], s_full_5325)
    out["5325_100"] = {"gamma": r100_5325["gamma_pf_arb"], "s_full": s_full_5325, "gi": gi100_5325, "unr": unr100_5325}
    out["5325_150"] = {"gamma": r150_5325["gamma_pf_arb"], "s_full": s_full_5325, "gi": gi150_5325, "unr": unr150_5325}
    checks += 2

    # 4. Confirm 0.5330 saturation failure live
    r5330 = certify_su2_weighted_pf_arb(tmpls_150, A(by_beta["5330/10000"]["c_W_q"]), {rn: A(by_beta["5330/10000"]["c_rels_q"][rn]) for rn in REL_NAMES}, w_by_beta["5330/10000"])
    require(not r5330["ok"], "Expected SU(2) SE-P_150 PF@0.5330 to fail")
    out["5330_fail"] = r5330["gamma_pf_arb"]
    checks += 1

    print(
        f"  [Gate 2 4D SU(2)] PASS: 0.5085 G_PF<={float(r5085['gamma_pf_arb'].upper()):.6f} (-22.2%) | "
        f"SC_Lip@0.5305 SC<={float(sc_5305.upper()):.6f} | "
        f"PF150@0.5325 G_PF<={float(r150_5325['gamma_pf_arb'].upper()):.6f} s_full<={float(s_full_5325.upper()):.4f} "
        f"GI>={float(gi150_5325.lower()):.3e} UNR_M>={float(unr150_5325.lower()):.3e} (0.5330 FAIL)",
        flush=True,
    )
    return checks, out


# =============================================================================
# GATE 3: 4D ROOTED MIN-EDGE-DEG-2 COMPLEX DFS c(6..20) + SELF-PINCH + FP/KP WITNESSES
# =============================================================================
PLANES_4D = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def run_closed_surface_dfs_py(max_nP: int = 12):
    pe_cache = {}
    ep_cache = {}

    def get_pe(p):
        res = pe_cache.get(p)
        if res is None:
            v, mu, nu = p
            v_mu = list(v); v_mu[mu] += 1; v_mu = tuple(v_mu)
            v_nu = list(v); v_nu[nu] += 1; v_nu = tuple(v_nu)
            res = ((v, mu), (v_mu, nu), (v_nu, mu), (v, nu))
            pe_cache[p] = res
        return res

    def get_ep(e):
        res = ep_cache.get(e)
        if res is None:
            v, mu = e
            out = []
            for nu in range(4):
                if nu == mu:
                    continue
                a, b = (mu, nu) if mu < nu else (nu, mu)
                out.append((v, a, b))
                vm = list(v); vm[nu] -= 1
                out.append((tuple(vm), a, b))
            res = tuple(out)
            ep_cache[e] = res
        return res

    def is_conn(pset):
        e2p = defaultdict(list)
        for p in pset:
            for e in get_pe(p):
                e2p[e].append(p)
        start = next(iter(pset))
        seen = {start}; stack = [start]
        while stack:
            cur = stack.pop()
            for e in get_pe(cur):
                for nb in e2p[e]:
                    if nb not in seen:
                        seen.add(nb); stack.append(nb)
        return len(seen) == len(pset)

    p0 = ((0, 0, 0, 0), 0, 1)
    found = {k: set() for k in range(1, max_nP + 1)}
    visited = set()

    def dfs(pset, edeg, d1):
        n = len(pset)
        if not d1:
            fp = frozenset(pset)
            if fp not in found[n] and is_conn(pset):
                found[n].add(fp)
        rem = max_nP - n
        if rem == 0 or len(d1) > 4 * rem:
            return
        if not d1:
            cands = sorted({q for e in edeg for q in get_ep(e) if q not in pset})
        else:
            e = min(d1)
            cands = [q for q in get_ep(e) if q not in pset]
        for q in cands:
            nset = pset | {q}; key = frozenset(nset)
            if key in visited:
                continue
            visited.add(key)
            ndeg = dict(edeg); nd1 = set(d1)
            for ee in get_pe(q):
                v = ndeg.get(ee, 0) + 1; ndeg[ee] = v
                if v == 1:
                    nd1.add(ee)
                elif v == 2:
                    nd1.discard(ee)
            dfs(nset, ndeg, nd1)

    init = {p0}; idg = {e: 1 for e in get_pe(p0)}
    visited.add(frozenset(init))
    dfs(init, idg, set(idg.keys()))
    return {k: len(found[k]) for k in range(1, max_nP + 1)}


def z_suN_complex_arb(N: int, gamma_W: arb, c_re: arb, c_im: arb, qmax: int | None = None) -> arb:
    if qmax is None:
        qmax = max(N + 7, 10)
    r = (c_re * c_re + c_im * c_im).sqrt()
    if bool(r == 0):
        return arb(1)
    arg = gamma_W * r; u_re = c_re / r; u_im = c_im / r
    p_re, p_im = arb(1), arb(0)
    for _ in range(N):
        p_re, p_im = p_re * u_re - p_im * u_im, p_re * u_im + p_im * u_re
    cN = p_re; cos_Nq = {0: arb(1), 1: cN}
    for q in range(2, qmax + 1):
        cos_Nq[q] = 2 * cN * cos_Nq[q - 1] - cos_Nq[q - 2]
    I_tbl = [In_arb(m, arg, terms=75) for m in range(qmax + N + 1)]

    def det_q(q: int) -> arb:
        M = arb_mat(N, N)
        for j in range(N):
            for k in range(N):
                M[j, k] = I_tbl[abs(j - k + q)]
        return M.det()

    tot = det_q(0) + sum((2 * cos_Nq[q] * det_q(q) for q in range(1, qmax + 1)), arb(0))
    q0 = qmax + 1; n0 = q0 - (N - 1); ea = (arg * arg / 4).exp(); a2 = arg / 2
    ratio = (a2 / arb(n0 + 1)) ** N
    require(bool(ratio < arb(1) / 2), f"z_suN ratio >= 1/2: {ratio}")
    I_ub = ((a2 ** n0) / arb(math.factorial(n0))) * ea
    return tot + arb(0, 2 * (arb(N) ** (arb(N) / 2)) * (I_ub ** N) / (1 - ratio))


def r_fund_suN_arb(N: int, gamma_W: arb, qmax: int | None = None) -> arb:
    if qmax is None:
        qmax = max(N + 7, 10)
    z1 = z_suN_complex_arb(N, gamma_W, arb(1), arb(0), qmax=qmax)
    I_tbl = [In_arb(m, gamma_W, terms=75) for m in range(qmax + N + 3)]
    tot = arb(0)
    for m in range(-qmax, qmax + 1):
        M = arb_mat(N, N)
        for j in range(N):
            lam_j = 1 if j == 0 else 0
            for k in range(N):
                M[j, k] = I_tbl[abs(lam_j - j + k + m)]
        tot += M.det()
    n0 = qmax + 1 - N; ea = (gamma_W * gamma_W / 4).exp(); a2 = gamma_W / 2
    ratio = (a2 / arb(n0 + 1)) ** N
    require(bool(ratio < arb(1) / 2), f"r_fund ratio >= 1/2: {ratio}")
    I_ub = ((a2 ** n0) / arb(math.factorial(n0))) * ea
    return (tot + arb(0, 2 * (arb(N) ** (arb(N) / 2)) * (I_ub ** N) / (1 - ratio))) / (N * z1)


def suN_exact_norms_arb(N: int, beta_W: arb) -> dict:
    if N == 2:
        z = {k: (arb(1) if k == 0 else 2 * In_arb(1, k * beta_W, terms=75) / (k * beta_W)) for k in range(7)}
        z1 = z[1]
        E_sinh = lambda p: sum((arb(math.comb(p, j) * ((-1) ** j)) * z[abs(p - 2 * j)] for j in range(p + 1)), arb(0)) / (2 ** p)
        E_cosh = lambda p: sum((arb(math.comb(p, j)) * z[abs(p - 2 * j)] for j in range(p + 1)), arb(0)) / (2 ** p)
        E_fe = lambda p: sum((arb(math.comb(p, j) * ((-1) ** (p - j))) * E_cosh(j) / (z1 ** j) for j in range(p + 1)), arb(0))
        L2_sq = {0: E_fe(2), 1: E_sinh(2) / (z1 ** 2)}; L4_4 = {0: E_fe(4), 1: E_sinh(4) / (z1 ** 4)}; L6_6 = {0: E_fe(6), 1: E_sinh(6) / (z1 ** 6)}
        rF = In_arb(2, beta_W, terms=75) / In_arb(1, beta_W, terms=75)
        A2 = L2_sq[1] / (rF ** 2); rem_ratio = A2 - 4
        require(bool(rem_ratio > 0), "SU(2) rem_ratio <= 0")
        tau1_L6 = 2 * (arb(5) ** (arb(1) / 6)) + rem_ratio
        L_norms = {tc: {2: L2_sq[tc].sqrt(), 3: (L2_sq[tc].sqrt() ** (arb(1) / 3)) * ((L4_4[tc] ** (arb(1) / 4)) ** (arb(2) / 3)),
                        4: L4_4[tc] ** (arb(1) / 4), 5: ((L4_4[tc] ** (arb(1) / 4)) ** (arb(2) / 5)) * ((L6_6[tc] ** (arb(1) / 6)) ** (arb(3) / 5)),
                        6: L6_6[tc] ** (arb(1) / 6)} for tc in (0, 1)}
        return {"N": 2, "z1": z1, "r": rF, "g2_min": tau1_L6 if bool(tau1_L6 >= A2.sqrt()) else A2.sqrt(),
                "L2f_sq": L2_sq[0] + L2_sq[1], "Fsup": beta_W.exp() / z1 - 1, "L_norms": L_norms}

    gamma_W = beta_W / N; pi2 = 2 * arb.pi()
    ws_re = [(pi2 * s / N).cos() for s in range(N)]; ws_im = [(pi2 * s / N).sin() for s in range(N)]

    def is_zero_cyclo(v):
        return len(set(v)) == 1 if N == 3 else (v[0] == v[2] and v[1] == v[3])

    z_cache = {}

    def get_z(counts):
        if is_zero_cyclo(counts):
            return arb(1)
        mn = min(counts); v = tuple(x - mn for x in counts)
        cands = [sh for s in range(N) for sh in (v[s:] + v[:s], (v[s],) + (v[s + 1:] + v[:s])[::-1])]
        key = min(cands)
        if key not in z_cache:
            if N == 4:
                c_re = arb(key[0] - key[2]); c_im = arb(key[1] - key[3])
            else:
                c_re = sum((arb(key[s]) * ws_re[s] for s in range(N)), arb(0))
                c_im = sum((arb(key[s]) * ws_im[s] for s in range(N)), arb(0))
            z_cache[key] = z_suN_complex_arb(N, gamma_W, c_re, c_im)
        return z_cache[key]

    z1 = get_z((1,) + (0,) * (N - 1))

    def compositions(m):
        out = []; fm = math.factorial(m)

        def rec(idx, rem, cur, den):
            if idx == N - 1:
                out.append((cur + (rem,), fm // (den * math.factorial(rem)))); return
            for x in range(rem + 1):
                rec(idx + 1, rem - x, cur + (x,), den * math.factorial(x))

        rec(0, m, (), 1); return out

    Eg0 = {0: arb(1), **{p: sum((arb(mult) * get_z(tup) for tup, mult in compositions(p)), arb(0)) / ((arb(N) ** p) * (z1 ** p)) for p in range(1, 7)}}
    E_f0 = lambda p: sum((arb(math.comb(p, j) * ((-1) ** (p - j))) * Eg0[j] for j in range(p + 1)), arb(0))
    n_cls = N // 2
    cos_phase = {t: [(pi2 * ((t * d) % N) / N).cos() for d in range(N)] for t in range(1, n_cls + 1)}
    E_ft = {t: {} for t in range(1, n_cls + 1)}
    for m in (1, 2, 3):
        comps = compositions(m); by_key = defaultdict(int)
        for ta, ma in comps:
            pa = sum(s * ta[s] for s in range(N)) % N
            for tb, mb in comps:
                pb = sum(s * tb[s] for s in range(N)) % N
                by_key[(tuple(ta[s] + tb[s] for s in range(N)), (pb - pa) % N)] += ma * mb
        z_by_sv = {sv: get_z(sv) for sv, _ in by_key}; denom = (arb(N) ** (2 * m)) * (z1 ** (2 * m))
        for t in range(1, n_cls + 1):
            cp = cos_phase[t]
            E_ft[t][2 * m] = sum((arb(w_i) * cp[dl] * z_by_sv[sv] for (sv, dl), w_i in by_key.items()), arb(0)) / denom
    L2_sq = {0: E_f0(2), **{t: E_ft[t][2] for t in range(1, n_cls + 1)}}
    L4_4 = {0: E_f0(4), **{t: E_ft[t][4] for t in range(1, n_cls + 1)}}
    L6_6 = {0: E_f0(6), **{t: E_ft[t][6] for t in range(1, n_cls + 1)}}
    L2f_sq_sum = L2_sq[0] + sum((L2_sq[min(t, N - t)] for t in range(1, N)), arb(0))
    L2f_sq_dir = get_z((2,) + (0,) * (N - 1)) / (z1 * z1) - 1
    require(bool(abs(L2f_sq_sum - L2f_sq_dir) < arb("1e-25")), "Parseval L2f_sq mismatch")
    L_norms = {tc: {2: L2_sq[tc].sqrt(), 3: (L2_sq[tc].sqrt() ** (arb(1) / 3)) * ((L4_4[tc] ** (arb(1) / 4)) ** (arb(2) / 3)),
                    4: L4_4[tc] ** (arb(1) / 4), 5: ((L4_4[tc] ** (arb(1) / 4)) ** (arb(2) / 5)) * ((L6_6[tc] ** (arb(1) / 6)) ** (arb(3) / 5)),
                    6: L6_6[tc] ** (arb(1) / 6)} for tc in range(n_cls + 1)}
    rF = r_fund_suN_arb(N, gamma_W)
    other_sq = L2f_sq_dir - 2 * N * N * (rF ** 2)
    require(bool(other_sq > 0) and bool(other_sq.sqrt() / (6 if N == 3 else N * (N - 1) // 2) < rF), f"SU({N}) non-fundamental gap failed")
    A2 = L2_sq[1] / (rF ** 2); rem_ratio = A2 - N * N
    require(bool(rem_ratio > -arb("1e-50")), f"SU({N}) rem_ratio < 0")
    if bool(rem_ratio < 0):
        rem_ratio = arb(0)
    tau1_L6 = N * (arb(6) ** (arb(1) / 6)) + rem_ratio
    return {"N": N, "z1": z1, "r": rF, "g2_min": tau1_L6 if bool(tau1_L6 >= A2.sqrt()) else A2.sqrt(),
            "L2f_sq": L2f_sq_dir, "Fsup": beta_W.exp() / z1 - 1, "L_norms": L_norms}


def u1_exact_norms_arb(beta: arb) -> dict:
    I0 = In_arb(0, beta, terms=75); r1 = In_arb(1, beta, terms=75) / I0
    z = {k: (arb(1) if k == 0 else In_arb(0, k * beta, terms=75)) for k in range(7)}
    E_sinh = lambda p: sum((arb(math.comb(p, j) * ((-1) ** j)) * z[abs(p - 2 * j)] for j in range(p + 1)), arb(0)) / (2 ** p)
    E_cosh = lambda p: sum((arb(math.comb(p, j)) * z[abs(p - 2 * j)] for j in range(p + 1)), arb(0)) / (2 ** p)
    E_fe = lambda p: sum((arb(math.comb(p, j) * ((-1) ** (p - j))) * E_cosh(j) / (I0 ** j) for j in range(p + 1)), arb(0))
    L2_sq = {0: E_fe(2), 1: E_sinh(2) / (I0 ** 2)}; L4_4 = {0: E_fe(4), 1: E_sinh(4) / (I0 ** 4)}; L6_6 = {0: E_fe(6), 1: E_sinh(6) / (I0 ** 6)}
    A2 = L2_sq[1] / (r1 ** 2); rem_ratio = A2 - 2
    require(bool(rem_ratio > 0), "U(1) rem_ratio <= 0")
    tau1_L6 = (arb(20) ** (arb(1) / 6)) + rem_ratio
    L_norms = {tc: {2: L2_sq[tc].sqrt(), 3: (L2_sq[tc].sqrt() ** (arb(1) / 3)) * ((L4_4[tc] ** (arb(1) / 4)) ** (arb(2) / 3)),
                    4: L4_4[tc] ** (arb(1) / 4), 5: ((L4_4[tc] ** (arb(1) / 4)) ** (arb(2) / 5)) * ((L6_6[tc] ** (arb(1) / 6)) ** (arb(3) / 5)),
                    6: L6_6[tc] ** (arb(1) / 6)} for tc in (0, 1)}
    return {"N": 1, "z1": I0, "r": r1, "g2_min": tau1_L6 if bool(tau1_L6 >= A2.sqrt()) else A2.sqrt(),
            "L2f_sq": L2_sq[0] + L2_sq[1], "Fsup": beta.exp() / I0 - 1, "L_norms": L_norms}


def precompute_zN_tuples(N: int):
    n_cls = N // 2; cnt_by_t0 = {tc: Counter() for tc in range(n_cls + 1)}; all_keys = set()
    for k in range(2, 7):
        ways = math.comb(5, k - 1)
        for tup in itertools.product(range(N), repeat=k):
            if sum(tup) % N != 0:
                continue
            if k == 2 and ((tup[0] == 1 and tup[1] == N - 1) or (tup[0] == N - 1 and tup[1] == 1)):
                continue
            counts = [0] * (n_cls + 1)
            for t in tup:
                counts[min(t, N - t)] += 1
            key = (k, tuple(counts)); all_keys.add(key)
            if tup[0] <= n_cls:
                cnt_by_t0[tup[0]][key] += ways
    return sorted(all_keys), cnt_by_t0


def audit_pinched_c18_rep(plaqs: list) -> None:
    require(len(plaqs) == 18, "Expected 18 plaquettes in c(18) class 576 rep")
    edge_plaqs = defaultdict(list)
    v_faces = defaultdict(list)
    for idx, (c, pl) in enumerate(plaqs):
        mu, nu = PLANES_4D[pl]; c = tuple(c)
        c_mu = list(c); c_mu[mu] += 1; c_mu = tuple(c_mu)
        c_nu = list(c); c_nu[nu] += 1; c_nu = tuple(c_nu)
        c_mn = list(c_mu); c_mn[nu] += 1; c_mn = tuple(c_mn)
        for v in (c, c_mu, c_nu, c_mn):
            v_faces[v].append(idx)
        for e in [(c, mu), (c_mu, nu), (c_nu, mu), (c, nu)]:
            edge_plaqs[e].append(idx)
    deg_hist = Counter(len(v) for v in edge_plaqs.values())
    require(deg_hist == {2: 34, 4: 1}, f"Unexpected deg_hist on class 576: {deg_hist}")
    n_closed_vloops = 0
    for v, flist in v_faces.items():
        adj = defaultdict(set)
        for e, ps in edge_plaqs.items():
            if len(ps) != 2:
                continue
            eu = e[0]; ev = list(eu); ev[e[1]] += 1; ev = tuple(ev)
            if v in (eu, ev):
                adj[ps[0]].add(ps[1]); adj[ps[1]].add(ps[0])
        vis = set()
        for f0 in flist:
            if f0 in vis:
                continue
            comp = []; st = [f0]; vis.add(f0)
            while st:
                cur = st.pop(); comp.append(cur)
                for nb in adj[cur]:
                    if nb not in vis:
                        vis.add(nb); st.append(nb)
            if all(len(adj[x]) == 2 for x in comp):
                n_closed_vloops += 1
    require(18 - 34 + n_closed_vloops + 1 <= 2, f"Unexpected pinched d_lam exponent: {18 - 34 + n_closed_vloops + 1}")


def rigorous_activity_bound(cls, Fsup: arb, L2sq: arb, rF: arb) -> arb:
    nP = sum(cls["d2"]); comps = cls["comps"]; maxD = cls["maxD"]; nE = cls["nE"]
    if len(comps) == 1:
        if maxD == 2 or nE == 2 * nP - 1:
            return L2sq * (rF ** (nP - 2))
        return (L2sq ** 2) * (rF ** (nP - 4))
    spheres = [c for c in comps if c[2] == 0 and c[3] == 2]
    others = [c for c in comps if not (c[2] == 0 and c[3] == 2)]
    n_sv = len(cls["seam_v"]); n_se = sum(cls["seam_v"]) // 2
    if len(others) == 0:
        require(n_se < n_sv, f"Non-forest pure-sphere class encountered: {cls}")
        bd = arb(1)
        for (sz, _, _, _) in spheres:
            bd *= L2sq * (rF ** (sz - 2))
        return bd
    bd = arb(1)
    for (sz, _, _, _) in spheres:
        if n_se < n_sv:
            bd *= L2sq * (rF ** (sz - 2))
        else:
            b1 = Fsup * L2sq * (rF ** (sz - 3))
            b2 = (L2sq ** 2) * (rF ** (sz - 4))
            bd *= b1 if float(b1.upper()) >= float(b2.upper()) else b2
    tori = [c for c in others if c[2] == 0]
    open_c = [c for c in others if c[2] > 0]
    for (sz, _, _, _) in tori:
        bd *= L2sq * (rF ** (sz - 2))
    disks_ge2 = sorted([c[0] for c in open_c if c[3] == 1 and c[0] >= 2], reverse=True)
    disks_1 = [c[0] for c in open_c if c[3] == 1 and c[0] == 1]
    cyls = [c[0] for c in open_c if c[3] == 0]
    for _ in disks_1:
        bd *= Fsup
    for sz in cyls:
        bd *= L2sq * (rF ** (sz - 2))
    if len(disks_ge2) >= 2:
        bd *= L2sq * (rF ** (disks_ge2[0] + disks_ge2[1] - 2))
        for sz in disks_ge2[2:]:
            bd *= L2sq * (rF ** (sz - 2))
    else:
        for sz in disks_ge2:
            bd *= L2sq * (rF ** (sz - 2))
    return bd


def eval_cluster_fp_arb(N_or_1: int, beta_q: str, W0_q: str, rho_q: str, rmax_q: str, c18_cls, c19_cls, c20_cls, mode: str = "FP", up_to: int = 20):
    ba = A(beta_q); W0 = A(W0_q); rho = A(rho_q); rmax = A(rmax_q)
    if N_or_1 == 1:
        nb = u1_exact_norms_arb(ba); N_z = 2
    else:
        nb = suN_exact_norms_arb(N_or_1, ba); N_z = N_or_1
    keys, cnt_by_t0 = precompute_zN_tuples(N_z)
    rF = nb["r"]; g2 = nb["g2_min"]; L2f_sq = nb["L2f_sq"]; L2f = L2f_sq.sqrt(); Fsup = nb["Fsup"]

    S6 = L2f_sq * (rF ** 4); S10 = L2f_sq * (rF ** 8)
    S11 = ((L2f * (rF ** 4)) ** 2) * Fsup; S12 = L2f_sq * (rF ** 10)
    S14_d2 = L2f_sq * (rF ** 12); S14_d3 = (L2f_sq ** 2) * (rF ** 10)
    S15_159 = Fsup * L2f_sq * (rF ** 12); S15_555 = (L2f_sq ** 2) * (rF ** 11)
    S15_339 = (L2f_sq ** 2) * (rF ** 11); S15_111444 = (Fsup ** 3) * (L2f_sq ** 2) * (rF ** 8)
    S16_6_10 = S6 * S10; S16_d2 = L2f_sq * (rF ** 14); S16_2410 = (L2f_sq ** 2) * (rF ** 12)
    S16_466 = (L2f_sq ** 2) * (rF ** 12); S16_1555 = Fsup * (L2f_sq ** 2) * (rF ** 11)
    S16_11455 = (Fsup ** 2) * (L2f_sq ** 2) * (rF ** 10)
    S17_6_11 = S6 * S11; S17_1511 = Fsup * L2f_sq * (rF ** 14); S17_3disk = (L2f_sq ** 2) * (rF ** 13)
    S17_1_16 = Fsup * L2f_sq * (rF ** 14); S17_122336 = Fsup * (L2f_sq ** 4) * (rF ** 8)

    u2 = (g2 * rF * rF) / (rmax * (rho ** 6))
    u_psi = {tc: arb(0) for tc in range(N_z // 2 + 1)}
    for key in keys:
        k, counts_k = key
        Mk = arb(1)
        for tc, m in enumerate(counts_k):
            if m > 0:
                Mk *= nb["L_norms"][tc][k] ** m
        uk = Mk / ((rmax ** (arb(k) / 2)) * (rho ** (3 * k)))
        for tc in range(N_z // 2 + 1):
            cc = cnt_by_t0[tc].get(key, 0)
            if cc:
                u_psi[tc] += cc * uk
    x_by_t = [rho * ((5 * u2 + u_psi[1]) if min(t, N_z - t) == 1 else u_psi[min(t, N_z - t)]) for t in range(N_z)]
    km = arb(0)
    for d_u in range(1, 7):
        c_vec = [arb(0)] * N_z; c_vec[0] = arb(1)
        for _ in range(6 - d_u):
            c_vec = [c_vec[r] + sum((x_by_t[t] * c_vec[(r - t) % N_z] for t in range(N_z)), arb(0)) for r in range(N_z)]
        if d_u == 1:
            vals = [W0 * rho * (c_vec[0] - 1)] + [W0 * rho * c_vec[(N_z - t) % N_z] for t in range(1, N_z)]
            val = max(vals, key=lambda v: float(v.upper()))
        else:
            val = W0 * (rho ** d_u) * max(c_vec, key=lambda v: float(v.upper()))
        if float(val.upper()) > float(km.upper()):
            km = arb(val.upper())
    u_tot = sum(x_by_t, arb(0)) / rho

    R_pure = (
        12 * S6 * (W0 ** 9) + 180 * S10 * (W0 ** 15) + 198 * S11 * (W0 ** 16)
        + 240 * S12 * (W0 ** 18) + 720 * (S6 ** 2) * (W0 ** 18)
        + 3276 * S14_d2 * (W0 ** 21) + 672 * S14_d3 * (W0 ** 19)
        + (3 * 2220) * S15_159 * (W0 ** 21) + (3 * 60) * S15_555 * (W0 ** 21)
        + (3 * 160) * S15_339 * (W0 ** 21) + (3 * 80) * S15_111444 * (W0 ** 19)
        + (3 * 7680) * S16_6_10 * (W0 ** 24) + (3 * 512) * S16_6_10 * (W0 ** 23)
        + (3 * 2728) * S16_d2 * (W0 ** 24) + (3 * 256) * S16_2410 * (W0 ** 22)
        + (3 * 128) * S16_466 * (W0 ** 21) + (3 * 64) * S16_1555 * (W0 ** 21)
        + (3 * (896 + 288)) * S16_11455 * (W0 ** 21)
        + (3 * 8160) * S17_6_11 * (W0 ** 24) + (3 * 544) * S17_6_11 * (W0 ** 23)
        + (3 * 2720) * S17_1511 * (W0 ** 24) + (3 * 816) * S17_3disk * (W0 ** 23)
        + (3 * 68) * S17_1_16 * (W0 ** 24) + (3 * 272) * S17_122336 * (W0 ** 21)
    )
    if up_to >= 18:
        for cls in c18_cls:
            R_pure += (3 * cls["count"]) * rigorous_activity_bound(cls, Fsup, L2f_sq, rF) * (W0 ** cls["maxS"])
    if up_to >= 19:
        for cls in c19_cls:
            R_pure += (3 * cls["count"]) * rigorous_activity_bound(cls, Fsup, L2f_sq, rF) * (W0 ** cls["maxS"])
    if up_to >= 20:
        for cls in c20_cls:
            R_pure += (3 * cls["count"]) * rigorous_activity_bound(cls, Fsup, L2f_sq, rF) * (W0 ** cls["maxS"])
    R_pure += 6 * u_tot * (rmax ** (arb(up_to + 1) / 2))
    rhs = (W0 - 1) if mode == "FP" else W0.log()
    return bool(km < 1) and bool(R_pure < rhs), km, R_pure, rhs


def run_rust_dfs_c20_live() -> dict[int, int]:
    rustc = os.environ.get("RUSTC_BIN") or shutil.which("rustc")
    if not rustc:
        cands = [Path.home() / ".cargo/bin/rustc.exe", Path.home() / ".cargo/bin/rustc"]
        pf = os.environ.get("ProgramFiles")
        if pf:
            for p in sorted(Path(pf).glob("Rust*/bin/rustc.exe")):
                cands.append(p)
        for cand in cands:
            if cand.is_file():
                rustc = str(cand); break
    require(rustc is not None, "rustc compiler not found on PATH (required only for --run-rust-c20)")
    with tempfile.TemporaryDirectory(prefix="gcy_p67_rust_") as tmp_str:
        tmp = Path(tmp_str)
        exe = tmp / ("dfs_c20.exe" if os.name == "nt" else "dfs_c20")
        comp = subprocess.run([rustc, "-O", str(SRC_DIR / "dfs_c20.rs"), "-o", str(exe)], capture_output=True, text=True, check=False)
        require(comp.returncode == 0, f"rustc compile failed: {comp.stderr}")

        def run_mode(mode: str, max_np: int) -> dict[int, int]:
            proc = subprocess.run([str(exe), "--mode", mode, "--max-np", str(max_np)], capture_output=True, text=True, timeout=240, check=False)
            require(proc.returncode == 0, f"dfs_c20 failed ({mode}, {max_np}): {proc.stderr}")
            counts = {}
            for ln in proc.stdout.splitlines():
                m = re.match(r"\s*c\(\s*(\d+)\)\s*=\s*(\d+)", ln)
                if m:
                    counts[int(m.group(1))] = int(m.group(2))
            return counts

        c_mrv17 = run_mode("mrv", 17)
        c_min17 = run_mode("min", 17)
        c_sym20 = run_mode("sym-b2", 20)
        expected = {6: 4, 10: 60, 11: 66, 12: 320, 14: 1316, 15: 2520, 16: 12552, 17: 12580, 18: 63216, 19: 88426, 20: 456960}
        for np_k in range(6, 18):
            v = expected.get(np_k, 0)
            require(c_mrv17.get(np_k, 0) == v and c_min17.get(np_k, 0) == v and c_sym20.get(np_k, 0) == v, f"3-way Rust DFS mismatch at c({np_k})")
        for np_k in (18, 19, 20):
            require(c_sym20.get(np_k, 0) == expected[np_k], f"sym-b2 Rust DFS mismatch at c({np_k}): {c_sym20.get(np_k)}")
        return c_sym20


def run_gate_3_cluster(plant: int = 0, full_c20: bool = False) -> tuple[int, dict]:
    checks = 0
    if plant == 11:
        counts = run_closed_surface_dfs_py(12)
        require(counts[12] == 319, f"PLANT 11 REJECTED: bogus c(12)==319 refuted live (exact c(12)={counts[12]})")
        return 0, {}

    cert = json.loads((DATA_DIR / "cluster_c18_c20_cert.json").read_text(encoding="utf-8"))
    c18 = cert["c18_classes"]; c19 = cert["c19_classes"]; c20 = cert["c20_classes"]
    require(sum(x["count"] for x in c18) == 63216 and cert["c18_total"] == 63216, "c(18) class sum != 63216")
    require(sum(x["count"] for x in c19) == 88426 and cert["c19_total"] == 88426, "c(19) class sum != 88426")
    require(sum(x["count"] for x in c20) == 456960 and cert["c20_total"] == 456960, "c(20) class sum != 456960")
    fp_cert = cert["fp_kp_witnesses"]

    if plant == 12:
        w = fp_cert["c20"]["SU(3)"]["wit_fp"]
        ok_kp, _, rp_k, rhs_k = eval_cluster_fp_arb(3, "4833/10000", w[0], w[1], w[2], c18, c19, c20, "KP", 20)
        require(ok_kp, f"PLANT 12 REJECTED: bogus KP pass at SU(3) c(20) FP witness 0.4833 refuted (R_KP/rhs>={float((rp_k / rhs_k).lower()):.6f})")
        return 0, {}
    if plant == 13:
        w = fp_cert["c20"]["SU(3)"]["wit_fp"]
        ok_fp, _, rp_f, rhs_f = eval_cluster_fp_arb(3, "4900/10000", w[0], w[1], w[2], c18, c19, c20, "FP", 20)
        require(ok_fp, f"PLANT 13 REJECTED: bogus SU(3) FP@0.4900 refuted (R_FP/rhs>={float((rp_f / rhs_f).lower()):.6f})")
        return 0, {}

    counts_12 = run_closed_surface_dfs_py(12)
    exp_12 = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 4, 7: 0, 8: 0, 9: 0, 10: 60, 11: 66, 12: 320}
    for k, v in exp_12.items():
        require(counts_12[k] == v, f"Live 4D DFS c({k})={counts_12[k]} != {v}")
    audit_pinched_c18_rep(cert["c18_pinched_class576_rep"])
    checks += 2

    if full_c20:
        run_rust_dfs_c20_live()
        checks += 2

    out: dict = {}
    group_map = [("U(1)", 1), ("SU(2)", 2), ("SU(3)", 3), ("SU(4)", 4)]
    for up_to in (18, 19, 20):
        out[f"c{up_to}"] = {}
        for nm, N1 in group_map:
            entry = fp_cert[f"c{up_to}"][nm]
            wk0, rk0, rmk0 = entry["wit_kp"]
            ok_kp_bkp, km_bkp, rp_bkp, rhs_bkp = eval_cluster_fp_arb(N1, entry["beta_kp"], wk0, rk0, rmk0, c18, c19, c20, "KP", up_to)
            require(
                ok_kp_bkp and bool(km_bkp < 1) and bool(rp_bkp < rhs_bkp),
                f"Certified KP witness at beta_kp={entry['beta_kp']} failed for {nm} c({up_to})",
            )
            r_kp_bkp = rp_bkp / rhs_bkp
            require(
                float(km_bkp.upper()) <= entry["kp_km_ub"] and float(r_kp_bkp.upper()) <= entry["kp_ratio_ub"],
                f"Stored KP@beta_kp JSON upper bound violated outward rounding for {nm} c({up_to})",
            )

            w0, r0, rm0 = entry["wit_fp"]
            ok_fp, km_f, rp_f, rhs_f = eval_cluster_fp_arb(N1, entry["beta_fp"], w0, r0, rm0, c18, c19, c20, "FP", up_to)
            ok_kp, _, rp_k, rhs_k = eval_cluster_fp_arb(N1, entry["beta_fp"], w0, r0, rm0, c18, c19, c20, "KP", up_to)
            require(
                ok_fp and (not ok_kp) and bool(rp_k > rhs_k),
                f"FP pass / KP-at-FP-witness fail check failed for {nm} c({up_to})",
            )
            r_fp = rp_f / rhs_f
            r_kp_at_fp = rp_k / rhs_k
            require(
                float(km_f.upper()) <= entry["km_ub"]
                and float(r_fp.upper()) <= entry["R_fp_ratio_ub"]
                and float(r_kp_at_fp.lower()) >= entry["R_kp_ratio_lb"],
                f"Stored FP/KP@FP_wit JSON outward bound mismatch for {nm} c({up_to})",
            )
            out[f"c{up_to}"][nm] = {
                "km": km_f, "r_fp": r_fp, "r_kp": r_kp_at_fp,
                "kp_km": km_bkp, "kp_r": r_kp_bkp,
            }
            checks += 2

    dfs_tag = "live Rust 3-way c(6..17) + sym-b2 c(18..20)" if full_c20 else "live DFS c(6..12) + c(18..20) class/pinch audit"
    print(
        f"  [Gate 3 Cluster] PASS: {dfs_tag} | c(20) FP/KP witnesses (12/12 KP@beta_kp PASS, 12/12 FP@beta_fp PASS + KP@FP_wit FAIL): "
        f"U(1) 0.1717/0.1716 | SU(2) 0.2477/0.2475 | SU(3) 0.4833/0.4829 | SU(4) 0.7292/0.7288",
        flush=True,
    )
    return checks, out


# =============================================================================
# GATE 4: (2 x 2) x INFTY SU(2) 8-6J TRANSFER MATRIX & SYLVESTER LDL^T
# =============================================================================
def tri_ok(a2: int, b2: int, c2: int) -> bool:
    return ((a2 + b2 + c2) % 2 == 0) and (a2 + b2 >= c2) and (a2 + c2 >= b2) and (b2 + c2 >= a2)


def delta_sq_Q(a2: int, b2: int, c2: int) -> Q:
    s = (a2 + b2 + c2) // 2
    return Q(FACT[s - c2] * FACT[s - b2] * FACT[s - a2], FACT[s + 1])


_6J_CACHE = {}


def wigner6j_arb(j1: int, j2: int, j3: int, j4: int, j5: int, j6: int) -> arb:
    key = (j1, j2, j3, j4, j5, j6)
    v = _6J_CACHE.get(key)
    if v is not None:
        return v
    if not (tri_ok(j1, j2, j3) and tri_ok(j1, j5, j6) and tri_ok(j4, j2, j6) and tri_ok(j4, j5, j3)):
        _6J_CACHE[key] = arb(0); return arb(0)
    d2 = delta_sq_Q(j1, j2, j3) * delta_sq_Q(j1, j5, j6) * delta_sq_Q(j4, j2, j6) * delta_sq_Q(j4, j5, j3)
    s1 = (j1 + j2 + j3) // 2; s2 = (j1 + j5 + j6) // 2; s3 = (j4 + j2 + j6) // 2; s4 = (j4 + j5 + j3) // 2
    p1 = (j1 + j2 + j4 + j5) // 2; p2 = (j2 + j3 + j5 + j6) // 2; p3 = (j3 + j1 + j6 + j4) // 2
    tot = Q(0)
    for t in range(max(s1, s2, s3, s4), min(p1, p2, p3) + 1):
        den = FACT[t - s1] * FACT[t - s2] * FACT[t - s3] * FACT[t - s4] * FACT[p1 - t] * FACT[p2 - t] * FACT[p3 - t]
        tot += (-Q(FACT[t + 1], den)) if (t & 1) else Q(FACT[t + 1], den)
    if tot == 0:
        v = arb(0)
    else:
        v2 = d2 * tot * tot
        v = arb(1 if tot > 0 else -1) * arb(fmpq(v2.numerator, v2.denominator)).sqrt()
    _6J_CACHE[key] = v
    return v


def wigner3j_float(j1, j2, j3, m1, m2, m3) -> float:
    if m1 + m2 + m3 != 0 or not tri_ok(j1, j2, j3):
        return 0.0
    if abs(m1) > j1 or abs(m2) > j2 or abs(m3) > j3:
        return 0.0
    if ((j1 - m1) & 1) or ((j2 - m2) & 1) or ((j3 - m3) & 1):
        return 0.0
    pref = float(delta_sq_Q(j1, j2, j3)) * FACT[(j1 + m1) // 2] * FACT[(j1 - m1) // 2] * FACT[(j2 + m2) // 2] * FACT[(j2 - m2) // 2] * FACT[(j3 + m3) // 2] * FACT[(j3 - m3) // 2]
    t_min = max(0, (j2 - j3 - m1) // 2, (j1 - j3 + m2) // 2)
    t_max = min((j1 + j2 - j3) // 2, (j1 - m1) // 2, (j2 + m2) // 2)
    s = sum(((-1.0 if (t & 1) else 1.0) / (FACT[t] * FACT[(j1 + j2 - j3) // 2 - t] * FACT[(j1 - m1) // 2 - t] * FACT[(j2 + m2) // 2 - t] * FACT[(j3 - j2 + m1) // 2 + t] * FACT[(j3 - j1 - m2) // 2 + t])
             for t in range(t_min, t_max + 1)), 0.0)
    return (-1.0 if (((j1 - j2 - m3) // 2) & 1) else 1.0) * math.sqrt(pref) * s


def arb_ldlt_inertia(M_list, mu: arb) -> tuple[int, int]:
    n = len(M_list)
    L = [[arb(0)] * n for _ in range(n)]; D = [arb(0)] * n
    n_neg = 0; n_pos = 0
    for j in range(n):
        s = sum((L[j][k] * L[j][k] * D[k] for k in range(j)), arb(0))
        dj = (mu - M_list[j][j]) - s
        if bool(dj > 0):
            n_pos += 1
        elif bool(dj < 0):
            n_neg += 1
        else:
            raise VerificationError(f"Indeterminate LDL^T pivot at j={j}")
        D[j] = dj; L[j][j] = arb(1)
        for i in range(j + 1, n):
            si = sum((L[i][k] * L[j][k] * D[k] for k in range(j)), arb(0))
            L[i][j] = (-M_list[i][j] - si) / dj
    return n_neg, n_pos


@functools.lru_cache(maxsize=None)
def sqrt_int_arb(n: int) -> arb:
    return arb(n).sqrt()


def su2_wigner_D(j2: int, U: np.ndarray) -> np.ndarray:
    a = U[0, 0]; b = U[0, 1]; c = U[1, 0]; d = U[1, 1]
    n = j2 + 1
    D = np.zeros((n, n), dtype=np.complex128)
    for im in range(n):
        jp = im; jm = j2 - im
        for in_ in range(n):
            kp = in_; km = j2 - in_
            val = 0.0j
            for r in range(max(0, kp - jm), min(jp, kp) + 1):
                s = kp - r
                val += math.comb(jp, r) * math.comb(jm, s) * (a ** r) * (c ** (jp - r)) * (b ** s) * (d ** (jm - s))
            D[im, in_] = val * math.sqrt(FACT[kp] * FACT[km] / (FACT[jp] * FACT[jm]))
    return D.T


def vertex_intertwiner_2x2(jxo, jxi, jyo, jyi, L, ao, ai, bo, bi) -> float:
    M = ao - ai
    if bo - bi != -M or abs(M) > L or ((L - M) & 1):
        return 0.0
    w1 = wigner3j_float(jxo, jxi, L, ao, -ai, -M)
    if abs(w1) < 1e-15:
        return 0.0
    w2 = wigner3j_float(jyo, jyi, L, bo, -bi, M)
    if abs(w2) < 1e-15:
        return 0.0
    exp2 = ((jxi - ai) // 2) + ((jyi - bi) // 2) + ((L - M) // 2)
    return math.sqrt(L + 1) * (-1.0 if (exp2 & 1) else 1.0) * w1 * w2


def eval_Phi_2x2(s, links) -> complex:
    jx00, jx10, jx01, jx11, jy00, jy10, jy01, jy11, L00, L10, L01, L11 = s
    Ds = [su2_wigner_D(s[i], links[i]) for i in range(8)]
    pref = 1.0
    for j in s[:8]:
        pref *= math.sqrt(j + 1)

    def make_V(jxo, jxi, jyo, jyi, L):
        T = np.zeros((jxo + 1, jxi + 1, jyo + 1, jyi + 1), dtype=float)
        for io in range(jxo + 1):
            ao = 2 * io - jxo
            for ii in range(jxi + 1):
                ai = 2 * ii - jxi
                for jo in range(jyo + 1):
                    bo = 2 * jo - jyo
                    for ji in range(jyi + 1):
                        bi = 2 * ji - jyi
                        v = vertex_intertwiner_2x2(jxo, jxi, jyo, jyi, L, ao, ai, bo, bi)
                        if v != 0.0:
                            T[io, ii, jo, ji] = v
        return T

    V00 = make_V(jx00, jx10, jy00, jy01, L00); V10 = make_V(jx10, jx00, jy10, jy11, L10)
    V01 = make_V(jx01, jx11, jy01, jy00, L01); V11 = make_V(jx11, jx01, jy11, jy10, L11)
    A_t = np.einsum("abeg,aA,Bb,BAfh->egfh", V00, Ds[0], Ds[1], V10)
    B_t = np.einsum("cdge,cC,Dd,DChf->gehf", V01, Ds[2], Ds[3], V11)
    return pref * complex(np.einsum("egfh,eE,fF,Gg,Hh,GEHF->", A_t, Ds[4], Ds[5], Ds[6], Ds[7], B_t))


def Tx_2x2(s):
    return (s[1], s[0], s[3], s[2], s[5], s[4], s[7], s[6], s[9], s[8], s[11], s[10])


def Ty_2x2(s):
    return (s[2], s[3], s[0], s[1], s[6], s[7], s[4], s[5], s[10], s[11], s[8], s[9])


def Txy_2x2(s):
    return Tx_2x2(Ty_2x2(s))


def Rxy_2x2(s):
    return (s[4], s[6], s[5], s[7], s[0], s[2], s[1], s[3], s[8], s[10], s[9], s[11])


def exact_msum_P00_2x2(s_bra, s_ket, k2: int) -> float:
    for idx in (1, 3, 6, 7):
        if s_bra[idx] != s_ket[idx]:
            return 0.0
    jx00p, jx10, jx01p, jx11, jy00p, jy10p, jy01, jy11, L00p, L10p, L01p, L11p = s_bra
    jx00, _, jx01, _, jy00, jy10, _, _, L00, L10, L01, L11 = s_ket
    for jp, j in [(jx00p, jx00), (jx01p, jx01), (jy00p, jy00), (jy10p, jy10)]:
        if not tri_ok(jp, k2, j):
            return 0.0

    def v_factor(jxo_p, jxo, jxi_p, jxi, jyo_p, jyo, jyi_p, jyi, Lp, L, mode):
        tot = 0.0
        for im in range(k2 + 1):
            m = 2 * im - k2
            for io_p in range(jxo_p + 1):
                ao_p = 2 * io_p - jxo_p
                for ii_p in range(jxi_p + 1):
                    ai_p = 2 * ii_p - jxi_p
                    for jo_p in range(jyo_p + 1):
                        bo_p = 2 * jo_p - jyo_p
                        for ji_p in range(jyi_p + 1):
                            bi_p = 2 * ji_p - jyi_p
                            v_bra = vertex_intertwiner_2x2(jxo_p, jxi_p, jyo_p, jyi_p, Lp, ao_p, ai_p, bo_p, bi_p)
                            if v_bra == 0.0:
                                continue
                            if mode == "00":
                                ao, ai, bo, bi = ao_p - m, ai_p, bo_p + m, bi_p
                                if abs(ao) > jxo or abs(bo) > jyo:
                                    continue
                                wx = wigner3j_float(jxo, k2, jxo_p, ao, m, -ao_p); wy = wigner3j_float(jyo, k2, jyo_p, bo, -m, -bo_p)
                                ph = ((jxo_p - ao_p) // 2) + ((jyo_p - bo_p) // 2) + ((k2 - m) // 2)
                            elif mode == "10":
                                ao, ai, bo, bi = ao_p, ai_p - m, bo_p - m, bi_p
                                if abs(ai) > jxi or abs(bo) > jyo:
                                    continue
                                wx = wigner3j_float(jxi, k2, jxi_p, ai, m, -ai_p); wy = wigner3j_float(jyo, k2, jyo_p, bo, m, -bo_p)
                                ph = ((jxi_p - ai_p) // 2) + ((jyo_p - bo_p) // 2)
                            elif mode == "11":
                                ao, ai, bo, bi = ao_p, ai_p + m, bo_p, bi_p - m
                                if abs(ai) > jxi or abs(bi) > jyi:
                                    continue
                                wx = wigner3j_float(jxi, k2, jxi_p, ai, -m, -ai_p); wy = wigner3j_float(jyi, k2, jyi_p, bi, m, -bi_p)
                                ph = ((jxi_p - ai_p) // 2) + ((jyi_p - bi_p) // 2) + ((k2 - m) // 2)
                            else:
                                ao, ai, bo, bi = ao_p + m, ai_p, bo_p, bi_p + m
                                if abs(ao) > jxo or abs(bi) > jyi:
                                    continue
                                wx = wigner3j_float(jxo, k2, jxo_p, ao, -m, -ao_p); wy = wigner3j_float(jyi, k2, jyi_p, bi, -m, -bi_p)
                                ph = ((jxo_p - ao_p) // 2) + ((jyi_p - bi_p) // 2)
                            if abs(wx) < 1e-15 or abs(wy) < 1e-15:
                                continue
                            v_ket = vertex_intertwiner_2x2(jxo, jxi, jyo, jyi, L, ao, ai, bo, bi)
                            if v_ket == 0.0:
                                continue
                            tot += (-1.0 if (ph & 1) else 1.0) * v_bra * v_ket * wx * wy
        return tot

    v00 = v_factor(jx00p, jx00, jx10, jx10, jy00p, jy00, jy01, jy01, L00p, L00, "00")
    v10 = v_factor(jx10, jx10, jx00p, jx00, jy10p, jy10, jy11, jy11, L10p, L10, "10")
    v11 = v_factor(jx11, jx11, jx01p, jx01, jy11, jy11, jy10p, jy10, L11p, L11, "11")
    v01 = v_factor(jx01p, jx01, jx11, jx11, jy01, jy01, jy00p, jy00, L01p, L01, "01")
    return math.sqrt((jx00p + 1) * (jx00 + 1) * (jx01p + 1) * (jx01 + 1) * (jy00p + 1) * (jy00 + 1) * (jy10p + 1) * (jy10 + 1)) * v00 * v10 * v11 * v01


def chi_k_P00_2x2_arb(s_bra, s_ket, k2: int, corrupt_sign: bool = False) -> arb:
    if s_bra[1] != s_ket[1] or s_bra[3] != s_ket[3] or s_bra[6] != s_ket[6] or s_bra[7] != s_ket[7]:
        return arb(0)
    jx00p, jx10, jx01p, jx11, jy00p, jy10p, jy01, jy11, L00p, L10p, L01p, L11p = s_bra
    jx00, _, jx01, _, jy00, jy10, _, _, L00, L10, L01, L11 = s_ket
    if not (tri_ok(jx00p, k2, jx00) and tri_ok(jx01p, k2, jx01) and tri_ok(jy00p, k2, jy00) and tri_ok(jy10p, k2, jy10)):
        return arb(0)
    if not (tri_ok(L00p, k2, L00) and tri_ok(L10p, k2, L10) and tri_ok(L01p, k2, L01) and tri_ok(L11p, k2, L11)):
        return arb(0)

    def v6(jxp, jx, jxs, jyp, jy, jys, Lp, L):
        w1 = wigner6j_arb(jxp, k2, jx, L, jxs, Lp)
        if bool(w1 == 0):
            return arb(0)
        w2 = wigner6j_arb(jyp, k2, jy, L, jys, Lp)
        if bool(w2 == 0):
            return arb(0)
        return sqrt_int_arb((Lp + 1) * (L + 1)) * w1 * w2

    p00 = v6(jx00p, jx00, jx10, jy00p, jy00, jy01, L00p, L00)
    if bool(p00 == 0):
        return arb(0)
    p10 = v6(jx00p, jx00, jx10, jy10p, jy10, jy11, L10p, L10)
    if bool(p10 == 0):
        return arb(0)
    p11 = v6(jx01p, jx01, jx11, jy10p, jy10, jy11, L11p, L11)
    if bool(p11 == 0):
        return arb(0)
    p01 = v6(jx01p, jx01, jx11, jy00p, jy00, jy01, L01p, L01)
    if bool(p01 == 0):
        return arb(0)
    ph = (((jx00p + jx10 + L00p) // 2) + ((jx00 + jx10 + L00) // 2)
          + ((jx01p + jx11 + L01p) // 2) + ((jx01 + jx11 + L01) // 2)
          + ((jy00p + jy01 + L00p) // 2) + ((jy00 + jy01 + L00) // 2)
          + ((jy10p + jy11 + L10p) // 2) + ((jy10 + jy11 + L10) // 2))
    sgn = 1 if corrupt_sign else (-1 if (ph & 1) else 1)
    pref = sqrt_int_arb((jx00p + 1) * (jx00 + 1) * (jx01p + 1) * (jx01 + 1) * (jy00p + 1) * (jy00 + 1) * (jy10p + 1) * (jy10 + 1))
    return arb(sgn) * pref * p00 * p10 * p11 * p01


def apply_chi_P00_sparse(s, k2: int):
    jx00, jx10, jx01, jx11, jy00, jy10, jy01, jy11, L00, L10, L01, L11 = s
    out = []
    ph_ket = (((jx00 + jx10 + L00) // 2) + ((jx01 + jx11 + L01) // 2) + ((jy00 + jy01 + L00) // 2) + ((jy10 + jy11 + L10) // 2))

    def v6_list(jxp, jx, jxs, jyp, jy, jys, L_old, L_lo, L_hi, add_tx: bool, add_ty: bool):
        res = []
        for Lp in range(L_lo, L_hi + 1, 2):
            if ((Lp + jxp + jxs) & 1) or ((Lp + L_old + k2) & 1):
                continue
            w1 = wigner6j_arb(jxp, k2, jx, L_old, jxs, Lp)
            if bool(w1 == 0):
                continue
            w2 = wigner6j_arb(jyp, k2, jy, L_old, jys, Lp)
            if bool(w2 == 0):
                continue
            val = sqrt_int_arb((Lp + 1) * (L_old + 1)) * w1 * w2
            ph_v = ((jxp + jxs + Lp) // 2 if add_tx else 0) + ((jyp + jys + Lp) // 2 if add_ty else 0)
            if ph_v & 1:
                val = -val
            res.append((Lp, val))
        return res

    x00s = range(abs(jx00 - k2), jx00 + k2 + 1, 2); x01s = range(abs(jx01 - k2), jx01 + k2 + 1, 2)
    y00s = range(abs(jy00 - k2), jy00 + k2 + 1, 2); y10s = range(abs(jy10 - k2), jy10 + k2 + 1, 2)
    pref_ket = (jx00 + 1) * (jx01 + 1) * (jy00 + 1) * (jy10 + 1)
    sgn_ket = -1 if (ph_ket & 1) else 1
    for jx00p in x00s:
        Lx00_lo, Lx00_hi = abs(jx00p - jx10), jx00p + jx10
        for jy00p in y00s:
            p00_l = v6_list(jx00p, jx00, jx10, jy00p, jy00, jy01, L00, max(Lx00_lo, abs(jy00p - jy01), abs(L00 - k2)), min(Lx00_hi, jy00p + jy01, L00 + k2), True, True)
            if not p00_l:
                continue
            for jy10p in y10s:
                p10_l = v6_list(jx00p, jx00, jx10, jy10p, jy10, jy11, L10, max(Lx00_lo, abs(jy10p - jy11), abs(L10 - k2)), min(Lx00_hi, jy10p + jy11, L10 + k2), False, True)
                if not p10_l:
                    continue
                for jx01p in x01s:
                    Lx01_lo, Lx01_hi = abs(jx01p - jx11), jx01p + jx11
                    p01_l = v6_list(jx01p, jx01, jx11, jy00p, jy00, jy01, L01, max(Lx01_lo, abs(jy00p - jy01), abs(L01 - k2)), min(Lx01_hi, jy00p + jy01, L01 + k2), True, False)
                    if not p01_l:
                        continue
                    p11_l = v6_list(jx01p, jx01, jx11, jy10p, jy10, jy11, L11, max(Lx01_lo, abs(jy10p - jy11), abs(L11 - k2)), min(Lx01_hi, jy10p + jy11, L11 + k2), False, False)
                    if not p11_l:
                        continue
                    pref = arb(sgn_ket) * sqrt_int_arb(pref_ket * (jx00p + 1) * (jx01p + 1) * (jy00p + 1) * (jy10p + 1))
                    for L00p, v00 in p00_l:
                        pv00 = pref * v00
                        for L10p, v10 in p10_l:
                            pv010 = pv00 * v10
                            for L01p, v01 in p01_l:
                                pv0101 = pv010 * v01
                                for L11p, v11 in p11_l:
                                    out.append(((jx00p, jx10, jx01p, jx11, jy00p, jy10p, jy01, jy11, L00p, L10p, L01p, L11p), pv0101 * v11))
    return out


def certify_2x2_beta(beta_q: str, ecut: float, K_sum: int):
    ba = A(beta_q); I1 = In_arb(1, ba, terms=80); max_j2 = 12
    c_arb = [In_arb(j2 + 1, ba, terms=80) / I1 for j2 in range(max_j2 + 2)]
    c_flt = [float(c.upper()) for c in c_arb]
    require(c_flt[max_j2 + 1] < ecut, f"max_j2 too small for beta={beta_q}")
    eps_weyl = arb(fmpq(math.ceil(ecut * 10 ** 12), 10 ** 12))
    w_k = [(-ba).exp() * (arb(2 * (k2 + 1)) / ba) * In_arb(k2 + 1, ba, terms=80) for k2 in range(K_sum + 1)]
    sum_P = sum((arb((kA + 1) * (kB + 1)) * w_k[kA] * w_k[kB] for kA in range(K_sum + 1) for kB in range(K_sum - kA + 1)), arb(0))
    delta_P = arb((1 - sum_P).upper())
    if bool(delta_P < 0):
        delta_P = arb(0)
    delta_tot = arb((2 * delta_P).upper())
    m_u1 = -(In_arb(1, ba, terms=80) / In_arb(0, ba, terms=80)).log()

    chi_cache = {}; A_cache = {}

    def get_chi00(st, k2):
        key = (st, k2)
        res = chi_cache.get(key)
        if res is None:
            res = apply_chi_P00_sparse(st, k2)
            if len(chi_cache) < 2500:
                chi_cache[key] = res
        return res

    def get_A(st):
        v = A_cache.get(st)
        if v is None:
            s_xy = Txy_2x2(st); out = defaultdict(lambda: arb(0))
            for kB in range(K_sum + 1):
                wB = w_k[kB]
                for s_mid_xy, vB in get_chi00(s_xy, kB):
                    s_mid = Txy_2x2(s_mid_xy); wvB = wB * vB
                    for kA in range(K_sum - kB + 1):
                        wAB = w_k[kA] * wvB
                        for s_fin, vA in get_chi00(s_mid, kA):
                            out[s_fin] += wAB * vA
            v = {k: val for k, val in out.items() if not bool(val == 0)}
            A_cache[st] = v
        return v

    def sparse_inner_Tx(va, vb):
        if len(va) > len(vb):
            va, vb = vb, va
        acc = arb(0)
        for st, x in va.items():
            y = vb.get(Tx_2x2(st))
            if y is not None:
                acc += x * y
        return acc

    subs = {}
    for ex, ey in [(0, 0), (1, 0), (1, 1)]:
        chi_cache.clear(); A_cache.clear()
        raw_st = []
        for j00 in range(max_j2 + 1):
            c0 = c_flt[j00]
            if c0 < ecut:
                break
            for j10 in range(max_j2 + 1):
                c1 = c0 * c_flt[j10]
                if c1 < ecut:
                    break
                for j01 in range((j00 + ex) & 1, max_j2 + 1, 2):
                    c2 = c1 * c_flt[j01]
                    if c2 < ecut:
                        break
                    for j11 in range((j10 + ex) & 1, max_j2 + 1, 2):
                        c3 = c2 * c_flt[j11]
                        if c3 < ecut:
                            break
                        for y00 in range(max_j2 + 1):
                            c4 = c3 * c_flt[y00]
                            if c4 < ecut:
                                break
                            for y10 in range((y00 + ey) & 1, max_j2 + 1, 2):
                                c5 = c4 * c_flt[y10]
                                if c5 < ecut:
                                    break
                                for y01 in range((j00 + j10 + y00) & 1, max_j2 + 1, 2):
                                    c6 = c5 * c_flt[y01]
                                    if c6 < ecut:
                                        break
                                    for y11 in range((y01 + ey) & 1, max_j2 + 1, 2):
                                        if (j00 + j10 + y10 + y11) & 1:
                                            continue
                                        if c6 * c_flt[y11] < ecut:
                                            break
                                        L00s = [L for L in range(abs(j00 - j10), j00 + j10 + 1, 2) if tri_ok(y00, y01, L)]
                                        if not L00s:
                                            continue
                                        L10s = [L for L in range(abs(j00 - j10), j00 + j10 + 1, 2) if tri_ok(y10, y11, L)]
                                        if not L10s:
                                            continue
                                        L01s = [L for L in range(abs(j01 - j11), j01 + j11 + 1, 2) if tri_ok(y00, y01, L)]
                                        if not L01s:
                                            continue
                                        L11s = [L for L in range(abs(j01 - j11), j01 + j11 + 1, 2) if tri_ok(y10, y11, L)]
                                        if not L11s:
                                            continue
                                        for L00 in L00s:
                                            for L10 in L10s:
                                                for L01 in L01s:
                                                    for L11 in L11s:
                                                        raw_st.append((j00, j10, j01, j11, y00, y10, y01, y11, L00, L10, L01, L11))
        for sx in (1, -1):
            for sy in (1, -1):
                seen = set(); basis = []
                for s in raw_st:
                    if s in seen:
                        continue
                    om = defaultdict(int)
                    for ax, ay, st in [(1, 1, s), (sx, 1, Tx_2x2(s)), (1, sy, Ty_2x2(s)), (sx, sy, Txy_2x2(s))]:
                        om[st] += ax * ay; seen.add(st)
                    nz = [(st, c) for st, c in sorted(om.items()) if c != 0]
                    if not nz:
                        continue
                    inv_n = arb(1) / sqrt_int_arb(sum(c * c for _, c in nz))
                    basis.append([(st, arb(c) * inv_n) for st, c in nz])
                n_st = len(basis)
                if n_st == 0:
                    subs[(ex, ey, sx, sy)] = {"n_st": 0, "lam0_lo": arb(0), "lam0_hi": arb((delta_tot + eps_weyl).upper()),
                                              "lam1_lo": arb(0), "lam1_hi": arb((delta_tot + eps_weyl).upper())}
                    continue
                sqrt_k = []; A_b = []
                for bvec in basis:
                    s0 = bvec[0][0]; ek = arb(1)
                    for idx_l in range(8):
                        ek *= c_arb[s0[idx_l]]
                    sqrt_k.append(ek.sqrt())
                    comb = defaultdict(lambda: arb(0))
                    for st, coeff in bvec:
                        for so, vo in get_A(st).items():
                            comb[so] += coeff * vo
                    A_b.append({k: v for k, v in comb.items() if not bool(v == 0)})
                M_arb = [[arb(0)] * n_st for _ in range(n_st)]; M_np = np.zeros((n_st, n_st), dtype=float)
                for i in range(n_st):
                    for j in range(i, n_st):
                        val = sqrt_k[i] * sqrt_k[j] * arb(sx) * sparse_inner_Tx(A_b[i], A_b[j])
                        M_arb[i][j] = M_arb[j][i] = val; M_np[i, j] = M_np[j, i] = float(val.mid())
                del A_b
                evals = np.linalg.eigvalsh(M_np)
                l0_est = float(evals[-1]); l1_est = float(evals[-2]) if n_st >= 2 else 0.0

                def bracket(est, t_lo, t_hi):
                    step = 1e-12
                    while True:
                        mu_hi = arb(est + step)
                        try:
                            neg, _ = arb_ldlt_inertia(M_arb, mu_hi)
                            if neg <= t_hi:
                                break
                        except VerificationError:
                            pass
                        step *= 10.0
                    step = 1e-12
                    while True:
                        mu_lo = arb(est - step)
                        try:
                            neg, _ = arb_ldlt_inertia(M_arb, mu_lo)
                            if neg >= t_lo:
                                break
                        except VerificationError:
                            pass
                        step *= 10.0
                    return mu_lo, mu_hi

                l0_lo_m, l0_hi_m = bracket(l0_est, 1, 0)
                lam0_lo = arb((l0_lo_m - delta_tot).lower()); lam0_hi = arb((l0_hi_m + delta_tot + eps_weyl).upper())
                if ex == 0 and ey == 0 and sx == 1 and sy == 1 and n_st >= 2:
                    l1_lo_m, l1_hi_m = bracket(l1_est, 2, 1)
                    lam1_lo = arb((l1_lo_m - delta_tot).lower()); lam1_hi = arb((l1_hi_m + delta_tot + eps_weyl).upper())
                else:
                    lam1_lo, lam1_hi = arb(0), arb((delta_tot + eps_weyl).upper())
                subs[(ex, ey, sx, sy)] = {"n_st": n_st, "lam0_lo": lam0_lo, "lam0_hi": lam0_hi, "lam1_lo": lam1_lo, "lam1_hi": lam1_hi}

    vac = subs[(0, 0, 1, 1)]
    lam0_lo, lam0_hi = vac["lam0_lo"], vac["lam0_hi"]
    m00p_lo = -(vac["lam1_hi"] / lam0_lo).log(); m00p_hi = -(vac["lam1_lo"] / lam0_hi).log()
    l10_hi_all = max((subs[(1, 0, sx, sy)]["lam0_hi"] for sx in (1, -1) for sy in (1, -1)), key=lambda a: float(a.upper()))
    m10_lo = -(l10_hi_all / lam0_lo).log(); m10_hi = -(subs[(1, 0, 1, 1)]["lam0_lo"] / lam0_hi).log()
    l11_hi_all = max((subs[(1, 1, sx, sy)]["lam0_hi"] for sx in (1, -1) for sy in (1, -1)), key=lambda a: float(a.upper()))
    m11_lo = -(l11_hi_all / lam0_lo).log()
    l00_other_hi = max(subs[(0, 0, 1, -1)]["lam0_hi"], subs[(0, 0, -1, 1)]["lam0_hi"], subs[(0, 0, -1, -1)]["lam0_hi"], key=lambda a: float(a.upper()))
    all_exc_hi = max([vac["lam1_hi"], l00_other_hi, l10_hi_all, l11_hi_all], key=lambda a: float(a.upper()))
    m_glob_lo = -(all_exc_hi / lam0_lo).log()
    return {"m00p_lo": m00p_lo, "m00p_hi": m00p_hi, "m10_lo": m10_lo, "m10_hi": m10_hi, "m11_lo": m11_lo, "m_glob_lo": m_glob_lo, "m_u1": m_u1}


def run_gate_4_transfer_matrix(plant: int = 0, full_arb: bool = False) -> tuple[int, dict]:
    checks = 0
    rng = np.random.default_rng(20261127)

    def rand_su2():
        g = rng.standard_normal(4); g /= np.linalg.norm(g)
        return np.array([[g[0] + 1j * g[3], g[2] + 1j * g[1]], [-g[2] + 1j * g[1], g[0] - 1j * g[3]]], dtype=np.complex128)

    links = [rand_su2() for _ in range(8)]
    apply_Tx = lambda ls: [ls[1], ls[0], ls[3], ls[2], ls[5], ls[4], ls[7], ls[6]]
    apply_Ty = lambda ls: [ls[2], ls[3], ls[0], ls[1], ls[6], ls[7], ls[4], ls[5]]
    apply_Rxy = lambda ls: [ls[4], ls[6], ls[5], ls[7], ls[0], ls[2], ls[1], ls[3]]
    for s in [(1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1), (2, 1, 1, 2, 1, 2, 2, 1, 1, 3, 3, 1)]:
        v0 = eval_Phi_2x2(s, links)
        require(abs(v0 - eval_Phi_2x2(Tx_2x2(s), apply_Tx(links))) < 1e-14, "Tx invariance failed")
        require(abs(v0 - eval_Phi_2x2(Ty_2x2(s), apply_Ty(links))) < 1e-14, "Ty invariance failed")
        require(abs(abs(v0) - abs(eval_Phi_2x2(Rxy_2x2(s), apply_Rxy(links)))) < 1e-14, "Rxy isometric symmetry failed")
    checks += 1

    pairs = [
        ((0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), (1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1), 1),
        ((1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1), (2, 0, 2, 0, 2, 2, 0, 0, 2, 2, 2, 2), 1),
        ((1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1), (1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1), 2),
        ((1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), (0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1), 1),
        ((1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2), (2, 1, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1), 1),
        ((2, 1, 1, 2, 1, 2, 2, 1, 1, 3, 3, 1), (1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 0, 2), 1),
        ((2, 1, 1, 2, 1, 2, 2, 1, 1, 3, 3, 1), (2, 1, 1, 2, 1, 2, 2, 1, 1, 3, 3, 1), 2),
        ((1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0), (2, 1, 2, 1, 1, 1, 0, 0, 1, 1, 1, 1), 1),
        ((2, 0, 2, 0, 2, 2, 0, 0, 2, 2, 2, 2), (1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1), 3),
        ((1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 0), (0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1), 1),
    ]
    for sb, sk, k2 in pairs:
        em = exact_msum_P00_2x2(sb, sk, k2)
        e8 = float(chi_k_P00_2x2_arb(sb, sk, k2, corrupt_sign=(plant == 14)).mid())
        require(abs(em - e8) < 1e-13, f"PLANT 14 REJECTED: 8-6j vs exact finite-m-sum mismatch: {em} vs {e8}")
    if plant == 14:
        return 0, {}
    checks += 1

    if plant in (15, 16):
        r_half = certify_2x2_beta("1/2", 1e-5, 7)
        if plant == 15:
            require(bool(r_half["m00p_hi"] >= arb("8.5")), f"PLANT 15 REJECTED: bogus (2x2) m_00++(beta=1/2)>=8.5 refuted (ub={float(r_half['m00p_hi'].upper()):.6f} < 8.5)")
        if plant == 16:
            require(bool(r_half["m10_lo"] <= arb("3.5")), f"PLANT 16 REJECTED: bogus (2x2) toron-collapse m_10(beta=1/2)<=3.5 refuted (lb={float(r_half['m10_lo'].lower()):.6f} > 3.5)")
        return 0, {}

    cfgs = [("1/2", 1e-5, 7)] + ([("1", 5e-5, 8), ("3/2", 2e-4, 9), ("2", 7e-4, 10)] if full_arb else [])
    live_tm = {}
    summary = []
    for bq, ecut, ks in cfgs:
        r = certify_2x2_beta(bq, ecut, ks)
        require(bool(r["m00p_lo"] > 2.5 * r["m_u1"]) and bool(r["m_glob_lo"] > 0), f"(2x2) gap failed at beta={bq}")
        live_tm[bq] = r
        summary.append(f"b={bq}:0++[{float(r['m00p_lo'].lower()):.4f},{float(r['m00p_hi'].upper()):.4f}]({float((r['m00p_lo'] / r['m_u1']).lower()):.2f}xU1)/m10>={float(r['m10_lo'].lower()):.4f}")
        checks += 1

    tm_rows = json.loads((DATA_DIR / "transfer_2x2_cert.json").read_text(encoding="utf-8"))
    by_b = {r["beta"]: r for r in tm_rows}
    for bq in ("1/2", "1", "3/2", "2"):
        require(bq in by_b and by_b[bq]["m_global_all16_lo"] > 0.41 and by_b[bq]["m_00p_lo"] / by_b[bq]["m_u1"] > 2.55, f"Stored (2x2) cert invalid at beta={bq}")
    # Cross-check live beta=1/2 against JSON
    r0 = live_tm["1/2"]; j0 = by_b["1/2"]
    require(abs(float(r0["m00p_lo"].lower()) - j0["m_00p_lo"]) < 1e-6 and abs(float(r0["m10_lo"].lower()) - j0["m_10_lo"]) < 1e-6, "Live beta=1/2 transfer-matrix mismatch with JSON")
    checks += 1
    print(
        "  [Gate 4 (2x2)xinf TM] PASS: 10/10 8-6j==msum (<1e-13) | Tx,Ty,Rxy (<1e-14) | "
        + " | ".join(summary)
        + f" | b=2:0++>={by_b['2']['m_00p_lo']:.4f}({by_b['2']['m_00p_lo'] / by_b['2']['m_u1']:.2f}xU1)/glob>={by_b['2']['m_global_all16_lo']:.4f}",
        flush=True,
    )
    return checks, {"live": live_tm, "json": by_b}


# =============================================================================
# GATE 5: CLEAN-ROOM ZERO-SHARED-CODE HAAR MC (SU(3) @ 0.7230 & S^3 @ 0.5325)
# =============================================================================
def run_gate_5_cleanroom_mc(n_samples: int = 200_000) -> int:
    rng = np.random.default_rng(20261127)

    def sample_su3(n):
        Z = (rng.standard_normal((n, 3, 3)) + 1j * rng.standard_normal((n, 3, 3))) / math.sqrt(2.0)
        Qm, Rm = np.linalg.qr(Z); d = np.diagonal(Rm, axis1=1, axis2=2)
        U = Qm * (d / np.abs(d))[:, None, :]
        det = (U[:, 0, 0] * (U[:, 1, 1] * U[:, 2, 2] - U[:, 1, 2] * U[:, 2, 1])
               - U[:, 0, 1] * (U[:, 1, 0] * U[:, 2, 2] - U[:, 1, 2] * U[:, 2, 0])
               + U[:, 0, 2] * (U[:, 1, 0] * U[:, 2, 1] - U[:, 1, 1] * U[:, 2, 0]))
        return U * (det ** (-1.0 / 3.0))[:, None, None]

    B8 = [np.diag([1j, -1j, 0.0]) / math.sqrt(2.0), np.diag([1j, 1j, -2j]) / math.sqrt(6.0)]
    for a in range(3):
        for b in range(a + 1, 3):
            M1 = np.zeros((3, 3), dtype=np.complex128); M1[a, b] = 1.0 / math.sqrt(2.0); M1[b, a] = -1.0 / math.sqrt(2.0)
            M2 = np.zeros((3, 3), dtype=np.complex128); M2[a, b] = 1j / math.sqrt(2.0); M2[b, a] = 1j / math.sqrt(2.0)
            B8.extend([M1, M2])

    beta_w = 0.7230; gam = beta_w / 3.0; shift_s = 18.0 * gam
    w_I = np.eye(3, dtype=np.complex128)
    cfgs = [
        ("all_I", [w_I] * 6),
        ("anti_1_5I", [np.diag([-1.0, -1.0, 1.0]).astype(np.complex128)] + [w_I] * 5),
        ("rot90_1_5I", [np.diag([1j, -1j, 1.0]).astype(np.complex128)] + [w_I] * 5),
        ("all_pi3", [np.exp(1j * math.pi / 3.0) * np.diag([1.0, 1.0, -1.0])] * 6),
    ]
    per_cfg = n_samples // len(cfgs)
    max_v = 0.0; max_hself = 0.0; max_hsame = 0.0; max_g = 0.0
    for _, Ws in cfgs:
        W0 = Ws[0]; M = gam * sum(Ws); XW = [X @ W0 for X in B8]
        U = sample_su3(per_cfg)
        w = np.exp(np.real(np.einsum("nij,ij->n", U, M.conj())) - shift_s)
        Z = float(w.sum()); E_M = np.einsum("n,nij->ij", w, U) / Z
        G_mat = np.array([np.real(np.einsum("nij,ij->n", U, XW[a].conj())) for a in range(8)])
        gm = (G_mat @ w) / Z; Cov = ((G_mat * w[None, :]) @ G_mat.T) / Z - np.outer(gm, gm)
        max_v = max(max_v, float(np.linalg.eigvalsh(Cov).max()))
        max_g = max(max_g, float(np.linalg.norm(gm)))
        Hs = np.zeros((8, 8)); Hc = np.zeros((8, 8))
        for a in range(8):
            for b in range(8):
                Hs[a, b] = -gam * float(np.real(np.trace(E_M @ (0.5 * (B8[a] @ B8[b] + B8[b] @ B8[a]) @ W0).conj().T))) - gam * gam * Cov[a, b]
                Hc[a, b] = -gam * float(np.real(np.trace(E_M @ (B8[a] @ W0 @ B8[b]).conj().T))) - gam * gam * Cov[a, b]
        max_hself = max(max_hself, max(0.0, -float(np.linalg.eigvalsh(Hs).min())))
        max_hsame = max(max_hsame, float(np.linalg.svd(Hc, compute_uv=False)[0]))

    require(
        max_v < 0.264351 and max_hself < 0.077033 and max_hsame < 0.085998 and max_g < 0.47287,
        f"Live SU(3) MC violated Arb bound: V={max_v} Hself={max_hself} Hsame={max_hsame} g={max_g}",
    )

    # Clean-room Haar-S^3 check at beta_W = 0.5325 (6-staple max aligned b = 6 * 0.5325)
    g4 = rng.standard_normal((n_samples, 4))
    q = g4 / np.linalg.norm(g4, axis=1, keepdims=True)
    w_s3 = np.exp(6.0 * 0.5325 * (q[:, 0] - 1.0))
    Z_s3 = float(w_s3.sum())
    mq0 = float((w_s3 * q[:, 0]).sum() / Z_s3)
    var_par = float((w_s3 * ((q[:, 0] - mq0) ** 2)).sum() / Z_s3)
    var_perp = float((w_s3 * (q[:, 1] ** 2)).sum() / Z_s3)
    require(var_par <= 0.252 and var_perp <= 0.252, f"Live S^3 MC violated sharp quarter variance cap: {var_par}, {var_perp}")

    print(
        f"  [Gate 5 Clean-Room MC] PASS (live N={n_samples:,}): "
        f"SU(3)@0.7230 V={max_v:.5f}<0.2644 Hself-={max_hself:.5f}<0.0770 Hsame={max_hsame:.5f}<0.0860 g={max_g:.5f}<0.4729 | "
        f"S^3@0.5325 Var_par={var_par:.5f}, Var_perp={var_perp:.5f}",
        flush=True,
    )
    return 2


# =============================================================================
# GATE 6: STRUCTURED COMPUTED <-> DATA <-> MANUSCRIPT <-> README PARITY
# =============================================================================
def _check_ub_str(disp: str, val_arb: arb, tol: float, label: str) -> None:
    require(val_arb.is_finite(), f"Non-finite Arb enclosure on {label}")
    d_val = float(disp)
    u_val = float(val_arb.upper())
    require(
        math.isfinite(u_val) and d_val >= u_val and (d_val - u_val) <= tol,
        f"Outward upper bound parity failed on {label}: displayed={disp}, arb_upper={u_val:.10f}",
    )


def _check_lb_str(disp: str, val_arb: arb, tol: float, label: str) -> None:
    require(val_arb.is_finite(), f"Non-finite Arb enclosure on {label}")
    d_val = float(disp)
    l_val = float(val_arb.lower())
    require(
        math.isfinite(l_val) and d_val <= l_val and (l_val - d_val) <= tol,
        f"Outward lower bound parity failed on {label}: displayed={disp}, arb_lower={l_val:.10f}",
    )


def verify_manuscript_and_readme_parity(su3_res: dict, su2_res: dict, cl_res: dict, tm_res: dict) -> None:
    ms = (ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
    rm = (ROOT / "README.md").read_text(encoding="utf-8")
    ms_lines = ms.splitlines()
    rm_lines = rm.splitlines()
    require(len(ms_lines) > 400, "MANUSCRIPT.md unexpectedly short")
    require(len(rm_lines) > 40, "README.md unexpectedly short")

    # 1. Exact title consistency and scope tokens
    ms_title = ms_lines[0]
    rm_title = rm_lines[0]
    require(ms_title == rm_title, f"Title mismatch between MANUSCRIPT.md and README.md -- MS={ms_title!r} RM={rm_title!r}")
    for tok in ("# ", "0.7230", "0.5325", "Minimum-Edge-Degree-2 Plaquette-Complex Counts", "c(15)", "c(20)", r"(2 \times 2) \times \infty"):
        require(tok in ms_title, f"Title missing required scope token {tok!r}: {ms_title}")

    # 2. Global mutation guards rejecting headline edits even if SHA256SUMS.txt is re-signed
    for doc_name, txt in (("MANUSCRIPT.md", ms), ("README.md", rm)):
        for m in re.finditer(r"0\.723\d", txt):
            require(m.group(0) in ("0.7230", "0.7236"), f"Mutated SU(3) headline 0.723x in {doc_name}: {m.group(0)}")
        for m in re.finditer(r"0\.532\d", txt):
            require(m.group(0) in ("0.5320", "0.5325"), f"Mutated SU(2) headline 0.532x in {doc_name}: {m.group(0)}")
        for m in re.finditer(r"\\beta_W\s*=\s*(0\.72[0-9]{2})", txt):
            require(m.group(1) in ("0.7200", "0.7210", "0.7220", "0.7230", "0.7240"), f"Unexpected SU(3) beta_W in {doc_name}: {m.group(1)}")

    def find_row(prefix: str, must_contain: str | None, expected_cols: int) -> list[str]:
        hits = [ln for ln in ms_lines if ln.startswith(prefix) and (must_contain is None or must_contain in ln)]
        require(len(hits) == 1, f"Expected exactly 1 MANUSCRIPT.md row for prefix={prefix!r} substr={must_contain!r}, found {len(hits)}")
        cells = [c.strip() for c in hits[0].strip("|").split("|")]
        require(len(cells) == expected_cols, f"Row {prefix!r} column count {len(cells)} != {expected_cols}")
        return cells

    def tick_val(cell: str, idx: int = 0) -> str:
        vals = re.findall(r"`([^`]+)`", cell)
        require(len(vals) > idx, f"Missing backtick token #{idx} in cell: {cell!r}")
        return vals[idx]

    # 3. Table 3.1 (4D SU(3)) outward-rounded parity against live 256-bit Arb
    r672 = find_row("| **`0.6720`** |", "S-P_1", 14)
    _check_ub_str(tick_val(r672[9]), su3_res["6720"]["gamma"], 2e-6, "Table 3.1 SU(3) 0.6720 G0")
    _check_ub_str(tick_val(r672[11]), su3_res["6720"]["s_full"], 2e-4, "Table 3.1 SU(3) 0.6720 s_full")
    _check_lb_str(tick_val(r672[12]), su3_res["6720"]["gi"], 2e-9, "Table 3.1 SU(3) 0.6720 GI")
    _check_lb_str(tick_val(r672[13]), su3_res["6720"]["unr"], 2e-9, "Table 3.1 SU(3) 0.6720 UNR_M")

    r711 = find_row("| **`0.7110`** |", "S-P_{150}", 14)
    _check_ub_str(tick_val(r711[9]), su3_res["7110"]["gamma"], 2e-6, "Table 3.1 SU(3) 0.7110 G0")
    _check_ub_str(tick_val(r711[11]), su3_res["7110"]["s_full"], 2e-4, "Table 3.1 SU(3) 0.7110 s_full")
    _check_lb_str(tick_val(r711[12]), su3_res["7110"]["gi"], 2e-8, "Table 3.1 SU(3) 0.7110 GI")
    _check_lb_str(tick_val(r711[13]), su3_res["7110"]["unr"], 2e-8, "Table 3.1 SU(3) 0.7110 UNR_M")

    r720 = find_row("| **`0.7200`** |", "S-P_{150}", 14)
    _check_ub_str(tick_val(r720[9]), su3_res["7200"]["gamma"], 2e-6, "Table 3.1 SU(3) 0.7200 G_PF")
    _check_ub_str(tick_val(r720[10]), su3_res["7200"]["sc"], 2e-6, "Table 3.1 SU(3) 0.7200 SC_Lip")
    _check_ub_str(tick_val(r720[11]), su3_res["7200"]["s_full"], 2e-4, "Table 3.1 SU(3) 0.7200 s_full")
    _check_lb_str(tick_val(r720[12]), su3_res["7200"]["gi"], 2e-8, "Table 3.1 SU(3) 0.7200 GI")
    _check_lb_str(tick_val(r720[13]), su3_res["7200"]["unr"], 2e-8, "Table 3.1 SU(3) 0.7200 UNR_M")

    for tag, key in (("S-P_{100}", "7230_100"), ("S-P_{150}", "7230_150")):
        r723 = find_row("| **`0.7230`** |", tag, 14)
        _check_ub_str(tick_val(r723[9]), su3_res[key]["gamma"], 2e-6, f"Table 3.1 SU(3) 0.7230 {tag} G_PF")
        _check_ub_str(tick_val(r723[11]), su3_res[key]["s_full"], 2e-4, f"Table 3.1 SU(3) 0.7230 {tag} s_full")
        _check_lb_str(tick_val(r723[12]), su3_res[key]["gi"], 2e-9, f"Table 3.1 SU(3) 0.7230 {tag} GI")
        _check_lb_str(tick_val(r723[13]), su3_res[key]["unr"], 2e-9, f"Table 3.1 SU(3) 0.7230 {tag} UNR_M")

    r724 = find_row("| `0.7240` |", "FAIL", 14)
    _check_ub_str(tick_val(r724[9]), su3_res["7240_fail"], 2e-6, "Table 3.1 SU(3) 0.7240 FAIL")

    # 4. Table 3.2 (4D SU(2)) outward-rounded parity against live 256-bit Arb
    r5085 = find_row("| `0.5085` |", "SE-P_{150}", 9)
    _check_ub_str(tick_val(r5085[3], 1), su2_res["5085"]["gamma"], 2e-6, "Table 3.2 SU(2) 0.5085 G_PF")
    _check_ub_str(tick_val(r5085[6]), su2_res["5085"]["s_full"], 2e-4, "Table 3.2 SU(2) 0.5085 s_full")
    _check_lb_str(tick_val(r5085[7], 1), su2_res["5085"]["gi"], 2e-5, "Table 3.2 SU(2) 0.5085 GI")
    _check_lb_str(tick_val(r5085[8], 1), su2_res["5085"]["unr"], 2e-7, "Table 3.2 SU(2) 0.5085 UNR_M")

    r5305 = find_row("| **`0.5305`** |", "SE-P_{150}", 9)
    _check_ub_str(tick_val(r5305[3], 1), su2_res["5305"]["gamma"], 2e-6, "Table 3.2 SU(2) 0.5305 G_PF")
    _check_ub_str(tick_val(r5305[5], 1), su2_res["5305"]["sc"], 2e-6, "Table 3.2 SU(2) 0.5305 SC_Lip")
    _check_ub_str(tick_val(r5305[6]), su2_res["5305"]["s_full"], 2e-4, "Table 3.2 SU(2) 0.5305 s_full")
    _check_lb_str(tick_val(r5305[7], 1), su2_res["5305"]["gi"], 2e-6, "Table 3.2 SU(2) 0.5305 GI")
    _check_lb_str(tick_val(r5305[8], 1), su2_res["5305"]["unr"], 2e-8, "Table 3.2 SU(2) 0.5305 UNR_M")

    r5325 = find_row("| **`0.5325`** |", "SE-P_{150}", 9)
    _check_ub_str(tick_val(r5325[3], 0), su2_res["5325_100"]["gamma"], 2e-6, "Table 3.2 SU(2) 0.5325 SE-P_100 G_PF")
    _check_ub_str(tick_val(r5325[3], 1), su2_res["5325_150"]["gamma"], 2e-6, "Table 3.2 SU(2) 0.5325 SE-P_150 G_PF")
    _check_ub_str(tick_val(r5325[6]), su2_res["5325_150"]["s_full"], 2e-4, "Table 3.2 SU(2) 0.5325 s_full")
    _check_lb_str(tick_val(r5325[7], 1), su2_res["5325_150"]["gi"], 2e-7, "Table 3.2 SU(2) 0.5325 GI")
    _check_lb_str(tick_val(r5325[8], 1), su2_res["5325_150"]["unr"], 2e-9, "Table 3.2 SU(2) 0.5325 UNR_M")

    r5330 = find_row("| `0.5330` |", "FAIL", 9)
    _check_ub_str(tick_val(r5330[3], 1), su2_res["5330_fail"], 2e-6, "Table 3.2 SU(2) 0.5330 FAIL")

    # 5. Table 4.1 (c(15)..c(20)) exact integer counts
    for np_s, cnt_s in (("15", "2,520"), ("16", "12,552"), ("17", "12,580"), ("18", "63,216"), ("19", "88,426"), ("20", "456,960")):
        row_c = find_row(f"| **`{np_s}`** |", None, 7)
        require(tick_val(row_c[1]) == cnt_s, f"Table 4.1 c({np_s}) mismatch: {row_c[1]} != {cnt_s}")

    # 6. Table 4.2 (c(20) FP & KP witnesses) outward-rounded parity against live 256-bit Arb
    for grp, exp_pair in (("U(1)", "0.1717 / 0.1716"), ("SU(2)", "0.2477 / 0.2475"), ("SU(3)", "0.4833 / 0.4829"), ("SU(4)", "0.7292 / 0.7288")):
        row_fp = find_row(f"| **`{grp}`** |", exp_pair, 9)
        live_g = cl_res["c20"][grp]
        _check_ub_str(tick_val(row_fp[5]), live_g["km"], 2e-6, f"Table 4.2 {grp} c(20) max Kraft")
        _check_ub_str(tick_val(row_fp[6]), live_g["r_fp"], 2e-6, f"Table 4.2 {grp} c(20) R_FP/rhs")
        _check_lb_str(tick_val(row_fp[7]), live_g["r_kp"], 2e-6, f"Table 4.2 {grp} c(20) KP@FP_wit R_KP/rhs")
        _check_ub_str(tick_val(row_fp[8]), live_g["kp_r"], 2e-6, f"Table 4.2 {grp} c(20) KP@beta_kp R_KP/rhs")

    # 7. Table 5.1 ((2x2) x infty) parity against live beta=1/2 + JSON
    for bq in ("1/2", "1", "3/2", "2"):
        row_tm = find_row(f"| **`{bq}`** |", None, 10)
        m00_nums = re.findall(r"[0-9]+\.[0-9]+", tick_val(row_tm[4]))
        m10_nums = re.findall(r"[0-9]+\.[0-9]+", tick_val(row_tm[7]))
        glob_num = re.search(r"([0-9]+\.[0-9]+)", tick_val(row_tm[9])).group(1)
        require(len(m00_nums) == 2 and len(m10_nums) == 2, f"Table 5.1 malformed brackets at beta={bq}")
        if bq in tm_res["live"]:
            lv = tm_res["live"][bq]
            _check_lb_str(m00_nums[0], lv["m00p_lo"], 2e-4, f"Table 5.1 beta={bq} m00p_lo")
            _check_ub_str(m00_nums[1], lv["m00p_hi"], 2e-4, f"Table 5.1 beta={bq} m00p_hi")
            _check_lb_str(m10_nums[0], lv["m10_lo"], 2e-4, f"Table 5.1 beta={bq} m10_lo")
            _check_ub_str(m10_nums[1], lv["m10_hi"], 2e-4, f"Table 5.1 beta={bq} m10_hi")
            _check_lb_str(glob_num, lv["m_glob_lo"], 2e-4, f"Table 5.1 beta={bq} m_glob_lo")
        else:
            jv = tm_res["json"][bq]
            require(float(m00_nums[0]) <= jv["m_00p_lo"] <= float(m00_nums[0]) + 2e-4, f"Table 5.1 JSON parity m00p_lo at beta={bq}")
            require(float(m00_nums[1]) >= jv["m_00p_hi"] >= float(m00_nums[1]) - 2e-4, f"Table 5.1 JSON parity m00p_hi at beta={bq}")
            require(float(m10_nums[0]) <= jv["m_10_lo"] <= float(m10_nums[0]) + 2e-4, f"Table 5.1 JSON parity m10_lo at beta={bq}")
            require(float(glob_num) <= jv["m_global_all16_lo"] <= float(glob_num) + 2e-4, f"Table 5.1 JSON parity glob_lo at beta={bq}")

    print("  [Gate 6 Parity] PASS: Title, global mutation guards, and Tables 3.1/3.2/4.1/4.2/5.1 outward-rounded parity verified", flush=True)


# =============================================================================
# GATE 7: 16 ISOLATED `python -B -O -I` PLANTED PYTHON NEGATIVE CONTROLS
# =============================================================================
PLANT_EXPECTED_SUBSTR = {i: f"PLANT {i} REJECTED" for i in range(1, 17)}


def _run_one_plant(args_pair: tuple[str, int]) -> None:
    script_path, pid = args_pair
    cmd = [sys.executable, "-B", "-O", "-I", script_path, "--plant", str(pid)]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    require(
        proc.returncode == 1,
        f"Planted control #{pid} exited with {proc.returncode} (expected 1)! stdout={proc.stdout} stderr={proc.stderr}",
    )
    require(
        PLANT_EXPECTED_SUBSTR[pid] in proc.stderr,
        f"Planted control #{pid} failed with unexpected stderr: {proc.stderr}",
    )


def run_gate_7_planted() -> int:
    script_path = os.path.abspath(__file__)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(_run_one_plant, [(script_path, pid) for pid in range(1, 17)]))
    print("  [Gate 7 Planted Python] PASS: 16/16 isolated `python -B -O -I` planted controls rejected at exact labeled checks (exit = 1)", flush=True)
    return 16


# =============================================================================
# GATE 8: PINNED LEAN 4.34.1 COMPILE, trustLevel=0 REPLAY (30/30), 9 PLANTED FAILS
# =============================================================================
LEAN_SEMVER_RX = re.compile(r"\bversion\s+([^\s,)]+)")


def parse_lean_semver(ver_line: str) -> str | None:
    m = LEAN_SEMVER_RX.search(ver_line)
    return m.group(1) if m else None


def locate_lean_4341(explicit: str | None) -> tuple[str, str]:
    require(parse_lean_semver("Lean (version 4.34.1, x86_64)") == EXPECTED_LEAN_VERSION, "Semver parser self-check failed")
    require(parse_lean_semver("Lean (version 4.34.10, x86_64)") != EXPECTED_LEAN_VERSION, "Semver parser accepted 4.34.10")
    require(parse_lean_semver("Lean (version 4.34.1-rc1, x86_64)") != EXPECTED_LEAN_VERSION, "Semver parser accepted 4.34.1-rc1")
    if explicit:
        cand = Path(explicit)
        require(cand.is_file(), f"Explicit --lean binary does not exist: {explicit}")
        proc = subprocess.run([str(cand), "--version"], capture_output=True, text=True, check=False)
        ver = (proc.stdout + proc.stderr).strip().splitlines()[0] if (proc.stdout + proc.stderr).strip() else ""
        parsed = parse_lean_semver(ver)
        require(proc.returncode == 0 and parsed == EXPECTED_LEAN_VERSION, f"Explicit --lean binary is not Lean {EXPECTED_LEAN_VERSION} (parsed={parsed!r}): {ver}")
        return str(cand), ver
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean:
        cand = Path(env_lean)
        require(cand.is_file(), f"Explicit LEAN_BIN binary does not exist: {env_lean}")
        proc = subprocess.run([str(cand), "--version"], capture_output=True, text=True, check=False)
        ver = (proc.stdout + proc.stderr).strip().splitlines()[0] if (proc.stdout + proc.stderr).strip() else ""
        parsed = parse_lean_semver(ver)
        require(proc.returncode == 0 and parsed == EXPECTED_LEAN_VERSION, f"Explicit LEAN_BIN binary is not Lean {EXPECTED_LEAN_VERSION} (parsed={parsed!r}): {ver}")
        return str(cand), ver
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
        cstr = str(cand)
        if cstr in seen or not cand.is_file():
            continue
        seen.add(cstr)
        proc = subprocess.run([cstr, "--version"], capture_output=True, text=True, check=False)
        ver = (proc.stdout + proc.stderr).strip().splitlines()[0] if (proc.stdout + proc.stderr).strip() else ""
        if proc.returncode == 0 and parse_lean_semver(ver) == EXPECTED_LEAN_VERSION:
            return cstr, ver
    raise VerificationError(f"Pinned Lean {EXPECTED_LEAN_VERSION} executable not found (pass --lean or set LEAN_BIN)")


def run_gate_8_lean(explicit_lean: str | None) -> int:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_path = Path(lean_bin).resolve()
    lean_sha256 = hashlib.sha256(lean_path.read_bytes()).hexdigest().lower()
    with tempfile.TemporaryDirectory(prefix="gcy_p67_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (f"{LEAN_MODULE}.lean", f"{LEAN_MODULE}_planted_fail.lean", "CheckReplay.lean"):
            shutil.copyfile(LEAN_DIR / name, tmp / name)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        lean_dir_str = str(lean_path.parent)
        env["PATH"] = lean_dir_str + (os.pathsep + env["PATH"] if env.get("PATH") else "")

        comp = subprocess.run(
            [lean_bin, "-R", str(tmp), "-DwarningAsError=true", "-o", str(tmp / f"{LEAN_MODULE}.olean"), str(tmp / f"{LEAN_MODULE}.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
        require((comp.stdout + comp.stderr).strip() == "", f"Lean warnings emitted: {comp.stdout}\n{comp.stderr}")

        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), LEAN_MODULE, *LEAN_TARGETS],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Disallowed Classical.choice: {rep.stdout}")
        decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")
        for dl in decl_lines:
            _, decl_nm, ax_str = dl.split(" ", 2)
            exp_ax = "axioms=[propext]" if decl_nm in EXPECTED_LEAN_PROPEXT_ONLY else "axioms=[Quot.sound, propext]"
            require(ax_str == exp_ax, f"Exact axiom set mismatch on {decl_nm}: got {ax_str}, expected {exp_ax}")

        local_def_lines = sorted(
            ln.strip() for ln in rep.stdout.splitlines()
            if ln.strip().startswith(("LOCAL_DEF ", "LOCAL_IND ", "LOCAL_CTOR ", "LOCAL_REC "))
        )
        require(
            len(local_def_lines) == EXPECTED_LEAN_LOCAL_DEF_COUNT,
            f"Pinned local Lean helper count mismatch: got {len(local_def_lines)}, expected {EXPECTED_LEAN_LOCAL_DEF_COUNT}",
        )
        helper_sha = hashlib.sha256(("\n".join(local_def_lines) + "\n").encode("utf-8")).hexdigest()
        require(
            helper_sha == PINNED_LEAN_HELPER_DEF_SHA256,
            f"Pinned local Lean helper definitions SHA-256 mismatch: got {helper_sha}, expected {PINNED_LEAN_HELPER_DEF_SHA256}",
        )

        seen_types: dict[str, str] = {}
        for ln in rep.stdout.splitlines():
            s = ln.strip()
            if s.startswith("DECL_TYPE "):
                _, nm, sig = s.split(" ", 2)
                seen_types[nm] = hashlib.sha256(sig.encode("utf-8")).hexdigest()
        require(set(seen_types.keys()) == set(EXPECTED_LEAN_TYPE_SHA256.keys()), f"DECL_TYPE coverage mismatch: {len(seen_types)}/{len(EXPECTED_LEAN_TYPE_SHA256)}")
        for nm, exp_h in EXPECTED_LEAN_TYPE_SHA256.items():
            require(seen_types[nm] == exp_h, f"Pinned Lean statement type mismatch on {nm}: got {seen_types[nm]}, expected {exp_h}")

        replay_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK: {rep.stdout}")
        rl = replay_lines[0]
        require(
            f"module={LEAN_MODULE}" in rl and "constants=362" in rl and f"targets={len(LEAN_TARGETS)}" in rl
            and "classicalChoice=0" in rl and "classicalChoiceAll=0" in rl and "trustLevel=0" in rl,
            f"Unexpected replay summary: {rl}",
        )

        plant = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / f"{LEAN_MODULE}_planted_fail.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(plant.returncode != 0, "Planted Lean controls unexpectedly compiled with exit 0")
        p_out = plant.stdout + "\n" + plant.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(refuted == 9, f"Expected 9/9 planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        print(
            f"  [Gate 8 Lean 4.34.1] PASS: {ver_str} | binary={lean_path} sha256={lean_sha256} | {rl} | "
            f"30/30 pinned Expr + 62/62 pinned local defs | 9/9 planted controls refuted (exit={plant.returncode})",
            flush=True,
        )
    return 3


def main() -> int:
    ap = argparse.ArgumentParser(description="Standalone zero-assert offline verifier for gcy-p67-ym-su3-07230-v1.")
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..16")
    ap.add_argument("--only-lean", action="store_true", help="Run Gate 0 integrity + Gate 8 pinned Lean 4.34.1 replay only")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation/replay stage")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning 16 planted Python subprocesses")
    ap.add_argument("--recompute-boxes", action="store_true", help="Also re-derive raw upstream 4D TM4 boxes, all SU(2) couplings, and all 4 (2x2) transfer-matrix couplings from scratch")
    ap.add_argument("--run-rust-c20", action="store_true", help="Compile src/dfs_c20.rs via rustc -O in a temp dir and replay 3-way c(6..17) + sym-b2 c(18..20) live")
    ap.add_argument("--mc-samples", type=int, default=200_000, help="Number of clean-room Haar MC samples per test (default: 200000; 2500000 for raw baseline)")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fails closed if invalid)")
    args = ap.parse_args()

    t0 = time.time()
    try:
        if args.plant != 0:
            p = args.plant
            if p in (1, 2, 3, 4, 5):
                run_gate_1_su3(plant=p)
            elif p in (6, 7, 8, 9, 10):
                run_gate_2_su2(plant=p)
            elif p in (11, 12, 13):
                run_gate_3_cluster(plant=p)
            elif p in (14, 15, 16):
                run_gate_4_transfer_matrix(plant=p)
            else:
                raise VerificationError(f"Unknown plant id: {p}")
            sys.stderr.write(f"ERROR: Planted control {p} unexpectedly succeeded!\n")
            return 2

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p67-ym-su3-07230-v1 ({mode})", flush=True)
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256()
        check_lean_static_hygiene()
        print(f"  [Gate 0 Integrity] PASS: AST_ASSERTS=0 | exact 13 bundle files | SHA256_OK ({n_sealed}/{n_sealed} sealed) | Lean static 30/30 OK ({time.time() - t0:.2f}s)", flush=True)

        if args.only_lean:
            run_gate_8_lean(args.lean)
            print(f"LEAN_STAGE_PASSED (elapsed={time.time() - t0:.2f}s optimize_flag={int(not __debug__)})", flush=True)
            return 0

        if not args.skip_lean:
            locate_lean_4341(args.lean)

        total = 3
        c1, su3_res = run_gate_1_su3(plant=0, full_arb=args.recompute_boxes); total += c1
        c2, su2_res = run_gate_2_su2(plant=0, full_arb=args.recompute_boxes); total += c2
        c3, cl_res = run_gate_3_cluster(plant=0, full_c20=args.run_rust_c20); total += c3
        c4, tm_res = run_gate_4_transfer_matrix(plant=0, full_arb=args.recompute_boxes); total += c4
        total += run_gate_5_cleanroom_mc(n_samples=args.mc_samples)
        verify_manuscript_and_readme_parity(su3_res, su2_res, cl_res, tm_res); total += 1

        if not args.skip_planted:
            total += run_gate_7_planted()

        if args.skip_lean:
            print(f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; checks={total} elapsed={time.time() - t0:.2f}s optimize_flag={int(not __debug__)})", flush=True)
            return 0

        total += run_gate_8_lean(args.lean)
        print(f"ALL_BUNDLE_CHECKS_PASSED (checks={total} elapsed={time.time() - t0:.2f}s optimize_flag={int(not __debug__)})", flush=True)
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
