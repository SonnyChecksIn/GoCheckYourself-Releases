#!/usr/bin/env python3
"""
Standalone Offline Verifier for `gcy-p66-ym-su3-06800-strong-end-v1`
====================================================================
Self-contained, zero-`assert` offline verification suite (safe under both
`python -I` and `python -O -I`):

  1. AST zero-`assert` check, exact 8-file disk manifest check (0 extra / 0 junk),
     and bit-exact SHA-256 verification of all 7 sealed payload files in SHA256SUMS.txt.
  2. 4D SU(3): Precompiled 220-monomial Schur degree-1 Taylor Model (TM4) + 16-corner
     convexity + 256-bit Arb Cholesky SPD simplex certification at beta_W = 0.6360
     (S-P_1 exact 6x6 fmpq_mat) and beta_W = 0.6800 (S-P_30, S-P_50 pure (H2),
     SC_Lip(1/1000, 1/1000, log 4), exact full-block norm 8 c_S + 24 c_D < 1,
     global L^2_GI and full unrestricted L^2 Langevin spectral gaps).
  3. 4D SU(2): Sharp bare multi-link DS per-incidence ceilings (1/4, 4/15, 1/3, 4/9 < 1/2)
     and tightened parity-code decimation through SE-P_100 @ 0.5073 pure / 0.5068 SC_Lip
     plus exact fmpq_mat V_{1,3} @ 0.4682 and V_2 @ 0.4706 with explicit pooled-vs-full
     Langevin spectral-gap scoping.
  4. 4D Closed-2-Surface Cluster Expansion: Exhaustive prune-free rooted 4D DFS
     (c(6..12) live by default; full c(13)=0, c(14)=1316 [1092 d2 + 224 d3 (2,4,8)]
     live with --full-dfs14) + 256-bit Arb Bars-Green Toeplitz norms + exact Z_N Kraft
     inequalities + strict FP > KP across U(1), SU(2), SU(3), and SU(4).
  5. Periodic L=6 4-torus axial-gauge neighbor audit (14 / 16 / 18) and non-discriminating
     strong-coupling U(1) consistency check (all 9 bounds <= 0.3798 < 0.45 << 1.01).
  6. Structured Computed <-> Lean <-> MANUSCRIPT.md headline-value & table parity check
     (rejecting any headline or table drift, including `0.6800 -> 0.6801` + re-sign).
  7. 10/10 isolated `python -O -I` planted negative controls rejected with exit = 1.
  8. Pinned Lean 4.34.1 compilation (-DwarningAsError=true), trustLevel=0 CheckReplay.lean
     (18 constants, 12/12 targets, 0 Classical.choice, 0 Quot.sound), and 4/4 planted
     Lean negative controls genuinely refuted (pass --skip-lean to skip stage 8).

Author: Sonny
"""
from __future__ import annotations

import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
import hashlib
import heapq
import itertools
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import numpy as np
from scipy.optimize import linprog
from flint import arb, arb_mat, ctx, fmpq, fmpq_mat

ctx.prec = 256

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
EXPECTED_LEAN_VERSION = "4.34.1"

EXPECTED_SEALED_FILES = {
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "lean/CheckReplay.lean",
    "lean/YMStrongEndCertified.lean",
    "lean/YMStrongEndCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
}
EXPECTED_BUNDLE_FILES = EXPECTED_SEALED_FILES | {"SHA256SUMS.txt"}

LEAN_TARGETS_EMPTY_AXIOMS = {
    "YMStrongEndCertified.su2_centered_oscillation_strictly_tighter",
    "YMStrongEndCertified.su3_SP1_6x6_rational_contraction_cert_06360",
    "YMStrongEndCertified.su3_SP50_06800_full_block_norm_and_curvature_cert",
    "YMStrongEndCertified.su2_V13_6x6_rational_contraction_cert_04682",
    "YMStrongEndCertified.su2_V2_8x8_rational_contraction_cert_04706",
    "YMStrongEndCertified.attack2_surface_multiplicities_axial_and_u1_consistency_cert",
}

LEAN_TARGETS = [
    "YMStrongEndCertified.su3_cauchy_cubic_root_bound_general",
    "YMStrongEndCertified.su3_root_block_quadratic_form_bound",
    "YMStrongEndCertified.su3_2step_sd_exact_elimination",
    "YMStrongEndCertified.two_scale_variance_discriminant_identity",
    "YMStrongEndCertified.su2_centered_oscillation_strictly_tighter",
    "YMStrongEndCertified.su2_bare_ds_incidence_ceiling_lt_half",
    "YMStrongEndCertified.attack2_fp_gt_kp_cubic_taylor_gap",
    "YMStrongEndCertified.su3_SP1_6x6_rational_contraction_cert_06360",
    "YMStrongEndCertified.su3_SP50_06800_full_block_norm_and_curvature_cert",
    "YMStrongEndCertified.su2_V13_6x6_rational_contraction_cert_04682",
    "YMStrongEndCertified.su2_V2_8x8_rational_contraction_cert_04706",
    "YMStrongEndCertified.attack2_surface_multiplicities_axial_and_u1_consistency_cert",
]


class VerificationError(RuntimeError):
    """Explicit runtime verification failure (never disabled under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def check_zero_asserts() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    n_assert = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
    require(n_assert == 0, f"Forbidden assert statement count in verify_bundle.py: {n_assert}")


def check_manifest_and_sha256() -> int:
    disk_files = {
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*")
        if p.is_file()
    }
    unexpected = sorted(disk_files - EXPECTED_BUNDLE_FILES)
    missing = sorted(EXPECTED_BUNDLE_FILES - disk_files)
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


# =============================================================================
# SHARED HELPERS & EXACT 4D TORUS GEOMETRY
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


def In_arb(n: int, x: arb, terms: int = 70) -> arb:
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


# =============================================================================
# SECTION 1: ATTACK 1A — 4D SU(3) EXACT 18D DIRECT-VARIANCE TM4 + S-P_k + SC_LIP + GAP
# =============================================================================
def build_schur_Aq_polys(Lmax: int = 11, Qmax: int = 6):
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
    return Aq_polys


def build_precompiled_schur_tables(Lmax: int = 11, Qmax: int = 6):
    Aq_polys = build_schur_Aq_polys(Lmax=Lmax, Qmax=Qmax)
    mon_set = set()
    tables = []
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
    compiled = []
    for forms in tables:
        c_forms = []
        for f in forms:
            items = [(mon_idx[m], c, arb(abs(c).upper())) for m, c in f.items() if not bool(c == 0)]
            c_forms.append(items)
        compiled.append(c_forms)
    return mon_list, compiled


def compute_cauchy_tail_bounds(xmax_arb: arb, Lmax: int, Qmax: int, force_bad_rho: bool = False):
    Umax = xmax_arb * xmax_arb / 4
    r_e = arb(1) / 8
    r_w = arb(1) / 8
    R1 = 3 * Umax + r_e
    R2 = 3 * Umax * Umax + r_e
    R3 = (Umax ** 3) + r_e
    Rw = (xmax_arb ** 3) / 8 + r_w

    if force_bad_rho:
        rho = arb(1)
        require(bool(R1 / rho + R2 / (rho * rho) + R3 / (rho ** 3) < arb(1)),
                "PLANT 2 REJECTED: Cauchy root radius rho=1 violates R1/rho + R2/rho^2 + R3/rho^3 < 1")

    rho_num = 100
    while True:
        rho = arb(fmpq(rho_num, 100))
        if bool(R1 / rho + R2 / (rho * rho) + R3 / (rho ** 3) < arb(1)):
            break
        rho_num += 5
    Rw_u = arb(Rw.upper())
    exp_rho = rho.exp()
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

    B_l1 = arb(0)
    for l1 in range(2, 35):
        B_l1 += (arb(l1) ** 6) * (rho ** (l1 - 3)) / (arb(math.factorial(l1)) ** 2)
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
        "rho": float(rho.mid()),
        "M_tail": M_tail,
        "err_Z": M_tail,
        "err_Ze": M_tail / r_e,
        "err_Zee": 2 * M_tail / (r_e * r_e),
        "err_Zw": M_tail / r_w,
        "err_Zww": 2 * M_tail / (r_w * r_w),
        "err_Zwe": M_tail / (r_w * r_e),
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
        self.v = arb(v.mid())
        self.g0 = arb(g0.mid()); self.g1 = arb(g1.mid()); self.g2 = arb(g2.mid()); self.g3 = arb(g3.mid())
        self.r = arb((r + rad_leak).upper())

    @staticmethod
    def const(c: arb, r: arb = None):
        z = arb(0)
        return TM4(c, z, z, z, z, z if r is None else r)

    @staticmethod
    def var(idx: int, mid: arb, half_w: arb):
        gs = [arb(0), arb(0), arb(0), arb(0)]
        gs[idx] = half_w
        return TM4(mid, gs[0], gs[1], gs[2], gs[3], arb(0))

    def lin_abs_sum(self) -> arb:
        return abs(self.g0) + abs(self.g1) + abs(self.g2) + abs(self.g3)

    def add(self, o):
        return TM4(self.v + o.v, self.g0 + o.g0, self.g1 + o.g1, self.g2 + o.g2, self.g3 + o.g3, self.r + o.r)

    def sub(self, o):
        return TM4(self.v - o.v, self.g0 - o.g0, self.g1 - o.g1, self.g2 - o.g2, self.g3 - o.g3, self.r + o.r)

    def scale(self, c: arb):
        ca = arb_abs_ub(c)
        return TM4(self.v * c, self.g0 * c, self.g1 * c, self.g2 * c, self.g3 * c, self.r * ca)

    def mul(self, o):
        l1 = self.lin_abs_sum(); l2 = o.lin_abs_sum()
        rem = abs(self.v) * o.r + abs(o.v) * self.r + (l1 + self.r) * (l2 + o.r)
        return TM4(self.v * o.v,
                   self.v * o.g0 + o.v * self.g0,
                   self.v * o.g1 + o.v * self.g1,
                   self.v * o.g2 + o.v * self.g2,
                   self.v * o.g3 + o.v * self.g3,
                   rem)

    def sqr(self):
        l1 = self.lin_abs_sum()
        rem = 2 * abs(self.v) * self.r + (l1 + self.r) * (l1 + self.r)
        v2 = 2 * self.v
        return TM4(self.v * self.v, v2 * self.g0, v2 * self.g1, v2 * self.g2, v2 * self.g3, rem)

    def inv(self):
        D = arb((self.lin_abs_sum() + self.r).upper())
        lo = self.v - D
        require(bool(lo > 0), f"TM4.inv domain <= 0: v={self.v}, D={D}")
        iv = arb(1) / self.v
        iv2 = iv * iv
        rem = self.r * iv2 + (D * D) * iv2 / lo
        neg_iv2 = -iv2
        return TM4(iv, neg_iv2 * self.g0, neg_iv2 * self.g1, neg_iv2 * self.g2, neg_iv2 * self.g3, rem)

    def cos(self):
        D = arb((self.lin_abs_sum() + self.r).upper())
        cv = self.v.cos(); sv = self.v.sin()
        rem = abs(sv) * self.r + (D * D) / 2
        msv = -sv
        return TM4(cv, msv * self.g0, msv * self.g1, msv * self.g2, msv * self.g3, rem)

    def sin(self):
        D = arb((self.lin_abs_sum() + self.r).upper())
        cv = self.v.cos(); sv = self.v.sin()
        rem = abs(cv) * self.r + (D * D) / 2
        return TM4(sv, cv * self.g0, cv * self.g1, cv * self.g2, cv * self.g3, rem)

    def eval_corner(self, s):
        return self.v + s[0] * self.g0 + s[1] * self.g1 + s[2] * self.g2 + s[3] * self.g3


TM4_ZERO = TM4.const(arb(0))
TM4_ONE = TM4.const(arb(1))


def tm_cmul(ar: TM4, ai: TM4, br: TM4, bi: TM4):
    return ar.mul(br).sub(ai.mul(bi)), ar.mul(bi).add(ai.mul(br))


def eval_linear_tm4(mon_tms, items):
    v = arb(0); g0 = arb(0); g1 = arb(0); g2 = arb(0); g3 = arb(0); r = arb(0)
    for idx, c, ca in items:
        m = mon_tms[idx]
        v += c * m.v; g0 += c * m.g0; g1 += c * m.g1; g2 += c * m.g2; g3 += c * m.g3
        r += ca * m.r
    return TM4(v, g0, g1, g2, g3, r)


def eval_box_tm4(mon_list, compiled, tails, x1_lo, x1_hi, x2_lo, x2_hi, x3_lo, x3_hi, p_lo, p_hi, gam: arb):
    xs = [
        TM4.var(0, (x1_lo + x1_hi) / 2, (x1_hi - x1_lo) / 2),
        TM4.var(1, (x2_lo + x2_hi) / 2, (x2_hi - x2_lo) / 2),
        TM4.var(2, (x3_lo + x3_hi) / 2, (x3_hi - x3_lo) / 2),
    ]
    phi = TM4.var(3, (p_lo + p_hi) / 2, (p_hi - p_lo) / 2)
    us = [x.sqr().scale(arb(1) / 4) for x in xs]
    e1 = us[0].add(us[1]).add(us[2])
    e2 = us[0].mul(us[1]).add(us[0].mul(us[2])).add(us[1].mul(us[2]))
    e3 = us[0].mul(us[1]).mul(us[2])
    w_abs = xs[0].mul(xs[1]).mul(xs[2]).scale(arb(1) / 8)
    cphi = phi.cos(); sphi = phi.sin()
    mr = [x.mul(cphi) for x in xs]; mi = [x.mul(sphi) for x in xs]

    max_i1 = max(m[0] for m in mon_list)
    max_i2 = max(m[1] for m in mon_list)
    max_i3 = max(m[2] for m in mon_list)
    p1 = [TM4_ONE]; p2 = [TM4_ONE]; p3 = [TM4_ONE]
    for _ in range(max_i1):
        p1.append(p1[-1].mul(e1))
    for _ in range(max_i2):
        p2.append(p2[-1].mul(e2))
    for _ in range(max_i3):
        p3.append(p3[-1].mul(e3))
    p23 = {}
    mon_tms = []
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
            wq_c = wp[q].mul(phi.scale(arb(3 * q)).cos()).scale(arb(2))
            Z = Z.add(wq_c.mul(v))
            for i in range(3):
                Ze[i] = Ze[i].add(wq_c.mul(dv[i]))
            for i in range(6):
                Zee[i] = Zee[i].add(wq_c.mul(ddv[i]))
            p1a = phi.scale(arb(3 * (q - 1)))
            wm1 = wp[q - 1].scale(arb(q))
            c1t = wm1.mul(p1a.cos()); s1t = wm1.mul(p1a.sin())
            Zw_re = Zw_re.add(c1t.mul(v)); Zw_im = Zw_im.add(s1t.mul(v))
            for i in range(3):
                Zwe_re[i] = Zwe_re[i].add(c1t.mul(dv[i]))
                Zwe_im[i] = Zwe_im[i].add(s1t.mul(dv[i]))
            if q >= 2:
                p2a = phi.scale(arb(3 * (q - 2)))
                wm2 = wp[q - 2].scale(arb(q * (q - 1)))
                Zww_re = Zww_re.add(wm2.mul(p2a.cos()).mul(v))
                Zww_im = Zww_im.add(wm2.mul(p2a.sin()).mul(v))

    invZ = Z.inv()
    invZ2 = invZ.scale(arb(2)); invZ4 = invZ.scale(arb(4))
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

    w_r = w_abs.mul(phi.scale(arb(3)).cos()); w_i = w_abs.mul(phi.scale(arb(3)).sin())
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
                mkc_r, mkc_i = mr[k], mi[k].scale(arb(-1))
                mlc_r, mlc_i = mr[l], mi[l].scale(arb(-1))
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
                mkc2_r, mkc2_i = tm_cmul(mkc_r, mkc_i, mkc_r, mkc_i)
                mrc_r, mrc_i = mr[r], mi[r].scale(arb(-1))
                pk2r_r, pk2r_i = tm_cmul(mkc2_r, mkc2_i, mrc_r, mrc_i)
                q2_r, q2_i = tm_cmul(pk2r_r, pk2r_i, gk_Zw_re[k], gk_Zw_im[k].scale(arb(-1)))
                ml2_r, ml2_i = tm_cmul(mr[l], mi[l], mr[l], mi[l])
                pl2r_r, pl2r_i = tm_cmul(ml2_r, ml2_i, mr[r], mi[r])
                q3_r, q3_i = tm_cmul(pl2r_r, pl2r_i, gk_Zw_re[l], gk_Zw_im[l])
                Zmmb_r = q1_r.mul(S_kl).scale(arb(1) / 16).add(q2_r.scale(arb(1) / 32)).add(q3_r.scale(arb(1) / 32))
                Zmmb_i = q1_i.mul(S_kl).scale(arb(1) / 16).add(q2_i.scale(arb(1) / 32)).add(q3_i.scale(arb(1) / 32))

            Ar = invZ4.mul(Zmm_r); Ai = invZ4.mul(Zmm_i)
            Br = invZ4.mul(Zmmb_r); Bi = invZ4.mul(Zmmb_i)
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
        mic_r, mic_i = mr[i], mi[i].scale(arb(-1))
        mjc_r, mjc_i = mr[j], mi[j].scale(arb(-1))
        pij_r, pij_i = tm_cmul(mic_r, mic_i, mjc_r, mjc_i)
        s_e = Ze[1].add(us[k].mul(Ze[2]))
        tw_r, tw_i = tm_cmul(mr[k], mi[k], Zw_re, Zw_im)
        qr = invZ.mul(pij_r.mul(s_e).scale(arb(-1) / 4).sub(tw_r.scale(arb(1) / 2)))
        qi = invZ.mul(pij_i.mul(s_e).scale(arb(-1) / 4).sub(tw_i.scale(arb(1) / 2)))
        roots_tm.append((p_ij, qr, qi))

    rem_eu = max((EUr[k].r * EUr[k].r + EUi[k].r * EUi[k].r).sqrt() for k in range(3))
    R6_row = max(sum((C6[a][b].r for b in range(6)), arb(0)) for a in range(6))
    R6_frob = sum((C6[a][b].r * C6[a][b].r for a in range(6) for b in range(6)), arb(0)).sqrt()
    rem_C6 = R6_row if float(R6_row.upper()) <= float(R6_frob.upper()) else R6_frob
    rem_roots = [arb(((p.r + (qr.r * qr.r + qi.r * qi.r).sqrt()) / 2).upper()) for p, qr, qi in roots_tm]

    eu_ub = arb(0); v18_ub = arb(0); hs_ub = arb(0)
    for s in CORNERS_16:
        eu_s = arb(0)
        for k in range(3):
            ek = arb_cabs_ub(EUr[k].eval_corner(s), EUi[k].eval_corner(s))
            if float(ek.upper()) > float(eu_s.upper()):
                eu_s = ek
        eu_s_tot = arb((eu_s + rem_eu).upper())
        if float(eu_s_tot.upper()) > float(eu_ub.upper()):
            eu_ub = eu_s_tot

        Ms = [[C6[a][b].eval_corner(s) for b in range(6)] for a in range(6)]
        M_np = np.array([[float(Ms[a][b].mid()) for b in range(6)] for a in range(6)], dtype=float)
        lam_est = float(np.linalg.eigvalsh(M_np).max())
        bump = 1e-11
        while True:
            mu = arb(lam_est + bump)
            if arb_cholesky_spd(Ms, mu):
                break
            bump *= 10.0
        v_s = arb((mu + rem_C6).upper())

        for idx_r, (p_ij, qr, qi) in enumerate(roots_tm):
            ps = p_ij.eval_corner(s)
            qs = arb_cabs_ub(qr.eval_corner(s), qi.eval_corner(s))
            vr = arb(((ps + qs) / 2 + rem_roots[idx_r]).upper())
            if float(vr.upper()) > float(v_s.upper()):
                v_s = vr

        if float(v_s.upper()) > float(v18_ub.upper()):
            v18_ub = v_s
        hs_s = arb((gam * eu_s_tot + gam * gam * v_s).upper())
        if float(hs_s.upper()) > float(hs_ub.upper()):
            hs_ub = hs_s

    return eu_ub, v18_ub, hs_ub


def certify_su3_4d_simplex(beta_q: str, mon_list, compiled, Lmax=11, Qmax=6,
                           max_hs_splits=180, max_v_splits=450, force_bad_rho=False):
    old_prec = ctx.prec
    ctx.prec = 128
    bq = Q(beta_q)
    beta = arb(fmpq(bq.numerator, bq.denominator))
    gam = beta / 3; xmax = 6 * gam; pi3 = arb.pi() / 3
    tails = compute_cauchy_tail_bounds(xmax, Lmax, Qmax, force_bad_rho=force_bad_rho)

    pq = []; n_eval = 0

    def make_box(x1_lo, x1_hi, x2_lo, x2_hi, x3_lo, x3_hi, p_lo, p_hi):
        nonlocal n_eval
        if float(x3_lo.lower()) > float(x2_hi.upper()) or float(x2_lo.lower()) > float(x1_hi.upper()):
            return None
        n_eval += 1
        eu_u, v_u, hs_u = eval_box_tm4(mon_list, compiled, tails, x1_lo, x1_hi, x2_lo, x2_hi, x3_lo, x3_hi, p_lo, p_hi, gam)
        return (n_eval, eu_u, v_u, hs_u, (x1_lo, x1_hi, x2_lo, x2_hi, x3_lo, x3_hi, p_lo, p_hi))

    nx = 4; nphi = 2
    for i1 in range(nx):
        for i2 in range(i1 + 1):
            for i3 in range(i2 + 1):
                for ip in range(nphi):
                    it = make_box(xmax * i1 / nx, xmax * (i1 + 1) / nx,
                                  xmax * i2 / nx, xmax * (i2 + 1) / nx,
                                  xmax * i3 / nx, xmax * (i3 + 1) / nx,
                                  pi3 * ip / nphi, pi3 * (ip + 1) / nphi)
                    if it is not None:
                        heapq.heappush(pq, (-float(it[3].upper()), it))

    def split_box(bnd):
        x1_lo, x1_hi, x2_lo, x2_hi, x3_lo, x3_hi, p_lo, p_hi = bnd
        ws = [float(((x1_hi - x1_lo) / xmax).mid()), float(((x2_hi - x2_lo) / xmax).mid()),
              float(((x3_hi - x3_lo) / xmax).mid()), float(((p_hi - p_lo) / pi3).mid())]
        dim = int(np.argmax(ws))
        bl = list(bnd); mid = (bl[2 * dim] + bl[2 * dim + 1]) / 2
        b1 = list(bl); b1[2 * dim + 1] = mid
        b2 = list(bl); b2[2 * dim] = mid
        return tuple(b1), tuple(b2)

    for _ in range(max_hs_splits):
        _, it = heapq.heappop(pq)
        for bb in split_box(it[4]):
            nit = make_box(*bb)
            if nit is not None:
                heapq.heappush(pq, (-float(nit[3].upper()), nit))

    pq_v = [(-float(it[2].upper()), it) for _, it in pq]
    heapq.heapify(pq_v)
    for _ in range(max_v_splits):
        _, it = heapq.heappop(pq_v)
        for bb in split_box(it[4]):
            nit = make_box(*bb)
            if nit is not None:
                heapq.heappush(pq_v, (-float(nit[2].upper()), nit))

    max_hs = max((it[3] for _, it in pq_v), key=lambda a: float(a.upper()))
    max_v = max((it[2] for _, it in pq_v), key=lambda a: float(a.upper()))
    ctx.prec = old_prec
    beta256 = arb(fmpq(bq.numerator, bq.denominator))
    gam256 = beta256 / 3
    HS = arb(max_hs.upper())
    V18 = arb(max_v.upper())
    HD = arb((gam256 * gam256 * V18).upper())
    Kl = arb(3) / 2 - 6 * HS
    require(bool(Kl > 0), f"SU(3) K_l <= 0 at {beta_q}")
    return {"HS": HS, "HD": HD, "V18": V18, "Kl": Kl, "n_boxes": len(pq_v)}


_STUBE_CACHE = {}


def build_stube_exact_data(k: int):
    if k in _STUBE_CACHE:
        return _STUBE_CACHE[k]
    L_tor = max(6, 2 * k + 4)
    V_int = {shift((0, 0, 0, 0), 0, j, L_tor) for j in range(k)}
    B_links = sorted({e for u in V_int for e in vertex_star(u, L_tor) if not in_U_star(e)})
    B_set = set(B_links)
    int_edges = {e for e in B_links if edge_endpoints(e, L_tor)[0] in V_int and edge_endpoints(e, L_tor)[1] in V_int}
    active = sorted(B_set - int_edges)
    idxA = {e: i for i, e in enumerate(active)}
    nA = len(active)

    local_U = {pe for e in B_links for p in plaquettes_of_edge(e, L_tor) for pe in p if in_U_star(pe)}
    local_e2u = defaultdict(list)
    for u in local_U:
        for idx_p, p in enumerate(plaquettes_of_edge(u, L_tor)):
            for pe in p:
                if pe != u:
                    local_e2u[pe].append((u, idx_p))

    MS = [[0] * nA for _ in range(nA)]
    MD = [[0] * nA for _ in range(nA)]
    for i, e1 in enumerate(active):
        u1 = dict(local_e2u[e1])
        for j, e2 in enumerate(active):
            if i == j:
                continue
            u2 = dict(local_e2u[e2])
            for u in set(u1) & set(u2):
                if u1[u] == u2[u]:
                    MS[i][j] += 1
                else:
                    MD[i][j] += 1

    # Full-block interior counts (including spine edges in T(B)) for unrestricted L^2 gap
    full_deg_pairs = []
    for e1 in B_links:
        u1 = dict(local_e2u[e1]); s_c = 0; d_c = 0
        for e2 in B_links:
            if e1 == e2:
                continue
            u2 = dict(local_e2u[e2])
            for u in set(u1) & set(u2):
                if u1[u] == u2[u]:
                    s_c += 1
                else:
                    d_c += 1
        full_deg_pairs.append((s_c, d_c))

    ext_set = sorted({e for u in local_U for p in plaquettes_of_edge(u, L_tor) for e in p
                      if (not in_U_star(e)) and (e not in B_set)})
    ext_vecs = []
    for ee in ext_set:
        ue = dict(local_e2u[ee])
        rS = [0] * nA; rD = [0] * nA
        for i, ei in enumerate(active):
            ui = dict(local_e2u[ei])
            for u in set(ue) & set(ui):
                if ue[u] == ui[u]:
                    rS[i] += 1
                else:
                    rD[i] += 1
        cands = [i for i in range(nA) if rS[i] > 0 or rD[i] > 0]
        ext_vecs.append((rS, rD, cands))

    res = (len(B_links), nA, MS, MD, ext_vecs, full_deg_pairs)
    _STUBE_CACHE[k] = res
    return res


def certify_stube_arb(k: int, cS_q: fmpq, cD_q: fmpq):
    m_cov, nA, MS, MD, ext_vecs, full_deg_pairs = build_stube_exact_data(k)
    pool_m1 = max(sum((cS_q * fmpq(MS[i][j]) + cD_q * fmpq(MD[i][j]) for i in range(nA)), fmpq(0)) for j in range(nA))
    full_m1 = max(cS_q * fmpq(s_c) + cD_q * fmpq(d_c) for s_c, d_c in full_deg_pairs)

    if k == 1:
        M = fmpq_mat(nA, nA); ones = fmpq_mat(nA, 1)
        for i in range(nA):
            ones[i, 0] = fmpq(1)
            for j in range(nA):
                M[i, j] = (fmpq(1) if i == j else fmpq(0)) - (cS_q * fmpq(MS[i][j]) + cD_q * fmpq(MD[i][j]))
        y = M.solve(ones)
        require(all(y[i, 0] > 0 for i in range(nA)), "S-P_1 M not M-matrix")
        G = M.inv()
        require(all(G[i, j] >= 0 for i in range(nA) for j in range(nA)), "S-P_1 G negative")
        col_sum = [sum((G[i, j] for i in range(nA)), fmpq(0)) for j in range(nA)]
        s_max_q = max(col_sum); tot = fmpq(0)
        for rS, rD, cands in ext_vecs:
            r = [cS_q * fmpq(rS[i]) + cD_q * fmpq(rD[i]) for i in range(nA)]
            base = sum((col_sum[i] * r[i] for i in range(nA)), fmpq(0))
            best = min(base - (col_sum[a] / G[a, a]) * sum((G[a, j] * r[j] for j in range(nA)), fmpq(0)) for a in cands)
            tot += best
        gamma_q = tot / fmpq(m_cov)
        return {"ok": bool(gamma_q < fmpq(1)), "gamma_arb": arb(gamma_q), "gamma_q": str(gamma_q),
                "s_max": arb(s_max_q), "pool_m1": arb(pool_m1), "full_m1": arb(full_m1),
                "full_deg_profile": dict(Counter(full_deg_pairs))}

    cS_a = arb(cS_q); cD_a = arb(cD_q)
    M = arb_mat(nA, nA); ones = arb_mat(nA, 1)
    for i in range(nA):
        ones[i, 0] = arb(1)
        for j in range(nA):
            M[i, j] = (arb(1) if i == j else arb(0)) - (cS_a * MS[i][j] + cD_a * MD[i][j])
    y = M.solve(ones)
    require(all(bool(y[i, 0] > 0) for i in range(nA)), f"S-P_{k} M not M-matrix")
    G = M.inv()
    res_mat = M * G
    for i in range(nA):
        for j in range(nA):
            require(float(G[i, j].lower()) >= -1e-60, f"S-P_{k} G negative at ({i},{j})")
            d = abs(res_mat[i, j] - (arb(1) if i == j else arb(0)))
            require(bool(d < arb("1e-50")), f"S-P_{k} inverse residual too large: {d}")
    col_sum = [sum((G[i, j] for i in range(nA)), arb(0)) for j in range(nA)]
    s_max_a = max(col_sum, key=lambda x: float(x.upper()))
    tot = arb(0)
    for rS, rD, cands in ext_vecs:
        r = [cS_a * rS[i] + cD_a * rD[i] for i in range(nA)]
        base = sum((col_sum[i] * r[i] for i in range(nA)), arb(0))
        best = min((base - (col_sum[a] / G[a, a]) * sum((G[a, j] * r[j] for j in range(nA)), arb(0)) for a in cands),
                   key=lambda x: float(x.upper()))
        tot += best
    gamma_a = tot / m_cov
    return {"ok": bool(gamma_a < 1), "gamma_arb": gamma_a, "gamma_q": None,
            "s_max": s_max_a, "pool_m1": arb(pool_m1), "full_m1": arb(full_m1),
            "full_deg_profile": dict(Counter(full_deg_pairs))}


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


def certify_su3_row(beta_q: str, r_box: dict, k: int, expect_exact_g0: str | None = None):
    bq = Q(beta_q); beta = arb(fmpq(bq.numerator, bq.denominator)); gam = beta / 3
    Ku = arb(3) / 2 - 2 * beta
    require(bool(Ku > 0), f"SU(3) K_u <= 0 at {beta_q}")
    HS = r_box["HS"]; HD = r_box["HD"]; Kl = r_box["Kl"]
    cS_q = upper_fmpq(HS / Kl, 10_000_000)
    cD_q = upper_fmpq(HD / Kl, 10_000_000)
    pure = certify_stube_arb(k, cS_q, cD_q)
    require(pure["ok"], f"SU(3) pure S-P_{k}@{beta_q} failed: Gamma_0={float(pure['gamma_arb'].upper()):.6f}")
    if expect_exact_g0 is not None:
        require(pure["gamma_q"] == expect_exact_g0, f"Exact S-P_1 Gamma_0 mismatch: {pure['gamma_q']} != {expect_exact_g0}")
    require(bool(pure["pool_m1"] < 1) and bool(pure["full_m1"] < 1),
            f"SU(3) S-P_{k}@{beta_q} ||M_int||_1 >= 1: pool={pure['pool_m1']}, full={pure['full_m1']}")

    lam_ab = 2 * arb(3).sqrt() * beta
    rho_B_gi = (1 - pure["gamma_arb"]) * Kl / pure["s_max"]
    rho_B_unr = (1 - pure["gamma_arb"]) * Kl * (1 - pure["full_m1"])
    r_gi = two_scale_global_gap_arb(Ku, rho_B_gi, lam_ab)
    r_unr = two_scale_global_gap_arb(Ku, rho_B_unr, lam_ab)

    # Full unbounded-polymer SC_Lip(1/1000, 1/1000, log 4)
    eps = A("1/1000"); L_lip = A("1/1000"); eta = A("1/100000"); sigma = A("1/4"); kappa_p = arb(4).log()
    gamma_ind_eff = gam / Ku.sqrt()
    a_star = eps * (-4 * kappa_p).exp()
    B0 = certify_branching_B_arb(eps, kappa_p, arb(0), 4)
    a_poly = eps * (-6 * kappa_p).exp() + 6 * B0 + (1 + B0) * (1 + B0).log()
    B_int = certify_branching_B_arb(eps, kappa_p, sigma, 4); al_int = kappa_p - sigma - B_int - (1 + B_int).log()
    L_eff_int = omega_S_int_exact_arb(kappa_p, 6) * L_lip + (arb(21) / (arb(1).exp() * sigma)) * (
        a_star.exp() * L_lip * (-4 * al_int).exp() + 6 * gamma_ind_eff * B_int
    )
    B_out = certify_branching_B_arb(eps, kappa_p, eta + sigma, 4); al_out = kappa_p - (eta + sigma) - B_out - (1 + B_out).log()
    L_eff_out = omega_S_exact_arb(kappa_p, eta, 6) * L_lip + (arb(21) * (2 * eta).exp() / (arb(1).exp() * sigma)) * (
        a_star.exp() * L_lip * (-4 * al_out).exp() + 6 * gamma_ind_eff * B_out
    )
    e2a = (2 * a_poly).exp()
    cS_sc = upper_fmpq(e2a * (HS / Kl), 10_000_000)
    cD_sc = upper_fmpq(e2a * (HD / Kl), 10_000_000)
    sc_blk = certify_stube_arb(k, cS_sc, cD_sc)
    require(sc_blk["ok"], f"SU(3) SC_Lip pure-S failed on S-P_{k}@{beta_q}")
    lam_poly = a_poly.exp() / Kl.sqrt()
    den = 1 - lam_poly * L_eff_int * sc_blk["s_max"]
    require(bool(den > 0), f"SU(3) SC_Lip den <= 0 on S-P_{k}@{beta_q}")
    G_eta = (((k + 3) * eta).exp() * sc_blk["gamma_arb"] + ((k + 1) * eta).exp() * lam_poly * L_eff_out * sc_blk["s_max"]) / den
    require(bool(G_eta < 1), f"SU(3) SC_Lip failed on S-P_{k}@{beta_q}: G_eta={float(G_eta.upper()):.6f}")
    return pure, r_gi, r_unr, G_eta, cS_q, cD_q


# =============================================================================
# SECTION 2: 4D SU(2) TIGHTENED PARITY-CODE DECIMATION & BARE DS INCIDENCE CEILINGS
# =============================================================================
def r1_r2_arb(t: arb):
    if bool(t == 0):
        return arb(1), arb(1)
    s1 = arb(0); s2 = arb(0); s3 = arb(0)
    tk = arb(1); fk = arb(1)
    for k in range(85):
        if k > 0:
            tk = tk * t; fk = fk * k
        d1 = fk * fk * (k + 1)
        s1 += tk / d1
        s2 += 2 * tk / (d1 * (k + 2))
        s3 += 6 * tk / (d1 * (k + 2) * (k + 3))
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
        require(bool(lhs >= h_ub), f"PLANT 7 / 1D box majorant failed: {lhs} < {h_ub}")
    moms = (arb(1),) + (moments_arb[:3] if use_u3 else moments_arb[:2])
    return sum((a * m for a, m in zip(a_arb, moms)), arb(0)), a_arb


def solve_poly_majorant_2d(boxes_2d, h_ub_fn, M2: arb, M4: arb, M6: arb, symmetric: bool = True):
    n = len(boxes_2d)
    A_ub = []; b_ub = []; b_list = []
    if symmetric:
        for i in range(n):
            b_i = boxes_2d[i]; u_lo = b_i[0]
            for j in range(i, n):
                b_j = boxes_2d[j]; v_lo = b_j[0]
                h_ub = h_ub_fn(b_i, b_j)
                bs = (arb(1), (u_lo + v_lo) / 2, u_lo * v_lo, (u_lo ** 2 + v_lo ** 2) / 2, (u_lo ** 3 + v_lo ** 3) / 2)
                b_list.append((h_ub, bs))
                A_ub.append([-float(b.lower()) for b in bs])
                b_ub.append(-float(h_ub.upper()))
        c_obj = [1.0, float(M2.upper()), float(M4.upper()), float(M4.upper()), float(M6.upper())]
        moms = (arb(1), M2, M4, M4, M6)
    else:
        for i in range(n):
            b_i = boxes_2d[i]; u_lo = b_i[0]
            for j in range(n):
                b_j = boxes_2d[j]; v_lo = b_j[0]
                h_ub = h_ub_fn(b_i, b_j)
                bs = (arb(1), u_lo, v_lo, u_lo * v_lo, u_lo ** 2, v_lo ** 2, u_lo ** 3, v_lo ** 3)
                b_list.append((h_ub, bs))
                A_ub.append([-float(b.lower()) for b in bs])
                b_ub.append(-float(h_ub.upper()))
        c_obj = [1.0, float(M2.upper()), float(M2.upper()), float(M4.upper()),
                 float(M4.upper()), float(M4.upper()), float(M6.upper()), float(M6.upper())]
        moms = (arb(1), M2, M2, M4, M4, M4, M6, M6)
    res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=(0, None), method="highs")
    require(bool(res.success), "2D poly majorant LP failed")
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
    for h_ub, bs in b_list:
        lhs = sum((a * b for a, b in zip(a_arb, bs)), arb(0))
        require(bool(lhs >= h_ub), f"2D box majorant failed: {lhs} < {h_ub}")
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
        if a == b and d == e: return arb(1)
        if a == b: return pair_mean[(d, e)]
        if d == e: return pair_mean[(a, b)]
        if (a == d and b == e) or (a == e and b == d): return q2_ub
        if a == d: return pair_mean[(b, e)] / 4 + t_34
        if a == e: return pair_mean[(b, d)] / 4 + t_34
        if b == d: return pair_mean[(a, e)] / 4 + t_34
        if b == e: return pair_mean[(a, d)] / 4 + t_34
        return t_dist

    b4_cache = {(a, b, d, e): b4(a, b, d, e) for a in range(8) for b in range(8) for d in range(8) for e in range(8)}
    M6 = arb(0)
    for r1 in S_verts:
        for r2 in S_verts:
            for r3 in S_verts:
                for r4 in S_verts:
                    for r5 in S_verts:
                        for r6 in S_verts:
                            if r1 == r2: M6 += b4_cache[(r3, r4, r5, r6)]; continue
                            if r3 == r4: M6 += b4_cache[(r1, r2, r5, r6)]; continue
                            if r5 == r6: M6 += b4_cache[(r1, r2, r3, r4)]; continue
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
                                    if k == b_v: s += b4_cache[(c_v, d_v, e_v, f_v)]
                                    elif k in (c_v, d_v, e_v, f_v):
                                        occ = (1 if k == c_v else 0) + (1 if k == d_v else 0) + (1 if k == e_v else 0) + (1 if k == f_v else 0)
                                        if occ == 1:
                                            if k == c_v: s += b4_cache[(b_v, d_v, e_v, f_v)] / 4 + t_34
                                            elif k == d_v: s += b4_cache[(b_v, c_v, e_v, f_v)] / 4 + t_34
                                            elif k == e_v: s += b4_cache[(b_v, f_v, c_v, d_v)] / 4 + t_34
                                            else: s += b4_cache[(b_v, e_v, c_v, d_v)] / 4 + t_34
                                        else: s += q2_ub
                                    else: s += t_deg1_6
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


_SU2_COUP_CACHE = {}


def compute_su2_couplings(beta_q: str, a_extra=None, plant_bad_box: bool = False):
    key = (beta_q, None if a_extra is None else str(a_extra.mid()), plant_bad_box)
    if key in _SU2_COUP_CACHE:
        return _SU2_COUP_CACHE[key]
    a_ext = arb(0) if a_extra is None else a_extra
    b_frac = Q(beta_q)
    beta = arb(fmpq(b_frac.numerator, b_frac.denominator))
    c = beta / 4
    c_q = fmpq(b_frac.numerator, 4 * b_frac.denominator)

    I_vals = [In_arb(nu, beta, terms=70) for nu in range(1, 13)]
    u = [I_vals[n] / I_vals[0] for n in range(12)]
    u1, u2 = u[1], u[2]; four_u1 = 4 * u1

    g5_lo = (beta / 4) * r1_r2_arb((beta * beta * 25) / 4)[0]
    g6_lo = (beta / 4) * r1_r2_arb((beta * beta * 36) / 4)[0]

    def mix_q(lo, hi, num, den):
        fa = arb(fmpq(num, den))
        return (1 - fa) * lo + fa * hi

    c_m1_sq = mix_q(g5_lo * g5_lo, c * c, 10, 100)
    c_m1_6_sq = mix_q(g6_lo * g6_lo, c * c, 10, 100)
    c_star_sq = mix_q(g5_lo * g5_lo, c * c, 15, 100)
    c5_star = mix_q(g5_lo, c, 15, 100); c6_star = mix_q(g6_lo, c, 15, 100)
    c5_pm = mix_q(g5_lo, c, 25, 100); c6_pm = mix_q(g6_lo, c, 25, 100)

    boxes_5_1d = precompute_boxes_1d(beta, 25, n_grid=120)
    boxes_6_1d = precompute_boxes_1d(beta, 36, n_grid=120)
    boxes_5_2d = precompute_boxes_1d(beta, 25, n_grid=50)
    boxes_6_2d = precompute_boxes_1d(beta, 36, n_grid=35)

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

    h5_pm_L1, h5_pm_L2sq, _ = make_1d_hubs(boxes_5_1d, c5_pm)
    h6_pm_L1, h6_pm_L2sq, _ = make_1d_hubs(boxes_6_1d, c6_pm)
    _, h5_L2sq, h5_gradsq = make_1d_hubs(boxes_5_1d, c5_star)
    _, h6_L2sq, h6_gradsq = make_1d_hubs(boxes_6_1d, c6_star)
    h6_u2_box = [b[4] * b[1] for b in boxes_6_1d]

    def get_M2s(pm, M4_d6_cur=None):
        M2_H0 = arb(5) + sum((2 * pm[(N0[i], N0[j])] for i in range(5) for j in range(i + 1, 5)), arb(0))
        M2_d6 = max([M2_H0] + [arb(6) + sum((2 * pm[(na[i], na[j])] for i in range(6) for j in range(i + 1, 6)), arb(0))
                               for a in (1, 3, 4, 5, 6, 7) for na in [K_ADJ[a]]], key=lambda x: float(x.upper()))
        u2_lin = (beta * beta / 24) * M2_d6
        if M4_d6_cur is not None:
            u2_box = solve_poly_majorant_1d(boxes_6_1d, h6_u2_box, (M2_d6, M4_d6_cur), use_u3=False)[0]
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
    M4_deg6 = max([bound_M4_set(K_ADJ[a], pair_mean, u2_avg_deg6, t_dist, q2_ub) for a in (1, 3, 4, 5, 6, 7)],
                  key=lambda x: float(x.upper()))
    M6_deg6 = 36 * M4_deg6
    h_Fstar_m1_L1 = lambda bi, bj: arb(abs(bi[2] * bj[2] - c_m1_sq).upper()) * (bi[1] * bj[1]).sqrt()
    h_Fstar6_m1_L1 = lambda bi, bj: arb(abs(bi[2] * bj[2] - c_m1_6_sq).upper()) * (bi[1] * bj[1]).sqrt()

    for _it in range(4):
        F1_5_L1, _ = solve_poly_majorant_1d(boxes_5_1d, h5_pm_L1, (M2_H0, M4_H0), use_u3=False,
                                            plant_bad_box=(plant_bad_box and _it == 0))
        F1_6_L1, _ = solve_poly_majorant_1d(boxes_6_1d, h6_pm_L1, (M2_deg6, M4_deg6), use_u3=False)
        F1_5_L2 = solve_poly_majorant_1d(boxes_5_1d, h5_L2sq, (M2_H0, M4_H0), use_u3=False)[0].sqrt()
        F1_6_L2 = solve_poly_majorant_1d(boxes_6_1d, h6_L2sq, (M2_deg6, M4_deg6), use_u3=False)[0].sqrt()
        M6_use = 25 * M4_H0 if _it == 0 else M6_H0
        Fstar_m1_L1, _ = solve_poly_majorant_2d(boxes_5_2d, h_Fstar_m1_L1, M2_H0, M4_H0, M6_use, symmetric=True)
        Fstar6_m1_L1, _ = solve_poly_majorant_2d(boxes_6_2d, h_Fstar6_m1_L1, M2_deg6, M4_deg6, M6_deg6, symmetric=True)
        for _p in range(6):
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
        M2_H0, M2_deg6, u2_avg_deg6, q2_ub = get_M2s(pair_mean, M4_deg6)
        pm_max = max(pair_mean.values(), key=lambda x: float(x.upper()))
        t_3 = pm_max / 4 + (arb(3) / 4) * u2_avg_deg6
        rem_4 = F1_6_L2 * q2_ub.sqrt()
        t_fp = max([(c6_star * (2 * t_3) + rem_4) / (1 - 4 * c6_star),
                    (c6_star * (pm_max + t_3) + rem_4) / (1 - 4 * c6_star),
                    (c6_star * (pm_max + 2 * t_3) + rem_4) / (1 - 3 * c6_star)], key=lambda x: float(x.upper()))
        t_raw = c * M2_deg6.sqrt() * q2_ub.sqrt()
        t_dist = t_fp if bool(t_fp < t_raw) else t_raw
        M4_H0 = bound_M4_set(N0, pair_mean, u2_avg_deg6, t_dist, q2_ub)
        M4_deg6 = max([bound_M4_set(K_ADJ[a], pair_mean, u2_avg_deg6, t_dist, q2_ub) for a in (1, 3, 4, 5, 6, 7)],
                      key=lambda x: float(x.upper()))
        c_max_1 = max(c5_star, c6_star, key=lambda x: float(x.upper()))
        F1_max_L2 = max(F1_5_L2, F1_6_L2, key=lambda x: float(x.upper()))
        M6_H0 = bound_M6_general(N0, pair_mean, u2_avg_deg6, t_dist, q2_ub, c_max_1, F1_max_L2, c6_star, F1_6_L2)
        if _it >= 2:
            m6_1 = bound_M6_general(K_ADJ[1], pair_mean, u2_avg_deg6, t_dist, q2_ub, c_max_1, F1_max_L2, c6_star, F1_6_L2)
            m6_4 = bound_M6_general(K_ADJ[4], pair_mean, u2_avg_deg6, t_dist, q2_ub, c_max_1, F1_max_L2, c6_star, F1_6_L2)
            M6_deg6 = m6_1 if bool(m6_1 >= m6_4) else m6_4

    m1_ub = pair_mean[(0, 2)]
    F1_5_L2 = solve_poly_majorant_1d(boxes_5_1d, h5_L2sq, (M2_H0, M4_H0, M6_H0), use_u3=True)[0].sqrt()
    F1_5_grad = solve_poly_majorant_1d(boxes_5_1d, h5_gradsq, (M2_H0, M4_H0, M6_H0), use_u3=True)[0].sqrt()
    F1_6_L2 = solve_poly_majorant_1d(boxes_6_1d, h6_L2sq, (M2_deg6, M4_deg6, M6_deg6), use_u3=True)[0].sqrt()
    F1_6_grad = solve_poly_majorant_1d(boxes_6_1d, h6_gradsq, (M2_deg6, M4_deg6, M6_deg6), use_u3=True)[0].sqrt()

    Fstar_L2 = solve_poly_majorant_2d(
        boxes_5_2d, lambda bi, bj: (arb(abs(bi[2] * bj[2] - c_star_sq).upper()) ** 2) * bi[1] * bj[1],
        M2_H0, M4_H0, M6_H0, symmetric=True)[0].sqrt()

    def h_gradFstar_sq(bi, bj):
        d1 = abs(bi[2] * bj[2] - c_star_sq).upper(); d2 = abs(bi[3] * bj[2] - c_star_sq).upper()
        dm = arb(d1 if bool(d1 >= d2) else d2)
        return dm * dm * bj[1]

    gradFstar_L2 = solve_poly_majorant_2d(boxes_5_2d, h_gradFstar_sq, M2_H0, M4_H0, M6_H0, symmetric=False)[0].sqrt()

    eu2_prod = solve_poly_majorant_2d(boxes_5_2d, lambda bi, bj: bi[4] * bj[4] * bi[1] * bj[1], M2_H0, M4_H0, M6_H0, symmetric=True)[0]
    u2_sq_L2 = solve_poly_majorant_2d(boxes_5_2d, lambda bi, bj: (bi[4] * bj[4] * bi[1] * bj[1]) ** 2, M2_H0, M4_H0, M6_H0, symmetric=True)[0].sqrt()
    u2_dir_L1 = solve_poly_majorant_2d(boxes_5_2d, lambda bi, bj: bi[4] * bi[1].sqrt() * bj[4] * bj[1], M2_H0, M4_H0, M6_H0, symmetric=False)[0]
    u2_grad_L2 = solve_poly_majorant_2d(boxes_5_2d, lambda bi, bj: (bi[4] * bi[4] * bi[1]) * (bj[4] * bj[4] * bj[1] * bj[1]), M2_H0, M4_H0, M6_H0, symmetric=False)[0].sqrt()

    c2_coeff = 3 * u2 * eu2_prod
    R2_n2 = 3 * c2_coeff; gR2_n2_geo = 4 * c2_coeff; gR2_n2_ch = 6 * c2_coeff; HR2_n2_ch = 8 * c2_coeff
    R2_ge3 = arb(0); gR2_ge3 = arb(0); HR2_ge3 = arb(0)
    for n_h in range(3, 10):
        cn = arb(n_h + 1) * u[n_h]
        eun_1 = (beta ** (2 * n_h)) / (arb(4 ** n_h) * arb(math.factorial(n_h + 1) ** 2)) * (arb(25) ** (n_h - 2)) * M4_H0
        un5 = In_arb(n_h + 1, 5 * beta, terms=70) / In_arb(1, 5 * beta, terms=70)
        eun = eun_1 if bool(eun_1 < un5 * un5) else (un5 * un5)
        ms = [abs(n_h - 2 * j) for j in range(n_h + 1)]
        R2_ge3 += cn * eun * arb(n_h + 1)
        gR2_ge3 += cn * eun * arb(sum(ms))
        HR2_ge3 += cn * eun * arb(sum(m * m for m in ms))
    r_geo = beta / 24
    require(bool(arb(3) / 2 * r_geo < arb(1) / 2), "r_geo tail invalid")
    tf = u[9] * r_geo / (1 - (arb(3) / 2) * r_geo)
    R2_ge3 += arb(200) * tf; gR2_ge3 += arb(2000) * tf; HR2_ge3 += arb(25000) * tf

    R2_ub = R2_n2 + R2_ge3; gR2_ub = gR2_n2_geo + gR2_ge3
    q = four_u1 * m1_ub; delta = q + R2_ub
    require(bool(delta < arb(1) / 2), f"delta >= 1/2 at {beta_q}")
    # Centered one-sided two-star L^infty amplitude (midpoint shift):
    g_hi = (1 + R2_ub / (1 - q)).log()
    g_lo_m = (1 - q - R2_ub).log() + q
    g_lo_p = (1 + q - R2_ub).log() - q
    g_lo = g_lo_m if bool(g_lo_m <= g_lo_p) else g_lo_p
    a_two_stars = g_hi - g_lo
    a_tot = a_two_stars + a_ext
    b_lin_tot = 4 * beta + 2 * q
    require(bool(b_lin_tot <= arb(5) / 2), f"b_lin_tot > 5/2 at {beta_q}")

    theta_G = gronwall_theta_arb(a_tot)
    pf_G = (2 * a_tot).exp() / 3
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

    F1_5_pm_L2 = solve_poly_majorant_1d(boxes_5_1d, h5_pm_L2sq, (M2_H0, M4_H0, M6_H0), use_u3=True)[0].sqrt()
    F1_6_pm_L2 = solve_poly_majorant_1d(boxes_6_1d, h6_pm_L2sq, (M2_deg6, M4_deg6, M6_deg6), use_u3=True)[0].sqrt()
    c_pm_max = max(c5_pm, c6_pm, key=lambda x: float(x.upper()))
    F1_pm_max = max(F1_5_pm_L2, F1_6_pm_L2, key=lambda x: float(x.upper()))
    b_q_v = 30 * c_pm_max * q2_ub.sqrt()
    c_q_term = 6 * q2_ub + 30 * F1_pm_max * q2_ub.sqrt()
    sqrt_Vmax = (b_q_v + (b_q_v * b_q_v + 4 * c_q_term).sqrt()) / 2
    Eh5_sq = 5 * q2_ub + 20 * (c_pm_max * sqrt_Vmax + F1_pm_max) * q2_ub.sqrt()
    std_psi_b = min(c_pm_max * Eh5_sq.sqrt() + F1_pm_max, q2_ub.sqrt(), key=lambda x: float(x.upper()))

    dpsi_t2_mid = beta * std_psi_b * Fstar_L2
    dpsi_cs_mid = beta * q2_ub.sqrt() * Fstar_L2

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
        for _ in range(12):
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
                    rem = min((beta / arb(12).sqrt()) * arb(ind) * f1_gr + beta * std_psi_b * f1_l2,
                              beta * q2_ub.sqrt() * f1_l2, key=lambda x: float(x.upper()))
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
                if {rho, tau} == {a, b}: v = min(da[b], db[a], key=lambda x: float(x.upper()))
                elif rho in (a, b): v = da[tau] if rho == a else db[tau]
                elif tau in (a, b): v = da[rho] if tau == a else db[rho]
                else: v = min(da[rho] + da[tau], db[rho] + db[tau], key=lambda x: float(x.upper()))
                tbl[(rho, tau)] = tbl[(tau, rho)] = v
        for _ in range(8):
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
        ind_min = min((1 if b in N0 else 0) + (1 if b in N2 else 0),
                      (1 if a in N0 else 0) + (1 if a in N2 else 0))
        t1_R = 3 * u2 * (beta / arb(12).sqrt()) * arb(ind_min) * 6 * u2_grad_L2
        t2_R = 3 * u2 * beta * std_psi_b * 3 * u2_sq_L2
        t1_g = 3 * u2 * (beta / arb(12).sqrt()) * arb(ind_min) * 8 * u2_grad_L2
        t2_g = 3 * u2 * beta * std_psi_b * 4 * u2_sq_L2
        dR_ge3 = arb(0); dg_ge3 = arb(0)
        for n_h in range(3, 10):
            cn = arb(n_h + 1) * u[n_h]
            un5 = In_arb(n_h + 1, 5 * beta, terms=70) / In_arb(1, 5 * beta, terms=70)
            ms = [abs(n_h - 2 * j) for j in range(n_h + 1)]
            dR_ge3 += cn * beta * q2_ub.sqrt() * (un5 * un5) * arb(n_h + 1)
            dg_ge3 += cn * beta * q2_ub.sqrt() * (un5 * un5) * arb(sum(ms))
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

    dR2_adj_dir = 3 * u2 * 6 * u2_dir_L1
    dgR2_adj_dir = 3 * u2 * 8 * u2_dir_L1
    for n_h in range(3, 10):
        cn = arb(n_h + 1) * u[n_h]
        ms = [abs(n_h - 2 * j) for j in range(n_h + 1)]
        s1 = arb(sum(ms)); s2 = arb(sum(m * m for m in ms))
        pref = (beta ** (2 * n_h)) / (arb(4 ** n_h) * arb(math.factorial(n_h + 1) ** 2)) * (arb(5) ** (2 * n_h - 1))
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
        "b_lin_tot": b_lin_tot,
        "c_W_q": upper_fmpq(c_W_chord, 10_000_000),
        "c_rels_q": {k: upper_fmpq(v, 10_000_000) for k, v in c_rels.items()},
    }
    _SU2_COUP_CACHE[key] = res
    return res


_SE_BLK_CACHE = {}


def build_SE_block(name: str) -> dict:
    if name in _SE_BLK_CACHE:
        return _SE_BLK_CACHE[name]
    if name == "V13":
        k_len = 1; n = 8; V_int = {(1, 0, 0, 0)}
    elif name == "V2":
        k_len = 1; n = 8; V_int = {(1, 1, 0, 0)}
    elif name.startswith("SE_P"):
        k_len = int(name[4:])
        n = max(10, 2 * k_len + 8)
        V_int = {(j, 1, 0, 0) for j in range(k_len)}
    else:
        raise VerificationError(f"Unknown SE block: {name}")

    B_links = sorted({e for v in V_int for e in vertex_star(v, n) if in_SE(e, n)})
    B_set = set(B_links)
    int_edges = {e for e in B_links if edge_endpoints(e, n)[0] in V_int and edge_endpoints(e, n)[1] in V_int}
    require(len(int_edges) == len(V_int) - 1, f"SE block {name} interior tree edge mismatch")
    pool = sorted(B_set - int_edges)
    idxP = {e: i for i, e in enumerate(pool)}
    idxF = {e: i for i, e in enumerate(B_links)}
    nP = len(pool); nF = len(B_links)

    surv_plaqs = set()
    for e in B_links:
        for p in plaquettes_of_edge(e, n):
            if all(in_SE(pe, n) for pe in p):
                surv_plaqs.add(p)

    W_int = [[0] * nP for _ in range(nP)]
    W_full = [[0] * nF for _ in range(nF)]
    ext_W = defaultdict(lambda: [0] * nP)
    for p in surv_plaqs:
        in_p = [e for e in p if e in idxP]
        in_f = [e for e in p if e in idxF]
        ex_p = [e for e in p if e not in B_set]
        for a in in_p:
            for b in in_p:
                if a != b:
                    W_int[idxP[a]][idxP[b]] += 1
        for a in in_f:
            for b in in_f:
                if a != b:
                    W_full[idxF[a]][idxF[b]] += 1
        for a in in_p:
            for ee in ex_p:
                ext_W[ee][idxP[a]] += 1

    local_stars = set()
    for e in B_links:
        for p in plaquettes_of_edge(e, n):
            if not all(in_SE(pe, n) for pe in p):
                for pe in p:
                    if not in_SE(pe, n):
                        u, v = edge_endpoints(pe, n)
                        local_stars.add(u if in_Vcode(u) else v)

    S_int = {rn: [[0] * nP for _ in range(nP)] for rn in REL_NAMES}
    S_full = {rn: [[0] * nF for _ in range(nF)] for rn in REL_NAMES}
    ext_S = defaultdict(lambda: {rn: [0] * nP for rn in REL_NAMES})

    def rel_type(p1, p2):
        (m1, s1), (m2, s2) = p1
        (n1, t1), (n2, t2) = p2
        if p1 == p2:
            return "self_partner"
        sA = {(m1, s1), (m2, s2)}; sB = {(n1, t1), (n2, t2)}
        shared = sA & sB
        if len(shared) == 1:
            sh = next(iter(shared))
            o1 = next(iter(sA - shared)); o2 = next(iter(sB - shared))
            return "adj_opp" if o1[0] == o2[0] else "adj_tri"
        a_ax = {m1, m2}; b_ax = {n1, n2}
        if a_ax == b_ax:
            return "disj_par"
        if len(a_ax & b_ax) == 1:
            return "disj_half"
        return "disj_skew"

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
                rn = rel_type(p1, p2)
                for src in (e1a, e1b):
                    for dst in (e2a, e2b):
                        if src == dst:
                            continue
                        if src in idxP and dst in idxP:
                            S_int[rn][idxP[src]][idxP[dst]] += 1
                        if src in idxF and dst in idxF:
                            S_full[rn][idxF[src]][idxF[dst]] += 1
                        if src in idxP and dst not in B_set:
                            ext_S[dst][rn][idxP[src]] += 1

    all_ext = sorted(set(ext_W.keys()) | set(ext_S.keys()))
    max_dt = 0
    for ee in all_ext:
        u_e, v_e = edge_endpoints(ee, n)
        for p_e in pool:
            u_p, v_p = edge_endpoints(p_e, n)
            for t1 in (u_e[0], v_e[0]):
                for t2 in (u_p[0], v_p[0]):
                    dt = min((t1 - t2) % n, (t2 - t1) % n)
                    if dt > max_dt:
                        max_dt = dt
    blk = {
        "name": name, "m_cov": nF, "nP": nP, "W_int": W_int, "S_int": S_int,
        "W_full": W_full, "S_full": S_full, "ext_W": ext_W, "ext_S": ext_S,
        "all_ext": all_ext, "max_dt": max_dt,
        "N_P_typeB": len(surv_plaqs), "N_Vcode_stars": len(local_stars),
    }
    _SE_BLK_CACHE[name] = blk
    return blk


def certify_SE_block(name: str, c_W_q: fmpq, c_rels_q: dict[str, fmpq], use_exact_fmpq: bool) -> dict:
    blk = build_SE_block(name)
    nP = blk["nP"]; nF = blk["m_cov"]
    pool_cols = [sum((c_W_q * fmpq(blk["W_int"][i][j]) + sum((c_rels_q[rn] * fmpq(blk["S_int"][rn][i][j]) for rn in REL_NAMES), fmpq(0))
                      for i in range(nP)), fmpq(0)) for j in range(nP)]
    full_cols = [sum((c_W_q * fmpq(blk["W_full"][i][j]) + sum((c_rels_q[rn] * fmpq(blk["S_full"][rn][i][j]) for rn in REL_NAMES), fmpq(0))
                      for i in range(nF)), fmpq(0)) for j in range(nF)]
    mint_pool_q = max(pool_cols); mint_full_q = max(full_cols)

    if use_exact_fmpq:
        M = fmpq_mat(nP, nP); ones = fmpq_mat(nP, 1)
        for i in range(nP):
            ones[i, 0] = fmpq(1)
            for j in range(nP):
                val = c_W_q * fmpq(blk["W_int"][i][j])
                for rn in REL_NAMES:
                    if blk["S_int"][rn][i][j]:
                        val += c_rels_q[rn] * fmpq(blk["S_int"][rn][i][j])
                M[i, j] = (fmpq(1) if i == j else fmpq(0)) - val
        y = M.solve(ones)
        require(all(y[i, 0] > 0 for i in range(nP)), f"SE {name} M not M-matrix")
        G = M.inv()
        require(all(G[i, j] >= 0 for i in range(nP) for j in range(nP)), f"SE {name} G negative")
        col_sum = [sum((G[i, j] for i in range(nP)), fmpq(0)) for j in range(nP)]
        s_max_q = max(col_sum); tot = fmpq(0)
        for ee in blk["all_ext"]:
            r = [fmpq(0)] * nP
            if ee in blk["ext_W"]:
                ew = blk["ext_W"][ee]
                for i in range(nP):
                    if ew[i]:
                        r[i] += c_W_q * fmpq(ew[i])
            if ee in blk["ext_S"]:
                es = blk["ext_S"][ee]
                for rn in REL_NAMES:
                    vec = es[rn]; cr = c_rels_q[rn]
                    for i in range(nP):
                        if vec[i]:
                            r[i] += cr * fmpq(vec[i])
            base = sum((col_sum[i] * r[i] for i in range(nP)), fmpq(0))
            best = base
            for a in sorted(range(nP), key=lambda i: -float(r[i]))[:6]:
                if r[a] <= 0:
                    break
                dot_a = sum((G[a, j] * r[j] for j in range(nP)), fmpq(0))
                val = base - (col_sum[a] / G[a, a]) * dot_a
                if val < best:
                    best = val
            tot += best
        gamma_q = tot / fmpq(nF)
        return {
            "ok": bool(gamma_q < fmpq(1)), "Gamma_0_arb": arb(gamma_q), "Gamma_0_q": str(gamma_q),
            "s_max_arb": arb(s_max_q), "mint_pool_arb": arb(mint_pool_q), "mint_full_arb": arb(mint_full_q),
            "max_dt": blk["max_dt"], "N_P_typeB": blk["N_P_typeB"], "N_Vcode_stars": blk["N_Vcode_stars"],
        }

    Ma = arb_mat(nP, nP); cW_a = arb(c_W_q); cr_a = {rn: arb(c_rels_q[rn]) for rn in REL_NAMES}
    for i in range(nP):
        for j in range(nP):
            val = cW_a * blk["W_int"][i][j]
            for rn in REL_NAMES:
                if blk["S_int"][rn][i][j]:
                    val += cr_a[rn] * blk["S_int"][rn][i][j]
            Ma[i, j] = (arb(1) if i == j else arb(0)) - val
    Ga = Ma.inv()
    res_mat = Ma * Ga
    for i in range(nP):
        for j in range(nP):
            require(float(Ga[i, j].lower()) >= -1e-60, f"SE {name} Ga negative")
            d = abs(res_mat[i, j] - (arb(1) if i == j else arb(0)))
            require(bool(d < arb("1e-50")), f"SE {name} residual too large")
    col_sum = [sum((Ga[i, j] for i in range(nP)), arb(0)) for j in range(nP)]
    s_max_a = max(col_sum, key=lambda x: float(x.upper()))
    tot = arb(0)
    for ee in blk["all_ext"]:
        nz = {}
        if ee in blk["ext_W"]:
            ew = blk["ext_W"][ee]
            for i in range(nP):
                if ew[i]:
                    nz[i] = nz.get(i, arb(0)) + cW_a * ew[i]
        if ee in blk["ext_S"]:
            es = blk["ext_S"][ee]
            for rn in REL_NAMES:
                vec = es[rn]; cr = cr_a[rn]
                for i in range(nP):
                    if vec[i]:
                        nz[i] = nz.get(i, arb(0)) + cr * vec[i]
        base = sum((col_sum[i] * rv for i, rv in nz.items()), arb(0))
        best = base
        for a in sorted(nz.keys(), key=lambda i: -float(nz[i].mid()))[:4]:
            dot_a = sum((Ga[a, j] * rv for j, rv in nz.items()), arb(0))
            val = base - (col_sum[a] / Ga[a, a]) * dot_a
            if float(val.upper()) < float(best.upper()):
                best = val
        tot += best
    gamma_a = tot / arb(nF)
    return {
        "ok": bool(gamma_a < arb(1)), "Gamma_0_arb": gamma_a, "Gamma_0_q": None,
        "s_max_arb": s_max_a, "mint_pool_arb": arb(mint_pool_q), "mint_full_arb": arb(mint_full_q),
        "max_dt": blk["max_dt"], "N_P_typeB": blk["N_P_typeB"], "N_Vcode_stars": blk["N_Vcode_stars"],
    }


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
    cut = arb(1) / 4 + arb(1) / (alpha.exp() - 1)
    N_cut = max(16, int(math.ceil(float(cut.upper()))) + 2)
    require(bool(arb(4 * (N_cut + 1) - 1) <= arb(4 * N_cut - 1) * alpha.exp()), "omega_SE_out cutoff invalid")
    best = arb(0)
    for m in range(m_min, N_cut + 1):
        Em = min(4 * m, (m * m) // 4)
        v = arb(Em - 1) * (eta * (m - 1) - kappa * m).exp()
        if float(v.upper()) > float(best.upper()):
            best = arb(v.upper())
    return best


def omega_E_arb(beta: arb) -> arb:
    tot = arb(0)
    for d in (2, 4, 6):
        x = d * beta
        tot += 2 * (2 * In_arb(1, x) / x).log()
    return tot


# =============================================================================
# SECTION 3: ATTACK 2 — 4D CLOSED-2-SURFACES + 256-BIT ARB FP VS KP
# =============================================================================
def run_closed_surface_dfs(max_nP: int = 12):
    def make_p(x, mu, nu):
        return (x, mu, nu) if mu < nu else (x, nu, mu)

    def sh(x, mu, d):
        l = list(x); l[mu] += d; return tuple(l)

    pe_cache = {}; ep_cache = {}

    def get_pe(p):
        r = pe_cache.get(p)
        if r is None:
            x, mu, nu = p
            r = ((x, mu), (sh(x, mu, 1), nu), (sh(x, nu, 1), mu), (x, nu))
            pe_cache[p] = r
        return r

    def get_ep(e):
        r = ep_cache.get(e)
        if r is None:
            x, mu = e; out = []
            for nu in range(4):
                if nu == mu:
                    continue
                out.append(make_p(x, mu, nu))
                out.append(make_p(sh(x, nu, -1), mu, nu))
            r = tuple(out); ep_cache[e] = r
        return r

    def is_conn(pset):
        start = next(iter(pset)); seen = {start}; stack = [start]
        e2p = defaultdict(list)
        for p in pset:
            for e in get_pe(p):
                e2p[e].append(p)
        while stack:
            cur = stack.pop()
            for e in get_pe(cur):
                for nb in e2p[e]:
                    if nb not in seen:
                        seen.add(nb); stack.append(nb)
        return len(seen) == len(pset)

    def d2_comps(pset, edeg):
        e2p = defaultdict(list)
        for p in pset:
            for e in get_pe(p):
                if edeg[e] == 2:
                    e2p[e].append(p)
        seen = set(); sizes = []
        for p in pset:
            if p in seen:
                continue
            c = 0; stack = [p]; seen.add(p)
            while stack:
                cur = stack.pop(); c += 1
                for e in get_pe(cur):
                    if edeg[e] == 2:
                        for nb in e2p[e]:
                            if nb not in seen:
                                seen.add(nb); stack.append(nb)
            sizes.append(c)
        return tuple(sorted(sizes))

    p0 = ((0, 0, 0, 0), 0, 1)
    found = {k: set() for k in range(1, max_nP + 1)}
    stats = {k: Counter() for k in range(1, max_nP + 1)}
    visited = set()

    def dfs(pset, edeg, d1):
        n = len(pset)
        if not d1:
            fp = frozenset(pset)
            if fp not in found[n] and is_conn(pset):
                found[n].add(fp)
                stats[n][(len(edeg), max(edeg.values()), sum(1 for v in edeg.values() if v % 2 == 1), d2_comps(pset, edeg))] += 1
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
    return {k: len(found[k]) for k in range(1, max_nP + 1)}, stats


def z_suN_complex_arb(N: int, gamma_W: arb, c_re: arb, c_im: arb, qmax: int | None = None) -> arb:
    if qmax is None:
        qmax = max(N + 7, 10)
    r = (c_re * c_re + c_im * c_im).sqrt()
    if bool(r == 0):
        return arb(1)
    arg = gamma_W * r
    u_re = c_re / r; u_im = c_im / r
    p_re, p_im = arb(1), arb(0)
    for _ in range(N):
        p_re, p_im = p_re * u_re - p_im * u_im, p_re * u_im + p_im * u_re
    cN = p_re
    cos_Nq = {0: arb(1), 1: cN}
    for q in range(2, qmax + 1):
        cos_Nq[q] = 2 * cN * cos_Nq[q - 1] - cos_Nq[q - 2]
    I_tbl = [In_arb(m, arg, terms=70) for m in range(qmax + N + 1)]

    def det_q(q: int) -> arb:
        M = arb_mat(N, N)
        for j in range(N):
            for k in range(N):
                M[j, k] = I_tbl[abs(j - k + q)]
        return M.det()

    tot = det_q(0)
    for q in range(1, qmax + 1):
        tot += 2 * cos_Nq[q] * det_q(q)
    q0 = qmax + 1; n0 = q0 - (N - 1)
    ea = (arg * arg / 4).exp(); a2 = arg / 2
    ratio = (a2 / arb(n0 + 1)) ** N
    require(bool(ratio < arb(1) / 2), f"z_suN_complex_arb ratio >= 1/2: {ratio}")
    I_ub = ((a2 ** n0) / arb(math.factorial(n0))) * ea
    tail = 2 * (arb(N) ** (arb(N) / 2)) * (I_ub ** N) / (1 - ratio)
    return tot + arb(0, tail)


def r_fund_suN_arb(N: int, gamma_W: arb, qmax: int | None = None) -> arb:
    if qmax is None:
        qmax = max(N + 7, 10)
    z1 = z_suN_complex_arb(N, gamma_W, arb(1), arb(0), qmax=qmax)
    I_tbl = [In_arb(m, gamma_W, terms=70) for m in range(qmax + N + 3)]
    tot = arb(0)
    for m in range(-qmax, qmax + 1):
        M = arb_mat(N, N)
        for j in range(N):
            lam_j = 1 if j == 0 else 0
            for k in range(N):
                M[j, k] = I_tbl[abs(lam_j - j + k + m)]
        tot += M.det()
    n0 = qmax + 1 - N
    ea = (gamma_W * gamma_W / 4).exp(); a2 = gamma_W / 2
    ratio = (a2 / arb(n0 + 1)) ** N
    require(bool(ratio < arb(1) / 2), f"r_fund_suN_arb ratio >= 1/2: {ratio}")
    I_ub = ((a2 ** n0) / arb(math.factorial(n0))) * ea
    tail = 2 * (arb(N) ** (arb(N) / 2)) * (I_ub ** N) / (1 - ratio)
    return (tot + arb(0, tail)) / (N * z1)


def suN_exact_norms_arb(N: int, beta_W: arb) -> dict:
    """Exact N x N Bars-Green Toeplitz character moments & Z_N sector L^2..L^6 norms in 256-bit Arb."""
    if N == 2:
        z = {k: (arb(1) if k == 0 else 2 * In_arb(1, k * beta_W, terms=70) / (k * beta_W)) for k in range(0, 7)}
        z1 = z[1]
        E_sinh = lambda p: sum((arb(math.comb(p, j) * ((-1) ** j)) * z[abs(p - 2 * j)] for j in range(p + 1)), arb(0)) / (2 ** p)
        E_cosh = lambda p: sum((arb(math.comb(p, j)) * z[abs(p - 2 * j)] for j in range(p + 1)), arb(0)) / (2 ** p)
        E_fe = lambda p: sum((arb(math.comb(p, j) * ((-1) ** (p - j))) * E_cosh(j) / (z1 ** j) for j in range(p + 1)), arb(0))
        L2_sq = {0: E_fe(2), 1: E_sinh(2) / (z1 ** 2)}
        L4_4 = {0: E_fe(4), 1: E_sinh(4) / (z1 ** 4)}
        L6_6 = {0: E_fe(6), 1: E_sinh(6) / (z1 ** 6)}
        rF = In_arb(2, beta_W, terms=70) / In_arb(1, beta_W, terms=70)
        require(bool(In_arb(3, beta_W, terms=70) / In_arb(1, beta_W, terms=70) < rF), "SU(2) u_1 >= u_{1/2}")
        A2 = L2_sq[1] / (rF ** 2)
        rem_ratio = A2 - 4
        require(bool(rem_ratio > 0), "SU(2) rem_ratio <= 0")
        tau1_L6 = 2 * (arb(5) ** (arb(1) / 6)) + rem_ratio
        L_norms = {}
        for tc in (0, 1):
            l2 = L2_sq[tc].sqrt(); l4 = L4_4[tc] ** (arb(1) / 4); l6 = L6_6[tc] ** (arb(1) / 6)
            L_norms[tc] = {2: l2, 3: (l2 ** (arb(1) / 3)) * (l4 ** (arb(2) / 3)), 4: l4,
                           5: (l4 ** (arb(2) / 5)) * (l6 ** (arb(3) / 5)), 6: l6}
        return {"N": 2, "z1": z1, "r": rF, "A2": A2, "tau1_L6": tau1_L6,
                "g2_min": tau1_L6 if bool(tau1_L6 >= A2.sqrt()) else A2.sqrt(),
                "L2f_sq": L2_sq[0] + L2_sq[1], "Fsup": beta_W.exp() / z1 - 1, "L_norms": L_norms}

    gamma_W = beta_W / N; pi2 = 2 * arb.pi()
    ws_re = [(pi2 * s / N).cos() for s in range(N)]
    ws_im = [(pi2 * s / N).sin() for s in range(N)]

    def is_zero_cyclo(v):
        if N in (3, 5, 7):
            return len(set(v)) == 1
        elif N == 4:
            return v[0] == v[2] and v[1] == v[3]
        elif N == 6:
            return (v[0] - v[3] - v[2] + v[5] == 0) and (v[1] - v[4] + v[2] - v[5] == 0)
        raise VerificationError(f"Unsupported N={N}")

    z_cache = {}

    def get_z(counts):
        if is_zero_cyclo(counts):
            return arb(1)
        mn = min(counts); v = tuple(x - mn for x in counts)
        cands = []
        for s in range(N):
            sh = v[s:] + v[:s]; cands.append(sh); cands.append((sh[0],) + sh[1:][::-1])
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
                out.append((cur + (rem,), fm // (den * math.factorial(rem))))
                return
            for x in range(rem + 1):
                rec(idx + 1, rem - x, cur + (x,), den * math.factorial(x))

        rec(0, m, (), 1)
        return out

    Eg0 = {0: arb(1)}
    for p in range(1, 7):
        Eg0[p] = sum((arb(mult) * get_z(tup) for tup, mult in compositions(p)), arb(0)) / ((arb(N) ** p) * (z1 ** p))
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
        z_by_sv = {sv: get_z(sv) for sv, _ in by_key}
        denom = (arb(N) ** (2 * m)) * (z1 ** (2 * m))
        for t in range(1, n_cls + 1):
            cp = cos_phase[t]
            E_ft[t][2 * m] = sum((arb(w_i) * cp[dl] * z_by_sv[sv] for (sv, dl), w_i in by_key.items()), arb(0)) / denom
    L2_sq = {0: E_f0(2), **{t: E_ft[t][2] for t in range(1, n_cls + 1)}}
    L4_4 = {0: E_f0(4), **{t: E_ft[t][4] for t in range(1, n_cls + 1)}}
    L6_6 = {0: E_f0(6), **{t: E_ft[t][6] for t in range(1, n_cls + 1)}}
    L2f_sq_sum = L2_sq[0] + sum((L2_sq[min(t, N - t)] for t in range(1, N)), arb(0))
    L2f_sq_dir = get_z((2,) + (0,) * (N - 1)) / (z1 * z1) - 1
    require(bool(abs(L2f_sq_sum - L2f_sq_dir) < arb("1e-25")), "Parseval L2f_sq mismatch")
    L_norms = {}
    for tc in range(n_cls + 1):
        l2 = L2_sq[tc].sqrt(); l4 = L4_4[tc] ** (arb(1) / 4); l6 = L6_6[tc] ** (arb(1) / 6)
        L_norms[tc] = {2: l2, 3: (l2 ** (arb(1) / 3)) * (l4 ** (arb(2) / 3)), 4: l4,
                       5: (l4 ** (arb(2) / 5)) * (l6 ** (arb(3) / 5)), 6: l6}
    rF = r_fund_suN_arb(N, gamma_W)
    other_sq = L2f_sq_dir - 2 * N * N * (rF ** 2)
    require(bool(other_sq > 0) and bool(other_sq.sqrt() / (6 if N == 3 else N * (N - 1) // 2) < rF),
            f"SU({N}) non-fundamental spectral gap failed")
    A2 = L2_sq[1] / (rF ** 2); rem_ratio = A2 - N * N
    require(bool(rem_ratio > -arb("1e-50")), f"SU({N}) rem_ratio < 0: {rem_ratio}")
    if bool(rem_ratio < 0):
        rem_ratio = arb(0)
    tau1_L6 = N * (arb(6) ** (arb(1) / 6)) + rem_ratio
    return {"N": N, "z1": z1, "r": rF, "A2": A2, "tau1_L6": tau1_L6,
            "g2_min": tau1_L6 if bool(tau1_L6 >= A2.sqrt()) else A2.sqrt(),
            "L2f_sq": L2f_sq_dir, "Fsup": beta_W.exp() / z1 - 1, "L_norms": L_norms}


def u1_exact_norms_arb(beta: arb) -> dict:
    """Exact U(1) Z_2-parity character norms in 256-bit Arb (strong-coupling consistency check)."""
    I0 = In_arb(0, beta, terms=70)
    I_tbl = [In_arb(k, beta, terms=70) for k in range(1, 7)]
    r1 = I_tbl[0] / I0
    r2 = I_tbl[1] / I0
    z = {k: (arb(1) if k == 0 else In_arb(0, k * beta, terms=70)) for k in range(0, 7)}
    E_sinh = lambda p: sum((arb(math.comb(p, j) * ((-1) ** j)) * z[abs(p - 2 * j)] for j in range(p + 1)), arb(0)) / (2 ** p)
    E_cosh = lambda p: sum((arb(math.comb(p, j)) * z[abs(p - 2 * j)] for j in range(p + 1)), arb(0)) / (2 ** p)
    E_fe = lambda p: sum((arb(math.comb(p, j) * ((-1) ** (p - j))) * E_cosh(j) / (I0 ** j) for j in range(p + 1)), arb(0))
    L2_sq = {0: E_fe(2), 1: E_sinh(2) / (I0 ** 2)}
    L4_4 = {0: E_fe(4), 1: E_sinh(4) / (I0 ** 4)}
    L6_6 = {0: E_fe(6), 1: E_sinh(6) / (I0 ** 6)}
    A2 = L2_sq[1] / (r1 ** 2)
    rem_ratio = A2 - 2
    require(bool(rem_ratio > 0), "U(1) rem_ratio <= 0")
    tau1_L6 = (arb(20) ** (arb(1) / 6)) + rem_ratio
    L_norms = {}
    for tc in (0, 1):
        l2 = L2_sq[tc].sqrt(); l4 = L4_4[tc] ** (arb(1) / 4); l6 = L6_6[tc] ** (arb(1) / 6)
        L_norms[tc] = {2: l2, 3: (l2 ** (arb(1) / 3)) * (l4 ** (arb(2) / 3)), 4: l4,
                       5: (l4 ** (arb(2) / 5)) * (l6 ** (arb(3) / 5)), 6: l6}
    return {
        "N": 1, "z1": I0, "r": r1, "r2": r2, "A2": A2, "tau1_L6": tau1_L6,
        "g2_min": tau1_L6 if bool(tau1_L6 >= A2.sqrt()) else A2.sqrt(),
        "L2f_sq": L2_sq[0] + L2_sq[1], "Fsup": beta.exp() / I0 - 1, "L_norms": L_norms,
    }


def precompute_zN_tuples(N: int):
    n_cls = N // 2
    cnt_by_t0 = {tc: Counter() for tc in range(n_cls + 1)}
    all_keys = set()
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


def eval_attack2_arb(N_or_1: int, beta_q: str, W0_q: str, rho_q: str, rmax_q: str, mode: str = "FP"):
    ba = A(beta_q); W0 = A(W0_q); rho = A(rho_q); rmax = A(rmax_q)
    if N_or_1 == 1:
        nb = u1_exact_norms_arb(ba); N_z = 2
    else:
        nb = suN_exact_norms_arb(N_or_1, ba); N_z = N_or_1
    keys, cnt_by_t0 = precompute_zN_tuples(N_z)
    rF = nb["r"]; g2 = nb["g2_min"]; L2f_sq = nb["L2f_sq"]; L2f = L2f_sq.sqrt(); Fsup = nb["Fsup"]
    S6 = L2f_sq * (rF ** 4)
    S10 = L2f_sq * (rF ** 8)
    S11 = ((L2f * (rF ** 4)) ** 2) * Fsup
    S12 = L2f_sq * (rF ** 10)
    S14_d2 = L2f_sq * (rF ** 12)
    S14_d3 = (L2f_sq ** 2) * (rF ** 10)  # Exact from deg2_comp_sizes = (2, 4, 8)!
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
    R_pure = (12 * S6 * (W0 ** 9) + 180 * S10 * (W0 ** 15) + 198 * S11 * (W0 ** 16)
              + 240 * S12 * (W0 ** 18) + 720 * (S6 ** 2) * (W0 ** 18)
              + 3276 * S14_d2 * (W0 ** 21) + 672 * S14_d3 * (W0 ** 20)
              + 6 * u_tot * (rmax ** (arb(15) / 2)))
    rhs = (W0 - 1) if mode == "FP" else W0.log()
    return bool(km < 1) and bool(R_pure < rhs), km, R_pure, rhs



def run_section_1_su3(plant: int = 0) -> tuple[int, dict]:
    checks = 0
    mon_list, compiled = build_precompiled_schur_tables(Lmax=11, Qmax=6)
    require(len(mon_list) == 220, f"Unexpected Schur monomial count: {len(mon_list)}")
    checks += 1

    if plant == 1:
        r_bad = certify_su3_4d_simplex("6450/10000", mon_list, compiled, max_hs_splits=160, max_v_splits=400)
        certify_su3_row("6450/10000", r_bad, 1)
    if plant == 2:
        certify_su3_4d_simplex("6360/10000", mon_list, compiled, max_hs_splits=20, max_v_splits=20, force_bad_rho=True)
    if plant == 3:
        r_bad = certify_su3_4d_simplex("6950/10000", mon_list, compiled, max_hs_splits=160, max_v_splits=400)
        certify_su3_row("6950/10000", r_bad, 30)

    # 1A: Exact rational S-P_1 @ 0.6360
    r_6360 = certify_su3_4d_simplex("6360/10000", mon_list, compiled, max_hs_splits=180, max_v_splits=450)
    pure1, rgi1, runr1, geta1, cS1, cD1 = certify_su3_row(
        "6360/10000", r_6360, 1, expect_exact_g0="402404385657/405337068868"
    )
    require(r_6360["n_boxes"] == 612, f"Unexpected S-P_1 TM4 box count: {r_6360['n_boxes']}")
    require(float(rgi1.lower()) > 5.358e-5 and float(runr1.lower()) > 5.358e-5, "S-P_1@0.6360 global gap below floor")
    checks += 2

    # 1B: S-P_30 and S-P_50 @ 0.6800 (pure (H2) + SC_Lip + FULL UNRESTRICTED L^2 Langevin gap)
    r_6800 = certify_su3_4d_simplex("6800/10000", mon_list, compiled, max_hs_splits=220, max_v_splits=1400)
    pure30, rgi30, runr30, geta30, cS68, cD68 = certify_su3_row("6800/10000", r_6800, 30)
    pure50, rgi50, runr50, geta50, _, _ = certify_su3_row("6800/10000", r_6800, 50)
    require(r_6800["n_boxes"] == 1482, f"Unexpected 0.6800 TM4 box count: {r_6800['n_boxes']}")
    require(pure50["full_deg_profile"].get((8, 24)) == 47 and pure50["full_deg_profile"].get((4, 26)) == 92,
            f"Unexpected S-P_50 full degree profile: {pure50['full_deg_profile']}")
    require(8 * cS68 + 24 * cD68 == fmpq(9290896, 10_000_000), "S-P_50 exact full norm mismatch")
    require(8 * cS68 + 26 * cD68 == fmpq(9566932, 10_000_000), "S-P_50 envelope full norm mismatch")
    require(float(pure50["gamma_arb"].upper()) < 0.980858 and float(geta50.upper()) < 0.986749,
            "S-P_50@0.6800 contraction margin unexpected")
    require(float(rgi50.lower()) > 3.937e-5 and float(runr50.lower()) > 4.947e-6,
            "S-P_50@0.6800 Langevin gap below floor")
    checks += 4

    res = {
        "6360": {
            "n_boxes": r_6360["n_boxes"], "HS": r_6360["HS"], "V18": r_6360["V18"], "Kl": r_6360["Kl"],
            "cS_q": cS1, "cD_q": cD1, "SP1": (pure1, rgi1, runr1, geta1),
        },
        "6800": {
            "n_boxes": r_6800["n_boxes"], "HS": r_6800["HS"], "V18": r_6800["V18"], "Kl": r_6800["Kl"],
            "cS_q": cS68, "cD_q": cD68,
            "SP30": (pure30, rgi30, runr30, geta30),
            "SP50": (pure50, rgi50, runr50, geta50),
        },
    }
    def _fmt_ub6(x: arb) -> str:
        v = math.ceil(float(x.upper()) * 1_000_000) / 1_000_000
        return f"{v:.6f}"

    def _fmt_lb_sci(x: arb) -> str:
        val = float(x.lower())
        exp = math.floor(math.log10(val))
        mant = math.floor((val / (10 ** exp)) * 1000) / 1000
        return f"{mant:.3f}e{exp:+03d}"

    print(f"  [Sec 1 SU(3)] PASS: S-P_1@0.6360 G0<={_fmt_ub6(pure1['gamma_arb'])} SC<={_fmt_ub6(geta1)} unrGap>={_fmt_lb_sci(runr1)} | "
          f"S-P_30@0.6800 G0<={_fmt_ub6(pure30['gamma_arb'])} SC<={_fmt_ub6(geta30)} | "
          f"S-P_50@0.6800 G0<={_fmt_ub6(pure50['gamma_arb'])} SC<={_fmt_ub6(geta50)} GI>={_fmt_lb_sci(rgi50)} UNR>={_fmt_lb_sci(runr50)}")
    return checks, res


def run_section_2_su2(plant: int = 0) -> tuple[int, dict]:
    checks = 0
    # 2A: Exact bare multi-link DS per-incidence ceilings on 4D Wilson lattice (zero interior vertices)
    require(Q(4, 16) == Q(1, 4) and Q(4, 15) < Q(3, 10) and Q(4, 12) == Q(1, 3) and Q(4, 9) < Q(1, 2),
            "Bare multi-link DS incidence ceilings invalid")
    checks += 1

    if plant == 4:
        cp_bad = compute_su2_couplings("4750/10000")
        r_bad = certify_SE_block("V13", cp_bad["c_W_q"], cp_bad["c_rels_q"], use_exact_fmpq=True)
        require(r_bad["ok"], f"PLANT 4 REJECTED: V13@0.4750 Gamma_0={float(r_bad['Gamma_0_arb'].upper()):.6f} >= 1")
    if plant == 5:
        cp_bad = compute_su2_couplings("5100/10000")
        r_bad = certify_SE_block("SE_P50", cp_bad["c_W_q"], cp_bad["c_rels_q"], use_exact_fmpq=False)
        require(r_bad["ok"], f"PLANT 5 REJECTED: SE_P50@0.5100 Gamma_0={float(r_bad['Gamma_0_arb'].upper()):.6f} >= 1")
    if plant == 6:
        cp_p10 = compute_su2_couplings("5037/10000")
        r_p10 = certify_SE_block("SE_P10", cp_p10["c_W_q"], cp_p10["c_rels_q"], use_exact_fmpq=True)
        require(bool(r_p10["mint_full_arb"] < 1),
                f"PLANT 6 REJECTED: SE_P10 full ||M_int||_1={float(r_p10['mint_full_arb'].mid()):.5f} > 1")
    if plant == 7:
        compute_su2_couplings("4682/10000", plant_bad_box=True)

    pw_specs = [
        ("V13",     "4682/10000", True,  True,  "4260217081702/4263164920591"),
        ("V2",      "4706/10000", True,  True,  "200072989264057480267/200099940810151260931"),
        ("SE_P10",  "5037/10000", True,  False, None),
        ("SE_P20",  "5057/10000", False, False, None),
        ("SE_P50",  "5069/10000", False, False, None),
        ("SE_P80",  "5072/10000", False, False, None),
        ("SE_P100", "5073/10000", False, False, None),
    ]
    res_pure = {}
    for blk_nm, bq, use_ex, expect_full_lt1, exact_g0 in pw_specs:
        cp = compute_su2_couplings(bq)
        mres = certify_SE_block(blk_nm, cp["c_W_q"], cp["c_rels_q"], use_exact_fmpq=use_ex)
        require(mres["ok"] and bool(mres["mint_pool_arb"] < 1), f"SU(2) pure failed on {blk_nm}@{bq}")
        if exact_g0 is not None:
            require(mres["Gamma_0_q"] == exact_g0, f"SU(2) exact {blk_nm} mismatch: {mres['Gamma_0_q']} != {exact_g0}")
        if expect_full_lt1:
            require(bool(mres["mint_full_arb"] < 1), f"Expected full < 1 on {blk_nm}")
        else:
            require(bool(mres["mint_full_arb"] > 1), f"Expected full > 1 on {blk_nm}")
        b = A(bq)
        gam7 = (arb(2) + arb(10).sqrt()) * b / 4
        rho7 = 3 * (1 - gam7)
        tr8 = 8 * rho7 + 3
        rho8 = (tr8 - (tr8 * tr8 - 12 * rho7).sqrt()) / 2
        lam_ab = 4 * arb(3).sqrt() * b
        a2s_q = upper_fmpq(cp["a_two_stars"], 10_000_000)
        rho1_SE = 3 * (-2 * arb(a2s_q)).exp()
        g0 = mres["Gamma_0_arb"]; smax = mres["s_max_arb"]; mint = mres["mint_pool_arb"]
        r_gi = two_scale_global_gap_arb(rho7, (1 - g0) * rho1_SE / smax, lam_ab)
        r_r8 = two_scale_global_gap_arb(rho8, (1 - g0) * rho1_SE * (1 - mint), lam_ab)
        omE = omega_E_arb(b)
        rho_SE_HS = (1 - g0) * 3 * (-(2 * b * mres["N_P_typeB"] + omE * mres["N_Vcode_stars"])).exp()
        r_hs_unr = two_scale_global_gap_arb(rho8, rho_SE_HS, lam_ab)
        require(bool(r_gi > 0) and bool(r_r8 > 0) and bool(r_hs_unr > 0), f"SU(2) Langevin gap <= 0 on {blk_nm}@{bq}")
        res_pure[blk_nm] = {
            "beta": bq, "cp": cp, "mres": mres, "r_gi": r_gi, "r_r8": r_r8, "r_hs_unr": r_hs_unr,
        }
        checks += 1

    # 2C: Full unbounded-polymer SC_Lip(1/1000, 1/1000, log 4)
    eps = A("1/1000"); L_lip = A("1/1000"); kappa = arb(4).log(); eta = A("1/100000"); sigma = A("1/4")
    a_star = eps * (-4 * kappa).exp()
    B0 = certify_branching_B_arb(eps, kappa, arb(0), 4)
    a_poly = eps * (-4 * kappa).exp() + 2 * B0 + (1 + B0) * (1 + B0).log()
    B_int = certify_branching_B_arb(eps, kappa, sigma, 4); al_int = kappa - sigma - B_int - (1 + B_int).log()
    B_out = certify_branching_B_arb(eps, kappa, eta + sigma, 4); al_out = kappa - (eta + sigma) - B_out - (1 + B_out).log()
    res_sc = {}
    for blk_nm, bq in [("SE_P50", "5064/10000"), ("SE_P80", "5067/10000"), ("SE_P100", "5068/10000")]:
        beta = A(bq)
        L_eff_int = omega_SE_int_exact_arb(kappa, 4) * L_lip + (arb(36) / (arb(1).exp() * sigma)) * (a_star.exp() * L_lip * (-4 * al_int).exp() + 2 * beta * B_int)
        L_eff_out = omega_SE_out_exact_arb(kappa, eta, 4) * L_lip + (arb(36) * (4 * eta).exp() / (arb(1).exp() * sigma)) * (a_star.exp() * L_lip * (-4 * al_out).exp() + 2 * beta * B_out)
        cp = compute_su2_couplings(bq, a_extra=a_poly)
        r_blk = certify_SE_block(blk_nm, cp["c_W_q"], cp["c_rels_q"], use_exact_fmpq=False)
        require(r_blk["ok"], f"SU(2) SC_Lip pure-S failed on {blk_nm}@{bq}")
        gp = r_blk["Gamma_0_arb"]; smax = r_blk["s_max_arb"]
        lam_poly = cp["a_tot"].exp() / arb(3).sqrt()
        den = 1 - lam_poly * L_eff_int * smax
        require(bool(den > 0), f"SU(2) SC_Lip den <= 0 on {blk_nm}@{bq}")
        G_eta = ((r_blk["max_dt"] * eta).exp() * (gp + lam_poly * L_eff_out * smax)) / den
        require(bool(G_eta < 1), f"SU(2) SC_Lip failed on {blk_nm}@{bq}: G_eta={float(G_eta.upper()):.6f}")
        res_sc[blk_nm] = {"beta": bq, "G_eta": G_eta}
        checks += 1

    def _fmt_ub6_s2(x: arb) -> str:
        return f"{math.ceil(float(x.upper()) * 1_000_000) / 1_000_000:.6f}"

    def _fmt_lb_sci_s2(x: arb) -> str:
        val = float(x.lower())
        exp = math.floor(math.log10(val))
        mant = math.floor((val / (10 ** exp)) * 1000) / 1000
        return f"{mant:.3f}e{exp:+03d}"

    print(f"  [Sec 2 SU(2)] PASS: V13@0.4682 V2@0.4706 SE_P20@0.5057 SE_P50@0.5069(SC 0.5064:{_fmt_ub6_s2(res_sc['SE_P50']['G_eta'])}) "
          f"SE_P100@0.5073(G0<={_fmt_ub6_s2(res_pure['SE_P100']['mres']['Gamma_0_arb'])}, GI>={_fmt_lb_sci_s2(res_pure['SE_P100']['r_gi'])}, SC 0.5068:{_fmt_ub6_s2(res_sc['SE_P100']['G_eta'])})")
    return checks, {"pure": res_pure, "sc": res_sc}


def run_section_3_attack2(plant: int = 0, full_dfs14: bool = False) -> tuple[int, dict]:
    checks = 0
    max_n = 14 if full_dfs14 else 12
    counts, stats = run_closed_surface_dfs(max_nP=max_n)
    expected_12 = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 4, 7: 0, 8: 0, 9: 0, 10: 60, 11: 66, 12: 320}
    for k, exp_v in expected_12.items():
        require(counts[k] == exp_v, f"DFS c({k})={counts[k]} != {exp_v}")
    require(stats[11][(20, 3, 4, (1, 5, 5))] == 66, "nP=11 component breakdown mismatch")
    require(stats[12][(24, 2, 0, (12,))] == 80 and stats[12][(23, 4, 0, (6, 6))] == 240, "nP=12 breakdown mismatch")
    if full_dfs14:
        require(counts[13] == 0 and counts[14] == 1316, f"DFS c(13..14) mismatch: {counts[13]}, {counts[14]}")
        require(stats[14][(28, 2, 0, (14,))] == 1092 and stats[14][(25, 3, 6, (2, 4, 8))] == 224, "nP=14 breakdown mismatch")
    checks += 2

    if plant == 8:
        ok_bad, km_b, Rp_b, rhs_b = eval_attack2_arb(3, "4570/10000", "1056/1000", "921/1000", "671/1000", mode="KP")
        require(ok_bad, f"PLANT 8 REJECTED: SU(3) KP fails at FP threshold 0.4570 (R/rhs={float((Rp_b/rhs_b).upper()):.5f} > 1)")

    # Confirm SU(3) KP fails at 0.4570 live in standard run as well
    ok_kp_fail, _, Rp_kf, rhs_kf = eval_attack2_arb(3, "4570/10000", "1056/1000", "921/1000", "671/1000", mode="KP")
    require((not ok_kp_fail) and float((Rp_kf / rhs_kf).lower()) > 1.027294, "SU(3) KP@0.4570 expected failure ratio > 1.027294")

    a2_specs = [
        ("U(1) KP",  1, "1616/10000", "1051/1000", "900/1000", "661/1000", "KP"),
        ("U(1) FP",  1, "1618/10000", "1053/1000", "898/1000", "665/1000", "FP"),
        ("SU(2) KP", 2, "2337/10000", "1050/1000", "905/1000", "665/1000", "KP"),
        ("SU(2) FP", 2, "2343/10000", "1054/1000", "906/1000", "677/1000", "FP"),
        ("SU(3) KP", 3, "4566/10000", "1050/1000", "920/1000", "655/1000", "KP"),
        ("SU(3) FP", 3, "4570/10000", "1056/1000", "921/1000", "671/1000", "FP"),
        ("SU(4) KP", 4, "6888/10000", "1052/1000", "928/1000", "667/1000", "KP"),
        ("SU(4) FP", 4, "6905/10000", "1048/1000", "917/1000", "647/1000", "FP"),
    ]
    a2_res = {}
    for nm, N1, bq, wq, rq, rmq, md in a2_specs:
        ok, km, Rp, rhs = eval_attack2_arb(N1, bq, wq, rq, rmq, mode=md)
        require(ok, f"Attack 2 {nm}@{bq} failed: kraft={float(km.upper()):.6f}, R/rhs={float((Rp/rhs).upper()):.6f}")
        a2_res[nm] = {"km": km, "Rp": Rp, "rhs": rhs, "ratio": Rp / rhs}
        checks += 1

    dfs_tag = "c(6..14) prune-free live (c(13)=0, c(14)=1316)" if full_dfs14 else "c(6..12) prune-free live"
    print(f"  [Sec 3 Cluster] PASS: {dfs_tag}; 256-bit Arb FP > KP: "
          f"U(1) 0.1618>0.1616 | SU(2) 0.2343>0.2337 | SU(3) 0.4570>0.4566 | SU(4) 0.6905>0.6888")
    return checks, a2_res


def run_section_4_axial_and_u1(plant: int = 0) -> tuple[int, dict]:
    checks = 0
    L = 6
    fixed = {(v, 0) for v in itertools.product(range(L), repeat=4) if v[0] < L - 1}
    counts = {}
    for nm, e in [("spatial_bulk", ((2, 0, 0, 0), 1)),
                  ("spatial_wrap", ((0, 0, 0, 0), 1)),
                  ("temporal_wrap", ((L - 1, 0, 0, 0), 0))]:
        mult = sum(1 for p in plaquettes_of_edge(e, L) for pe in p if pe != e and pe not in fixed)
        counts[nm] = mult
    if plant == 9:
        require(counts["temporal_wrap"] <= 14, f"PLANT 9 REJECTED: periodic temporal_wrap has {counts['temporal_wrap']} != <= 14")
    require(counts["spatial_bulk"] == 14 and counts["spatial_wrap"] == 16 and counts["temporal_wrap"] == 18,
            f"Axial-gauge counts mismatch: {counts}")
    checks += 1

    beta_c_u1 = A("101/100")
    safe_cap = A("45/100")
    u1_bounds = {
        "ThmD_BE_strict":     arb(0),
        "ThmD_SP30_idealL1":  A("1318/10000"),
        "ThmE_SE50_W_geo":    (A("161165/1000000") * arb.pi()) / 2,
        "ThmE_SE50_W_chord":  (A("161165/1000000") * 3 * arb.pi()) / 4,
        "Bare_2link_geo":     arb.pi() / 32,
        "Bare_4link_geo":     arb.pi() / 30,
        "Bare_2link_chord":   3 * arb.pi() / 64,
        "Bare_4link_chord":   3 * arb.pi() / 60,
        "Attack2_FP_U1":      A("1618/10000"),
    }
    if plant == 10:
        u1_bounds["Planted_Bogus_Bound"] = A("102/100")
    b_u1 = A("1400/10000")
    eu_u1 = In_arb(1, 6 * b_u1, terms=70) / In_arb(0, 6 * b_u1, terms=70)
    hd_u1 = b_u1 * b_u1 / 2
    hs_u1 = b_u1 * eu_u1 + hd_u1
    kl_u1 = 1 - 6 * hs_u1
    require(bool(kl_u1 > 0), "U(1) Kl unexpected")
    r_u1_fail = certify_stube_arb(30, upper_fmpq(hs_u1 / kl_u1, 10_000_000), upper_fmpq(hd_u1 / kl_u1, 10_000_000))
    require(not r_u1_fail["ok"], "U(1) idealized S-P_30 should fail at 0.1400")

    for nm, val in u1_bounds.items():
        require(bool(val < beta_c_u1), f"PLANT 10 / U(1) CONSISTENCY BREACH on {nm}: {float(val.upper()):.6f} >= 1.01")
        require(bool(val < safe_cap), f"U(1) bound {nm}={float(val.upper()):.6f} exceeded 0.45 cap")
        checks += 1

    print("  [Sec 4 Axial & U(1)] PASS: periodic L=6 axial=14/16/18 | ALL 9 U(1) consistency bounds <= 0.3798 < 0.45 << 1.01")
    return checks, u1_bounds


# =============================================================================
# SECTION 5: COMPUTED <-> LEAN <-> MANUSCRIPT STRUCTURED PARITY GATE
# =============================================================================
def _extract_lean_int(lean_src: str, thm_name: str, var_name: str) -> int:
    m_thm = re.search(rf"theorem\s+{re.escape(thm_name)}\b(.*?):=\s*by", lean_src, re.S)
    require(m_thm is not None, f"Missing Lean theorem {thm_name}")
    m_var = re.search(rf"let\s+{re.escape(var_name)}\s*:\s*Int\s*:=\s*(\d+)", m_thm.group(1))
    require(m_var is not None, f"Missing Lean let {var_name} in {thm_name}")
    return int(m_var.group(1))


def _check_ub_str(disp: str, val_arb: arb, tol: float, label: str) -> None:
    require(val_arb.is_finite(), f"Non-finite Arb enclosure on {label}")
    d_val = float(disp)
    u_val = float(val_arb.upper())
    require(math.isfinite(u_val) and d_val >= u_val and (d_val - u_val) <= tol,
            f"Outward upper bound parity failed on {label}: displayed={disp}, arb_upper={u_val:.10f}")


def _check_lb_str(disp: str, val_arb: arb, tol: float, label: str) -> None:
    require(val_arb.is_finite(), f"Non-finite Arb enclosure on {label}")
    d_val = float(disp)
    l_val = float(val_arb.lower())
    require(math.isfinite(l_val) and d_val <= l_val and (l_val - d_val) <= tol,
            f"Outward lower bound parity failed on {label}: displayed={disp}, arb_lower={l_val:.10f}")


def verify_lean_and_manuscript_parity(su3_res: dict, su2_res: dict, a2_res: dict, u1_res: dict) -> None:
    # 1. Computed <-> Lean exact integer parity
    lean_src = (LEAN_DIR / "YMStrongEndCertified.lean").read_text(encoding="utf-8")
    D = 10_000_000

    cS1_l = _extract_lean_int(lean_src, "su3_SP1_6x6_rational_contraction_cert_06360", "cS")
    cD1_l = _extract_lean_int(lean_src, "su3_SP1_6x6_rational_contraction_cert_06360", "cD")
    require(fmpq(cS1_l, D) == su3_res["6360"]["cS_q"] and fmpq(cD1_l, D) == su3_res["6360"]["cD_q"],
            "Lean S-P_1@0.6360 cS/cD differs from live Arb TM4")
    require("402404385657" in lean_src and "405337068868" in lean_src,
            "Lean S-P_1@0.6360 exact Gamma_0 fraction missing")

    cS68_l = _extract_lean_int(lean_src, "su3_SP50_06800_full_block_norm_and_curvature_cert", "cS")
    cD68_l = _extract_lean_int(lean_src, "su3_SP50_06800_full_block_norm_and_curvature_cert", "cD")
    require(fmpq(cS68_l, D) == su3_res["6800"]["cS_q"] and fmpq(cD68_l, D) == su3_res["6800"]["cD_q"],
            "Lean S-P_50@0.6800 cS/cD differs from live Arb TM4")

    cp_v13 = su2_res["pure"]["V13"]["cp"]
    require(fmpq(_extract_lean_int(lean_src, "su2_V13_6x6_rational_contraction_cert_04682", "cW"), D) == cp_v13["c_W_q"],
            "Lean V13 cW differs from live Arb")
    cp_v2 = su2_res["pure"]["V2"]["cp"]
    require(fmpq(_extract_lean_int(lean_src, "su2_V2_8x8_rational_contraction_cert_04706", "cW"), D) == cp_v2["c_W_q"],
            "Lean V2 cW differs from live Arb")

    # 2. Structured MANUSCRIPT.md headline-value & table parity (rejects 0.6800 -> 0.6801 + re-sign)
    ms = (ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
    ms_lines = ms.splitlines()
    require(len(ms_lines) > 300, "MANUSCRIPT.md unexpectedly short")

    # 2a. Title exact headline thresholds
    title = ms_lines[0]
    require(title.startswith("# ") and "0.6800" in title and "0.5073" in title,
            f"MANUSCRIPT.md title missing exact 0.6800 or 0.5073: {title}")

    # 2b. Global regex guards preventing partial mutation anywhere in MANUSCRIPT.md
    for m in re.finditer(r"\\beta_W\s*=\s*(0\.68\d\d)", ms):
        require(m.group(1) == "0.6800", f"Mutated SU(3) headline beta_W in MANUSCRIPT.md: {m.group(1)}")
    for m in re.finditer(r"\\beta_W\s*=\s*(0\.507\d)", ms):
        require(m.group(1) == "0.5073", f"Mutated SU(2) headline beta_W in MANUSCRIPT.md: {m.group(1)}")
    for m in re.finditer(r"0\.68\d\d", ms):
        require(m.group(0) in ("0.6800", "0.6888"),
                f"Unexpected 0.68xx value in MANUSCRIPT.md: {m.group(0)}")
    for m in re.finditer(r"0\.507\d", ms):
        require(m.group(0) in ("0.5070", "0.5072", "0.5073"),
                f"Unexpected 0.507x value in MANUSCRIPT.md: {m.group(0)}")

    # 2c. Section 2.5 SU(3) table exact structured parsing + outward rounding checks
    def find_row(prefix: str, expected_cols: int) -> list[str]:
        hits = [ln for ln in ms_lines if ln.startswith(prefix)]
        require(len(hits) == 1, f"Expected exactly 1 MANUSCRIPT.md table row starting with {prefix!r}, found {len(hits)}")
        cells = [c.strip() for c in hits[0].strip("|").split("|")]
        require(len(cells) == expected_cols, f"Row {prefix!r} column count {len(cells)} != {expected_cols}")
        return cells

    row_sp1 = find_row("| **`0.6360`** | `612` |", 10)
    require("402404385657 / 405337068868" in row_sp1[4], "Sec 2.5 S-P_1 exact fraction missing")
    p1, rgi1, runr1, geta1 = su3_res["6360"]["SP1"]
    _check_ub_str(re.search(r"`(0\.\d+)`", row_sp1[4]).group(1), p1["gamma_arb"], 2e-6, "S-P_1 Gamma_0")
    _check_ub_str(re.search(r"`(0\.\d+)`", row_sp1[5]).group(1), geta1, 2e-6, "S-P_1 SC_Lip")
    _check_lb_str(re.search(r"`([0-9.e-]+)`", row_sp1[7]).group(1), rgi1, 2e-7, "S-P_1 GI gap")
    _check_lb_str(re.search(r"`([0-9.e-]+)`", row_sp1[8]).group(1), runr1, 2e-7, "S-P_1 unr gap")

    for blk_tag, blk_key in [("`S-P_{30}`", "SP30"), ("`S-P_{50}`", "SP50")]:
        hits = [ln for ln in ms_lines if ln.startswith("| **`0.6800`** | `1,482` |") and blk_tag in ln]
        require(len(hits) == 1, f"Sec 2.5 row missing for 0.6800 {blk_tag}")
        cells = [c.strip() for c in hits[0].strip("|").split("|")]
        require(len(cells) == 10, f"Sec 2.5 column count invalid for {blk_tag}")
        pb, rgib, runrb, getab = su3_res["6800"][blk_key]
        _check_ub_str(re.search(r"`(0\.\d+)`", cells[4]).group(1), pb["gamma_arb"], 2e-6, f"{blk_tag} Gamma_0")
        _check_ub_str(re.search(r"`(0\.\d+)`", cells[5]).group(1), getab, 2e-6, f"{blk_tag} SC_Lip")
        _check_lb_str(re.search(r"`([0-9.e-]+)`", cells[7]).group(1), rgib, 2e-7, f"{blk_tag} GI gap")
        _check_lb_str(re.search(r"`([0-9.e-]+)`", cells[8]).group(1), runrb, 2e-8, f"{blk_tag} unr gap")

    # 2d. Section 3.3 SU(2) SE-P_100, V_13, V_2 rows
    row_v13 = find_row("| **`V_{1,3}` (`6x6`)** | **`0.4682`** |", 8)
    require("4260217081702 / 4263164920591" in row_v13[2], "Sec 3.3 V13 exact fraction missing")
    _check_lb_str(re.search(r"`([0-9.e-]+)`", row_v13[5]).group(1), su2_res["pure"]["V13"]["r_gi"], 2e-7, "V13 GI gap")
    _check_lb_str(re.search(r"`([0-9.e-]+)`", row_v13[6]).group(1), su2_res["pure"]["V13"]["r_r8"], 2e-8, "V13 unr gap")

    row_v2 = find_row("| **`V_2` (`8x8`)** | **`0.4706`** |", 8)
    require("200072989264057480267 / 200099940810151260931" in row_v2[2], "Sec 3.3 V2 exact fraction missing")
    _check_lb_str(re.search(r"`([0-9.e-]+)`", row_v2[5]).group(1), su2_res["pure"]["V2"]["r_gi"], 2e-7, "V2 GI gap")
    _check_lb_str(re.search(r"`([0-9.e-]+)`", row_v2[6]).group(1), su2_res["pure"]["V2"]["r_r8"], 2e-8, "V2 unr gap")

    row_se100 = find_row("| **`SE-P_{100}` (`502x502`)** | **`0.5073`**", 8)
    _check_ub_str(re.search(r"`(0\.\d+)`", row_se100[2]).group(1), su2_res["pure"]["SE_P100"]["mres"]["Gamma_0_arb"], 2e-6, "SE_P100 Gamma_0")
    require("**`0.5068`**" in row_se100[3], "Sec 3.3 SE_P100 SC_Lip beta missing")
    _check_ub_str(re.findall(r"`(0\.\d+)`", row_se100[3])[1], su2_res["sc"]["SE_P100"]["G_eta"], 2e-6, "SE_P100 SC_Lip G_eta")
    _check_lb_str(re.search(r"`([0-9.e-]+)`", row_se100[5]).group(1), su2_res["pure"]["SE_P100"]["r_gi"], 2e-7, "SE_P100 GI gap")
    _check_lb_str(re.search(r"`([0-9.e-]+)`", row_se100[6]).group(1), su2_res["pure"]["SE_P100"]["r_r8"], 2e-8, "SE_P100 r8 gap")

    # 2e. Section 4.1-4.2 Attack 2 FP/KP rows & c(14)=1316 + Section 5.1 U(1) + Section 6 counts
    for grp, md, bstr in [
        ("U(1)", "KP", "0.1616"), ("U(1)", "FP", "0.1618"),
        ("SU(2)", "KP", "0.2337"), ("SU(2)", "FP", "0.2343"),
        ("SU(3)", "KP", "0.4566"), ("SU(3)", "FP", "0.4570"),
        ("SU(4)", "KP", "0.6888"), ("SU(4)", "FP", "0.6905"),
    ]:
        key = f"{grp} {md}"
        hits = [ln for ln in ms_lines if ln.startswith(f"| **`{grp}`**") and f"`{md}`" in ln and f"`{bstr}`" in ln]
        require(len(hits) == 1, f"Sec 4.2 Attack 2 row missing for {key} @ {bstr}")
        cells = [c.strip() for c in hits[0].strip("|").split("|")]
        _check_ub_str(re.search(r"`(0\.\d+)`", cells[4]).group(1), a2_res[key]["km"], 2e-6, f"{key} kraft")
        _check_ub_str(re.search(r"`(0\.\d+)`", cells[6]).group(1), a2_res[key]["ratio"], 2e-6, f"{key} ratio")

    required_phrases = [
        "`1,482` adaptive boxes",
        "`612` boxes",
        "8 c_S + 24 c_D = 9290896 / 10^7 = 0.9290896 < 1",
        "8 c_S + 26 c_D = 9566932 / 10^7 = 0.9566932 < 1",
        "c(13) = 0",
        "c(14) = 1316",
        "1092 × (28, 2, 0, (14,))",
        "224 × (25, 3, 6, (2, 4, 8))",
        "**`14`** active neighbors",
        "**`16`** active neighbors",
        "**`18`** active neighbors",
        "`<= 0.3798 < 0.45 << 1.01`",
        "`12/12` target declarations (`18` constants: `7` Part A all-quantified algebraic theorems + `5` Part B rational linear-algebra & arithmetic certificates)",
        "`10/10` rejected, `exit = 1`",
        "`4/4` refuted, `exit != 0`",
    ]
    for phr in required_phrases:
        require(phr in ms, f"Required verified phrase missing from MANUSCRIPT.md: {phr}")
    # Confirm no stray factor-2 typo in H_D formula
    require(r"H_D \le 2" not in ms and r"2\gamma_W^2 \sup" not in ms,
            "Spurious factor of 2 detected in H_D formula in MANUSCRIPT.md")
    print("  [Sec 5 Parity] PASS: Computed <-> Lean <-> MANUSCRIPT.md exact outward-rounded parity verified")


# =============================================================================
# SECTION 6: ISOLATED PLANTED NEGATIVE CONTROLS (10/10 REJECTED WITH EXIT = 1)
# =============================================================================
PLANT_EXPECTED_SUBSTR = {
    1: "SU(3) pure S-P_1@6450/10000 failed",
    2: "PLANT 2 REJECTED",
    3: "SU(3) pure S-P_30@6950/10000 failed",
    4: "PLANT 4 REJECTED",
    5: "PLANT 5 REJECTED",
    6: "PLANT 6 REJECTED",
    7: "PLANT 7",
    8: "PLANT 8 REJECTED",
    9: "PLANT 9 REJECTED",
    10: "PLANT 10",
}


def run_section_6_planted() -> int:
    script_path = os.path.abspath(__file__)
    for pid in range(1, 11):
        cmd = [sys.executable, "-B", "-O", "-I", script_path, "--plant", str(pid)]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
        require(
            proc.returncode == 1,
            f"Planted control #{pid} exited with {proc.returncode} (expected 1)! stdout={proc.stdout} stderr={proc.stderr}",
        )
        require(
            PLANT_EXPECTED_SUBSTR[pid] in proc.stderr,
            f"Planted control #{pid} failed with unexpected message: {proc.stderr}",
        )
    print("  [Sec 6 Planted Python] PASS: 10/10 isolated `python -O -I` planted controls rejected at exact labeled checks (exit = 1)")
    return 10


# =============================================================================
# SECTION 7: PINNED LEAN 4.34.1 COMPILE, trustLevel=0 REPLAY, & 4 PLANTED CONTROLS
# =============================================================================
def locate_lean_4341(explicit: str | None) -> tuple[str, str]:
    candidates: list[Path] = []
    if explicit:
        candidates.append(Path(explicit))
    if os.environ.get("LEAN_BIN"):
        candidates.append(Path(os.environ["LEAN_BIN"]))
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
        if proc.returncode == 0 and EXPECTED_LEAN_VERSION in ver:
            return cstr, ver
    raise VerificationError(f"Pinned Lean {EXPECTED_LEAN_VERSION} executable not found (pass --lean or set LEAN_BIN)")


def verify_lean_4341(explicit_lean: str | None) -> None:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    print(f"  [Sec 7 Lean] LEAN_VERSION_OK ({ver_str})")

    with tempfile.TemporaryDirectory(prefix="gcy_p66_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in ("YMStrongEndCertified.lean", "YMStrongEndCertified_planted_fail.lean", "CheckReplay.lean"):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)

        comp = subprocess.run(
            [lean_bin, "-R", str(tmp), "-DwarningAsError=true",
             "-o", str(tmp / "YMStrongEndCertified.olean"),
             str(tmp / "YMStrongEndCertified.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
        require((comp.stdout + comp.stderr).strip() == "",
                f"Lean compile emitted unexpected warnings/output: {comp.stdout}\n{comp.stderr}")
        print("  [Sec 7 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings)")

        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "YMStrongEndCertified", *LEAN_TARGETS],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Unexpected Classical.choice -- {rep.stdout}")
        require("Quot.sound" not in rep.stdout, f"Unexpected Quot.sound -- {rep.stdout}")

        decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")
        empty_cnt = 0
        propext_cnt = 0
        for dl in decl_lines:
            parts = dl.split()
            decl_name = parts[1]
            if dl.endswith("axioms=[]"):
                empty_cnt += 1
            elif dl.endswith("axioms=[propext]"):
                require(decl_name not in LEAN_TARGETS_EMPTY_AXIOMS,
                        f"Expected strictly axioms=[] on {decl_name}, got: {dl}")
                propext_cnt += 1
            else:
                raise VerificationError(f"Unexpected axiom set on {dl}")
        require(empty_cnt == 6 and propext_cnt == 6,
                f"Unexpected axiom breakdown: empty={empty_cnt}, propext={propext_cnt}")

        replay_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK -- {rep.stdout}")
        rl = replay_lines[0]
        require("constants=18" in rl and "targets=12" in rl and "classicalChoice=0" in rl and "trustLevel=0" in rl,
                f"Unexpected replay summary: {rl}")
        print(f"  [Sec 7 Lean] {rl} (6 axioms=[], 6 axioms=[propext], 0 Quot.sound)")

        plant = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "YMStrongEndCertified_planted_fail.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(plant.returncode != 0, "Planted Lean controls unexpectedly compiled with exit 0")
        p_out = plant.stdout + "\n" + plant.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(refuted == 4, f"Expected 4/4 planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        print(f"  [Sec 7 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (4/4 refuted, exit={plant.returncode})")


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert offline verifier for gcy-p66-ym-su3-06800-strong-end-v1."
    )
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..10")
    ap.add_argument("--full-dfs14", action="store_true", help="Also replay full prune-free n_P=14 4D DFS live")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation/replay stage")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning planted Python subprocesses")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary")
    args = ap.parse_args()

    t0 = time.time()
    try:
        if args.plant != 0:
            p = args.plant
            if p in (1, 2, 3):
                run_section_1_su3(plant=p)
            elif p in (4, 5, 6, 7):
                run_section_2_su2(plant=p)
            elif p == 8:
                run_section_3_attack2(plant=p)
            elif p in (9, 10):
                run_section_4_axial_and_u1(plant=p)
            else:
                raise VerificationError(f"Unknown plant id: {p}")
            sys.stderr.write(f"ERROR: Planted control {p} unexpectedly succeeded!\n")
            return 2

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p66-ym-su3-06800-strong-end-v1 ({mode})")
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256()
        print(f"  [Sec 0 Integrity] PASS: AST_ASSERTS=0 | exact 8 bundle files | SHA256_OK ({n_sealed}/{n_sealed} sealed)")

        total = 0
        c1, su3_res = run_section_1_su3(plant=0); total += c1
        c2, su2_res = run_section_2_su2(plant=0); total += c2
        c3, a2_res = run_section_3_attack2(plant=0, full_dfs14=args.full_dfs14); total += c3
        c4, u1_res = run_section_4_axial_and_u1(plant=0); total += c4
        verify_lean_and_manuscript_parity(su3_res, su2_res, a2_res, u1_res); total += 1

        if not args.skip_planted:
            total += run_section_6_planted()

        if args.skip_lean:
            print(f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; checks={total} elapsed={time.time()-t0:.2f}s optimize_flag={int(not __debug__)})")
            return 0

        verify_lean_4341(args.lean)
        print(f"ALL_BUNDLE_CHECKS_PASSED (checks={total} elapsed={time.time()-t0:.2f}s optimize_flag={int(not __debug__)})")
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
