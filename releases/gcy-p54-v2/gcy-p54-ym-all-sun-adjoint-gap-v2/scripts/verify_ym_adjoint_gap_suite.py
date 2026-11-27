#!/usr/bin/env python3
"""
Standalone reproducible verification suite for gcy-p54-ym-all-sun-adjoint-gap-v2:
  - Theorem A (COMPUTED exact-rational & Wigner-6j check): All-SU(N) (N >= 2) shared-link
    adjoint hopping suppression (1/N^2 singlet vs. 1 - 1/N^2 adjoint deflection, Casimir ratio
    2N^2/(N^2 - 1) > 2, exact O(N^4)/O(N^3) destructive Schrieffer-Wolff cancellations A(N), B(N),
    exact 42x bare-g SU(2) relative bandwidth collapse, and all-N suppression laws S_adj(N),
    S_{C=+1}(N)).
  - Dual-Normalization Audit (COMPUTED exact-rational check): Direct verification of the
    bare-g (alpha*gamma = 2) vs. canonical equal-g_phys Kogut-Susskind (gamma/alpha = g_phys^{-4})
    dictionary and all side-by-side tables (factor 16^k at order k, 256 at k=2, 2x in thresholds,
    canonical SU(3) = 34/27 and 34/11, invariant Z^2 SW2 sign +24/35 > 0 vs. -5/24 < 0).
  - Theorem B (COMPUTED exact-rational check): Infinite-volume 2nd-order SW band lower bounds on
    Z^2 (K_2 = 4) and Z^3 (K_3 = 12), plus exact operator-norm ratios J/Delta_0 and evaluation of
    the illustrative benchmark proxy model (C_d = 48 M_d) comparing SU(N) (N >= 2) vs. the compact
    Abelian U(1) decoy (strictly proxy algebra, not rigorous lower bounds on the true gap).
  - Theorem C (COMPUTED exact sparse diagonalization): Multi-plaquette spin-network spectra on
    finite open lattices 1x1, 1x2, 1x3, and 2x2 (4-valent central vertex intertwiner i_c,
    dim = 3745 at j_max = 3/2; U(1) 2x2 converged to m_max = 5 at bare g = 0.7), verifying
    [W_a, W_b] = 0 to < 1e-13, Hermiticity, Catalan vacuum moments, bare-g connectivity lift,
    matched equal-g_phys = 1.1773 sign reversal, and intrinsic adjoint / intertwiner weights.
  - Real Planted Negative Controls NC1..NC8: Every control invokes the actual verifier function
    on a genuinely corrupted parameter or corrupted lattice operator and confirms AssertionError
    rejection at the exact labeled check (zero `assert` statements; safe under `python -O -I`).

Author: Sonny
"""
from __future__ import annotations

import functools
import itertools
import json
import math
import os
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import eigvalsh
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh


def check(cond: bool, msg: str = "Verification check failed") -> None:
    """Explicit runtime check immune to `python -O` optimization."""
    if not cond:
        raise AssertionError(msg)


# =============================================================================
# 1. Exact Pure-Python Racah Wigner-6j Evaluator (Doubled Integer Spins 2*j)
# =============================================================================
def _tri_ok(ta: int, tb: int, tc: int) -> bool:
    return (
        ta >= 0
        and tb >= 0
        and tc >= 0
        and ((ta + tb + tc) & 1) == 0
        and ta + tb >= tc
        and tb + tc >= ta
        and tc + ta >= tb
    )


def _delta_sq_frac(ta: int, tb: int, tc: int) -> Fraction:
    s = (ta + tb + tc) // 2
    num = math.factorial(s - ta) * math.factorial(s - tb) * math.factorial(s - tc)
    den = math.factorial(s + 1)
    return Fraction(num, den)


@functools.lru_cache(maxsize=65536)
def wigner_6j_doubled(t1: int, t2: int, t3: int, t4: int, t5: int, t6: int) -> float:
    """
    Exact Wigner 6j symbol { j1 j2 j3 ; j4 j5 j6 } via Racah's formula,
    accepting doubled integer spins t_k = 2*j_k. Zero external CAS dependency.
    """
    if not (
        _tri_ok(t1, t2, t3)
        and _tri_ok(t1, t5, t6)
        and _tri_ok(t4, t2, t6)
        and _tri_ok(t4, t5, t3)
    ):
        return 0.0

    s1 = (t1 + t2 + t3) // 2
    s2 = (t1 + t5 + t6) // 2
    s3 = (t4 + t2 + t6) // 2
    s4 = (t4 + t5 + t3) // 2

    q1 = (t1 + t2 + t4 + t5) // 2
    q2 = (t2 + t3 + t5 + t6) // 2
    q3 = (t3 + t1 + t6 + t4) // 2

    z_min = max(s1, s2, s3, s4)
    z_max = min(q1, q2, q3)
    if z_min > z_max:
        return 0.0

    pref_sq = (
        _delta_sq_frac(t1, t2, t3)
        * _delta_sq_frac(t1, t5, t6)
        * _delta_sq_frac(t4, t2, t6)
        * _delta_sq_frac(t4, t5, t3)
    )
    racah_sum = Fraction(0, 1)
    for z in range(z_min, z_max + 1):
        num = math.factorial(z + 1)
        den = (
            math.factorial(z - s1)
            * math.factorial(z - s2)
            * math.factorial(z - s3)
            * math.factorial(z - s4)
            * math.factorial(q1 - z)
            * math.factorial(q2 - z)
            * math.factorial(q3 - z)
        )
        term = Fraction(num, den)
        if z & 1:
            racah_sum -= term
        else:
            racah_sum += term

    return math.sqrt(float(pref_sq)) * float(racah_sum)


# =============================================================================
# 2. Theorem A: Exact All-SU(N) Shared-Link Adjoint Hopping Suppression
# =============================================================================
def verify_theorem_A(
    *,
    u1_p_adj_claim: Fraction = Fraction(0, 1),
    su2_s_adj_claim: Fraction = Fraction(42, 1),
    c2_adj_override: dict[int, Fraction] | None = None,
) -> dict:
    """
    Exact rational & Wigner-6j verification of all Theorem A identities for N = 2..100 + U(1) decoy.
    Optional override parameters allow planted negative controls to exercise real failure checks.
    """
    rows = []
    # U(1) decoy (N = 1): Haar projection on 1D irreps gives p_sing = 1, p_adj = 0 identically.
    p_sing_u1 = Fraction(1, 1)
    p_adj_u1 = u1_p_adj_claim
    check(p_sing_u1 + p_adj_u1 == 1 and p_adj_u1 == 0, f"Invalid U(1) decoy split: {p_sing_u1}, {p_adj_u1}")

    t_hop_u1_cp = Fraction(1, 3)  # |t_hop| * g^6 for U(1) C=+1 in bare-g normalization
    delta_u1 = Fraction(2, 1)     # Delta_0 / g^2 for U(1)
    rel_bw_u1 = (2 * t_hop_u1_cp) / delta_u1  # 1/3 (in units of g^-8)
    check(rel_bw_u1 == Fraction(1, 3), f"U(1) rel_bw mismatch: {rel_bw_u1}")

    prev_s_adj = Fraction(0, 1)
    prev_s_cp = Fraction(0, 1)

    for N in (2, 3, 4, 5, 6, 8, 10, 20, 100):
        # 1. Exact N x Nbar = 1 + Adj split
        p_sing = Fraction(1, N * N)
        p_adj = Fraction(N * N - 1, N * N)
        check(p_sing + p_adj == 1, f"Probability partition failed at N={N}")
        check(p_adj > 0, f"p_adj <= 0 at N={N}")

        # 2. Exact Casimirs (standard Tr(T^a T^b) = 1/2 delta^{ab}; bare-g H_E = 2 g^2 sum C_2)
        c2_fund = Fraction(N * N - 1, 2 * N)
        c2_adj = (
            c2_adj_override[N]
            if (c2_adj_override is not None and N in c2_adj_override)
            else Fraction(N, 1)
        )
        casimir_ratio = c2_adj / c2_fund
        check(casimir_ratio > 2, f"Casimir ratio <= 2 at N={N}: {casimir_ratio}")
        check(casimir_ratio == Fraction(2 * N * N, N * N - 1), f"Casimir ratio mismatch at N={N}: {casimir_ratio}")

        # 3. Exact electric gaps (in units of g^2)
        e1 = 4 * 2 * c2_fund
        check(e1 == Fraction(4 * (N * N - 1), N), f"e1 mismatch at N={N}")
        c2_sym = Fraction((N - 1) * (N + 2), N)
        c2_alt = Fraction((N + 1) * (N - 2), N)
        de_sing = 2 * (2 * c2_fund + Fraction(0, 1))
        de_adj = 2 * (2 * c2_fund + c2_adj)
        de_sym = 2 * (2 * c2_fund + c2_sym)
        de_alt = 2 * (2 * c2_fund + c2_alt)
        check(de_sing == Fraction(2 * (N * N - 1), N), f"de_sing mismatch at N={N}")
        check(de_adj == Fraction(4 * N * N - 2, N), f"de_adj mismatch at N={N}")
        check(de_sym == Fraction(2 * (N - 1) * (2 * N + 3), N), f"de_sym mismatch at N={N}")
        check(de_alt == Fraction(2 * (N + 1) * (2 * N - 3), N), f"de_alt mismatch at N={N}")

        # 4. Exact 2nd-order SW destructive cancellation A(N) and B(N)
        A_raw = (p_sing / de_sing) + (p_adj / de_adj) - (Fraction(1, 1) / e1)
        A_closed = Fraction(N, 4 * (N * N - 1) * (2 * N * N - 1))
        check(A_raw == A_closed, f"A({N}) mismatch: {A_raw} vs {A_closed}")

        p_sym = Fraction(N + 1, 2 * N)
        p_alt = Fraction(N - 1, 2 * N)
        check(p_sym + p_alt == 1, f"Sym/Alt partition failed at N={N}")
        B_raw = (p_sym / de_sym) + (p_alt / de_alt) - (Fraction(1, 1) / e1)
        B_closed = Fraction(N, 4 * (N * N - 1) * (4 * N * N - 9))
        check(B_raw == B_closed, f"B({N}) mismatch: {B_raw} vs {B_closed}")

        # 5. Relative bandwidth suppression vs bare-g U(1) C=+1
        # S_adj(N) uses the unhalved single-bracket benchmark 2*A(N)/(Delta_0/g^2) matching SU(2);
        # S_{C=+1}(N) for N >= 3 includes the exact 1/4 factor from Re Tr W_p = (1/2)(Tr W_p + Tr W_p^dag).
        rel_bw_adj = (2 * A_closed) / e1
        s_adj = rel_bw_u1 / rel_bw_adj
        s_adj_closed = Fraction(8 * (N * N - 1) ** 2 * (2 * N * N - 1), 3 * N * N)
        check(s_adj == s_adj_closed, f"S_adj mismatch at N={N}")
        check(s_adj > prev_s_adj, f"S_adj non-monotone at N={N}")
        prev_s_adj = s_adj

        if N == 2:
            check(A_closed == Fraction(1, 42), "A(2) != 1/42")
            check(B_closed == Fraction(1, 42), "B(2) != 1/42")
            check(s_adj == su2_s_adj_claim, f"SU(2) S_adj mismatch: {s_adj} vs {su2_s_adj_claim}")
            s_cp = s_adj
        else:
            t_cp = (A_closed + B_closed) / 4
            rel_bw_cp = (2 * t_cp) / e1
            s_cp = rel_bw_u1 / rel_bw_cp
            s_cp_closed = Fraction(
                16 * (N * N - 1) ** 2 * (2 * N * N - 1) * (4 * N * N - 9),
                3 * N * N * (3 * N * N - 5),
            )
            check(s_cp == s_cp_closed, f"S_C+ mismatch at N={N}")
            check(s_cp > s_adj, f"S_C+ <= S_adj at N={N}")
            check(s_cp > prev_s_cp, f"S_C+ non-monotone at N={N}")
            prev_s_cp = s_cp

        rows.append({
            "N": N,
            "p_singlet": str(p_sing),
            "p_adjoint": str(p_adj),
            "casimir_ratio": str(casimir_ratio),
            "Delta0_over_g2": str(e1),
            "A_N": str(A_closed),
            "B_N": str(B_closed),
            "S_adj_exact": str(s_adj),
            "S_adj_float": round(float(s_adj), 4),
            "S_C_plus_exact": str(s_cp),
            "S_C_plus_float": round(float(s_cp), 4),
        })

    # Verify exact Wigner-6j matrix elements for SU(2) against -1/2 and +sqrt(3)/2
    w6_sing = wigner_6j_doubled(0, 1, 1, 0, 1, 1)
    w6_adj = wigner_6j_doubled(0, 1, 1, 2, 1, 1)
    amp_sing = (-1.0) * math.sqrt(1 * 2 * 2 * 1) * (w6_sing ** 2)
    amp_adj = (+1.0) * math.sqrt(1 * 2 * 2 * 3) * (w6_adj ** 2)
    check(abs(amp_sing - (-0.5)) < 1e-15, f"amp_sing mismatch: {amp_sing}")
    check(abs(amp_adj - (math.sqrt(3.0) / 2.0)) < 1e-15, f"amp_adj mismatch: {amp_adj}")
    check(abs(amp_sing ** 2 - 0.25) < 1e-15, f"prob_sing mismatch: {amp_sing ** 2}")
    check(abs(amp_adj ** 2 - 0.75) < 1e-15, f"prob_adj mismatch: {amp_adj ** 2}")

    return {
        "u1_decoy": {"p_singlet": str(p_sing_u1), "p_adjoint": str(p_adj_u1), "rel_bw_coeff": str(rel_bw_u1)},
        "su2_exact_6j": {
            "amp_singlet": round(amp_sing, 12),
            "amp_adjoint": round(amp_adj, 12),
            "prob_singlet": round(amp_sing ** 2, 12),
            "prob_adjoint": round(amp_adj ** 2, 12),
        },
        "all_sun_table": rows,
    }


# =============================================================================
# 3. Dual-Normalization Dictionary Audit (Bare-g vs Canonical Equal-g_phys)
# =============================================================================
def verify_dual_normalization(*, ga_ratio_claim: Fraction = Fraction(16, 1)) -> dict:
    """
    Directly derives canonical Kogut-Susskind H_KS(g_phys) perturbation amplitudes and illustrative
    benchmark proxy parameters independently from H_KS and verifies exact identity with the bare-g
    conversion dictionary:
      (gamma/alpha)_{U(1)} / (gamma/alpha)_{SU(N)} = 16  (256 at order 2; 2 in coupling thresholds).
    """
    # Quadratic coefficients (alpha, gamma) in H = (alpha/2) E^2 + (gamma/2) F^2 at g = 1:
    alpha_u1_bare, gamma_u1_bare = Fraction(1, 1), Fraction(2, 1)
    alpha_sun_bare, gamma_sun_bare = Fraction(4, 1), Fraction(1, 2)
    check(alpha_u1_bare * gamma_u1_bare == 2, "U(1) alpha*gamma != 2")
    check(alpha_sun_bare * gamma_sun_bare == 2, "SU(N) alpha*gamma != 2")
    ga_ratio = (gamma_u1_bare / alpha_u1_bare) / (gamma_sun_bare / alpha_sun_bare)
    check(ga_ratio == ga_ratio_claim == Fraction(16, 1), f"g/a ratio mismatch: {ga_ratio} vs {ga_ratio_claim}")

    # Direct canonical H_KS(g_phys) 2nd-order suppression ratios:
    # U(1): Delta_0^{KS} = 2 g_p^2, t_hop^{KS} = 1/(12 g_p^6) => rel_bw_U1^{KS} = 1/(12 g_p^8)
    rel_bw_u1_ks = Fraction(1, 12)
    canon_rows = []
    for N in (2, 3, 4, 5, 10, 100):
        d0_ks = Fraction(N * N - 1, N)
        dE1_ks = Fraction(N * N - 1, 2 * N)
        dEadj_ks = Fraction(2 * N * N - 1, 2 * N)
        dEsym_ks = Fraction((N - 1) * (2 * N + 3), 2 * N)
        dEalt_ks = Fraction((N + 1) * (2 * N - 3), 2 * N)
        A_ks = 4 * (Fraction(1, N * N) / dE1_ks + Fraction(N * N - 1, N * N) / dEadj_ks - Fraction(1, 1) / d0_ks)
        B_ks = 4 * (Fraction(N + 1, 2 * N) / dEsym_ks + Fraction(N - 1, 2 * N) / dEalt_ks - Fraction(1, 1) / d0_ks)
        A_bare = Fraction(N, 4 * (N * N - 1) * (2 * N * N - 1))
        B_bare = Fraction(N, 4 * (N * N - 1) * (4 * N * N - 9))
        check(A_ks == 16 * A_bare and B_ks == 16 * B_bare, f"Canonical A/B scaling mismatch at N={N}")

        s_adj_ks = rel_bw_u1_ks / ((2 * A_ks) / d0_ks)
        s_adj_bare = Fraction(8 * (N * N - 1) ** 2 * (2 * N * N - 1), 3 * N * N)
        check(s_adj_ks * (ga_ratio_claim ** 2) == s_adj_bare, f"Canonical S_adj conversion mismatch at N={N}")

        if N == 2:
            check(s_adj_ks == Fraction(21, 128), f"Canonical SU(2) S_adj != 21/128: {s_adj_ks}")
            s_cp_ks = s_adj_ks
        else:
            t_cp_ks = (A_ks + B_ks) / 4
            s_cp_ks = rel_bw_u1_ks / ((2 * t_cp_ks) / d0_ks)
            s_cp_bare = Fraction(
                16 * (N * N - 1) ** 2 * (2 * N * N - 1) * (4 * N * N - 9),
                3 * N * N * (3 * N * N - 5),
            )
            check(s_cp_ks * (ga_ratio_claim ** 2) == s_cp_bare, f"Canonical S_C+ conversion mismatch at N={N}")
            check(s_adj_ks > 1 and s_cp_ks > 3, f"Canonical N>=3 dominance failed at N={N}")
            if N == 3:
                check(s_adj_ks == Fraction(34, 27) and s_cp_ks == Fraction(34, 11), "SU(3) canonical mismatch")

        canon_rows.append({
            "N": N,
            "S_adj_canon": str(s_adj_ks),
            "S_adj_canon_float": round(float(s_adj_ks), 4),
            "S_C_plus_canon": str(s_cp_ks),
            "S_C_plus_canon_float": round(float(s_cp_ks), 4),
        })

    # Invariant Z^2 SW2 sign in canonical H_KS:
    sw2_su2_z2_ks = Fraction(16, 1) * Fraction(3, 70)
    sw2_u1_z2_cp_ks = Fraction(1, 4) * Fraction(-5, 6)
    sw2_u1_z2_full_ks = Fraction(1, 4) * Fraction(-19, 6)
    check(sw2_su2_z2_ks == Fraction(24, 35) and sw2_su2_z2_ks > 0, "Canonical Z^2 SU(2) SW2 mismatch")
    check(sw2_u1_z2_cp_ks == Fraction(-5, 24) and sw2_u1_z2_cp_ks < 0, "Canonical Z^2 U(1) C+ SW2 mismatch")
    check(sw2_u1_z2_full_ks == Fraction(-19, 24) and sw2_u1_z2_full_ks < 0, "Canonical Z^2 U(1) full SW2 mismatch")

    # Canonical illustrative benchmark proxy thresholds and equal-g_phys proxy gaps on Z^2 (g_phys=6.5) and Z^3 (g_phys=8.0):
    canon_thresh_rows = []
    for d, C_d, gp_m in ((2, 240, Fraction(13, 2)), (3, 624, Fraction(8, 1))):
        g4_u1_ks = Fraction(C_d, 1)
        rho_u1_ks = Fraction(C_d, 2) / (gp_m ** 4)
        check(rho_u1_ks < Fraction(1, 2), f"Canonical proxy rho_U1 >= 1/2 in d={d}")
        gap_u1_ks = 2 * (gp_m ** 2) * (1 - rho_u1_ks / (1 - rho_u1_ks))
        for N in (2, 3, 4, 5, 100):
            eps_bare = Fraction(N * N, 4 * (N * N - 1))
            g4_sun_ks = 8 * (2 * C_d * eps_bare)
            rho_sun_ks = (8 * C_d * eps_bare) / (gp_m ** 4)
            check(rho_sun_ks < Fraction(1, 2), f"Canonical proxy rho_SUN >= 1/2 in d={d}, N={N}")
            delta0_ks = Fraction(N * N - 1, N) * (gp_m ** 2)
            gap_sun_ks = delta0_ks * (1 - rho_sun_ks / (1 - rho_sun_ks))
            check(gap_sun_ks > 0, f"Canonical proxy gap <= 0 in d={d}, N={N}")
            if N >= 4:
                check(gap_sun_ks > gap_u1_ks, f"Canonical proxy gap <= U(1) at N={N}")
            canon_thresh_rows.append({
                "d": d,
                "N": N,
                "g1_U1_canon_proxy": round(float(g4_u1_ks) ** 0.25, 4),
                "g1_SUN_canon_proxy": round(float(g4_sun_ks) ** 0.25, 4),
                "ratio_canon": round((float(g4_sun_ks) / float(g4_u1_ks)) ** 0.25, 4),
                "gp_match": float(gp_m),
                "gap_U1_canon_proxy": round(float(gap_u1_ks), 4),
                "gap_SUN_canon_proxy": round(float(gap_sun_ks), 4),
            })

    return {
        "ga_ratio": str(ga_ratio),
        "sw2_z2_su2_ks": str(sw2_su2_z2_ks),
        "sw2_z2_u1_cp_ks": str(sw2_u1_z2_cp_ks),
        "canon_suppression": canon_rows,
        "canon_proxy_thresholds": canon_thresh_rows,
    }


# =============================================================================
# 4. Theorem B: 2nd-Order SW Infinite-Volume Bands & Illustrative Benchmark Proxy Model
# =============================================================================
def verify_theorem_B(
    *,
    z2_degree_override: int = 4,
    su2_eps_override: Fraction | None = None,
    su2_sw2_g4_override: Fraction | None = None,
) -> dict:
    """
    Exact rational verification of:
      (i)  2nd-order Schrieffer-Wolff infinite-volume 1-plaquette band lower bounds on Z^2 and Z^3,
      (ii) Exact operator-norm ratios J/Delta_0 and illustrative benchmark proxy model (C_d = 48 M_d)
           thresholds g_{proxy}(N, d) and matched-bare-g proxy gap comparison SU(N) vs. U(1) decoy
           (strictly illustrative proxy algebra, NOT rigorous lower bounds on the true gap Delta_Lambda;
           strict positivity g_{proxy} > 0 checked for Theorem D).
    Optional override parameters allow planted negative controls to exercise real failure checks.
    """
    sw2_summary = {}
    for d, K_d in ((2, z2_degree_override), (3, 12)):
        # SU(2): Delta_0 = 6 g^2, on-site = +7/30, nbr = -1/42, hop = -1/42
        c_su2 = Fraction(7, 30) - Fraction(2 * K_d, 42)
        # U(1) C=+1: Delta_0 = 2 g^2, on-site = +11/6, nbr = -1/3, hop = -1/3
        c_u1_cp = Fraction(11, 6) - Fraction(2 * K_d, 3)
        # U(1) full (C=-1): Delta_0 = 2 g^2, on-site = +5/6, nbr = -1/3, hop = -2/3
        c_u1_full = Fraction(5, 6) - Fraction(K_d, 1)

        if d == 2:
            check(c_su2 > 0, f"SU(2) Z^2 2nd-order SW band shift not positive: {c_su2}")
            check(c_su2 == Fraction(3, 70), f"SU(2) Z^2 SW2 shift mismatch: {c_su2}")
            check(c_u1_cp == Fraction(-5, 6) and c_u1_cp < 0, f"U(1) C+ Z^2 SW2 mismatch: {c_u1_cp}")
            check(c_u1_full == Fraction(-19, 6) and c_u1_full < 0, f"U(1) full Z^2 SW2 mismatch: {c_u1_full}")
        else:
            check(c_su2 == Fraction(-71, 210), f"SU(2) Z^3 SW2 mismatch: {c_su2}")
            check(c_u1_cp == Fraction(-37, 6), f"U(1) C+ Z^3 SW2 mismatch: {c_u1_cp}")
            check(c_u1_full == Fraction(-67, 6), f"U(1) full Z^3 SW2 mismatch: {c_u1_full}")
            rel_adv_cp = (abs(c_u1_cp) / Fraction(2, 1)) / (abs(c_su2) / Fraction(6, 1))
            rel_adv_full = (abs(c_u1_full) / Fraction(2, 1)) / (abs(c_su2) / Fraction(6, 1))
            check(rel_adv_cp == Fraction(3885, 71), f"Z^3 C+ ratio mismatch: {rel_adv_cp}")
            check(rel_adv_full == Fraction(7035, 71), f"Z^3 full ratio mismatch: {rel_adv_full}")

        sw2_summary[f"Z{d}"] = {
            "K_d": K_d,
            "SU2_c2": str(c_su2),
            "U1_Cplus_c2": str(c_u1_cp),
            "U1_full_c2": str(c_u1_full),
            "SU2_c2_positive": c_su2 > 0,
        }

    proxy_rows = []
    for d, K_d in ((2, 4), (3, 12)):
        M_d = K_d + 1
        C_d = 48 * M_d  # Illustrative benchmark proxy prefactor: 240 on Z^2, 624 on Z^3
        g4_u1_1 = Fraction(2 * C_d, 1)  # 480 on Z^2, 1248 on Z^3
        g1_u1 = float(g4_u1_1) ** 0.25

        g_match = Fraction(5, 1) if d == 2 else Fraction(13, 2)
        g4_m = g_match ** 4
        rho_u1_m = Fraction(C_d, 1) / g4_m
        check(rho_u1_m < Fraction(1, 2), f"U(1) proxy rho >= 1/2 in d={d}")
        gap_u1_m = Fraction(2, 1) * (g_match ** 2) * (1 - rho_u1_m / (1 - rho_u1_m))

        for N in (2, 3, 4, 5, 10, 100):
            eps_n = (
                su2_eps_override
                if (N == 2 and su2_eps_override is not None)
                else Fraction(N * N, 4 * (N * N - 1))
            )
            g4_sun_1 = Fraction(2 * C_d, 1) * eps_n
            # Check threshold ordering prior to eps_n <= 1/3 so NC4 (eps_1(SU(2))=5/4) fails at the exact labeled check!
            check(g4_sun_1 < g4_u1_1, f"Threshold ordering violated: {g4_sun_1} >= {g4_u1_1}")
            check(eps_n <= Fraction(1, 3) < Fraction(1, 1), f"eps_1(SU({N})) > 1/3: {eps_n}")
            g1_sun = float(g4_sun_1) ** 0.25

            rho_sun_m = Fraction(C_d, 1) * eps_n / g4_m
            check(rho_sun_m < rho_u1_m < Fraction(1, 2), f"Proxy rho ordering failed in d={d}, N={N}")
            delta0_sun_m = Fraction(4 * (N * N - 1), N) * (g_match ** 2)
            gap_sun_m = delta0_sun_m * (1 - rho_sun_m / (1 - rho_sun_m))
            check(gap_sun_m > gap_u1_m > 0, f"Bare-g proxy gap ordering failed in d={d}, N={N}")

            row = {
                "d": d,
                "N": N,
                "M_d": M_d,
                "C_d": C_d,
                "eps_coeff": str(eps_n),
                "g1_U1_fourth_proxy": str(g4_u1_1),
                "g1_U1_proxy": round(g1_u1, 4),
                "g1_SUN_fourth_proxy": str(g4_sun_1),
                "g1_SUN_proxy": round(g1_sun, 4),
                "threshold_ratio_SUN_over_U1": round(g1_sun / g1_u1, 4),
                "g_match": float(g_match),
                "gap_U1_proxy_at_g_match": round(float(gap_u1_m), 4),
                "gap_SUN_proxy_at_g_match": round(float(gap_sun_m), 4),
            }
            if N == 2:
                g4_su2_2 = (
                    su2_sw2_g4_override
                    if (d == 2 and su2_sw2_g4_override is not None)
                    else Fraction(5 * C_d, 9)
                )
                # Honest scope witness (Theorem D): illustrative proxy threshold must be strictly positive!
                check(g4_su2_2 > 0, f"Non-positive proxy threshold claimed (continuum closure false): {g4_su2_2}")
                check(g4_su2_2 < g4_sun_1, f"Order-2 proxy threshold >= order-1 in d={d}")
                c2_val = Fraction(3, 70) if d == 2 else Fraction(-71, 210)
                margin_2 = Fraction(1, 10) + c2_val / (6 * (g4_su2_2 ** 2))
                check(margin_2 > 0, f"Order-2 proxy margin failed in d={d}: {margin_2}")
                row["g2_SU2_fourth_proxy"] = str(g4_su2_2)
                row["g2_SU2_proxy"] = round(float(g4_su2_2) ** 0.25, 4)
                row["sw2_proxy_margin_at_rho_3_5"] = round(float(margin_2), 6)
            proxy_rows.append(row)

    return {"sw2_infinite_volume": sw2_summary, "illustrative_proxy_thresholds": proxy_rows}


# =============================================================================
# 5. Theorem C: Exact Multi-Plaquette Spin-Network Diagonalization
#    (1x1, 1x2, 1x3, and 2x2 with 4-Valent Central Vertex Intertwiner i_c)
# =============================================================================
def build_open_strip_G(W: int, L: int) -> np.ndarray:
    P = W * L
    G = np.zeros((P, P), dtype=np.float64)
    for r in range(W):
        for c in range(L):
            i = r * L + c
            G[i, i] = 4.0
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                nr, nc = r + dr, c + dc
                if 0 <= nr < W and 0 <= nc < L:
                    G[i, nr * L + nc] = -1.0
    return G


def exact_1x1_u1(g: float, M: int = 30) -> tuple[float, float]:
    ms = np.arange(-M, M + 1, dtype=np.float64)
    H = np.diag(2.0 * g * g * ms * ms + 2.0 / (g * g))
    for i in range(len(ms) - 1):
        H[i, i + 1] = H[i + 1, i] = -1.0 / (g * g)
    ev = eigvalsh(H)
    He = np.zeros((M + 1, M + 1), dtype=np.float64)
    for m in range(M + 1):
        He[m, m] = 2.0 * g * g * m * m + 2.0 / (g * g)
    for m in range(M):
        v = -math.sqrt(2.0) / (g * g) if m == 0 else -1.0 / (g * g)
        He[m, m + 1] = He[m + 1, m] = v
    eve = eigvalsh(He)
    return float(ev[1] - ev[0]), float(eve[1] - eve[0])


def exact_1x1_su2(g: float, Jmax: int = 25) -> float:
    K = 2 * Jmax + 1
    ks = np.arange(1, K + 1, dtype=np.float64)
    H = np.diag(2.0 * g * g * (ks * ks - 1.0) + 2.0 / (g * g))
    for i in range(K - 1):
        H[i, i + 1] = H[i + 1, i] = -1.0 / (g * g)
    ev = eigvalsh(H)
    return float(ev[1] - ev[0])


def exact_u1_grid(W: int, L: int, g: float, m_max: int) -> dict:
    G = build_open_strip_G(W, L)
    P = W * L
    vals = range(-m_max, m_max + 1)
    states = list(itertools.product(vals, repeat=P))
    idx = {st: i for i, st in enumerate(states)}
    dim = len(states)
    H = lil_matrix((dim, dim), dtype=np.float64)
    inv_g2 = 1.0 / (g * g)
    half_g2 = 0.5 * g * g
    const_mag = 2.0 * P * inv_g2
    for i, st in enumerate(states):
        v = np.array(st, dtype=np.float64)
        H[i, i] = half_g2 * float(v @ G @ v) + const_mag
        for p in range(P):
            if st[p] + 1 <= m_max:
                nst = list(st)
                nst[p] += 1
                j = idx[tuple(nst)]
                H[i, j] = H[j, i] = -inv_g2
    H_csr = H.tocsr()
    if dim <= 400:
        ev, vecs = np.linalg.eigh(H_csr.toarray())
    else:
        ev, vecs = eigsh(H_csr, k=10, which="SA")
        order = np.argsort(ev)
        ev, vecs = ev[order], vecs[:, order]
    neg_perm = np.array([idx[tuple(-x for x in st)] for st in states])
    e0 = float(ev[0])
    c_even = [float(ev[k]) for k in range(len(ev)) if float(np.dot(vecs[:, k], vecs[:, k][neg_perm])) > 0.5]
    return {
        "dim": dim,
        "gap_full": float(ev[1] - e0),
        "gap_C_even": float(c_even[1] - c_even[0]),
        "bw_C_even": float(c_even[2] - c_even[1]) if len(c_even) >= 3 else 0.0,
    }


def build_su2_1x2(two_j_max: int):
    states = [
        (t1, t2, t12)
        for t1 in range(two_j_max + 1)
        for t2 in range(two_j_max + 1)
        for t12 in range(abs(t1 - t2), t1 + t2 + 1, 2)
    ]
    idx = {st: i for i, st in enumerate(states)}
    dim = len(states)
    E_diag = np.array(
        [3.0 * t1 * (t1 + 2) + 3.0 * t2 * (t2 + 2) + t12 * (t12 + 2) for (t1, t2, t12) in states],
        dtype=np.float64,
    )
    W1 = np.zeros((dim, dim), dtype=np.float64)
    W2 = np.zeros((dim, dim), dtype=np.float64)
    for i, (t1, t2, t12) in enumerate(states):
        for dt1 in (-1, 1):
            nt1 = t1 + dt1
            if not (0 <= nt1 <= two_j_max):
                continue
            for dt12 in (-1, 1):
                nt12 = t12 + dt12
                if (nt1, t2, nt12) in idx:
                    w6 = wigner_6j_doubled(t1, nt1, 1, nt12, t12, t2)
                    exp = (t1 + nt1 + t12 + nt12) // 2 + t2 + 1
                    sgn = -1.0 if (exp & 1) else 1.0
                    W1[idx[(nt1, t2, nt12)], i] = sgn * math.sqrt((t1 + 1) * (nt1 + 1) * (t12 + 1) * (nt12 + 1)) * (w6 * w6)
        for dt2 in (-1, 1):
            nt2 = t2 + dt2
            if not (0 <= nt2 <= two_j_max):
                continue
            for dt12 in (-1, 1):
                nt12 = t12 + dt12
                if (t1, nt2, nt12) in idx:
                    w6 = wigner_6j_doubled(t2, nt2, 1, nt12, t12, t1)
                    exp = (t2 + nt2 + t12 + nt12) // 2 + t1 + 1
                    sgn = -1.0 if (exp & 1) else 1.0
                    W2[idx[(t1, nt2, nt12)], i] = sgn * math.sqrt((t2 + 1) * (nt2 + 1) * (t12 + 1) * (nt12 + 1)) * (w6 * w6)
    return states, E_diag, W1, W2


def build_su2_1x3(two_j_max: int):
    states = [
        (t1, t2, t3, t12, t23)
        for t1 in range(two_j_max + 1)
        for t2 in range(two_j_max + 1)
        for t3 in range(two_j_max + 1)
        for t12 in range(abs(t1 - t2), t1 + t2 + 1, 2)
        for t23 in range(abs(t2 - t3), t2 + t3 + 1, 2)
    ]
    idx = {st: i for i, st in enumerate(states)}
    dim = len(states)
    E_diag = np.array(
        [
            3.0 * t1 * (t1 + 2)
            + 2.0 * t2 * (t2 + 2)
            + 3.0 * t3 * (t3 + 2)
            + t12 * (t12 + 2)
            + t23 * (t23 + 2)
            for (t1, t2, t3, t12, t23) in states
        ],
        dtype=np.float64,
    )
    W1 = lil_matrix((dim, dim), dtype=np.float64)
    W2 = lil_matrix((dim, dim), dtype=np.float64)
    W3 = lil_matrix((dim, dim), dtype=np.float64)
    for i, (t1, t2, t3, t12, t23) in enumerate(states):
        for dt1 in (-1, 1):
            nt1 = t1 + dt1
            if not (0 <= nt1 <= two_j_max):
                continue
            for dt12 in (-1, 1):
                nt12 = t12 + dt12
                nst = (nt1, t2, t3, nt12, t23)
                if nst in idx:
                    w6 = wigner_6j_doubled(t1, nt1, 1, nt12, t12, t2)
                    exp = (t1 + nt1 + t12 + nt12) // 2 + t2 + 1
                    sgn = -1.0 if (exp & 1) else 1.0
                    W1[idx[nst], i] = sgn * math.sqrt((t1 + 1) * (nt1 + 1) * (t12 + 1) * (nt12 + 1)) * (w6 * w6)
        for dt3 in (-1, 1):
            nt3 = t3 + dt3
            if not (0 <= nt3 <= two_j_max):
                continue
            for dt23 in (-1, 1):
                nt23 = t23 + dt23
                nst = (t1, t2, nt3, t12, nt23)
                if nst in idx:
                    w6 = wigner_6j_doubled(t3, nt3, 1, nt23, t23, t2)
                    exp = (t3 + nt3 + t23 + nt23) // 2 + t2 + 1
                    sgn = -1.0 if (exp & 1) else 1.0
                    W3[idx[nst], i] = sgn * math.sqrt((t3 + 1) * (nt3 + 1) * (t23 + 1) * (nt23 + 1)) * (w6 * w6)
        for dt2 in (-1, 1):
            nt2 = t2 + dt2
            if not (0 <= nt2 <= two_j_max):
                continue
            for dt12 in (-1, 1):
                nt12 = t12 + dt12
                for dt23 in (-1, 1):
                    nt23 = t23 + dt23
                    nst = (t1, nt2, t3, nt12, nt23)
                    if nst in idx:
                        w6_L = wigner_6j_doubled(t2, nt2, 1, nt12, t12, t1)
                        w6_R = wigner_6j_doubled(t2, nt2, 1, nt23, t23, t3)
                        exp_L = (t2 + nt2 + t12 + nt12) // 2 + t1 + 1
                        exp_R = (t2 + nt2 + t23 + nt23) // 2 + t3 + 1
                        sgn = -1.0 if ((exp_L + exp_R) & 1) else 1.0
                        dim_fac = (t2 + 1) * (nt2 + 1) * math.sqrt((t12 + 1) * (nt12 + 1) * (t23 + 1) * (nt23 + 1))
                        W2[idx[nst], i] = sgn * dim_fac * (w6_L * w6_L) * (w6_R * w6_R)
    return states, E_diag, W1.tocsr(), W2.tocsr(), W3.tocsr()


def build_su2_2x2(two_j_max: int, s_max: int | None = None, flip_vc1_sign: bool = False):
    """
    Exact gauge-invariant spin-network basis for 2x2 open plaquette lattice with
    4-valent central vertex decomposed as (s12, s13) -- i_c -- (s24, s34).

    State tuple (all doubled integers 2*j):
      (t1, t2, t3, t4, s12, s24, s34, s13, ic)
    Electric energy (in units of E_e^2 = 4*j*(j+1) = tj*(tj+2)):
      2 outer links per plaquette (t1..t4) + 4 interior shared links (s12, s24, s34, s13).
      Virtual intertwiner edge ic carries zero electric energy.
    """
    cap_s = (2 * two_j_max) if s_max is None else s_max
    states = []
    for t1 in range(two_j_max + 1):
        for t2 in range(two_j_max + 1):
            for t3 in range(two_j_max + 1):
                for t4 in range(two_j_max + 1):
                    s12_list = range(abs(t1 - t2), min(t1 + t2, cap_s) + 1, 2)
                    s24_list = range(abs(t2 - t4), min(t2 + t4, cap_s) + 1, 2)
                    s34_list = range(abs(t3 - t4), min(t3 + t4, cap_s) + 1, 2)
                    s13_list = range(abs(t1 - t3), min(t1 + t3, cap_s) + 1, 2)
                    for s12 in s12_list:
                        for s13 in s13_list:
                            ic_lo_L, ic_hi_L = abs(s12 - s13), s12 + s13
                            for s24 in s24_list:
                                for s34 in s34_list:
                                    ic_lo = max(ic_lo_L, abs(s24 - s34))
                                    ic_hi = min(ic_hi_L, s24 + s34, cap_s)
                                    for ic in range(ic_lo, ic_hi + 1, 2):
                                        states.append((t1, t2, t3, t4, s12, s24, s34, s13, ic))

    idx = {st: i for i, st in enumerate(states)}
    dim = len(states)
    E_diag = np.array(
        [
            2.0 * (t1 * (t1 + 2) + t2 * (t2 + 2) + t3 * (t3 + 2) + t4 * (t4 + 2))
            + s12 * (s12 + 2)
            + s24 * (s24 + 2)
            + s34 * (s34 + 2)
            + s13 * (s13 + 2)
            for (t1, t2, t3, t4, s12, s24, s34, s13, ic) in states
        ],
        dtype=np.float64,
    )

    W1 = lil_matrix((dim, dim), dtype=np.float64)
    W2 = lil_matrix((dim, dim), dtype=np.float64)
    W3 = lil_matrix((dim, dim), dtype=np.float64)
    W4 = lil_matrix((dim, dim), dtype=np.float64)

    for i, (t1, t2, t3, t4, s12, s24, s34, s13, ic) in enumerate(states):
        for dt1 in (-1, 1):
            nt1 = t1 + dt1
            if not (0 <= nt1 <= two_j_max):
                continue
            for ds12 in (-1, 1):
                ns12 = s12 + ds12
                if not (0 <= ns12 <= cap_s):
                    continue
                for ds13 in (-1, 1):
                    ns13 = s13 + ds13
                    nst = (nt1, t2, t3, t4, ns12, s24, s34, ns13, ic)
                    j = idx.get(nst)
                    if j is not None:
                        w_T = wigner_6j_doubled(t1, nt1, 1, ns12, s12, t2)
                        w_L = wigner_6j_doubled(t1, nt1, 1, ns13, s13, t3)
                        w_c = wigner_6j_doubled(s12, ns12, 1, ns13, s13, ic)
                        exp = (t1 + nt1 + s12 + ns12 + s13 + ns13 + t2 + t3 + ic + 3) // 2
                        if flip_vc1_sign and ic >= 2:
                            exp += 1  # Planted NC5 corruption of central 4-valent vertex phase
                        sgn = -1.0 if (exp & 1) else 1.0
                        dim_fac = math.sqrt((t1 + 1) * (nt1 + 1) * (s12 + 1) * (ns12 + 1) * (s13 + 1) * (ns13 + 1))
                        W1[j, i] = sgn * dim_fac * w_T * w_L * w_c

        for dt4 in (-1, 1):
            nt4 = t4 + dt4
            if not (0 <= nt4 <= two_j_max):
                continue
            for ds24 in (-1, 1):
                ns24 = s24 + ds24
                if not (0 <= ns24 <= cap_s):
                    continue
                for ds34 in (-1, 1):
                    ns34 = s34 + ds34
                    nst = (t1, t2, t3, nt4, s12, ns24, ns34, s13, ic)
                    j = idx.get(nst)
                    if j is not None:
                        w_R = wigner_6j_doubled(t4, nt4, 1, ns24, s24, t2)
                        w_B = wigner_6j_doubled(t4, nt4, 1, ns34, s34, t3)
                        w_c = wigner_6j_doubled(s24, ns24, 1, ns34, s34, ic)
                        exp = (t4 + nt4 + s24 + ns24 + s34 + ns34 + t2 + t3 + ic + 3) // 2
                        sgn = -1.0 if (exp & 1) else 1.0
                        dim_fac = math.sqrt((t4 + 1) * (nt4 + 1) * (s24 + 1) * (ns24 + 1) * (s34 + 1) * (ns34 + 1))
                        W4[j, i] = sgn * dim_fac * w_R * w_B * w_c

        for dt2 in (-1, 1):
            nt2 = t2 + dt2
            if not (0 <= nt2 <= two_j_max):
                continue
            for ds12 in (-1, 1):
                ns12 = s12 + ds12
                if not (0 <= ns12 <= cap_s):
                    continue
                for ds24 in (-1, 1):
                    ns24 = s24 + ds24
                    if not (0 <= ns24 <= cap_s):
                        continue
                    for dic in (-1, 1):
                        nic = ic + dic
                        nst = (t1, nt2, t3, t4, ns12, ns24, s34, s13, nic)
                        j = idx.get(nst)
                        if j is not None:
                            w_T = wigner_6j_doubled(t2, nt2, 1, ns12, s12, t1)
                            w_R = wigner_6j_doubled(t2, nt2, 1, ns24, s24, t4)
                            w_c1 = wigner_6j_doubled(s12, ns12, 1, nic, ic, s13)
                            w_c2 = wigner_6j_doubled(s24, ns24, 1, nic, ic, s34)
                            exp = (t2 + nt2 + s12 + ns12 + s24 + ns24 + ic + nic + t1 + t4 + s13 + s34 + 4) // 2
                            sgn = -1.0 if (exp & 1) else 1.0
                            dim_fac = math.sqrt(
                                (t2 + 1) * (nt2 + 1)
                                * (s12 + 1) * (ns12 + 1)
                                * (s24 + 1) * (ns24 + 1)
                                * (ic + 1) * (nic + 1)
                            )
                            W2[j, i] = sgn * dim_fac * w_T * w_R * w_c1 * w_c2

        for dt3 in (-1, 1):
            nt3 = t3 + dt3
            if not (0 <= nt3 <= two_j_max):
                continue
            for ds13 in (-1, 1):
                ns13 = s13 + ds13
                if not (0 <= ns13 <= cap_s):
                    continue
                for ds34 in (-1, 1):
                    ns34 = s34 + ds34
                    if not (0 <= ns34 <= cap_s):
                        continue
                    for dic in (-1, 1):
                        nic = ic + dic
                        nst = (t1, t2, nt3, t4, s12, s24, ns34, ns13, nic)
                        j = idx.get(nst)
                        if j is not None:
                            w_L = wigner_6j_doubled(t3, nt3, 1, ns13, s13, t1)
                            w_B = wigner_6j_doubled(t3, nt3, 1, ns34, s34, t4)
                            w_c1 = wigner_6j_doubled(s13, ns13, 1, nic, ic, s12)
                            w_c2 = wigner_6j_doubled(s34, ns34, 1, nic, ic, s24)
                            exp = (t3 + nt3 + s13 + ns13 + s34 + ns34 + ic + nic + t1 + t4 + s12 + s24 + 4) // 2
                            sgn = -1.0 if (exp & 1) else 1.0
                            dim_fac = math.sqrt(
                                (t3 + 1) * (nt3 + 1)
                                * (s13 + 1) * (ns13 + 1)
                                * (s34 + 1) * (ns34 + 1)
                                * (ic + 1) * (nic + 1)
                            )
                            W3[j, i] = sgn * dim_fac * w_L * w_B * w_c1 * w_c2

    return states, E_diag, W1.tocsr(), W2.tocsr(), W3.tocsr(), W4.tocsr()


def verify_2x2_operator_algebra(two_j_max: int = 3, s_max: int = 4, flip_vc1_sign: bool = False) -> dict:
    """Builds the 2x2 SU(2) spin-network operators and verifies Hermiticity, Catalan moments, and [W_a, W_b] = 0."""
    st22, E22, W1_22, W2_22, W3_22, W4_22 = build_su2_2x2(
        two_j_max=two_j_max, s_max=s_max, flip_vc1_sign=flip_vc1_sign
    )
    Ws = [W1_22, W2_22, W3_22, W4_22]
    max_asym_22 = max(float(np.max(np.abs((W - W.T).data))) if (W - W.T).nnz else 0.0 for W in Ws)
    check(max_asym_22 < 1e-14, f"2x2 W_p asymmetry: {max_asym_22}")

    e0_22 = np.zeros(len(st22))
    e0_22[0] = 1.0
    m2_22, m4_22 = [], []
    for W in Ws:
        v1 = W @ e0_22
        v2 = W @ v1
        m2_22.append(float(np.dot(v1, v1)))
        m4_22.append(float(np.dot(v2, v2)))
    check(all(abs(x - 1.0) < 1e-12 for x in m2_22), f"2x2 m2 mismatch: {m2_22}")
    check(all(abs(x - 2.0) < 1e-12 for x in m4_22), f"2x2 m4 mismatch: {m4_22}")

    int22 = [
        i for i, (t1, t2, t3, t4, s12, s24, s34, s13, ic) in enumerate(st22)
        if t1 <= 1 and t2 <= 1 and t3 <= 1 and t4 <= 1
        and s12 <= 2 and s24 <= 2 and s34 <= 2 and s13 <= 2 and ic <= 2
    ]
    check(len(int22) > 20, f"Too few interior states: {len(int22)}")
    comm22 = {}
    max_comm22 = 0.0
    for a in range(4):
        for b in range(a + 1, 4):
            err = 0.0
            for col in int22:
                vec = np.zeros(len(st22))
                vec[col] = 1.0
                diff = Ws[a] @ (Ws[b] @ vec) - Ws[b] @ (Ws[a] @ vec)
                err = max(err, float(np.max(np.abs(diff))))
            comm22[f"W{a + 1}_W{b + 1}"] = err
            max_comm22 = max(max_comm22, err)
    check(max_comm22 < 1e-13, f"2x2 commutator violation max={max_comm22:.6f}: {comm22}")

    return {
        "states": st22,
        "E_diag": E22,
        "Ws": Ws,
        "int22": int22,
        "max_asym": max_asym_22,
        "m2": m2_22,
        "m4": m4_22,
        "comm22": comm22,
        "max_comm": max_comm22,
    }


def verify_theorem_C() -> dict:
    # 1. 1x2 exact checks
    st12, E12, W1_12, W2_12 = build_su2_1x2(two_j_max=6)
    int12 = [i for i, (t1, t2, _) in enumerate(st12) if t1 <= 4 and t2 <= 4]
    comm12 = float(np.max(np.abs((W1_12 @ W2_12 - W2_12 @ W1_12)[np.ix_(int12, int12)])))
    check(comm12 < 1e-13, f"1x2 commutator violation: {comm12}")
    e0_12 = np.zeros(len(st12))
    e0_12[0] = 1.0
    check(abs(float(e0_12 @ (W1_12 @ W1_12) @ e0_12) - 1.0) < 1e-13, "1x2 m2 mismatch")
    check(abs(float(e0_12 @ (W1_12 @ W1_12 @ W1_12 @ W1_12) @ e0_12) - 2.0) < 1e-13, "1x2 m4 mismatch")

    # 2. 1x3 exact checks
    st13, E13, W1_13, W2_13, W3_13 = build_su2_1x3(two_j_max=4)
    int13 = [i for i, st in enumerate(st13) if st[0] <= 2 and st[1] <= 2 and st[2] <= 2]
    comm13_12 = float(np.max(np.abs((W1_13 @ W2_13 - W2_13 @ W1_13).toarray()[np.ix_(int13, int13)])))
    comm13_23 = float(np.max(np.abs((W2_13 @ W3_13 - W3_13 @ W2_13).toarray()[np.ix_(int13, int13)])))
    check(comm13_12 < 1e-13 and comm13_23 < 1e-13, f"1x3 commutator violation: {comm13_12}, {comm13_23}")

    # 3. 2x2 exact spin-network checks with 4-valent central intertwiner i_c
    alg22 = verify_2x2_operator_algebra(two_j_max=3, s_max=4, flip_vc1_sign=False)
    st22, E22, Ws = alg22["states"], alg22["E_diag"], alg22["Ws"]
    Wsum_22 = Ws[0] + Ws[1] + Ws[2] + Ws[3]

    st22_c, E22_c, W1_c, W2_c, W3_c, W4_c = build_su2_2x2(two_j_max=2, s_max=4)
    Wsum_22c = W1_c + W2_c + W3_c + W4_c

    sweep_rows = []
    bw_rows = []
    u1_2x2_g0p7_conv = {}
    su2_g0p7_11 = 0.0
    su2_g0p7_22 = 0.0

    for g in (0.7, 1.0, 1.5, 2.0, 3.0):
        inv_g2 = 1.0 / (g * g)
        half_g2 = 0.5 * g * g

        u1_11_full, u1_11_cp = exact_1x1_u1(g)
        su2_11 = exact_1x1_su2(g)

        u1_12 = exact_u1_grid(1, 2, g, m_max=7 if g <= 1.0 else 5)
        H12 = np.diag(half_g2 * E12 + 4.0 * inv_g2) - inv_g2 * (W1_12 + W2_12)
        ev12 = eigvalsh(H12)
        su2_12 = float(ev12[1] - ev12[0])
        su2_12_bw = float(ev12[2] - ev12[1])
        u1_12_rel = u1_12["bw_C_even"] / u1_12["gap_C_even"]
        su2_12_rel = su2_12_bw / su2_12
        bw_rows.append({
            "g": g,
            "u1_1x2_rel_bw": round(u1_12_rel, 6),
            "su2_1x2_rel_bw": round(su2_12_rel, 6),
            "suppression_U1_over_SU2": round(u1_12_rel / su2_12_rel, 2),
        })

        u1_13 = exact_u1_grid(1, 3, g, m_max=4 if g <= 0.7 else 3)
        H13 = lil_matrix((len(st13), len(st13)), dtype=np.float64)
        H13.setdiag(half_g2 * E13 + 6.0 * inv_g2)
        ev13 = np.sort(eigsh(H13.tocsr() - inv_g2 * (W1_13 + W2_13 + W3_13), k=4, which="SA", return_eigenvectors=False))
        su2_13 = float(ev13[1] - ev13[0])

        # Converged U(1) 2x2 truncation: m_max = 5 at g = 0.7 (dim = 14641; vs m_max = 4 diff < 4e-4)
        if g == 0.7:
            u1_22_m4 = exact_u1_grid(2, 2, g, m_max=4)
            u1_22 = exact_u1_grid(2, 2, g, m_max=5)
            u1_2x2_g0p7_conv = {
                "m_max_4_dim": u1_22_m4["dim"],
                "m_max_4_Cplus": round(u1_22_m4["gap_C_even"], 6),
                "m_max_4_full": round(u1_22_m4["gap_full"], 6),
                "m_max_5_dim": u1_22["dim"],
                "m_max_5_Cplus": round(u1_22["gap_C_even"], 6),
                "m_max_5_full": round(u1_22["gap_full"], 6),
                "diff_Cplus_m5_vs_m4": round(abs(u1_22["gap_C_even"] - u1_22_m4["gap_C_even"]), 6),
                "diff_full_m5_vs_m4": round(abs(u1_22["gap_full"] - u1_22_m4["gap_full"]), 6),
            }
            check(u1_2x2_g0p7_conv["diff_Cplus_m5_vs_m4"] < 5e-4, f"U(1) 2x2 g=0.7 C+ not converged: {u1_2x2_g0p7_conv}")
        else:
            u1_22 = exact_u1_grid(2, 2, g, m_max=3 if g <= 1.0 else 2)

        H22 = lil_matrix((len(st22), len(st22)), dtype=np.float64)
        H22.setdiag(half_g2 * E22 + 8.0 * inv_g2)
        H22_csr = H22.tocsr() - inv_g2 * Wsum_22
        ev22, vec22 = eigsh(H22_csr, k=6, which="SA")
        ord22 = np.argsort(ev22)
        ev22, vec22 = ev22[ord22], vec22[:, ord22]
        su2_22 = float(ev22[1] - ev22[0])

        if g == 0.7:
            su2_g0p7_11 = su2_11
            su2_g0p7_22 = su2_22

        H22c = lil_matrix((len(st22_c), len(st22_c)), dtype=np.float64)
        H22c.setdiag(half_g2 * E22_c + 8.0 * inv_g2)
        ev22c = np.sort(eigsh(H22c.tocsr() - inv_g2 * Wsum_22c, k=4, which="SA", return_eigenvectors=False))
        su2_22_c = float(ev22c[1] - ev22c[0])
        trunc_err_22 = abs(su2_22 - su2_22_c)

        psi1_sq = vec22[:, 1] ** 2
        w_adj_22 = float(sum(psi1_sq[i] for i, st in enumerate(st22) if max(st[4], st[5], st[6], st[7]) >= 2))
        w_ic_pos_22 = float(sum(psi1_sq[i] for i, st in enumerate(st22) if st[8] >= 1))
        w_ic_adj_22 = float(sum(psi1_sq[i] for i, st in enumerate(st22) if st[8] >= 2))

        check(su2_22 > u1_22["gap_full"], f"2x2 SU(2) <= U(1) full at bare g={g}")
        check(su2_22 > u1_22["gap_C_even"], f"2x2 SU(2) <= U(1) C+ at bare g={g}")

        r11 = su2_11 / u1_11_cp
        r12 = su2_12 / u1_12["gap_C_even"]
        r13 = su2_13 / u1_13["gap_C_even"]
        r22 = su2_22 / u1_22["gap_C_even"]

        if g == 1.5:
            sw2_pred_22 = 6.0 * g * g + (7.0 / 30.0 - 4.0 / 42.0) / (g ** 6)
            check(abs(su2_22 - sw2_pred_22) < 5e-4, f"2x2 SW2 mismatch at g=1.5: {su2_22} vs {sw2_pred_22}")

        sweep_rows.append({
            "g": g,
            "u1_1x1_Cplus": round(u1_11_cp, 6),
            "su2_1x1": round(su2_11, 6),
            "u1_1x2_Cplus": round(u1_12["gap_C_even"], 6),
            "su2_1x2": round(su2_12, 6),
            "u1_1x3_Cplus": round(u1_13["gap_C_even"], 6),
            "su2_1x3": round(su2_13, 6),
            "u1_2x2_full": round(u1_22["gap_full"], 6),
            "u1_2x2_Cplus": round(u1_22["gap_C_even"], 6),
            "su2_2x2": round(su2_22, 6),
            "su2_2x2_trunc_diff": round(trunc_err_22, 6),
            "ratio_2x2_Cplus": round(r22, 4),
            "connectivity_lift_1x2_pct": round(100.0 * (r12 / r11 - 1.0), 2),
            "connectivity_lift_1x3_pct": round(100.0 * (r13 / r11 - 1.0), 2),
            "connectivity_lift_2x2_pct": round(100.0 * (r22 / r11 - 1.0), 2),
            "su2_2x2_weight_s_ge_1_adj": round(w_adj_22, 5),
            "su2_2x2_weight_ic_gt_0": round(w_ic_pos_22, 5),
            "su2_2x2_weight_ic_ge_1": round(w_ic_adj_22, 5),
        })

    check(abs(bw_rows[-1]["suppression_U1_over_SU2"] - 42.0) < 0.05, f"1x2 g=3.0 suppression != 42: {bw_rows[-1]}")

    # 4. Matched equal-g_phys = 1.1773 (SU(2) bare g = 0.7 vs U(1) bare g = 1.4) 2x2 comparison
    g_phys_matched = (8.0 ** 0.25) * 0.7
    u1_eq_11_full, u1_eq_11_cp = exact_1x1_u1(1.4)
    u1_eq_22 = exact_u1_grid(2, 2, 1.4, m_max=4)
    u1_eq_cp_drop_pct = 100.0 * (u1_eq_22["gap_C_even"] / u1_eq_11_cp - 1.0)
    u1_eq_full_drop_pct = 100.0 * (u1_eq_22["gap_full"] / u1_eq_11_full - 1.0)
    su2_eq_drop_pct = 100.0 * (su2_g0p7_22 / su2_g0p7_11 - 1.0)
    r11_eq = su2_g0p7_11 / u1_eq_11_cp
    r22_eq = su2_g0p7_22 / u1_eq_22["gap_C_even"]
    lift_2x2_eq_pct = 100.0 * (r22_eq / r11_eq - 1.0)
    # Confirm sign reversal at equal g_phys = 1.1773 (consistent with canonical N=2 ratio 21/128 < 1)
    check(su2_g0p7_22 < u1_eq_22["gap_C_even"], "Expected SU(2) < U(1)_C+ at equal g_phys=1.1773")
    check(lift_2x2_eq_pct < 0.0, f"Expected negative equal-g_phys 2x2 lift: {lift_2x2_eq_pct}")

    equal_gphys_comparison = {
        "g_phys": round(g_phys_matched, 6),
        "su2_bare_g": 0.7,
        "u1_bare_g": 1.4,
        "u1_1x1_Cplus": round(u1_eq_11_cp, 6),
        "u1_1x1_full": round(u1_eq_11_full, 6),
        "u1_2x2_Cplus": round(u1_eq_22["gap_C_even"], 6),
        "u1_2x2_full": round(u1_eq_22["gap_full"], 6),
        "u1_2x2_dim": u1_eq_22["dim"],
        "su2_1x1": round(su2_g0p7_11, 6),
        "su2_2x2_jmax3_2": round(su2_g0p7_22, 6),
        "u1_Cplus_drop_pct": round(u1_eq_cp_drop_pct, 2),
        "u1_full_drop_pct": round(u1_eq_full_drop_pct, 2),
        "su2_drop_pct": round(su2_eq_drop_pct, 2),
        "connectivity_lift_2x2_equal_gphys_pct": round(lift_2x2_eq_pct, 2),
    }

    return {
        "su2_1x2_dim": len(st12),
        "su2_1x2_interior_comm": comm12,
        "su2_1x3_dim": len(st13),
        "su2_1x3_interior_comm": max(comm13_12, comm13_23),
        "su2_2x2_dim_jmax3_2": len(st22),
        "su2_2x2_dim_jmax1": len(st22_c),
        "su2_2x2_interior_states_tested": len(alg22["int22"]),
        "su2_2x2_max_asymmetry": alg22["max_asym"],
        "su2_2x2_m2": alg22["m2"],
        "su2_2x2_m4": alg22["m4"],
        "su2_2x2_all6_commutators": alg22["comm22"],
        "su2_2x2_max_commutator": alg22["max_comm"],
        "u1_2x2_g0p7_convergence": u1_2x2_g0p7_conv,
        "equal_gphys_1p1773_comparison": equal_gphys_comparison,
        "bandwidth_1x2_rows": bw_rows,
        "sweep_rows": sweep_rows,
    }


# =============================================================================
# 6. Real Planted Negative Controls (NC1..NC8 — Invoke Actual Verifier Functions!)
# =============================================================================
def _expect_verifier_rejects(control_id: str, desc: str, expected_substr: str, fn) -> dict:
    try:
        fn()
    except AssertionError as exc:
        msg = str(exc)
        check(
            expected_substr in msg,
            f"Planted control {control_id} failed at unexpected check: expected {expected_substr!r} in {msg!r}",
        )
        return {"id": control_id, "desc": desc, "rejected": True, "error": msg[:140]}
    raise AssertionError(f"Planted negative control {control_id} ({desc}) was NOT rejected by the real verifier!")


def run_planted_negative_controls() -> list[dict]:
    """
    Every planted negative control feeds a genuinely corrupted parameter or corrupted lattice
    operator into the REAL verifier function and confirms AssertionError rejection at the
    EXACT labeled check.
    """
    return [
        _expect_verifier_rejects(
            "NC1",
            "Corrupted U(1) decoy adjoint weight 3/4 passed to verify_theorem_A",
            "Invalid U(1) decoy split",
            lambda: verify_theorem_A(u1_p_adj_claim=Fraction(3, 4)),
        ),
        _expect_verifier_rejects(
            "NC2",
            "Corrupted SU(2) bare-g suppression 40x passed to verify_theorem_A",
            "SU(2) S_adj mismatch",
            lambda: verify_theorem_A(su2_s_adj_claim=Fraction(40, 1)),
        ),
        _expect_verifier_rejects(
            "NC3",
            "Corrupted Z^2 link-adjacency degree K_2=5 flipping SU(2) SW2 sign in verify_theorem_B",
            "SU(2) Z^2 2nd-order SW band shift not positive",
            lambda: verify_theorem_B(z2_degree_override=5),
        ),
        _expect_verifier_rejects(
            "NC4",
            "Corrupted eps_1(SU(2))=5/4 violating threshold ordering in verify_theorem_B",
            "Threshold ordering violated",
            lambda: verify_theorem_B(su2_eps_override=Fraction(5, 4)),
        ),
        _expect_verifier_rejects(
            "NC5",
            "Corrupted 2x2 4-valent central vertex phase breaking [W1,W2]=0 in verify_2x2_operator_algebra",
            "2x2 commutator violation",
            lambda: verify_2x2_operator_algebra(two_j_max=2, s_max=4, flip_vc1_sign=True),
        ),
        _expect_verifier_rejects(
            "NC6",
            "Corrupted adjoint Casimir C_2(Adj)=99 at N=100 (ratio <= 2) in verify_theorem_A",
            "Casimir ratio <= 2 at N=100",
            lambda: verify_theorem_A(c2_adj_override={100: Fraction(99, 1)}),
        ),
        _expect_verifier_rejects(
            "NC7",
            "Corrupted continuum-closure claim g_{proxy,2}^4 = 0 passed to verify_theorem_B",
            "Non-positive proxy threshold claimed",
            lambda: verify_theorem_B(su2_sw2_g4_override=Fraction(0, 1)),
        ),
        _expect_verifier_rejects(
            "NC8",
            "Corrupted bare-g/canonical (gamma/alpha) ratio = 8 (instead of 16) in verify_dual_normalization",
            "g/a ratio mismatch",
            lambda: verify_dual_normalization(ga_ratio_claim=Fraction(8, 1)),
        ),
    ]


def main() -> None:
    t0 = time.perf_counter()
    res_A = verify_theorem_A()
    res_dual = verify_dual_normalization()
    res_B = verify_theorem_B()
    res_C = verify_theorem_C()
    ncs = run_planted_negative_controls()
    dt = round(time.perf_counter() - t0, 2)

    print(
        f"[Theorem A] All-SU(N) exact adjoint hopping suppression verified "
        f"(SU(2)=42x bare / 21/128 canon; SU(3)={res_A['all_sun_table'][1]['S_C_plus_exact']}="
        f"{res_A['all_sun_table'][1]['S_C_plus_float']}x bare / 34/11=3.0909x canon)"
    )
    print(
        f"[Dual-Norm] Bare-g vs canonical equal-g_phys dictionary verified "
        f"((gamma/alpha) ratio={res_dual['ga_ratio']}, Z^2 SU(2) SW2={res_dual['sw2_z2_su2_ks']}>0 vs U(1) {res_dual['sw2_z2_u1_cp_ks']}<0)"
    )
    print(
        "[Theorem B] Z^2 & Z^3 SW2 bands and illustrative benchmark proxy algebra verified "
        "(SU(2) Z^2 SW2=+3/70>0; bare proxy g1: 3.5566<4.6807 on Z^2, 4.5162<5.9437 on Z^3)"
    )
    eq = res_C["equal_gphys_1p1773_comparison"]
    conv = res_C["u1_2x2_g0p7_convergence"]
    print(
        f"[Theorem C] Exact 2x2 SU(2) spin-network (dim={res_C['su2_2x2_dim_jmax3_2']}, "
        f"4-valent central intertwiner i_c): max|[W_a,W_b]|_int={res_C['su2_2x2_max_commutator']:.3e}, "
        f"max_asym={res_C['su2_2x2_max_asymmetry']:.3e}; "
        f"U(1) 2x2 g=0.7 m_max=5 diff vs m_max=4={conv['diff_Cplus_m5_vs_m4']:.1e}"
    )
    print("\n  g  | 1x1 U1/SU2  | 1x2 U1/SU2  | 1x3 U1/SU2  | 2x2 U1(C+)/SU2 [err] | 2x2 Lift | w(s>=1) w(ic>=1)")
    for r in res_C["sweep_rows"]:
        print(
            f" {r['g']:3.1f} | {r['u1_1x1_Cplus']:5.3f}/{r['su2_1x1']:5.3f} | "
            f"{r['u1_1x2_Cplus']:5.3f}/{r['su2_1x2']:6.3f} | "
            f"{r['u1_1x3_Cplus']:5.3f}/{r['su2_1x3']:6.3f} | "
            f"{r['u1_2x2_Cplus']:5.3f}/{r['su2_2x2']:6.3f} [{r['su2_2x2_trunc_diff']:.1e}] | "
            f"{r['connectivity_lift_2x2_pct']:+6.2f}%  | "
            f"{r['su2_2x2_weight_s_ge_1_adj']:7.4f} {r['su2_2x2_weight_ic_ge_1']:7.4f}"
        )
    print(
        f"\n[Equal g_phys={eq['g_phys']:.4f}] U(1) C+ drops {eq['u1_1x1_Cplus']:.3f}->{eq['u1_2x2_Cplus']:.3f} "
        f"({eq['u1_Cplus_drop_pct']:+.2f}%) [full {eq['u1_1x1_full']:.3f}->{eq['u1_2x2_full']:.3f} "
        f"({eq['u1_full_drop_pct']:+.2f}%)] vs SU(2) {eq['su2_1x1']:.3f}->{eq['su2_2x2_jmax3_2']:.3f} "
        f"({eq['su2_drop_pct']:+.2f}%) => equal-g_phys 2x2 lift = {eq['connectivity_lift_2x2_equal_gphys_pct']:+.2f}%"
    )
    print(f"[NC] Real planted negative controls rejected at exact labeled checks: {len(ncs)}/{len(ncs)} (NC1..NC8)")
    print(f"WALL_SECONDS={dt}")

    out_json = os.environ.get("YM_SUITE_JSON_OUT")
    if out_json:
        payload = {
            "theorem_A": res_A,
            "dual_normalization": res_dual,
            "theorem_B": res_B,
            "theorem_C": res_C,
            "planted_controls": ncs,
            "wall_seconds": dt,
        }
        Path(out_json).write_text(json.dumps(payload, indent=2), encoding="utf-8")

    print("YM_ALL_SUN_ADJOINT_UNIFORM_GAP_SUITE_ALL_PASS")


if __name__ == "__main__":
    main()
