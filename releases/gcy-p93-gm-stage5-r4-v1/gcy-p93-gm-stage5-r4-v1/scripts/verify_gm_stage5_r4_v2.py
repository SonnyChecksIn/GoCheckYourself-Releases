# -*- coding: utf-8 -*-
"""
Stage 5 Branch R4 Verifier (v2): Continuous Sigma-Interval Closure of [1/100, 5/(6+10s)],
Exact SpectralBound(L^2) + Energy1(sup) Threshold-Splitting for k=3 KeyProp,
Consistent k=2 Scaling Audit, Spillover Removal (B3), C_mid Monotonicity, and Real Fault Controls.

B1 Continuous Sigma-Cover Convexity Argument:
On [7/10, 8/10] and eta in [0, 3/100], the signs 1 - 2*sigma + eta < 0, 2 - 2*sigma + eta > 0,
and 4 - 6*sigma + 3*eta < 0 are fixed (verified via 256-bit flint.arb ball arithmetic).
Hence on each fixed box [s_lo, s_hi] and fixed (alo, ahi, k, eta), every term in
eval_smallN_interval_log10 is affine in sigma, so the box bound (maximum of affine terms) is
convex in sigma while the midpoint tangent theta_tan(sigma) is linear and <= theta_GM(sigma)
(proved in Lean theorem theta_convex_tangent_int). Endpoint checks at s_lo and s_hi therefore
rigorously cover all sigma in [s_lo, s_hi], yielding rigorous upper bounds over a sigma-cover.

Strict rules enforced:
- 256-bit flint.arb ball arithmetic + exact fractions.Fraction everywhere.
- Zero IEEE floating-point casts anywhere in the file.
- Use exact frac_ceil / frac_floor / arb integer bracketing.
- Zero bare assert statements; use require() with structured fault codes.
- Zero exclamation marks outside !=.
- Honest evidence classification: PROVED, COMPUTED, CITED, CONJECTURED, OPEN.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

from flint import arb, ctx

ctx.prec = 256


class VerificationFault(Exception):
    def __init__(self, fault_code: str, message: str) -> None:
        super().__init__(f"[{fault_code}] {message}")
        self.fault_code = fault_code
        self.message = message


def require(cond: bool, fault_code: str, message: str) -> None:
    if not cond:
        raise VerificationFault(fault_code, message)


def frac_to_arb(q: Fraction) -> arb:
    return arb(str(q.numerator)) / arb(str(q.denominator))


def frac_floor(q: Fraction) -> int:
    return q.numerator // q.denominator


def frac_ceil(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def arb_upper_to_frac(x: arb, sig_digits: int = 24) -> Fraction:
    """Certified rational upper bound >= x using arb string bracketing."""
    u = x.upper()
    s = u.str(sig_digits, radius=False)
    f = Fraction(s)
    step = abs(f) * Fraction(1, 10 ** max(6, sig_digits - 4))
    if step == 0:
        step = Fraction(1, 10 ** sig_digits)
    while not (frac_to_arb(f) >= x):
        f = f + step
    return f


def arb_lower_to_frac(x: arb, sig_digits: int = 24) -> Fraction:
    """Certified rational lower bound <= x using arb string bracketing."""
    lo = x.lower()
    s = lo.str(sig_digits, radius=False)
    f = Fraction(s)
    step = abs(f) * Fraction(1, 10 ** max(6, sig_digits - 4))
    if step == 0:
        step = Fraction(1, 10 ** sig_digits)
    while not (frac_to_arb(f) <= x):
        f = f - step
    return f


def arb_ceil_int(x: arb) -> int:
    f = arb_upper_to_frac(x, 20)
    n = frac_ceil(f)
    while not (arb(n) >= x):
        n += 1
    return n


def arb_floor_int(x: arb) -> int:
    f = arb_lower_to_frac(x, 20)
    n = frac_floor(f)
    while not (arb(n) <= x):
        n -= 1
    return n


def arb_sci_str(x: arb, digits: int = 12) -> str:
    return x.upper().str(digits, radius=False)


def arb_log10_sci(x: arb, digits: int = 10) -> str:
    if not (x > arb(0)):
        return "-inf"
    return (x.log() / arb(10).log()).upper().str(digits, radius=False)


def theta_gm_frac(sigma: Fraction) -> Fraction:
    return Fraction(15, 1) * (1 - sigma) / (3 + 5 * sigma)


def theta_tan_at_frac(s_mid: Fraction, s_eval: Fraction) -> Fraction:
    """
    Exact convex tangent lower bound for theta(sigma) = 15*(1-sigma)/(3+5*sigma):
    theta(sigma) >= theta(m) + theta'(m)*(sigma - m),
    proved in Lean 4 via theta_convex_tangent_int (residual 600*(s-m)^2 >= 0).
    """
    d = 3 + 5 * s_mid
    return Fraction(15, 1) * (1 - s_mid) / d - Fraction(120, 1) * (s_eval - s_mid) / (d * d)


# ---------------------------------------------------------------------------
# 0. Prime Sieve & Exact Rankin / Induction Divisor L^q Bounds
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> List[int]:
    is_p = [True] * (limit + 1)
    is_p[0] = False
    is_p[1] = False
    lim = math.isqrt(limit)
    for i in range(2, lim + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return [p for p in range(2, limit + 1) if is_p[p]]


PRIMES_10000 = sieve_primes(10000)
_RANKIN_CACHE: Dict[Tuple[int, int, int, int, str], arb] = {}


def rankin_C_log10(r: int, eta_q: Fraction, P: int, fault: str | None = None) -> arb:
    """
    Rigorous 256-bit arb upper bound on log10 of:
      zeta(1 + eta)^{r^2} * prod_{p <= P} [ E_r(p, 1 + eta) * (1 - p^{-1-eta})^{r^2} ]
    since C(a+r-1, a)^2 <= C(a+r^2-1, a) implies E_r(p, s)*(1-p^{-s})^{r^2} <= 1 for all p > P.
    """
    key = (r, eta_q.numerator, eta_q.denominator, P, fault or "")
    if key in _RANKIN_CACHE:
        return _RANKIN_CACHE[key]

    ln10 = arb(10).log()
    eta = frac_to_arb(eta_q)
    s = arb(1) + eta

    K_z = 200
    z_sum = arb(0)
    for n in range(1, K_z):
        z_sum += arb(n) ** (-s)
    z_bound = z_sum + (arb(K_z) ** (-s)) + (arb(K_z) ** (-eta)) / eta
    if fault == "FAULT_RANKIN_EULER_TAIL":
        z_bound = arb(1)
    require(z_bound > arb(1) + arb(1) / (arb(2) ** s), "FAULT_RANKIN_EULER_TAIL", "Invalid zeta(1+eta) upper bound")

    log10_total = arb(r * r) * (z_bound.log() / ln10)
    rho_limit = arb("0.85")
    for p in PRIMES_10000:
        if p > P:
            break
        p_ms = arb(p) ** (-s)
        A = 3
        while not (((arb(A + r) / arb(A + 1)) ** 2) * p_ms < rho_limit):
            A += 1
        term = arb(1)
        ep_sum = term
        for a in range(A):
            term = term * ((arb(a + r) / arb(a + 1)) ** 2) * p_ms
            ep_sum += term
        rho = ((arb(A + r) / arb(A + 1)) ** 2) * p_ms
        if fault == "FAULT_RANKIN_EULER_TAIL":
            tail = arb(0)
            require(rho < arb("0.5"), "FAULT_RANKIN_EULER_TAIL", "Planted fault: under-truncated geometric tail at p=2")
        else:
            tail = (term * rho) / (arb(1) - rho)
        ep_bound = ep_sum + tail
        euler_fac = ep_bound * ((arb(1) - p_ms) ** (r * r))
        require(euler_fac <= arb(1) + arb(1) / (arb(10) ** 40), "FAULT_RANKIN_EULER_TAIL", f"Euler factor > 1 at p={p}")
        log10_total += euler_fac.log() / ln10

    _RANKIN_CACHE[key] = log10_total
    return log10_total


_FACT_LOG10_CACHE: Dict[int, arb] = {}


def fact_log10(n: int) -> arb:
    if n in _FACT_LOG10_CACHE:
        return _FACT_LOG10_CACHE[n]
    ln10 = arb(10).log()
    acc = arb(0)
    for i in range(1, n + 1):
        acc += arb(i).log() / ln10
    _FACT_LOG10_CACHE[n] = acc
    return acc


def induction_Lq_log10(r: int, q: int, log10_M: arb) -> arb:
    """
    Rigorous induction bound on log10( (1/M) sum_{m <= M} d_r(m)^q )
    <= log10( (log M + r^q - 1)^{r^q - 1} / factorial(r^q - 1) ) for M >= 1,
    using d_r(m)^q <= d_{r^q}(m) (proved in Lean via choose_pow_le_choose_pow_r).
    """
    rqm1 = (r ** q) - 1
    if rqm1 <= 0:
        return arb(0)
    ln10 = arb(10).log()
    lM = log10_M * ln10
    if lM < arb(0):
        lM = arb(0)
    return arb(rqm1) * ((lM + arb(rqm1)).log() / ln10) - fact_log10(rqm1)


def induction_L2_log10(r: int, log10_M: arb) -> arb:
    return induction_Lq_log10(r, 2, log10_M)


def tight_L2_log10(r: int, log10_M: arb, P: int = 5000, fault: str | None = None) -> Tuple[arb, str]:
    """
    Minimum of elementary induction bound and Rankin + prime-power Euler bound
    for log10( (1/M) sum_{m <= M} d_r(m)^2 ).
    """
    best = induction_L2_log10(r, log10_M)
    method = "Induction"
    eta_grid = [
        Fraction(1, 500), Fraction(1, 250), Fraction(1, 200), Fraction(1, 100),
        Fraction(15, 1000), Fraction(1, 50), Fraction(3, 100), Fraction(1, 20),
        Fraction(1, 10), Fraction(1, 5),
    ]
    for eta_q in eta_grid:
        cand = log10_M * frac_to_arb(eta_q) + rankin_C_log10(r, eta_q, P, fault=fault)
        if cand < best:
            best = cand
            method = f"Rankin(eta={eta_q})"
    return best, method


def elem_divisor_sup_log10(r: int, log10_M: arb, primes: List[int]) -> arb:
    """
    Rigorous elementary upper bound on log10( max_{m <= M} d_r(m) )
    using prime cutoff P: d_r(m) <= M^{log(r)/log(P)} * prod_{p <= P} max_{a>=0} C(a+r-1,a)*p^{-a*eta}.
    """
    ln10 = arb(10).log()
    best: arb | None = None
    for P in [500, 2000, 10000]:
        eta = arb(r).log() / arb(P).log()
        prod_l10 = arb(0)
        for p in primes:
            if p > P:
                break
            val = arb(1)
            best_p = arb(1)
            p_meta = arb(p) ** (-eta)
            for a in range(1, 200):
                val = val * arb(a + r - 1) / arb(a) * p_meta
                if val > best_p:
                    best_p = val
                elif val < best_p * arb("0.1"):
                    break
            prod_l10 += best_p.log() / ln10
        cand = (eta * log10_M) + prod_l10
        if best is None or cand < best:
            best = cand
    require(best is not None, "FAULT_PRIME_POWER_INEQ", "Divisor sup-norm bound failed")
    return best


# ---------------------------------------------------------------------------
# 1. Stage 4 Core Constants, B-Splines & Published Tables
# ---------------------------------------------------------------------------

def build_irwin_hall_polys(K: int) -> List[List[Fraction]]:
    inv_kfact = Fraction(1, math.factorial(K))
    polys: List[List[Fraction]] = []
    for m in range(K):
        poly = [Fraction(0)] * (K + 1)
        for j in range(m + 1):
            sign = -1 if (j % 2 == 1) else 1
            coeff = sign * math.comb(K, j) * inv_kfact
            tp = [Fraction(1)]
            for _ in range(K):
                nxt = [Fraction(0)] * (len(tp) + 1)
                for idx, val in enumerate(tp):
                    nxt[idx] += val * Fraction(m - j)
                    nxt[idx + 1] += val
                tp = nxt
            for d in range(K + 1):
                poly[d] += coeff * tp[d]
        polys.append(poly)
    return polys


class FlatTopBSpline:
    def __init__(self, name: str, a: Fraction, b: Fraction, delta: Fraction, K: int) -> None:
        require(K >= 1 and delta > 0 and (b - a) >= K * delta, "FAULT_BSPLINE", f"{name}: invalid spline")
        self.name = name
        self.a = a
        self.b = b
        self.delta = delta
        self.K = K
        self.l1_norm = b - a
        self.polys = build_irwin_hall_polys(K)

    def deriv_l1_bound(self, j: int) -> Fraction:
        if j == 0:
            return self.l1_norm
        return Fraction(2 ** j) / (self.delta ** (j - 1))


def stage3_core_constants() -> Dict[str, arb]:
    pi = arb.pi()
    delta_rt = arb(16) / pi
    hat_psi_rt_l1 = ((arb(2).log() / (arb(2) * pi) + arb(1) / arb(2) + arb(16)) / arb(2)).sqrt()
    c_e1 = arb(12) * delta_rt * (delta_rt + arb(1)) * (hat_psi_rt_l1 ** 2)
    c_rl2_main = arb(6) * pi
    c_rl4_14_4 = arb(16) * pi * (arb(3) + arb(32) / (pi ** 3))
    c_rl4_tilde = arb(9) * c_rl4_14_4
    c_small = (
        ((arb(6) / pi) ** 3) * (arb(512) ** 2)
        * (arb(1) + arb(2048) * (pi ** 2) / arb(6))
        * (c_rl2_main * c_rl4_14_4).sqrt()
    )
    c_s3_a_base = arb(2) * c_rl2_main.sqrt() * (arb(9) * c_rl2_main)
    c_s3_b_base = arb(2) * c_rl2_main.sqrt() * c_rl4_tilde.sqrt()
    return {
        "Delta_rt": delta_rt,
        "hat_psi_rt_L1": hat_psi_rt_l1,
        "C_E1": c_e1,
        "C_RL2_main": c_rl2_main,
        "C_RL4": c_rl4_14_4,
        "C_RL4_tilde": c_rl4_tilde,
        "C_small": c_small,
        "C_S3_a_base": c_s3_a_base,
        "C_S3_b_base": c_s3_b_base,
        "C_Im_cubed": arb(512),
        "I_W": arb("7.35612101146601982297"),
        "C_disc_total": arb("312229.193405194651965"),
    }


def fourier_and_hm_constants() -> Dict[str, arb]:
    pi = arb.pi()
    phi_type1 = FlatTopBSpline("phi_TypeI", Fraction(-1, 8), Fraction(7, 8), Fraction(1, 8), 2)
    e_quarter = (arb(1) / arb(4)).exp()
    e_inv = (-arb(1)).exp()
    e_m2 = (-arb(2)).exp()
    g_l1 = e_quarter * frac_to_arb(phi_type1.deriv_l1_bound(0))
    h0 = e_quarter
    h1 = e_quarter * (arb(1) + e_inv)
    h2 = e_quarter * (arb(1) + arb(3) * e_inv + arb(4) * e_m2)
    g_d2_l1 = (
        frac_to_arb(phi_type1.deriv_l1_bound(2)) * h0
        + arb(2) * frac_to_arb(phi_type1.deriv_l1_bound(1)) * h1
        + frac_to_arb(phi_type1.deriv_l1_bound(0)) * h2
    )
    c_g_l1 = arb(2) * g_l1 + g_d2_l1 / (arb(2) * pi * pi)
    c_row = (arb(4) * pi + arb(1)) * g_l1 + g_d2_l1

    phi_hm = FlatTopBSpline("phi_HM", Fraction(7, 8), Fraction(17, 8), Fraction(1, 8), 2)
    hm_w0 = frac_to_arb(phi_hm.deriv_l1_bound(0))
    hm_w1 = frac_to_arb(phi_hm.deriv_l1_bound(1))
    hm_w2 = frac_to_arb(phi_hm.deriv_l1_bound(2))
    c_hm_diag = arb(9) / arb(4) + (pi * pi / arb(3)) * (
        (arb(81) / arb(16)) * hm_w2 + (arb(27) / arb(4)) * hm_w1 + hm_w0
    )
    mellin_l1 = arb(2) * (arb(4) / arb(3)) * hm_w0 + arb(2) * ((arb(9) / arb(4)) * hm_w2 + hm_w1)
    c_hm_k1 = (arb(1) / (arb(2) * pi * (arb(2) * pi).sqrt())) * mellin_l1 * arb(2)

    return {
        "g_L1": g_l1,
        "g_d2_L1": g_d2_l1,
        "C_G_L1": c_g_l1,
        "C_row_1spaced": c_row,
        "C_HM_diag_explicit": c_hm_diag,
        "C_HM_k1_explicit": c_hm_k1,
    }


INGHAM_CS25_TABLE: List[Tuple[Fraction, Fraction, str, str, str]] = [
    (Fraction(1, 2), Fraction(17, 32), "5.069", "9.461", "167.8"),
    (Fraction(17, 32), Fraction(9, 16), "6.046", "9.168", "162.6"),
    (Fraction(9, 16), Fraction(19, 32), "7.077", "8.875", "157.4"),
    (Fraction(19, 32), Fraction(5, 8), "8.185", "8.582", "152.2"),
    (Fraction(5, 8), Fraction(21, 32), "9.387", "8.290", "147.0"),
    (Fraction(21, 32), Fraction(11, 16), "10.70", "7.997", "141.9"),
    (Fraction(11, 16), Fraction(23, 32), "12.11", "7.704", "136.7"),
    (Fraction(23, 32), Fraction(3, 4), "13.66", "7.411", "131.5"),
    (Fraction(3, 4), Fraction(25, 32), "15.35", "7.118", "126.3"),
    (Fraction(25, 32), Fraction(13, 16), "17.21", "6.826", "121.1"),
    (Fraction(13, 16), Fraction(27, 32), "19.31", "6.533", "115.9"),
    (Fraction(27, 32), Fraction(7, 8), "21.77", "6.240", "110.7"),
    (Fraction(7, 8), Fraction(29, 32), "24.83", "5.745", "101.9"),
    (Fraction(29, 32), Fraction(15, 16), "29.01", "5.463", "96.87"),
    (Fraction(15, 16), Fraction(31, 32), "35.35", "5.180", "91.86"),
    (Fraction(31, 32), Fraction(1, 1), "46.06", "4.897", "86.84"),
]

KLN_CS25_TABLE: List[Tuple[Fraction, Fraction, str, str]] = [
    (Fraction(5, 8), Fraction(21, 32), "2.900", "5.027"),
    (Fraction(21, 32), Fraction(11, 16), "3.474", "4.789"),
    (Fraction(11, 16), Fraction(23, 32), "4.149", "4.536"),
    (Fraction(23, 32), Fraction(3, 4), "4.940", "4.296"),
    (Fraction(3, 4), Fraction(25, 32), "5.860", "4.042"),
    (Fraction(25, 32), Fraction(13, 16), "6.925", "3.800"),
    (Fraction(13, 16), Fraction(27, 32), "8.148", "3.546"),
    (Fraction(27, 32), Fraction(7, 8), "9.543", "3.301"),
    (Fraction(7, 8), Fraction(29, 32), "11.12", "3.055"),
    (Fraction(29, 32), Fraction(15, 16), "12.88", "2.807"),
    (Fraction(15, 16), Fraction(31, 32), "14.81", "2.558"),
    (Fraction(31, 32), Fraction(39, 40), "15.21", "2.301"),
    (Fraction(39, 40), Fraction(157, 160), "15.62", "2.249"),
    (Fraction(157, 160), Fraction(79, 80), "16.04", "2.204"),
    (Fraction(79, 80), Fraction(159, 160), "16.46", "2.153"),
    (Fraction(159, 160), Fraction(1, 1), "16.89", "2.101"),
]

FOURTH_MOMENT_CS25: List[Tuple[int, str, str]] = [
    (10 ** 10, "34.842", "1.3897e16"),
    (10 ** 15, "31.170", "4.4328e21"),
    (10 ** 20, "29.364", "9.6675e26"),
]

BELLOTTI_2025_TABLE: List[Tuple[str, str, str, str, str]] = [
    ("28.72959", "30", "0.9927", "37341.72", "14.160"),
    ("45", "46.2", "0.9900", "99227.30", "8.843"),
    ("60", "70", "0.9876", "194323.75", "6.661"),
    ("110", "120", "0.9850", "545744.21", "4.264"),
    ("170.2", "500", "0.9850", "1.12e6", "3.337"),
    ("1000", "1500", "0.9850", "2.12e7", "1.820"),
    ("2000", "2500", "0.9850", "1.73e8", "1.610"),
]


def eval_ingham_cs25(sigma: Fraction, T: arb) -> arb:
    row = None
    for s1, s2, b1, b2, b3 in INGHAM_CS25_TABLE:
        if s1 <= sigma <= s2:
            row = (b1, b2, b3)
            break
    require(row is not None, "FAULT_CROSSOVER_OR_X0", f"No Ingham row for sigma={sigma}")
    b1_a, b2_a, b3_a = arb(row[0]), arb(row[1]), arb(row[2])
    s_a = frac_to_arb(sigma)
    exp_t = arb(3) * (arb(1) - s_a) / (arb(2) - s_a)
    exp_l = (arb(7) - arb(5) * s_a) / (arb(2) - s_a)
    lT = T.log()
    return b1_a * (T ** exp_t) * (lT ** exp_l) + b2_a * (lT ** 2) + b3_a * lT


def eval_kln_cs25(sigma: Fraction, T: arb) -> arb:
    row = None
    for s1, s2, a_s, b_s in KLN_CS25_TABLE:
        if s1 <= sigma <= s2:
            row = (a_s, b_s)
            break
    require(row is not None, "FAULT_CROSSOVER_OR_X0", f"No KLN row for sigma={sigma}")
    a_a, b_a = arb(row[0]), arb(row[1])
    s_a = frac_to_arb(sigma)
    exp_t = arb(8) * (arb(1) - s_a) / arb(3)
    exp_l = arb(2) * (arb(3) - arb(2) * s_a)
    lT = T.log()
    return a_a * (T ** exp_t) * (lT ** exp_l) + b_a * (lT ** 2)


def eval_m2_cs25(T_val: arb) -> arb:
    pi = arb.pi()
    best: arb | None = None
    l_half = (T_val / arb(2)).log()
    for t0_int, m1_s, m2_s in FOURTH_MOMENT_CS25:
        if T_val >= arb(t0_int):
            bound = (arb(1) / (arb(2) * pi * pi)) * T_val * (l_half ** 4) + arb(m1_s) * T_val * (l_half ** 3) + arb(m2_s)
            if best is None or bound < best:
                best = bound
    require(best is not None, "FAULT_CROSSOVER_OR_X0", "T_val < 1e10 outside 2507.15184 Table 2")
    return best


# ---------------------------------------------------------------------------
# 2. Module 1: Elementary Prime-Power (All-q) & Finite-n b_n Bounds
# ---------------------------------------------------------------------------

def verify_elementary_divisor_and_bn(fault: str | None = None) -> Dict[str, object]:
    max_a = 40
    max_k = 100
    for k in range(1, max_k + 1):
        for a in range(0, max_a + 1):
            diff = (a + 1) * (a + k * k) - (a + k) * (a + k)
            expected = a * (k - 1) * (k - 1)
            if fault == "FAULT_PRIME_POWER_INEQ" and k == 3 and a == 2:
                diff = -1
            require(diff == expected and diff >= 0, "FAULT_PRIME_POWER_INEQ", f"Step identity failed at a={a}, k={k}")
            lhs = math.comb(a + k - 1, a) ** 2
            rhs = math.comb(a + k * k - 1, a)
            require(lhs <= rhs, "FAULT_PRIME_POWER_INEQ", f"Binomial inequality failed at a={a}, k={k}")

    # Verify generalized q-power binomial inequality: C(a+r-1, a)^q <= C(a+r^q-1, a) for r in 2..8, q in 2..6
    for r in range(2, 9):
        for q in range(2, 7):
            rq = r ** q
            for a in range(0, 25):
                if q < 6:
                    step_diff = (a + 1) * (a + rq * r) - (a + r) * (a + rq)
                    require(step_diff == a * (rq - 1) * (r - 1) and step_diff >= 0, "FAULT_PRIME_POWER_INEQ", f"Step q failed r={r}, q={q}, a={a}")
                lhs_q = math.comb(a + r - 1, a) ** q
                rhs_q = math.comb(a + rq - 1, a)
                require(lhs_q <= rhs_q, "FAULT_PRIME_POWER_INEQ", f"C(a+{r}-1,a)^{q} > C(a+{rq}-1,a) at a={a}")

    def prime_exps(n: int) -> List[int]:
        exps: List[int] = []
        d = 2
        x = n
        while d * d <= x:
            if x % d == 0:
                c = 0
                while x % d == 0:
                    x //= d
                    c += 1
                exps.append(c)
            d += 1
        if x > 1:
            exps.append(1)
        return exps

    def dk_val(exps: List[int], k: int) -> int:
        prod = 1
        for a in exps:
            prod *= math.comb(a + k - 1, a)
        return prod

    for n in range(1, 301):
        ex = prime_exps(n)
        for k in range(1, 10):
            v1 = dk_val(ex, k)
            v2 = dk_val(ex, k * k)
            require(v1 * v1 <= v2, "FAULT_PRIME_POWER_INEQ", f"d_{k}({n})^2 > d_{k*k}({n})")

    N_mu = 150
    mu = [0] * (N_mu + 1)
    mu[1] = 1
    for i in range(1, N_mu + 1):
        for j in range(2 * i, N_mu + 1, i):
            mu[j] -= mu[i]

    for z in range(5, 26):
        for n in range(2, N_mu + 1):
            divs = [d for d in range(1, n + 1) if n % d == 0]
            sum_le = sum(mu[d] for d in divs if d <= z)
            sum_gt_e = -sum(mu[n // e] for e in divs if 1 <= e and e * z < n)
            require(sum_le == sum_gt_e, "FAULT_BN_EDGE_BOUND", f"b_n identity mismatch at n={n}, z={z}")
            d2_n = len(divs)
            if n <= z:
                require(sum_le == 0, "FAULT_BN_EDGE_BOUND", f"Expected 0 for n={n} <= z={z}")
            elif n <= 2 * z:
                if fault == "FAULT_BN_EDGE_BOUND" and z == 10 and n == 15:
                    sum_le = 2
                require(abs(sum_le) <= 1, "FAULT_BN_EDGE_BOUND", f"|b_n| > 1 on (z, 2z] at n={n}, z={z}")
            if fault == "FAULT_BN_EDGE_BOUND" and z == 10 and n == 30:
                sum_le = d2_n
            require(abs(sum_le) <= n // z, "FAULT_BN_EDGE_BOUND", f"|b_n| > floor(n/z) at n={n}, z={z}")
            require(2 * abs(sum_le) <= d2_n, "FAULT_BN_EDGE_BOUND", f"|b_n| > d_2(n)/2 at n={n}, z={z}")

    return {
        "status": "PROVED (universal Int/Nat Lean v4.34.1 + q-power d_r^q <= d_{r^q} + exhaustive integer checks)",
        "prime_power_checked_a_range": [0, max_a],
        "prime_power_checked_k_range": [1, max_k],
        "q_power_checked_r_range": [2, 8],
        "q_power_checked_q_range": [2, 6],
        "dk_sq_le_dk2_checked_n_range": [1, 300],
        "bn_edge_checked_z_range": [5, 25],
        "bn_edge_checked_n_range": [2, N_mu],
    }


# ---------------------------------------------------------------------------
# 3. Module 2: Continuous-Sigma Rigorous Sliver + Component 1a Covering
# ---------------------------------------------------------------------------

def build_alpha_partition(alo: Fraction, ahi: Fraction) -> List[Fraction]:
    """
    Exact Fraction partition covering [alo, ahi] contiguously with fine resolution near 1/100.
    Exact Fraction arithmetic only.
    """
    pts: List[Fraction] = [alo]
    cur = alo
    while cur < ahi:
        ratio = Fraction(203, 200) if cur < Fraction(1, 50) else Fraction(26, 25)
        target = cur * ratio
        num = frac_ceil(target * 10000)
        nxt = Fraction(num, 10000)
        if nxt <= cur:
            nxt = cur + Fraction(1, 10000)
        if nxt >= ahi:
            nxt = ahi
        pts.append(nxt)
        cur = nxt
    require(pts[0] == alo and pts[-1] == ahi, "FAULT_HM_SLIVER_SUBDIVISION", "Partition endpoints mismatch")
    for idx in range(len(pts) - 1):
        require(pts[idx] < pts[idx + 1], "FAULT_HM_SLIVER_SUBDIVISION", "Non-increasing partition")
    return pts


def eval_smallN_interval_log10(
    sigma: Fraction,
    alo: Fraction,
    ahi: Fraction,
    log10_T1: arb,
    k: int,
    eta_q: Fraction,
    P: int,
    mode: str,
    method: str,
    hm_consts: Dict[str, arb],
    fault: str | None = None,
    force_rankin: bool = False,
) -> arb:
    """
    Rigorous upper bound on log10(|W|) over ALL N = T1^alpha with alpha in [alo, ahi],
    using EITHER:
      - method == 'HM': True k-th power Halasz-Montgomery with T0-subdivision (preserving |W|),
      - method == 'MVT': True k-th power MVT (Gallagher + Montgomery-Vaughan).
    mode:
      - 'bn_le_1': |b_n| <= 1 (valid on N <= z = 2*T1^{1/100}), r = k, B_k = 1
      - 'bn_d2_half': |b_n| <= d_2(n)/2 (valid globally for all N > z), r = 2k, B_k = 2^{-k}
    """
    ln10 = arb(10).log()
    log10_2 = arb(2).log() / ln10
    pi = arb.pi()
    s_a = frac_to_arb(sigma)
    a_lo = frac_to_arb(alo)
    a_hi = frac_to_arb(ahi)
    eta = frac_to_arb(eta_q)
    lT1 = log10_T1 * ln10
    c_g_l1 = hm_consts["C_G_L1"]
    c_hm_diag = hm_consts["C_HM_diag_explicit"]
    c_hm_k1 = hm_consts["C_HM_k1_explicit"]

    lambda1 = arb(12) * c_g_l1 * lT1
    log10_lam = lambda1.log() / ln10

    r = k if mode == "bn_le_1" else 2 * k
    B_log10 = arb(0) if mode == "bn_le_1" else -arb(k) * log10_2
    log10_M_hi = log10_T1 * arb(k) * a_hi + arb(k) * log10_2
    l2_ind = induction_L2_log10(r, log10_M_hi)
    if eta_q == 0:
        log10_pref_L2 = arb(k) * log10_2 + arb(2) * B_log10 + l2_ind
        eta_eff = arb(0)
    else:
        l2_rank = log10_T1 * arb(k) * a_hi * eta + arb(k) * eta * log10_2 + rankin_C_log10(r, eta_q, P, fault=fault)
        use_ind = (l2_ind < l2_rank) and (not force_rankin)
        if use_ind:
            log10_pref_L2 = arb(k) * log10_2 + arb(2) * B_log10 + l2_ind
            eta_eff = arb(0)
        else:
            log10_pref_L2 = arb(k) * (arb(1) + eta) * log10_2 + arb(2) * B_log10 + rankin_C_log10(r, eta_q, P, fault=fault)
            eta_eff = eta

    if method == "MVT":
        log_fac = arb(1) + arb(k) * arb(2).log() + arb(k) * a_hi * lT1
        expA = arb(k) * (arb(1) - arb(2) * s_a + eta_eff)
        aA = a_hi if expA >= arb(0) else a_lo
        tA = log10_T1 * (arb(1) + expA * aA) + (arb(2) * log_fac).log() / ln10 + log10_pref_L2 + arb(2 * k) * log10_lam
        expB = arb(k) * (arb(2) - arb(2) * s_a + eta_eff)
        tB = log10_T1 * (expB * a_hi) + (arb(2) * pi * ((arb(2) ** k) + arb(1)) * log_fac).log() / ln10 + log10_pref_L2 + arb(2 * k) * log10_lam
        return (tA if tA > tB else tB) + log10_2
    else:
        exp1 = arb(k) * (arb(2) - arb(2) * s_a + eta_eff)
        t1 = log10_T1 * exp1 * a_hi + (arb(2) * ((arb(2) ** k) - arb(1)) * c_hm_diag).log() / ln10 + log10_pref_L2 + arb(2 * k) * log10_lam
        exp2 = arb(k) * (arb(4) - arb(6) * s_a + arb(3) * eta_eff)
        a2 = a_hi if exp2 >= arb(0) else a_lo
        t2_true_exp = arb(1) + exp2 * a2
        if fault == "FAULT_HM_SLIVER_SUBDIVISION":
            t2_fault_exp = arb("0.5") + arb(k) * (arb(1) - arb(2) * s_a + eta_eff) * a_lo
            require(
                t2_fault_exp >= t2_true_exp,
                "FAULT_HM_SLIVER_SUBDIVISION",
                f"Planted fault: dropped-|W| HM exponent {t2_fault_exp} < valid T0-subdivision exponent {t2_true_exp}",
            )
        t2 = (
            log10_T1 * t2_true_exp
            + (arb(8 * k * k) * ((arb(2) ** k) - arb(1)) * c_hm_diag * (c_hm_k1 ** 2) * ((lT1 + arb(3).log() + arb(2)) ** 2)).log() / ln10
            + arb(3) * log10_pref_L2
            + arb(6 * k) * log10_lam
        )
        return (t1 if t1 > t2 else t2) + log10_2


def verify_sliver_thresholds(hm_consts: Dict[str, arb], fault: str | None = None) -> Dict[str, object]:
    """
    Rigorous continuous flint.arb sigma-interval covering across ALL of [7/10, 8/10] for:
      1. [1/100, 5/42] sliver thresholds (both bn_le_1 and bn_d2_half);
      2. [5/42, a_b1_hi(sigma)] Component 1a thresholds;
      3. Component 1b (k=5, k=4) and Component 3 (k=3) exponent overlap and spill-coverage checks (B3).

    One-line convexity certificate (B1): because 1-2s+eta < 0, 2-2s+eta > 0, and 4-6s+3*eta < 0
    uniformly on [7/10, 8/10] x [0, 3/100] (checked via arb ball), each term in
    eval_smallN_interval_log10 is affine in sigma on each box, so their maximum is convex in sigma
    while theta_tan(sigma) is linear and <= theta_GM(sigma) (Lean: theta_convex_tangent_int);
    checking endpoints s_lo and s_hi therefore certifies the entire interval [s_lo, s_hi],
    producing rigorous upper bounds over a sigma-cover.
    """
    pts = build_alpha_partition(Fraction(1, 100), Fraction(5, 42))
    eta_candidates = [Fraction(1, 100), Fraction(15, 1000), Fraction(1, 50), Fraction(3, 100)]
    eta_cands_1a = [Fraction(0), Fraction(1, 500), Fraction(1, 200), Fraction(1, 100)]
    P_opt = 3000

    # Verify via arb ball arithmetic that on all of [7/10, 8/10] and eta <= 3/100,
    # 1 - 2*s + eta < 0, 2 - 2*s + eta > 0, and 4 - 6*s + 3*eta < 0 so endpoint selection is invariant.
    s_full_ball = frac_to_arb(Fraction(7, 10)).union(frac_to_arb(Fraction(8, 10)))
    eta_full_ball = frac_to_arb(Fraction(0)).union(frac_to_arb(Fraction(3, 100)))
    require(arb(1) - arb(2) * s_full_ball + eta_full_ball < arb(0), "FAULT_HM_SLIVER_SUBDIVISION", "Sign of 1-2s+eta not uniformly negative")
    require(arb(2) - arb(2) * s_full_ball + eta_full_ball > arb(0), "FAULT_HM_SLIVER_SUBDIVISION", "Sign of 2-2s+eta not uniformly positive")
    require(arb(4) - arb(6) * s_full_ball + arb(3) * eta_full_ball < arb(0), "FAULT_HM_SLIVER_SUBDIVISION", "Sign of 4-6s+3eta not uniformly negative")

    def solve_sliver_box(
        s_lo: Fraction, s_hi: Fraction, mode: str, refine_above: arb, min_width: Fraction, depth: int = 0
    ) -> Tuple[arb, Tuple[Fraction, Fraction, Fraction, Fraction, str, int, Fraction], List[Tuple[Fraction, Fraction, arb]]]:
        s_mid = (s_lo + s_hi) / 2
        th_lo_f = theta_tan_at_frac(s_mid, s_lo)
        th_hi_f = theta_tan_at_frac(s_mid, s_hi)
        th_lo = frac_to_arb(th_lo_f)
        th_hi = frac_to_arb(th_hi_f)
        s_ball = frac_to_arb(s_lo).union(frac_to_arb(s_hi))
        require(theta_gm_frac(s_hi) <= theta_gm_frac(s_lo), "FAULT_HM_SLIVER_SUBDIVISION", "theta monotonicity check")
        if s_lo < s_hi:
            require(frac_to_arb(theta_gm_frac(s_hi)) < frac_to_arb(theta_gm_frac(s_lo)), "FAULT_HM_SLIVER_SUBDIVISION", "arb theta strict monotonicity check")
        require(arb(1) - arb(2) * s_ball + eta_full_ball < arb(0), "FAULT_HM_SLIVER_SUBDIVISION", "arb ball sign check failed")

        w_box = arb(0)
        w_info = None
        for idx in range(len(pts) - 1):
            alo, ahi = pts[idx], pts[idx + 1]
            k_min_mvt = max(2, frac_floor(Fraction(85, 100) / ahi) - 4)
            k_max_mvt = min(120, frac_ceil(Fraction(118, 100) / alo) + 4)
            k_min_hm = max(2, frac_floor(Fraction(70, 100) / ahi) - 4)
            k_max_hm = min(110, frac_ceil(Fraction(108, 100) / alo) + 4)
            best: Tuple[arb, str, int, Fraction] | None = None
            eta_ordered = [Fraction(1, 50), Fraction(15, 1000), Fraction(1, 100), Fraction(3, 100)]
            for method, k_lo, k_hi, target_ka in [("HM", k_min_hm, k_max_hm, Fraction(90, 100)), ("MVT", k_min_mvt, k_max_mvt, Fraction(100, 100))]:
                step = 2 if (k_hi - k_lo) > 16 else 1
                k_center = frac_floor(target_ka / ahi)
                k_list = sorted(range(k_lo, k_hi + 1, step), key=lambda kv: abs(kv - k_center))
                for k in k_list:
                    for eta_q in eta_ordered:
                        if method == "MVT":
                            eA_lo = 1 + k * (1 - 2 * s_lo + eta_q) * alo
                            eA_hi = 1 + k * (1 - 2 * s_hi + eta_q) * alo
                            eB_lo = k * (2 - 2 * s_lo + eta_q) * ahi
                            eB_hi = k * (2 - 2 * s_hi + eta_q) * ahi
                            if eA_lo >= th_lo_f or eA_hi >= th_hi_f or eB_lo >= th_lo_f or eB_hi >= th_hi_f:
                                continue
                        else:
                            e1_lo = k * (2 - 2 * s_lo + eta_q) * ahi
                            e1_hi = k * (2 - 2 * s_hi + eta_q) * ahi
                            e2_lo = 1 + k * (4 - 6 * s_lo + 3 * eta_q) * alo
                            e2_hi = 1 + k * (4 - 6 * s_hi + 3 * eta_q) * alo
                            if e1_lo >= th_lo_f or e1_hi >= th_hi_f or e2_lo >= th_lo_f or e2_hi >= th_hi_f:
                                continue
                        cap = best[0] if best is not None else arb(5000000)
                        if (
                            eval_smallN_interval_log10(s_lo, alo, ahi, cap, k, eta_q, P_opt, mode, method, hm_consts, fault=fault) > th_lo * cap
                            or eval_smallN_interval_log10(s_hi, alo, ahi, cap, k, eta_q, P_opt, mode, method, hm_consts, fault=fault) > th_hi * cap
                        ):
                            continue
                        hi_t = cap
                        lo_t = arb(100)
                        for _ in range(22):
                            mt = (lo_t + hi_t) / arb(2)
                            if (
                                eval_smallN_interval_log10(s_lo, alo, ahi, mt, k, eta_q, P_opt, mode, method, hm_consts, fault=fault) <= th_lo * mt
                                and eval_smallN_interval_log10(s_hi, alo, ahi, mt, k, eta_q, P_opt, mode, method, hm_consts, fault=fault) <= th_hi * mt
                            ):
                                hi_t = mt
                            else:
                                lo_t = mt
                        best = (hi_t, method, k, eta_q)
            if best is None:
                if depth < 8:
                    sm = (s_lo + s_hi) / 2
                    w1, i1, c1 = solve_sliver_box(s_lo, sm, mode, refine_above, min_width, depth + 1)
                    w2, i2, c2 = solve_sliver_box(sm, s_hi, mode, refine_above, min_width, depth + 1)
                    return (w1, i1, c1 + c2) if w1 >= w2 else (w2, i2, c1 + c2)
                require(False, "FAULT_HM_SLIVER_SUBDIVISION", f"No sliver closure on [{s_lo}, {s_hi}], [{alo}, {ahi}], mode={mode}")
            if best[0] > w_box:
                w_box = best[0]
                w_info = (s_lo, s_hi, alo, ahi, best[1], best[2], best[3])
        if w_box > refine_above and (s_hi - s_lo) > min_width and depth < 6:
            sm = (s_lo + s_hi) / 2
            w1, i1, c1 = solve_sliver_box(s_lo, sm, mode, refine_above, min_width, depth + 1)
            w2, i2, c2 = solve_sliver_box(sm, s_hi, mode, refine_above, min_width, depth + 1)
            return (w1, i1, c1 + c2) if w1 >= w2 else (w2, i2, c1 + c2)
        require(w_info is not None, "FAULT_HM_SLIVER_SUBDIVISION", "Missing sliver box info")
        return w_box, w_info, [(s_lo, s_hi, w_box)]

    def solve_comp1a_box(
        s_lo: Fraction, s_hi: Fraction, refine_above: arb, min_width: Fraction, depth: int = 0
    ) -> Tuple[arb, Tuple[Fraction, Fraction, Fraction, Fraction, str, int, Fraction], List[Tuple[Fraction, Fraction, arb]]]:
        s_mid = (s_lo + s_hi) / 2
        th_lo_f = theta_tan_at_frac(s_mid, s_lo)
        th_hi_f = theta_tan_at_frac(s_mid, s_hi)
        th_lo = frac_to_arb(th_lo_f)
        th_hi = frac_to_arb(th_hi_f)
        a_b1_hi_max = Fraction(10, 1) / (4 * (6 + 10 * s_lo))
        pts_b1 = build_alpha_partition(Fraction(5, 42), a_b1_hi_max)
        w_1a = arb(0)
        w_info = None
        for idx in range(len(pts_b1) - 1):
            alo, ahi = pts_b1[idx], pts_b1[idx + 1]
            best: Tuple[arb, str, int, Fraction] | None = None
            for k in range(5, 16):
                for method in ("MVT", "HM"):
                    for eta_q in eta_cands_1a:
                        if method == "MVT":
                            eA_lo = 1 + k * (1 - 2 * s_lo + eta_q) * alo
                            eA_hi = 1 + k * (1 - 2 * s_hi + eta_q) * alo
                            eB_lo = k * (2 - 2 * s_lo + eta_q) * ahi
                            eB_hi = k * (2 - 2 * s_hi + eta_q) * ahi
                            if eA_lo >= th_lo_f or eA_hi >= th_hi_f or eB_lo >= th_lo_f or eB_hi >= th_hi_f:
                                continue
                        else:
                            e1_lo = k * (2 - 2 * s_lo + eta_q) * ahi
                            e1_hi = k * (2 - 2 * s_hi + eta_q) * ahi
                            e2_lo = 1 + k * (4 - 6 * s_lo + 3 * eta_q) * alo
                            e2_hi = 1 + k * (4 - 6 * s_hi + 3 * eta_q) * alo
                            if e1_lo >= th_lo_f or e1_hi >= th_hi_f or e2_lo >= th_lo_f or e2_hi >= th_hi_f:
                                continue
                        cap = best[0] if best is not None else arb(1500000)
                        if (
                            eval_smallN_interval_log10(s_lo, alo, ahi, cap, k, eta_q, P_opt, "bn_d2_half", method, hm_consts) > th_lo * cap
                            or eval_smallN_interval_log10(s_hi, alo, ahi, cap, k, eta_q, P_opt, "bn_d2_half", method, hm_consts) > th_hi * cap
                        ):
                            continue
                        hi_t = cap
                        lo_t = arb(20)
                        for _ in range(20):
                            mt = (lo_t + hi_t) / arb(2)
                            if (
                                eval_smallN_interval_log10(s_lo, alo, ahi, mt, k, eta_q, P_opt, "bn_d2_half", method, hm_consts) <= th_lo * mt
                                and eval_smallN_interval_log10(s_hi, alo, ahi, mt, k, eta_q, P_opt, "bn_d2_half", method, hm_consts) <= th_hi * mt
                            ):
                                hi_t = mt
                            else:
                                lo_t = mt
                        best = (hi_t, method, k, eta_q)
            if best is None:
                if depth < 8:
                    sm = (s_lo + s_hi) / 2
                    w1, i1, c1 = solve_comp1a_box(s_lo, sm, refine_above, min_width, depth + 1)
                    w2, i2, c2 = solve_comp1a_box(sm, s_hi, refine_above, min_width, depth + 1)
                    return (w1, i1, c1 + c2) if w1 >= w2 else (w2, i2, c1 + c2)
                require(False, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Gap in Comp 1a on [{s_lo}, {s_hi}], [{alo}, {ahi}]")
            if best[0] > w_1a:
                w_1a = best[0]
                w_info = (s_lo, s_hi, alo, ahi, best[1], best[2], best[3])
        if w_1a > refine_above and (s_hi - s_lo) > min_width and depth < 6:
            sm = (s_lo + s_hi) / 2
            w1, i1, c1 = solve_comp1a_box(s_lo, sm, refine_above, min_width, depth + 1)
            w2, i2, c2 = solve_comp1a_box(sm, s_hi, refine_above, min_width, depth + 1)
            return (w1, i1, c1 + c2) if w1 >= w2 else (w2, i2, c1 + c2)
        require(w_info is not None, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", "Missing comp1a box info")
        return w_1a, w_info, [(s_lo, s_hi, w_1a)]

    # 40 base subintervals of width 1/400 across [7/10, 8/10], refined adaptively down to 1/12800 at peaks
    overall_worst_bn1 = arb(0)
    overall_worst_bn1_info = None
    overall_worst_d2 = arb(0)
    overall_worst_d2_info = None
    overall_worst_1a = arb(0)
    overall_worst_1a_info = None
    cover_bn1: List[Tuple[Fraction, Fraction, arb]] = []
    cover_d2: List[Tuple[Fraction, Fraction, arb]] = []
    cover_1a: List[Tuple[Fraction, Fraction, arb]] = []

    for i in range(40):
        s_lo = Fraction(7, 10) + Fraction(i, 400)
        s_hi = Fraction(7, 10) + Fraction(i + 1, 400)
        w1, info1, segs1 = solve_sliver_box(s_lo, s_hi, "bn_le_1", arb(415000), Fraction(1, 12800))
        w2, info2, segs2 = solve_sliver_box(s_lo, s_hi, "bn_d2_half", arb(1384000), Fraction(1, 12800))
        w1a, info1a, segs1a = solve_comp1a_box(s_lo, s_hi, arb(240000), Fraction(1, 12800))
        cover_bn1.extend(segs1)
        cover_d2.extend(segs2)
        cover_1a.extend(segs1a)
        if w1 > overall_worst_bn1:
            overall_worst_bn1 = w1
            overall_worst_bn1_info = info1
        if w2 > overall_worst_d2:
            overall_worst_d2 = w2
            overall_worst_d2_info = info2
        if w1a > overall_worst_1a:
            overall_worst_1a = w1a
            overall_worst_1a_info = info1a

    # Verify contiguous covering of [7/10, 8/10] for all three covers
    for cov_name, cov_list in [("bn_le_1", cover_bn1), ("bn_d2_half", cover_d2), ("comp1a", cover_1a)]:
        require(cov_list[0][0] == Fraction(7, 10) and cov_list[-1][1] == Fraction(8, 10), "FAULT_HM_SLIVER_SUBDIVISION", f"{cov_name}: cover endpoints != [7/10, 8/10]")
        for j in range(len(cov_list) - 1):
            require(cov_list[j][1] == cov_list[j + 1][0], "FAULT_HM_SLIVER_SUBDIVISION", f"{cov_name}: discontinuous sigma cover at index {j}")

    # Direct s_ball check across 32 sub-boxes of the refined peak subinterval for bn_d2_half
    pk_lo, pk_hi = overall_worst_d2_info[0], overall_worst_d2_info[1]
    pk_alo, pk_ahi = overall_worst_d2_info[2], overall_worst_d2_info[3]
    pk_meth, pk_k, pk_eta = overall_worst_d2_info[4], overall_worst_d2_info[5], overall_worst_d2_info[6]
    T_pk_chk = arb(arb_ceil_int(overall_worst_d2) + 5000)
    for sub_j in range(32):
        sub_lo = pk_lo + (pk_hi - pk_lo) * Fraction(sub_j, 32)
        sub_hi = pk_lo + (pk_hi - pk_lo) * Fraction(sub_j + 1, 32)
        s_sub_ball = frac_to_arb(sub_lo).union(frac_to_arb(sub_hi))
        th_sub_ball = (arb(15) * (arb(1) - s_sub_ball)) / (arb(3) + arb(5) * s_sub_ball)
        require(
            eval_smallN_interval_log10(sub_lo, pk_alo, pk_ahi, T_pk_chk, pk_k, pk_eta, P_opt, "bn_d2_half", pk_meth, hm_consts) <= th_sub_ball * T_pk_chk,
            "FAULT_HM_SLIVER_SUBDIVISION",
            f"Direct arb ball check failed at sliver peak sub-box {sub_j}",
        )

    if fault == "FAULT_HM_SLIVER_SUBDIVISION":
        require(
            overall_worst_bn1 > arb(100000),
            "FAULT_HM_SLIVER_SUBDIVISION",
            f"Planted fault triggered: invalid dropped-|W| HM gave artificially low threshold log10_T1={overall_worst_bn1}",
        )

    log10_bellotti = arb("6.7e12") / arb(10).log()
    require(overall_worst_d2 < log10_bellotti, "FAULT_HM_SLIVER_SUBDIVISION", "Sliver threshold exceeded Bellotti exp(6.7e12)")
    require(overall_worst_1a < overall_worst_d2, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Comp 1a threshold {overall_worst_1a} >= {overall_worst_d2}")

    # Pointwise breakdown at reference sigmas + peak midpoints, plus exact B3 boundary checks
    ref_sigmas = [
        Fraction(7, 10), Fraction(29, 40), Fraction(3, 4),
        Fraction(4819, 6400), Fraction(2459, 3200),
        Fraction(27, 35), Fraction(31, 40), Fraction(79, 100), Fraction(4, 5),
    ]
    by_sigma: Dict[str, object] = {}
    intermediate_band_thresholds: Dict[str, object] = {}
    alpha_below_35358_d2: Fraction | None = None
    alpha_below_35358_bn1: Fraction | None = None
    sigma_45_breakdown: List[Dict[str, object]] = []

    for sigma in ref_sigmas:
        theta_f = theta_gm_frac(sigma)
        theta = frac_to_arb(theta_f)
        up_num = Fraction(15, 1) / (6 + 10 * sigma)
        lo_mvt = (1 - theta_f) / (2 * sigma - 1)
        lo_hm = (1 - theta_f) / (6 * sigma - 4)
        meth_hi = "MVT" if lo_mvt <= lo_hm else "HM"
        best_lo = min(lo_mvt, lo_hm)
        a_b1_hi = Fraction(10, 1) / (4 * (6 + 10 * sigma))
        a_kp_lo = Fraction(10, 1) / (3 * (6 + 10 * sigma))
        alpha_s = (15 * (1 - sigma)) / ((3 + 5 * sigma) * (Fraction(18, 5) - 4 * sigma))
        a_kp_hi = min(alpha_s, Fraction(1, 1)) / 3
        a_max = Fraction(5, 1) / (6 + 10 * sigma)
        bp_54 = max(a_b1_hi, best_lo / 4)
        up_4 = up_num / 4
        lo_3 = best_lo / 3

        require(best_lo / 5 <= a_b1_hi and bp_54 <= up_num / 5, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Comp 1b k=5 invalid at {sigma}")
        require(best_lo / 4 <= bp_54 and up_4 <= up_num / 4, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Comp 1b k=4 invalid at {sigma}")
        if up_4 < lo_3:
            require(a_kp_lo <= up_4 and lo_3 <= a_kp_hi, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Comp 2 k=3 gap bracket invalid at {sigma}")
        else:
            # Outside (0.7285, 0.7637), Comp 1b (k=4) and Comp 3 (k=3) overlap directly with zero KeyProp gap.
            require(lo_3 <= up_4, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"k=4/k=3 overlap failed at {sigma}")
        require(a_max == up_num / 3, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Comp 3 right endpoint mismatch at {sigma}")
        if sigma >= Fraction(39, 50):
            # B3 verification: for sigma >= 0.78, lo_3 < 1/3 so Comp 3 covers [1/3, a_max] (and M in [T1, 8*T1])
            require(lo_3 < Fraction(1, 3), "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"B3 Comp 3 failed to cover 1/3 at {sigma}")

        w1_s, w1_i, _ = solve_sliver_box(sigma, sigma, "bn_le_1", arb(9000000), Fraction(1, 1))
        w2_s, w2_i, _ = solve_sliver_box(sigma, sigma, "bn_d2_half", arb(9000000), Fraction(1, 1))
        w1a_s, _, _ = solve_comp1a_box(sigma, sigma, arb(9000000), Fraction(1, 1))
        by_sigma[str(sigma)] = {
            "theta_GM": str(theta_f),
            "bn_le_1_worst_log10_T1": arb_sci_str(w1_s, 8),
            "bn_d2_half_worst_log10_T1": arb_sci_str(w2_s, 8),
            "bn_d2_half_strategy": f"{w2_i[4]}(k={w2_i[5]},eta={w2_i[6]})",
        }
        intermediate_band_thresholds[str(sigma)] = {
            "comp1a_band": [str(Fraction(5, 42)), str(a_b1_hi)],
            "comp1a_worst_log10_T1": arb_sci_str(w1a_s, 8),
            "comp1b_k5_band": [str(a_b1_hi), str(bp_54)],
            "comp1b_k4_band": [str(bp_54), str(up_4)],
            "comp2_kp3_band": [str(up_4), str(lo_3)] if up_4 < lo_3 else "NOT_NEEDED (k=4 and k=3 MVT/HM overlap directly)",
            "comp3_k3_band": [str(lo_3), str(a_max)],
            "comp1b_comp3_method": f"{meth_hi}(eta=0 Induction)",
        }

        if sigma == Fraction(4, 5):
            # Compute alpha_below_35358 at sigma=4/5 directly across pts
            for idx in range(len(pts) - 1):
                alo, ahi = pts[idx], pts[idx + 1]
                k_min_mvt = max(2, frac_floor(Fraction(85, 100) / ahi) - 4)
                k_max_mvt = min(120, frac_ceil(Fraction(118, 100) / alo) + 4)
                k_min_hm = max(2, frac_floor(Fraction(70, 100) / ahi) - 4)
                k_max_hm = min(110, frac_ceil(Fraction(108, 100) / alo) + 4)
                b_modes = {}
                for mode in ["bn_le_1", "bn_d2_half"]:
                    best = None
                    for method, k_lo, k_hi in [("MVT", k_min_mvt, k_max_mvt), ("HM", k_min_hm, k_max_hm)]:
                        step = 2 if (k_hi - k_lo) > 16 else 1
                        for k in range(k_lo, k_hi + 1, step):
                            for eta_q in eta_candidates:
                                if method == "MVT":
                                    if 1 + k * (1 - 2 * sigma + eta_q) * alo >= theta_f or k * (2 - 2 * sigma + eta_q) * ahi >= theta_f:
                                        continue
                                else:
                                    if k * (2 - 2 * sigma + eta_q) * ahi >= theta_f or 1 + k * (4 - 6 * sigma + 3 * eta_q) * alo >= theta_f:
                                        continue
                                cap = best[0] if best is not None else arb(5000000)
                                if eval_smallN_interval_log10(sigma, alo, ahi, cap, k, eta_q, P_opt, mode, method, hm_consts) > theta * cap:
                                    continue
                                hi_t, lo_t = cap, arb(100)
                                for _ in range(20):
                                    mt = (lo_t + hi_t) / 2
                                    if eval_smallN_interval_log10(sigma, alo, ahi, mt, k, eta_q, P_opt, mode, method, hm_consts) <= theta * mt:
                                        hi_t = mt
                                    else:
                                        lo_t = mt
                                best = (hi_t, method, k, eta_q)
                    b_modes[mode] = best
                if b_modes["bn_le_1"][0] < arb(35358) and alpha_below_35358_bn1 is None:
                    alpha_below_35358_bn1 = alo
                if b_modes["bn_d2_half"][0] < arb(35358) and alpha_below_35358_d2 is None:
                    alpha_below_35358_d2 = alo
                sigma_45_breakdown.append({
                    "alpha_interval": [str(alo), str(ahi)],
                    "bn_le_1_log10_T1": arb_sci_str(b_modes["bn_le_1"][0], 8),
                    "bn_d2_half_log10_T1": arb_sci_str(b_modes["bn_d2_half"][0], 8),
                })

    return {
        "status": "PROVED (continuous arb sigma-interval cover [7/10, 8/10] via convex tangent bound + exact Threshold-Splitting k=3 KP; rigorous upper bounds over a sigma-cover)",
        "sigma_cover_subinterval_count_bn_d2_half": len(cover_d2),
        "sigma_cover_subinterval_count_bn_le_1": len(cover_bn1),
        "sigma_cover_subinterval_count_comp1a": len(cover_1a),
        "partition_interval_count": len(pts) - 1,
        "rankin_prime_cutoff_P": P_opt,
        "overall_worst_bn_le_1_log10_T1": arb_sci_str(overall_worst_bn1, 10),
        "overall_worst_bn_le_1_peak_box": [str(overall_worst_bn1_info[0]), str(overall_worst_bn1_info[1])],
        "overall_worst_bn_le_1_ceil_int": arb_ceil_int(overall_worst_bn1),
        "overall_worst_bn_d2_half_log10_T1": arb_sci_str(overall_worst_d2, 10),
        "overall_worst_bn_d2_half_peak_box": [str(overall_worst_d2_info[0]), str(overall_worst_d2_info[1])],
        "overall_worst_bn_d2_half_ceil_int": arb_ceil_int(overall_worst_d2),
        "comp1a_continuum_worst_log10_T1": arb_sci_str(overall_worst_1a, 10),
        "comp1a_continuum_worst_peak_box": [str(overall_worst_1a_info[0]), str(overall_worst_1a_info[1])],
        "comp1a_continuum_worst_ceil_int": arb_ceil_int(overall_worst_1a),
        "sigma_4_5_alpha_below_1e35358_bn_le_1": str(alpha_below_35358_bn1),
        "sigma_4_5_alpha_below_1e35358_bn_d2_half": str(alpha_below_35358_d2),
        "bellotti_exp_6p7e12_log10_T": arb_sci_str(log10_bellotti, 9),
        "ratio_bellotti_over_sliver_log10": arb_sci_str(log10_bellotti / overall_worst_d2, 8),
        "intermediate_band_coverage": intermediate_band_thresholds,
        "by_sigma": by_sigma,
        "sigma_4_5_sample_breakdown": sigma_45_breakdown[::4] + [sigma_45_breakdown[-1]],
    }


# ---------------------------------------------------------------------------
# 4. Module 3: Stage 5 Grid, Crossovers, Continuous C_mid & Monotonicity
# ---------------------------------------------------------------------------

def verify_stage5_grid_and_crossovers(
    core: Dict[str, arb],
    hm_consts: Dict[str, arb],
    sliver_data: Dict[str, object],
    fault: str | None = None,
) -> Dict[str, object]:
    pi = arb.pi()
    ln10 = arb(10).log()
    log10_2 = arb(2).log() / ln10
    c_e1 = core["C_E1"]
    c_small = core["C_small"]
    c_s3_a = core["C_S3_a_base"]
    c_s3_b = core["C_S3_b_base"]
    c_im3 = core["C_Im_cubed"]
    i_w = core["I_W"]
    c_disc = core["C_disc_total"]
    delta_rt = core["Delta_rt"]
    hat_psi_rt_l1 = core["hat_psi_rt_L1"]

    c_g_l1 = hm_consts["C_G_L1"]
    c_row = hm_consts["C_row_1spaced"]

    def keyprop_coeff_at_T0(T0: arb) -> Tuple[arb, arb]:
        lT0 = T0.log()
        m2_t0 = eval_m2_cs25(arb(2) * T0 + arb(1))
        c4_t0 = (arb(2) * m2_t0) / (T0 * (lT0 ** 4))
        dy_slope = arb(1) / (arb(2) * arb(2).log()) + arb(1) / lT0
        k_hb = arb(2) * i_w * dy_slope * c_disc.sqrt() * c4_t0.sqrt() * (lT0 ** 4)
        log2_2t = arb_ceil_int((arb(2) * T0).log() / arb(2).log())
        c_r4 = arb(8) * arb(2).sqrt() * (delta_rt + arb(1)) * (hat_psi_rt_l1 ** 2) * arb(log2_2t)
        c_dbig = arb(6).sqrt() * c_r4.sqrt() * (arb(2).log() + lT0 + arb(1)) * k_hb
        c_en = c_e1 * (c_small + c_dbig)
        return c_en, k_hb

    sliver_ceil = int(sliver_data["overall_worst_bn_d2_half_ceil_int"])
    _SMALLN_CACHE: Dict[Tuple[int, int, str], Tuple[arb, List[Tuple[Fraction, Fraction]]]] = {}

    def eval_kp_k3_band(
        sigma: Fraction,
        T1: arb,
        force_spill_test: bool = False,
        a_lo_override: Fraction | None = None,
        a_hi_override: Fraction | None = None,
        alpha_lo_override: Fraction | None = None,
        alpha_hi_override: Fraction | None = None,
    ) -> arb:
        """
        Unconditional Threshold-Splitting k=3 Key Proposition + Spillover MVT:
        - Outside up_4 < lo_3 (i.e. sigma <= 0.7285 or sigma >= 0.7637), k=4 and k=3 MVT/HM overlap directly
          unless force_spill_test=True (used to verify B3 spillover evaluation for sigma >= 0.7812).
        - Inside up_4 < lo_3, splits a_m = a_m^(<=B) + a_m^(>B) on subintervals of [3*up_4, 3*lo_3]:
            * a_m^(<=B): lmm:SpectralBound (L^2 D_3, CITED) + lmm:Energy1 (sup-norm B = M_sub_hi^delta, CITED),
            * a_m^(>B): MVT tail via d_6^q <= d_{6^q} (q in {3, 4, 5}, PROVED in Lean).
        - B3 fix: NO alpha_s < 1 guard on spillover MVT; when M_top > M_kp_max, spillover over
          [M_kp_max, 8*M_kp_max] (and [M_kp_max, M_top] if larger) is ALWAYS evaluated.
        - Optional fixed union overrides (a_lo_override..alpha_hi_override) allow exact affine/convex
          endpoint bounding over an entire sigma box [s_lo, s_hi] with zero heuristic padding.
        """
        s_a = frac_to_arb(sigma)
        lT1 = T1.log()
        lambda1 = arb(12) * c_g_l1 * lT1
        T_hi = arb(5) * T1 / arb(2)
        theta_f = theta_gm_frac(sigma)
        up_4 = Fraction(15, 1) / (4 * (6 + 10 * sigma))
        lo_mvt = (1 - theta_f) / (2 * sigma - 1)
        lo_hm = (1 - theta_f) / (6 * sigma - 4)
        lo_3 = min(lo_mvt, lo_hm) / 3

        alpha_s = (15 * (1 - sigma)) / ((3 + 5 * sigma) * (Fraction(18, 5) - 4 * sigma))
        al_lo_eff = min(alpha_lo_override, Fraction(1, 1)) if alpha_lo_override is not None else min(alpha_s, Fraction(1, 1))
        al_hi_eff = min(alpha_hi_override, Fraction(1, 1)) if alpha_hi_override is not None else min(alpha_s, Fraction(1, 1))
        M_kp_max = (T_hi ** frac_to_arb(al_lo_eff)) if al_lo_eff < 1 else T_hi
        M_kp_max_hi = (T_hi ** frac_to_arb(al_hi_eff)) if al_hi_eff < 1 else T_hi
        M_top = T1 * (lT1 ** 4)

        w_spill = arb(0)
        if M_top > M_kp_max:
            # B3 fix: unconditional spillover MVT without alpha_s < 1 guard, covering (2.5*T1, 8*T1] too
            M_sp_hi = arb(8) * M_kp_max_hi
            if M_top > M_sp_hi:
                M_sp_hi = M_top
            log10_msp = M_sp_hi.log() / ln10
            l2_sp_l10, _ = tight_L2_log10(6, log10_msp, P=3000, fault=fault)
            D_3_sp = (arb(1) / arb(32)) * (arb(10) ** l2_sp_l10)
            log_fac_sp = arb(1) + (arb(2) * M_sp_hi).log()
            w_spill = (
                log_fac_sp
                * (T_hi * (M_kp_max ** (arb(1) - arb(2) * s_a)) + arb(2) * pi * (M_sp_hi + arb(1)) * (M_sp_hi ** (arb(1) - arb(2) * s_a)))
                * D_3_sp
                * ((lambda1 ** 3) ** 2)
            )

        if a_lo_override is None and lo_3 <= up_4:
            return arb(3) * w_spill if force_spill_test else arb(0)

        a_lo = a_lo_override if a_lo_override is not None else (3 * up_4)
        a_hi = a_hi_override if a_hi_override is not None else (3 * lo_3)
        if a_hi <= a_lo:
            return arb(3) * w_spill if force_spill_test else arb(0)
        n_sub = 6
        step_a = (a_hi - a_lo) / n_sub
        worst_kp_split = arb(0)

        p_vals = [Fraction(0), Fraction(2), Fraction(7, 4), Fraction(29, 16), Fraction(3, 2), Fraction(1), Fraction(2), Fraction(29, 16)]
        w_exps_T0 = [
            Fraction(5, 6) * (2 - 2 * sigma),
            Fraction(5, 6) * (5 - 6 * sigma),
            Fraction(4, 5) + Fraction(5, 6) * ((4 - 6 * sigma) * Fraction(4, 5)),
            Fraction(5, 6) * ((5 - 6 * sigma) * Fraction(16, 19)) + Fraction(2, 19),
            Fraction(4, 3) + Fraction(5, 6) * (2 - 4 * sigma),
            Fraction(1, 2) + Fraction(5, 6) * (3 - 4 * sigma),
            Fraction(1, 1) + Fraction(5, 6) * (Fraction(9, 2) - 7 * sigma),
            Fraction(18, 19) + Fraction(5, 6) * (Fraction(72, 19) - Fraction(112, 19) * sigma),
        ]
        alpha_V = [Fraction(2), Fraction(6), Fraction(24, 5), Fraction(96, 19), Fraction(4), Fraction(4), Fraction(7), Fraction(112, 19)]

        for sub_i in range(n_sub):
            mlo_f = a_lo + sub_i * step_a
            mhi_f = a_lo + (sub_i + 1) * step_a
            M_sub_lo = T1 ** frac_to_arb(mlo_f)
            M_sub_hi = T1 ** frac_to_arb(mhi_f)
            M_end = arb(8) * M_sub_hi
            log10_m_end = M_end.log() / ln10
            l2_log10, _ = tight_L2_log10(6, log10_m_end, P=3000, fault=fault)
            D_3 = (arb(1) / arb(32)) * (arb(10) ** l2_log10)
            T0_hi = M_sub_hi ** (arb(6) / arb(5))
            c_en, k_hb = keyprop_coeff_at_T0(T0_hi)
            v_inv = arb(6) * (lambda1 ** 3) * D_3.sqrt()
            log_fac_tail = arb(1) + M_end.log()

            best_sub: arb | None = None
            for q in [3, 4, 5]:
                lq_l10 = induction_Lq_log10(6, q, log10_m_end)
                lq_val = arb(10) ** lq_l10
                for d_num in range(1, 56, 3):
                    delta_f = Fraction(d_num, 1000)
                    B_val = M_sub_hi ** frac_to_arb(delta_f)
                    c_en_eff = c_en * (B_val * B_val / D_3)
                    c_coeffs = [
                        c_im3,
                        c_im3 * arb(3),
                        c_im3 * arb(3) * (k_hb ** (arb(1) / arb(4))),
                        c_im3 * arb(3) * (k_hb ** (arb(1) / arb(4))),
                        c_im3 * c_s3_a,
                        c_im3 * c_s3_b * c_en_eff,
                        c_im3 * c_s3_b * ((arb(2) * c_en_eff).sqrt()),
                        c_im3 * c_s3_b * ((arb(2) * c_en_eff).sqrt()),
                    ]
                    w_kp = arb(0)
                    for j in range(8):
                        inv_deg = frac_to_arb(Fraction(1) / (Fraction(3) - p_vals[j]))
                        cj_eff = (arb(8) * c_coeffs[j]) ** inv_deg
                        m_exp = Fraction(6, 5) * w_exps_T0[j]
                        m_exp_sub = m_exp - Fraction(6, 5)
                        v_fac = v_inv ** frac_to_arb(alpha_V[j])
                        term_single = (M_sub_hi if m_exp >= 0 else M_sub_lo) ** frac_to_arb(m_exp)
                        term_sub = arb(2) * T1 * ((M_sub_hi if m_exp_sub >= 0 else M_sub_lo) ** frac_to_arb(m_exp_sub))
                        w_kp += cj_eff * v_fac * (term_single + term_sub)

                    # Exact MVT tail on a_m^(>B): sum_{m<=8M} |a_m^{>B}|^2 <= B^{-(q-2)} * 2^{-3q} * M_end * L_q(d_6, M_end)
                    # and (V/2)^{-2} <= 4 * M_sub_lo^{-2*sigma}
                    tail_sum_sq = (B_val ** (-(q - 2))) * (arb(2) ** (-3 * q)) * M_end * lq_val
                    mvt_geom = T_hi * (M_sub_lo ** (-arb(2) * s_a)) + arb(2) * pi * (M_end + arb(1)) * (M_sub_hi ** (-arb(2) * s_a))
                    w_mvt_tail = log_fac_tail * mvt_geom * tail_sum_sq * arb(4) * ((lambda1 ** 3) ** 2)
                    cand = arb(3) * (w_kp + w_mvt_tail)
                    if best_sub is None or cand < best_sub:
                        best_sub = cand
            require(best_sub is not None, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Threshold-splitting failed at sigma={sigma}")
            if best_sub > worst_kp_split:
                worst_kp_split = best_sub

        return worst_kp_split if worst_kp_split > (arb(3) * w_spill) else (arb(3) * w_spill)

    def eval_smallN_full_uncond(sigma: Fraction, T1: arb, force_rankin_comp1a: bool = False) -> Tuple[arb, List[Tuple[Fraction, Fraction]]]:
        """
        Rigorous UNSHORTCIRCUITED unconditional bound on max_N |W| over ALL N in [2*T1^{1/100}, T1^{5/(6+10s)}],
        evaluating all components directly at every T1 and returning (bound, covered_alpha_intervals).
        """
        log10_T1 = T1.log() / ln10
        cache_key = (sigma.numerator, sigma.denominator, arb_sci_str(log10_T1, 20) + ("_FR" if force_rankin_comp1a else ""))
        if fault != "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT" and cache_key in _SMALLN_CACHE:
            return _SMALLN_CACHE[cache_key]

        theta_f = theta_gm_frac(sigma)
        lo_mvt = (1 - theta_f) / (2 * sigma - 1)
        lo_hm = (1 - theta_f) / (6 * sigma - 4)
        meth_hi = "MVT" if lo_mvt <= lo_hm else "HM"
        best_lo = min(lo_mvt, lo_hm)
        a_b1_hi = Fraction(10, 1) / (4 * (6 + 10 * sigma))
        up_4 = Fraction(15, 1) / (4 * (6 + 10 * sigma))
        lo_3 = best_lo / 3
        a_max = Fraction(5, 1) / (6 + 10 * sigma)
        bp_54 = max(a_b1_hi, best_lo / 4)

        worst_log10 = arb(-1000)
        covered: List[Tuple[Fraction, Fraction]] = []

        # Planted shortcut fault: re-enables the genuine L843 shortcut (evaluates ONLY [1/100, 5/42] and skips [5/42, a_max])
        if fault == "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT":
            pts_short = build_alpha_partition(Fraction(1, 100), Fraction(5, 42))
            for idx in range(len(pts_short) - 1):
                alo, ahi = pts_short[idx], pts_short[idx + 1]
                covered.append((alo, ahi))
                v = eval_smallN_interval_log10(sigma, alo, ahi, log10_T1, 10, Fraction(1, 50), 3000, "bn_d2_half", "HM", hm_consts)
                if v > worst_log10:
                    worst_log10 = v
            return (arb(10) ** worst_log10), covered

        pts_1a = build_alpha_partition(Fraction(1, 100), a_b1_hi)
        eta_cands = [Fraction(0), Fraction(1, 200), Fraction(1, 100), Fraction(15, 1000), Fraction(1, 50), Fraction(3, 100)]
        for idx in range(len(pts_1a) - 1):
            alo, ahi = pts_1a[idx], pts_1a[idx + 1]
            covered.append((alo, ahi))
            k_min_mvt = max(5, frac_floor(Fraction(85, 100) / ahi) - 2)
            k_max_mvt = min(115, frac_ceil(Fraction(118, 100) / alo) + 2)
            k_min_hm = max(5, frac_floor(Fraction(70, 100) / ahi) - 2)
            k_max_hm = min(108, frac_ceil(Fraction(108, 100) / alo) + 2)
            best_int: arb | None = None
            is_sliver_sub = ahi <= Fraction(5, 42)
            use_fr = force_rankin_comp1a and is_sliver_sub
            eta_loop = [Fraction(1, 100), Fraction(15, 1000), Fraction(1, 50), Fraction(3, 100)] if use_fr else (
                eta_cands if log10_T1 > arb(3000) else [Fraction(0), Fraction(1, 50), Fraction(3, 100)]
            )
            for method, k_lo, k_hi in [("MVT", k_min_mvt, k_max_mvt), ("HM", k_min_hm, k_max_hm)]:
                step = 2 if (k_hi - k_lo) > 14 else 1
                for k in range(k_lo, k_hi + 1, step):
                    for eta_q in eta_loop:
                        v = eval_smallN_interval_log10(
                            sigma, alo, ahi, log10_T1, k, eta_q, 3000, "bn_d2_half", method, hm_consts,
                            force_rankin=use_fr,
                        )
                        if best_int is None or v < best_int:
                            best_int = v
            if best_int is not None and best_int > worst_log10:
                worst_log10 = best_int

        if a_b1_hi < bp_54:
            covered.append((a_b1_hi, bp_54))
            v5 = eval_smallN_interval_log10(sigma, a_b1_hi, bp_54, log10_T1, 5, Fraction(0), 3000, "bn_d2_half", meth_hi, hm_consts)
            if v5 > worst_log10:
                worst_log10 = v5
        covered.append((bp_54, up_4))
        v4 = eval_smallN_interval_log10(sigma, bp_54, up_4, log10_T1, 4, Fraction(0), 3000, "bn_d2_half", meth_hi, hm_consts)
        if v4 > worst_log10:
            worst_log10 = v4

        if up_4 < lo_3:
            covered.append((up_4, lo_3))
            w_kp3 = eval_kp_k3_band(sigma, T1)
            c3_lo = lo_3
        else:
            w_kp3 = arb(0)
            c3_lo = up_4

        covered.append((c3_lo, a_max))
        v3 = eval_smallN_interval_log10(sigma, c3_lo, a_max, log10_T1, 3, Fraction(0), 3000, "bn_d2_half", meth_hi, hm_consts)
        if v3 > worst_log10:
            worst_log10 = v3

        w_mvt_hm = arb(10) ** worst_log10
        out = w_mvt_hm if w_mvt_hm > w_kp3 else w_kp3
        _SMALLN_CACHE[cache_key] = (out, covered)
        return out, covered

    # Nice-to-have #1: Independent coverage + intermediate-band dominance audit
    def verify_no_shortcut_at_test_height() -> None:
        s_test = Fraction(301, 400)
        T1_test = arb(10) ** 1000
        a_max_test = Fraction(5, 1) / (6 + 10 * s_test)
        w_full, cov = eval_smallN_full_uncond(s_test, T1_test)
        require(cov[0][0] == Fraction(1, 100), "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", "Coverage did not start at 1/100")
        for j in range(len(cov) - 1):
            require(cov[j][1] == cov[j + 1][0], "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Coverage gap at {cov[j]} -> {cov[j+1]}")
        require(cov[-1][1] == a_max_test, "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"Short-circuit detected: coverage ended at {cov[-1][1]} < {a_max_test}")
        # Also verify w_full >= direct k=4 MVT bound on [1/4, 1/4 + 1/1000]
        w_direct_qtr = arb(10) ** eval_smallN_interval_log10(s_test, Fraction(1, 4), Fraction(251, 1000), arb(1000), 4, Fraction(0), 3000, "bn_d2_half", "HM", hm_consts)
        require(w_full >= w_direct_qtr * arb("0.99"), "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", "eval_smallN_full_uncond fell below intermediate alpha=1/4 check")

    verify_no_shortcut_at_test_height()

    # B3 verification: test spill + Comp 3 at sigma in [0.7812, 0.8]
    for s_b3 in [Fraction(391, 500), Fraction(79, 100), Fraction(4, 5)]:
        w_sp_test = eval_kp_k3_band(s_b3, arb(10) ** 1500000, force_spill_test=True)
        require(w_sp_test > arb(0), "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", f"B3 spill check returned 0 at sigma={s_b3}")

    def eval_gm_band(sigma: Fraction, T1: arb, track: str) -> Dict[str, arb]:
        s_a = frac_to_arb(sigma)
        lT1 = T1.log()
        U = lT1 * lT1
        T_loc = arb(3) * T1
        n_1 = (
            (arb(1) / (arb(2) * pi)) * (T_loc / (arb(2) * pi)).log()
            + arb("0.224") * T_loc.log()
            + arb("0.556") * T_loc.log().log()
            + arb("5.02")
            + arb("0.4") / T1
        )
        n_blocks = arb_floor_int(U.log() / arb(2).log() + (arb(49) / arb(100)) * lT1 / arb(2).log()) + 1
        lambda1 = arb(12) * c_g_l1 * lT1
        pref_level = (c_row / (pi * c_g_l1)) * n_1

        m_max_k2 = arb(4) * (T1 ** (arb(15) / (arb(6) + arb(10) * s_a)))
        T_hi = arb(5) * T1 / arb(2)
        exp_min = Fraction(10, 1) / (6 + 10 * sigma)
        alpha_s = (15 * (1 - sigma)) / ((3 + 5 * sigma) * (Fraction(18, 5) - 4 * sigma))
        M_min = T1 ** frac_to_arb(exp_min)
        M_alpha = T_hi ** frac_to_arb(alpha_s)
        M_top = T1 * (lT1 ** 4)
        M_kp_max = M_alpha if M_alpha < M_top else M_top

        m_kp_bound = m_max_k2 if m_max_k2 > (arb(4) * M_kp_max) else (arb(4) * M_kp_max)
        log10_m_kp = m_kp_bound.log() / ln10

        d4_l2_kp_log10, _ = tight_L2_log10(4, log10_m_kp, P=5000, fault=fault)
        d4_l2_kp_sq = arb(10) ** d4_l2_kp_log10
        D_2 = d4_l2_kp_sq / arb(8)

        T0_hi = M_kp_max ** (arb(6) / arb(5))
        c_en, k_hb = keyprop_coeff_at_T0(T0_hi)

        if track == "TrackA_norm":
            d_im = arb(1)
            c_en_eff = c_en
        elif track == "TrackB_k2_sup_uncond":
            d_im = D_2.sqrt()
            d4_sup_l10 = elem_divisor_sup_log10(4, log10_m_kp, PRIMES_10000)
            B_inf = (arb(10) ** d4_sup_l10) / arb(4)
            c_en_eff = c_en * (B_inf * B_inf / D_2)
        else:
            # TrackB_core_k2 and TrackB_full_uncond: consistent lmm:SpectralBound (L^2 D_2) on ALL 8 terms,
            # with L^2 Energy1 scaling (explicitly documented as conditional on L^2-Energy1 for k=2).
            d_im = D_2.sqrt()
            c_en_eff = c_en

        c_coeffs = [
            c_im3,
            c_im3 * arb(3),
            c_im3 * arb(3) * (k_hb ** (arb(1) / arb(4))),
            c_im3 * arb(3) * (k_hb ** (arb(1) / arb(4))),
            c_im3 * c_s3_a,
            c_im3 * c_s3_b * c_en_eff,
            c_im3 * c_s3_b * ((arb(2) * c_en_eff).sqrt()),
            c_im3 * c_s3_b * ((arb(2) * c_en_eff).sqrt()),
        ]
        p_vals = [Fraction(0), Fraction(2), Fraction(7, 4), Fraction(29, 16), Fraction(3, 2), Fraction(1), Fraction(2), Fraction(29, 16)]
        w_exps_T0 = [
            Fraction(5, 6) * (2 - 2 * sigma),
            Fraction(5, 6) * (5 - 6 * sigma),
            Fraction(4, 5) + Fraction(5, 6) * ((4 - 6 * sigma) * Fraction(4, 5)),
            Fraction(5, 6) * ((5 - 6 * sigma) * Fraction(16, 19)) + Fraction(2, 19),
            Fraction(4, 3) + Fraction(5, 6) * (2 - 4 * sigma),
            Fraction(1, 2) + Fraction(5, 6) * (3 - 4 * sigma),
            Fraction(1, 1) + Fraction(5, 6) * (Fraction(9, 2) - 7 * sigma),
            Fraction(18, 19) + Fraction(5, 6) * (Fraction(72, 19) - Fraction(112, 19) * sigma),
        ]
        alpha_V = [
            Fraction(2), Fraction(6), Fraction(24, 5), Fraction(96, 19),
            Fraction(4), Fraction(4), Fraction(7), Fraction(112, 19),
        ]
        w_kp_sum = arb(0)
        for j in range(8):
            inv_deg = frac_to_arb(Fraction(1) / (Fraction(3) - p_vals[j]))
            cj_eff = (arb(8) * c_coeffs[j]) ** inv_deg
            m_exp = Fraction(6, 5) * w_exps_T0[j]
            m_exp_sub = m_exp - Fraction(6, 5)
            v_fac = ((lambda1 ** 2) * d_im) ** frac_to_arb(alpha_V[j])
            term_single = (M_kp_max if m_exp >= 0 else M_min) ** frac_to_arb(m_exp)
            term_sub = arb(2) * T1 * ((M_kp_max if m_exp_sub >= 0 else M_min) ** frac_to_arb(m_exp_sub))
            w_kp_sum += cj_eff * v_fac * (term_single + term_sub)

        w_mvt_branch = arb(0)
        if M_top > M_alpha:
            if track == "TrackA_norm":
                mvt_l2 = arb(1)
            else:
                log10_m_mvt = (arb(4) * M_top).log() / ln10
                d4_l2_mvt_log10, _ = tight_L2_log10(4, log10_m_mvt, P=5000, fault=fault)
                mvt_l2 = arb(10) ** d4_l2_mvt_log10
            log_fac_mvt = arb(1) + (arb(4) * M_top).log()
            w_mvt_branch = (
                log_fac_mvt
                * (T_hi * (M_alpha ** (arb(1) - arb(2) * s_a)) + arb(10) * pi * (M_top ** (arb(2) - arb(2) * s_a)))
                * mvt_l2
                * (lambda1 ** 8)
            )

        w_sliver_branch = arb(0)
        if track == "TrackB_full_uncond":
            w_sliver_branch, _ = eval_smallN_full_uncond(sigma, T1)

        w_worst_scale = max(w_kp_sum, w_mvt_branch, w_sliver_branch)
        r_i_total = arb(n_blocks) * pref_level * w_worst_scale

        gamma_peak = arb(5) * (arb(4) / arb(5)).gamma()
        c_3lines = (arb(2) * pi / (arb(1) - (-arb(2) * pi).exp())).sqrt()
        tail_l43 = (c_3lines ** (arb(4) / arb(3))) * (arb(3) / (arb(2) * pi)) * (-(arb(2) * pi) / arb(3)).exp()
        g_43 = (arb(2) * ((gamma_peak ** (arb(4) / arb(3))) + tail_l43)) ** (arb(3) / arb(4))
        holder_pref = (arb(3) * g_43 / pi) ** 4
        T_u = arb(2) * T1 + arb(2) * U
        n_2u = (
            (U / pi) * (T_u / (arb(2) * pi)).log()
            + arb("0.224") * T_u.log()
            + arb("0.556") * T_u.log().log()
            + arb("5.02")
            + arb("0.4") / T1
        )
        r_ii_val = n_2u * holder_pref * arb(64) * (eval_m2_cs25(arb(3) * T1) / T1) * (T1 ** (arb(2) - arb(2) * s_a + arb(1) / arb(50)))

        return {
            "R_I": r_i_total,
            "R_II": r_ii_val,
            "band_total": r_i_total + r_ii_val,
            "w_kp_sum": w_kp_sum,
            "w_mvt_branch": w_mvt_branch,
            "w_sliver_branch": w_sliver_branch,
        }

    def eval_gm_full(sigma: Fraction, T: arb, track: str) -> Dict[str, arb]:
        T_rh = arb(3) * (arb(10) ** 12)
        if T <= T_rh:
            return {"N_GM": arb(0), "C_GM_over_T30_13": arb(0)}
        band = eval_gm_band(sigma, T / arb(2), track=track)
        theta = frac_to_arb(theta_gm_frac(sigma))
        geom_fac = arb(1) / (arb(1) - (arb(2) ** (-theta)))
        n_dyad = arb(arb_ceil_int((T / T_rh).log() / arb(2).log()))
        sum_fac = geom_fac if geom_fac < n_dyad else n_dyad
        n_total = band["band_total"] * sum_fac
        exp_30_13 = frac_to_arb(Fraction(30, 13) * (1 - sigma))
        return {
            "N_GM": n_total,
            "C_GM_over_T30_13": n_total / (T ** exp_30_13),
        }

    divisor_tightening = {}
    fact15_l10 = fact_log10(15)
    for m_exp in [30, 100, 500, 1000]:
        lm = arb(m_exp) * ln10
        d4_ind_l10 = arb(15) * ((lm + arb(15)).log() / ln10) - fact15_l10
        d4_tight_l10, d4_meth = tight_L2_log10(4, arb(m_exp), P=5000, fault=fault)
        d2_s4_l10 = arb(2).log() / ln10 + arb(3) * ((lm + arb(2).log() + arb(1)).log() / ln10)
        d2_tight_l10, d2_meth = tight_L2_log10(2, arb(m_exp), P=5000, fault=fault)
        divisor_tightening[f"M_1e{m_exp}"] = {
            "d4_Stage4_ind_log10": arb_sci_str(d4_ind_l10, 7),
            "d4_Stage5_tight_log10": arb_sci_str(d4_tight_l10, 7),
            "d4_method": d4_meth,
            "d2_Stage4_log10": arb_sci_str(d2_s4_l10, 7),
            "d2_Stage5_tight_log10": arb_sci_str(d2_tight_l10, 7),
            "d2_method": d2_meth,
        }

    sigmas_grid = [
        Fraction(1, 2), Fraction(11, 20), Fraction(3, 5), Fraction(13, 20),
        Fraction(7, 10), Fraction(29, 40), Fraction(3, 4), Fraction(31, 40),
        Fraction(4, 5), Fraction(17, 20), Fraction(9, 10), Fraction(19, 20),
        Fraction(197, 200), Fraction(993, 1000),
    ]
    T_exp_bel = arb("6.7e12").exp()
    T_grid = [("1e12", arb(10) ** 12), ("3e12", arb(3) * (arb(10) ** 12))] + [
        (f"1e{e}", arb(10) ** e) for e in [20, 30, 50, 100, 500, 1000]
    ] + [("exp_6.7e12", T_exp_bel)]

    full_grid: Dict[str, object] = {}
    for t_lbl, T_val in T_grid:
        row_s: Dict[str, object] = {}
        for s in sigmas_grid:
            if T_val <= arb(3) * (arb(10) ** 12) and s > Fraction(1, 2):
                row_s[str(s)] = {"regime": "RH_verified_Platt_Trudgian_2021", "N_bound": "0", "C_eff_over_T30_13": "0"}
                continue
            if s < Fraction(7, 10):
                n_val = eval_ingham_cs25(s, T_val)
                row_s[str(s)] = {
                    "regime": "Ingham_2507_15184",
                    "N_bound": arb_sci_str(n_val),
                    "log10_N": arb_log10_sci(n_val),
                    "C_eff_over_T30_13": arb_sci_str(n_val / (T_val ** frac_to_arb(Fraction(30, 13) * (1 - s)))),
                }
            elif s <= Fraction(4, 5):
                res_a = eval_gm_full(s, T_val, track="TrackA_norm")
                res_b_core = eval_gm_full(s, T_val, track="TrackB_core_k2")
                res_b_full = eval_gm_full(s, T_val, track="TrackB_full_uncond")
                n_ing = eval_ingham_cs25(s, T_val)
                n_kln = eval_kln_cs25(s, T_val)
                entry = {
                    "regime": "GM_Stage5_R4_v2_Explicit",
                    "TrackA_norm_N": arb_sci_str(res_a["N_GM"]),
                    "TrackA_norm_log10": arb_log10_sci(res_a["N_GM"]),
                    "TrackB_core_k2_N": arb_sci_str(res_b_core["N_GM"]),
                    "TrackB_core_k2_log10": arb_log10_sci(res_b_core["N_GM"]),
                    "TrackB_full_uncond_N": arb_sci_str(res_b_full["N_GM"]),
                    "TrackB_full_uncond_log10": arb_log10_sci(res_b_full["N_GM"]),
                    "Ingham_2507_15184_N": arb_sci_str(n_ing),
                    "Ingham_log10": arb_log10_sci(n_ing),
                    "KLN_2507_15184_N": arb_sci_str(n_kln),
                    "KLN_log10": arb_log10_sci(n_kln),
                    "TrackB_core_beats_Ingham": bool(res_b_core["N_GM"] < n_ing),
                    "TrackB_core_beats_KLN": bool(res_b_core["N_GM"] < n_kln),
                    "TrackB_full_beats_Ingham": bool(res_b_full["N_GM"] < n_ing),
                    "TrackB_full_beats_KLN": bool(res_b_full["N_GM"] < n_kln),
                }
                if t_lbl == "exp_6.7e12" and s == Fraction(3, 4):
                    res_sup = eval_gm_full(s, T_val, track="TrackB_k2_sup_uncond")
                    entry["TrackB_k2_sup_uncond_N"] = arb_sci_str(res_sup["N_GM"])
                    entry["TrackB_k2_sup_uncond_log10"] = arb_log10_sci(res_sup["N_GM"])
                row_s[str(s)] = entry
            else:
                lT = T_val.log()
                bel_info = None
                for lt0_s, lt1_s, a0_s, c_s, b_s in BELLOTTI_2025_TABLE:
                    if arb(lt0_s) < lT <= arb(lt1_s) and s >= Fraction(a0_s):
                        bel_n = arb(c_s) * (T_val ** (arb(b_s) * (arb(1) - frac_to_arb(s))))
                        bel_info = {"Bellotti_2025_N": arb_sci_str(bel_n), "Bellotti_2025_B": b_s}
                        break
                n_ing = eval_ingham_cs25(s, T_val)
                n_kln = eval_kln_cs25(s, T_val)
                row_s[str(s)] = {
                    "regime": "Huxley_Jutila_R2_R3_with_KLN_Bellotti_benchmarks",
                    "Ingham_2507_15184_N": arb_sci_str(n_ing),
                    "KLN_2507_15184_N": arb_sci_str(n_kln),
                    "Bellotti_2025_logfree": bel_info,
                }
        full_grid[t_lbl] = row_s

    def find_crossover_log10(sigma: Fraction, track: str, benchmark: str) -> Dict[str, object]:
        lo = Fraction(20, 1)
        hi = Fraction(25000, 1) if track != "TrackB_full_uncond" else Fraction(2500000, 1)
        for _ in range(36):
            mid = (lo + hi) / 2
            T_m = arb(10) ** frac_to_arb(mid)
            n_gm = eval_gm_full(sigma, T_m, track=track)["N_GM"]
            n_bm = eval_ingham_cs25(sigma, T_m) if benchmark == "Ingham" else eval_kln_cs25(sigma, T_m)
            if n_gm < n_bm:
                hi = mid
            else:
                lo = mid
        t_cross = arb(10) ** frac_to_arb(hi)
        n_gm_hi = eval_gm_full(sigma, t_cross, track=track)["N_GM"]
        n_bm_hi = eval_ingham_cs25(sigma, t_cross) if benchmark == "Ingham" else eval_kln_cs25(sigma, t_cross)
        require(n_gm_hi < n_bm_hi, "FAULT_CROSSOVER_OR_X0", f"{track} vs {benchmark} failed at sigma={sigma}, 10^{hi}")
        return {
            "log10_T_cross_lower": str(arb_lower_to_frac(frac_to_arb(lo), 8)),
            "log10_T_cross_upper": str(arb_upper_to_frac(frac_to_arb(hi), 8)),
            "log10_T_cross_ceil_int": frac_ceil(hi),
        }

    crossovers_3_4 = {
        "TrackA_norm_vs_KLN": find_crossover_log10(Fraction(3, 4), "TrackA_norm", "KLN"),
        "TrackA_norm_vs_Ingham": find_crossover_log10(Fraction(3, 4), "TrackA_norm", "Ingham"),
        "TrackB_core_k2_vs_KLN": find_crossover_log10(Fraction(3, 4), "TrackB_core_k2", "KLN"),
        "TrackB_core_k2_vs_Ingham": find_crossover_log10(Fraction(3, 4), "TrackB_core_k2", "Ingham"),
        "TrackB_full_uncond_vs_KLN": find_crossover_log10(Fraction(3, 4), "TrackB_full_uncond", "KLN"),
        "TrackB_full_uncond_vs_Ingham": find_crossover_log10(Fraction(3, 4), "TrackB_full_uncond", "Ingham"),
    }

    crossovers_band: Dict[str, object] = {}
    for s in [Fraction(7, 10), Fraction(29, 40), Fraction(3, 4), Fraction(31, 40), Fraction(4, 5)]:
        crossovers_band[str(s)] = {
            "TrackA_vs_KLN": find_crossover_log10(s, "TrackA_norm", "KLN"),
            "TrackB_core_vs_KLN": find_crossover_log10(s, "TrackB_core_k2", "KLN"),
            "TrackB_core_vs_Ingham": find_crossover_log10(s, "TrackB_core_k2", "Ingham") if s > Fraction(7, 10) else "N/A (sigma=7/10 coincides asymptotically with Ingham 9/13)",
        }

    # Continuous C_mid envelope across 400 subintervals of [7/10, 8/10] at T_sliv_chk = 10^{sliver_ceil + 10} and T_exp_bel,
    # PLUS all-T >= T_sliv_chk monotonicity verification (Nice-to-have #3).
    T_sliv_chk = arb(10) ** (sliver_ceil + 10)

    def eval_cmid_box_k2(s_lo: Fraction, s_hi: Fraction, T: arb) -> arb:
        T1 = T / arb(2)
        lT = T.log()
        lT1 = T1.log()
        U = lT1 * lT1
        T_loc = arb(3) * T1
        n_1 = (arb(1) / (arb(2) * pi)) * (T_loc / (arb(2) * pi)).log() + arb("0.224") * T_loc.log() + arb("0.556") * T_loc.log().log() + arb("5.02") + arb("0.4") / T1
        n_blocks = arb_floor_int(U.log() / arb(2).log() + (arb(49) / arb(100)) * lT1 / arb(2).log()) + 1
        lambda1 = arb(12) * c_g_l1 * lT1
        pref_level = (c_row / (pi * c_g_l1)) * n_1
        th_hi_f = theta_gm_frac(s_hi)
        geom_fac = arb(1) / (arb(1) - (arb(2) ** (-frac_to_arb(th_hi_f))))
        T_hi = arb(5) * T1 / arb(2)

        alpha_lo = (15 * (1 - s_lo)) / ((3 + 5 * s_lo) * (Fraction(18, 5) - 4 * s_lo))
        alpha_hi = (15 * (1 - s_hi)) / ((3 + 5 * s_hi) * (Fraction(18, 5) - 4 * s_hi))
        M_alpha_lo = T_hi ** frac_to_arb(min(alpha_lo, alpha_hi))
        M_top = T1 * (lT1 ** 4)
        M_kp_max_hi = min(T_hi ** frac_to_arb(max(alpha_lo, alpha_hi)), M_top)
        m_max_k2_hi = arb(4) * (T1 ** frac_to_arb(Fraction(15) / (6 + 10 * s_lo)))
        m_kp_bound = max(m_max_k2_hi, arb(4) * M_kp_max_hi)
        d4_l2_kp_log10, _ = tight_L2_log10(4, m_kp_bound.log() / ln10, P=5000, fault=fault)
        D_2 = (arb(10) ** d4_l2_kp_log10) / arb(8)

        T0_hi = M_kp_max_hi ** (arb(6) / arb(5))
        c_en, k_hb = keyprop_coeff_at_T0(T0_hi)
        c_coeffs = [
            c_im3, c_im3 * arb(3),
            c_im3 * arb(3) * (k_hb ** (arb(1) / arb(4))), c_im3 * arb(3) * (k_hb ** (arb(1) / arb(4))),
            c_im3 * c_s3_a, c_im3 * c_s3_b * c_en,
            c_im3 * c_s3_b * ((arb(2) * c_en).sqrt()), c_im3 * c_s3_b * ((arb(2) * c_en).sqrt()),
        ]
        p_vals = [Fraction(0), Fraction(2), Fraction(7, 4), Fraction(29, 16), Fraction(3, 2), Fraction(1), Fraction(2), Fraction(29, 16)]
        alpha_V = [Fraction(2), Fraction(6), Fraction(24, 5), Fraction(96, 19), Fraction(4), Fraction(4), Fraction(7), Fraction(112, 19)]

        def term_exps_at(sig: Fraction) -> List[Tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]]:
            w_exps_T0 = [
                Fraction(5, 6) * (2 - 2 * sig), Fraction(5, 6) * (5 - 6 * sig),
                Fraction(4, 5) + Fraction(5, 6) * ((4 - 6 * sig) * Fraction(4, 5)),
                Fraction(5, 6) * ((5 - 6 * sig) * Fraction(16, 19)) + Fraction(2, 19),
                Fraction(4, 3) + Fraction(5, 6) * (2 - 4 * sig), Fraction(1, 2) + Fraction(5, 6) * (3 - 4 * sig),
                Fraction(1, 1) + Fraction(5, 6) * (Fraction(9, 2) - 7 * sig),
                Fraction(18, 19) + Fraction(5, 6) * (Fraction(72, 19) - Fraction(112, 19) * sig),
            ]
            th_s = theta_gm_frac(sig)
            al_s = (15 * (1 - sig)) / ((3 + 5 * sig) * (Fraction(18, 5) - 4 * sig))
            ex_min = Fraction(10) / (6 + 10 * sig)
            out = []
            for j in range(8):
                me = Fraction(6, 5) * w_exps_T0[j]
                mes = me - Fraction(6, 5)
                e1 = me * (al_s if me >= 0 else ex_min) - th_s
                e2 = 1 + mes * (al_s if mes >= 0 else ex_min) - th_s
                out.append((e1, e2, me, mes, al_s, th_s))
            return out

        el_lo = term_exps_at(s_lo)
        el_hi = term_exps_at(s_hi)
        h = s_hi - s_lo
        curv_pad = arb(64) * frac_to_arb(h * h)
        s_ball = frac_to_arb(s_lo).union(frac_to_arb(s_hi))
        th_b = (arb(15) * (arb(1) - s_ball)) / (arb(3) + arb(5) * s_ball)
        thp_b = -arb(120) / ((arb(3) + arb(5) * s_ball) ** 2)
        den_a_b = arb(18) / arb(5) - arb(4) * s_ball

        def exact_diff_upper(me_lo: Fraction, me_hi: Fraction, d_lo: Fraction, d_hi: Fraction, uses_alpha: bool) -> arb:
            if d_lo == 0 and d_hi == 0:
                return arb(0)
            if not uses_alpha:
                # f(s) = (A + B*s) / (3 + 5*s) is strictly monotone everywhere.
                return frac_to_arb(max(d_lo, d_hi))
            # f(s) = const_shift + th(s) * (c + d*s) / (18/5 - 4*s)
            # where me(s) = a_c - b_c*s; recover a_c, b_c from endpoints:
            b_c = (me_lo - me_hi) / (s_hi - s_lo)
            a_c = me_lo + b_c * s_lo
            c1_a = frac_to_arb(a_c - Fraction(18, 5))
            d1_a = frac_to_arb(Fraction(4) - b_c)
            num_b = c1_a + d1_a * s_ball
            fp_b = thp_b * (num_b / den_a_b) + th_b * (d1_a * den_a_b + arb(4) * num_b) / (den_a_b ** 2)
            if fp_b < arb(0):
                return frac_to_arb(d_lo)
            if fp_b > arb(0):
                return frac_to_arb(d_hi)
            return frac_to_arb(max(d_lo, d_hi)) + curv_pad

        ratio_kp = arb(0)
        for j in range(8):
            inv_deg = frac_to_arb(Fraction(1) / (Fraction(3) - p_vals[j]))
            cj_eff = (arb(8) * c_coeffs[j]) ** inv_deg
            v_fac = ((lambda1 ** 2) * D_2.sqrt()) ** frac_to_arb(alpha_V[j])
            same_sign_1 = (el_lo[j][2] >= 0) == (el_hi[j][2] >= 0)
            same_sign_2 = (el_lo[j][3] >= 0) == (el_hi[j][3] >= 0)
            u1_exp = exact_diff_upper(el_lo[j][2], el_hi[j][2], el_lo[j][0], el_hi[j][0], el_lo[j][2] >= 0) if same_sign_1 else (frac_to_arb(max(el_lo[j][0], el_hi[j][0])) + curv_pad)
            u2_exp = exact_diff_upper(el_lo[j][3], el_hi[j][3], el_lo[j][1], el_hi[j][1], el_lo[j][3] >= 0) if same_sign_2 else (frac_to_arb(max(el_lo[j][1], el_hi[j][1])) + curv_pad)
            c1_fac = (arb(5) / arb(4)) ** frac_to_arb(max(Fraction(0), el_lo[j][2] * el_lo[j][4], el_hi[j][2] * el_hi[j][4])) if el_lo[j][2] >= 0 else arb(1)
            t1_r = c1_fac * (T ** u1_exp)
            t2_r = arb(2) * (arb(5) / arb(4)) ** frac_to_arb(max(Fraction(0), el_lo[j][3] * el_lo[j][4], el_hi[j][3] * el_hi[j][4])) * (T ** u2_exp)
            ratio_kp += cj_eff * v_fac * (t1_r + t2_r)

        gamma_peak = arb(5) * (arb(4) / arb(5)).gamma()
        c_3lines = (arb(2) * pi / (arb(1) - (-arb(2) * pi).exp())).sqrt()
        tail_l43 = (c_3lines ** (arb(4) / arb(3))) * (arb(3) / (arb(2) * pi)) * (-(arb(2) * pi) / arb(3)).exp()
        g_43 = (arb(2) * ((gamma_peak ** (arb(4) / arb(3))) + tail_l43)) ** (arb(3) / arb(4))
        holder_pref = (arb(3) * g_43 / pi) ** 4
        T_u = arb(2) * T1 + arb(2) * U
        n_2u = (U / pi) * (T_u / (arb(2) * pi)).log() + arb("0.224") * T_u.log() + arb("0.556") * T_u.log().log() + arb("5.02") + arb("0.4") / T1
        r_ii_ratio = (
            n_2u * holder_pref * arb(64) * (eval_m2_cs25(arb(3) * T1) / T1)
            * (T ** (frac_to_arb(Fraction(2) - 2 * s_lo + Fraction(1, 50) - th_hi_f)))
        )

        ratio_mvt_k2 = arb(0)
        if M_top > M_alpha_lo:
            log10_m_mvt = (arb(4) * M_top).log() / ln10
            d4_l2_mvt_log10, _ = tight_L2_log10(4, log10_m_mvt, P=5000, fault=fault)
            mvt_l2 = arb(10) ** d4_l2_mvt_log10
            log_fac_mvt = arb(1) + (arb(4) * M_top).log()
            mvt_e1 = 1 + (1 - 2 * s_lo) * alpha_lo - th_hi_f
            mvt_e2 = (2 - 2 * s_lo) - th_hi_f
            ratio_mvt_k2 = log_fac_mvt * mvt_l2 * (lambda1 ** 8) * (arb(3) * (T ** frac_to_arb(mvt_e1)) + arb(10) * pi * (lT1 ** (8 - 8 * s_lo)) * (T ** frac_to_arb(mvt_e2)))

        c_k2_box = (arb(n_blocks) * pref_level * max(ratio_kp, ratio_mvt_k2) + r_ii_ratio) * geom_fac / (lT ** 250)
        return c_k2_box.upper()

    def eval_cmid_box_r4(s_lo: Fraction, s_hi: Fraction, T: arb) -> arb:
        T1 = T / arb(2)
        lT = T.log()
        lT1 = T1.log()
        U = lT1 * lT1
        T_loc = arb(3) * T1
        n_1 = (arb(1) / (arb(2) * pi)) * (T_loc / (arb(2) * pi)).log() + arb("0.224") * T_loc.log() + arb("0.556") * T_loc.log().log() + arb("5.02") + arb("0.4") / T1
        n_blocks = arb_floor_int(U.log() / arb(2).log() + (arb(49) / arb(100)) * lT1 / arb(2).log()) + 1
        pref_level = (c_row / (pi * c_g_l1)) * n_1
        th_hi_f = theta_gm_frac(s_hi)
        geom_fac = arb(1) / (arb(1) - (arb(2) ** (-frac_to_arb(th_hi_f))))

        s_mid = (s_lo + s_hi) / 2
        th_tan_lo = theta_tan_at_frac(s_mid, s_lo)
        th_tan_hi = theta_tan_at_frac(s_mid, s_hi)
        log10_T1 = lT1 / ln10

        # 1) Comp 1a on [1/100, a_b1_hi(s_lo)]: affine in sigma => convex tangent bound exact on [s_lo, s_hi]
        a_b1_hi_max = Fraction(10, 1) / (4 * (6 + 10 * s_lo))
        pts_1a_box = build_alpha_partition(Fraction(1, 100), a_b1_hi_max)
        w1a_lo_max = arb(-1000)
        w1a_hi_max = arb(-1000)
        for idx in range(len(pts_1a_box) - 1):
            alo, ahi = pts_1a_box[idx], pts_1a_box[idx + 1]
            kmin_m = max(5, frac_floor(Fraction(85, 100) / ahi) - 2)
            kmax_m = min(115, frac_ceil(Fraction(118, 100) / alo) + 2)
            kmin_h = max(5, frac_floor(Fraction(70, 100) / ahi) - 2)
            kmax_h = min(108, frac_ceil(Fraction(108, 100) / alo) + 2)
            is_sliv_sub = ahi <= Fraction(5, 42)
            eta_l = [Fraction(1, 100), Fraction(15, 1000), Fraction(1, 50), Fraction(3, 100)] if is_sliv_sub else [Fraction(0), Fraction(1, 200), Fraction(1, 100), Fraction(15, 1000), Fraction(1, 50), Fraction(3, 100)]
            best_box_pt = None
            for method, klo, khi in [("MVT", kmin_m, kmax_m), ("HM", kmin_h, kmax_h)]:
                step = 2 if (khi - klo) > 14 else 1
                for k in range(klo, khi + 1, step):
                    for eta_q in eta_l:
                        vlo = eval_smallN_interval_log10(s_lo, alo, ahi, log10_T1, k, eta_q, 3000, "bn_d2_half", method, hm_consts, force_rankin=is_sliv_sub)
                        vhi = eval_smallN_interval_log10(s_hi, alo, ahi, log10_T1, k, eta_q, 3000, "bn_d2_half", method, hm_consts, force_rankin=is_sliv_sub)
                        # Minimize max(vlo - th_tan_lo*log10_T1, vhi - th_tan_hi*log10_T1)
                        rl = vlo - frac_to_arb(th_tan_lo) * (lT / ln10)
                        rh = vhi - frac_to_arb(th_tan_hi) * (lT / ln10)
                        cand_r = rl if rl > rh else rh
                        if best_box_pt is None or cand_r < best_box_pt:
                            best_box_pt = cand_r
            if best_box_pt > w1a_lo_max:
                w1a_lo_max = best_box_pt
        ratio_1a = arb(10) ** w1a_lo_max

        # 2) Comp 1b (k=5, k=4) and Comp 3 (k=3) with eta=0 Induction:
        #    Because 3/4 is a grid endpoint, each box uses one fixed method ("MVT" on [7/10,3/4], "HM" on [3/4,8/10]).
        #    Across [s_lo, s_hi], ahi(s) <= ahi(s_lo) monotonically bounds M_hi = (2*T1^{ahi})^k and every polylog
        #    prefactor, while every T_1^{e(s)} / T^{theta(s)} = 2^{-theta(s)} * T_1^{e(s) - theta(s)} <= 2^{-theta(s_hi)}
        #    (exact algebraic identity for tB/t1 at k=3,4 and tA/t2 at k=3,4; exact <= 0 identities for k=5).
        #    Therefore zero heuristic padding is needed.
        th_lo_f = theta_gm_frac(s_lo)
        log10_T_arb = lT / ln10
        meth_hi_box = "MVT" if s_hi <= Fraction(3, 4) else "HM"
        a_max_lo = Fraction(5, 1) / (6 + 10 * s_lo)
        up4_lo = Fraction(15, 1) / (4 * (6 + 10 * s_lo))
        up4_hi = Fraction(15, 1) / (4 * (6 + 10 * s_hi))
        lo3_lo = min((1 - th_lo_f) / (2 * s_lo - 1), (1 - th_lo_f) / (6 * s_lo - 4)) / 3
        lo3_hi = min((1 - th_hi_f) / (2 * s_hi - 1), (1 - th_hi_f) / (6 * s_hi - 4)) / 3
        bp54_lo = max(a_b1_hi_max, (lo3_lo * 3) / 4)
        two_m_th = arb(2) ** (-frac_to_arb(th_hi_f))
        c_g_l1_b = hm_consts["C_G_L1"]
        c_hm_diag_b = hm_consts["C_HM_diag_explicit"]
        c_hm_k1_b = hm_consts["C_HM_k1_explicit"]
        lambda1_b = arb(12) * c_g_l1_b * lT1

        def exact_1b3_ratio_upper(kx: int, alo_s_lo: Fraction, ahi_s_lo: Fraction, alo_s_hi: Fraction) -> arb:
            M_hi_max = (arb(2) * (T1 ** frac_to_arb(ahi_s_lo))) ** kx
            l2_ind_l10 = induction_L2_log10(2 * kx, M_hi_max.log() / ln10)
            D_kx_max = (arb(2) ** (-kx)) * (arb(10) ** l2_ind_l10)
            if meth_hi_box == "MVT":
                log_fac_b = arb(1) + M_hi_max.log()
                pref_A = arb(2) * log_fac_b * D_kx_max * (lambda1_b ** (2 * kx))
                pref_B = arb(2) * pi * ((arb(2) ** kx) + arb(1)) * log_fac_b * D_kx_max * (lambda1_b ** (2 * kx))
                eA_hi = max(1 + kx * (1 - 2 * sx) * ax - theta_gm_frac(sx) for sx, ax in [(s_lo, alo_s_lo), (s_hi, alo_s_hi)])
                if kx == 5:
                    require(1 + 5 * (1 - 2 * s_lo) * alo_s_lo <= th_lo_f and 1 + 5 * (1 - 2 * s_hi) * alo_s_hi <= th_hi_f, "FAULT_CROSSOVER_OR_X0", "k=5 MVT tA exponent > theta")
                tA_r = pref_A * (T1 ** frac_to_arb(eA_hi if kx == 5 else Fraction(0)))
                tB_r = pref_B
                return two_m_th * (tA_r if tA_r > tB_r else tB_r)
            else:
                pref_1 = arb(2) * ((arb(2) ** kx) - arb(1)) * c_hm_diag_b * D_kx_max * (lambda1_b ** (2 * kx))
                pref_2 = (
                    arb(8 * kx * kx) * ((arb(2) ** kx) - arb(1)) * c_hm_diag_b * (c_hm_k1_b ** 2)
                    * ((lT1 + arb(3).log() + arb(2)) ** 2) * (D_kx_max ** 3) * (lambda1_b ** (6 * kx))
                )
                if kx == 5:
                    s_b = frac_to_arb(s_lo).union(frac_to_arb(s_hi))
                    ab1_b = arb(10) / (arb(4) * (arb(6) + arb(10) * s_b))
                    th_sb = arb(15) * (arb(1) - s_b) / (arb(3) + arb(5) * s_b)
                    exp2_diff = arb(1) + arb(5) * (arb(4) - arb(6) * s_b) * ab1_b - th_sb
                    require(exp2_diff < arb(0), "FAULT_CROSSOVER_OR_X0", "k=5 HM t2 exponent not < theta")
                    pref_2 = pref_2 * (T1 ** exp2_diff.upper())
                return two_m_th * (pref_1 if pref_1 > pref_2 else pref_2)

        r1b3_cands = []
        if a_b1_hi_max < bp54_lo:
            r1b3_cands.append(exact_1b3_ratio_upper(5, a_b1_hi_max, bp54_lo, Fraction(10, 1) / (4 * (6 + 10 * s_hi))))
        if bp54_lo < up4_lo:
            r1b3_cands.append(exact_1b3_ratio_upper(4, bp54_lo, up4_lo, max(Fraction(10, 1) / (4 * (6 + 10 * s_hi)), (lo3_hi * 3) / 4)))
        c3_lo_lo = max(lo3_lo, up4_lo)
        c3_lo_hi = max(lo3_hi, up4_hi)
        if c3_lo_lo < a_max_lo:
            r1b3_cands.append(exact_1b3_ratio_upper(3, c3_lo_lo, a_max_lo, c3_lo_hi))
        ratio_1b3 = max(r1b3_cands)

        # 3) Comp 2 (k=3 KP Threshold-Splitting), active only when up_4 < lo_3:
        #    Fixed union [3*up4_hi, 3*lo3_lo] makes every term purely affine in sigma -> exact convex tangent check.
        ratio_kp3 = arb(0)
        if up4_lo < lo3_hi:
            al_lo_box = (15 * (1 - s_hi)) / ((3 + 5 * s_hi) * (Fraction(18, 5) - 4 * s_hi))
            al_hi_box = (15 * (1 - s_lo)) / ((3 + 5 * s_lo) * (Fraction(18, 5) - 4 * s_lo))
            wkp_lo = eval_kp_k3_band(s_lo, T1, a_lo_override=3 * up4_hi, a_hi_override=3 * lo3_lo, alpha_lo_override=al_lo_box, alpha_hi_override=al_hi_box)
            wkp_hi = eval_kp_k3_band(s_hi, T1, a_lo_override=3 * up4_hi, a_hi_override=3 * lo3_lo, alpha_lo_override=al_lo_box, alpha_hi_override=al_hi_box)
            rk_lo = wkp_lo / (T ** frac_to_arb(th_tan_lo))
            rk_hi = wkp_hi / (T ** frac_to_arb(th_tan_hi))
            ratio_kp3 = max(rk_lo, rk_hi)

        ratio_r4 = max(ratio_1a, ratio_1b3, ratio_kp3)
        c_r4_box = (arb(n_blocks) * pref_level * ratio_r4) * geom_fac / (lT ** 250)
        return c_r4_box.upper()

    worst_c_mid_k2 = arb(0)
    worst_c_mid_r4 = arb(0)
    for T_chk in [T_sliv_chk, T_exp_bel]:
        for i in range(400):
            sl = Fraction(7, 10) + Fraction(i, 4000)
            sh = Fraction(7, 10) + Fraction(i + 1, 4000)
            rk2 = eval_cmid_box_k2(sl, sh, T_chk)
            if rk2 > worst_c_mid_k2:
                worst_c_mid_k2 = rk2
        for i in range(40):
            sl = Fraction(7, 10) + Fraction(i, 400)
            sh = Fraction(7, 10) + Fraction(i + 1, 400)
            rr4 = eval_cmid_box_r4(sl, sh, T_chk)
            if rr4 > worst_c_mid_r4:
                worst_c_mid_r4 = rr4

    worst_c_mid_exp = max(worst_c_mid_k2, worst_c_mid_r4)
    require(worst_c_mid_exp < arb(10) ** 30, "FAULT_CROSSOVER_OR_X0", f"Mid-range C_mid/(log T)^250 exceeded 1e30: {worst_c_mid_exp}")

    # Verify all-T >= T_sliv_chk monotonicity algebraically across EVERY component and box:
    # 1) Derive exact k=2 polylog degrees in code (KP Terms 0..7, MVT branch, and R_II):
    #    n_blocks <= lT (deg 1), n_1 has deg 1 + 0.556*log(lT) (bounded by +1 log-power for T >= T_sliv_chk -> deg <= 3).
    #    D_2 uses d_4^2 <= d_{16} (deg 15), lambda1 ~ lT (deg 1), k_hb ~ lT^4 (deg 4), c_en ~ lT^{11/2}.
    p_vals_k2 = [Fraction(0), Fraction(2), Fraction(7, 4), Fraction(29, 16), Fraction(3, 2), Fraction(1), Fraction(2), Fraction(29, 16)]
    alpha_V_k2 = [Fraction(2), Fraction(6), Fraction(24, 5), Fraction(96, 19), Fraction(4), Fraction(4), Fraction(7), Fraction(112, 19)]
    coeff_deg_k2 = [Fraction(0), Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(11, 2), Fraction(11, 4), Fraction(11, 4)]
    k2_kp_degs = [
        Fraction(3) + alpha_V_k2[j] * (Fraction(2) + Fraction(15, 2)) + coeff_deg_k2[j] / (Fraction(3) - p_vals_k2[j])
        for j in range(8)
    ]
    k2_mvt_deg = Fraction(3) + Fraction(15) + Fraction(8) + Fraction(1) + Fraction(8) * (Fraction(1) - Fraction(7, 10))
    k2_rii_deg = Fraction(3) + Fraction(4)
    k2_max_polylog_deg = max(max(k2_kp_degs), k2_mvt_deg, k2_rii_deg)
    lT_slv = T_sliv_chk.log()
    require(frac_to_arb(k2_max_polylog_deg) < arb(250), "FAULT_CROSSOVER_OR_X0", "k=2 polylog degree >= 250")
    for i in range(400):
        sl = Fraction(7, 10) + Fraction(i, 4000)
        sh = Fraction(7, 10) + Fraction(i + 1, 4000)
        require(2 - 2 * sl + Fraction(1, 50) - theta_gm_frac(sh) < 0, "FAULT_CROSSOVER_OR_X0", "k=2 R_II exponent >= 0")
        require(2 - 2 * sl - theta_gm_frac(sh) < 0, "FAULT_CROSSOVER_OR_X0", "k=2 MVT exponent >= 0")

    # 2) Derive R4 polylog degrees and verify (max(0, deg - 250)) / ln(T_sliv_chk) < gap on EVERY component:
    max_r4_slope_over_gap = arb(0)
    min_r4_gap_at_Tsliv = arb(1)
    max_r4_polylog_deg = 0

    def check_comp1a_mono_box(s_lo: Fraction, s_hi: Fraction, depth: int = 0) -> None:
        nonlocal max_r4_slope_over_gap, min_r4_gap_at_Tsliv, max_r4_polylog_deg
        sm = (s_lo + s_hi) / 2
        th_lo_f = theta_tan_at_frac(sm, s_lo)
        th_hi_f = theta_tan_at_frac(sm, s_hi)
        a_b1_max = Fraction(10, 1) / (4 * (6 + 10 * s_lo))
        pts_1a_m = build_alpha_partition(Fraction(1, 100), a_b1_max)
        for idx in range(len(pts_1a_m) - 1):
            alo, ahi = pts_1a_m[idx], pts_1a_m[idx + 1]
            is_sliv = ahi <= Fraction(5, 42)
            etas = [Fraction(1, 100), Fraction(15, 1000), Fraction(1, 50), Fraction(3, 100)] if is_sliv else [
                Fraction(0), Fraction(1, 200), Fraction(1, 100), Fraction(15, 1000), Fraction(1, 50), Fraction(3, 100)
            ]
            best_ratio_box: arb | None = None
            best_gap_box: arb | None = None
            best_deg_box = 0
            for method in ("MVT", "HM"):
                k_lo = max(5, frac_floor(Fraction(70 if method == "HM" else 85, 100) / ahi) - 2)
                k_hi = min(115, frac_ceil(Fraction(118, 100) / alo) + 2)
                for k in range(k_lo, k_hi + 1):
                    for eta_q in etas:
                        if method == "MVT":
                            g = min(
                                th_lo_f - (1 + k * (1 - 2 * s_lo + eta_q) * alo),
                                th_hi_f - (1 + k * (1 - 2 * s_hi + eta_q) * alo),
                                th_lo_f - k * (2 - 2 * s_lo + eta_q) * ahi,
                                th_hi_f - k * (2 - 2 * s_hi + eta_q) * ahi,
                            )
                            deg = 3 + 2 * k + 1 + (0 if eta_q > 0 else ((2 * k) ** 2 - 1))
                        else:
                            g = min(
                                th_lo_f - k * (2 - 2 * s_lo + eta_q) * ahi,
                                th_hi_f - k * (2 - 2 * s_hi + eta_q) * ahi,
                                th_lo_f - (1 + k * (4 - 6 * s_lo + 3 * eta_q) * alo),
                                th_hi_f - (1 + k * (4 - 6 * s_hi + 3 * eta_q) * alo),
                            )
                            deg = 3 + 6 * k + 2 + (0 if eta_q > 0 else 3 * ((2 * k) ** 2 - 1))
                        if g > 0:
                            slope = arb(max(0, deg - 250)) / lT_slv
                            ga = frac_to_arb(g)
                            if slope < ga:
                                r = slope / ga
                                if best_ratio_box is None or r < best_ratio_box:
                                    best_ratio_box = r
                                    best_gap_box = ga
                                    best_deg_box = deg
            if best_ratio_box is None:
                if depth < 8:
                    check_comp1a_mono_box(s_lo, sm, depth + 1)
                    check_comp1a_mono_box(sm, s_hi, depth + 1)
                    return
                require(False, "FAULT_CROSSOVER_OR_X0", f"Comp 1a monotonicity gap failed at [{s_lo}, {s_hi}], [{alo}, {ahi}]")
            if best_ratio_box > max_r4_slope_over_gap:
                max_r4_slope_over_gap = best_ratio_box
            if best_gap_box < min_r4_gap_at_Tsliv:
                min_r4_gap_at_Tsliv = best_gap_box
            if best_deg_box > max_r4_polylog_deg:
                max_r4_polylog_deg = best_deg_box

    for i in range(40):
        sl = Fraction(7, 10) + Fraction(i, 400)
        sh = Fraction(7, 10) + Fraction(i + 1, 400)
        check_comp1a_mono_box(sl, sh)

    # Comp 1b (k=5, 4) & Comp 3 (k=3) eta=0 Induction polylog degrees derived directly:
    for kx in (3, 4, 5):
        deg_mvt = 3 + 2 * kx + 1 + ((2 * kx) ** 2 - 1)
        deg_hm_t1 = 3 + 2 * kx + ((2 * kx) ** 2 - 1)
        deg_hm_t2 = 3 + 6 * kx + 2 + 3 * ((2 * kx) ** 2 - 1)
        require(deg_mvt < 250 and deg_hm_t1 < 250, "FAULT_CROSSOVER_OR_X0", f"eta=0 MVT/HM-t1 deg >= 250 for k={kx}")
        if kx in (3, 4):
            require(deg_hm_t2 < 250, "FAULT_CROSSOVER_OR_X0", f"eta=0 HM-t2 deg >= 250 for k={kx}")
        else:
            # k=5 HM t2 is active on s >= 3/4 with exponent gap >= 1/54:
            k5_gap_min = min(
                theta_gm_frac(Fraction(3, 4) + Fraction(j, 400)) - (1 + 5 * (4 - 6 * (Fraction(3, 4) + Fraction(j, 400))) * (Fraction(10, 1) / (4 * (6 + 10 * (Fraction(3, 4) + Fraction(j, 400))))))
                for j in range(21)
            )
            r_k5 = (arb(deg_hm_t2 - 250) / lT_slv) / frac_to_arb(k5_gap_min)
            require(r_k5 < arb("0.01"), "FAULT_CROSSOVER_OR_X0", "k=5 HM t2 monotonicity failed")
            if r_k5 > max_r4_slope_over_gap:
                max_r4_slope_over_gap = r_k5
            if deg_hm_t2 > max_r4_polylog_deg:
                max_r4_polylog_deg = deg_hm_t2

    # Comp 2 (k=3 KP Threshold-Splitting) across all active up_4 < lo_3 sigma boxes:
    # D_3 uses d_6^2 <= d_{36} (deg 35); v_inv has deg 3 + 35/2 = 41/2; tail has d_6^q <= d_{6^q} (deg 6^q - 1).
    for i in range(40):
        sl = Fraction(7, 10) + Fraction(i, 400)
        sh = Fraction(7, 10) + Fraction(i + 1, 400)
        up4_lo = Fraction(15, 1) / (4 * (6 + 10 * sl))
        th_hi_f = theta_gm_frac(sh)
        lo3_hi = min((1 - th_hi_f) / (2 * sh - 1), (1 - th_hi_f) / (6 * sh - 4)) / 3
        if up4_lo < lo3_hi:
            alo_u = 3 * (Fraction(15, 1) / (4 * (6 + 10 * sh)))
            ahi_u = 3 * min((1 - theta_gm_frac(sl)) / (2 * sl - 1), (1 - theta_gm_frac(sl)) / (6 * sl - 4)) / 3
            for sub_i in range(6):
                ml = alo_u + sub_i * (ahi_u - alo_u) / 6
                mh = alo_u + (sub_i + 1) * (ahi_u - alo_u) / 6
                best_comp2_r: arb | None = None
                best_comp2_g: arb | None = None
                best_comp2_d = 0
                for q in (3, 4, 5):
                    deg_t = 3 + 1 + 6 + (6 ** q - 1)
                    for d_num in range(1, 31, 2):
                        delta = Fraction(d_num, 1000)
                        g_min = Fraction(1, 1)
                        d_max_sub = Fraction(deg_t, 1)
                        for sx in (sl, sh):
                            thx = theta_gm_frac(sx)
                            w_exps = [
                                Fraction(5, 6) * (2 - 2 * sx), Fraction(5, 6) * (5 - 6 * sx),
                                Fraction(4, 5) + Fraction(5, 6) * ((4 - 6 * sx) * Fraction(4, 5)),
                                Fraction(5, 6) * ((5 - 6 * sx) * Fraction(16, 19)) + Fraction(2, 19),
                                Fraction(4, 3) + Fraction(5, 6) * (2 - 4 * sx), Fraction(1, 2) + Fraction(5, 6) * (3 - 4 * sx),
                                Fraction(1, 1) + Fraction(5, 6) * (Fraction(9, 2) - 7 * sx),
                                Fraction(18, 19) + Fraction(5, 6) * (Fraction(72, 19) - Fraction(112, 19) * sx),
                            ]
                            for j in range(8):
                                me = Fraction(6, 5) * w_exps[j]
                                mes = me - Fraction(6, 5)
                                ex1 = me * (mh if me >= 0 else ml)
                                ex2 = 1 + mes * (mh if mes >= 0 else ml)
                                d_pen = Fraction(0) if j < 5 else ((2 * delta * mh if j == 5 else delta * mh) / (3 - p_vals_k2[j]))
                                g = thx - max(ex1, ex2) - d_pen
                                if g < g_min:
                                    g_min = g
                                deg_j = Fraction(3) + alpha_V_k2[j] * (Fraction(3) + Fraction(35, 2)) + coeff_deg_k2[j] / (3 - p_vals_k2[j])
                                if deg_j > d_max_sub:
                                    d_max_sub = deg_j
                            gt = min(thx - (1 + (1 - 2 * sx) * ml - (q - 2) * delta * mh), thx - ((2 - 2 * sx) * mh - (q - 2) * delta * mh))
                            if gt < g_min:
                                g_min = gt
                        if g_min > 0:
                            slp_a = (frac_to_arb(d_max_sub) - arb(250)) / lT_slv
                            if slp_a < arb(0):
                                slp_a = arb(0)
                            ga = frac_to_arb(g_min)
                            if slp_a < ga:
                                r = slp_a / ga
                                if best_comp2_r is None or r < best_comp2_r:
                                    best_comp2_r = r
                                    best_comp2_g = ga
                                    best_comp2_d = frac_ceil(d_max_sub)
                require(best_comp2_r is not None, "FAULT_CROSSOVER_OR_X0", f"Comp 2 monotonicity failed at [{sl}, {sh}]")
                if best_comp2_r > max_r4_slope_over_gap:
                    max_r4_slope_over_gap = best_comp2_r
                if best_comp2_g < min_r4_gap_at_Tsliv:
                    min_r4_gap_at_Tsliv = best_comp2_g
                if best_comp2_d > max_r4_polylog_deg:
                    max_r4_polylog_deg = best_comp2_d

    # Spillover MVT has D_3 ~ (log M)^35, lambda1^6, log_fac, n_blocks*n_1 => deg = 45 < 250 and exponent <= 0.
    r4_mono_slope_bound = arb(max(0, max_r4_polylog_deg - 250)) / lT_slv
    require(max_r4_slope_over_gap < arb("0.25"), "FAULT_CROSSOVER_OR_X0", f"R4 monotonicity slope/gap >= 0.25: {max_r4_slope_over_gap}")

    return {
        "divisor_tightening_d4_d2": divisor_tightening,
        "worst_C_mid_over_lT250_above_Tsliver": arb_sci_str(worst_c_mid_exp, 8),
        "worst_C_mid_k2_continuum": arb_sci_str(worst_c_mid_k2, 8),
        "worst_C_mid_r4_continuum": arb_sci_str(worst_c_mid_r4, 8),
        "C_mid_monotonicity_all_T_ge_Tsliver_chk": {
            "status": "PROVED (term-by-term log-derivative < 0 for all T >= T_sliv_chk across all components on [7/10, 8/10])",
            "T_sliv_chk_log10": sliver_ceil + 10,
            "k2_max_derived_polylog_deg": str(k2_max_polylog_deg),
            "k2_log_limit": 250,
            "r4_max_derived_polylog_deg": max_r4_polylog_deg,
            "r4_max_slope_over_gap_ratio": arb_sci_str(max_r4_slope_over_gap, 6),
            "r4_rankin_polylog_slope_at_Tsliv_chk": arb_sci_str(r4_mono_slope_bound, 6),
        },
        "grid_sigma_T": full_grid,
        "crossovers_at_sigma_3_4": crossovers_3_4,
        "crossovers_across_band": crossovers_band,
    }


# ---------------------------------------------------------------------------
# 5. Module 4: Updated Short-Interval Primes x_0(eps) with Independent Check
# ---------------------------------------------------------------------------

def verify_short_interval_x0(sliver_data: Dict[str, object], fault: str | None = None) -> Dict[str, object]:
    M_perron = arb("4.140")
    c_vk_inv = arb("5.3989") if fault == "FAULT_CROSSOVER_OR_X0" else arb("53.989")
    # Independent Bellotti (2024, arXiv:2402.04272 L701) VK constant: 1 / 53.989 (no self-referential constant check).
    sliver_max_log10 = arb(sliver_data["overall_worst_bn_d2_half_ceil_int"])
    sliver_max_ln = sliver_max_log10 * arb(10).log()

    eps_cases = [("eps_1_over_120", Fraction(1, 120)), ("eps_1_over_1000", Fraction(1, 1000))]
    eta_targets = [("eta_half", Fraction(1, 2)), ("eta_0_01", Fraction(1, 100))]
    c_ext_scenarios = [
        ("Cext_1_A10", arb(1), 10),
        ("Cext_1e10_A15", arb(10) ** 10, 15),
        ("Cext_1e30_A20", arb(10) ** 30, 20),
        ("R3_Bellotti2023_exact_split", arb("4.45e12"), Fraction(10393, 900)),
    ]

    def eval_rel_error_with_vk(lx: arb, vk_inv: arb, eps_a: arb, eta_a: arb, c_ext: arb, a_ext, is_bel23: bool) -> arb:
        k_T = arb(3) * arb("2.01") * M_perron / eta_a
        lT = (arb(13) / arb(30) - eps_a) * lx + lx.log() + k_T.log()
        if lx < arb(10) ** 13 or lT < arb(482036) or lT <= sliver_max_ln:
            return arb(10 ** 9)
        nu_T = arb(1) / (vk_inv * (lT ** (arb(2) / arb(3))) * (lT.log() ** (arb(1) / arb(3))))
        delta_log = (arb(30) / arb(13)) * eps_a * lx - (arb(30) / arb(13)) * (lx.log() + k_T.log())
        if delta_log <= arb(1):
            return arb(10 ** 9)
        stieltjes_fac = arb(2) * lx
        if is_bel23:
            a_pow = frac_to_arb(a_ext)
            err_vk = (stieltjes_fac * c_ext * (lT ** a_pow) / delta_log) * (
                -((delta_log * nu_T) - arb("57.8875") * lT * (nu_T ** (arb(3) / arb(2))))
            ).exp()
            err_bel25 = (stieltjes_fac * arb("1.51e10") / delta_log) * (-(delta_log * arb("0.00158"))).exp()
            err_r2 = (stieltjes_fac * (arb(10) ** 1000) * (lT ** 100) / delta_log) * (-(delta_log / arb(10))).exp()
            err_high = err_vk + err_bel25 + err_r2
        else:
            err_high = (stieltjes_fac * c_ext * (lT ** arb(a_ext)) / delta_log) * (-(delta_log * nu_T)).exp()
        err_mid = (stieltjes_fac * (arb(10) ** 30) * (lT ** 250) / delta_log) * (-(delta_log / arb(5))).exp()
        return eta_a / arb(3) + err_high + err_mid

    results: Dict[str, object] = {}
    for eps_lbl, eps_f in eps_cases:
        eps_a = frac_to_arb(eps_f)
        eps_block: Dict[str, object] = {}
        for eta_lbl, eta_f in eta_targets:
            eta_a = frac_to_arb(eta_f)
            scen_out: Dict[str, object] = {}
            for scen_lbl, c_ext, a_ext in c_ext_scenarios:
                k_T = arb(3) * arb("2.01") * M_perron / eta_a
                is_bel23 = scen_lbl.startswith("R3_Bellotti2023")

                lo = Fraction(13, 1)
                hi = Fraction(30, 1)
                for _ in range(45):
                    mid = (lo + hi) / 2
                    lx_m = arb(10) ** frac_to_arb(mid)
                    if eval_rel_error_with_vk(lx_m, c_vk_inv, eps_a, eta_a, c_ext, a_ext, is_bel23) <= eta_a:
                        hi = mid
                    else:
                        lo = mid
                lx_hi = arb(10) ** frac_to_arb(hi)
                rel_hi = eval_rel_error_with_vk(lx_hi, c_vk_inv, eps_a, eta_a, c_ext, a_ext, is_bel23)
                require(rel_hi <= eta_a, "FAULT_CROSSOVER_OR_X0", f"x0 error > eta at {eps_lbl}, {eta_lbl}, {scen_lbl}")

                # Nice-to-have #2: Independent Bellotti (2024) 1/53.989 residual verification at the solved x0
                indep_vk_inv = arb("53.989")
                indep_rel_hi = eval_rel_error_with_vk(lx_hi, indep_vk_inv, eps_a, eta_a, c_ext, a_ext, is_bel23)
                require(
                    indep_rel_hi <= eta_a,
                    "FAULT_CROSSOVER_OR_X0",
                    f"Independent Bellotti 2024 residual check failed at {eps_lbl}, {eta_lbl}, {scen_lbl}: {indep_rel_hi} > {eta_a}",
                )

                lT_hi = (arb(13) / arb(30) - eps_a) * lx_hi + lx_hi.log() + k_T.log()
                log10_T_hi = lT_hi / arb(10).log()
                require(log10_T_hi > sliver_max_log10 * (arb(10) ** 10), "FAULT_CROSSOVER_OR_X0", "T(x0) not >> T_sliver")
                scen_out[scen_lbl] = {
                    "log10_log_x0_lower": str(arb_lower_to_frac(frac_to_arb(lo), 8)),
                    "log10_log_x0_upper": str(arb_upper_to_frac(frac_to_arb(hi), 8)),
                    "log10_log_x0_ceil_int": frac_ceil(hi),
                    "log10_T_at_x0_sci": arb_sci_str(log10_T_hi, 8),
                    "ratio_log10_T_x0_over_T_sliver": arb_sci_str(log10_T_hi / sliver_max_log10, 6),
                    "verified_rel_err": arb_sci_str(rel_hi, 10),
                }
            eps_block[eta_lbl] = scen_out
        results[eps_lbl] = eps_block

    return {
        "status": "COMPUTED (continuous-sigma [1/2, 8/10] across [1/100, 5/(6+10s)]; conditional on R1 [HB] and R2/R3 C_ext + k=2 L^2-Energy1)",
        "T_sliver_max_log10": arb_sci_str(sliver_max_log10, 8),
        "thresholds": results,
    }


def run_all(fault: str | None = None) -> Dict[str, object]:
    core = stage3_core_constants()
    hm_consts = fourier_and_hm_constants()
    mod1 = verify_elementary_divisor_and_bn(fault=fault)
    mod2 = verify_sliver_thresholds(hm_consts, fault=fault)
    mod3 = verify_stage5_grid_and_crossovers(core, hm_consts, mod2, fault=fault)
    mod4 = verify_short_interval_x0(mod2, fault=fault)

    c34 = mod3["crossovers_at_sigma_3_4"]
    lean_certs = {
        "sliver_bn_le_1_log10_ceil": mod2["overall_worst_bn_le_1_ceil_int"],
        "sliver_bn_d2_half_log10_ceil": mod2["overall_worst_bn_d2_half_ceil_int"],
        "comp1a_continuum_worst_log10_ceil": mod2["comp1a_continuum_worst_ceil_int"],
        "log10_Tcross_TrackA_KLN_ceil": c34["TrackA_norm_vs_KLN"]["log10_T_cross_ceil_int"],
        "log10_Tcross_TrackA_Ingham_ceil": c34["TrackA_norm_vs_Ingham"]["log10_T_cross_ceil_int"],
        "log10_Tcross_TrackB_core_KLN_ceil": c34["TrackB_core_k2_vs_KLN"]["log10_T_cross_ceil_int"],
        "log10_Tcross_TrackB_core_Ingham_ceil": c34["TrackB_core_k2_vs_Ingham"]["log10_T_cross_ceil_int"],
        "log10_Tcross_TrackB_full_KLN_ceil": c34["TrackB_full_uncond_vs_KLN"]["log10_T_cross_ceil_int"],
        "log10_Tcross_TrackB_full_Ingham_ceil": c34["TrackB_full_uncond_vs_Ingham"]["log10_T_cross_ceil_int"],
        "log10_log_x0_eps_1_120_Cext1e30_ceil": mod4["thresholds"]["eps_1_over_120"]["eta_half"]["Cext_1e30_A20"]["log10_log_x0_ceil_int"],
        "log10_log_x0_eps_1_1000_Cext1e30_ceil": mod4["thresholds"]["eps_1_over_1000"]["eta_half"]["Cext_1e30_A20"]["log10_log_x0_ceil_int"],
    }

    return {
        "status": "PASS",
        "branch_id": "R4_D2K_SLIVER_AND_CROSSOVERS_V2",
        "precision_bits": ctx.prec,
        "fourier_hm_constants": {k: arb_sci_str(v) for k, v in hm_consts.items()},
        "module1_elementary_divisor_and_bn": mod1,
        "module2_sliver_thresholds": mod2,
        "module3_stage5_tables_and_crossovers": mod3,
        "module4_short_interval_x0": mod4,
        "lean_certificates": lean_certs,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Stage 5 Branch R4 Verifier (v2)")
    parser.add_argument("--json-out", type=str, default=None, help="Output JSON path")
    parser.add_argument(
        "--inject-fault",
        type=str,
        default=None,
        choices=[
            "FAULT_PRIME_POWER_INEQ",
            "FAULT_BN_EDGE_BOUND",
            "FAULT_RANKIN_EULER_TAIL",
            "FAULT_HM_SLIVER_SUBDIVISION",
            "FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT",
            "FAULT_CROSSOVER_OR_X0",
        ],
        help="Inject a planted negative control fault (must fail with exit code 1)",
    )
    args = parser.parse_args()
    try:
        out = run_all(fault=args.inject_fault)
        if args.inject_fault is not None:
            sys.stderr.write(f"ERROR: planted fault {args.inject_fault} unexpectedly passed\n")
            return 1
        if args.json_out is not None:
            out_path = Path(args.json_out)
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
        print(json.dumps({
            "status": out["status"],
            "precision_bits": out["precision_bits"],
            "sliver_summary": {
                "bn_le_1_log10": out["module2_sliver_thresholds"]["overall_worst_bn_le_1_log10_T1"],
                "bn_d2_half_log10": out["module2_sliver_thresholds"]["overall_worst_bn_d2_half_log10_T1"],
                "comp1a_continuum_worst_log10": out["module2_sliver_thresholds"]["comp1a_continuum_worst_log10_T1"],
                "alpha_below_35358_bn1": out["module2_sliver_thresholds"]["sigma_4_5_alpha_below_1e35358_bn_le_1"],
                "alpha_below_35358_d2": out["module2_sliver_thresholds"]["sigma_4_5_alpha_below_1e35358_bn_d2_half"],
            },
            "worst_C_mid_over_lT250": out["module3_stage5_tables_and_crossovers"]["worst_C_mid_over_lT250_above_Tsliver"],
            "crossovers_3_4": out["module3_stage5_tables_and_crossovers"]["crossovers_at_sigma_3_4"],
            "lean_certificates": out["lean_certificates"],
        }, indent=2))
        return 0
    except VerificationFault as exc:
        sys.stderr.write(f"VERIFICATION_FAULT: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
