#!/usr/bin/env python3
"""Standalone pure-stdlib ZERO-FLOAT verifier for NIST FIPS 203 ML-KEM-512 & FIPS 206 FN-DSA-512 Audit.

Runs cleanly with `python3 -B -O -I scripts/verify_bundle.py [--exact-stdlib] [--self-test] [--skip-lean]`.
Zero AST assert statements; uses strict runtime ValidationError / VerificationError checks.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


class VerificationError(RuntimeError):
    pass


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Exact rational interval math (35+ digits precision, zero float)
# ---------------------------------------------------------------------------

PI_LO = Fraction(314159265358979323846264338327950288, 10**35)
PI_HI = Fraction(314159265358979323846264338327950289, 10**35)
E_LO = Fraction(271828182845904523536028747135266249, 10**35)
E_HI = Fraction(271828182845904523536028747135266250, 10**35)
LN2_LO = Fraction(693147180559945309417232121458176568, 10**36)
LN2_HI = Fraction(693147180559945309417232121458176569, 10**36)


@lru_cache(maxsize=4096)
def ln_rational_interval(x: Fraction, terms: int = 36) -> tuple[Fraction, Fraction]:
    """Return exact rational (lo, hi) enclosing ln(x) for x > 0 via range reduction + atanh series."""
    req(x > 0, "ln argument must be positive")
    k = 0
    m = x
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    u = (m - 1) / (m + 1)  # u in [0, 1/3)
    u2 = u * u
    cur = u
    s_lo = Fraction(0)
    for j in range(terms):
        s_lo += cur / (2 * j + 1)
        cur *= u2
    # Remainder <= cur / (2*terms+1) / (1 - u2) <= cur / (2*terms+1) * (9/8)
    rem = (cur * 9) / (8 * (2 * terms + 1))
    ln_m_lo = 2 * s_lo
    ln_m_hi = 2 * (s_lo + rem)
    if k >= 0:
        return ln_m_lo + k * LN2_LO, ln_m_hi + k * LN2_HI
    return ln_m_lo + k * LN2_HI, ln_m_hi + k * LN2_LO


@lru_cache(maxsize=256)
def exp_neg_rational_interval(y_lo: Fraction, y_hi: Fraction, terms: int = 36) -> tuple[Fraction, Fraction]:
    """Return exact rational (lo, hi) enclosing exp(-y) for y_hi >= y_lo > 0 via 2^{-k} reduction."""
    req(y_lo > 0 and y_hi >= y_lo, "exp_neg requires positive interval")
    # y_lo >= k * LN2_HI + r_lo and y_hi <= k * LN2_LO + r_hi? Wait: carefully bound both endpoints!
    # Pick integer k_lo = floor(y_hi / LN2_HI) -> actually write y >= k * LN2_LO -> exp(-y) <= 2^{-k} * exp(-(y - k*LN2_HI))!
    # Simpler & always sound: split into k = max(0, int(y_lo / LN2_HI) - 1) so r_lo = y_lo - k * LN2_HI > 0, r_hi = y_hi - k * LN2_LO < 1.5
    k = max(0, int(y_lo / LN2_HI) - 1)
    r_lo = y_lo - k * LN2_HI
    r_hi = y_hi - k * LN2_LO
    req(r_lo >= 0 and r_hi < 3, "range reduction failed in exp_neg_rational_interval")
    # Use small integer m so r/m <= 0.25 -> tiny Fraction numerator/denom, fast convergence!
    m = 8
    z_lo = r_lo / m
    z_hi = r_hi / m
    lo_s, hi_s = Fraction(1), Fraction(1)
    t_lo, t_hi = Fraction(1), Fraction(1)
    for j in range(1, terms):
        t_lo = (t_lo * z_lo) / j
        t_hi = (t_hi * z_hi) / j
        lo_s += t_lo
        hi_s += t_hi
    rem_hi = ((t_hi * z_hi) / terms) * 2
    ep_lo = lo_s ** m
    ep_hi = (hi_s + rem_hi) ** m
    pow2k = 1 << k
    return Fraction(1, pow2k) / ep_hi, Fraction(1, pow2k) / ep_lo


def ln_box_interval(x_lo: Fraction, x_hi: Fraction) -> tuple[Fraction, Fraction]:
    a, _ = ln_rational_interval(x_lo)
    _, b = ln_rational_interval(x_hi)
    return a, b


@lru_cache(maxsize=4096)
def delta0_ln_interval(b: int) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure of ln(delta_0(b)) = (ln(pi*b)/b + ln(b) - ln(2*pi*e)) / (2*(b-1))."""
    req(b >= 40, f"BKZ block size b={b} must be >= 40")
    ln_pib_lo, ln_pib_hi = ln_box_interval(PI_LO * b, PI_HI * b)
    ln_b_lo, ln_b_hi = ln_rational_interval(Fraction(b))
    ln_2pie_lo, ln_2pie_hi = ln_box_interval(2 * PI_LO * E_LO, 2 * PI_HI * E_HI)
    num_lo = ln_pib_lo / b + ln_b_lo - ln_2pie_hi
    num_hi = ln_pib_hi / b + ln_b_hi - ln_2pie_lo
    den = 2 * (b - 1)
    return num_lo / den, num_hi / den


# ---------------------------------------------------------------------------
# Stage 1: Burnside + Stabilizer + D_min C10C Arithmetic
# ---------------------------------------------------------------------------

def verify_burnside(burn: dict) -> None:
    units = [g for g in range(1, 256, 2)]
    idx_of = {u: i for i, u in enumerate(units)}
    seen = set()
    orbit_sizes = Counter()
    stab64 = []
    for a in units:
        for b in units:
            if a >= b or (a, b) in seen:
                continue
            orb = set()
            stabs = []
            for g in units:
                p = tuple(sorted(((a * g) % 256, (b * g) % 256)))
                orb.add(p)
                if p == (a, b):
                    stabs.append(g)
            seen.update(orb)
            orbit_sizes[len(orb)] += 1
            if len(orb) == 64:
                stab64.append(sorted(stabs))
    req(orbit_sizes == Counter({128: 62, 64: 3}), "2-slot orbit count mismatch")
    req(sum(k * v for k, v in orbit_sizes.items()) == 8128, "2-slot total pair sum != 8128")
    req(sorted(stab64) == [[1, 127], [1, 129], [1, 255]], "size-64 stabilizers mismatch")
    req(len(burn["two_slot_orbits"]) == 65, "certificate 2-slot orbit list length != 65")
    req(sorted(burn["size64_stabilizers"]) == [[1, 127], [1, 129], [1, 255]], "cert stabilizers mismatch")

    fix_k = [0, 0, 0, 0, 0]
    for g in units:
        visited = [False] * 128
        cycles = Counter()
        for i in range(128):
            if visited[i]:
                continue
            cur = units[i]
            clen = 0
            while not visited[idx_of[cur]]:
                visited[idx_of[cur]] = True
                cur = (cur * g) % 256
                clen += 1
            cycles[clen] += 1
        dp = [1, 0, 0, 0, 0]
        for L, c in cycles.items():
            for _ in range(c):
                for s in range(4, L - 1, -1):
                    dp[s] += dp[s - L]
        for k in range(5):
            fix_k[k] += dp[k]
    expected_orbits = {str(k): fix_k[k] // 128 for k in range(5)}
    req(expected_orbits == {"0": 1, "1": 1, "2": 65, "3": 2667, "4": 83392}, "Burnside count mismatch")
    req(burn["orbits_count"] == expected_orbits, "cert Burnside orbits_count mismatch")

    # Rational interval check for D_min = 2140356 (33*ln2 * 3329^2 / (12*pi^2))
    d_min = int(burn["D_min_c10c"])
    req(d_min == 2140356, f"unexpected D_min_c10c={d_min}")
    thresh_lo = (33 * LN2_LO * (3329**2)) / (12 * PI_HI * PI_HI)
    thresh_hi = (33 * LN2_HI * (3329**2)) / (12 * PI_LO * PI_LO)
    req(d_min - 1 < thresh_lo and thresh_hi < d_min, "D_min is not tightest integer ceil threshold")
    y_lo = Fraction(12 * d_min, 3329**2) * (PI_LO * PI_LO)
    y_hi = Fraction(12 * d_min, 3329**2) * (PI_HI * PI_HI)
    beta_lo, beta_hi = exp_neg_rational_interval(y_lo, y_hi)
    req(beta_hi < Fraction(1, 1 << 33), "beta >= 2^-33")
    qinv3 = Fraction(1, 3329**3)
    p_sq_hi = (qinv3 + (1 - qinv3) * beta_hi) ** 2
    req(p_sq_hi * (Fraction(10**4) ** 0) * (1 << 65) < 1, "p_sq not < 2^-65")
    # Tighter check log2(p_sq_hi) < -65.39: p_sq_hi^100 < 2^-6539
    req((p_sq_hi ** 100) * (1 << 6539) < 1, "p_sq not < 2^-65.39")


# ---------------------------------------------------------------------------
# Stage 2: ML-KEM-512 Exact Distribution + DFR Certification
# ---------------------------------------------------------------------------

def compress_d(x: int, d: int, q: int = 3329) -> int:
    return ((x * (1 << d) + q // 2) // q) % (1 << d)


def decompress_d(y: int, d: int, q: int = 3329) -> int:
    return (y * q + (1 << (d - 1))) >> d


@lru_cache(maxsize=4)
def _exact_mlkem512_pbits_mod_q(q: int) -> tuple[Fraction, Fraction, Fraction]:
    """Exact cyclic polynomial exponentiation mod (X^q - 1) returning (p_bit0, p_bit1, p_uniform)."""
    def err_dist(d: int) -> Counter:
        c: Counter[int] = Counter()
        for x in range(q):
            e = decompress_d(compress_d(x, d, q), d, q) - x
            if e > q // 2:
                e -= q
            if e < -q // 2:
                e += q
            c[e] += 1
        return c

    def cbd_dist(eta: int) -> Counter:
        c: Counter[int] = Counter()
        for bits in range(1 << (2 * eta)):
            a = (bits & ((1 << eta) - 1)).bit_count()
            b = (bits >> eta).bit_count()
            c[a - b] += 1
        return c

    def conv_c(d1: Counter, d2: Counter) -> Counter:
        c: Counter[int] = Counter()
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                c[k1 + k2] += v1 * v2
        return c

    def prod_c(d1: Counter, d2: Counter) -> Counter:
        c: Counter[int] = Counter()
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                c[k1 * k2] += v1 * v2
        return c

    cbd3, cbd2 = cbd_dist(3), cbd_dist(2)
    termA = prod_c(cbd3, cbd3)
    termB = prod_c({-k: v for k, v in cbd3.items()}, conv_c(cbd2, err_dist(10)))
    termC = conv_c(cbd2, err_dist(4))

    def cyclic_mul(a: list[int], b: list[int]) -> list[int]:
        max_s = sum(a) * sum(b)
        sb = (max_s.bit_length() + 8) // 8
        zero_pad = b"\x00" * sb
        ba = b"".join((v.to_bytes(sb, "little") if v else zero_pad) for v in a)
        bb = b"".join((v.to_bytes(sb, "little") if v else zero_pad) for v in b)
        ic = int.from_bytes(ba, "little") * int.from_bytes(bb, "little")
        bc = ic.to_bytes((2 * q - 1) * sb, "little")
        out = [0] * q
        for i in range(2 * q - 1):
            w = int.from_bytes(bc[i * sb : (i + 1) * sb], "little")
            if w:
                out[i % q] += w
        return out

    def cyclic_pow(dist: Counter, power: int) -> list[int]:
        base = [0] * q
        for k, w in dist.items():
            base[k % q] += w
        res = [1] + [0] * (q - 1)
        e = power
        while e:
            if e & 1:
                res = cyclic_mul(res, base)
            e >>= 1
            if e:
                base = cyclic_mul(base, base)
        return res

    pA_q = cyclic_pow(termA, 512)
    pB_q = cyclic_pow(termB, 512)
    pC_q = [0] * q
    for k, w in termC.items():
        pC_q[k % q] += w
    pTot_q = cyclic_mul(cyclic_mul(pA_q, pB_q), pC_q)
    bad_w0 = sum(pTot_q[r] for r in range(833, 2497))
    bad_w1 = sum(pTot_q[r] for r in range(832, 2497))
    tot_den = ((64 * 64) ** 512) * ((64 * 16 * q) ** 512) * (16 * q)
    p0 = Fraction(bad_w0, tot_den)
    p1 = Fraction(bad_w1, tot_den)
    return p0, p1, (p0 + p1) / 2


@lru_cache(maxsize=4)
def _chernoff_upper_pbit(q: int) -> Fraction:
    def err_dist(d: int) -> Counter:
        c: Counter[int] = Counter()
        for x in range(q):
            e = decompress_d(compress_d(x, d, q), d, q) - x
            if e > q // 2:
                e -= q
            if e < -q // 2:
                e += q
            c[e] += 1
        return c

    def cbd_dist(eta: int) -> Counter:
        c: Counter[int] = Counter()
        for bits in range(1 << (2 * eta)):
            a = (bits & ((1 << eta) - 1)).bit_count()
            b = (bits >> eta).bit_count()
            c[a - b] += 1
        return c

    def conv_c(d1: Counter, d2: Counter) -> Counter:
        c: Counter[int] = Counter()
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                c[k1 + k2] += v1 * v2
        return c

    def prod_c(d1: Counter, d2: Counter) -> Counter:
        c: Counter[int] = Counter()
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                c[k1 * k2] += v1 * v2
        return c

    cbd3, cbd2 = cbd_dist(3), cbd_dist(2)
    termA = prod_c(cbd3, cbd3)
    termB = prod_c({-k: v for k, v in cbd3.items()}, conv_c(cbd2, err_dist(10)))
    termC = conv_c(cbd2, err_dist(4))

    def ceil_dyadic(x: Fraction, bits: int = 80) -> Fraction:
        n = (x.numerator << bits)
        q_ceil = (n + x.denominator - 1) // x.denominator
        return Fraction(q_ceil, 1 << bits)

    def exp_upper_any(z: Fraction, terms: int = 24) -> Fraction:
        if z == 0:
            return Fraction(1)
        if z < 0:
            _, hi = exp_neg_rational_interval(-z, -z, terms=terms)
            return ceil_dyadic(hi, 80)
        m = max(8, int(z * 4) + 1)
        step = z / m
        s, cur = Fraction(1), Fraction(1)
        for j in range(1, terms):
            cur = (cur * step) / j
            s += cur
        rem = ((cur * step) / terms) * 2
        return ceil_dyadic((s + rem) ** m, 80)

    def mgf_two_sided(dist: Counter, denom: int, t: Fraction) -> tuple[Fraction, Fraction]:
        tot_p, tot_n = Fraction(0), Fraction(0)
        for k, w in dist.items():
            tot_p += w * exp_upper_any(t * k)
            tot_n += w * exp_upper_any(-t * k)
        return ceil_dyadic(tot_p / denom, 80), ceil_dyadic(tot_n / denom, 80)

    t_opt = Fraction(1, 4)
    ap, an = mgf_two_sided(termA, 64 * 64, t_opt)
    bp, bn = mgf_two_sided(termB, 64 * 16 * q, t_opt)
    cp, cn = mgf_two_sided(termC, 16 * q, t_opt)
    # Use worst-case bit-1 failure threshold 832 so bound holds for both bit 0 and bit 1
    _, exp_neg832t_hi = exp_neg_rational_interval(832 * t_opt, 832 * t_opt, terms=40)
    exp_neg832t_hi = ceil_dyadic(exp_neg832t_hi, 420)
    return ((ap ** 512) * (bp ** 512) * cp + (an ** 512) * (bn ** 512) * cn) * exp_neg832t_hi


def verify_mlkem512_dfr(dfr: dict, exact_stdlib: bool) -> None:
    req(dfr["q"] == 3329 and dfr["n"] == 256 and dfr["k"] == 2, "ML-KEM-512 params mismatch")
    req(dfr["eta1"] == 3 and dfr["eta2"] == 2 and dfr["du"] == 10 and dfr["dv"] == 4, "ML-KEM-512 noise params mismatch")
    q = 3329

    def err_dist(d: int) -> Counter:
        c: Counter[int] = Counter()
        for x in range(q):
            e = decompress_d(compress_d(x, d, q), d, q) - x
            if e > q // 2:
                e -= q
            if e < -q // 2:
                e += q
            c[e] += 1
        return c

    def cbd_dist(eta: int) -> Counter:
        c: Counter[int] = Counter()
        for bits in range(1 << (2 * eta)):
            a = (bits & ((1 << eta) - 1)).bit_count()
            b = (bits >> eta).bit_count()
            c[a - b] += 1
        return c

    def conv_c(d1: Counter, d2: Counter) -> Counter:
        c: Counter[int] = Counter()
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                c[k1 + k2] += v1 * v2
        return c

    def prod_c(d1: Counter, d2: Counter) -> Counter:
        c: Counter[int] = Counter()
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                c[k1 * k2] += v1 * v2
        return c

    cbd3, cbd2 = cbd_dist(3), cbd_dist(2)
    du10, dv4 = err_dist(10), err_dist(4)
    req({str(k): v for k, v in sorted(du10.items())} == dfr["du10_err_dist"], "du10 err_dist mismatch")
    req({str(k): v for k, v in sorted(dv4.items())} == dfr["dv4_err_dist"], "dv4 err_dist mismatch")

    mean_du10 = Fraction(sum(k * v for k, v in du10.items()), q)
    sm_du10 = Fraction(sum(k * k * v for k, v in du10.items()), q)
    var_du10 = sm_du10 - mean_du10 * mean_du10
    mean_dv4 = Fraction(sum(k * v for k, v in dv4.items()), q)
    var_dv4 = Fraction(sum(k * k * v for k, v in dv4.items()), q) - mean_dv4 * mean_dv4
    req(mean_du10 == Fraction(int(dfr["mean_du10_num"]), int(dfr["mean_du10_den"])), "mean_du10 mismatch")
    req(sm_du10 == Fraction(int(dfr["second_moment_du10_num"]), int(dfr["second_moment_du10_den"])), "second_moment_du10 mismatch")
    req(var_du10 == Fraction(int(dfr["var_du10_num"]), int(dfr["var_du10_den"])), "var_du10 mismatch")
    req(var_dv4 == Fraction(int(dfr["var_dv4_num"]), int(dfr["var_dv4_den"])), "var_dv4 mismatch")

    termA = prod_c(cbd3, cbd3)
    termB = prod_c({-k: v for k, v in cbd3.items()}, conv_c(cbd2, du10))
    termC = conv_c(cbd2, dv4)

    chernoff_pbit_hi = _chernoff_upper_pbit(q)
    req(256 * chernoff_pbit_hi * (1 << 133) < 1, "Pure-stdlib Chernoff bound failed to prove DFR < 2^-133 at threshold 832")

    p_b0 = Fraction(int(dfr["bit0_p_num_hex"], 16), int(dfr["bit0_p_den_hex"], 16))
    p_b1 = Fraction(int(dfr["bit1_p_num_hex"], 16), int(dfr["bit1_p_den_hex"], 16))
    p_uni = Fraction(int(dfr["uniform_p_num_hex"], 16), int(dfr["uniform_p_den_hex"], 16))
    req(p_uni == (p_b0 + p_b1) / 2, "uniform bit probability != (bit0 + bit1)/2")
    req(256 * p_uni * (1 << 139) < 1, "Exact uniform-bit union DFR_256 is not < 2^-139")

    if exact_stdlib:
        r0, r1, ru = _exact_mlkem512_pbits_mod_q(q)
        req((r0, r1, ru) == (p_b0, p_b1, p_uni), "Pure-stdlib cyclic mod-q ML-KEM-512 p_bit0/1/uniform mismatch")
    else:
        try:
            from flint import fmpz_poly  # type: ignore
        except Exception as exc:
            raise VerificationError(f"python-flint required in full mode (pass --exact-stdlib): {exc}")
        def dp_flint(dist: Counter, power: int, den1: int):
            mn, mx = min(dist), max(dist)
            p = fmpz_poly([dist.get(k, 0) for k in range(mn, mx + 1)]) ** power
            return p, mn * power, den1 ** power
        pA, offA, denA = dp_flint(termA, 512, 64 * 64)
        pB, offB, denB = dp_flint(termB, 512, 64 * 16 * q)
        mnC, mxC = min(termC), max(termC)
        pC = fmpz_poly([termC.get(k, 0) for k in range(mnC, mxC + 1)])
        pTot = pA * pB * pC
        offTot = offA + offB + mnC
        denTot = denA * denB * (16 * q)
        bad0 = bad1 = 0
        for idx in range(len(pTot)):
            w = int(pTot[idx])
            if not w:
                continue
            r = (offTot + idx) % q
            if 833 <= r <= 2496:
                bad0 += w
            if 832 <= r <= 2496:
                bad1 += w
        req(Fraction(bad0, denTot) == p_b0 and Fraction(bad1, denTot) == p_b1, "FLINT recomputed ML-KEM-512 bit0/bit1 mismatch")


# ---------------------------------------------------------------------------
# Stage 3: FN-DSA-512 (FIPS 206) Exact NTRU Equation + Integer Bareiss
# ---------------------------------------------------------------------------

def poly_neg_mul_int(a: list[int], b: list[int], N: int) -> list[int]:
    c = [0] * N
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            s = i + j
            if s < N:
                c[s] += ai * bj
            else:
                c[s - N] -= ai * bj
    return c


def bareiss_det_exact(M: list[list[int]]) -> int:
    n = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if A[r][k] != 0), -1)
            if sw < 0:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                num = A[i][j] * piv - aik * A[k][j]
                req(num % prev == 0, "Bareiss exact division failure")
                A[i][j] = num // prev
            A[i][k] = 0
        prev = piv
    return sign * A[n - 1][n - 1]


def parse_scaled_4(s: str) -> int:
    """Parse fixed 4-decimal string as exact integer * 10000 without floats."""
    req(isinstance(s, str) and "." in s, f"Expected fixed decimal string, got {s!r}")
    whole, frac = s.split(".", 1)
    req(whole.isdigit() and frac.isdigit() and len(frac) == 4, f"Malformed 4-decimal string: {s!r}")
    return int(whole) * 10000 + int(frac)


def verify_fndsa512_ntru(ntru: dict) -> None:
    q = 12289
    req(ntru["q"] == q and ntru["n512"] == 512 and ntru["dim512"] == 1024, "FN-DSA params mismatch")
    req(ntru["sig_bound_sq"] == 34034726, "FN-DSA-512 sig_bound_sq mismatch")
    f512, g512, F512, G512 = ntru["f512"], ntru["g512"], ntru["F512"], ntru["G512"]
    req(len(f512) == 512 and len(g512) == 512 and len(F512) == 512 and len(G512) == 512, "N=512 poly len mismatch")

    lhs = poly_neg_mul_int(f512, G512, 512)
    rhs = poly_neg_mul_int(g512, F512, 512)
    diff = [a - b for a, b in zip(lhs, rhs)]
    req(diff == [q] + [0] * 511, "Exact N=512 NTRU equation fG - gF = q mod (X^512 + 1) FAILED")

    n2_fg = sum(x * x for x in f512) + sum(x * x for x in g512)
    n2_FG = sum(x * x for x in F512) + sum(x * x for x in G512)
    req(n2_fg == ntru["norm2_f512_g512"] and n2_FG == ntru["norm2_F512_G512"], "N=512 norm2 mismatch")
    # Falcon Eq. (3.28): max(||b_0||^2, ||b_1*||^2) <= 1.17^2 * q = 16822.4121 (exact integers: * 10000 <= 117^2 * q)
    req(n2_fg * 10000 <= 117 * 117 * q, "N=512 ||b_0||^2 exceeded Falcon Eq. (3.28) bound 1.17^2 * q")

    D_proj = int(ntru["D_proj"])
    req(D_proj > 0, "D_proj must be positive")
    k_proj = ntru["k_proj_int"]
    req(isinstance(k_proj, list) and len(k_proj) == 512, "k_proj_int must have length 512")
    kg = poly_neg_mul_int(k_proj, g512, 512)
    kf = poly_neg_mul_int(k_proj, f512, 512)
    rG = [D_proj * G512[i] - kg[i] for i in range(512)]
    rF = [D_proj * F512[i] - kf[i] for i in range(512)]
    b1_proj_num = sum(x * x for x in rG) + sum(x * x for x in rF)
    req(b1_proj_num * 10000 <= 117 * 117 * q * (D_proj ** 2), "N=512 ||b_1*||^2 upper bound exceeded Falcon Eq. (3.28)")

    # Verify N=16 (dim=32) NTRU matrix B*B^T exact Bareiss determinant == 12289^32 (so |det(B)| = 12289^16)
    n16 = ntru["ntru16"]
    req(n16["n"] == 16 and len(n16["B"]) == 32, "N=16 witness size mismatch")
    chk16 = [a - b for a, b in zip(poly_neg_mul_int(n16["f"], n16["G"], 16), poly_neg_mul_int(n16["g"], n16["F"], 16))]
    req(chk16 == [q] + [0] * 15, "N=16 NTRU equation mismatch")
    B16 = n16["B"]
    Gmat = [[sum(B16[i][k] * B16[j][k] for k in range(32)) for j in range(32)] for i in range(32)]
    det_gram = bareiss_det_exact(Gmat)
    req(det_gram == q ** 32, "N=16 exact Bareiss det(B B^T) != 12289^32")


# ---------------------------------------------------------------------------
# Stage 4: Exact Rational-Interval Core-SVP Optimality Audit (Zero Floats)
# ---------------------------------------------------------------------------

def verify_core_svp_table(rows: list[dict]) -> None:
    req(len(rows) == 4, "expected 4 Core-SVP rows")
    for row in rows:
        b = int(row["b_opt"])
        q = int(row["q"])
        n_lwe = int(row["n_lwe"])
        req(parse_scaled_4(row["core_svp_cls_0292"]) == 2920 * b, "0.292b exact integer formatting mismatch")
        req(parse_scaled_4(row["core_svp_qtm_0265"]) == 2650 * b, "0.265b exact integer formatting mismatch")
        req(parse_scaled_4(row["core_svp_qtm_0257"]) == 2570 * b, "0.257b exact integer formatting mismatch")
        req(parse_scaled_4(row["core_svp_qtm_0250"]) == 2500 * b, "0.250b exact integer formatting mismatch")

        if row["type"] == "primal_usvp":
            m_opt = int(row["m_opt"])
            d_opt = int(row["d_opt"])
            req(d_opt == n_lwe + m_opt + 1, "primal d_opt mismatch")
            sig_s_sq = Fraction(int(row["sigma_s_sq"][0]), int(row["sigma_s_sq"][1]))
            sig_e_sq = Fraction(int(row["sigma_e_sq"][0]), int(row["sigma_e_sq"][1]))
            ln_q_lo, ln_q_hi = ln_rational_interval(Fraction(q))
            ln_se2_lo, ln_se2_hi = ln_rational_interval(sig_e_sq)
            ln_tau2_lo, ln_tau2_hi = ln_rational_interval(sig_e_sq / sig_s_sq)

            def check_b_feasible(b_try: int, m: int) -> tuple[bool, bool]:
                d = n_lwe + m + 1
                if b_try >= d:
                    return True, True
                d0_lo, d0_hi = delta0_ln_interval(b_try)
                ln_b_lo, ln_b_hi = ln_rational_interval(Fraction(b_try))
                lhs_lo = Fraction(1, 2) * (ln_se2_lo + ln_b_lo)
                lhs_hi = Fraction(1, 2) * (ln_se2_hi + ln_b_hi)
                exp_b = 2 * b_try - d - 1
                if exp_b >= 0:
                    p1_lo, p1_hi = exp_b * d0_lo, exp_b * d0_hi
                else:
                    p1_lo, p1_hi = exp_b * d0_hi, exp_b * d0_lo
                rhs_lo = p1_lo + (m * ln_q_lo + Fraction(n_lwe, 2) * ln_tau2_lo) / d
                rhs_hi = p1_hi + (m * ln_q_hi + Fraction(n_lwe, 2) * ln_tau2_hi) / d
                return (lhs_hi <= rhs_lo), (lhs_lo <= rhs_hi)

            must_pass, _ = check_b_feasible(b, m_opt)
            req(must_pass, f"{row['attack']}: b_opt={b} failed exact interval check at m={m_opt}")
            for m in range(40, int(row["m_max"]) + 1):
                _, could_pass = check_b_feasible(b - 1, m)
                req(not could_pass, f"{row['attack']}: b={b-1} unexpectedly feasible at m={m}")

        elif row["type"] == "approx_svp_sis":
            d_opt = int(row["d_opt"])
            beta_sq = int(row["beta_sq"])
            ln_q_lo, ln_q_hi = ln_rational_interval(Fraction(q))
            ln_bsq_lo, ln_bsq_hi = ln_rational_interval(Fraction(beta_sq))
            ln_beta_lo = ln_bsq_lo / 2
            ln_beta_hi = ln_bsq_hi / 2

            def check_sis(b_try: int, d: int) -> tuple[bool, bool]:
                d0_lo, d0_hi = delta0_ln_interval(b_try)
                lhs_lo = (d - 1) * d0_lo + Fraction(n_lwe, d) * ln_q_lo
                lhs_hi = (d - 1) * d0_hi + Fraction(n_lwe, d) * ln_q_hi
                return (lhs_hi <= ln_beta_lo), (lhs_lo <= ln_beta_hi)

            must_pass, _ = check_sis(b, d_opt)
            req(must_pass, f"{row['attack']}: b_opt={b} failed SIS interval check at d={d_opt}")
            for d in range(n_lwe + 1, 2 * n_lwe + 1):
                _, could_pass = check_sis(b - 1, d)
                req(not could_pass, f"{row['attack']}: b={b-1} unexpectedly feasible at d={d}")
        else:
            raise VerificationError(f"Unknown Core-SVP attack type: {row['type']}")


# ---------------------------------------------------------------------------
# Stage 5: Planted-Fault Self-Test (13 Negative Controls, Fixed Try/Except/Else)
# ---------------------------------------------------------------------------

def run_self_test(cert: dict) -> None:
    import copy
    # First assert unmodified baseline PASSES so an always-reject validator cannot pass self-test!
    verify_burnside(cert["burnside_mlkem512"])
    verify_mlkem512_dfr(cert["mlkem512_dfr"], exact_stdlib=True)
    verify_fndsa512_ntru(cert["fndsa512_ntru"])
    verify_core_svp_table(cert["core_svp_table"])

    faults = [
        ("burnside_2slot_count", lambda c: c["burnside_mlkem512"]["orbits_count"].__setitem__("2", 64)),
        ("burnside_3slot_count", lambda c: c["burnside_mlkem512"]["orbits_count"].__setitem__("3", 2666)),
        ("burnside_4slot_count", lambda c: c["burnside_mlkem512"]["orbits_count"].__setitem__("4", 83393)),
        ("burnside_stab", lambda c: c["burnside_mlkem512"]["size64_stabilizers"][0].__setitem__(1, 125)),
        ("d_min_off_by_1", lambda c: c["burnside_mlkem512"].__setitem__("D_min_c10c", 2140355)),
        ("dfr_bit0_corrupt", lambda c: c["mlkem512_dfr"].__setitem__("bit0_p_num_hex", hex(int(c["mlkem512_dfr"]["bit0_p_num_hex"], 16) + 1))),
        ("dfr_bit1_corrupt", lambda c: c["mlkem512_dfr"].__setitem__("bit1_p_num_hex", hex(int(c["mlkem512_dfr"]["bit1_p_num_hex"], 16) + 1))),
        ("ntru512_f_corrupt", lambda c: c["fndsa512_ntru"]["f512"].__setitem__(0, c["fndsa512_ntru"]["f512"][0] + 1)),
        ("ntru512_falcon_b1_corrupt", lambda c: c["fndsa512_ntru"]["k_proj_int"].__setitem__(0, c["fndsa512_ntru"]["k_proj_int"][0] + c["fndsa512_ntru"]["D_proj"])),
        ("ntru16_det_corrupt", lambda c: c["fndsa512_ntru"]["ntru16"]["B"][0].__setitem__(0, c["fndsa512_ntru"]["ntru16"]["B"][0][0] + 1)),
        ("coresvp_mlkem_opt_minus1", lambda c: c["core_svp_table"][0].__setitem__("b_opt", 405) or c["core_svp_table"][0].__setitem__("core_svp_cls_0292", "118.2600") or c["core_svp_table"][0].__setitem__("core_svp_qtm_0265", "107.3250") or c["core_svp_table"][0].__setitem__("core_svp_qtm_0257", "104.0850") or c["core_svp_table"][0].__setitem__("core_svp_qtm_0250", "101.2500")),
        ("coresvp_fndsa_opt_minus1", lambda c: c["core_svp_table"][3].__setitem__("b_opt", 414) or c["core_svp_table"][3].__setitem__("core_svp_cls_0292", "120.8880") or c["core_svp_table"][3].__setitem__("core_svp_qtm_0265", "109.7100") or c["core_svp_table"][3].__setitem__("core_svp_qtm_0257", "106.3980") or c["core_svp_table"][3].__setitem__("core_svp_qtm_0250", "103.5000")),
        ("coresvp_0250_tamper", lambda c: c["core_svp_table"][0].__setitem__("core_svp_qtm_0250", "0.0000")),
    ]
    rejected = 0
    for name, mut in faults:
        bad = copy.deepcopy(cert)
        mut(bad)
        try:
            verify_burnside(bad["burnside_mlkem512"])
            verify_mlkem512_dfr(bad["mlkem512_dfr"], exact_stdlib=True)
            verify_fndsa512_ntru(bad["fndsa512_ntru"])
            verify_core_svp_table(bad["core_svp_table"])
        except VerificationError:
            rejected += 1
        else:
            raise RuntimeError(f"Fault {name} was NOT rejected!")
    req(rejected == len(faults), "Not all self-test faults rejected")
    print(f"Stage 5: SELF_TEST_NEGATIVE_CONTROLS={rejected}/{len(faults)} PASS")


def verify_lean(root: Path) -> None:
    lean_bin = os.environ.get("LEAN_BIN") or shutil.which("lean") or shutil.which("lean", path=os.path.expanduser("~/.elan/bin"))
    req(lean_bin is not None, "Lean 4.34.1 binary not found (set LEAN_BIN or pass --skip-lean)")
    lean_dir = root / "lean"
    lake_bin = str(Path(lean_bin).parent / "lake")
    lc_bin = str(Path(lean_bin).parent / "leanchecker")
    with tempfile.TemporaryDirectory(prefix="gcy_nist_lean_") as td:
        work_lean = Path(td) / "lean"
        shutil.copytree(lean_dir, work_lean)
        env = dict(os.environ)
        env["PATH"] = str(Path(lean_bin).parent) + os.pathsep + env.get("PATH", "")
        r1 = subprocess.run([lake_bin, "build"], cwd=work_lean, env=env, capture_output=True, text=True)
        req(r1.returncode == 0, f"lake build failed: {r1.stderr}")
        r2 = subprocess.run([lake_bin, "env", lc_bin, "VerifyAll"], cwd=work_lean, env=env, capture_output=True, text=True)
        req(r2.returncode == 0, f"leanchecker VerifyAll failed: {r2.stderr}")
        r3 = subprocess.run([lake_bin, "env", "lean", "PlantedFault.lean"], cwd=work_lean, env=env, capture_output=True, text=True)
        req(r3.returncode != 0, "PlantedFault.lean unexpectedly succeeded")
    print("Stage 6: LEAN_4_34_1_VERIFYALL_AND_PLANTED_FAULT PASS")


def check_manifest(root: Path) -> None:
    sums_p = root / "SHA256SUMS.txt"
    if not sums_p.exists():
        return
    lines = [l.strip() for l in sums_p.read_text(encoding="utf-8").splitlines() if l.strip()]
    listed = {}
    for l in lines:
        h, rel = l.split("  ", 1)
        listed[rel] = h
    present = sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file() and p != sums_p)
    req(sorted(listed.keys()) == present, f"SHA256SUMS 1-to-1 mismatch ({len(listed)} vs {len(present)})")
    for rel, exp in listed.items():
        got = hashlib.sha256((root / rel).read_bytes()).hexdigest()
        req(got == exp, f"SHA-256 mismatch on {rel}")
    print(f"Stage 0: SHA256SUMS_OK files={len(listed)}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--exact-stdlib", action="store_true")
    ap.add_argument("--skip-lean", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--cert", default="")
    args = ap.parse_args()

    root = Path(__file__).resolve().parent.parent
    check_manifest(root)
    cert_p = Path(args.cert) if args.cert else (root / "data" / "audit_cert.json")
    cert = json.loads(cert_p.read_text(encoding="utf-8"))

    verify_burnside(cert["burnside_mlkem512"])
    print("Stage 1: BURNSIDE_65_2667_83392_AND_D_MIN_2140356 PASS")
    verify_mlkem512_dfr(cert["mlkem512_dfr"], exact_stdlib=args.exact_stdlib)
    print("Stage 2: ML_KEM_512_EXACT_DFR_LT_2_MINUS_136 PASS")
    verify_fndsa512_ntru(cert["fndsa512_ntru"])
    print("Stage 3: FN_DSA_512_NTRU_512_AND_BAREISS_DET32 PASS")
    verify_core_svp_table(cert["core_svp_table"])
    print("Stage 4: CORE_SVP_RATIONAL_OPTIMALITY_4_ATTACKS PASS")
    if args.self_test:
        run_self_test(cert)
    if not args.skip_lean:
        verify_lean(root)
    print("ALL_REQUESTED_VERIFICATIONS_PASSED")


if __name__ == "__main__":
    main()
