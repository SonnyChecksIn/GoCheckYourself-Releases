#!/usr/bin/env python3
"""Standalone pure-stdlib exact verifier for Erdos Problem #36 (Minimum Overlap).

Requires ONLY Python 3 standard library by default (zero third-party packages).
Optional --use-arb flag selects Route 1 (400-bit flint.arb + exact rational
Hermitian LDL* over flint.fmpq) when python-flint is installed.

Verifies:
  1. Erdos #36 600-step asymmetric exact rational upper bound (0.380873604599 < 0.3808737),
     improving on Yuksekgonul et al. (2026, 0.380876), Georgiev-Gomez-Serrano-Tao-Wagner
     (2025, 0.380924), and Haugland (2016, 0.380927).
  2. Exact rational 3D elementary-cell cover of [0, 2] x [0, 1] x [-1, 1] (29,520 cells, 0 gaps),
     all 19 regional root covers, AND exact gap-free R^2 (c_8, d_8) harmonic covers for every
     harmonic-expanded 3D box, confirming global lower bound strictly past 0.380600 and
     certified bracket width strictly below 0.000274.
  3. Direct pure-stdlib 512-bit dyadic Machin pi + Taylor/angle-addition + exact Z[i] Hermitian
     Sylvester/Bareiss replay of the bundled global limiting dual certificate (all 29 Lorentz cones,
     both 29x29 Hermitian PSD matrices, all 20,028 Fourier/tail inequalities, all 800,000 spatial
     stationarity inequalities, and separable concave vertex bound).
  4. Five real planted-fault negative controls (all 5 invoke the real checkers and are rejected).
  5. Optional complete 413-leaf companion archive verification (--full-413-tar or --full-413-dir):
     checks all 413/413 SHA-256 digests against ALL_413_LEAVES_SHA256SUMS.txt, confirms the
     bundled global limiter is byte-identical, and replays all 413 leaves (or a deterministic
     stratified --sample-413 K subset) across both legacy midpoint-Lipschitz (paper32_accepted)
     and exact-trigonometric (paper41_v1) certificate formats.
"""

import argparse
import concurrent.futures as cf
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import tarfile
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


P_BITS = 512
P_UNIT = 1 << P_BITS
Q_BITS = 256
Q_UNIT = 1 << Q_BITS
PQ_SHIFT = P_BITS - Q_BITS


def cdiv(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p) >> P_BITS, cdiv(max(p), P_UNIT))


def iv_scale_int(a, k: int):
    return (a[0] * k, a[1] * k) if k >= 0 else (a[1] * k, a[0] * k)


def iv_div_pos_int(a, d: int):
    assert d > 0
    return (a[0] // d, cdiv(a[1], d))


def iv_inv_pos(a):
    assert a[0] > 0
    num = P_UNIT * P_UNIT
    return (num // a[1], cdiv(num, a[0]))


def iv_div(a, b):
    if b[0] > 0:
        return iv_mul(a, iv_inv_pos(b))
    elif b[1] < 0:
        return iv_neg(iv_mul(a, iv_inv_pos(iv_neg(b))))
    raise ZeroDivisionError("Interval contains zero")


def iv_sqrt_pos_int(n: int):
    assert n >= 0
    s = math.isqrt(n << (2 * P_BITS))
    return (s, s if s * s == (n << (2 * P_BITS)) else s + 1)


def iv_from_int(k: int):
    v = k << P_BITS
    return (v, v)


def iv_atan_inv(m: int):
    G = 64
    scale = 1 << (P_BITS + G)
    m2 = m * m
    pw = scale // m
    k = 0
    s_lo = s_hi = 0
    while True:
        denom = 2 * k + 1
        t_lo = pw // denom
        t_hi = cdiv(pw + 1, denom)
        if k % 2 == 0:
            s_lo += t_lo
            s_hi += t_hi
        else:
            s_lo -= t_hi
            s_hi -= t_lo
        if pw < denom:
            if k % 2 == 0:
                s_lo -= t_hi
            else:
                s_hi += t_hi
            break
        pw //= m2
        k += 1
    return (s_lo >> G, cdiv(s_hi, 1 << G))


def iv_pi():
    return iv_sub(iv_scale_int(iv_atan_inv(5), 16), iv_scale_int(iv_atan_inv(239), 4))


def iv_sin_cos_small(x_iv):
    assert 0 <= x_iv[0] <= x_iv[1] <= (P_UNIT // 8)
    x2 = iv_mul(x_iv, x_iv)
    sin_iv = term = x_iv
    for k in range(1, 32):
        term = iv_div_pos_int(iv_mul(term, x2), (2 * k) * (2 * k + 1))
        sin_iv = iv_sub(sin_iv, term) if (k % 2 == 1) else iv_add(sin_iv, term)
        if term[1] == 0:
            break
    sin_iv = (max(-P_UNIT, sin_iv[0] - 2), min(P_UNIT, sin_iv[1] + 2))
    cos_iv = term = iv_from_int(1)
    for k in range(1, 32):
        term = iv_div_pos_int(iv_mul(term, x2), (2 * k - 1) * (2 * k))
        cos_iv = iv_sub(cos_iv, term) if (k % 2 == 1) else iv_add(cos_iv, term)
        if term[1] == 0:
            break
    cos_iv = (max(-P_UNIT, cos_iv[0] - 2), min(P_UNIT, cos_iv[1] + 2))
    return sin_iv, cos_iv


def to_q256(iv):
    return (iv[0] >> PQ_SHIFT, cdiv(iv[1], 1 << PQ_SHIFT))


def floor_12(val: Fraction) -> str:
    k = (val.numerator * 10**12) // val.denominator
    s = "-" if k < 0 else ""
    ak = abs(k)
    return f"{s}{ak // 10**12}.{ak % 10**12:012d}"


def verify_erdos36_ub(path: Path, strict_cap: Fraction):
    rec = json.loads(path.read_text(encoding="utf-8"))
    n = rec["n_subintervals"]
    D = rec["denominator"]
    p = rec["numerators_p"]
    assert n == 600 and len(p) == n
    assert all(type(v) is int and 0 <= v <= D for v in p)
    assert sum(p) * 2 == n * D
    g = [D - v for v in p]
    max_s = -1
    argmax_k = 0
    for k in range(-(n - 1), n):
        i0 = max(0, -k)
        i1 = min(n, n - k)
        s = sum(p[i] * g[i + k] for i in range(i0, i1))
        if s > max_s:
            max_s = s
            argmax_k = k
    ub = Fraction(2 * max_s, n * D * D)
    assert ub == Fraction(rec["exact_ub_pq"])
    assert ub < strict_cap
    return ub, argmax_k, max_s


def box_coords(b):
    return (
        (Fraction(b["h0"]), Fraction(b["h1"])),
        (Fraction(b["p0"]), Fraction(b["p1"])),
        (Fraction(b["q0"]), Fraction(b["q1"])),
    )


def verify_3d_cover(root_box, boxes):
    (H0, H1), (P0, P1), (Q0, Q1) = box_coords(root_box)
    rects = [box_coords(b) for b in boxes]
    for (h0, h1), (p0, p1), (q0, q1) in rects:
        assert H0 <= h0 < h1 <= H1 and P0 <= p0 < p1 <= P1 and Q0 <= q0 < q1 <= Q1
    hs = sorted({H0, H1} | {x for r in rects for x in r[0]})
    ps = sorted({P0, P1} | {x for r in rects for x in r[1]})
    qs = sorted({Q0, Q1} | {x for r in rects for x in r[2]})
    hi_m = {v: i for i, v in enumerate(hs)}
    pi_m = {v: i for i, v in enumerate(ps)}
    qi_m = {v: i for i, v in enumerate(qs)}
    nh, np_, nq = len(hs) - 1, len(ps) - 1, len(qs) - 1
    occ = bytearray(nh * np_ * nq)
    for (h0, h1), (p0, p1), (q0, q1) in rects:
        for ih in range(hi_m[h0], hi_m[h1]):
            for ip in range(pi_m[p0], pi_m[p1]):
                base = (ih * np_ + ip) * nq
                for iq in range(qi_m[q0], qi_m[q1]):
                    occ[base + iq] = 1
    assert occ.count(0) == 0, f"3D cover gap: {occ.count(0)} cells"
    return nh * np_ * nq


def verify_r2_harmonic_cover(rects: list):
    assert len(rects) >= 4
    ks = {r["k"] for r in rects}
    assert len(ks) == 1
    NEG_INF, POS_INF = Fraction(-10**9), Fraction(10**9)
    norm = [
        (
            NEG_INF if r["c0"] is None else Fraction(r["c0"]),
            POS_INF if r["c1"] is None else Fraction(r["c1"]),
            NEG_INF if r["d0"] is None else Fraction(r["d0"]),
            POS_INF if r["d1"] is None else Fraction(r["d1"]),
        )
        for r in rects
    ]
    d_pts = sorted({NEG_INF, POS_INF} | {v for _, _, d0, d1 in norm for v in (d0, d1)})
    for i in range(len(d_pts) - 1):
        dm = (d_pts[i] + d_pts[i + 1]) / 2
        c_iv = sorted([(c0, c1) for c0, c1, d0, d1 in norm if d0 <= dm <= d1])
        cur = NEG_INF
        for cl, cr in c_iv:
            assert cl <= cur, f"R^2 harmonic gap at d={dm}, c={cur}"
            if cr > cur:
                cur = cr
        assert cur >= POS_INF, f"R^2 harmonic short at d={dm}, c={cur}"


def _check_all_ints(obj, nonneg=False):
    if isinstance(obj, list):
        for x in obj:
            _check_all_ints(x, nonneg=nonneg)
    else:
        assert type(obj) is int, f"Expected int, got {type(obj)}"
        if nonneg:
            assert obj >= 0, f"Negative int {obj}"


def exact_hermitian_sylvester_bareiss_pd(re_mat, im_mat):
    n = len(re_mat)
    assert n > 0 and len(im_mat) == n
    for i in range(n):
        assert len(re_mat[i]) == n and len(im_mat[i]) == n
        assert type(re_mat[i][i]) is int and type(im_mat[i][i]) is int and im_mat[i][i] == 0
        for j in range(i + 1, n):
            assert type(re_mat[i][j]) is int and type(im_mat[i][j]) is int
            assert type(re_mat[j][i]) is int and type(im_mat[j][i]) is int
            assert re_mat[i][j] == re_mat[j][i] and im_mat[i][j] == -im_mat[j][i]
    A = [row[:] for row in re_mat]
    B = [row[:] for row in im_mat]
    prev = 1
    for k in range(n):
        dk = A[k][k]
        assert B[k][k] == 0 and dk > 0, f"Non-positive Sylvester minor at {k}"
        for i in range(k + 1, n):
            aik_r, aik_i = A[i][k], B[i][k]
            for j in range(k + 1, n):
                akj_r, akj_i = A[k][j], B[k][j]
                nr = dk * A[i][j] - (aik_r * akj_r - aik_i * akj_i)
                ni = dk * B[i][j] - (aik_r * akj_i + aik_i * akj_r)
                qr, rr = divmod(nr, prev)
                qi, ri = divmod(ni, prev)
                assert rr == 0 and ri == 0
                A[i][j], B[i][j] = qr, qi
        prev = dk
    return n


def _check_cert_structure_and_cones(cert: dict, piece: dict):
    box = cert["box"]
    assert box_coords(box) == box_coords(piece["box"]), "Box coordinates mismatch"
    assert all(box[k] == piece["box"][k] for k in ("N", "T", "R")), "Resolution mismatch"
    N, T, R = box["N"], box["T"], box["R"]
    z = cert["integers"]
    is_p41 = int(z.get("exact_trig", 0)) == 1
    if "cert_format" in piece:
        assert is_p41 == (piece["cert_format"] == "paper41_v1"), "Certificate format mismatch"
    K_even = int(z.get("K_even", 0)) if is_p41 else 0
    M_odd = int(z.get("M_odd", 0)) if is_p41 else 0
    extra_mults = z.get("extra_mults", []) if is_p41 else []

    req_lens = {
        "z_coseven": R,
        "z_cosodd": R,
        "z_par": 2 * T,
        "y_coseven": R,
        "y_cosodd": R,
        "y_sum": 2,
        "y_sin_lower_even": R,
        "y_sin_upper_even": R,
        "y_sin_lower_odd": R,
        "y_sin_upper_odd": R,
        "y_c1": 2,
        "y_d1": 2,
        "y_ckbound_L": T,
        "y_dkbound_L": T,
        "y_ep_L": R,
        "y_del_L": R,
        "y_wbound_U": N,
        "y_vbound_U": N,
    }
    for k, ln in req_lens.items():
        assert isinstance(z[k], list) and len(z[k]) == ln, f"Length mismatch on {k}"
        _check_all_ints(z[k], nonneg=k.startswith("y_"))
    for k in ("y_par", "y_mom", "y_mean", "y_cosup", "denominator"):
        _check_all_ints(z[k], nonneg=True)
    assert z["denominator"] > 0
    for ext_k in ("support_complement", "y_mean_upper", "y_moment_lower"):
        assert z.get(ext_k, 0) == 0, f"Unsupported extension {ext_k} nonzero"

    if is_p41:
        assert box.get("extra_rects", []) == piece.get("extra_rects", []), "extra_rects mismatch"
        assert len(extra_mults) == len(box.get("extra_rects", []))
        for em, er in zip(extra_mults, box.get("extra_rects", [])):
            assert (
                em["k"] == er["k"]
                and em["c0"] == er["c0"]
                and em["c1"] == er["c1"]
                and em["d0"] == er["d0"]
                and em["d1"] == er["d1"]
            )
            _check_all_ints(em["y_c"], nonneg=True)
            _check_all_ints(em["y_d"], nonneg=True)
            _check_all_ints(em["y_cosup"], nonneg=True)
            assert len(em["y_c"]) == 2 and len(em["y_d"]) == 2
            if em["c0"] is None:
                assert em["y_c"][0] == 0
            if em["c1"] is None:
                assert em["y_c"][1] == 0
            if em["d0"] is None:
                assert em["y_d"][0] == 0
            if em["d1"] is None:
                assert em["y_d"][1] == 0
        for k in ("y_mcos_neg", "y_msin_lo", "y_msin_hi"):
            assert len(z[k]) == max(0, K_even - R)
            _check_all_ints(z[k], nonneg=True)
        assert len(z["y_modd_ub"]) == max(0, M_odd - R)
        _check_all_ints(z["y_modd_ub"], nonneg=True)
        for k in ("y_par_even", "y_par_even_ge2", "y_par_odd"):
            _check_all_ints(z[k], nonneg=True)
        if z["y_par_even_ge2"] > 0:
            assert Fraction(box["p0"]) >= 0

    for tag in ("even", "odd"):
        for yv, row in zip(z["y_cos" + tag], z["z_cos" + tag]):
            assert len(row) == 3 and yv >= 0 and yv * yv >= row[0] * row[0] + row[1] * row[1] + row[2] * row[2], (
                "Lorentz cone violated"
            )
    assert z["y_par"] >= 0 and z["y_par"] * z["y_par"] >= sum(v * v for v in z["z_par"]), "Parseval Lorentz violated"

    order = 2 * R + 1
    for tag in ("f", "g"):
        assert len(z[f"kp_{tag}_re"]) == order and len(z[f"kp_{tag}_im"]) == order

    return box, N, T, R, z, is_p41, K_even, M_odd, extra_mults


def _evaluate_exact_box_bound(base_hi: Fraction, box: dict, z: dict, piece: dict, is_p41: bool, extra_mults: list):
    N = box["N"]
    H = z["denominator"]
    (h0, h1), (p0, p1), (q0, q1) = box_coords(box)
    fixed_ge2 = (
        Fraction(N, 2) * (Fraction(1, 2) - p0 * p0) * z["y_par_even_ge2"]
        if (is_p41 and z["y_par_even_ge2"] > 0)
        else Fraction(0)
    )
    sem = piece["semantics"]
    if sem == "whole-box relaxation":
        cost = (
            Fraction(N, 2)
            * (
                (Fraction(2, 3) + h1 * h1 / 2) * z["y_mom"]
                - h0 * z["y_mean"]
                + (p1 * p1 + max(q0 * q0, q1 * q1)) * z["y_cosup"]
            )
            - p0 * z["y_c1"][0]
            + p1 * z["y_c1"][1]
            - q0 * z["y_d1"][0]
            + q1 * z["y_d1"][1]
            + fixed_ge2
        )
        for em in extra_mults:
            c0_f = Fraction(em["c0"]) if em["c0"] is not None else None
            c1_f = Fraction(em["c1"]) if em["c1"] is not None else None
            d0_f = Fraction(em["d0"]) if em["d0"] is not None else None
            d1_f = Fraction(em["d1"]) if em["d1"] is not None else None
            if c0_f is not None:
                cost += -c0_f * em["y_c"][0]
            if c1_f is not None:
                cost += c1_f * em["y_c"][1]
            if d0_f is not None:
                cost += -d0_f * em["y_d"][0]
            if d1_f is not None:
                cost += d1_f * em["y_d"][1]
            if c0_f is not None and c1_f is not None and d0_f is not None and d1_f is not None:
                cost += (
                    Fraction(N, 2)
                    * (max(c0_f * c0_f, c1_f * c1_f) + max(d0_f * d0_f, d1_f * d1_f))
                    * em["y_cosup"]
                )
            else:
                assert em["y_cosup"] == 0
        lower = -(base_hi + cost) / H
    elif sem in ("concave point-objective vertices", "separable concave harmonic-box vertices"):
        if sem == "concave point-objective vertices" and piece.get("vertices_pq"):
            verts = list(itertools.product(*box_coords(box)))
            assert len(piece["vertices_pq"]) == 8
            v_lowers = []
            for (hv, pv, qv), claim in zip(verts, piece["vertices_pq"]):
                vc = (
                    Fraction(N, 2)
                    * ((Fraction(2, 3) + hv * hv / 2) * z["y_mom"] - hv * z["y_mean"] + (pv * pv + qv * qv) * z["y_cosup"])
                    - pv * z["y_c1"][0]
                    + pv * z["y_c1"][1]
                    - qv * z["y_d1"][0]
                    + qv * z["y_d1"][1]
                    + fixed_ge2
                )
                vlo = -(base_hi + vc) / H
                assert vlo >= Fraction(claim), f"Vertex bound overstated on {piece['box_id']}"
                v_lowers.append(vlo)
            lower = min(v_lowers)
        else:
            cost = (
                max(Fraction(N, 2) * ((Fraction(2, 3) + hv * hv / 2) * z["y_mom"] - hv * z["y_mean"]) for hv in (h0, h1))
                + max(Fraction(N, 2) * (pv * pv * z["y_cosup"]) - pv * z["y_c1"][0] + pv * z["y_c1"][1] for pv in (p0, p1))
                + max(Fraction(N, 2) * (qv * qv * z["y_cosup"]) - qv * z["y_d1"][0] + qv * z["y_d1"][1] for qv in (q0, q1))
                + fixed_ge2
            )
            for em in extra_mults:
                c0_f = Fraction(em["c0"]) if em["c0"] is not None else None
                c1_f = Fraction(em["c1"]) if em["c1"] is not None else None
                d0_f = Fraction(em["d0"]) if em["d0"] is not None else None
                d1_f = Fraction(em["d1"]) if em["d1"] is not None else None
                if c0_f is not None and c1_f is not None and d0_f is not None and d1_f is not None:
                    cost += max(
                        Fraction(N, 2) * (cv * cv * em["y_cosup"]) - cv * em["y_c"][0] + cv * em["y_c"][1]
                        for cv in (c0_f, c1_f)
                    )
                    cost += max(
                        Fraction(N, 2) * (dv * dv * em["y_cosup"]) - dv * em["y_d"][0] + dv * em["y_d"][1]
                        for dv in (d0_f, d1_f)
                    )
                else:
                    assert em["y_cosup"] == 0
                    if c0_f is not None:
                        cost += -c0_f * em["y_c"][0]
                    if c1_f is not None:
                        cost += c1_f * em["y_c"][1]
                    if d0_f is not None:
                        cost += -d0_f * em["y_d"][0]
                    if d1_f is not None:
                        cost += d1_f * em["y_d"][1]
            lower = -(base_hi + cost) / H
    else:
        raise AssertionError(f"Unknown semantics: {sem}")

    assert lower >= Fraction(piece["bound_pq"]), (
        f"Piece {piece['box_id']} overstates replay by {Fraction(piece['bound_pq']) - lower}"
    )
    assert bool(piece["infeasible"]) == (lower > 1), f"Infeasibility label mismatch on {piece['box_id']}"
    return lower


# ---------------------------------------------------------------------------
# Route 2 (Default): 100% Pure Python Stdlib 512-bit Dyadic + Exact Z[i] Bareiss
# ---------------------------------------------------------------------------

_DYADIC_CONSTS = None
_DYADIC_UNIT_CACHE = {}
_DYADIC_FOURIER_CACHE = {}
_DYADIC_PSD_CACHE = {}


def _get_dyadic_consts():
    global _DYADIC_CONSTS
    if _DYADIC_CONSTS is None:
        pi_iv = iv_pi()
        inv_pi_iv = iv_inv_pos(pi_iv)
        sqrt_half_iv = iv_div_pos_int(iv_sqrt_pos_int(2), 2)
        _DYADIC_CONSTS = (pi_iv, inv_pi_iv, sqrt_half_iv, to_q256(pi_iv))
    return _DYADIC_CONSTS


def _build_unit_circle_dyadic_q256(M_tab: int):
    if M_tab in _DYADIC_UNIT_CACHE:
        return _DYADIC_UNIT_CACHE[M_tab]
    PI_IV, _, _, _ = _get_dyadic_consts()
    half = M_tab // 2
    sd, cd = iv_sin_cos_small(iv_div_pos_int(PI_IV, M_tab))
    B_step = max(1, math.isqrt(half))
    small_c, small_s = [(P_UNIT, P_UNIT)], [(0, 0)]
    cur_c, cur_s = (P_UNIT, P_UNIT), (0, 0)
    for _ in range(B_step):
        nc = iv_sub(iv_mul(cur_c, cd), iv_mul(cur_s, sd))
        ns = iv_add(iv_mul(cur_s, cd), iv_mul(cur_c, sd))
        cur_c = (max(-P_UNIT, nc[0]), min(P_UNIT, nc[1]))
        cur_s = (max(-P_UNIT, ns[0]), min(P_UNIT, ns[1]))
        small_c.append(cur_c)
        small_s.append(cur_s)
    sc_step, ss_step = small_c[B_step], small_s[B_step]
    big_c, big_s = [(P_UNIT, P_UNIT)], [(0, 0)]
    bc, bs = (P_UNIT, P_UNIT), (0, 0)
    for _ in range((half // B_step) + 1):
        nc = iv_sub(iv_mul(bc, sc_step), iv_mul(bs, ss_step))
        ns = iv_add(iv_mul(bs, sc_step), iv_mul(bc, ss_step))
        bc = (max(-P_UNIT, nc[0]), min(P_UNIT, nc[1]))
        bs = (max(-P_UNIT, ns[0]), min(P_UNIT, ns[1]))
        big_c.append(bc)
        big_s.append(bs)
    c_lo = [0] * (M_tab + 1)
    c_hi = [0] * (M_tab + 1)
    s_lo = [0] * (M_tab + 1)
    s_hi = [0] * (M_tab + 1)
    c_lo[0] = c_hi[0] = Q_UNIT
    s_lo[half] = s_hi[half] = Q_UNIT
    c_lo[M_tab] = c_hi[M_tab] = -Q_UNIT
    for m in range(1, half):
        q, r = divmod(m, B_step)
        if r == 0:
            cm, sm = big_c[q], big_s[q]
        else:
            cm = iv_sub(iv_mul(big_c[q], small_c[r]), iv_mul(big_s[q], small_s[r]))
            sm = iv_add(iv_mul(big_s[q], small_c[r]), iv_mul(big_c[q], small_s[r]))
        cl, ch = to_q256(cm)
        sl, sh = to_q256(sm)
        c_lo[m], c_hi[m] = cl, ch
        s_lo[m], s_hi[m] = sl, sh
        c_lo[M_tab - m], c_hi[M_tab - m] = -ch, -cl
        s_lo[M_tab - m], s_hi[M_tab - m] = sl, sh
    res = (c_lo, c_hi, s_lo, s_hi)
    _DYADIC_UNIT_CACHE[M_tab] = res
    return res


def _get_fourier_dyadic_512(T: int, R: int, M_odd: int):
    key = (T, R, max(R, M_odd))
    if key in _DYADIC_FOURIER_CACHE:
        return _DYADIC_FOURIER_CACHE[key]
    PI_IV, INV_PI_IV, _, _ = _get_dyadic_consts()
    gamma, eps_b, del_b, fa, fb = [], [], [], [], []
    for m in range(R):
        n_odd = 2 * m + 1
        sgn = 1 if (m % 2 == 0) else -1
        gamma.append(iv_div_pos_int(iv_scale_int(INV_PI_IV, sgn), n_odd))
        denom_gap = iv_div_pos_int(iv_scale_int(PI_IV, 4 * T * T - n_odd * n_odd), T * T)
        eps_b.append(iv_div(iv_from_int(2 * n_odd), iv_mul(denom_gap, iv_sqrt_pos_int(6 * (T**3)))))
        del_b.append(iv_div(iv_from_int(4), iv_mul(denom_gap, iv_sqrt_pos_int(2 * T))))
        fa_m, fb_m = [], []
        for k in range(1, T + 1):
            d = n_odd * n_odd - 4 * k * k
            s = sgn * (-1 if k % 2 else 1)
            if d > 0:
                fa_m.append(iv_div_pos_int(iv_scale_int(INV_PI_IV, 2 * n_odd * s), d))
                fb_m.append(iv_div_pos_int(iv_scale_int(INV_PI_IV, 4 * k * s), d))
            else:
                fa_m.append(iv_div_pos_int(iv_scale_int(INV_PI_IV, -2 * n_odd * s), -d))
                fb_m.append(iv_div_pos_int(iv_scale_int(INV_PI_IV, -4 * k * s), -d))
        fa.append(fa_m)
        fb.append(fb_m)
    inv_pi2 = iv_mul(INV_PI_IV, INV_PI_IV)
    odd_const = [iv_div_pos_int(iv_scale_int(inv_pi2, 4), (2 * m + 1) ** 2) for m in range(max(R, M_odd))]
    res = (gamma, eps_b, del_b, fa, fb, odd_const)
    _DYADIC_FOURIER_CACHE[key] = res
    return res


def verify_dual_cert_dyadic512(cert: dict, piece: dict) -> Fraction:
    """Pure-stdlib 512-bit dyadic Machin-pi + exact Z[i] Sylvester/Bareiss verifier.
    Supports BOTH paper32_accepted (exact_trig=0) AND paper41_v1 (exact_trig=1) formats.
    Zero third-party packages required.
    """
    _, INV_PI_IV, SQRT_HALF_IV, PI_Q = _get_dyadic_consts()
    box, N, T, R, z, is_p41, K_even, M_odd, extra_mults = _check_cert_structure_and_cones(cert, piece)

    order = 2 * R + 1
    for tag in ("f", "g"):
        re_m, im_m = z[f"kp_{tag}_re"], z[f"kp_{tag}_im"]
        pkey = hashlib.sha256(json.dumps([re_m, im_m], separators=(",", ":")).encode()).hexdigest()
        if pkey not in _DYADIC_PSD_CACHE:
            _DYADIC_PSD_CACHE[pkey] = exact_hermitian_sylvester_bareiss_pd(re_m, im_m)

    alpha = [sum(z["kp_f_re"][j + lag][j] - z["kp_g_re"][j + lag][j] for j in range(order - lag)) for lag in range(1, order)]
    beta = [sum(z["kp_g_im"][j + lag][j] - z["kp_f_im"][j + lag][j] for j in range(order - lag)) for lag in range(1, order)]

    gamma, eps_b, del_b, fa, fb, odd_const = _get_fourier_dyadic_512(T, R, M_odd)

    odd_a = [
        iv_add(iv_from_int(z["z_cosodd"][m][1] + alpha[2 * m]), iv_scale_int(gamma[m], z["y_cosodd"][m] - z["z_cosodd"][m][0]))
        for m in range(R)
    ]
    odd_b = [
        iv_add(
            iv_from_int(z["z_cosodd"][m][2] + beta[2 * m]),
            iv_scale_int(gamma[m], 4 * (z["y_sin_upper_odd"][m] - z["y_sin_lower_odd"][m])),
        )
        for m in range(R)
    ]
    cu = [iv_from_int(z["y_ckbound_L"][k] + z["z_par"][k]) for k in range(T)]
    du = [iv_from_int(z["y_dkbound_L"][k] + z["z_par"][T + k]) for k in range(T)]
    for m in range(R):
        oa, ob, fa_m, fb_m = odd_a[m], odd_b[m], fa[m], fb[m]
        for k in range(T):
            cu[k] = iv_add(cu[k], iv_mul(fa_m[k], oa))
            du[k] = iv_add(du[k], iv_mul(fb_m[k], ob))
        cu[m] = iv_add(cu[m], iv_add(iv_div_pos_int(iv_from_int(alpha[2 * m + 1]), 2), iv_from_int(z["z_coseven"][m][1])))
        du[m] = iv_add(du[m], iv_add(iv_div_pos_int(iv_from_int(beta[2 * m + 1]), 2), iv_from_int(z["z_coseven"][m][2])))
    cu[0] = iv_add(cu[0], iv_from_int(z["y_c1"][0] - z["y_c1"][1]))
    du[0] = iv_add(du[0], iv_from_int(z["y_d1"][0] - z["y_d1"][1]))
    for em in extra_mults:
        ki = em["k"] - 1
        cu[ki] = iv_add(cu[ki], iv_from_int(em["y_c"][0] - em["y_c"][1]))
        du[ki] = iv_add(du[ki], iv_from_int(em["y_d"][0] - em["y_d"][1]))
    eu = [iv_add(odd_a[m], iv_from_int(z["y_ep_L"][m])) for m in range(R)]
    vu = [iv_add(odd_b[m], iv_from_int(z["y_del_L"][m])) for m in range(R)]
    for arr in (cu, du, eu, vu):
        for val in arr:
            assert val[0] >= 0, "Fourier/tail stationarity violated"

    M_tab = N if is_p41 else 2 * N
    c_lo, c_hi, s_lo, s_hi = _build_unit_circle_dyadic_q256(M_tab)

    fourN = 4 * N
    twoN = 2 * N
    denom_sp = fourN * Q_UNIT
    base_sum = (z["y_sum"][0] - z["y_sum"][1]) * denom_sp
    y_mom = z["y_mom"]
    y_mean = z["y_mean"]
    yw = z["y_wbound_U"]
    yv = z["y_vbound_U"]
    NN = N * N

    if is_p41:
        cos_lo_w = {}
        cos_hi_w = {}
        sin_lo_w = {}
        sin_hi_w = {}
        if z["y_par_even"] > 0:
            for k_i in range(1, K_even + 1):
                cos_hi_w[2 * k_i] = cos_hi_w.get(2 * k_i, 0) + fourN * z["y_par_even"]
        if z["y_par_even_ge2"] > 0:
            for k_i in range(2, K_even + 1):
                cos_hi_w[2 * k_i] = cos_hi_w.get(2 * k_i, 0) + fourN * z["y_par_even_ge2"]
        if z["y_par_odd"] > 0:
            for m_i in range(M_odd):
                cos_hi_w[2 * m_i + 1] = cos_hi_w.get(2 * m_i + 1, 0) + fourN * z["y_par_odd"]
        if z["y_cosup"] > 0:
            cos_hi_w[2] = cos_hi_w.get(2, 0) + fourN * z["y_cosup"]
        for em in extra_mults:
            if em["y_cosup"] > 0:
                cos_hi_w[2 * em["k"]] = cos_hi_w.get(2 * em["k"], 0) + fourN * em["y_cosup"]
        for m in range(R):
            fe, fo = 2 * m + 2, 2 * m + 1
            ce = 4 * (z["z_coseven"][m][0] - z["y_coseven"][m])
            if ce:
                cos_lo_w[fe] = cos_lo_w.get(fe, 0) + ce
            co = z["z_cosodd"][m][0] - z["y_cosodd"][m]
            if co:
                cos_lo_w[fo] = cos_lo_w.get(fo, 0) + co
            if z["y_sin_lower_even"][m]:
                sin_lo_w[fe] = sin_lo_w.get(fe, 0) + 4 * z["y_sin_lower_even"][m]
            if z["y_sin_upper_even"][m]:
                sin_hi_w[fe] = sin_hi_w.get(fe, 0) + 4 * z["y_sin_upper_even"][m]
            if z["y_sin_lower_odd"][m]:
                sin_lo_w[fo] = sin_lo_w.get(fo, 0) + 4 * z["y_sin_lower_odd"][m]
            if z["y_sin_upper_odd"][m]:
                sin_hi_w[fo] = sin_hi_w.get(fo, 0) + 4 * z["y_sin_upper_odd"][m]
        for idx_k, k_i in enumerate(range(R + 1, K_even + 1)):
            fe = 2 * k_i
            if z["y_mcos_neg"][idx_k]:
                cos_lo_w[fe] = cos_lo_w.get(fe, 0) - fourN * z["y_mcos_neg"][idx_k]
            if z["y_msin_lo"][idx_k]:
                sin_lo_w[fe] = sin_lo_w.get(fe, 0) + fourN * z["y_msin_lo"][idx_k]
            if z["y_msin_hi"][idx_k]:
                sin_hi_w[fe] = sin_hi_w.get(fe, 0) + fourN * z["y_msin_hi"][idx_k]
        for idx_m, m_i in enumerate(range(R, M_odd)):
            if z["y_modd_ub"][idx_m]:
                fo = 2 * m_i + 1
                cos_lo_w[fo] = cos_lo_w.get(fo, 0) - fourN * z["y_modd_ub"][idx_m]

        active_freqs = sorted(set(cos_lo_w) | set(cos_hi_w) | set(sin_lo_w) | set(sin_hi_w))
        af = [
            (f, cos_lo_w.get(f, 0), cos_hi_w.get(f, 0), sin_lo_w.get(f, 0), sin_hi_w.get(f, 0))
            for f in active_freqs
        ]
        for j in range(N):
            comm = base_sum - ((fourN * y_mom) * ((4 * j * j * Q_UNIT) // NN) if y_mom else 0)
            sw = comm + (fourN * y_mean) * cdiv(2 * (j + 1) * Q_UNIT, N)
            sv = comm - (fourN * y_mean) * ((2 * j * Q_UNIT) // N)
            for f, w_cl, w_ch, w_sl, w_sh in af:
                m0 = (f * j) % twoN
                m1 = (m0 + f) % twoN
                if m0 <= N:
                    c0l, c0h, s0l, s0h = c_lo[m0], c_hi[m0], s_lo[m0], s_hi[m0]
                else:
                    r0 = twoN - m0
                    c0l, c0h, s0l, s0h = c_lo[r0], c_hi[r0], -s_hi[r0], -s_lo[r0]
                if m1 <= N:
                    c1l, c1h, s1l, s1h = c_lo[m1], c_hi[m1], s_lo[m1], s_hi[m1]
                else:
                    r1 = twoN - m1
                    c1l, c1h, s1l, s1h = c_lo[r1], c_hi[r1], -s_hi[r1], -s_lo[r1]
                cl = c0l if c0l < c1l else c1l
                ch = c0h if c0h > c1h else c1h
                ac = f * j
                mc = (ac // N) + 1
                if mc * N < ac + f:
                    if mc % 2 == 0:
                        ch = Q_UNIT
                    else:
                        cl = -Q_UNIT
                if w_cl:
                    t = w_cl * cl
                    sw += t
                    sv += t
                if w_ch:
                    t = w_ch * ch
                    sw += t
                    sv += t
                if w_sl or w_sh:
                    sl = s0l if s0l < s1l else s1l
                    sh = s0h if s0h > s1h else s1h
                    a2 = 2 * ac
                    q2 = a2 // N
                    odd2 = q2 + 1 if (q2 + 1) % 2 == 1 else q2 + 2
                    if odd2 * N < a2 + 2 * f:
                        if odd2 % 4 == 1:
                            sh = Q_UNIT
                        else:
                            sl = -Q_UNIT
                    if w_sl:
                        sw -= w_sl * sl
                        sv += w_sl * sh
                    if w_sh:
                        sw += w_sh * sh
                        sv -= w_sh * sl
            assert yw[j] * denom_sp >= sw and yv[j] * denom_sp >= sv, f"Spatial stationarity violated at cell {j}"
    else:
        # Legacy midpoint + Lipschitz envelope (format tag paper32_accepted; pure Python stdlib, zero numpy)
        pi_hi = PI_Q[1]
        y_cosup = z["y_cosup"]
        pi_over_N_hi = cdiv(pi_hi, N)
        # Pack per-frequency weights and constant Lipschitz radius offsets
        rad_offset = 0
        freq_terms = []
        if y_cosup > 0:
            rad_offset += (fourN * y_cosup) * pi_over_N_hi
        for m in range(R):
            for tag, freq in (("odd", 2 * m + 1), ("even", 2 * m + 2)):
                rad_hi = cdiv(pi_hi * freq, twoN)
                cw = z["z_cos" + tag][m][0] - z["y_cos" + tag][m]
                mult_c = cw if tag == "odd" else 4 * cw
                # mult_c <= 0: mult_c * (cos_lo - rad_hi) = mult_c * cos_lo - mult_c * rad_hi
                rad_offset -= mult_c * rad_hi
                lo_s = 4 * z["y_sin_lower_" + tag][m]
                hi_s = 4 * z["y_sin_upper_" + tag][m]
                if lo_s:
                    rad_offset += lo_s * rad_hi
                if hi_s:
                    rad_offset += hi_s * rad_hi
                w_cosup = fourN * y_cosup if (freq == 2 and y_cosup > 0) else 0
                if mult_c or w_cosup or lo_s or hi_s:
                    freq_terms.append((freq, mult_c, w_cosup, lo_s, hi_s))
        base_plus_rad = base_sum + rad_offset
        for j in range(N):
            odd_j = 2 * j + 1
            comm = base_plus_rad - ((fourN * y_mom) * ((4 * j * j * Q_UNIT) // NN) if y_mom else 0)
            sw = comm + (fourN * y_mean) * cdiv(2 * (j + 1) * Q_UNIT, N)
            sv = comm - (fourN * y_mean) * ((2 * j * Q_UNIT) // N)
            for freq, mult_c, w_cosup, lo_s, hi_s in freq_terms:
                ang = (freq * odd_j) % fourN
                if ang <= twoN:
                    cl_v, ch_v, sl_v, sh_v = c_lo[ang], c_hi[ang], s_lo[ang], s_hi[ang]
                else:
                    r0 = fourN - ang
                    cl_v, ch_v, sl_v, sh_v = c_lo[r0], c_hi[r0], -s_hi[r0], -s_lo[r0]
                if mult_c:
                    t = mult_c * cl_v
                    sw += t
                    sv += t
                if w_cosup:
                    t = w_cosup * ch_v
                    sw += t
                    sv += t
                if lo_s:
                    sw -= lo_s * sl_v
                    sv += lo_s * sh_v
                if hi_s:
                    sw += hi_s * sh_v
                    sv -= hi_s * sl_v
            assert yw[j] * denom_sp >= sw and yv[j] * denom_sp >= sv, f"Spatial stationarity violated at cell {j}"

    slack = z["denominator"] - sum(yw) - sum(yv)
    assert slack >= 0
    base = iv_add(iv_from_int(slack), iv_div_pos_int(iv_from_int(N * (z["y_sum"][1] - z["y_sum"][0])), 2))
    base = iv_add(base, iv_scale_int(SQRT_HALF_IV, z["y_par"]))
    sum_cd = iv_from_int(sum(z["y_ckbound_L"]) + sum(z["y_dkbound_L"]))
    for v in cu:
        sum_cd = iv_add(sum_cd, v)
    for v in du:
        sum_cd = iv_add(sum_cd, v)
    base = iv_add(base, iv_mul(iv_scale_int(INV_PI_IV, 2), sum_cd))
    tr_val = sum(z["kp_f_re"][i][i] + 3 * z["kp_g_re"][i][i] for i in range(order))
    base = iv_add(base, iv_div_pos_int(iv_from_int(tr_val), 4))
    for m in range(R):
        gm = gamma[m]
        base = iv_add(
            base,
            iv_div_pos_int(
                iv_from_int(z["z_coseven"][m][0] + z["y_coseven"][m] + z["z_cosodd"][m][0] + z["y_cosodd"][m]),
                2,
            ),
        )
        base = iv_add(base, iv_scale_int(iv_mul(gm, gm), z["y_cosodd"][m] - z["z_cosodd"][m][0]))
        base = iv_add(base, iv_scale_int(gm, z["z_cosodd"][m][1] + alpha[2 * m]))
        base = iv_add(base, iv_mul(eps_b[m], iv_add(eu[m], iv_from_int(z["y_ep_L"][m]))))
        base = iv_add(base, iv_mul(del_b[m], iv_add(vu[m], iv_from_int(z["y_del_L"][m]))))
    if is_p41:
        if z["y_par_even"] > 0:
            base = iv_add(base, iv_div_pos_int(iv_from_int(N * z["y_par_even"]), 4))
        for idx_m, m_i in enumerate(range(R, M_odd)):
            if z["y_modd_ub"][idx_m] > 0:
                base = iv_add(base, iv_div_pos_int(iv_scale_int(odd_const[m_i], N * z["y_modd_ub"][idx_m]), 2))
        if z["y_par_odd"] > 0:
            sum_oc = (0, 0)
            for m_i in range(M_odd):
                sum_oc = iv_add(sum_oc, odd_const[m_i])
            coeff = iv_sub(iv_div_pos_int(iv_from_int(1), 4), iv_div_pos_int(sum_oc, 2))
            base = iv_add(base, iv_scale_int(coeff, N * z["y_par_odd"]))

    base_hi = Fraction(base[1], P_UNIT)
    return _evaluate_exact_box_bound(base_hi, box, z, piece, is_p41, extra_mults)


# Backwards-compatible alias for single-limiter direct calls
def verify_limiter_dual_cert(cert: dict, piece: dict) -> Fraction:
    return verify_dual_cert_dyadic512(cert, piece)


# ---------------------------------------------------------------------------
# Route 1 (Optional --use-arb): 400-bit flint.arb + Exact Rational Hermitian LDL*
# ---------------------------------------------------------------------------

_ARB_MID_TABLES = {}
_ARB_END_TABLES = {}
_ARB_PSD_CACHE = {}


def _arb_lower_frac(x) -> Fraction:
    lo = x.lower()
    m, e = lo.mid().man_exp()
    return Fraction(int(m) << int(e), 1) if e >= 0 else Fraction(int(m), 1 << (-int(e)))


def _arb_upper_frac(x) -> Fraction:
    hi = x.upper()
    m, e = hi.mid().man_exp()
    return Fraction(int(m) << int(e), 1) if e >= 0 else Fraction(int(m), 1 << (-int(e)))


def _arb_to_q256(x):
    lo = _arb_lower_frac(x) * Q_UNIT
    hi = _arb_upper_frac(x) * Q_UNIT
    return lo.numerator // lo.denominator, -((-hi.numerator) // hi.denominator)


def _exact_hermitian_ldlt_pd_flint(re_mat, im_mat):
    from flint import fmpq

    n = len(re_mat)
    assert n > 0 and len(im_mat) == n
    for i in range(n):
        assert len(re_mat[i]) == n and len(im_mat[i]) == n
        assert type(re_mat[i][i]) is int and type(im_mat[i][i]) is int and im_mat[i][i] == 0
        for j in range(i + 1, n):
            assert type(re_mat[i][j]) is int and type(im_mat[i][j]) is int
            assert type(re_mat[j][i]) is int and type(im_mat[j][i]) is int
            assert re_mat[i][j] == re_mat[j][i] and im_mat[i][j] == -im_mat[j][i]
    Lr = [[fmpq(0)] * n for _ in range(n)]
    Li = [[fmpq(0)] * n for _ in range(n)]
    D = [fmpq(0)] * n
    for j in range(n):
        s = fmpq(re_mat[j][j])
        for k in range(j):
            s -= (Lr[j][k] * Lr[j][k] + Li[j][k] * Li[j][k]) * D[k]
        assert s > 0, f"LDL* non-positive pivot at {j}"
        D[j] = s
        Lr[j][j] = fmpq(1)
        for i in range(j + 1, n):
            sr, si = fmpq(re_mat[i][j]), fmpq(im_mat[i][j])
            for k in range(j):
                sr -= (Lr[i][k] * Lr[j][k] + Li[i][k] * Li[j][k]) * D[k]
                si -= (Li[i][k] * Lr[j][k] - Lr[i][k] * Li[j][k]) * D[k]
            Lr[i][j] = sr / D[j]
            Li[i][j] = si / D[j]
    return n


def _get_arb_mid_table(N: int, T: int, R: int):
    key = (N, T, R)
    if key in _ARB_MID_TABLES:
        return _ARB_MID_TABLES[key]
    import flint
    from flint import arb
    import numpy as np

    flint.ctx.prec = 400
    pi_b = arb.pi()
    inv_pi = arb(1) / pi_b
    sqrt_half = (arb(1) / arb(2)).sqrt()
    inv_2N = arb(1) / arb(2 * N)

    # Exploit mirror symmetry across N so sin_cos_pi runs only N-1 times instead of 2N-1!
    c_base_lo = np.empty(2 * N + 1, dtype=object)
    c_base_hi = np.empty(2 * N + 1, dtype=object)
    s_base_lo = np.empty(2 * N + 1, dtype=object)
    s_base_hi = np.empty(2 * N + 1, dtype=object)
    c_base_lo[0] = c_base_hi[0] = Q_UNIT
    s_base_lo[0] = s_base_hi[0] = 0
    c_base_lo[N] = c_base_hi[N] = 0
    s_base_lo[N] = s_base_hi[N] = Q_UNIT
    c_base_lo[2 * N] = c_base_hi[2 * N] = -Q_UNIT
    s_base_lo[2 * N] = s_base_hi[2 * N] = 0
    for m in range(1, N):
        sv, cv = (arb(m) * inv_2N).sin_cos_pi()
        cl, ch = _arb_to_q256(cv)
        sl, sh = _arb_to_q256(sv)
        c_base_lo[m], c_base_hi[m] = cl, ch
        s_base_lo[m], s_base_hi[m] = sl, sh
        c_base_lo[2 * N - m], c_base_hi[2 * N - m] = -ch, -cl
        s_base_lo[2 * N - m], s_base_hi[2 * N - m] = sl, sh

    cos_lo, cos_hi, sin_lo, sin_hi = {}, {}, {}, {}
    odd_j = 2 * np.arange(1, N + 1, dtype=np.int64) - 1
    fourN, twoN = 4 * N, 2 * N
    for freq in range(1, 2 * R + 1):
        m = (freq * odd_j) % fourN
        hi_m = m > twoN
        r = np.where(hi_m, fourN - m, m)
        cos_lo[freq] = c_base_lo[r]
        cos_hi[freq] = c_base_hi[r]
        sin_lo[freq] = np.where(hi_m, -s_base_hi[r], s_base_lo[r])
        sin_hi[freq] = np.where(hi_m, -s_base_lo[r], s_base_hi[r])

    gamma, eps_b, del_b, fa, fb = [], [], [], [], []
    for m in range(R):
        n_odd = 2 * m + 1
        sgn = 1 if (m % 2 == 0) else -1
        gamma.append(arb(sgn) / (pi_b * arb(n_odd)))
        denom_gap = pi_b * (arb(4) - arb(n_odd * n_odd) / arb(T * T))
        eps_b.append(arb(2 * n_odd) / (denom_gap * arb(6 * (T**3)).sqrt()))
        del_b.append(arb(4) / (denom_gap * arb(2 * T).sqrt()))
        fa.append(
            [arb(2 * n_odd * sgn * (-1 if k % 2 else 1)) * inv_pi / arb(n_odd * n_odd - 4 * k * k) for k in range(1, T + 1)]
        )
        fb.append(
            [arb(4 * k * sgn * (-1 if k % 2 else 1)) * inv_pi / arb(n_odd * n_odd - 4 * k * k) for k in range(1, T + 1)]
        )

    tab = {
        "pi": pi_b,
        "inv_pi": inv_pi,
        "sqrt_half": sqrt_half,
        "pi_q": _arb_to_q256(pi_b),
        "cos_lo": cos_lo,
        "cos_hi": cos_hi,
        "sin_lo": sin_lo,
        "sin_hi": sin_hi,
        "j_sq_lo": np.array([(4 * j * j * Q_UNIT) // (N * N) for j in range(N)], dtype=object),
        "mw_hi": np.array([cdiv(2 * (j + 1) * Q_UNIT, N) for j in range(N)], dtype=object),
        "mv_lo": np.array([(2 * j * Q_UNIT) // N for j in range(N)], dtype=object),
        "gamma": gamma,
        "eps": eps_b,
        "del": del_b,
        "fa": fa,
        "fb": fb,
    }
    _ARB_MID_TABLES[key] = tab
    return tab


def _get_arb_end_table(N: int, T: int, R: int, K_even: int, M_odd: int):
    key = (N, T, R, K_even, M_odd)
    if key in _ARB_END_TABLES:
        return _ARB_END_TABLES[key]
    import flint
    from flint import arb
    import numpy as np

    flint.ctx.prec = 400
    pi_b = arb.pi()
    inv_pi = arb(1) / pi_b
    sqrt_half = (arb(1) / arb(2)).sqrt()
    inv_N = arb(1) / arb(N)
    half = N // 2
    assert N % 2 == 0

    c1_lo = np.empty(N + 1, dtype=object)
    c1_hi = np.empty(N + 1, dtype=object)
    s1_lo = np.empty(N + 1, dtype=object)
    s1_hi = np.empty(N + 1, dtype=object)
    c1_lo[0] = c1_hi[0] = Q_UNIT
    s1_lo[0] = s1_hi[0] = 0
    c1_lo[half] = c1_hi[half] = 0
    s1_lo[half] = s1_hi[half] = Q_UNIT
    c1_lo[N] = c1_hi[N] = -Q_UNIT
    s1_lo[N] = s1_hi[N] = 0
    for j in range(1, half):
        sv, cv = (arb(j) * inv_N).sin_cos_pi()
        cl, ch = _arb_to_q256(cv)
        sl, sh = _arb_to_q256(sv)
        c1_lo[j], c1_hi[j] = cl, ch
        s1_lo[j], s1_hi[j] = sl, sh
        c1_lo[N - j], c1_hi[N - j] = -ch, -cl
        s1_lo[N - j], s1_hi[N - j] = sl, sh

    neg_s1_lo = -s1_lo
    neg_s1_hi = -s1_hi
    j_end = np.arange(N + 1, dtype=np.int64)
    j_cell = np.arange(N, dtype=np.int64)
    twoN = 2 * N
    cos_cache = {}
    sin_cache = {}

    def cell_cos(freq: int):
        if freq in cos_cache:
            return cos_cache[freq]
        m = (freq * j_end) % twoN
        hi_m = m > N
        r = np.where(hi_m, twoN - m, m)
        ce_lo, ce_hi = c1_lo[r], c1_hi[r]
        cl = np.minimum(ce_lo[:-1], ce_lo[1:])
        ch = np.maximum(ce_hi[:-1], ce_hi[1:])
        ac = freq * j_cell
        mc = (ac // N) + 1
        hc = (mc * N) < (ac + freq)
        if np.any(hc):
            for ii in np.flatnonzero(hc):
                if int(mc[ii]) % 2 == 0:
                    ch[ii] = Q_UNIT
                else:
                    cl[ii] = -Q_UNIT
        res = (cl, ch)
        cos_cache[freq] = res
        return res

    def cell_sin(freq: int):
        if freq in sin_cache:
            return sin_cache[freq]
        m = (freq * j_end) % twoN
        hi_m = m > N
        r = np.where(hi_m, twoN - m, m)
        se_lo = np.where(hi_m, neg_s1_hi[r], s1_lo[r])
        se_hi = np.where(hi_m, neg_s1_lo[r], s1_hi[r])
        sl = np.minimum(se_lo[:-1], se_lo[1:])
        sh = np.maximum(se_hi[:-1], se_hi[1:])
        a2 = 2 * freq * j_cell
        q2 = a2 // N
        odd2 = np.where((q2 + 1) % 2 == 1, q2 + 1, q2 + 2)
        hs = (odd2 * N) < (a2 + 2 * freq)
        if np.any(hs):
            for ii in np.flatnonzero(hs):
                if int(odd2[ii]) % 4 == 1:
                    sh[ii] = Q_UNIT
                else:
                    sl[ii] = -Q_UNIT
        res = (sl, sh)
        sin_cache[freq] = res
        return res

    def cell_trig(freq: int):
        cl, ch = cell_cos(freq)
        sl, sh = cell_sin(freq)
        return cl, ch, sl, sh

    base_trig = {freq: cell_trig(freq) for freq in range(1, 2 * R + 1)}
    S_even_hi = np.zeros(N, dtype=object)
    for k_i in range(1, K_even + 1):
        S_even_hi += cell_cos(2 * k_i)[1]
    S_even_ge2_hi = S_even_hi - base_trig[2][1]
    S_odd_hi = np.zeros(N, dtype=object)
    for m_i in range(M_odd):
        S_odd_hi += cell_cos(2 * m_i + 1)[1]

    gamma, eps_b, del_b, fa, fb = [], [], [], [], []
    for m in range(R):
        n_odd = 2 * m + 1
        sgn = 1 if (m % 2 == 0) else -1
        gamma.append(arb(sgn) / (pi_b * arb(n_odd)))
        denom_gap = pi_b * (arb(4) - arb(n_odd * n_odd) / arb(T * T))
        eps_b.append(arb(2 * n_odd) / (denom_gap * arb(6 * (T**3)).sqrt()))
        del_b.append(arb(4) / (denom_gap * arb(2 * T).sqrt()))
        fa.append(
            [arb(2 * n_odd * sgn * (-1 if k % 2 else 1)) * inv_pi / arb(n_odd * n_odd - 4 * k * k) for k in range(1, T + 1)]
        )
        fb.append(
            [arb(4 * k * sgn * (-1 if k % 2 else 1)) * inv_pi / arb(n_odd * n_odd - 4 * k * k) for k in range(1, T + 1)]
        )
    odd_const = [arb(4) / (pi_b * pi_b * arb((2 * m + 1) ** 2)) for m in range(max(R, M_odd))]

    tab = {
        "pi": pi_b,
        "inv_pi": inv_pi,
        "sqrt_half": sqrt_half,
        "cell_cos": cell_cos,
        "cell_sin": cell_sin,
        "cell_trig": cell_trig,
        "base_trig": base_trig,
        "S_even_hi": S_even_hi,
        "S_even_ge2_hi": S_even_ge2_hi,
        "S_odd_hi": S_odd_hi,
        "j_sq_lo": np.array([(4 * j * j * Q_UNIT) // (N * N) for j in range(N)], dtype=object),
        "mw_hi": np.array([cdiv(2 * (j + 1) * Q_UNIT, N) for j in range(N)], dtype=object),
        "mv_lo": np.array([(2 * j * Q_UNIT) // N for j in range(N)], dtype=object),
        "gamma": gamma,
        "eps": eps_b,
        "del": del_b,
        "fa": fa,
        "fb": fb,
        "odd_const": odd_const,
    }
    _ARB_END_TABLES[key] = tab
    return tab


def verify_dual_cert_arb400(cert: dict, piece: dict) -> Fraction:
    """Optional Route 1 verifier: 400-bit flint.arb + exact rational Hermitian LDL*."""
    import flint
    from flint import arb
    import numpy as np

    flint.ctx.prec = 400
    box, N, T, R, z, is_p41, K_even, M_odd, extra_mults = _check_cert_structure_and_cones(cert, piece)

    order = 2 * R + 1
    for tag in ("f", "g"):
        re_m, im_m = z[f"kp_{tag}_re"], z[f"kp_{tag}_im"]
        pkey = hashlib.sha256(json.dumps([re_m, im_m], separators=(",", ":")).encode()).hexdigest()
        if pkey not in _ARB_PSD_CACHE:
            _ARB_PSD_CACHE[pkey] = _exact_hermitian_ldlt_pd_flint(re_m, im_m)

    alpha = [sum(z["kp_f_re"][j + lag][j] - z["kp_g_re"][j + lag][j] for j in range(order - lag)) for lag in range(1, order)]
    beta = [sum(z["kp_g_im"][j + lag][j] - z["kp_f_im"][j + lag][j] for j in range(order - lag)) for lag in range(1, order)]

    tab = _get_arb_end_table(N, T, R, K_even, M_odd) if is_p41 else _get_arb_mid_table(N, T, R)

    odd_a = [
        arb(z["z_cosodd"][m][1] + alpha[2 * m]) + tab["gamma"][m] * arb(z["y_cosodd"][m] - z["z_cosodd"][m][0])
        for m in range(R)
    ]
    odd_b = [
        arb(z["z_cosodd"][m][2] + beta[2 * m])
        + tab["gamma"][m] * arb(4 * (z["y_sin_upper_odd"][m] - z["y_sin_lower_odd"][m]))
        for m in range(R)
    ]
    cu = [arb(z["y_ckbound_L"][k] + z["z_par"][k]) for k in range(T)]
    du = [arb(z["y_dkbound_L"][k] + z["z_par"][T + k]) for k in range(T)]
    for m in range(R):
        oa, ob, fa_m, fb_m = odd_a[m], odd_b[m], tab["fa"][m], tab["fb"][m]
        for k in range(T):
            cu[k] += fa_m[k] * oa
            du[k] += fb_m[k] * ob
        cu[m] += arb(alpha[2 * m + 1]) / arb(2) + arb(z["z_coseven"][m][1])
        du[m] += arb(beta[2 * m + 1]) / arb(2) + arb(z["z_coseven"][m][2])
    cu[0] += arb(z["y_c1"][0] - z["y_c1"][1])
    du[0] += arb(z["y_d1"][0] - z["y_d1"][1])
    for em in extra_mults:
        ki = em["k"] - 1
        cu[ki] += arb(em["y_c"][0] - em["y_c"][1])
        du[ki] += arb(em["y_d"][0] - em["y_d"][1])
    eu = [odd_a[m] + arb(z["y_ep_L"][m]) for m in range(R)]
    vu = [odd_b[m] + arb(z["y_del_L"][m]) for m in range(R)]
    for arr in (cu, du, eu, vu):
        for val in arr:
            assert _arb_lower_frac(val) >= 0, "Fourier/tail stationarity violated"

    fourN = 4 * N
    denom_sp = fourN * Q_UNIT
    common_hi = np.full(N, (z["y_sum"][0] - z["y_sum"][1]) * denom_sp, dtype=object)
    if z["y_mom"] > 0:
        common_hi -= (fourN * z["y_mom"]) * tab["j_sq_lo"]
    sw_hi = common_hi + (fourN * z["y_mean"]) * tab["mw_hi"]
    sv_hi = common_hi - (fourN * z["y_mean"]) * tab["mv_lo"]

    if not is_p41:
        pi_hi = tab["pi_q"][1]
        if z["y_cosup"] > 0:
            pi_over_N_hi = cdiv(pi_hi, N)
            add_cu = (fourN * z["y_cosup"]) * (tab["cos_hi"][2] + pi_over_N_hi)
            sw_hi += add_cu
            sv_hi += add_cu
        for m in range(R):
            for tag, freq in (("odd", 2 * m + 1), ("even", 2 * m + 2)):
                rad_hi = cdiv(pi_hi * freq, 2 * N)
                cw = z["z_cos" + tag][m][0] - z["y_cos" + tag][m]
                mult_c = cw if tag == "odd" else 4 * cw
                add_c = mult_c * (tab["cos_lo"][freq] - rad_hi)
                sw_hi += add_c
                sv_hi += add_c
                lo_s = 4 * z["y_sin_lower_" + tag][m]
                hi_s = 4 * z["y_sin_upper_" + tag][m]
                if lo_s:
                    sw_hi -= lo_s * (tab["sin_lo"][freq] - rad_hi)
                    sv_hi += lo_s * (tab["sin_hi"][freq] + rad_hi)
                if hi_s:
                    sw_hi += hi_s * (tab["sin_hi"][freq] + rad_hi)
                    sv_hi -= hi_s * (tab["sin_lo"][freq] - rad_hi)
    else:
        if z["y_par_even"] > 0:
            add_pe = (fourN * z["y_par_even"]) * tab["S_even_hi"]
            sw_hi += add_pe
            sv_hi += add_pe
        if z["y_par_even_ge2"] > 0:
            add_pe2 = (fourN * z["y_par_even_ge2"]) * tab["S_even_ge2_hi"]
            sw_hi += add_pe2
            sv_hi += add_pe2
        if z["y_par_odd"] > 0:
            add_po = (fourN * z["y_par_odd"]) * tab["S_odd_hi"]
            sw_hi += add_po
            sv_hi += add_po

        cos_hi_ex = {}
        if z["y_cosup"] > 0:
            cos_hi_ex[2] = fourN * z["y_cosup"]
        for em in extra_mults:
            if em["y_cosup"] > 0:
                fe = 2 * em["k"]
                cos_hi_ex[fe] = cos_hi_ex.get(fe, 0) + fourN * em["y_cosup"]

        bt = tab["base_trig"]
        for m in range(R):
            fe, fo = 2 * m + 2, 2 * m + 1
            c_lo_e, c_hi_e, s_lo_e, s_hi_e = bt[fe]
            add_e = (4 * (z["z_coseven"][m][0] - z["y_coseven"][m])) * c_lo_e
            if fe in cos_hi_ex:
                add_e = add_e + cos_hi_ex[fe] * c_hi_e
            sw_hi += add_e
            sv_hi += add_e
            sle, she = 4 * z["y_sin_lower_even"][m], 4 * z["y_sin_upper_even"][m]
            if sle:
                sw_hi -= sle * s_lo_e
                sv_hi += sle * s_hi_e
            if she:
                sw_hi += she * s_hi_e
                sv_hi -= she * s_lo_e

            c_lo_o, _, s_lo_o, s_hi_o = bt[fo]
            add_o = (z["z_cosodd"][m][0] - z["y_cosodd"][m]) * c_lo_o
            sw_hi += add_o
            sv_hi += add_o
            slo, sho = 4 * z["y_sin_lower_odd"][m], 4 * z["y_sin_upper_odd"][m]
            if slo:
                sw_hi -= slo * s_lo_o
                sv_hi += slo * s_hi_o
            if sho:
                sw_hi += sho * s_hi_o
                sv_hi -= sho * s_lo_o

        if K_even > R:
            for idx_k, k_i in enumerate(range(R + 1, K_even + 1)):
                ymc, ysl, ysh = z["y_mcos_neg"][idx_k], z["y_msin_lo"][idx_k], z["y_msin_hi"][idx_k]
                if ymc:
                    c_lo_k = tab["cell_cos"](2 * k_i)[0]
                    add_c = -(fourN * ymc) * c_lo_k
                    sw_hi += add_c
                    sv_hi += add_c
                if ysl or ysh:
                    s_lo_k, s_hi_k = tab["cell_sin"](2 * k_i)
                    if ysl:
                        sw_hi -= (fourN * ysl) * s_lo_k
                        sv_hi += (fourN * ysl) * s_hi_k
                    if ysh:
                        sw_hi += (fourN * ysh) * s_hi_k
                        sv_hi -= (fourN * ysh) * s_lo_k
        if M_odd > R:
            for idx_m, m_i in enumerate(range(R, M_odd)):
                ymo = z["y_modd_ub"][idx_m]
                if ymo:
                    c_lo_m = tab["cell_cos"](2 * m_i + 1)[0]
                    add_c = -(fourN * ymo) * c_lo_m
                    sw_hi += add_c
                    sv_hi += add_c

    mw = np.array(z["y_wbound_U"], dtype=object) * denom_sp - sw_hi
    mv = np.array(z["y_vbound_U"], dtype=object) * denom_sp - sv_hi
    min_sp = min(int(np.min(mw)), int(np.min(mv)))
    assert min_sp >= 0, f"Spatial stationarity violated: min_sp={min_sp}"

    slack = z["denominator"] - sum(z["y_wbound_U"]) - sum(z["y_vbound_U"])
    assert slack >= 0, "Objective normalization slack negative"

    base = arb(slack) + arb(N) * arb(z["y_sum"][1] - z["y_sum"][0]) / arb(2)
    base += tab["sqrt_half"] * arb(z["y_par"])
    sum_cd = arb(sum(z["y_ckbound_L"]) + sum(z["y_dkbound_L"]))
    for v in cu:
        sum_cd += v
    for v in du:
        sum_cd += v
    base += (arb(2) * tab["inv_pi"]) * sum_cd
    tr_val = sum(z["kp_f_re"][i][i] + 3 * z["kp_g_re"][i][i] for i in range(order))
    base += arb(tr_val) / arb(4)
    for m in range(R):
        gm = tab["gamma"][m]
        base += arb(z["z_coseven"][m][0] + z["y_coseven"][m] + z["z_cosodd"][m][0] + z["y_cosodd"][m]) / arb(2)
        base += (gm * gm) * arb(z["y_cosodd"][m] - z["z_cosodd"][m][0])
        base += gm * arb(z["z_cosodd"][m][1] + alpha[2 * m])
        base += tab["eps"][m] * (eu[m] + arb(z["y_ep_L"][m]))
        base += tab["del"][m] * (vu[m] + arb(z["y_del_L"][m]))
    if is_p41:
        if z["y_par_even"] > 0:
            base += arb(N) * arb(z["y_par_even"]) / arb(4)
        for idx_m, m_i in enumerate(range(R, M_odd)):
            if z["y_modd_ub"][idx_m] > 0:
                base += (arb(N) / arb(2)) * tab["odd_const"][m_i] * arb(z["y_modd_ub"][idx_m])
        if z["y_par_odd"] > 0:
            sum_oc = arb(0)
            for m_i in range(M_odd):
                sum_oc += tab["odd_const"][m_i]
            base += arb(N) * (arb(1) / arb(4) - sum_oc / arb(2)) * arb(z["y_par_odd"])

    base_hi = _arb_upper_frac(base)
    return _evaluate_exact_box_bound(base_hi, box, z, piece, is_p41, extra_mults)


# ---------------------------------------------------------------------------
# Full 413-Leaf Companion Archive / Directory Verification
# ---------------------------------------------------------------------------


def _select_stratified_leaves(pieces: list, k_sample: int, limiter_id: str) -> list:
    if k_sample <= 0 or k_sample >= len(pieces):
        return list(pieces)
    chosen = []
    chosen_ids = set()

    def add_one(pred):
        for p in pieces:
            if p["box_id"] not in chosen_ids and pred(p):
                chosen.append(p)
                chosen_ids.add(p["box_id"])
                return

    # Always include the global limiter plus representative leaves from every category
    add_one(lambda p: p["box_id"] == limiter_id)
    add_one(
        lambda p: p.get("cert_format") == "paper41_v1"
        and p.get("extra_rects")
        and any(r[k] is None for r in p["extra_rects"] for k in ("c0", "c1", "d0", "d1"))
    )
    add_one(lambda p: p.get("cert_format") == "paper41_v1" and not p.get("extra_rects"))
    add_one(lambda p: p.get("cert_format") == "paper32_accepted" and p["infeasible"])
    add_one(
        lambda p: p.get("cert_format") == "paper32_accepted"
        and not p["infeasible"]
        and p["semantics"] == "whole-box relaxation"
        and p["box"]["N"] == 10000
    )
    add_one(
        lambda p: p.get("cert_format") == "paper32_accepted"
        and not p["infeasible"]
        and p["semantics"] == "whole-box relaxation"
        and p["box"]["N"] == 40000
    )
    add_one(
        lambda p: p.get("cert_format") == "paper32_accepted"
        and not p["infeasible"]
        and p["semantics"] == "concave point-objective vertices"
        and p["box"]["N"] == 25000
    )
    add_one(
        lambda p: p.get("cert_format") == "paper32_accepted"
        and not p["infeasible"]
        and p["semantics"] == "concave point-objective vertices"
        and p["box"]["N"] == 160000
    )
    add_one(
        lambda p: p.get("cert_format") == "paper32_accepted"
        and not p["infeasible"]
        and p["box"]["N"] == 400000
    )
    add_one(
        lambda p: p.get("cert_format") == "paper32_accepted"
        and not p["infeasible"]
        and p["box"]["N"] == 20000
    )

    if len(chosen) > k_sample:
        return chosen[:k_sample]
    rem = [p for p in pieces if p["box_id"] not in chosen_ids]
    need = k_sample - len(chosen)
    if need > 0 and rem:
        step = max(1, len(rem) // need)
        for p in rem[::step][:need]:
            chosen.append(p)
            chosen_ids.add(p["box_id"])
    return chosen


def _worker_replay_batch(task):
    for k_env in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMBA_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
        os.environ[k_env] = "1"
    batch, source_kind, source_path_str, use_arb = task
    verify_fn = verify_dual_cert_arb400 if use_arb else verify_dual_cert_dyadic512
    results = []
    if source_kind == "tar":
        with open(source_path_str, "rb") as fh:
            for piece, offset, size in batch:
                fh.seek(offset)
                raw_gz = fh.read(size)
                cert = json.loads(gzip.decompress(raw_gz))
                lb = verify_fn(cert, piece)
                results.append((piece["box_id"], str(lb), bool(lb > 1)))
    else:
        for piece, file_path_str, _ in batch:
            raw_gz = Path(file_path_str).read_bytes()
            cert = json.loads(gzip.decompress(raw_gz))
            lb = verify_fn(cert, piece)
            results.append((piece["box_id"], str(lb), bool(lb > 1)))
    return results


def verify_full_413_source(
    manifest: dict,
    limiter_core_path: Path,
    tar_path: Path = None,
    dir_path: Path = None,
    sample_k: int = 0,
    workers: int = 1,
    use_arb: bool = False,
):
    assert (tar_path is None) != (dir_path is None), "Specify exactly one of --full-413-tar or --full-413-dir"
    t0 = time.monotonic()
    pieces = manifest["pieces"]
    assert len(pieces) == 413
    limiter_core_sha = hashlib.sha256(limiter_core_path.read_bytes()).hexdigest().lower()

    # Step 1: Index all leaf entries and verify ALL 413/413 SHA-256 digests
    loc_by_name = {}
    sha_by_name = {}
    expected_sums = {}

    if tar_path is not None:
        source_kind = "tar"
        source_path_str = str(tar_path.resolve())
        with tarfile.open(tar_path, "r:*") as tf:
            for m in tf.getmembers():
                if not m.isfile():
                    continue
                bname = Path(m.name).name
                if bname == "ALL_413_LEAVES_SHA256SUMS.txt":
                    txt = tf.extractfile(m).read().decode("utf-8")
                    for line in txt.splitlines():
                        line = line.strip()
                        if not line:
                            continue
                        exp_sha, rel = line.split("  ", 1)
                        expected_sums[Path(rel).name] = exp_sha.lower()
                elif bname.endswith(".json.gz"):
                    data = tf.extractfile(m).read()
                    sha_by_name[bname] = hashlib.sha256(data).hexdigest().lower()
                    loc_by_name[bname] = (m.offset_data, m.size)
    else:
        source_kind = "dir"
        source_path_str = str(dir_path.resolve())
        sums_candidates = list(dir_path.glob("ALL_413_LEAVES_SHA256SUMS.txt")) + list(
            dir_path.glob("*/ALL_413_LEAVES_SHA256SUMS.txt")
        )
        if sums_candidates:
            for line in sums_candidates[0].read_text(encoding="utf-8").splitlines():
                line = line.strip()
                if not line:
                    continue
                exp_sha, rel = line.split("  ", 1)
                expected_sums[Path(rel).name] = exp_sha.lower()
        for fp in dir_path.rglob("*.json.gz"):
            bname = fp.name
            sha_by_name[bname] = hashlib.sha256(fp.read_bytes()).hexdigest().lower()
            loc_by_name[bname] = (str(fp), 0)

    assert len(expected_sums) == 413, f"Expected 413 entries in ALL_413_LEAVES_SHA256SUMS.txt, got {len(expected_sums)}"
    for bname, exp_sha in expected_sums.items():
        assert bname in sha_by_name, f"Missing leaf file {bname}"
        assert sha_by_name[bname] == exp_sha, f"SHA-256 mismatch on leaf {bname}"
    for p in pieces:
        bname = Path(p["certificate"]).name
        assert bname in loc_by_name and bname in expected_sums, f"Manifest leaf missing from archive: {bname}"
    assert sha_by_name["limiter_paper41_cert.json.gz"] == limiter_core_sha, (
        "Companion archive limiter_paper41_cert.json.gz differs from core bundle limiter"
    )
    print(
        f"  FULL_413_SHA256_OK (413/413 leaf digests verified, limiter byte-identical, "
        f"{time.monotonic() - t0:.1f}s)",
        flush=True,
    )

    # Step 2: Select all 413 leaves or deterministic stratified sample
    selected = _select_stratified_leaves(pieces, sample_k, manifest["global_limiter"])
    mode_tag = "arb400_ldlt" if use_arb else "pure_stdlib_dyadic512_bareiss"
    n_workers = max(1, int(workers))

    # Group by (cert_format, N, T, R) so trig tables are shared within each batch
    groups = defaultdict(list)
    for p in selected:
        b = p["box"]
        bname = Path(p["certificate"]).name
        off_or_path, sz = loc_by_name[bname]
        groups[(p.get("cert_format", "paper32_accepted"), b["N"], b["T"], b["R"])].append((p, off_or_path, sz))

    batches = []
    for _, items in sorted(groups.items()):
        if n_workers > 1 and len(items) > 4:
            k_split = min(n_workers, max(1, len(items) // 2))
            for i in range(k_split):
                chunk = items[i::k_split]
                if chunk:
                    batches.append((chunk, source_kind, source_path_str, use_arb))
        else:
            batches.append((items, source_kind, source_path_str, use_arb))

    t_rep = time.monotonic()
    verified = []
    if n_workers == 1 or len(batches) == 1:
        for b in batches:
            verified.extend(_worker_replay_batch(b))
    else:
        with cf.ProcessPoolExecutor(max_workers=n_workers) as ex:
            for res_list in ex.map(_worker_replay_batch, batches):
                verified.extend(res_list)
                if len(selected) >= 50:
                    print(
                        f"    replayed {len(verified)}/{len(selected)} leaves ({time.monotonic() - t_rep:.1f}s)",
                        flush=True,
                    )

    assert len(verified) == len(selected)
    infeas_cnt = sum(1 for _, _, inf in verified if inf)
    feas_vals = [Fraction(lb_s) for _, lb_s, inf in verified if not inf]
    min_lb = min(feas_vals)
    if len(selected) == 413:
        assert infeas_cnt == 12, f"Expected 12 infeasible leaves, got {infeas_cnt}"
        assert min_lb >= Fraction(manifest["certified_lower_bound_pq"])
        assert min_lb > Fraction(3806, 10000)
    print(
        f"  FULL_413_REPLAY_OK mode={mode_tag} replayed={len(verified)}/413 "
        f"infeasible={infeas_cnt} min_lb={floor_12(min_lb)} elapsed={time.monotonic() - t_rep:.1f}s",
        flush=True,
    )


def main():
    ap = argparse.ArgumentParser(description="Standalone exact verifier for Erdos Problem #36 (Minimum Overlap).")
    ap.add_argument("--full-413-tar", default=None, help="Path to gcy-p41-erdos36-all-413-leaf-certs-v1.tar")
    ap.add_argument("--full-413-dir", default=None, help="Path to extracted 413-leaf certificate directory")
    ap.add_argument(
        "--sample-413",
        type=int,
        default=0,
        help="Stratified leaf replay count (0 = replay all 413/413 leaves; all 413 SHA-256 digests are always verified)",
    )
    ap.add_argument("--workers", type=int, default=1, help="Parallel worker processes for multi-leaf replay")
    ap.add_argument(
        "--use-arb",
        action="store_true",
        help="Use optional Route 1 (400-bit flint.arb + exact rational Hermitian LDL*) for --full-413 replay",
    )
    args = ap.parse_args()

    t0 = time.monotonic()
    root = Path(__file__).resolve().parent.parent
    cdir = root / "certificates"

    # 1. Erdos #36 n=600 upper bound
    ub600, k600, s600 = verify_erdos36_ub(cdir / "upper_step_n600_03808736.json", Fraction(3808737, 10000000))
    print(f"  UB_ERDOS36_600_OK exact={float(ub600):.12f} k={k600} S={s600}", flush=True)

    # 2. Full 3D cover + R^2 harmonic covers + global lower bound & bracket width
    manifest = json.loads((cdir / "lower_chain_paper41_manifest.json").read_text(encoding="utf-8"))
    pieces = manifest["pieces"]
    by_3d = {}
    h_groups = defaultdict(list)
    for p in pieces:
        pid = p.get("parent_3d_id", p["box_id"])
        if pid in by_3d:
            assert box_coords(by_3d[pid]) == box_coords(p["box"])
        else:
            by_3d[pid] = p["box"]
        if p.get("extra_rects"):
            h_groups[pid].append(p["extra_rects"][0])
    domain = {"h0": "0", "h1": "2", "p0": "0", "p1": "1", "q0": "-1", "q1": "1"}
    cells = verify_3d_cover(domain, list(by_3d.values()))
    for rt in manifest["roots"]:
        reg_3d = {p.get("parent_3d_id", p["box_id"]): p["box"] for p in pieces if p["region"] == rt["region"]}
        verify_3d_cover(rt["box"], list(reg_3d.values()))
    for _, rects in h_groups.items():
        verify_r2_harmonic_cover(rects)

    feas = [p for p in pieces if not p["infeasible"]]
    limiter = min(feas, key=lambda p: Fraction(p["bound_pq"]))
    lb = Fraction(limiter["bound_pq"])
    width = ub600 - lb
    assert lb > Fraction(3806, 10000) and width < Fraction(274, 1000000)
    print(
        f"  COVER_AND_CHAIN_OK leaves={len(pieces)} 3d_boxes={len(by_3d)} cells={cells} "
        f"r2_covers={len(h_groups)} lb={floor_12(lb)} width={float(width):.12f}",
        flush=True,
    )

    # 3. Direct 512-bit dyadic + Sylvester/Bareiss replay of bundled global limiter
    lim_path = cdir / "limiter_paper41_cert.json.gz"
    lim_cert = json.loads(gzip.decompress(lim_path.read_bytes()))
    lim_lb = verify_limiter_dual_cert(lim_cert, limiter)
    print(f"  LIMITER_512BIT_REPLAY_OK box={limiter['box_id']} lb={floor_12(lim_lb)}", flush=True)

    # 4. Five real planted-fault negative controls (all 5 invoke the real verification functions)
    faults_rejected = 0
    # (a) Erdos #36 n=600 strict cap tightened to exact ub600 (real verify_erdos36_ub call must reject!)
    try:
        verify_erdos36_ub(cdir / "upper_step_n600_03808736.json", ub600)
        raise RuntimeError("Planted UB cap fault accepted")
    except AssertionError:
        faults_rejected += 1
    # (b) Omitted 3D box creates cover gap
    try:
        verify_3d_cover(domain, list(by_3d.values())[1:])
        raise RuntimeError("Planted 3D gap accepted")
    except AssertionError:
        faults_rejected += 1
    # (c) Omitted R^2 sub-rectangle creates harmonic cover gap
    if h_groups:
        sample_r = next(iter(h_groups.values()))
        try:
            verify_r2_harmonic_cover(sample_r[:-1])
            raise RuntimeError("Planted R^2 gap accepted")
        except AssertionError:
            faults_rejected += 1
    # (d) Decrement y_wbound_U by 1 breaks spatial stationarity
    bad_d = copy.deepcopy(lim_cert)
    idx = next(i for i, v in enumerate(bad_d["integers"]["y_wbound_U"]) if v > 0)
    bad_d["integers"]["y_wbound_U"][idx] -= 1
    bad_d["integers"]["denominator"] -= 1
    try:
        verify_limiter_dual_cert(bad_d, limiter)
        raise RuntimeError("Planted spatial fault accepted")
    except AssertionError:
        faults_rejected += 1
    # (e) Indefinite PSD diagonal rejected by exact Z[i] Sylvester/Bareiss
    bad_e = copy.deepcopy(lim_cert)
    bad_e["integers"]["kp_f_re"][0][0] = -1
    try:
        exact_hermitian_sylvester_bareiss_pd(bad_e["integers"]["kp_f_re"], bad_e["integers"]["kp_f_im"])
        raise RuntimeError("Planted PSD fault accepted")
    except AssertionError:
        faults_rejected += 1

    assert faults_rejected == 5
    print(f"  PLANTED_FAULTS_REJECTED_OK ({faults_rejected}/5) elapsed={time.monotonic() - t0:.1f}s", flush=True)

    # 5. Optional complete 413-leaf companion tar/dir verification
    if args.full_413_tar or args.full_413_dir:
        verify_full_413_source(
            manifest=manifest,
            limiter_core_path=lim_path,
            tar_path=Path(args.full_413_tar) if args.full_413_tar else None,
            dir_path=Path(args.full_413_dir) if args.full_413_dir else None,
            sample_k=args.sample_413,
            workers=args.workers,
            use_arb=args.use_arb,
        )

    print("ERDOS36_CERTIFICATES_ALL_PASS", flush=True)


if __name__ == "__main__":
    main()
