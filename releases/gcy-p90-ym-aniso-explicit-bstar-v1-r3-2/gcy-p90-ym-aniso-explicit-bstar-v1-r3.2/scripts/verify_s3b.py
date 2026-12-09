#!/usr/bin/env python3
"""Stdlib-only verifier for Stage 3B (Shen arXiv:2611.39042v1, Theorem 3, staggered 3D; lattice only).
Independent re-implementation of the geometry (no import of s3b_core / s3b_certify).
  G1  markable class + Delta_B (box intersection tested by shared lattice points)
  G2  Dl: forbidden-translate lower bound, brute force
  G3  link count: hat-box meeting count is exactly prod(e+f+9); L-translates <= bracket - Dl (brute force)
  G4  Shen's geometry: hull side of hat B(J) <= 3l+2 <= 5l, anchors within 5(l+l') (brute force, l,l' <= 2)
  G5  exact lex-minimal shapes u <= 3: counts and extent lemma (own enumeration)
  P1  Part 1 numbers (Shen-literal D, x>=2 variant, e*Delta variant)
  C1  type tree rebuilt, supersolution checked exactly from stored y
  C2  series rebuilt; C3 coefficientwise certificate re-assembled in exact Fractions; delta
  PF  planted faults, each MUST fail: wrong Delta_B, anchor range off by one (Part 1 and Part 2),
      wrong markable class, supersolution lowered 1%, rho x 0.95
Library module invoked internally via root verify.py (direct execution is refused with exit 2 per B13-R10.1).
Run from the unpacked bundle root: python3 -B -O -I -S verify.py (full replay) or python3 -B -O -I -S verify.py --quick (fast gate).

Honest residual:
  Automated verification covers exact rational/combinatorial Stage 3B certificate checks and
  bundle-level ledger-bound claims; free prose outside ledger-bound anchors is human-reviewed.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/verify_s3b.py is a library module only; run 'python3 -B -O -I -S verify.py' (or '--quick') from the package root instead.\n")
    raise SystemExit(2)

import sys, json, itertools, random
from fractions import Fraction as F
from math import comb
from collections import Counter

FAILS = []
def check(ok, msg, quiet=False):
    if not ok: FAILS.append(msg)
    if not quiet: print(("PASS " if ok else "FAIL ") + msg, flush=True)
    return ok

ORI = [(0, 1), (0, 2), (1, 2)]
def E(o): return tuple(int(c in o) for c in range(3))

def mk_true(P):
    v, o = P
    return (o == (0, 2) and v[0] % 2 == 1) or (o == (1, 2) and (v[1] + v[2]) % 2 == 1)
def mk_wrong(P):                      # planted: c-plaquettes by j odd instead of j+k odd
    v, o = P
    return (o == (0, 2) and v[0] % 2 == 1) or (o == (1, 2) and v[1] % 2 == 1)

def box(P, r):
    v, o = P; e = E(o)
    return tuple((v[c] - r, v[c] + e[c] + r) for c in range(3))
def pts(b):
    return set(itertools.product(*[range(lo, hi + 1) for lo, hi in b]))
def meet_pts(b1, b2):                 # independent test: share a lattice point
    return not pts(b1).isdisjoint(pts(b2))
def meet(b1, b2):
    return all(a <= d and c <= b for (a, b), (c, d) in zip(b1, b2))

def nbrs(P, mk, R=4):
    v, _ = P; out = []
    for d in itertools.product(range(-R, R + 1), repeat=3):
        for o in ORI:
            Q = (tuple(v[c] + d[c] for c in range(3)), o)
            if Q != P and mk(Q) and meet(box(P, 1), box(Q, 1)): out.append(Q)
    return out

def deltaB(mk, use_pts=False):
    dm = dall = 0
    for o in ORI:
        for par in itertools.product((0, 1), repeat=3):
            P = (par, o)
            if use_pts:
                c = 0
                for d in itertools.product(range(-4, 5), repeat=3):
                    for o2 in ORI:
                        Q = (tuple(par[i] + d[i] for i in range(3)), o2)
                        if Q != P and mk(Q) and meet_pts(box(P, 1), box(Q, 1)): c += 1
            else:
                c = len(nbrs(P, mk))
            dall = max(dall, c)
            if mk(P): dm = max(dm, c)
    return max(dm + 2, dall + 1), dm

def inL(t): return t[0] % 2 == 0 and (t[1] + t[2]) % 2 == 0

def hull(S):
    lo = [min(P[0][c] for P in S) for c in range(3)]
    hi = [max(P[0][c] + E(P[1])[c] for P in S) for c in range(3)]
    return lo, hi
def extent(S):
    lo, hi = hull(S); return tuple(hi[c] - lo[c] for c in range(3))
def hatbox(S, r=2):
    lo, hi = hull(S); return tuple((lo[c] - r, hi[c] + r) for c in range(3))
def sh(P, t): return (tuple(P[0][c] + t[c] for c in range(3)), P[1])
def lexk(P): return (P[0], ORI.index(P[1]))

def bracket(e, f, k=9):
    return F(e[0] + f[0] + k + 1, 2) * F((e[1] + f[1] + k) * (e[2] + f[2] + k) + 1, 2)

MREPS = [((1, 0, 0), (0, 2)), ((1, 1, 0), (0, 2)), ((0, 1, 0), (1, 2)), ((1, 1, 0), (1, 2))]
AREPS = [((a, b, 0), o) for o in ORI for a in (0, 1) for b in (0, 1)]

def shapes(P0, U, mk):
    """naive: all B-connected markable sets with lex-minimal P0, size <= U"""
    k0 = lexk(P0); lv = {1: {frozenset([P0])}}
    for u in range(2, U + 1):
        nxt = set()
        for S in lv[u - 1]:
            for P in S:
                for Q in nbrs(P, mk, R=3):
                    if Q not in S and lexk(Q) > k0: nxt.add(S | {Q})
        lv[u] = nxt
    return lv

# ------------------------------------------------------------------ geometry checks
def geometry(cert, mk=mk_true, kbr=9, quiet=False):
    ok = True
    DB, Dm = deltaB(mk)
    if mk is mk_true:
        ok &= check(deltaB(mk, use_pts=True) == (DB, Dm), "G1 Delta_B recomputed with boxes tested by shared lattice points", quiet)
    ok &= check(DB == cert["Delta_B"] and Dm == cert["Delta_markable"],
                f"G1 Delta_B = {DB} (markable-only max {Dm}) matches certificate", quiet)
    # G2 Dl lower bound
    Dl = cert["Dl"]; mn = None
    for o1 in ORI:
        for v1 in itertools.product((0, 1), repeat=3):
            s = (v1, o1)
            for P0 in MREPS:
                c = sum(1 for t in itertools.product(range(-8, 9), repeat=3)
                        if inL(t) and meet(box(s, 1), box(sh(P0, t), 1)))
                mn = c if mn is None else min(mn, c)
    ok &= check(mn >= Dl, f"G2 forbidden L-translates >= Dl = {Dl} (brute-force min {mn})", quiet)
    # G3 link count
    rnd = random.Random(7)
    Js = [[(v, o)] for o in ORI for v in itertools.product((0, 1), repeat=3)]
    for _ in range(8):
        P = rnd.choice(Js)[0]; Q = rnd.choice(nbrs(P, mk_true)); Js.append([P, Q])
    Ss = [[P] for P in MREPS]
    for P0 in MREPS:
        for Q in rnd.sample([Q for Q in nbrs(P0, mk_true) if lexk(Q) > lexk(P0)], 2): Ss.append([P0, Q])
    bad = 0; exact_box = True
    for J in Js:
        e = extent(J); HJ = hatbox(J)
        for S in Ss:
            f = extent(S); cnt_all = cnt_L = forb = 0
            for t in itertools.product(range(-13, 14), repeat=3):
                St = [sh(P, t) for P in S]
                if not meet(HJ, hatbox(St)): continue
                cnt_all += 1
                if not inL(t): continue
                if any(meet(box(a, 1), box(b, 1)) for a in J for b in St): forb += 1
                else: cnt_L += 1
            if cnt_all != (e[0] + f[0] + kbr) * (e[1] + f[1] + kbr) * (e[2] + f[2] + kbr): exact_box = False
            if cnt_L > bracket(e, f, kbr) - Dl or forb < Dl: bad += 1
    ok &= check(exact_box, f"G3 hat-box meeting translates = prod(e+f+{kbr}) exactly ({len(Js)}x{len(Ss)} cases)", quiet)
    ok &= check(bad == 0, f"G3 valid L-translates <= bracket - Dl in all cases", quiet)
    return ok

def anchors(cert, slack=0, quiet=False):
    """hat B side <= 3l+2; anchors within 5(l+l') - slack (planted slack=1 must fail)"""
    rnd = random.Random(11); comps = []
    for o in ORI:
        for v in itertools.product((0, 1), repeat=3):
            P = (v, o); comps.append([P])
            for Q in nbrs(P, mk_true): comps.append([P, Q])
    comps2 = [c for c in comps if len(c) == 2]
    sample = [c for c in comps if len(c) == 1] + rnd.sample(comps2, 8)
    side_ok = True; worst = {}
    for J in sample:
        lo, hi = hull(J)
        if any(hi[c] - lo[c] + 4 > 3 * len(J) + 2 for c in range(3)): side_ok = False
    for J in sample:
        a = min(J, key=lexk)[0]; HJ = hatbox(J)
        for J2 in sample:
            for t in itertools.product(range(-13, 14), repeat=3):
                J2t = [sh(P, t) for P in J2]
                if meet(HJ, hatbox(J2t)):
                    a2 = min(J2t, key=lexk)[0]
                    d = max(abs(a[c] - a2[c]) for c in range(3)); x = len(J) + len(J2)
                    worst[x] = max(worst.get(x, 0), d)
    ok = check(side_ok, "G4 side of hat B(J) <= 3l+2 (l = 1, 2)", quiet)
    ok &= check(all(worst[x] <= 5 * x - slack for x in worst),
                f"G4 anchors within 5(l+l'){'-%d' % slack if slack else ''} in l_inf; worst observed {worst}", quiet)
    return ok

def shapes_check(cert, mk=mk_true, quiet=False):
    U = cert["U"]; ok = True
    for i, P0 in enumerate(MREPS):
        lv = shapes(P0, U, mk)
        for u in range(1, U + 1):
            cnt = Counter(",".join(map(str, extent(S))) for S in lv[u])
            ok &= check(dict(cnt) == cert["shapes"][str(i)][str(u)], f"G5 shapes rep {i} size {u}: {len(lv[u])} agree", quiet)
            for S in lv[u]:
                e = extent(S)
                if not (max(e) <= 3 * u - 2 and e[0] + e[1] <= 5 * u - 4):
                    ok &= check(False, f"G5 extent lemma violated {e}", quiet)
    check(ok, "G5 extent lemma f_c <= 3u-2, f_x+f_y <= 5u-4 on all exact shapes", quiet)
    return ok

def part1(cert, DB, anchor_pos=lambda x: 10 * x + 1, quiet=False):
    E_HI = F(2718281829, 10**9); ok = True
    for name, c, xmin in (("shen_literal", 3 * 11 ** 3, 1), ("shen_literal_x>=2", 167, 2)):
        for x in range(xmin, 400):
            if 3 * anchor_pos(x) ** 3 > c ** x: ok = False
        D = 2 * DB ** 2 * c ** 2
        ok &= check(ok, f"P1 {name}: 3*(anchor positions per axis)^3 <= {c}^x for {xmin} <= x < 400", quiet)
        ok &= check(cert["part1"][name]["D"] == D and F(cert["part1"][name]["qstar"]) == F(1, 2 * D),
                    f"P1 {name}: D = 2*{DB}^2*{c}^2 = {D}, delta >= 1/(8D) = {1/(8*D):.4e}", quiet)
    p = cert["part1"]["eDelta"]; lam = F(p["lam"])
    K = max(F(3 * anchor_pos(x) ** 3) / lam ** x for x in range(2, 60))
    ok &= check(F(611, 601) ** 3 < lam, "P1 eDelta: anchor ratio decreasing beyond x = 60", quiet)
    rho = lam ** 2 * (E_HI * DB + K)
    ok &= check(rho == F(p["rho_exact"]), f"P1 eDelta: rho = lam^2 (e Delta_B + K) = {float(rho):.1f}, delta >= {float(1/(8*rho)):.4e}", quiet)
    return ok

# ------------------------------------------------------------------ certificate
def canon_t(v):
    r = (v[0] % 2, (v[1] + v[2]) % 2, 0); return tuple(r[c] - v[c] for c in range(3))
NBC = {}
def mnb(P):
    t = canon_t(P[0]); Pc = sh(P, t)
    if Pc not in NBC: NBC[Pc] = nbrs(Pc, mk_true, R=3)
    return [sh(Q, tuple(-x for x in t)) for Q in NBC[Pc]]
def tkey(v, par):
    t = canon_t(v[0]); return (sh(v, t), None if par is None else sh(par, t))
def kids(v, par, lex=False):
    nb = mnb(v)
    if par is None:
        return [Q for Q in nb if lexk(Q) > lexk(v)] if lex else nb
    ex = set(mnb(par)) | {par}
    return [Q for Q in nb if Q not in ex]

def certificate(cert, sup, rho_scale=F(1), y_scale=F(1), quiet=False):
    ok = True
    roots = {f"m{i}": (P, True) for i, P in enumerate(MREPS)}
    roots.update({f"a{i}": (P, False) for i, P in enumerate(AREPS)})
    rootch = {r: [tkey(Q, P) for Q in kids(P, None, lex)] for r, (P, lex) in roots.items()}
    slots = {}; st = [c for ch in rootch.values() for c in ch]
    while st:
        k = st.pop()
        if k in slots: continue
        slots[k] = [tkey(Q, k[0]) for Q in kids(k[0], k[1])]
        st.extend(c for c in slots[k] if c not in slots)
    ok &= check(len(slots) == cert["types"] and set(repr(k) for k in slots) == set(sup["y"]),
                f"C1 type tree: {len(slots)} types, same set as certifier's", quiet)
    K = sup["K"]; S = 1 << K; gam = F(sup["gamma"]); gn, gd = gam.numerator, gam.denominator
    y = {k: int(F(sup["y"][repr(k)]) * y_scale) for k in slots}
    def prod_up(ch):
        p = -(-S * gd // gn)
        for c in ch: p = -(-(p * (S + y[c])) // S)
        return p
    sup_ok = all(prod_up(ch) <= y[k] for k, ch in slots.items())
    ok &= check(sup_ok, f"C1 supersolution y >= x0 prod(1+y) at gamma = {gam} (exact integer arithmetic, 2^-{K} upward rounding)", quiet)
    if not sup_ok: return False
    Y = {r: F(prod_up(ch), S) for r, ch in rootch.items()}
    ok &= check(all(Y[r] == F(cert["Y"][r]) for r in Y), "C1 root constants Y agree with certificate", quiet)
    # series
    Ls = cert["Ls"]
    def mul(a, b):
        c = [0] * (Ls + 1)
        for i, ai in enumerate(a):
            if ai:
                for j in range(Ls + 1 - i):
                    if b[j]: c[i + j] += ai * b[j]
        return c
    def node(T, ch):
        p = [1] + [0] * Ls
        for c, m in Counter(ch).items():
            q = [1] + T[c][1:]
            for _ in range(m): p = mul(p, q)
        return [0] + p[:Ls]
    T = {k: [0, 1] + [0] * (Ls - 1) for k in slots}
    for _ in range(Ls): T = {k: node(T, ch) for k, ch in slots.items()}
    ser = {r: node(T, ch) for r, ch in rootch.items()}
    ok &= check(all(ser[r] == cert["series"][r] for r in ser), f"C2 rooted-count series to u = {Ls} agree", quiet)
    # assemble M exactly
    U, L2 = cert["U"], cert["L2"]; Dl = cert["Dl"]
    rho = F(cert["rho"]) * rho_scale; ri = 1 / rho; h = [F(x) for x in cert["h"]]
    SUBS = [tuple(J) for k in range(4) for J in itertools.combinations(range(3), k)]
    def coef(I, f):
        cx = F(1, 2) if 0 in I else F(f[0] + 10, 2); a, b = f[1] + 9, f[2] + 9
        cyz = 1 if (1 in I and 2 in I) else b if 1 in I else a if 2 in I else a * b + 1
        return cx * F(cyz, 2)
    def mono(J, f):
        r = 1
        for j in J: r *= f[j]
        return r
    def fm(u):
        a = 3 * u - 2
        return [(fx, min(a, 5 * u - 4 - fx), a) for fx in range(a + 1) if 5 * u - 4 - fx >= 0]
    def fp(u):
        a = 3 * u - 2
        return [(fx, min(a, 5 * u - 2 - fx), a) for fx in range(a + 1)]
    def tb(r, u):
        v = Y[r] * gam ** u
        return min(v, F(ser[r][u])) if u <= Ls else v
    P6 = lambda u: (3 * u + 8) ** 6
    th = gam * ri * F(P6(L2 + 2), P6(L2 + 1))
    if not th < 1: return check(False, "C3 tail ratio < 1", quiet)
    mro = [f"m{i}" for i in range(4)]; aro = [f"a{i}" for i in range(12)]
    Ym = sum(Y[r] for r in mro); Ya = max(Y[r] for r in aro)
    far = Ym * (gam * ri) ** (L2 + 1) * P6(L2 + 1) / (1 - th)
    fara = Ya * (gam * ri) ** (L2 + 1) * P6(L2 + 1) / (1 - th)
    Ta = {u: max(tb(r, u) for r in aro) for u in range(1, L2 + 1)}
    Tm = {u: sum(tb(r, u) for r in mro) for u in range(U + 1, L2 + 1)}
    sh_ = {i: {int(u): {tuple(map(int, e.split(","))): c for e, c in d.items()} for u, d in cert["shapes"][str(i)].items()} for i in range(4)}
    worst = F(0)
    for a, I in enumerate(SUBS):
        row = F(1) if a == 0 else F(0)
        for b, J in enumerate(SUBS):
            m = F(0)
            for i in range(4):
                for u in range(1, U + 1):
                    for f, c in sh_[i][u].items():
                        w = (coef(I, f) - (Dl if not I else 0)) * mono(J, f)
                        m += c * w * ri ** u
            for u in range(U + 1, L2 + 1):
                m += Tm[u] * max(coef(I, f) * mono(J, f) for f in fm(u)) * ri ** u
            m += far
            if a == 0:
                m += sum(Ta[u] * max(mono(J, f) for f in fp(u)) * ri ** u for u in range(1, L2 + 1)) + fara
            row += m * h[b]
        worst = max(worst, row / h[a])
        if row > h[a]: ok = False
    ok &= check(all(x > 0 for x in h) and worst <= 1,
                f"C3 coefficientwise certificate at rho = {rho} (max row ratio {float(worst):.6f})", quiet)
    q = 1 / (2 * rho)
    ok &= check(q == F(cert["qstar"]) and q / 4 == F(cert["delta_lower"]),
                f"C3 q* = 1/(2 rho) = {q}; delta >= q*/4 = {float(q/4):.6e} (1-e^(-4 delta) <= q*)", quiet)
    # C4 exact staggered initial-component constant C_3 = C1 + 27 * 8 * Hs * A4 * A3
    Hs = sum(h)
    hs_cap = (3 * (L2 + 1) + 8) ** 3
    ok &= check(Hs <= hs_cap and Hs * (3 * (L2 + 1) - 2) ** 3 <= P6(L2 + 1) and (L2 + 1) ** 4 <= P6(L2 + 1),
                "C4 global tail sufficiency H_s <= 251^3 proves poly6 tail bound dominates Hu(u), u^4, u^3 for all u >= L2 + 1", quiet)
    def tail_sum(wfun):
        s = F(0)
        for u in range(1, L2 + 1):
            s += Ta[u] * ri ** u * wfun(u)
        s += Ya * (gam * ri) ** (L2 + 1) * P6(L2 + 1) / (1 - th)
        return s
    PM = {J: {u: max(mono(J, f) for f in fp(u)) for u in range(1, L2 + 1)} for J in SUBS}
    C1 = tail_sum(lambda u: sum(h[b] * PM[J][u] for b, J in enumerate(SUBS)))
    A4 = tail_sum(lambda u: F(u) ** 4)
    A3 = tail_sum(lambda u: F(u) ** 3)
    C3 = C1 + 27 * 8 * Hs * A4 * A3
    if rho_scale == F(1) and y_scale == F(1):
        ok &= check(C3 == F(cert["C"]) and abs(float(C3) - cert["C_float"]) < 1e-12,
                    f"C4 exact staggered initial constant C_3 = {float(C3):.6f} matches cert['C']", quiet)
    return ok

def main():
    cert = json.load(open(sys.argv[1])); sup = json.load(open(sys.argv[2]))
    print("== real checks")
    geometry(cert); anchors(cert); shapes_check(cert); part1(cert, cert["Delta_B"]); certificate(cert, sup)
    real_fails = list(FAILS)
    print("== planted faults (each must FAIL)")
    pf = [("PF1 wrong Delta_B (270 instead of the certified value) in Part 1", lambda: part1(cert, cert["Delta_B"] - 1, quiet=True)),
          ("PF2a anchor range off by one in Part 1 (5(l+l')+1)", lambda: part1(cert, cert["Delta_B"], anchor_pos=lambda x: 10 * x + 3, quiet=True)),
          ("PF2c hat-box enlargement off by one in Part 2 (e+f+8)", lambda: geometry(cert, kbr=8, quiet=True)),
          ("PF3 wrong markable class (c by j odd)", lambda: geometry(cert, mk=mk_wrong, quiet=True) and shapes_check(cert, mk=mk_wrong, quiet=True)),
          ("PF4 supersolution y lowered 1%", lambda: certificate(cert, sup, y_scale=F(99, 100), quiet=True)),
          ("PF5 rho x 0.95 with the same h", lambda: certificate(cert, sup, rho_scale=F(95, 100), quiet=True)),
          ("PF6 withdrawn v2b rho (1423) fails fixed Dl-weighted check", lambda: certificate(dict(cert, rho="1423", qstar="1/2846", delta_lower="1/11384"), sup, quiet=True)),
          ("PF7 tampered staggered initial constant C_3 rejected", lambda: certificate(dict(cert, C="8", C_float=8.0), sup, quiet=True))]
    caught = True
    for name, fn in pf:
        n0 = len(FAILS); r = fn(); c = (r is False) or len(FAILS) > n0
        print(("CAUGHT " if c else "MISSED ") + name, flush=True); caught &= c
    if real_fails or not caught:
        print("VERIFIER STAGE 3B: FAILURES", real_fails); return 1
    print("VERIFIER STAGE 3B: ALL REAL CHECKS PASS, ALL PLANTED FAULTS CAUGHT"); return 0
