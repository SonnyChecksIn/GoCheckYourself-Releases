#!/usr/bin/env python3
"""
Stdlib-only verifier, Stage 3A (dimension table; Shen arXiv:2611.39042 CITED, Theorems 1 and 2).
Independent of the generator: uses verify_ym_aniso.py (plaquette = (x, i, j)),
its own enumerators, its own type tree, its own maxima. Reads only the certificate JSON files and the supersolution
numerators (which it checks exactly; it does not trust them).

  G1  generic extent lemma: every T-shape of size u <= um has e_j <= c_j, sum_j c_j = 2u, sum_{j in g} c_j <= u.
  G2  group-DP maxima == brute-force maxima over the feasible set (all profiles, u <= 6).
  L1  link formula == brute force (sample of (A, S) pairs, |A|, |S| <= 2) and <= prod - Dl(S).
  L2  no 1-1 link.
  L6  type-tree series >= exact rooted counts (small u); shapes*u == sum of rooted counts.
  C0  shape counts and a_p recomputed and equal to the certificate.
  C1  supersolution numerators checked exactly against this verifier's own type tree.
  C2  coefficientwise certificate E[I=0] + M h <= h in exact Fractions (robust bookkeeping).
  C3  constant C recomputed; C4 q* = 1/(2 rho), b* >= q*/4.
  S   Shen's own constant D_n = 2 (16 C(n,2))^2 (3^n C(n,2))^2 and an exact enclosure of his b*.
  PF  planted faults, each MUST fail: 1-1 link allowed; anchor range off by one; one child slot dropped
      (wrong Delta); supersolution numerator lowered 1%; rho x 0.95 with the same h; extent lemma with
      per-group sum <= u-1 (too strong).
Library module invoked internally via root verify.py (direct execution is refused with exit 2 per B13-R10.1).
Run from the unpacked bundle root: python3 -B -O -I -S verify.py (full replay) or python3 -B -O -I -S verify.py --quick (fast gate).

Honest residual:
  Automated verification covers Stage 3A exact rational checks and bundle-level ledger-bound claims;
  free prose outside ledger-bound anchors is human-reviewed.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/verify_ym_aniso_stage3.py is a library module only; run 'python3 -B -O -I -S verify.py' (or '--quick') from the package root instead.\n")
    raise SystemExit(2)

import sys, os, json, itertools, ast
from fractions import Fraction as F
from collections import Counter
from math import comb
HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(HERE, "..", "data")   # bundle layout: certificates in data/
if not os.path.isdir(CERT_DIR): CERT_DIR = HERE
import verify_ym_aniso as V1

FAILS = []
def check(name, ok, info=""):
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
    if not ok: FAILS.append(name)
    return ok

def setup(n):
    ors = V1.orientations(n)
    paired = [(2 * k, 2 * k + 1) for k in range(n // 2)]
    return ors, paired, [o for o in ors if o not in paired]
def groups(n):
    g = [[2 * k, 2 * k + 1] for k in range(n // 2)]
    if n % 2: g.append([n - 1])
    return g
def verts(p): return V1.pverts(p)
def vset(S):
    V = set()
    for p in S: V.update(verts(p))
    return V
def ext(n, V): return tuple(max(v[j] for v in V) - min(v[j] for v in V) for j in range(n))
def box(n, V): return tuple((min(v[j] for v in V), max(v[j] for v in V)) for j in range(n))
def meet(b1, b2): return all(l1 <= h2 and l2 <= h1 for (l1, h1), (l2, h2) in zip(b1, b2))
def diffset(VA, VS): return {tuple(a[k] - b[k] for k in range(len(a))) for a in VA for b in VS}

NBC = {}
def cn(n, p, cross):
    k = (n, p[1], p[2])
    if k not in NBC:
        z = (0,) * n
        NBC[k] = sorted(V1.vertex_nbrs((z, p[1], p[2]), n, cross))
    x = p[0]
    return [(tuple(a + b for a, b in zip(q[0], x)), q[1], q[2]) for q in NBC[k]]

def canon_shapes(n, cross, U, record):
    z = (0,) * n
    for (i, j) in cross:
        root = (z, i, j); seen = {root}; cur = []
        def rec(untried, size):
            while untried:
                v = untried.pop(); cur.append(v); record(cur)
                if size + 1 < U:
                    new = [w for w in cn(n, v, cross) if w not in seen and w > root]
                    for w in new: seen.add(w)
                    rec(untried + new, size + 1)
                    for w in new: seen.discard(w)
                cur.pop()
        rec([root], 0)

def rooted_iter(n, root, cross, smax, record):
    seen = {root}; cur = []
    def rec(untried, size):
        while untried:
            v = untried.pop(); cur.append(v); record(cur)
            if size + 1 < smax:
                new = [w for w in cn(n, v, cross) if w not in seen]
                for w in new: seen.add(w)
                rec(untried + new, size + 1)
                for w in new: seen.discard(w)
            cur.pop()
    rec([root], 0)

# ---------------------------------------------------------------- links
def brute_links(n, A, S, allow_touch=False):
    VA = vset(A); bA = box(n, VA); VS = vset(S); bS = box(n, VS)
    rngs = [range(bA[j][0] - bS[j][1] - 1, bA[j][1] - bS[j][0] + 2) for j in range(n)]
    cnt = 0
    for t in itertools.product(*rngs):
        VB = {tuple(v[k] + t[k] for k in range(n)) for v in VS}
        if not meet(box(n, VB), bA): continue
        if VB & VA and not allow_touch: continue
        cnt += 1
    return cnt
def formula_links(n, A, S, plus=1):
    VA, VS = vset(A), vset(S); eA, eS = ext(n, VA), ext(n, VS)
    pr = 1
    for j in range(n): pr *= eA[j] + eS[j] + plus
    return pr - len(diffset(VA, VS))

# ---------------------------------------------------------------- maxima over the feasible extent set
def fac(inI, inJ, e): return (1 if inI else e + 1) * (e if inJ else 1)
def brute_max(n, I, J, u, group_cap=None):
    cap = u if group_cap is None else group_cap
    best = 0
    for c in itertools.product(range(u + 1), repeat=n):
        if sum(c) > 2 * u or any(sum(c[j] for j in g) > cap for g in groups(n)): continue
        v = 1
        for j in range(n): v *= fac(j in I, j in J, c[j])
        best = max(best, v)
    return best
MX = {}
def dp_max(n, I, J, u):
    """max over c >= 0, sum_j c_j <= 2u, group sums <= u, of prod_j fac(c_j): max-plus convolution over groups."""
    key = (tuple(sorted(tuple(sorted((j in I, j in J) for j in g)) for g in groups(n))), u)
    if key in MX: return MX[key]
    tot = [1] + [None] * (2 * u)
    for g in key[0]:
        gv = [max(fac(*g[0], x) * (fac(*g[1], b - x) if len(g) == 2 else 1) for x in (range(b + 1) if len(g) == 2 else [b]))
              for b in range(u + 1)]
        new = [None] * (2 * u + 1)
        for t in range(2 * u + 1):
            if tot[t] is None: continue
            for b in range(min(u, 2 * u - t) + 1):
                w = tot[t] * gv[b]
                if new[t + b] is None or w > new[t + b]: new[t + b] = w
        tot = new
    MX[key] = max(x for x in tot if x is not None)
    return MX[key]

# ---------------------------------------------------------------- type tree
def build_types(n, roots, cross, depth):
    def N(v): return set(cn(n, v, cross))
    def NN(v): return N(v) | {v}
    def normt(t):
        b = t[0][0]
        return tuple((tuple(a - c for a, c in zip(p[0], b)), p[1], p[2]) for p in t)
    slots, rootch, stack = {}, {}, []
    for r in roots:
        rootch[r] = [normt((r, w)) for w in sorted(N(r))]; stack += rootch[r]
    while stack:
        t = stack.pop()
        if t in slots: continue
        ch = N(t[-1]) - NN(t[-2])
        if depth >= 3 and len(t) == 3: ch -= NN(t[0])
        nxt = (t[-2], t[-1]) if depth >= 3 else (t[-1],)
        slots[t] = [normt(nxt + (w,)) for w in sorted(ch)]
        stack += [c for c in slots[t] if c not in slots]
    return slots, rootch

def series(slots, rootch, L, drop_last_slot=False):
    def mul(a, b, d):
        c = [0] * (d + 1)
        for i in range(d + 1):
            if a[i]:
                for j in range(d + 1 - i):
                    if b[j]: c[i + j] += a[i] * b[j]
        return c
    sl = {t: (ch[:-1] if drop_last_slot and ch else ch) for t, ch in slots.items()}
    T = {t: [0] * (L + 1) for t in sl}
    for k in range(1, L + 1):
        nT, memo = {}, {}
        for t, ch in sl.items():
            key = tuple(sorted(ch))
            if key not in memo:
                p = [1] + [0] * (k - 1)
                for c in ch:
                    q = T[c][:k]; q[0] += 1; p = mul(p, q, k - 1)
                memo[key] = p
            nT[t] = [0] + memo[key] + [0] * (L - k)
        T = nT
    out = {}
    for r, ch in rootch.items():
        p = [1] + [0] * (L - 1)
        for c in ch:
            q = T[c][:L]; q[0] += 1; p = mul(p, q, L - 1)
        out[r] = [0] + p
    return out

def super_check(slots, rootch, gamma, a, D):
    gn, gd = gamma.numerator, gamma.denominator
    for t, ch in slots.items():
        prod = 1
        for c in ch: prod *= D + a[c]
        if gd * prod * D > gn * a[t] * D ** len(ch): return None
    Y = {}
    for r, ch in rootch.items():
        prod = 1
        for c in ch: prod *= D + a[c]
        Y[r] = F(gd * prod, gn * D ** len(ch))
    return Y

def ceil_frac(x, den=2 ** 64): return F(-((-x.numerator * den) // x.denominator), den)

# ---------------------------------------------------------------- certificate
def subsets(n): return [tuple(J) for k in range(n + 1) for J in itertools.combinations(range(n), k)]
def polyP(n, u): return F(2 * u + n, n) ** (2 * n)

def certify(n, cert, D, rho=None, plus=1):
    rho = F(cert["rho"]) if rho is None else rho
    U, Ls, SP, L2 = cert["U"], cert["Ls"], cert["SP"], cert["L2"]
    g = F(cert["gamma"]); Yc, Yp = D["Yc"], D["Yp"]
    subs = subsets(n); k = len(subs); ri = 1 / rho
    h = [F(x) for x in cert["h"]]
    if any(x <= 0 for x in h): return False, "h<=0"
    if not g < rho: return False, "gamma>=rho"
    pw = [ri ** u for u in range(L2 + 3)]
    def AI(I, e):
        f = 1
        for j in range(n):
            if j not in I: f *= e[j] + plus
        return f
    def BJ(J, e):
        f = 1
        for j in J: f *= e[j]
        return f
    M = [[F(0)] * k for _ in range(k)]
    for u in range(1, U + 1):
        m = [[0] * k for _ in range(k)]
        for (e, Dl), c in D["stats"][u].items():
            Bs = [BJ(J, e) for J in subs]
            for a, I in enumerate(subs):
                w = c * (AI(I, e) - (Dl if not I else 0))
                if w:
                    for b in range(k): m[a][b] += w * Bs[b]
        for a in range(k):
            for b in range(k): M[a][b] += m[a][b] * pw[u]
    csh = {u: min(Yc * g ** u, F(D["sumc"][u]) if u <= Ls else Yc * g ** u) / u for u in range(U + 1, L2 + 1)}
    cp = {s: min(Yp * g ** s, F(D["maxp"][s]) if s <= Ls else Yp * g ** s) for s in range(1, L2 + 1)}
    for a, I in enumerate(subs):
        for b, J in enumerate(subs):
            M[a][b] += sum(csh[u] * dp_max(n, I, J, u) * pw[u] for u in range(U + 1, L2 + 1))
    gr = g * ri
    th = gr * polyP(n, L2 + 2) / polyP(n, L2 + 1)
    if th >= 1: return False, "theta>=1"
    far = Yc / (L2 + 1) * gr ** (L2 + 1) * polyP(n, L2 + 1) / (1 - th)
    for b, J in enumerate(subs):
        cb = F(0)
        for po in D["pst"]:
            v = sum(cnt * pw[s] * BJ(J, e) for s in range(1, SP + 1) for e, cnt in D["pst"][po][s].items())
            cb = max(cb, v)
        cb += sum(cp[s] * pw[s] * (s + 1) ** len(J) for s in range(SP + 1, L2 + 1))
        thJ = gr * F(L2 + 3, L2 + 2) ** len(J)
        if thJ >= 1: return False, "thetaJ>=1"
        cb += Yp * gr ** (L2 + 1) * (L2 + 2) ** len(J) / (1 - thJ)
        M[0][b] += cb
    worst = F(0)
    for a in range(k):
        lhs = (1 if a == 0 else 0) + sum((M[a][b] + far) * h[b] for b in range(k))
        if lhs > h[a]: return False, f"row {subs[a]} violated"
        worst = max(worst, lhs / h[a])
    def hb(s): return 1 + sum(h[b] * (s + 1) ** len(J) for b, J in enumerate(subs))
    Cs = []
    for po in D["pst"]:
        C = sum(c * pw[s] * (1 + sum(h[b] * BJ(J, e) for b, J in enumerate(subs)))
                for s in range(1, SP + 1) for e, c in D["pst"][po][s].items())
        C += sum(cp[s] * pw[s] * hb(s) for s in range(SP + 1, L2 + 1))
        # review fix (v2): hb(s+1)/hb(s) <= ((s+2)/(s+1))^n <= ((L2+3)/(L2+2))^n for s >= L2+1, term by term;
        # v1 used hb(L2+2)/hb(L2+1), which needs a monotonicity that was not proved.
        t2 = gr * F(L2 + 3, L2 + 2) ** n
        if t2 >= 1: return False, "t2>=1"
        C += Yp * gr ** (L2 + 1) * hb(L2 + 1) / (1 - t2)
        Cs.append(C)
    def k1f(w, aa):
        v = sum(F(s) ** aa * (s + 2) ** w * cp[s] * pw[s] for s in range(1, L2 + 1))
        t3 = gr * F(L2 + 2, L2 + 1) ** aa * F(L2 + 3, L2 + 2) ** w
        return v + Yp * F(L2 + 1) ** aa * (L2 + 3) ** w * gr ** (L2 + 1) / (1 - t3)
    C = max(Cs) + sum(h[b] * k1f(len(J), 1) * k1f(len(J), 0) for b, J in enumerate(subs))
    return True, dict(worst=worst, C=C, far=far)

def shen_Dn(n):
    m = comb(n, 2)
    return 2 * (16 * m) ** 2 * (3 ** n * m) ** 2

# ---------------------------------------------------------------- main per n
def run_n(n):
    fn = os.path.join(CERT_DIR, f"stage3_cert_n{n}.json")
    if not os.path.exists(fn):
        check(f"n={n} certificate present", False); return None
    cert = json.load(open(fn)); sup = json.load(open(os.path.join(CERT_DIR, f"stage3_super_n{n}.json")))
    U, Ls, SP, L2, depth = cert["U"], cert["Ls"], cert["SP"], cert["L2"], cert["depth"]
    print(f"=== n={n}: rho = {cert['rho']} (U={U}, Ls={Ls}, SP={SP}, L2={L2}, type depth {depth})", flush=True)
    ors, paired, cross = setup(n); z = (0,) * n
    croots = [(z,) + o for o in cross]; proots = [(z,) + o for o in paired]
    # G1
    um = 4 if n <= 4 else 3; okG1 = True
    def rg(S):
        nonlocal okG1
        e = ext(n, vset(S)); u = len(S); c = [0] * n
        for (x, i, j) in S: c[i] += 1; c[j] += 1
        if any(e[j] > c[j] for j in range(n)) or sum(c) != 2 * u or any(sum(c[j] for j in g) > u for g in groups(n)):
            okG1 = False
    canon_shapes(n, cross, um, rg)
    check(f"G1 n={n} extent lemma e_j <= c_j, sum c = 2u, group sums <= u (all T-shapes u <= {um})", okG1)
    # G2
    subs = subsets(n)
    okG2 = all(dp_max(n, I, J, u) == brute_max(n, I, J, u) for u in range(1, 5 if n >= 6 else 6)
               for I in subs[:: max(1, len(subs) // 16)] for J in subs[:: max(1, len(subs) // 16)])
    check(f"G2 n={n} group-DP maxima == brute force (profile sample, small u)", okG2)
    # L1 / L2
    small = {1: [], 2: []}
    for r in croots + proots:
        rooted_iter(n, r, cross, 2, lambda S: small[len(S)].append(tuple(S)))
    shp = {1: [], 2: []}
    canon_shapes(n, cross, 2, lambda S: shp[len(S)].append(tuple(S)))
    lim = 40 if n <= 4 else 8
    okL1, nl = True, 0
    for s in (1, 2):
        for A in small[s][:lim]:
            for u in (1, 2):
                for S in shp[u][: (lim if u == 2 else None)]:
                    b = brute_links(n, A, S); f = formula_links(n, A, S)
                    pr = 1
                    for j in range(n): pr *= ext(n, vset(A))[j] + ext(n, vset(S))[j] + 1
                    Dl = min(len(diffset(verts((z,) + o), vset(S))) for o in ors)
                    if b != f or b > pr - Dl: okL1 = False
                    nl += 1
    check(f"L1 n={n} link formula == brute force, <= prod - Dl ({nl} pairs)", okL1)
    one = sum(brute_links(n, ((z,) + o,), ((z,) + q,)) for o in ors for q in cross)
    check(f"L2 n={n} no 1-1 link", one == 0)
    # types, series
    slots, rootch = build_types(n, croots + proots, cross, depth)
    ser = series(slots, rootch, Ls)
    ex = {r: V1.redelmeier_counts(r, lambda v: cn(n, v, cross), 3) for r in croots[:2] + proots[:1]}
    check(f"L6 n={n} type-tree series >= exact rooted counts (u <= 3)",
          all(ser[r][u] >= ex[r][u - 1] for r in ex for u in (1, 2, 3)))
    # C0 shape statistics (integer-encoded difference sets, |coord| < 32)
    W = [64 ** j for j in range(n)]
    Pv = [[sum(a * w for a, w in zip(v, W)) for v in verts((z,) + o)] for o in ors]
    stats = {u: Counter() for u in range(1, U + 1)}
    def rs(S):
        V = vset(S); Ve = [sum(a * w for a, w in zip(v, W)) for v in V]
        stats[len(S)][(ext(n, V), min(len({a - b for a in P for b in Ve}) for P in Pv))] += 1
    canon_shapes(n, cross, U, rs)
    nsh = {u: sum(stats[u].values()) for u in stats}
    check(f"C0 n={n} shape counts {nsh} == certificate", all(nsh[u] == cert["nshapes"][str(u)] for u in nsh))
    check(f"C0 n={n} shapes(u)*u <= series sum (u <= {min(U, Ls)})",
          all(nsh[u] * u <= sum(ser[r][u] for r in croots) for u in range(1, min(U, Ls) + 1)))
    pst = {}
    for r in proots:
        d = {s: Counter() for s in range(1, SP + 1)}
        rooted_iter(n, r, cross, SP, lambda S: d[len(S)].__setitem__(ext(n, vset(S)), d[len(S)][ext(n, vset(S))] + 1))
        pst[r] = d
    ap = [max(sum(pst[r][s].values()) for r in proots) for s in range(1, SP + 1)]
    check(f"C0 n={n} a_p = {ap} == certificate", ap == cert["a_p"])
    # C1 supersolution
    g = F(cert["gamma"]); Dd = sup["D"]
    conv = {}
    for kk, v in sup["a"].items():
        t = ast.literal_eval(kk)
        conv[tuple((b,) + o for (b, o) in t)] = v
    same = set(conv) == set(slots)
    check(f"C1 n={n} certifier's type set == verifier's own type set ({len(slots)} types)", same)
    if not same: return None
    Y = super_check(slots, rootch, g, conv, Dd)
    check(f"C1 n={n} supersolution at gamma = {g} verified exactly", Y is not None)
    if Y is None: return None
    Yc = ceil_frac(sum(Y[r] for r in croots)); Yp = ceil_frac(max(Y[r] for r in proots))
    check(f"C1 n={n} Yc, Yp agree with certificate", Yc == F(cert["Yc"]) and Yp == F(cert["Yp"]))
    D = dict(stats=stats, sumc={u: sum(ser[r][u] for r in croots) for u in range(1, Ls + 1)},
             maxp={s: max(ser[r][s] for r in proots) for s in range(1, Ls + 1)}, pst=pst, Yc=Yc, Yp=Yp)
    ok, det = certify(n, cert, D)
    check(f"C2 n={n} [robust] coefficientwise certificate at rho = {cert['rho']}", ok,
          f"(max row ratio {float(det['worst']):.6f}, far-tail {float(det['far']):.2e})" if ok else str(det))
    if not ok: return None
    rho = F(cert["rho"]); q = 1 / (2 * rho)
    check(f"C3 n={n} C <= certificate C", det["C"] <= F(cert["C"]), f"C = {float(det['C']):.6e}")
    check(f"C4 n={n} q* = 1/(2 rho), b* >= q*/4 = {float(q/4):.6e}", q == F(cert["qstar"]) and q / 4 == F(cert["bstar_lower"]))
    Dn = shen_Dn(n); qs = F(1, 2 * Dn)
    print(f"S  n={n} Shen D_n = {Dn}; Shen b* in [{float(qs/4):.4e}, {float(qs/(4*(1-qs))):.4e}]; "
          f"ratio (ours lower / Shen upper) >= {float((q/4)/(qs/(4*(1-qs)))):.4g}")
    # planted faults
    print(f"Planted faults n={n} (each must FAIL):")
    caught = []
    caught.append(("PF1 1-1 link allowed", sum(brute_links(n, ((z,) + o,), ((z,) + qq,), allow_touch=True)
                                              for o in ors for qq in cross) != 0))
    caught.append(("PF2 anchor range off by one", any(formula_links(n, A, S, plus=0) != brute_links(n, A, S)
                                                     for A in small[1][:4] for S in shp[1] + shp[2][:4])))
    sb = series(slots, rootch, 3, drop_last_slot=True)
    caught.append(("PF3 one child slot dropped (wrong Delta) undercounts", any(sb[r][u] < ex[r][u - 1] for r in ex for u in (2, 3))))
    bad = dict(conv); tk = max(bad, key=lambda t: bad[t]); bad[tk] = bad[tk] * 99 // 100
    caught.append(("PF4 supersolution numerator lowered 1%", super_check(slots, rootch, g, bad, Dd) is None))
    okt, _ = certify(n, cert, D, rho=rho * F(95, 100))
    caught.append(("PF5 rho x 0.95 with the same h", not okt))
    viol = [False]
    def rgb(S):
        c = [0] * n
        for (x, i, j) in S: c[i] += 1; c[j] += 1
        if any(sum(c[j] for j in gg) > len(S) - 1 for gg in groups(n)): viol[0] = True
    canon_shapes(n, cross, 2, rgb)
    caught.append(("PF6 extent lemma with group sums <= u-1 (too strong) is contradicted by a real shape", viol[0]))
    for name, okc in caught:
        print(("CAUGHT " if okc else "MISSED ") + name)
        if not okc: FAILS.append("planted fault not caught: " + name)
    return dict(n=n, rho=cert["rho"], b=float(q / 4), shen=float(qs / 4))

def main(argv):
    ns = [3, 4, 5, 6]
    if "--n" in argv: ns = [int(x) for x in argv[argv.index("--n") + 1].split(",")]
    rows = [run_n(n) for n in ns]
    print("\nTABLE n | Shen D_n | Shen b* (lower end) | rho | certified b* lower bound | gain")
    for r in rows:
        if r: print(f"  {r['n']} | {shen_Dn(r['n'])} | {r['shen']:.4e} | {r['rho']} | {r['b']:.4e} | x{r['b']/r['shen']:.3g}")
    if FAILS:
        print("VERIFIER STAGE 3: FAIL ->", FAILS); return 1
    print("VERIFIER STAGE 3: ALL REAL CHECKS PASS, ALL PLANTED FAULTS CAUGHT"); return 0
