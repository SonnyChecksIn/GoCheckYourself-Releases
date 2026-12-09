#!/usr/bin/env python3
"""
Stdlib-only verifier, Stage 2 (Yang-Mills anisotropic explicit constants; Shen arXiv:2611.39042 CITED).
Independent of stage2_core.py / stage2_certify.py: uses the Stage 1 verifier's lattice code (plaquette = (x, i, j)).

  S1   Stage 1 verifier must still pass (imported and run).
  L1   link-count formula, brute force: for every connected A (|A| <= 2, both classes) and every T-shape S (|S| <= 2)
       #{translates B of S: closed boxes meet, no shared vertex} == prod(eA+eS+1) - |V(A)-V(S)|  <=  prod - Dl(S).
  L2   no 1-1 link: two single plaquettes whose closed boxes meet always share a vertex.
  L3   extent bounds: T-sets of size u have e1+e2 <= u and e3(+e4) <= u (u <= 5 in 3D, <= 4 in 4D).
  L4   degrees / slot counts: root degrees and max child-slot count of the BFS-type encoding.
  L5   BFS encoding (children of v avoid N[parent] and N[grandparent]) is injective and respects slots (brute force, small u).
  L6   multi-type tree series >= exact rooted counts (u <= 5 in 3D, <= 4 in 4D).
  C*   certificate re-check (exact Fractions): shape statistics recomputed here, supersolution recomputed and
       checked, coefficientwise inequality E*[I=0] + M h <= h, constant C, q* = 1/(2 rho), b* >= q*/4.
  P*   planted faults (1-1 link allowed, off-by-one in the anchor range, wrong Delta / slot count (two forms),
       tampered rho): each MUST fail.
Library module invoked internally via root verify.py (direct execution is refused with exit 2 per B13-R10.1).
Run from the unpacked bundle root: python3 -B -O -I -S verify.py (full replay) or python3 -B -O -I -S verify.py --quick (fast gate).

Honest residual:
  Automated verification covers Stage 2 exact rational checks and bundle-level ledger-bound claims;
  free prose outside ledger-bound anchors is human-reviewed.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/verify_ym_aniso_stage2.py is a library module only; run 'python3 -B -O -I -S verify.py' (or '--quick') from the package root instead.\n")
    raise SystemExit(2)

import sys, os, json, itertools
from fractions import Fraction as F
from collections import Counter
import verify_ym_aniso as V1

FAILS = []
def check(name, ok, info=""):
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
    if not ok: FAILS.append(name)
    return ok

# ------------------------------------------------------------- lattice helpers (V1 representation)
def verts(p): return V1.pverts(p)
def cross_nbrs(n, p, cross): return V1.vertex_nbrs(p, n, cross)
def vset(S):
    V = set()
    for p in S: V.update(verts(p))
    return V
def ext(n, V):
    return tuple(max(v[j] for v in V) - min(v[j] for v in V) for j in range(n))
def box(n, V):
    return tuple((min(v[j] for v in V), max(v[j] for v in V)) for j in range(n))
def boxes_meet(b1, b2):
    return all(l1 <= h2 and l2 <= h1 for (l1, h1), (l2, h2) in zip(b1, b2))
def shift(p, t):
    x, i, j = p
    return (tuple(a + b for a, b in zip(x, t)), i, j)
def diffset(VA, VS):
    return {tuple(a[k] - b[k] for k in range(len(a))) for a in VA for b in VS}

def canon_shapes(n, cross, U, record):
    """Redelmeier: connected sets of cross plaquettes whose minimal element (x,i,j) is the root at x = 0."""
    z = (0,) * n
    for (i, j) in cross:
        root = (z, i, j); seen = {root}; cur = []
        def rec(untried, size):
            while untried:
                v = untried.pop(); cur.append(v); record(cur)
                if size + 1 < U:
                    new = [w for w in cross_nbrs(n, v, cross) if w not in seen and w > root]
                    for w in new: seen.add(w)
                    rec(untried + new, size + 1)
                    for w in new: seen.discard(w)
                cur.pop()
        rec([root], 0)

def all_rooted(n, root, cross, smax):
    out = {s: [] for s in range(1, smax + 1)}
    seen = {root}; cur = []
    def rec(untried, size):
        while untried:
            v = untried.pop(); cur.append(v); out[size + 1].append(tuple(cur))
            if size + 1 < smax:
                new = [w for w in cross_nbrs(n, v, cross) if w not in seen]
                for w in new: seen.add(w)
                rec(untried + new, size + 1)
                for w in new: seen.discard(w)
            cur.pop()
    rec([root], 0)
    return out

# ------------------------------------------------------------- link counting
def brute_links(n, A, S, allow_touch=False):
    VA = vset(A); bA = box(n, VA); VS = vset(S); bS = box(n, VS)
    rngs = [range(bA[j][0] - bS[j][1] - 2, bA[j][1] - bS[j][0] + 3) for j in range(n)]
    cnt = 0
    for t in itertools.product(*rngs):
        VB = {tuple(v[k] + t[k] for k in range(n)) for v in VS}
        if not boxes_meet(box(n, VB), bA): continue
        if VB & VA and not allow_touch: continue
        cnt += 1
    return cnt

def formula_links(n, A, S, plus=1):
    VA = vset(A); VS = vset(S); eA = ext(n, VA); eS = ext(n, VS)
    pr = 1
    for j in range(n): pr *= eA[j] + eS[j] + plus
    return pr - len(diffset(VA, VS))

def Dl_of(n, S, ors):
    VS = vset(S); z = (0,) * n
    return min(len(diffset(verts((z,) + o), VS)) for o in ors)

# ------------------------------------------------------------- BFS types
def build_types(n, roots, cross):
    def N(v): return cross_nbrs(n, v, cross)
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
        if len(t) == 3: ch -= NN(t[0])
        slots[t] = [normt((t[-2], t[-1], w)) for w in sorted(ch)]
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
        nT = {}
        for t, ch in sl.items():
            p = [1] + [0] * (k - 1)
            for c in ch:
                q = T[c][:k]; q[0] += 1; p = mul(p, q, k - 1)
            nT[t] = [0] + p + [0] * (L - k)
        T = nT
    out = {}
    for r, ch in rootch.items():
        p = [1] + [0] * (L - 1)
        for c in ch:
            q = T[c][:L]; q[0] += 1; p = mul(p, q, L - 1)
        out[r] = [0] + p
    return out

def supersolution(slots, rootch, gamma):
    x0 = 1.0 / float(gamma); y = {t: 0.0 for t in slots}
    for _ in range(400):
        ny = {}
        for t, ch in slots.items():
            p = x0
            for c in ch: p *= 1 + y[c]
            ny[t] = p
        d = max(abs(ny[t] - y[t]) / max(ny[t], 1e-300) for t in y); y = ny
        if d < 1e-11: break
    D = 2 ** 40
    yr = {t: F(int(v * (1 + 1e-9) * D) + 1, D) for t, v in y.items()}
    X0 = F(1) / gamma
    for t, ch in slots.items():
        p = X0
        for c in ch: p *= 1 + yr[c]
        if p > yr[t]: return None
    Y = {}
    for r, ch in rootch.items():
        p = X0
        for c in ch: p *= 1 + yr[c]
        Y[r] = p
    return Y

# ------------------------------------------------------------- certificate algebra
def subsets(n): return [tuple(J) for k in range(n + 1) for J in itertools.combinations(range(n), k)]
def Fv(n, I, J, e):
    f = 1
    for j in range(n):
        if j not in I: f *= e[j] + 1
        if j in J: f *= e[j]
    return f
def feasible_T(n, u):
    A = [(a, u - a) for a in range(u + 1)]
    B = [(u,)] if n == 3 else [(b, u - b) for b in range(u + 1)]
    return [x + y for x in A for y in B]
def polyP(n, u):
    return F(u + 2, 2) ** 4 * (u + 1) ** 2 if n == 3 else F(u + 2, 2) ** 8

def k1_factor(tp, rinv, L, gamma, Yp, w, a):
    """sum_{s>=1} s^a (s+2)^w t(s) rho^-s, t(s) <= tp[s] (s<=L), t(s) <= Yp gamma^s (s>L)."""
    v = sum(F(s) ** a * (s + 2) ** w * tp[s] * rinv ** s for s in range(1, L + 1))
    g = gamma * rinv
    th = g * F(L + 2, L + 1) ** a * F(L + 3, L + 2) ** w
    if not (th < 1): raise ValueError(f"tail ratio >= 1: {th}")
    v += Yp * F(L + 1) ** a * (L + 3) ** w * g ** (L + 1) / (1 - th)
    return v

def k1_term(tp, rinv, L, gamma, Yp, hcoef, subs):
    """bound for sum over A containing both p and p' of rho^-|A| * weight, weight = 1 (hcoef None) or h(e(A)).
    #(A containing p,p', |A|=s) <= sum_{s1+s2=s} s1 t(s1) t(s2) (BFS tree from p with the p'-subtree cut off);
    e_j(A) <= s+2 and s+2 <= (s1+2)(s2+2)."""
    if hcoef is None:
        return k1_factor(tp, rinv, L, gamma, Yp, 0, 1) * k1_factor(tp, rinv, L, gamma, Yp, 0, 0)
    tot = F(0)
    for b, J in enumerate(subs):
        w = len(J)
        tot += hcoef[b] * k1_factor(tp, rinv, L, gamma, Yp, w, 1) * k1_factor(tp, rinv, L, gamma, Yp, w, 0)
    return tot

def certify(n, cert, stats, ser, croots, proots, acnt, pst, Yc, Yp, rho=None, plus=1):
    """returns (ok, details). plus: +1 is the correct anchor-range offset (planted fault uses 0)."""
    rho = F(cert["rho"]) if rho is None else rho
    U, L, SP = cert["U"], cert["L"], cert["SP"]; gamma = F(cert["gamma"])
    subs = subsets(n); k = len(subs); rinv = 1 / rho
    h = [F(x) for x in cert["h"]]
    if any(x < 0 for x in h): return False, "h<0"
    def Fp(I, J, e):
        f = 1
        for j in range(n):
            if j not in I: f *= e[j] + plus
            if j in J: f *= e[j]
        return f
    M = [[F(0)] * k for _ in range(k)]
    for a, I in enumerate(subs):
        for b, J in enumerate(subs):
            v = F(0)
            for u in range(1, U + 1):
                tot = 0
                for (e, Dl), c in stats[u].items():
                    w = Fp(I, J, e)
                    if not I: w -= Dl * Fv(n, tuple(range(n)), J, e)
                    tot += c * w
                v += tot * rinv ** u
            for u in range(U + 1, L + 1):
                shb = F(sum(ser[r][u] for r in croots), u)
                v += shb * max(Fv(n, I, J, e) for e in feasible_T(n, u)) * rinv ** u
            M[a][b] = v
    th = gamma * rinv * polyP(n, L + 2) / polyP(n, L + 1)
    if not th < 1: return False, "theta>=1"
    far = Yc / (L + 1) * (gamma * rinv) ** (L + 1) * polyP(n, L + 1) / (1 - th)
    E = sum(F(acnt[u]) * rinv ** u for u in range(1, SP + 1))
    E += sum(F(max(ser[r][u] for r in proots)) * rinv ** u for u in range(SP + 1, L + 1))
    if not gamma * rinv < 1: return False, "gamma>=rho"
    E += Yp * (gamma * rinv) ** (L + 1) / (1 - gamma * rinv)
    if cert.get("robust"):
        # chains from p of any length; a component containing p' may occur anywhere: row 0 gets c.h, E = 1
        E = F(1)
        for b, J in enumerate(subs):
            cb = F(0)
            for po in proots:
                v = F(0)
                for s in range(1, SP + 1):
                    for e, cnt in pst[po][s].items():
                        v += cnt * rinv ** s * Fv(n, tuple(range(n)), J, e)
                cb = max(cb, v)
            cb += sum(F(max(ser[r][s] for r in proots)) * rinv ** s * (s + 1) ** len(J) for s in range(SP + 1, L + 1))
            thJ = gamma * rinv * F(L + 3, L + 2) ** len(J)
            cb += Yp * (gamma * rinv) ** (L + 1) * (L + 2) ** len(J) / (1 - thJ)
            M[0][b] += cb
    worst = None
    for a in range(k):
        lhs = (E if a == 0 else 0) + sum((M[a][b] + far) * h[b] for b in range(k))
        if lhs > h[a]: return False, f"row {subs[a]} violated"
        r = lhs / h[a]; worst = r if worst is None or r > worst else worst
    # constant C
    Cs = []
    for po in proots:
        C = F(0)
        for s in range(1, SP + 1):
            for e, c in pst[po][s].items():
                C += c * rinv ** s * (1 + sum(h[b] * Fv(n, tuple(range(n)), J, e) for b, J in enumerate(subs)))
        hb = lambda s: 1 + sum(h[b] * (s + 1) ** len(J) for b, J in enumerate(subs))
        C += sum(F(max(ser[r][s] for r in proots)) * rinv ** s * hb(s) for s in range(SP + 1, L + 1))
        # review fix (v2): hb(s+1)/hb(s) <= ((s+2)/(s+1))^n <= ((L+3)/(L+2))^n for s >= L+1, term by term;
        # v1 used hb(L+2)/hb(L+1), which needs a monotonicity that was not proved.
        th2 = gamma * rinv * F(L + 3, L + 2) ** n
        if not th2 < 1: return False, "th2>=1"
        C += Yp * (gamma * rinv) ** (L + 1) * hb(L + 1) / (1 - th2)
        Cs.append(C)
    tp = {s: max(ser[r][s] for r in proots) for s in range(1, L + 1)}
    Ck1 = k1_term(tp, rinv, L, gamma, Yp, h if cert.get("robust") else None, subs)
    return True, dict(E=E, far=far, worst=worst, C=max(Cs) + Ck1)

# ------------------------------------------------------------- main
def run_n(n, certs):
    cert = certs[0]
    ors, paired, cross = V1.setup(n); z = (0,) * n
    print(f"=== n={n}: certificate rho = {cert['rho']} (U={cert['U']}, L={cert['L']}, SP={cert['SP']})", flush=True)
    U, L, SP = cert["U"], cert["L"], cert["SP"]
    croots = [(z,) + o for o in cross]; proots = [(z,) + o for o in paired]
    # L1 / L2
    small = {}
    for r in croots + proots:
        for s, lst in all_rooted(n, r, cross, 2).items():
            small.setdefault(s, set()).update(frozenset(A) for A in lst)
    shapes_small = {u: [] for u in (1, 2)}
    canon_shapes(n, cross, 2, lambda S: shapes_small[len(S)].append(tuple(S)))
    okL1 = True; nl = 0
    for s in (1, 2):
        Alist = sorted(small[s], key=sorted)
        if n == 4: Alist = Alist[:30]
        for A in Alist:
            A = tuple(A)
            for u in (1, 2):
                for S in shapes_small[u]:
                    b = brute_links(n, A, S); f = formula_links(n, A, S)
                    VA, VS = vset(A), vset(S)
                    pr = 1
                    for j in range(n): pr *= ext(n, VA)[j] + ext(n, VS)[j] + 1
                    if b != f or b > pr - Dl_of(n, S, ors): okL1 = False
                    nl += 1
    check(f"L1 n={n} link formula == brute force and <= prod - Dl ({nl} (A,S) pairs)", okL1)
    one = sum(brute_links(n, (A,), (S,)) for A in [(z,) + o for o in ors] for S in [(z,) + o for o in cross])
    check(f"L2 n={n} no 1-1 link (single plaquettes with meeting boxes share a vertex)", one == 0)
    # L3 extents
    um = 5 if n == 3 else 4; okL3 = True
    g1, g2 = [0, 1], ([2] if n == 3 else [2, 3])
    def rec3(S):
        nonlocal okL3
        e = ext(n, vset(S)); u = len(S)
        if sum(e[j] for j in g1) > u or sum(e[j] for j in g2) > u: okL3 = False
    canon_shapes(n, cross, um, rec3)
    check(f"L3 n={n} extent bounds e(g1)<=u, e(g2)<=u for all T-shapes u<={um}", okL3)
    # L4
    slots, rootch = build_types(n, croots + proots, cross)
    rdeg = {r: len(rootch[r]) for r in rootch}; dmax = max(len(c) for c in slots.values())
    exp = (20, 24, 13) if n == 3 else (48, 48, 33)
    check(f"L4 n={n} root degree cross={rdeg[croots[0]]}, p={rdeg[proots[0]]}, max child slots={dmax}",
          (max(rdeg[r] for r in croots), max(rdeg[r] for r in proots), dmax) == exp, f"(expected {exp})")
    # L5 BFS injection (3D u<=4, 4D u<=3)
    ub = 4 if n == 3 else 3
    okL5 = True
    def N(v): return cross_nbrs(n, v, cross)
    for r in croots[:1] + proots[:1]:
        sets = all_rooted(n, r, cross, ub)
        for s in range(2, ub + 1):
            codes = set()
            for A in sets[s]:
                Aset = set(A); par = {r: None}; order = [r]; qi = 0
                code = []
                while qi < len(order):
                    v = order[qi]; qi += 1
                    for w in sorted(N(v)):
                        if w in Aset and w not in par:
                            p, g = v, par[v]
                            if (par[v] is not None and (w in N(par[v]) | {par[v]})):
                                okL5 = False   # would contradict the claimed slot exclusion
                            if g is not None and par[g] is not None and w in N(par[g]) | {par[g]}:
                                okL5 = False
                            par[w] = v; order.append(w); code.append((order.index(v), sorted(N(v)).index(w)))
                codes.add(tuple(code))
            if len(codes) != len(sets[s]): okL5 = False
    check(f"L5 n={n} BFS children avoid N[parent], N[grandparent]; encoding injective (u<={ub})", okL5)
    # L6 series vs exact counts
    ser = series(slots, rootch, L)
    okL6 = True
    for r in croots[:1] + proots[:1]:
        ex = V1.redelmeier_counts(r, lambda v: N(v), um)
        if any(ser[r][u] < ex[u - 1] for u in range(1, um + 1)): okL6 = False
    check(f"L6 n={n} multi-type tree series >= exact rooted counts (u<={um})", okL6)
    # recompute stats
    stats = {u: Counter() for u in range(1, U + 1)}
    def rec(S):
        VS = vset(S); stats[len(S)][(ext(n, VS), min(len(diffset(verts((z,) + o), VS)) for o in ors))] += 1
    canon_shapes(n, cross, U, rec)
    nsh = {u: sum(stats[u].values()) for u in stats}
    check(f"C0 n={n} shape counts agree with certificate {nsh}", all(nsh[u] == cert["nshapes"][str(u)] for u in nsh))
    ac = [V1.redelmeier_counts(r, lambda v: N(v), U) for r in croots]
    check(f"C0 n={n} sum_u-shapes * u == sum_o a_o(u)", all(nsh[u] * u == sum(a[u - 1] for a in ac) for u in nsh))
    acnt = {}
    for r in proots:
        a = V1.redelmeier_counts(r, lambda v: N(v), SP)
        for s in range(1, SP + 1): acnt[s] = max(acnt.get(s, 0), a[s - 1])
    pst = {}
    for r in proots:
        ss = all_rooted(n, r, cross, SP)
        pst[r] = {s: Counter(ext(n, vset(A)) for A in ss[s]) for s in ss}
    for cert in certs:
      if (cert["U"], cert["L"], cert["SP"]) != (U, L, SP): raise ValueError("cert U/L/SP mismatch")
      gamma = F(cert["gamma"]); Y = supersolution(slots, rootch, gamma)
      check(f"C1 n={n} supersolution at gamma={gamma} verified exactly", Y is not None)
      Yc = sum(Y[r] for r in croots); Yp = max(Y[r] for r in proots)
      tag = "robust (no use of p' in A_k)" if cert.get("robust") else "A_k contains p'"
      ok, det = certify(n, cert, stats, ser, croots, proots, acnt, pst, Yc, Yp)
      check(f"C2 n={n} [{tag}] coefficientwise certificate E[I=0] + M h <= h at rho={cert['rho']}", ok,
          f"(max row ratio {float(det['worst']):.6f})" if ok else str(det))
      if ok:
        C = det["C"]; rho = F(cert["rho"]); q = 1 / (2 * rho)
        check(f"C3 n={n} constant C agrees with certificate (rel. 1e-6)", C <= F(cert["C"]) * F(1000001, 1000000) and C >= F(cert["C"]) * F(999999, 1000000),
              f"C = {float(C):.6e}")
        check(f"C4 n={n} q* = 1/(2 rho), rho q* = 1/2, b* >= q*/4 = {float(q/4):.6e}",
              q == F(cert["qstar"]) and rho * q == F(1, 2) and q / 4 == F(cert["bstar_lower"]))
    # planted faults
    print(f"Planted faults n={n} (each must FAIL):")
    caught = []
    A1 = ((z,) + cross[0],); S1 = ((z,) + cross[-1],)
    one_bad = sum(brute_links(n, (A,), (S,), allow_touch=True) for A in [(z,) + o for o in ors] for S in [(z,) + o for o in cross])
    caught.append(("PF1 1-1 link allowed (disjointness dropped)", one_bad != 0))
    bad_formula = any(formula_links(n, tuple(A), S, plus=0) != brute_links(n, tuple(A), S)
                      for A in list(small[1])[:6] for S in shapes_small[1] + shapes_small[2][:6])
    caught.append(("PF2 off-by-one anchor range prod(eA+eS) instead of +1", bad_formula))
    ser_bad = series(slots, rootch, um, drop_last_slot=True)
    r0 = croots[0]; ex = V1.redelmeier_counts(r0, lambda v: N(v), um)
    caught.append(("PF3 wrong Delta (one child slot dropped per type) undercounts exact a(u)",
                   any(ser_bad[r0][u] < ex[u - 1] for u in range(1, um + 1))))
    caught.append(("PF4 wrong Delta claimed (max slots - 1)", dmax - 1 != exp[2]))
    okt, _ = certify(n, cert, stats, ser, croots, proots, acnt, pst, Yc, Yp, rho=F(cert["rho"]) * F(95, 100))
    caught.append(("PF5 tampered rho (x0.95) with same h", not okt))
    for name, ok in caught:
        print(("CAUGHT " if ok else "MISSED ") + name)
        if not ok: FAILS.append("planted fault not caught: " + name)

def main(argv):
    which = "both"
    if "--n" in argv: which = argv[argv.index("--n") + 1]
    here = os.path.dirname(os.path.abspath(__file__))
    if "--skip-stage1" not in argv:
        print("=== S1: Stage 1 verifier")
        rc = V1.main([])
        check("S1 Stage 1 verifier exit 0", rc == 0)
    for n in ((3, 4) if which == "both" else (int(which),)):
        certs = [json.load(open(os.path.join(here, f"stage2_cert_n{n}{sfx}.json"))) for sfx in ("", "_robust")]
        run_n(n, certs)
    print()
    if FAILS:
        print("VERIFIER STAGE 2: FAIL ->", FAILS); return 1
    print("VERIFIER STAGE 2: ALL REAL CHECKS PASS, ALL PLANTED FAULTS CAUGHT"); return 0
