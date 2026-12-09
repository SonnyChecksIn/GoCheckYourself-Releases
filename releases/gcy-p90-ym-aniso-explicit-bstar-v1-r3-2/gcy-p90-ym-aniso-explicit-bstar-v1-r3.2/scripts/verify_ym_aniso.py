#!/usr/bin/env python3
"""
Stdlib-only verifier for the Yang-Mills anisotropic explicit-constant lane, Stage 1.
Context: Hao Shen, arXiv:2611.39042 (CITED). Python 3 standard library only.

What it checks (Stage 1 exact rational checks):
  C1  COMPUTED  lattice degrees: plaquettes per vertex, Shen-style crude counts 48 / 96 and 81 / 486,
                max vertex-adjacency degree of the graph H = (cross plaquettes) + {p, p'}.
  C2  COMPUTED  Shen's D0 = 2*48^2*81^2 = 30,233,088 and rigorous rational enclosures of
                b* = -(1/4) log(1 - q*), q* = 1/(2 D0), in 3D; same with the 4D reconstruction 2*96^2*486^2.
  C3  COMPUTED  Fuss-Catalan count of rooted subtrees of the Delta-ary tree, DP == closed form.
  C4  COMPUTED  closed form <= (e*Delta)^(s-1)/s for the Delta values used, s <= 60, exact rationals.
  C5  COMPUTED  exact rooted connected-set counts a(s) in H (two independent enumerators agree for small s)
                and a(s) <= FussCatalan(Delta, s) <= (e*Delta)^(s-1).
  C6  CONJECTURED-template numbers (conditional; see note).
  F*  planted faults (wrong Delta, wrong anchor count, off-by-one in s): each MUST fail.

Exit code 0 only if every real check passes AND every planted fault is caught.
Library module invoked internally via root verify.py (direct execution is refused with exit 2 per B13-R10.1).
Run from the unpacked bundle root: python3 -B -O -I -S verify.py (full replay) or python3 -B -O -I -S verify.py --quick (fast gate).

Honest residual:
  Automated verification covers Stage 1 exact rational checks and bundle-level ledger-bound claims;
  free prose outside ledger-bound anchors is human-reviewed.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/verify_ym_aniso.py is a library module only; run 'python3 -B -O -I -S verify.py' (or '--quick') from the package root instead.\n")
    raise SystemExit(2)

import itertools, sys
from fractions import Fraction as F
from math import comb

# rational enclosure of e (from the alternating/telescoped series; 2.718281828...)
E_LO = F(2718281828, 10**9)   # < e
E_HI = F(2718281829, 10**9)   # > e

# ---------------------------------------------------------------- lattice
def orientations(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]

def pverts(p):
    x, i, j = p
    out = []
    for a in (0, 1):
        for b in (0, 1):
            y = list(x); y[i] += a; y[j] += b
            out.append(tuple(y))
    return out

def plaquettes_at_vertex(v, n, ors):
    """all plaquettes (base, i, j) with (i,j) in ors that contain lattice vertex v"""
    out = []
    for (i, j) in ors:
        for a in (0, 1):
            for b in (0, 1):
                y = list(v); y[i] -= a; y[j] -= b
                out.append((tuple(y), i, j))
    return out

def vertex_nbrs(p, n, ors):
    """plaquettes with orientation in ors sharing >= 1 lattice vertex with p (p excluded)"""
    s = set()
    for v in pverts(p):
        s.update(plaquettes_at_vertex(v, n, ors))
    s.discard(p)
    return s

def setup(n):
    ors = orientations(n)
    paired = [(2 * k, 2 * k + 1) for k in range(n // 2)] if n >= 4 else [(0, 1)]
    cross = [o for o in ors if o not in paired]
    return ors, paired, cross

# ---------------------------------------------------------------- enumerators
def redelmeier_counts(root, nbr, smax):
    """number of connected vertex sets of size s containing root, s=1..smax (Redelmeier 1981)."""
    counts = [0] * (smax + 1)
    seen = {root}
    def rec(untried, size):
        while untried:
            v = untried.pop()
            counts[size + 1] += 1
            if size + 1 < smax:
                new = [w for w in nbr(v) if w not in seen]
                for w in new: seen.add(w)
                rec(untried + new, size + 1)
                for w in new: seen.discard(w)
    rec([root], 0)
    return counts[1:]

def brute_counts(root, nbr, smax):
    """independent: grow sets by one neighbour at a time, dedupe with frozensets."""
    layer = {frozenset([root])}
    out = [1]
    for _ in range(smax - 1):
        nxt = set()
        for S in layer:
            bd = set()
            for v in S: bd.update(nbr(v))
            for w in bd - S: nxt.add(S | {w})
        layer = nxt
        out.append(len(layer))
    return out

def fuss_catalan(D, s):
    """# subtrees with s nodes containing the root, in the infinite tree where each node has D ordered child slots"""
    return comb(D * s, s - 1) // s   # = C(Ds, s)/((D-1)s+1); exact integer

def fuss_dp(D, smax):
    # T(x) = x (1 + T(x))^D ; coefficient extraction by power-series DP
    T = [0] * (smax + 1)
    for _ in range(smax):
        P = [0] * (smax + 1); P[0] = 1
        base = T[:]; base[0] += 1
        for _ in range(D):
            Q = [0] * (smax + 1)
            for a, ca in enumerate(P):
                if ca:
                    for b in range(smax + 1 - a):
                        if base[b]: Q[a + b] += ca * base[b]
            P = Q
        T = [0] + P[:smax]
    return T

# ---------------------------------------------------------------- checks
FAILS = []
def check(name, ok, info=""):
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""))
    if not ok: FAILS.append(name)
    return ok

def lattice_facts(n):
    ors, paired, cross = setup(n)
    z = tuple([0] * n)
    ppv = len(plaquettes_at_vertex(z, n, ors))
    crude = 4 * ppv                       # Shen-style: 4 vertices x plaquettes per vertex
    anchor = len(ors) * 3 ** n            # orientations x l_inf ball of radius 1
    d_cross_from_cross = max(len(vertex_nbrs((z,) + o, n, cross)) for o in cross)
    d_cross_from_paired = max(len(vertex_nbrs((z,) + o, n, cross)) for o in paired)
    # H = cross plaquettes + {p, p'}; p, p' paired-orientation plaquettes. A vertex gains at most +1 from
    # {p,p'} if it is p or p' (the other one), at most +2 if it is a cross plaquette.
    delta_H = max(d_cross_from_cross + 2, d_cross_from_paired + 1)
    return dict(ppv=ppv, crude=crude, anchor=anchor, dcc=d_cross_from_cross,
                dcp=d_cross_from_paired, delta_H=delta_H, cross=cross, paired=paired)

def bstar_interval(D):
    q = F(1, 2 * D)
    return q, q / 4, q / (4 * (1 - q))    # -log(1-q) in [q, q/(1-q)]

def main(argv):
    smax = {3: 6, 4: 5}
    for k, a in enumerate(argv):
        if a == "--smax3": smax[3] = int(argv[k + 1])
        if a == "--smax4": smax[4] = int(argv[k + 1])

    facts = {n: lattice_facts(n) for n in (3, 4)}
    f3, f4 = facts[3], facts[4]
    print("C1 lattice facts:")
    for n in (3, 4):
        f = facts[n]
        print(f"   n={n}: plaquettes/vertex={f['ppv']}  crude 4*ppv={f['crude']}  anchor ors*3^n={f['anchor']}  "
              f"cross-deg(cross root)={f['dcc']}  cross-deg(paired root)={f['dcp']}  Delta_H={f['delta_H']}")
    check("C1 3D crude count = 48", f3["crude"] == 48)
    check("C1 3D anchor count = 81", f3["anchor"] == 81)
    check("C1 4D crude count = 96", f4["crude"] == 96)
    check("C1 4D anchor count = 486", f4["anchor"] == 486)
    check("C1 Delta_H(3D) = 25 < 26 (brief: valid upper bound, not the max)", f3["delta_H"] == 25)
    check("C1 Delta_H(4D) = 50 = brief", f4["delta_H"] == 50)

    print("C2 Shen constants:")
    D03 = 2 * 48**2 * 81**2
    D04 = 2 * 96**2 * 486**2
    check("C2 D0 = 2*48^2*81^2 = 30,233,088", D03 == 30233088)
    for n, D, quoted in ((3, D03, F(413, 10**11)), (4, D04, F(287, 10**13))):
        q, lo, hi = bstar_interval(D)
        print(f"   n={n}: D0={D}  q*=1/{2*D}  b* in [{float(lo):.6e}, {float(hi):.6e}]")
        # quoted values have 3 significant digits
        check(f"C2 n={n} b* rounds to quoted {float(quoted):.3g}", abs(lo - quoted) < quoted / 200)
    check("C2 D0(4)/D0(3) = 144", F(D04, D03) == 144)

    print("C3/C4 rooted-tree lemma:")
    for D in (2, 3, 4, 5):
        dp = fuss_dp(D, 10)
        check(f"C3 Fuss-Catalan DP == closed form, D={D}, s<=10",
              all(dp[s] == fuss_catalan(D, s) for s in range(1, 11)))
    for D in (24, 25, 26, 48, 49, 50):
        ok = all(F(fuss_catalan(D, s)) <= (E_LO * D) ** (s - 1) / s for s in range(1, 61))
        check(f"C4 FC(D,s) <= (eD)^(s-1)/s, D={D}, s<=60", ok)

    print("C5 exact rooted connected-set counts in H:")
    acounts = {}
    for n in (3, 4):
        f = facts[n]; ors, paired, cross = setup(n)
        z = tuple([0] * n)
        proot = (z,) + paired[0]
        def nbr(v, n=n, cross=cross, proot=proot):
            out = vertex_nbrs(v, n, cross)
            if v != proot and proot in vertex_nbrs(v, n, [paired[0]]):
                out.add(proot)
            return out
        for label, root in (("cross root", (z,) + cross[0]), ("paired root p", proot)):
            a = redelmeier_counts(root, nbr, smax[n])
            b = brute_counts(root, nbr, min(smax[n], 4 if n == 3 else 3))
            acounts[(n, label)] = a
            print(f"   n={n} {label}: a(s), s=1..{smax[n]} = {a}")
            check(f"C5 n={n} {label}: two enumerators agree (s<={len(b)})", a[:len(b)] == b)
            deg = len(nbr(root))
            check(f"C5 n={n} {label}: a(2) = degree {deg} <= Delta_H", a[1] == deg <= f["delta_H"])
            D = f["delta_H"]
            check(f"C5 n={n} {label}: a(s) <= FC(Delta_H,s) <= (e Delta_H)^(s-1)",
                  all(a[s - 1] <= fuss_catalan(D, s) and F(fuss_catalan(D, s)) <= (E_LO * D) ** (s - 1)
                      for s in range(1, smax[n] + 1)))
            ratios = [float((E_LO * D) ** (s - 1) / a[s - 1]) for s in range(1, smax[n] + 1)]
            print("      (e Delta_H)^(s-1)/a(s) =", ", ".join(f"{r:.3g}" for r in ratios))

    print("C6 conditional template (CONJECTURED structure, see note):")
    for n in (3, 4):
        f = facts[n]
        D0 = 2 * f["crude"] ** 2 * f["anchor"] ** 2
        D1_hi = 2 * (E_HI * f["delta_H"]) * f["anchor"] ** 2      # replace crude^2 by e*Delta_H
        q1, lo1, _ = bstar_interval(D1_hi)
        _, lo0, _ = bstar_interval(D0)
        print(f"   n={n}: template D1 <= {float(D1_hi):.6e}, b*_template >= {float(lo1):.4e}  "
              f"(Shen {float(lo0):.4e}, ratio {float(lo1/lo0):.1f})")

    # ------------------------------------------------------------ planted faults
    print("Planted faults (each must FAIL):")
    caught = []
    a3 = acounts[(3, "cross root")]
    # F1 wrong Delta: claim bound with Delta = 10 (too small) and the tight form FC(Delta,s)
    f1 = all(a3[s - 1] <= fuss_catalan(10, s) for s in range(1, len(a3) + 1))
    caught.append(("F1 wrong Delta=10 in FC bound", not f1))
    # F1b wrong Delta: claim Delta_H(3D) = 24 (forgetting p, p')
    caught.append(("F1b Delta_H(3D)=24 claimed", f3["delta_H"] != 24))
    # F2 wrong anchor count 80 instead of 81: must not reproduce quoted b*
    _, lo, _ = bstar_interval(2 * 48**2 * 80**2)
    caught.append(("F2 anchor 80 reproduces b*=4.13e-9", not abs(lo - F(413, 10**11)) < F(413, 10**11) / 200))
    # F3 off-by-one in s: bound (e Delta)^(s-2) must be violated by exact counts
    f3ok = all(F(a3[s - 1]) <= (E_HI * f3["delta_H"]) ** (s - 2) for s in range(2, len(a3) + 1))
    caught.append(("F3 off-by-one exponent s-2", not f3ok))
    # F3b off-by-one in s for Fuss-Catalan: C(Ds,s)/((D-1)s+1) with s -> s+1 must not match DP
    dp = fuss_dp(3, 8)
    caught.append(("F3b Fuss-Catalan index shift", not all(dp[s] == fuss_catalan(3, s + 1) for s in range(1, 8))))
    for name, ok in caught:
        print(("CAUGHT " if ok else "MISSED ") + name)
        if not ok: FAILS.append("planted fault not caught: " + name)

    print()
    if FAILS:
        print("VERIFIER: FAIL ->", FAILS); return 1
    print("VERIFIER: ALL REAL CHECKS PASS, ALL PLANTED FAULTS CAUGHT"); return 0
