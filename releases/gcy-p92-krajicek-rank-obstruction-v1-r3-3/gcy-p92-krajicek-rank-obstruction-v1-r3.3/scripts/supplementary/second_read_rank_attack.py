# Second read, 2026-12-03. Hostile brute-force check of the "defect rank" lemma (B01/B05)
# and the bilinear survival formula (B02) + two-query identity (Lemma 3), written from scratch.
#
# Differences from the earlier php_rank_check.py (deliberate):
#  * works over F_p for p in {2,3} (and 5 for one case);
#  * the design is a linear functional on ALL monomials of total degree <= d (NOT multilinearized),
#    exactly Krajicek's domain F_p^{<=d}[x]; the x^2-x axioms are imposed only through item 3 of the
#    design definition (omega(f g)=0 when deg(fg)<=d). So no Boolean reduction is assumed.
#  * survival of the test is computed from the definition, omega(g*h) - omega(g)*omega(h), with the
#    polynomial product expanded, not from the matrix B.
# Archival supplementary source (B13-R10.1): direct execution refused; run 'python3 -B -O -I -S verify.py' from package root.
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("Direct execution refused (B13-R10.1): archival supplementary source only; run 'python3 -B -O -I -S verify.py' from the package root.\n")
    raise SystemExit(2)

import itertools, random, sys
from fractions import Fraction
import numpy as np

def monos(n, d):
    out = []
    for e in itertools.product(range(d + 1), repeat=n):
        if sum(e) <= d:
            out.append(e)
    out.sort(key=lambda e: (sum(e), e))
    return out

def padd(a, b):
    return tuple(x + y for x, y in zip(a, b))

def pmul(f, g, p):
    r = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = padd(m1, m2)
            r[m] = (r.get(m, 0) + c1 * c2) % p
    return {m: c for m, c in r.items() if c}

def deg(f):
    return max((sum(m) for m in f), default=-1)

def rref_mod(A, p):
    A = A.copy() % p
    rows, cols = A.shape
    piv = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        A[[r, k]] = A[[k, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        piv.append(c)
        r += 1
    return A[:r], piv

def rank_mod(A, p):
    if A.size == 0:
        return 0
    return len(rref_mod(A, p)[1])

def design_space(axioms, n, d, p):
    """Affine space of degree-d designs: linear w on monomials deg<=d, w(1)=1, w(f*m)=0 if deg(f m)<=d."""
    M = monos(n, d)
    idx = {m: i for i, m in enumerate(M)}
    rows = []
    for f in axioms:
        df = deg(f)
        if df > d:
            continue
        for m in M:
            if sum(m) + df <= d:
                fm = pmul(f, {m: 1}, p)
                v = np.zeros(len(M), dtype=np.int64)
                for mm, c in fm.items():
                    v[idx[mm]] = c
                rows.append(v)
    A = np.array(rows, dtype=np.int64) if rows else np.zeros((0, len(M)), dtype=np.int64)
    R, piv = rref_mod(A, p) if len(rows) else (A, [])
    free = [c for c in range(len(M)) if c not in piv]
    # nullspace basis: one vector per free column
    basis = []
    for fc in free:
        v = np.zeros(len(M), dtype=np.int64)
        v[fc] = 1
        for r, pc in enumerate(piv):
            v[pc] = (-R[r, fc]) % p
        basis.append(v)
    one = idx[tuple([0] * n)]
    # affine slice w[one]=1
    part = None
    rest = []
    for v in basis:
        if part is None and v[one] % p:
            inv = pow(int(v[one]), p - 2, p)
            part = (v * inv) % p
        else:
            rest.append(v)
    if part is None:
        return M, idx, None, None
    rest2 = [(v - v[one] * part) % p for v in rest]
    return M, idx, part, rest2

def defect_matrix(w, M, idx, n, d, p):
    cols = [m for m in M if 1 <= sum(m) <= d - 1 and max(m) <= 1]  # squarefree, deg 1..d-1
    a = [int(w[idx[tuple(1 if j == i else 0 for j in range(n))]]) for i in range(n)]
    B = np.zeros((n, len(cols)), dtype=np.int64)
    for i in range(n):
        ei = tuple(1 if j == i else 0 for j in range(n))
        for c, m in enumerate(cols):
            B[i, c] = (w[idx[padd(ei, m)]] - a[i] * w[idx[m]]) % p
    return B, cols, a

def wpoly(w, idx, f, p):
    return sum(int(w[idx[m]]) * c for m, c in f.items()) % p

def survival_direct(w, idx, cols, n, p, exhaustive_cap=300000, samples=20000, rnd=None):
    """Pr over uniform u in F_p^n, v in F_p^cols that omega(g h) == omega(g) omega(h), from the definition."""
    total = p ** (n + len(cols))
    def one(u, v):
        g = {tuple(1 if j == i else 0 for j in range(n)): u[i] for i in range(n) if u[i]}
        h = {}
        for c, m in enumerate(cols):
            if v[c]:
                h[m] = v[c]
        gh = pmul(g, h, p)
        # two-query gadget: a = w(g); b = w(g h - a h)
        aval = wpoly(w, idx, g, p)
        q2 = dict(gh)
        for m, c in h.items():
            q2[m] = (q2.get(m, 0) - aval * c) % p
        b = wpoly(w, idx, q2, p)
        conflict = (wpoly(w, idx, gh, p) - aval * wpoly(w, idx, h, p)) % p != 0
        if (b != 0) != conflict:
            raise RuntimeError("two-query identity failed")
        return not conflict
    if total <= exhaustive_cap:
        z = 0
        for u in itertools.product(range(p), repeat=n):
            for v in itertools.product(range(p), repeat=len(cols)):
                z += one(u, v)
        return Fraction(z, total), True
    z = 0
    for _ in range(samples):
        u = [rnd.randrange(p) for _ in range(n)]
        v = [rnd.randrange(p) for _ in range(len(cols))]
        z += one(u, v)
    return Fraction(z, samples), False

def clause_poly(lits, n, p):
    # clause OR of literals (var, sign); falsified iff all literals false. poly = prod (1-x) for pos, x for neg.
    f = {tuple([0] * n): 1}
    for v, s in lits:
        ev = tuple(1 if j == v else 0 for j in range(n))
        lit = {ev: 1} if not s else {tuple([0] * n): 1, ev: p - 1}
        f = pmul(f, lit, p)
    return f

def booleans(n, p):
    out = []
    for i in range(n):
        e1 = tuple(1 if j == i else 0 for j in range(n))
        e2 = tuple(2 if j == i else 0 for j in range(n))
        out.append({e2: 1, e1: p - 1})
    return out

def unsat_cnf(clauses, n):
    for x in itertools.product((0, 1), repeat=n):
        if all(any((x[v] == 1) == s for v, s in cl) for cl in clauses):
            return False
    return True

def check_system(name, axioms, n, d, p, rnd, max_enum=4000, nsamp=1500, surv_checks=3, quiet=False):
    M, idx, part, rest = design_space(axioms, n, d, p)
    if part is None:
        return dict(name=name, p=p, d=d, n=n, status="no design")
    dim = len(rest)
    hist = {}
    designs = []
    if p ** dim <= max_enum:
        for coeffs in itertools.product(range(p), repeat=dim):
            w = part.copy()
            for c, v in zip(coeffs, rest):
                if c:
                    w = (w + c * v) % p
            designs.append(w)
        mode = "all"
    else:
        for _ in range(nsamp):
            w = part.copy()
            for v in rest:
                c = rnd.randrange(p)
                if c:
                    w = (w + c * v) % p
            designs.append(w)
        mode = "sampled"
    minr, minw = None, None
    nonbool_min = None
    for w in designs:
        B, cols, a = defect_matrix(w, M, idx, n, d, p)
        r = rank_mod(B, p)
        hist[r] = hist.get(r, 0) + 1
        if minr is None or r < minr:
            minr, minw = r, w
        if any(x not in (0, 1) for x in a):
            nonbool_min = r if nonbool_min is None else min(nonbool_min, r)
    # bilinear survival vs formula on the minimal-rank design and a couple of random ones
    surv = []
    for w in [minw] + designs[:surv_checks - 1]:
        B, cols, a = defect_matrix(w, M, idx, n, d, p)
        R = rank_mod(B, p)
        pred = Fraction(1, p) + (1 - Fraction(1, p)) * Fraction(1, p ** R)
        got, exact = survival_direct(w, idx, cols, n, p, rnd=rnd)
        surv.append((R, str(pred), str(got), exact))
    bool_min = None
    for w in designs:
        B, cols, a = defect_matrix(w, M, idx, n, d, p)
        if all(x in (0, 1) for x in a):
            r = rank_mod(B, p)
            bool_min = r if bool_min is None else min(bool_min, r)
    return dict(name=name, p=p, d=d, n=n, status="ok", dim=dim, mode=mode, ndesigns=len(designs),
                hist=dict(sorted(hist.items())), minrank=minr, min_rank_boolean_a=bool_min,
                min_rank_nonboolean_a=nonbool_min, survival=surv)

def php(m, h, p):
    n = m * h
    var = lambda i, j: i * h + j
    ax = booleans(n, p)
    z = tuple([0] * n)
    for i in range(m):
        f = {z: 1}
        for j in range(h):
            e = tuple(1 if k == var(i, j) else 0 for k in range(n))
            f[e] = p - 1
        ax.append(f)
    for j in range(h):
        for i1, i2 in itertools.combinations(range(m), 2):
            e = tuple(1 if k in (var(i1, j), var(i2, j)) else 0 for k in range(n))
            ax.append({e: 1})
    for i in range(m):
        for j1, j2 in itertools.combinations(range(h), 2):
            e = tuple(1 if k in (var(i, j1), var(i, j2)) else 0 for k in range(n))
            ax.append({e: 1})
    return ax, n

def triangle_matching(p):
    # perfect matching of a triangle (odd vertex set): edges e0=(0,1), e1=(1,2), e2=(0,2)
    n = 3
    z = (0, 0, 0)
    E = [(0, 1), (1, 2), (0, 2)]
    ax = booleans(n, p)
    for v in range(3):
        inc = [k for k, e in enumerate(E) if v in e]
        f = {z: 1}
        for k in inc:
            f[tuple(1 if t == k else 0 for t in range(n))] = p - 1
        ax.append(f)
        for k1, k2 in itertools.combinations(inc, 2):
            ax.append({tuple(1 if t in (k1, k2) else 0 for t in range(n)): 1})
    return ax, n

def main():
    rnd = random.Random(20261203)
    results = []
    # 1. Random unsatisfiable CNFs (width 2..3) over F2 and F3, d = 2,3 (all degree <= d axioms fit when width<=d)
    found = 0
    tries = 0
    while found < 14 and tries < 4000:
        tries += 1
        n = rnd.choice([4, 5])
        width = rnd.choice([2, 3])
        mcl = rnd.randint(6, 14)
        cls = [tuple((v, rnd.random() < 0.5) for v in rnd.sample(range(n), width)) for _ in range(mcl)]
        if not unsat_cnf(cls, n):
            continue
        for p in (2, 3):
            for d in (2, 3):
                if d < width:
                    continue
                ax = booleans(n, p) + [clause_poly(c, n, p) for c in cls]
                res = check_system(f"rand-{width}CNF n={n} m={mcl} #{tries}", ax, n, d, p, rnd)
                if res["status"] == "ok":
                    results.append(res)
                    found += 1
    # 2. Structured systems
    for p in (2, 3, 5):
        ax, n = triangle_matching(p)
        for d in (2, 3):
            results.append(check_system("triangle perfect matching", ax, n, d, p, rnd))
    for p in (2, 3):
        ax, n = php(3, 2, p)
        for d in (2, 3):
            results.append(check_system("PHP^3_2 (functional+onto-free)", ax, n, d, p, rnd, nsamp=600))
    # 3. Edge case: axioms do NOT fit (unsat only via a degree-3 clause family), d=2
    n = 3
    cls = [tuple((v, s[v]) for v in range(3)) for s in itertools.product((False, True), repeat=3)]
    for p in (2, 3):
        ax = booleans(n, p) + [clause_poly(c, n, p) for c in cls]
        results.append(check_system("all 8 width-3 clauses, d=2 (axioms deg 3 > d)", ax, n, 2, p, rnd))
    # 4. Edge case d = 1
    for p in (2, 3):
        ax, n = triangle_matching(p)
        results.append(check_system("triangle matching, d=1", ax, n, 1, p, rnd))
    for r in results:
        print(r)
        sys.stdout.flush()
    # Summary of the lemma
    viol = [r for r in results if r["status"] == "ok" and "axioms deg 3" not in r["name"] and r["d"] >= 2 and
            ((r["p"] == 2 and r["minrank"] < 2) or (r["p"] != 2 and r["minrank"] < 1) or
             (r["min_rank_boolean_a"] is not None and r["min_rank_boolean_a"] < 2))]
    bad_surv = [r for r in results if r["status"] == "ok" and any(e and a != b for (_, a, b, e) in r["survival"])]
    print("SUMMARY: systems with designs:", sum(1 for r in results if r["status"] == "ok"),
          "| lemma violations (fit-hypothesis cases, d>=2):", len(viol),
          "| exact survival mismatches:", len(bad_surv))
    print("rank-1 with non-Boolean a seen (odd p):",
          [(r["name"], r["p"], r["d"]) for r in results if r["status"] == "ok" and r["p"] != 2 and r["minrank"] == 1])


if False and len(sys.argv) == 1:
    main()

# ---- extra hunt (run with argument "extra"): 3-CNFs at d=3, odd-set matchings over F3/F5 ----
def matching_system(nv, edges, p):
    n = len(edges)
    z = tuple([0] * n)
    ax = booleans(n, p)
    for v in range(nv):
        inc = [k for k, e in enumerate(edges) if v in e]
        f = {z: 1}
        for k in inc:
            f[tuple(1 if t == k else 0 for t in range(n))] = p - 1
        ax.append(f)
        for k1, k2 in itertools.combinations(inc, 2):
            ax.append({tuple(1 if t in (k1, k2) else 0 for t in range(n)): 1})
    return ax, n

def extra():
    rnd = random.Random(7)
    out = []
    # complete graphs on odd vertex counts: perfect matching impossible
    for nv in (5,):
        edges = list(itertools.combinations(range(nv), 2))
        for p in (2, 3, 5):
            ax, n = matching_system(nv, edges, p)
            for d in (2, 3):
                if d == 3 and p == 5:
                    continue
                out.append(check_system(f"K{nv} perfect matching", ax, n, d, p, rnd, max_enum=3000, nsamp=400))
                print(out[-1]); sys.stdout.flush()
    found = 0; tries = 0
    while found < 6 and tries < 3000:
        tries += 1
        n = 7
        cls = [tuple((v, rnd.random() < 0.5) for v in rnd.sample(range(n), 3)) for _ in range(rnd.randint(25, 40))]
        if not unsat_cnf(cls, n):
            continue
        for p in (2, 3):
            ax = booleans(n, p) + [clause_poly(c, n, p) for c in cls]
            r = check_system(f"rand-3CNF n=7 m={len(cls)} #{tries}", ax, n, 3, p, rnd, max_enum=3000, nsamp=400)
            if r["status"] == "ok":
                out.append(r); found += 1
                print(r); sys.stdout.flush()
    print("EXTRA SUMMARY: with designs", sum(1 for r in out if r["status"] == "ok"),
          "| min ranks by (name,p,d):", [(r["name"], r["p"], r["d"], r.get("minrank"), r.get("min_rank_boolean_a")) for r in out if r["status"] == "ok"])

if len(sys.argv) > 1 and sys.argv[1] == "extra":
    extra()
