# Note-draft rerun (2026-12-03): same as php_rank_check.py (same folder) but with an order-independent
# F2 rank routine (leading-bit Gaussian elimination) replacing the XOR-min reduction.
# Independent check: every degree-d F2 design for -PHP^m_n has defect-matrix rank >= 2,
# and random linear-by-(d-1) pairs survive with prob (1+2^-R)/2.
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("Direct execution refused (B13-R10.1): archival supplementary source only; run 'python3 -B -O -I -S verify.py' from the package root.\n")
    raise SystemExit(2)

import itertools, random, sys
def run(m, n, d, samples=200, seed=1):
    rnd = random.Random(seed)
    V = [(i,j) for i in range(m) for j in range(n)]
    idx = {v:k for k,v in enumerate(V)}
    N = len(V)
    mons = [frozenset(c) for k in range(d+1) for c in itertools.combinations(range(N), k)]
    mid = {s:k for k,s in enumerate(mons)}
    M = len(mons)
    # axioms as lists of (coef=1, monomial frozenset) over F2, with ordinary degree
    ax = []
    for i in range(m):
        ax.append(([frozenset()] + [frozenset([idx[(i,j)]]) for j in range(n)], 1))  # 1 + sum_j x_ij
    for j in range(n):
        for i1, i2 in itertools.combinations(range(m), 2):
            ax.append(([frozenset([idx[(i1,j)], idx[(i2,j)]])], 2))
    rows = []
    for terms, deg in ax:
        for k in range(d-deg+1):
            for c in itertools.combinations(range(N), k):
                mm = frozenset(c)
                vec = 0
                for t in terms:
                    vec ^= 1 << mid[t | mm]   # Boolean reduction: union
                rows.append(vec)
    # constraint omega(row)=0 ; normalization omega(1)=1. Solve affine space via elimination.
    # Represent omega as bit-vector w over M; row r: parity(w & r) = 0; plus w_0 = 1.
    rows.append(1 | (1 << M))  # augmented: bit M means rhs 1 for monomial index 0 (empty set)
    rows = [r for r in rows]
    piv = {}
    basis = []
    for r in rows:
        for p, b in basis:
            if r >> p & 1: r ^= b
        if r & ((1<<M)-1) == 0:
            if r >> M & 1:
                return f"m={m} n={n} d={d}: no design (1 in degree-{d} span)"
            continue
        p = (r & -r).bit_length()-1
        # reduce existing
        basis = [(q, (b ^ r) if (b >> p & 1) else b) for q, b in basis]
        basis.append((p, r))
    pivots = {p for p,_ in basis}
    free = [k for k in range(M) if k not in pivots]
    def design(fvals):
        w = {k: fvals[t] for t,k in enumerate(free)}
        for p, b in basis:
            val = (b >> M) & 1
            for k in free:
                if b >> k & 1: val ^= w[k]
            w[p] = val
        return w
    def rank_B(w):
        a = [w[mid[frozenset([i])]] for i in range(N)]
        cols = [s for s in mons if 1 <= len(s) <= d-1]
        rowsB = []
        for i in range(N):
            r = 0
            for c, s in enumerate(cols):
                val = w[mid[s | {i}]] ^ (a[i] & w[mid[s]])
                r |= val << c
            rowsB.append(r)
        # order-independent rank over F2: basis keyed by leading bit (standard Gaussian elimination)
        lead = {}
        for r in rowsB:
            while r:
                hb = r.bit_length() - 1
                if hb in lead:
                    r ^= lead[hb]
                else:
                    lead[hb] = r
                    break
        return len(lead)
    dim = len(free)
    hist = {}
    total = 2**dim
    designs = range(total) if dim <= 12 else [rnd.getrandbits(dim) for _ in range(samples)]
    for code in designs:
        fv = [(code >> t) & 1 for t in range(dim)]
        R = rank_B(design(fv))
        hist[R] = hist.get(R, 0) + 1
    return f"m={m} n={n} d={d}: vars={N} monomials={M} design-space dim={dim} ({'all' if dim<=12 else str(samples)+' sampled'}) rank histogram={dict(sorted(hist.items()))}"
for (m,n,d) in [(3,2,2),(3,2,3),(4,3,3),(5,4,3),(4,3,4)]:
    print(run(m,n,d)); sys.stdout.flush()
