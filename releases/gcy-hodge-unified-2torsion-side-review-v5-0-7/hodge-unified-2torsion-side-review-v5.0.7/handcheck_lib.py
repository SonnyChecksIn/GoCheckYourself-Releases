"""Independent hand-check (Claude, lead) of Horizon Gemini's unified 2-torsion family.
Written from the DEFINITIONS in UNIFIED-THEOREM-SIDE-REVIEW.md §1 only; no code reused.
Exact integers only (python-flint SNF). Private.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write(
        "Direct execution refused (B13-R10.1): run 'python3 -B -O -I -S verify.py' from the package root instead.\n"
    )
    raise SystemExit(2)

import sys, itertools, math, random
import flint

def primes_of(n):
    ps, p = [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps

def vec(tup, d):
    v = [0] * (d - 1)
    for a in tup:
        a %= d
        if a == 0:
            raise ValueError("residue must be nonzero mod d")
        v[a - 1] += 1
    return v

def S_tilde(d):
    G = []
    for s in range(2, d + 1):
        if d % s:
            continue
        q = d // s
        for i in range(1, (s + 1) // 2):
            if 2 * i < s:
                G.append(vec((i * q, (s - i) * q), d))
        if s % 2 == 0:
            G.append(vec(((s // 2) * q,), d))
        for p in primes_of(s):
            delta = s // p
            for i in range(1, s):
                if i % delta == 0:
                    continue
                tup = [((i + r * delta) % s) * q for r in range(p)]
                tup.append(((-p * i) % s) * q)
                if p == 2:
                    tup.append((s // 2) * q)
                if all(x % d for x in tup):          # skip if any entry is 0 mod d
                    G.append(vec(tup, d))
    return G

def B2(d):
    units = [t for t in range(1, d) if math.gcd(t, d) == 1]
    G = []
    for a in range(1, d // 2 + 1):
        for b in range(a, d):
            for c in range(b, d):
                e = 2 * d - a - b - c                 # t = 1 forces a+b+c+e = 2d
                if e < c or e > d - 1:
                    continue
                xs = (a, b, c, e)
                if any(x + y == d for x, y in itertools.combinations(xs, 2)):
                    continue
                if all(sum((t * x) % d for x in xs) == 2 * d for t in units):
                    G.append(vec(xs, d))
    return G

def invariants(rows):
    M = flint.fmpz_mat(rows)
    S = M.snf()
    diag = [abs(int(S[i, i])) for i in range(min(S.nrows(), S.ncols()))]
    nz = [x for x in diag if x]
    return len(nz), sorted(x for x in nz if x > 1)

_cache = {}
def lattice(d):
    if d not in _cache:
        rows = S_tilde(d) + B2(d)
        # dedupe
        rows = [list(r) for r in {tuple(r) for r in rows}]
        rank, tors = invariants(rows)
        _cache[d] = (rows, rank, tors)
    return _cache[d]

def order_mod(rows, w):
    """Order of [w] in Z^n / L (0 = not in the rational span)."""
    r0, t0 = invariants(rows)
    r1, t1 = invariants(rows + [w])
    if r1 > r0:
        return 0
    return math.prod(t0) // math.prod(t1)

def lift(v, k):
    d = len(v) + 1
    out = [0] * (k * d - 1)
    for a, m in enumerate(v, start=1):
        out[k * a - 1] += m
    return out

def a_torsion_class(rows, d):
    """Find some w with [w] nonzero of order 2: a mod-2 dependency among generators."""
    basis = {}
    for i, r in enumerate(rows):
        x = sum(1 << j for j, val in enumerate(r) if val & 1)
        comb = 1 << i
        while x:
            b = x.bit_length() - 1
            if b in basis:
                bx, bc = basis[b]; x ^= bx; comb ^= bc
            else:
                basis[b] = (x, comb); break
        if x == 0:
            s = [0] * (d - 1)
            for k in range(len(rows)):
                if comb >> k & 1:
                    s = [u + v for u, v in zip(s, rows[k])]
            w = [u // 2 for u in s]
            if order_mod(rows, w) == 2:
                return w
    return None

def report(name, ok):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}", flush=True)
    return ok

