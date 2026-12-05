"""Independent referee evaluator for the Erdos #128 level-8 certificate.

Written from the manuscript formulas only (does not import or copy verify_bundle.py).
Usage: python3 -I scripts/independent_eval.py [CERT.json] [kappa_override] [host_limit] [SH NS [rev]]
"""
import json, sys, itertools
from fractions import Fraction as F
from math import comb, perm
from pathlib import Path


def _req(cond, msg):
    if not cond:
        raise ValueError(msg)


N8 = 8
DEFAULT_CERT = Path(__file__).resolve().parent.parent / "data" / "cert_full_0253.json"
cert_path = sys.argv[1] if len(sys.argv) > 1 and sys.argv[1] != "-" else str(DEFAULT_CERT)
with open(cert_path, "r", encoding="utf-8") as _f:
    cert = json.load(_f)
KAPPA = F(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != '-' else F(cert['kappa'])
HOSTLIM = int(sys.argv[3]) if len(sys.argv) > 3 else None

# ---------- graphs as frozenset adjacency: adj[v] = set ----------
def tf(adj, n):
    for i in range(n):
        for j in adj[i]:
            if j > i and adj[i] & adj[j]:
                return False
    return True

def canon(adj, n):
    # canonical form: min edge tuple over permutations consistent with degree-refined ordering
    deg = [len(adj[v]) for v in range(n)]
    sig = [tuple(sorted(deg[u] for u in adj[v])) for v in range(n)]
    key = [(deg[v], sig[v]) for v in range(n)]
    classes = {}
    for v in range(n):
        classes.setdefault(key[v], []).append(v)
    ordered = [classes[k] for k in sorted(classes)]
    best = None
    for choice in itertools.product(*[itertools.permutations(c) for c in ordered]):
        order = [v for grp in choice for v in grp]
        pos = {v: i for i, v in enumerate(order)}
        e = tuple(sorted((min(pos[a], pos[b]), max(pos[a], pos[b])) for a in range(n) for b in adj[a] if a < b))
        if best is None or e < best:
            best = e
    return (tuple(sorted(key)), best)

def census(nmax):
    levels = {0: [[]]}
    for n in range(nmax):
        seen = {}
        for g in levels[n]:
            for r in range(n + 1):
                for S in itertools.combinations(range(n), r):
                    if any(b in g[a] for a in S for b in S):
                        continue
                    adj = [set(x) for x in g] + [set(S)]
                    for a in S:
                        adj[a].add(n)
                    c = canon(adj, n + 1)
                    if c not in seen:
                        seen[c] = adj
        levels[n + 1] = list(seen.values())
    return levels

# ---------- flag families ----------
def code_of(adj, verts):
    # labelled code of induced graph on ordered vertex list
    e = []
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if verts[j] in adj[verts[i]]:
                e.append((i, j))
    return tuple(e)

def family_lookup(k, flags):
    look = {}
    for idx, edges in enumerate(flags):
        m = 1 + max([max(e) for e in edges], default=-1)
        # determine m from caller instead; store edge set
        look[idx] = edges
    return look

FAM = {}
def get_family(k, m, flags):
    key = (k, m, tuple(tuple(map(tuple, f)) for f in flags))
    if key in FAM:
        return FAM[key]
    look = {}
    for idx, edges in enumerate(flags):
        es = set(tuple(sorted(e)) for e in edges)
        for p in itertools.permutations(range(k, m)):
            mp = list(range(k)) + list(p)  # position i -> new label mp[i]
            ne = tuple(sorted(tuple(sorted((mp[a], mp[b]))) for a, b in es))
            if ne in look and look[ne] != idx:
                raise SystemExit('flag orbit collision')
            look[ne] = idx
    # completeness: every labelled triangle-free extension of the type is covered
    te = set(e for e in (tuple(sorted(x)) for x in flags[0]) if e[1] < k) if flags else set()
    univ = [frozenset(te)]
    for nv in range(k, m):
        nxt = []
        for es in univ:
            adj = {v: set() for v in range(nv)}
            for a_, b_ in es: adj[a_].add(b_); adj[b_].add(a_)
            for r in range(nv + 1):
                for Sx in itertools.combinations(range(nv), r):
                    if any(b_ in adj[a_] for a_ in Sx for b_ in Sx): continue
                    nxt.append(es | frozenset((a_, nv) for a_ in Sx))
        univ = nxt
    U = set(tuple(sorted(x)) for x in univ)
    if U != set(look):
        raise SystemExit(f'family ({k},{m}) incomplete/extra: {len(U)} vs {len(look)}')
    FAM[key] = look
    return look

def flag_m(flags, k, default):
    return default

# ---------- half constraints from manuscript Section 2.2 (N, D as expectations over ordered roles) ----------
def nd(name, adj, roots, roles):
    u = roots[0]
    Nu = adj[u]
    if len(roots) == 2:
        w = roots[1]; Nw = adj[w]
    E = lambda x, y: 1 if y in adj[x] else 0
    inU = lambda x: 1 if x in Nu else 0
    if name == 'V_deg':
        x, = roles; return F(1, 2) - inU(x), F(0)
    if name == 'V_pad':
        x0, x1, x2, x3 = roles
        R = lambda x: 1 - inU(x)
        N = 2 * (F(1, 2) - inU(x0)) * R(x1) * inU(x2) * R(x3) * E(x2, x3) \
            + (F(1, 2) - inU(x0)) * (F(1, 2) - inU(x1)) * R(x2) * R(x3) * E(x2, x3)
        D = R(x0) * R(x1)
        return N, D
    inW = lambda x: 1 if x in Nw else 0
    A = lambda x: inU(x) * (1 - inW(x))
    B = lambda x: inW(x) * (1 - inU(x))
    C = lambda x: inU(x) * inW(x)
    S = lambda x: 1 if (inU(x) or inW(x)) else 0
    R = lambda x: 1 - S(x)
    if name in ('E_mu1', 'E_mu2'):
        P = inU if name == 'E_mu1' else inW
        x0, x1, x2, x3 = roles
        N = 2 * (F(1, 2) - P(x0)) * R(x1) * P(x2) * R(x3) * E(x2, x3) \
            + (F(1, 2) - P(x0)) * (F(1, 2) - P(x1)) * R(x2) * R(x3) * E(x2, x3)
        return N, R(x0) * R(x1)
    if name == 'C_reg':
        x, = roles; return S(x) - F(1, 2), F(0)
    if name == 'N_reg':
        x, = roles; return F(1, 2) - S(x), F(0)
    if name == 'C_shr_u':
        x0, x1, x2 = roles
        return (1 - 2 * inU(x0)) * inU(x1) * B(x2) * E(x1, x2), F(B(x0))
    if name == 'C_shr_w':
        x0, x1, x2 = roles
        return (1 - 2 * inW(x0)) * inW(x1) * A(x2) * E(x1, x2), F(A(x0))
    if name == 'C_shr_sym':
        x0, x1, x2, x3 = roles
        N = 2 * (F(1, 2) - C(x0)) * (F(1, 2) - C(x1)) * A(x2) * B(x3) * E(x2, x3)
        D = (A(x0) + B(x0)) * (A(x1) + B(x1))
        return N, F(D)
    if name == 'C_hom':
        x0, x1 = roles
        return F(S(x0) * S(x1) * E(x0, x1)), F(4 * S(x0) * S(x1))
    if name == 'N_pad':
        x0, x1, x2, x3 = roles
        N = R(x0) * R(x1) * S(x2) * S(x3) * E(x2, x3) \
            + 2 * (F(1, 2) - S(x0)) * R(x1) * S(x2) * R(x3) * E(x2, x3) \
            + (F(1, 2) - S(x0)) * (F(1, 2) - S(x1)) * R(x2) * R(x3) * E(x2, x3)
        return N, F(R(x0) * R(x1))
    if name in ('C_sq', 'N_sq'):
        return F(1), F(0)
    raise KeyError(name)

SIDE = {'C_reg': 'C', 'N_reg': 'N', 'C_shr_u': 'C', 'C_shr_w': 'C', 'C_shr_sym': 'C', 'C_hom': 'C',
        'N_pad': 'N', 'C_sq': 'C', 'N_sq': 'N'}

def rat(s):
    return F(s)
SQ = 10**36
def toint(q, scale):
    v = q * scale
    _req(v.denominator == 1, f"value {q} not an integer multiple of {scale}")
    return v.numerator

# ---------- prepare certificate ----------
blocks = []
for b in cert['blocks']:
    k, m = b['k'], b['m']
    a = m - k
    _req(2 * a + k == N8, f"block m={m} k={k} mismatch for N8={N8}")
    fam = get_family(k, m, b['flags'])
    dim = len(b['flags'])
    Q = [[F(0)] * dim for _ in range(dim)]
    for sq in b['squares']:
        d = rat(sq["d"]); _req(d > 0, "block square weight must be > 0")
        v = [rat(x) for x in sq['v']]
        for i in range(dim):
            if v[i]:
                for j in range(dim):
                    Q[i][j] += d * v[i] * v[j]
    te = set(tuple(sorted(e)) for e in b['type_edges'])
    blocks.append((k, a, te, fam, [[toint(x, SQ) for x in row] for row in Q]))

terms = []  # (kind, name, k, d, a, te, fam, payload)
for c in cert['cons']:
    k, d, a = c['k'], c['d'], c['mprime']
    fam = get_family(k, k + a, c['mult_flags'])
    lam = [rat(x) for x in c["lam"]]; _req(all(x >= 0 for x in lam), "constraint multiplier < 0")
    terms.append(('cons', c['name'], k, d, a, set(tuple(sorted(e)) for e in c['type_edges']), fam, [toint(x, SQ) for x in lam]))
for c in cert['loc']:
    k, d = c['k'], c['d']
    dim = len(c['flags'])
    Q = [[F(0)] * dim for _ in range(dim)]
    for sq in c['squares']:
        dd = rat(sq["d"]); _req(dd > 0, "loc square weight must be > 0")
        v = [rat(x) for x in sq['v']]
        for i in range(dim):
            if v[i]:
                for j in range(dim):
                    Q[i][j] += dd * v[i] * v[j]
    terms.append(('loc', c['name'], k, d, c['ml'] if d else (N8 - k) // 2, set(tuple(sorted(e)) for e in c['type_edges']),
                  None, (c['flags'], Q)))
# resolve loc families with declared size
fixed = []
for t in terms:
    if t[0] == 'loc':
        kind, name, k, d, a, te, _, (flags, Q) = t
        fixed.append((kind, name, k, d, a, te, get_family(k, k + a, flags), [[toint(x, SQ) for x in row] for row in Q]))
    else:
        fixed.append(t)
terms = fixed

def induced_type(adj, roots):
    return set((i, j) for i in range(len(roots)) for j in range(i + 1, len(roots)) if roots[j] in adj[roots[i]])

def host_total(adj):
    V = list(range(N8))
    base = F(0)
    buckets = {}
    # square blocks
    for (k, a, te, fam, Q) in blocks:
        acc = 0; cnt = 0
        for roots in itertools.permutations(V, k):
            rest = [v for v in V if v not in roots]
            ok = induced_type(adj, roots) == te
            for y in itertools.combinations(rest, a):
                z = tuple(v for v in rest if v not in y)
                cnt += 1
                if ok:
                    fy = fam[code_of(adj, list(roots) + list(y))]
                    fz = fam[code_of(adj, list(roots) + list(z))]
                    acc += Q[fy][fz]
        _req(cnt == perm(N8, k) * comb(N8 - k, a), "block permutation count mismatch")
        base += F(acc, cnt * SQ)
    for (kind, name, k, d, a, te, fam, P) in terms:
        side = SIDE.get(name)
        cnt = 0
        per = {}
        for roots in itertools.permutations(V, k):
            ok = induced_type(adj, roots) == te
            rest = [v for v in V if v not in roots]
            for roles in itertools.permutations(rest, d):
                rest2 = [v for v in rest if v not in roles]
                if not ok:
                    if kind == 'cons':
                        cnt += comb(len(rest2), a)
                    else:
                        cnt += comb(len(rest2), a) * comb(len(rest2) - a, a)
                    continue
                Nv, Dv = nd(name, adj, roots, roles)
                g = Nv - KAPPA * Dv
                inner = 0
                for y in itertools.combinations(rest2, a):
                    if kind == 'cons':
                        cnt += 1
                        if g:
                            inner += P[fam[code_of(adj, list(roots) + list(y))]]
                    else:
                        rest3 = [v for v in rest2 if v not in y]
                        for z in itertools.combinations(rest3, a):
                            cnt += 1
                            if g:
                                inner += P[fam[code_of(adj, list(roots) + list(y))]][fam[code_of(adj, list(roots) + list(z))]]
                if g and inner:
                    key = frozenset(roots)
                    per[key] = per.get(key, 0) + g * inner
        for key, val in per.items():
            val = val / (cnt * SQ)
            if side is None:
                base += val
            else:
                buckets.setdefault(key, [F(0), F(0)])[0 if side == 'C' else 1] += val
    return base + sum(max(c, n) for c, n in buckets.values())

if __name__ == '__main__':
    levels = census(N8)
    print('census', [len(levels[i]) for i in range(N8 + 1)], flush=True)
    hosts = levels[N8]
    SH = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    NS = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    idxs = [i for i in range(len(hosts)) if i % NS == SH]
    if len(sys.argv) > 6 and sys.argv[6] == 'rev':
        idxs = idxs[::-1]
    if HOSTLIM:
        idxs = idxs[:HOSTLIM]
    worst = None; nonneg = 0
    for i in idxs:
        adj = hosts[i]
        t = host_total(adj)
        print('HOST', i, t, sorted((a, b) for a in range(N8) for b in adj[a] if a < b), flush=True)
        if t >= 0: nonneg += 1
        if worst is None or t > worst[0]:
            worst = (t, i, sorted((a, b) for a in range(N8) for b in adj[a] if a < b))
    print('kappa', KAPPA, 'hosts', len(idxs), 'nonneg', nonneg)
    print('worst', worst[0], float(worst[0]), 'edges', worst[2])
    if nonneg > 0 or worst is None or worst[0] >= 0:
        print(f"INDEPENDENT_EVAL_FAIL: hosts={len(idxs)} nonneg={nonneg} worst={worst[0] if worst else None}")
        sys.exit(1)
    print(f"INDEPENDENT_EVAL_PASS: hosts={len(idxs)} nonneg=0 worst={worst[0]}")
