"""bound.py N  --  effective candidate list for exceptional Klein denominators, N = n+2 (n even).

Reduction (PROVED in PROOF-n4.md, Sec. 2-3):  e is an exceptional denominator for dimension n iff
there is a unit u mod e with u^N = 1, -1 not in <u>, and sum_{h in <u>} <t h>_e = |<u>| e / 2 for every unit t.
Write e = prod q_i (prime powers), u_i = u mod q_i, W_i = <-1, u_i> <= G_i = (Z/q_i)^*, Gamma_i = G_i / W_i.
  A = {i : Gamma_i = 1}      (then phi(q_i) <= 2N, so p_i lies in the finite set P_A(N))
  B = {j : Gamma_j != 1}
Lemma C (covering inequality): for every nonempty S <= B,
      1 <= sum_{j in S} 1/|Gamma_j| + sum_{i in A} 1/ord_{Gamma_S}(p_i),     Gamma_S = prod_{j in S} Gamma_j.
Consequence: for j in B some p in P_A has ord_{Gamma_j}(p) <= R := 2|P_A|, hence q_j | p^{N r} - 1, r <= R.
This script: (1) computes P_A(N); (2) lists every prime power q dividing p^{Nr}-1 (p in P_A, r <= R) together
with every local u; (3) runs an exact DFS over all e = (A-part)(B-part) obeying Lemma C for every subset S;
(4) writes the surviving (e, u) candidates to data/candidates_N{N}.json for the exact test (exact_test.c).
"""
import sys, json, math, itertools, time
from fractions import Fraction
sys.path.insert(0, __import__('os').path.dirname(__file__))
from ntlib import factor, divisors_from, phi_pp, mult_order, is_prime

N = int(sys.argv[1])
OUT = sys.argv[2] if len(sys.argv) > 2 else f"data/candidates_N{N}.json"
t0 = time.time()


def _req(cond, msg):
    if not cond:
        raise ValueError(msg)


def roots_N(p, a):
    """all u mod q=p^a with u^N = 1 (exact)."""
    q = p ** a
    if q <= 200000:
        return [u for u in range(1, q) if u % p and pow(u, N, q) == 1]
    _req(p != 2, "expected odd prime")
    ph = phi_pp(p, a); fac = factor(ph)
    # primitive root mod p^a
    g = 2
    while True:
        if all(pow(g, ph // r, q) != 1 for r in fac):
            break
        g += 1
    d = math.gcd(N, ph)
    z = pow(g, ph // d, q)
    return sorted(pow(z, i, q) for i in range(d))


def subgroup(gens, q):
    S = {1}; frontier = [1]
    while frontier:
        x = frontier.pop();
        for g in gens:
            y = x * g % q
            if y not in S:
                S.add(y); frontier.append(y)
    return S


def local(p, a, u):
    q = p ** a
    W = subgroup([q - 1, u], q)
    ph = phi_pp(p, a)
    gam = ph // len(W)
    return q, W, gam

# ---- (1) A-type prime powers: Gamma = 1 forces phi(q) = |W| <= 2N
Atype = []   # (p, a, q, u)
for q in range(2, 2 * N * N + 10):
    f = factor(q)
    if len(f) != 1:
        continue
    (p, a), = f.items()
    if phi_pp(p, a) > 2 * N:
        continue
    for u in roots_N(p, a):
        qq, W, gam = local(p, a, u)
        if gam == 1:
            Atype.append((p, a, q, u))
PA = sorted({x[0] for x in Atype})
R = 2 * len(PA)
print(f"N={N}: A-type prime powers {sorted({x[2] for x in Atype})}, P_A={PA}, R={R}", file=sys.stderr)

# ---- (2) candidate B prime powers: q | p^{N r} - 1, p in P_A, r <= R
maxexp = {}   # prime l -> max a with l^a | p^{Nr}-1 for some p != l in P_A, r <= R
for p in PA:
    for r in range(1, R + 1):
        x = p ** (N * r) - 1
        # factor via cyclotomic pieces is automatic in factor(); numbers here are < 1e60 -> split by Phi_d
        fac = {}
        for d in divisors_from(factor(N * r)):
            # Phi_d(p) exactly
            val = 1
            # Phi_d(x) = prod_{k|d} (x^k - 1)^{mu(d/k)}
            num, den = 1, 1
            for k in divisors_from(factor(d)):
                m = d // k; mf = factor(m)
                if any(e > 1 for e in mf.values()):
                    continue
                if len(mf) % 2 == 0:
                    num *= p ** k - 1
                else:
                    den *= p ** k - 1
            val = num // den
            _req(val * den == num, f"Phi_d division not exact: d={d}, p={p}")
            for l, e in factor(val).items():
                fac[l] = fac.get(l, 0) + e
        chk = 1
        for l, e in fac.items():
            chk *= l ** e
        _req(chk == x, f"cyclotomic factorization mismatch for p={p}, r={r}")
        for l, e in fac.items():
            if l != p:
                maxexp[l] = max(maxexp.get(l, 0), e)
print(f"candidate primes for B: {len(maxexp)} (largest {max(maxexp)})", file=sys.stderr)

Bcand = []   # dicts
for l in sorted(maxexp):
    for a in range(1, maxexp[l] + 1):
        q = l ** a
        rts = roots_N(l, a)
        phfac = factor(phi_pp(l, a))
        for u in rts:
            qq, W, gam = local(l, a, u)
            if gam == 1:
                continue   # A-type: handled in A list
            ords = {}
            for p in PA:
                if p == l:
                    continue
                og = mult_order(p % q, q, phfac)
                # ord in Gamma = least divisor r of og with p^r in W
                ords[p] = min(r for r in divisors_from(factor(og)) if pow(p, r, q) in W)
            # singleton inequality with the most permissive A-set (all of P_A except l)
            s = Fraction(1, gam) + sum(Fraction(1, o) for o in ords.values())
            if s >= 1:
                Bcand.append(dict(l=l, a=a, q=q, u=u, gam=gam, ords=ords))
print(f"B-type (q,u) passing singleton test: {len(Bcand)} over {len({b['q'] for b in Bcand})} prime powers", file=sys.stderr)

# ---- (3') optional: hand the DFS to C (src/dfs.c) -- same Lemma C conditions, conservative floating test
if '--emit' in sys.argv:
    path = sys.argv[sys.argv.index('--emit') + 1]
    with open(path, 'w') as fh:
        Aopts = {p: [None] + [x for x in Atype if x[0] == p] for p in PA}
        for Achoice in itertools.product(*[Aopts[p] for p in PA]):
            Ael = [x for x in Achoice if x is not None]
            Aprimes = sorted({x[0] for x in Ael})
            if not Aprimes:
                continue
            Bl = [b for b in Bcand if b['l'] not in Aprimes and
                  Fraction(1, b['gam']) + sum(Fraction(1, b['ords'][p]) for p in Aprimes) >= 1]
            Bl.sort(key=lambda b: (b['l'], b['a'], b['u']))
            fh.write(f"BLOCK {N} {len(Ael)} " + " ".join(f"{x[2]} {x[3]}" for x in Ael) +
                     f" {len(Aprimes)} {len(Bl)}\n")
            for b in Bl:
                fh.write(f"{b['q']} {b['l']} {b['u']} {b['gam']} " + " ".join(str(b['ords'][p]) for p in Aprimes) + "\n")
    print("emitted", path, file=sys.stderr)
    sys.exit(0)

# ---- (3) DFS
def lcm(a, b):
    return a * b // math.gcd(a, b)

cands = []
n_nodes = 0
Aopts = {p: [None] + [x for x in Atype if x[0] == p] for p in PA}
for Achoice in itertools.product(*[Aopts[p] for p in PA]):
    Ael = [x for x in Achoice if x is not None]
    Aprimes = {x[0] for x in Ael}
    if not Aprimes:
        # Lemma C with S = B forces B empty, so e = 1: nothing
        continue
    Bl = [b for b in Bcand if b['l'] not in Aprimes and
          Fraction(1, b['gam']) + sum(Fraction(1, b['ords'][p]) for p in Aprimes) >= 1]
    Bl.sort(key=lambda b: (b['l'], b['a'], b['u']))

    def ok_with(chosen, new):
        # every subset S of chosen+[new] containing new must satisfy Lemma C
        k = len(chosen)
        for mask in range(1 << k):
            S = [chosen[i] for i in range(k) if mask >> i & 1] + [new]
            s = sum(Fraction(1, b['gam']) for b in S)
            for p in Aprimes:
                o = 1
                for b in S:
                    o = lcm(o, b['ords'][p])
                s += Fraction(1, o)
            if s < 1:
                return False
        return True

    def dfs(start, chosen, used):
        global n_nodes
        n_nodes += 1
        cands.append((Ael, list(chosen)))
        for i in range(start, len(Bl)):
            b = Bl[i]
            if b['l'] in used:
                continue
            if ok_with(chosen, b):
                chosen.append(b); used.add(b['l'])
                dfs(i + 1, chosen, used)
                chosen.pop(); used.discard(b['l'])
    dfs(0, [], set())

# CRT assemble
def crt(pairs):
    x, m = 0, 1
    for r, q in pairs:
        # x = r mod q
        t = (r - x) * pow(m, -1, q) % q
        x += m * t; m *= q
    return x % m, m

out = []
for Ael, Bs in cands:
    pairs = [(x[3], x[2]) for x in Ael] + [(b['u'], b['q']) for b in Bs]
    u, e = crt(pairs)
    if e < 3:
        continue
    out.append(dict(e=e, u=u, A=[x[2] for x in Ael], B=[b['q'] for b in Bs]))
es = sorted({c['e'] for c in out})
print(f"DFS nodes {n_nodes}; candidate (e,u) pairs {len(out)}; distinct e {len(es)}; max e {max(es)}; "
      f"time {time.time()-t0:.1f}s", file=sys.stderr)
json.dump(dict(N=N, P_A=PA, R=R, A_type=sorted({x[2] for x in Atype}),
               B_prime_powers=sorted({b['q'] for b in Bcand}),
               n_candidates=len(out), max_e=max(es), candidates=out), open(OUT, 'w'))
