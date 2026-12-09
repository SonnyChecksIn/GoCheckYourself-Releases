"""structure.py -- layer/prime table (MANUSCRIPT.md Sec. 6) from data/tables/exceptional_n*.json; writes data/structure_table.json."""
import json, math, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from ntlib import factor
OLD = os.path.join(os.path.dirname(__file__), '..', 'data', 'tables')
def k_of(u, e):
    k, x = 1, u % e
    while x != 1: x = x * u % e; k += 1
    return k
res = {}
for n in range(2, 31, 2):
    N = n + 2
    d = json.load(open(os.path.join(OLD, f'exceptional_n{n}.json')))
    rows = d['rows']
    L = 1; primes = set(); fk = {}
    for r in rows:
        e = r['e']; L = L * e // math.gcd(L, e); primes |= set(factor(e))
        for m in r['S']:
            u = (1 - m) % e; k = k_of(u, e); fk.setdefault(k, set()).add(e)
    res[n] = dict(N=N, count=len(rows), lcm=L, lcm_factored=factor(L), primes=sorted(primes),
                  by_f={k: sorted(v) for k, v in sorted(fk.items())})
    print(f"n={n:2d} N={N:2d} #e={len(rows):3d} primes={sorted(primes)} lcm={'*'.join(f'{p}^{a}' if a>1 else str(p) for p,a in factor(L).items())}")
    print("      f -> #e:", {k: len(v) for k, v in sorted(fk.items())})
json.dump(res, open(os.path.join(os.path.dirname(__file__), '..', 'data', 'structure_table.json'), 'w'), indent=1, default=str)
