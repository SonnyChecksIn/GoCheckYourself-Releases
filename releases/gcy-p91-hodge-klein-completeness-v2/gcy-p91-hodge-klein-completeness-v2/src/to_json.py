#!/usr/bin/env python3
"""Convert klein_exc output (lines: e count s1 s2 ...) into data/tables/exceptional_n{n}.json."""
import json, sys, math
def phi(n):
    r, x, p = n, n, 2
    while p*p <= x:
        if x % p == 0:
            while x % p == 0: x //= p
            r -= r//p
        p += 1
    if x > 1: r -= r//x
    return r
n, E, src, dst, stats = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
rows = []
for line in open(src):
    a = list(map(int, line.split()))
    if not a: continue
    e, c, S = a[0], a[1], a[2:]
    if len(S) != c:
        raise ValueError('residue count mismatch')
    rows.append({"e": e, "S": S, "phi_e": phi(e)})
out = {
  "label": "COMPUTED",
  "object": "exceptional denominators E^n(K) and residue sets S_e for Klein hypersurfaces Y_m^n (Pastrana-Villaflor arXiv:2611.29763 definitions)",
  "n": n, "N": n+2, "E_bound": E,
  "completeness": f"every e in [3, {E}] and every residue m mod e was searched by src/klein_exc.c; rows with e > {E} may exist (OPEN)",
  "engine": "src/klein_exc.c (gcc -O2)", "engine_stats": stats,
  "num_denominators": len(rows), "num_residue_classes": sum(len(r["S"]) for r in rows),
  "max_e": max((r["e"] for r in rows), default=None),
  "exceptional_character_count_rule": "for a given m: #exceptional characters of Y_m^n = sum of phi(e) over rows with (m mod e) in S",
  "rows": rows}
json.dump(out, open(dst, "w"), indent=1)
print(dst, len(rows))
