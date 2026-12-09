#!/usr/bin/env python3
"""Summary table from data/tables/exceptional_n*.json: inherited (Lemma L1) vs new-at-this-n rows, L2 family."""
import json, glob, os
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "tables")
runs = {}
for f in glob.glob(os.path.join(DATA, "exceptional_n*.json")):
    d = json.load(open(f)); runs[d["n"]] = d
out = []
for n in sorted(runs):
    d = runs[n]; N = n + 2
    inh = set()
    for n1 in runs:
        if n1 < n and N % (n1 + 2) == 0:
            inh |= {r["e"] for r in runs[n1]["rows"] if r["e"] <= d["E_bound"]}
    fam = {2 * (2 ** K - 1) for K in range(3, N + 1) if N % K == 0}
    es = [r["e"] for r in d["rows"]]
    primes_A = [p for p in range(2, N + 2) if all(p % q for q in range(2, p)) and N % (p - 1) == 0]
    out.append({"n": n, "E_bound": d["E_bound"], "denominators": len(es), "residue_classes": d["num_residue_classes"],
                "max_e": max(es) if es else None, "inherited_from_smaller_n": len([e for e in es if e in inh]),
                "new_at_this_n": len([e for e in es if e not in inh]), "L2_family_in_range": sorted(e for e in fam if e <= d["E_bound"]),
                "L2_family_beyond_bound": sorted(e for e in fam if e > d["E_bound"]), "primes_p_with_(p-1)|n+2": primes_A})
json.dump({"label": "COMPUTED (derived from data/tables/exceptional_n*.json)", "table": out}, open(os.path.join(DATA, "summary.json"), "w"), indent=1)
for r in out: print(r)
