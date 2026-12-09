#!/usr/bin/env python3
"""Exact exceptional-character counts for (n, m) whose d(m) <= E_bound of the run.
If d <= E_bound then every divisor e of d was searched, so the list of exceptional
denominators for that m is complete (COMPUTED, exact).  #exceptional characters = sum phi(e)."""
import json, glob, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "..", "data", "tables")
out = {"label": "COMPUTED", "rule": "exceptional denominators of Y_m^n are the rows e with e | d(m) and m mod e in S_e; "
       "complete because d(m) <= E_bound; count = sum phi(e)", "entries": []}
for f in sorted(glob.glob(os.path.join(DATA, "exceptional_n*.json"))):
    D = json.load(open(f)); n, N, E = D["n"], D["N"], D["E_bound"]
    m = 3
    while True:
        md = (m - 1) ** N - 1; d = md // m
        if d > E: break
        dens = [r["e"] for r in D["rows"] if d % r["e"] == 0 and (m % r["e"]) in r["S"]]
        phis = {r["e"]: r["phi_e"] for r in D["rows"]}
        out["entries"].append({"n": n, "m": m, "d": d, "exceptional_denominators": dens,
                               "num_exceptional_characters": sum(phis[e] for e in dens)})
        m += 1
json.dump(out, open(os.path.join(DATA, "counts_small_m.json"), "w"), indent=1)
for x in out["entries"]:
    if x["exceptional_denominators"]: print(x)
print(len(out["entries"]), "entries")
