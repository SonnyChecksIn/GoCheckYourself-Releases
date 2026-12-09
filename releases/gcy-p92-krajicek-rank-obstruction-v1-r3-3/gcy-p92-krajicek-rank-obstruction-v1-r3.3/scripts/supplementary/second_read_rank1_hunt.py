# Second read: hunt for a rank-1 defect matrix over F3 (claim B05: "rank exactly 1 occurs")
# under the fit hypothesis (all axioms of degree <= d, Boolean-unsat). Random low-degree systems.
# Archival supplementary source (B13-R10.1): direct execution refused; run 'python3 -B -O -I -S verify.py' from package root.
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("Direct execution refused (B13-R10.1): archival supplementary source only; run 'python3 -B -O -I -S verify.py' from the package root.\n")
    raise SystemExit(2)

import sys, random, itertools, importlib.util
spec = importlib.util.spec_from_file_location("atk", sys.argv[1]); atk = importlib.util.module_from_spec(spec)
sys.argv = [sys.argv[0]]; spec.loader.exec_module(atk)
p = 3; rnd = random.Random(11); hits = []; tried = 0; withdes = 0
def boolean_unsat(ax, n):
    for x in itertools.product((0,1), repeat=n):
        if all(sum(c * all(x[i] ** e[i] if e[i] else 1 for i in range(n)) for e, c in f.items()) % p == 0 for f in ax):
            return False
    return True
while tried < 2500 and len(hits) < 2:
    tried += 1
    n = rnd.choice([2, 3]); d = 2
    M = atk.monos(n, 1) if rnd.random() < 0.6 else [m for m in atk.monos(n, 2) if max(m) <= 1]
    ax = []
    for _ in range(rnd.randint(1, 3)):
        f = {m: rnd.randrange(p) for m in M}; f = {m: c for m, c in f.items() if c}
        if f: ax.append(f)
    if not ax or not boolean_unsat(ax, n): continue
    r = atk.check_system("rand F3 deg<=2", atk.booleans(n, p) + ax, n, d, p, rnd)
    if r["status"] != "ok": continue
    withdes += 1
    if r["minrank"] == 1: hits.append((ax, r))
print("tried", tried, "with designs", withdes, "rank-1 hits", len(hits))
for ax, r in hits: print(ax, r)
