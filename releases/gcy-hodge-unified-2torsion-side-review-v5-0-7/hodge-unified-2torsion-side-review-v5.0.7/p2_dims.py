"""P2 probe: compare dim Ann(S~_d) with phi(d)/2 and with the rank of the Bernoulli-twist functionals
f_t(a) = {t a / d} - 1/2 (t a unit residue), restricted to a in 1..d-1. Exact rationals via flint."""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write(
        "Direct execution refused (B13-R10.1): run 'python3 -B -O -I -S verify.py' from the package root instead.\n"
    )
    raise SystemExit(2)

import sys


def main() -> None:
    import sys, math
    sys.path.insert(0, '../2026-12-07-hodge-handcheck-claude')
    from handcheck_lib import S_tilde, B2
    import flint
    def rank_q(rows, ncols):
        if not rows: return 0
        return flint.fmpq_mat(rows).rank()
    def twist_rows(d):
        return [[flint.fmpq((2*((t*a) % d) - d), 2*d) for a in range(1, d)] for t in range(1, d) if math.gcd(t, d) == 1]
    def phi(d): return sum(1 for t in range(1, d+1) if math.gcd(t, d) == 1)
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    bad = 0
    for d in range(lo, hi+1):
        S = [list(r) for r in {tuple(r) for r in S_tilde(d)}]
        B = [list(r) for r in {tuple(r) for r in B2(d)}]
        rS = rank_q(S, d-1); ann = d-1-rS
        T = twist_rows(d); rT = rank_q(T, d-1)
        rL = rank_q(S+B, d-1) if B else rS
        # twists kill S~ and B2 exactly?
        kill = all(sum(f[i]*r[i] for i in range(d-1)) == 0 for f in T for r in S+B)
        ok = (ann == rT) and kill and rL == rS
        bad += not ok
        flag = "" if ok else "  <-- CHECK"
        if not ok or d % 10 == 0:
            print(f"d={d:4} ann={ann:3} phi/2={phi(d)//2:3} twistrank={rT:3} twists_kill_S+B={kill} P2={rL==rS} #B2={len(B)}{flag}", flush=True)
    print("mismatches:", bad)
