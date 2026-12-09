"""Planted controls for the P2 proof note."""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write(
        "Direct execution refused (B13-R10.1): run 'python3 -B -O -I -S verify.py' from the package root instead.\n"
    )
    raise SystemExit(2)

import sys


def main() -> None:
    import sys, math, itertools
    sys.path.insert(0, '../2026-12-07-hodge-handcheck-claude')
    from handcheck_lib import S_tilde, vec
    import flint
    def rk(rows): return flint.fmpq_mat(rows).rank()
    ok = 0
    # C1: a 4-tuple with a+b+c+e = 2d that FAILS the weight condition for some unit t must leave Q.S~ (rank goes up)
    for d in (35, 55, 110):
        S = [list(r) for r in {tuple(r) for r in S_tilde(d)}]; r0 = rk(S)
        units = [t for t in range(1, d) if math.gcd(t, d) == 1]
        found = None
        for a, b, c in itertools.combinations(range(1, d), 3):
            e = 2*d - a - b - c
            if not (0 < e < d): continue
            xs = (a, b, c, e)
            if any(sum((t*x) % d for x in xs) != 2*d for t in units):
                found = xs; break
        up = rk(S + [vec(found, d)]) > r0
        print(f"C1 d={d}: non-weight tuple {found} leaves Q.S~: {up}"); ok += up
    # C2: at d=14 the odd function supported on order-7 points (quadratic character mod 7) is in Ann(S~)
    #     and lies in the span of the Bernoulli twists (Euler-factor case chi(2)=1 of the proof)
    d = 14; chi = {1:1, 2:1, 4:1, 3:-1, 5:-1, 6:-1}
    g = [chi[(a//2) % 7] if a % 2 == 0 else 0 for a in range(1, d)]
    S = S_tilde(d)
    inann = all(sum(x*y for x, y in zip(r, g)) == 0 for r in S)
    T = [[flint.fmpq(2*((t*a) % d) - d, 2*d) for a in range(1, d)] for t in range(1, d) if math.gcd(t, d) == 1]
    inspan = rk(T + [[flint.fmpq(v) for v in g]]) == rk(T)
    print(f"C2 d=14: g in Ann(S~) {inann}, g in twist span {inspan}"); ok += inann and inspan
    # C3: perturb one generator of S~_35 -> annihilator dim must drop below phi/2 or twists stop killing it
    d = 35; S = [list(r) for r in {tuple(r) for r in S_tilde(d)}]; S[0] = S[0][:]; S[0][0] += 1
    T = [[flint.fmpq(2*((t*a) % d) - d, 2*d) for a in range(1, d)] for t in range(1, d) if math.gcd(t, d) == 1]
    broken = any(sum(f[i]*S[0][i] for i in range(d-1)) != 0 for f in T)
    print(f"C3 d=35: perturbed generator detected by a twist functional: {broken}"); ok += broken
    print(f"planted controls caught: {ok}/5")
