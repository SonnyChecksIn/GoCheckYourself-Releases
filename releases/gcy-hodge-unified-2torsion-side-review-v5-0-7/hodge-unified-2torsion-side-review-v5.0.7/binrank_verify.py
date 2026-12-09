#!/usr/bin/env python3
"""R3-B: standard-library binary-rank completeness check for the degree-660 primitive class.
Independent of FLINT/SNF. Generator definitions copied verbatim from verify_e1_e5_exact.py
(exact_s_tilde_d_gens, enumerate_grade2_hodge) so L_d is the same lattice.

Facts used:
  (F1) For any integer lattice M, rQ(M) - rank_F2(M mod 2) = #even Smith factors = dim_F2 (T(M) (x) F2).
  (F2) P2: Q.L_d = {v : sum_a v_a B1(ta/d) = 0 for all units t}; rank = d-1-phi(d)/2.
  (F3) Q1 (exponent two, cites Kubert): T(L_d) is killed by 2, so (F1) gives dim T exactly.
Membership of a vector in L_d^sat is checked exactly with (F2) (Fractions).
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write(
        "Direct execution refused (B13-R10.1): run 'python3 -B -O -I -S verify.py' from the package root instead.\n"
    )
    raise SystemExit(2)

import json, math, sys
from fractions import Fraction
from pathlib import Path

def require(c, m):
    if not c: raise SystemExit("VERIFICATION_FAILED: " + m)

def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def exact_s_tilde_d_gens(d):
    gens = []
    for sub_d in range(2, d + 1):
        if d % sub_d != 0: continue
        scale = d // sub_d
        for i in range(1, (sub_d + 1) // 2):
            gens.append(((i * scale) % d, ((sub_d - i) * scale) % d))
        if sub_d % 2 == 0:
            gens.append((((sub_d // 2) * scale) % d,))
        for p in prime_factors(sub_d):
            step = sub_d // p
            for i in range(1, sub_d):
                if i % step == 0: continue
                tup = [(((i + r * step) % sub_d) * scale) % d for r in range(p)]
                tup.append((((-p * i) % sub_d) * scale) % d)
                if p == 2: tup.append(((sub_d // 2) * scale) % d)
                gens.append(tuple(tup))
    return gens

def enumerate_grade2_hodge(d):
    units = [t for t in range(1, d // 2 + 1) if math.gcd(t, d) == 1]
    res, tgt = [], 2 * d
    for a in range(1, d // 2 + 1):
        for b in range(a, d - a):
            if a + b == d: continue
            rem = tgt - a - b
            for c in range(max(b, rem - (d - 1)), rem // 2 + 1):
                e = rem - c
                if e <= c - 1 or e >= d: continue
                if a + c == d or a + e == d or b + c == d or b + e == d or c + e == d: continue
                if all(((t*a) % d) + ((t*b) % d) + ((t*c) % d) + ((t*e) % d) == tgt for t in units[1:]):
                    res.append((a, b, c, e))
    return res

def to_vec(tup, d):
    v = [0] * (d - 1)
    for x in tup: v[x - 1] += 1
    return v

def lift_vec(v, q, D):
    m = D // q; out = [0] * (D - 1)
    for j, c in enumerate(v):
        if c: out[m * (j + 1) - 1] = c
    return out

def rank_modp(rows, p):
    """Row rank over F_p. p == 2 uses packed bit vectors."""
    if p == 2:
        piv = {}
        for r in rows:
            x = 0
            for j, c in enumerate(r):
                if c & 1: x |= 1 << j
            while x:
                b = x.bit_length() - 1
                if b in piv: x ^= piv[b]
                else: piv[b] = x; break
        return len(piv)
    piv = {}  # lead col -> normalized row (dict col->val)
    for r in rows:
        x = {j: c % p for j, c in enumerate(r) if c % p}
        while x:
            b = max(x)
            if b in piv:
                f = x[b]; pr = piv[b]
                for j, c in pr.items():
                    nv = (x.get(j, 0) - f * c) % p
                    if nv: x[j] = nv
                    else: x.pop(j, None)
            else:
                inv = pow(x[b], -1, p)
                piv[b] = {j: c * inv % p for j, c in x.items()}; break
    return len(piv)

def B1(fr):
    return fr - math.floor(fr) - Fraction(1, 2)

def in_QL(v, d):
    """Exact test via P2: v in Q.L_d iff sum_a v_a B1(ta/d) = 0 for all units t."""
    for t in range(1, d):
        if math.gcd(t, d) != 1: continue
        s = sum(c * B1(Fraction(t * (a + 1), d)) for a, c in enumerate(v) if c)
        if s != 0: return False
    return True

def phi(n): return sum(1 for t in range(1, n + 1) if math.gcd(t, n) == 1)

BIGP = [1000003, 998244353]

def lattice(d):
    return [to_vec(g, d) for g in exact_s_tilde_d_gens(d) + enumerate_grade2_hodge(d)]

def main():
    root = Path(__file__).resolve().parent
    C = json.loads((root / "p660_exact_certificates.json").read_text())
    D = 660; out = {}
    L = {}
    for d in (60, 132, 220, 330, 660):
        L[d] = lattice(d)
        rQ = d - 1 - phi(d) // 2
        rp = [rank_modp(L[d], p) for p in BIGP]
        r2 = rank_modp(L[d], 2)
        require(all(x == rQ for x in rp), f"d={d}: big-prime ranks {rp} != P2 rank {rQ}")
        out[d] = dict(rQ=rQ, r2=r2, dimT=rQ - r2, ngens=len(L[d]))
        print(f"[d={d}] gens={len(L[d])} rQ={rQ} (P2; big-prime ranks agree) r2={r2} dimT={rQ-r2}", flush=True)
    # Source completeness: H_q = L_q + listed basis; need basis in L_q^sat and rank_F2(H_q) == rQ(q).
    src_lifts = []
    for q in (60, 132, 220, 330):
        s = C["sources"][str(q)]
        basis = [b["vector"] for b in s["torsion_basis"]]
        require(len(basis) == out[q]["dimT"], f"q={q}: {len(basis)} basis vectors listed but dimT={out[q]['dimT']}")
        for i, b in enumerate(basis):
            require(len(b) == q - 1 and in_QL(b, q), f"q={q} basis {i} not in Q.L_q")
            require(rank_modp(L[q] + [b], 2) == out[q]["r2"] + 1, f"q={q} basis {i} is 0 in T(L_q)/2 (not independent)")
        rH = rank_modp(L[q] + basis, 2)
        require(rH == out[q]["rQ"], f"q={q}: rank_F2(L_q + basis) = {rH} != rQ {out[q]['rQ']} (basis incomplete)")
        print(f"[q={q}] listed basis {len(basis)} vectors: in L^sat, independent mod L, complete (rank_F2 {rH} = rQ)", flush=True)
        src_lifts += [lift_vec(b, q, D) for b in basis]
    for v in src_lifts: require(in_QL(v, D), "a lift leaves Q.L_660")
    rAug = rank_modp(L[D] + src_lifts, 2)
    prim = out[D]["rQ"] - rAug
    inh = rAug - out[D]["r2"]
    print(f"[660] rank_F2(L660 + all {len(src_lifts)} source lifts) = {rAug}; inherited dim = {inh}; primitive dim = {prim}", flush=True)
    u = C["primitive_class_P660"]["u_prim_vector"]
    require(in_QL(u, D), "u_prim not in Q.L_660")
    rU = rank_modp(L[D] + src_lifts + [u], 2)
    require(rU == rAug + 1, "u_prim does not raise the augmented F2 rank (not primitive)")
    require(rU == out[D]["rQ"], f"after u_prim rank {rU} != rQ (P_660 not exhausted)")
    print(f"[660] u_prim in L^sat, independent of L660+all lifts, and exhausts the quotient (rank {rU} = rQ)", flush=True)
    res = dict(dims={str(k): v for k, v in out.items()}, rank_aug=rAug, inherited_dim=inh, primitive_dim=prim, rank_after_u=rU)
    # Planted faults: each must be caught.
    faults = 0
    b220 = [b["vector"] for b in C["sources"]["220"]["torsion_basis"]]
    if rank_modp(L[220] + b220[:1], 2) != out[220]["rQ"]: faults += 1; print("[PLANT] drop one q=220 basis vector -> incompleteness caught")
    up = list(u); up[0] += 1
    if not in_QL(up, D): faults += 1; print("[PLANT] perturb u_prim[0] -> leaves Q.L caught")
    if rank_modp(L[D] + src_lifts + [[2 * x for x in u]], 2) == rAug: faults += 1; print("[PLANT] replace u_prim by 2*u_prim -> no longer primitive caught")
    if (out[D]["rQ"] - out[D]["r2"]) != 4: faults += 1; print("[PLANT] false claim dimT(660)=4 -> rejected")
    L2 = [r for r in L[D] if not (r[109] or r[219])][:]  # drop all gens touching residues 110,220
    if rank_modp(L2, 2) != out[D]["r2"] or rank_modp(L2, BIGP[0]) != out[D]["rQ"]: faults += 1; print("[PLANT] drop generators touching 110/220 -> rank change caught")
    require(faults == 5, f"only {faults}/5 planted faults caught")
    res["planted_caught"] = "5/5"
    (root / "binrank_result.json").write_text(json.dumps(res, indent=1))
    print("ALL_BINRANK_CHECKS_PASS")
