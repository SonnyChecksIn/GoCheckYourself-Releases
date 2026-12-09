# Second read: exact integer check of the parameter comparisons (Cor. 1, Problem 3.5).
# f = survival of one test: F2 rank>=2 -> 5/8; F2 rank-1 only -> 3/4; odd p -> (2p-1)/p^2.
# Tree of k tests has height 2(k-1) and survival <= f^k. Pseudo-solution (d,e,gamma) is refuted iff some tree of
# height <= e has survival < gamma (Def 3.1 asks survival >= gamma for EVERY tree).
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("Direct execution refused (B13-R10.1): archival supplementary source only; run 'python3 -B -O -I -S verify.py' from the package root.\n")
    raise SystemExit(2)

from fractions import Fraction as Fr
import math
def kmin(f, S):            # least k with f^k < 1/S  (exact)
    k = 1
    while not (f ** k * S < 1): k += 1
    return k
def primes(N):
    return [q for q in range(2, N) if all(q % r for r in range(2, int(q ** .5) + 1))]
def f_of(p, rank1_f2=False):
    if p == 2: return Fr(3, 4) if rank1_f2 else Fr(5, 8)
    return Fr(2 * p - 1, p * p)
# Corollary 1: for every S>=1 and every real h with e^(h/p) >= 2S^2, need 2(k-1) <= h + log2 S.
# Worst case is the least admissible h, h0 = p*ln(2 S^2) (ENS accuracy is an integer >= h0; using real h0 is conservative).
bad = []
for p in primes(120):
    for S in list(range(1, 5000)) + [2 ** t for t in range(13, 200, 3)]:
        f = f_of(p); k = kmin(f, S)
        h0 = p * math.log(2 * S * S)
        if 2 * (k - 1) > h0 + math.log2(S) + 1e-9: bad.append((p, S))
print("Cor.1 failures (p<120, S up to 2^197):", bad[:10], "count", len(bad))
# the 2.95 vs 3.77 constants at p=2
print("p=2 slope of tree height per log2 S: 2/log2(8/5) =", 2 / math.log2(8 / 5))
print("p=2 slope of allowed height h0+log2 S per log2 S: 2p ln2 + 1 =", 4 * math.log(2) + 1, "(+ intercept 2 ln2 =", 2 * math.log(2), ")")
print("p=2 rank-1 slope 2/log2(4/3) =", 2 / math.log2(4 / 3))
fail1 = [S for S in [2 ** t for t in range(1, 400)] if 2 * (kmin(Fr(3, 4), S) - 1) > 2 * math.log(2 * S * S) + math.log2(S)]
print("rank-1-only at F2 smallest failing S = 2^t, t =", (int(math.log2(fail1[0])) if fail1 else None))
# Problem 3.5: params (d,e,gamma) = ((log2 n)^r, r log2 n, n^-r). Refuted iff exists k: 2(k-1) <= r log2 n and f^k < n^-r.
def refuted(p, r, n, base2=True):
    e = r * (math.log2(n) if base2 else math.log(n))
    k = int(math.floor(e / 2 + 1e-12)) + 1     # max k allowed by height
    return f_of(p) ** k * Fr(n) ** r < 1 if n < 10 ** 6 else (k * math.log(1 / float(f_of(p))) > r * math.log(n))
for base2 in (True, False):
    print("Problem 3.5, log base", "2" if base2 else "e")
    for p in primes(40):
        ok_all = all(refuted(p, r, n, base2) for r in (1, 2, 3, 5) for n in [2 ** t for t in range(4, 300)])
        print("  p =", p, "1/f =", float(1 / f_of(p)), "refuted for all tested (r,n)?", ok_all)
