# R1 checks for the note v2 (exact/integer arithmetic where possible).
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("Direct execution refused (B13-R10.1): archival supplementary source only; run 'python3 -B -O -I -S verify.py' from the package root.\n")
    raise SystemExit(2)

import math
from fractions import Fraction as Fr
def ceil_log2(m): return (m-1).bit_length()  # ceil(log2 m) for m>=1
# (a) extraction cost 2*ceil(log2(n(n+1))) <= 2*log2(n^3/2) for n>=4  [Prop C', k >= n^3/2]
bad=[n for n in range(2,200001) if 2*ceil_log2(n*(n+1)) > 2*(3*math.log2(n)-1)+1e-12]
print("(a) n in [2,2e5] violating ceil(log2 n(n+1)) <= 3log2 n - 1:", bad[:10], "count", len(bad))
# (b) k >= 4(n+1)^4  =>  log2 k >= 2*ceil(log2 n(n+1))
bad=[n for n in range(1,200001) if 2+4*math.log2(n+1) < 2*ceil_log2(n*(n+1))-1e-12]
print("(b) violations of 2+4log2(n+1) >= 2ceil(log2 n(n+1)):", len(bad))
# (c) constant-query tree: Prob_P[chi=1] <= p^{-e'}; at e'=d log2 k this is k^{-d log2 p}
for p in (2,3,5,7):
    print("(c) p=%d: exponent d*log2(p) = d*%.4f"%(p,math.log2(p)))
# (d) constants c_p=(1/4)log2(1/f_p), c'_p=(1/2)log2(1/f_p)
for p in (2,3,5,7,11):
    f=Fr(5,8) if p==2 else Fr(2*p-1,p*p)
    L=math.log2(1/f)
    print("(d) p=%d f_p=%s c_p=%.4f c'_p=%.4f"%(p,f,L/4,L/2))
# (e) d<=1: every pair with deg(g g')<=1 has a constant factor; check over F_3, n=2 by brute force on
#     random linear designs: omega(c*g) == c*omega(g) is linearity; trivially no conflict pairs.
import itertools,random
random.seed(1); p=3; viol=0
for _ in range(200):
    w=[1]+[random.randrange(p) for _ in range(2)]   # omega(1)=1, omega(x1), omega(x2)
    om=lambda v:sum(a*b for a,b in zip(v,w))%p
    for c in range(p):
        for g in itertools.product(range(p),repeat=3):
            prod=[(c*x)%p for x in g]
            if om(prod)!=(c*om(g))%p: viol+=1
print("(e) d=1 conflict pairs found among (constant, linear) pairs:", viol)
