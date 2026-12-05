"""Identify the clearing factor c_k(r) with M_int,k(r) = c_k(r) * M_der,k(r) as an explicit
K * prod f_i(r)^e_i (exponents fitted on 24 radii), then confirm the exact equality at 90
further random rational radii (114 in all). Agreement at finitely many sampled radii is
evidence that the equality holds as an identity of rational functions; it is an
inference from sampling, not a proof (no degree bound for the re-derived side is
established here)."""
import json
import math
import random
import sys
from fractions import Fraction as Fq
import numpy as np
from exact_b import (BL, lhs, quad_from, Mint_at, ratio_check, w_T1, psi_T1, w_P1, w_P2,
                     w_BG, zero_w, F_T1, F_P1, F_P2, F_Tt, F_Pt)

FAC = {'r': lambda R: R, '1+r': lambda R: 1 + R, '8+5r': lambda R: 8 + 5 * R, '80+r2': lambda R: 80 + R * R,
       '500+r2': lambda R: 500 + R * R, '3+r2': lambda R: 3 + R * R, '16+r2': lambda R: 16 + R * R, '40+r2': lambda R: 40 + R * R}
names = list(FAC)


def jobs_at(R):
    def Tt(J, d): return lhs('T', R, J, 6 + d, w_BG, zero_w, F_Tt, d)
    def Pt(J12, d):
        L = 12 + d
        u, u1 = J12[0], J12[1]
        v = 12 * u / R ** 2 - J12[2]
        vp = -J12[3] + 12 * u1 / R ** 2 - 24 * u / R ** 3
        J = [u, u1, L * u / R ** 2 - v, -vp + L * u1 / R ** 2 - 2 * L * u / R ** 3, 0]
        return lhs('P', R, J, L, w_BG, zero_w, F_Pt, d)
    def tcoef(fn, k):
        def g(J):
            v0, v1, v2 = fn(J, 0), fn(J, 1), fn(J, 2)
            c2 = (v2 - 2 * v1 + v0) / 2; c1 = v1 - v0 - c2
            return [v0, c1, c2][k]
        return g
    j = {'T1': (lambda J: lhs('T', R, J, 2, w_T1, psi_T1, F_T1, 0), 2),
         'P1': (lambda J: lhs('P', R, J, 2, w_P1, zero_w, F_P1, 0), 2),
         'P2': (lambda J: lhs('P', R, J, 6, w_P2, zero_w, F_P2, 0), 6)}
    for k, nm in enumerate(('Ttail_M0', 'Ttail_M1', 'Ttail_M2')):
        j[nm] = (tcoef(Tt, k), 6)
    for k, nm in enumerate(('Ptail_M0', 'Ptail_M1', 'Ptail_M2')):
        j[nm] = (tcoef(Pt, k), 12)
    return j


def cvals(name, R):
    qf, L = jobs_at(R)[name]
    Mm, T = quad_from(qf, name, R, L)
    Mi = Mint_at(name, R)
    c, ok, bad = ratio_check(Mm, Mi)
    return c, ok


def main():
    fitR = [Fq(k, 3) for k in range(1, 25)]
    random.seed(3)
    verR = [Fq(random.randint(1, 4000), random.randint(1, 97)) for _ in range(90)]
    summary = {}
    for name in BL:
        cs = [cvals(name, R)[0] for R in fitR]
        A = np.array([[1.0] + [math.log(float(FAC[n](R))) for n in names] for R in fitR])
        y = np.array([math.log(float(c)) for c in cs])
        sol, *_ = np.linalg.lstsq(A, y, rcond=None)
        ex = [int(round(x)) for x in sol[1:]]
        def prodf(R):
            p = Fq(1)
            for n, e in zip(names, ex):
                p *= FAC[n](R) ** e
            return p
        Ks = {cs[i] / prodf(R) for i, R in enumerate(fitR)}
        ok_all = len(Ks) == 1
        K = next(iter(Ks))
        nver = 0
        for R in verR:
            c, ok = cvals(name, R)
            ok_all &= ok and (c == K * prodf(R))
            nver += 1
        summary[name] = {'c(r)': f"{K} * " + " * ".join(f"({n})^{e}" for n, e in zip(names, ex) if e),
                         'K_positive': bool(K > 0), 'exact_identity_all_radii': ok_all, 'n_radii_verified': nver + len(fitR),
                         'M_int_deg_r': BL[name]['deg_r']}
        print('exact_scale:', name, 'done', file=sys.stderr, flush=True)
    return summary


if __name__ == "__main__":
    print(json.dumps(main(), indent=1, default=str))
