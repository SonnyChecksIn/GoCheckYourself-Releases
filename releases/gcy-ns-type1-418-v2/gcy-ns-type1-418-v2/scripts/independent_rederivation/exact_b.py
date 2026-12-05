"""Exact-rational version of part (b): same re-derivation as check_b.py, but in
fractions.Fraction univariate jets, so the re-derived matrix M_der(R) can be compared to the
certificate's M_int(R) for EXACT proportionality (M_int(R) = c(R) * M_der(R), c rational > 0).
The comparison is made at sampled rational radii and random rational jets."""
import json
import random
import sys
from fractions import Fraction as Fq
from pathlib import Path

CERT_PATH = Path(__file__).resolve().parents[2] / "certs" / "cert_theorem_A_Wmod.json"
CERT = json.loads(CERT_PATH.read_text(encoding="utf-8"))
FL = CERT['fluxes']
BL = CERT['blocks']
NORD = 2


class FJ:
    """truncated univariate Taylor jet with Fraction coefficients"""

    def __init__(self, c, n=NORD):
        self.n = n
        self.c = [Fq(x) for x in c[:n + 1]] + [Fq(0)] * (n + 1 - len(c[:n + 1]))

    @staticmethod
    def lift(x):
        return x if isinstance(x, FJ) else FJ([x], NORD)

    def __add__(self, o):
        o = FJ.lift(o); n = min(self.n, o.n)
        return FJ([self.c[i] + o.c[i] for i in range(n + 1)], n)
    __radd__ = __add__

    def __neg__(self):
        return FJ([-x for x in self.c], self.n)

    def __sub__(self, o):
        return self + (-FJ.lift(o))

    def __rsub__(self, o):
        return FJ.lift(o) - self

    def __mul__(self, o):
        o = FJ.lift(o); n = min(self.n, o.n)
        return FJ([sum(self.c[i] * o.c[k - i] for i in range(k + 1)) for k in range(n + 1)], n)
    __rmul__ = __mul__

    def inv(self):
        a0 = self.c[0]
        d = FJ([0] + self.c[1:], self.n)
        out = FJ([1 / a0], self.n)
        p = FJ([1], self.n)
        for k in range(1, self.n + 1):
            p = p * d
            out = out + p * (Fq((-1) ** k) / a0 ** (k + 1))
        return out

    def __truediv__(self, o):
        o = FJ.lift(o)
        return self * o.inv()

    def __rtruediv__(self, o):
        return FJ.lift(o) * self.inv()

    def d(self, v=0):
        return FJ([self.c[k + 1] * (k + 1) for k in range(self.n)], self.n - 1)

    @property
    def val(self):
        return self.c[0]


# ---------------- constants & weights (MANUSCRIPT Sec 3.3) ----------------
THETA = Fq(7, 10); A_ = 2 * THETA; B_ = 1 - THETA
MA = Fq(209, 50); EPS_D = Fq(1, 10000); EPS_E = Fq(1, 10000)
h = Fq(1, 2); q = Fq(1, 4)


def eta(r): return (h + Fq(3, 10) / (1 + r)) * (1 + r * r / 80) / (1 + r * r / 500)


def w_P1(r):
    s = 1 / (1 + r)
    return Fq(3, 50) - Fq(54, 25) * s + Fq(29, 25) * s * s + Fq(43, 25) * 16 / (16 + r * r)


def w_P2(r):
    s = 1 / (1 + r)
    return Fq(2, 25) - Fq(21, 100) * s - Fq(17, 25) * s * s + Fq(121, 100) * 40 / (40 + r * r)


def c_T1(r):
    s = 1 / (1 + r)
    return Fq(11, 100) + Fq(9, 100) * s - Fq(1, 25) * s * s


def w_T1(r): return (1 - c_T1(r)) / eta(r)


def psi_T1(r): return -Fq(9, 10) * r * r / (3 + r * r) * w_T1(r)


def c_BG(r): return h - Fq(3, 10) / (1 + r)


def w_BG(r): return (1 - c_BG(r)) / eta(r)


def zero_w(r): return r * 0


def cw_BG(r): return c_BG(r) * w_BG(r) - EPS_D


def cheb_fn(coeffs, den):
    def B(r):
        x = 2 / (1 + r) - 1
        T0, T1 = FJ.lift(1), x
        acc = T0 * Fq(coeffs[0], den)
        if len(coeffs) > 1:
            acc = acc + T1 * Fq(coeffs[1], den)
        for c in coeffs[2:]:
            T0, T1 = T1, 2 * x * T1 - T0
            acc = acc + T1 * Fq(c, den)
        return acc
    return B


B_T1 = [cheb_fn(c, FL['T1']['den']) for c in FL['T1']['cheb_int']]
B_P1 = [cheb_fn(c, FL['P1']['den']) for c in FL['P1']['cheb_int']]
B_P2 = {k: cheb_fn(c, FL['P2']['den']) for k, c in FL['P2']['cheb_int'].items()}
B_Tt = [cheb_fn(c, FL['Ttail']['den']) for c in FL['Ttail']['cheb_int']]
B_Pt = {k: cheb_fn(c, FL['Ptail']['den']) for k, c in FL['Ptail']['cheb_int'].items()}


# ---------------- re-derived integrands (same derivation as check_b.py) ----------------
def I_T(r, U, L, wf, pf):
    u0, u1, u2 = U[0], U[1], U[2]
    Hu = -u2 + L * u0 / (r * r)
    w = wf(r); wp = w.d(); ps = pf(r); pp = ps.d()
    et = eta(r); s = 1 / (1 + r)
    Wr = w * Hu - wp * u1 + ps * L * u0 / (r * r)
    ur = u0 / r
    E = u1 * u1 + L * ur * ur
    Sf = h * (u1 - 2 * ur) * (u1 - 2 * ur) + h * (L - 2) * ur * ur
    return (Hu * Wr - et * Wr * Wr + q * (w - r * wp) * u1 * u1 + q * (w + ps - r * (wp + pp)) * L * ur * ur
            - EPS_D * Hu * Hu - EPS_E * E - MA * MA * s * s / (4 * et) * (A_ * Sf + B_ * E))


def I_P(r, U, L, wf):
    u0, u1, u2 = U[0], U[1], U[2]
    v = -u2 + L * u0 / (r * r)
    vp = v.d()
    w = wf(r); wp = w.d()
    et = eta(r); s = 1 / (1 + r)
    G = vp * vp + L * v * v / (r * r)
    LW = w * G + wp * v * vp
    WW = w * w * G + 2 * w * wp * v * vp + wp * wp * v * v
    a1 = u2 - u1 / r; a2 = u1 / r - 2 * u0 / (r * r); a3 = u0 / (r * r)
    Sf = a1 * a1 + 2 * L * a2 * a2 + L * (L - 2) * a3 * a3 - h * v * v
    return (LW - et * WW + q * (w - r * wp) * v * v - EPS_D * G - EPS_E * v * v
            - MA * MA * s * s / (4 * et) * (A_ * Sf + B_ * v * v))


def F_T1(r, U, L, d=0):
    B0, B1, B2 = [b(r) for b in B_T1]
    ur = U[0] / r
    return B0 / r * ur * ur + 2 * B1 / r * ur * U[1] + B2 * U[1] * U[1]


def F_Tt(r, U, L, d):
    B00, B10, B20, B01 = [b(r) for b in B_Tt]
    ur = U[0] / r
    return (B00 + d * B01) / r * ur * ur + 2 * (B10 - d * cw_BG(r)) / r * ur * U[1] + B20 * U[1] * U[1]


def F_P1(r, U, L, d=0):
    B0, B1, B2 = [b(r) for b in B_P1]
    q0 = U[1] / r - 2 * U[0] / (r * r)
    v = -U[2] + L * U[0] / (r * r)
    return B0 / r * q0 * q0 + 2 * B1 / r * q0 * v + B2 * v * v


def F_Y(r, U, L, Bd, d=None):
    Y = [U[0] / (r * r), U[1] / r, -U[2] + L * U[0] / (r * r)]
    acc = FJ.lift(0)
    for i in range(3):
        for j in range(3):
            k = f"{min(i, j)}{max(i, j)}"
            P = Bd[k](r) if (i == 2 and j == 2) else Bd[k](r) / r
            if d is not None and k in ('00', '01'):
                P = P + d * Bd[k + '_1'](r) / r
            acc = acc + Y[i] * P * Y[j]
    return acc


def F_P2(r, U, L, d=0): return F_Y(r, U, L, B_P2)


def F_Pt(r, U, L, d): return F_Y(r, U, L, B_Pt, d)


def ujets(J):
    return [FJ([J[k], J[k + 1], Fq(J[k + 2]) / 2 if k + 2 < len(J) else 0]) for k in range(4)]


def lhs(kind, R, J, L, wf, pf, Ff, d):
    r = FJ([R, 1])
    U = ujets(J)
    I = I_T(r, U, L, wf, pf) if kind == 'T' else I_P(r, U, L, wf)
    return I.val - Ff(r, U, L, d).d().val


# ---------------- linear algebra over Q ----------------
def solve(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c] / M[c][c]
                M[i] = [M[i][k] - f * M[c][k] for k in range(n + 1)]
    return [M[i][n] / M[i][i] for i in range(n)]


def Zlin(name, R, L):
    """Z = T * (u, u', u'', u''') exactly; returns rows of T."""
    om = R / (1 + R); s = 1 / (1 + R)
    v = [L / R ** 2, 0, -1, 0]
    vp = [-2 * L / R ** 3, L / R ** 2, 0, -1]
    q0 = [-2 / R ** 2, 1 / R, 0, 0]
    sc = lambda c, vec: [c * x for x in vec]
    e = lambda i: [1 if k == i else 0 for k in range(4)]
    return {
        'T1': [sc(1 / (R * om), e(0)), sc(1 / om, e(1)), e(2)],
        'Ttail_M0': [sc(1 / (R * om), e(0)), sc(1 / om, e(1)), e(2)],
        'Ttail_M1': [sc(1 / (R * om), e(0)), sc(s / om, e(1))],
        'Ttail_M2': [sc(s / (R * om), e(0))],
        'P1': [sc(1 / R, q0), sc(1 / om, v), vp],
        'P2': [sc(4 / R ** 3, e(0)), sc(4 / R ** 2, e(1)), sc(1 / om, v), vp],
        'Ptail_M0': [sc(1 / R ** 3, e(0)), sc(1 / R ** 2, e(1)), sc(1 / om, v), vp],
        'Ptail_M1': [sc(1 / R ** 3, e(0)), sc(1 / R ** 2, e(1)), sc(s / om, v)],
        'Ptail_M2': [sc(1 / R ** 3, e(0))],
    }[name]


def J_for_Z(Trows, z, free):
    """find J (len 4) with T J = z, using the variable subset `free` (len = dim z)."""
    A = [[row[k] for k in free] for row in Trows]
    x = solve(A, z)
    J = [Fq(0)] * 4
    for k, xv in zip(free, x):
        J[k] = xv
    return J


def Mint_at(name, R):
    M = BL[name]['M_int']
    m = len(M)
    out = [[Fq(0)] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            acc = Fq(0)
            for c in reversed(M[i][j]):
                acc = acc * R + c
            out[i][j] = acc
    return out


FREE = {'T1': [0, 1, 2], 'Ttail_M0': [0, 1, 2], 'Ttail_M1': [0, 1], 'Ttail_M2': [0],
        'P1': [1, 2, 3], 'P2': [0, 1, 2, 3], 'Ptail_M0': [0, 1, 2, 3], 'Ptail_M1': [0, 1, 2], 'Ptail_M2': [0]}


def quad_from(qfun, name, R, L):
    """polarisation in the Z basis (exact)."""
    T = Zlin(name, R, L)
    m = len(T)
    free = FREE[name]
    def qz(z):
        J = J_for_Z(T, z, free) + [Fq(0)]
        return qfun(J)
    E = [[Fq(1) if k == i else Fq(0) for k in range(m)] for i in range(m)]
    diag = [qz(E[i]) for i in range(m)]
    M = [[Fq(0)] * m for _ in range(m)]
    for i in range(m):
        M[i][i] = diag[i]
        for j in range(i + 1, m):
            M[i][j] = M[j][i] = (qz([E[i][k] + E[j][k] for k in range(m)]) - diag[i] - diag[j]) / 2
    return M, T


def ratio_check(Mm, Mi):
    """exact: is Mi == c * Mm for one rational c?  returns (c, ok, n_mismatch)."""
    m = len(Mm)
    c = None; bad = 0
    for i in range(m):
        for j in range(m):
            if Mm[i][j] == 0 and Mi[i][j] == 0:
                continue
            if Mm[i][j] == 0 or Mi[i][j] == 0:
                bad += 1; continue
            rr = Mi[i][j] / Mm[i][j]
            if c is None:
                c = rr
            elif rr != c:
                bad += 1
    return c, bad == 0, bad


def zform(M, z):
    return sum(z[i] * M[i][j] * z[j] for i in range(len(z)) for j in range(len(z)))


def Tz(T, J):
    return [sum(row[k] * J[k] for k in range(4)) for row in T]


RADII = [Fq(1, 50), Fq(1, 7), Fq(1, 2), Fq(1), Fq(13, 5), Fq(9), Fq(40), Fq(300)]


def rq():
    return Fq(random.randint(-30, 30), random.randint(1, 9))


def run_blocks(radii, verbose=True):
    random.seed(11)
    out = {}
    for R in radii:
        jobs = []
        jobs.append(('T1', lambda J, R=R: lhs('T', R, J, 2, w_T1, psi_T1, F_T1, 0), 2, None))
        jobs.append(('P1', lambda J, R=R: lhs('P', R, J, 2, w_P1, zero_w, F_P1, 0), 2, None))
        jobs.append(('P2', lambda J, R=R: lhs('P', R, J, 6, w_P2, zero_w, F_P2, 0), 6, None))
        # toroidal tail: delta-coefficients at fixed (u,u',u'')
        def Tt(J, d, R=R): return lhs('T', R, J, 6 + d, w_BG, zero_w, F_Tt, d)
        def tcoef(fn, k):
            def g(J):
                v0, v1, v2 = fn(J, 0), fn(J, 1), fn(J, 2)
                c2 = (v2 - 2 * v1 + v0) / 2; c1 = v1 - v0 - c2
                return [v0, c1, c2][k]
            return g
        # poloidal tail: fixed X = (u, u', v_l, v_l'); J built per L
        def Pt(J12, d, R=R):
            L = 12 + d
            u, u1 = J12[0], J12[1]
            v = 12 * u / R ** 2 - J12[2]
            vp = -J12[3] + 12 * u1 / R ** 2 - 24 * u / R ** 3
            J = [u, u1, L * u / R ** 2 - v, -vp + L * u1 / R ** 2 - 2 * L * u / R ** 3, 0]
            return lhs('P', R, J, L, w_BG, zero_w, F_Pt, d)
        for k, nm in enumerate(('Ttail_M0', 'Ttail_M1', 'Ttail_M2')):
            jobs.append((nm, tcoef(Tt, k), 6, Tt))
        for k, nm in enumerate(('Ptail_M0', 'Ptail_M1', 'Ptail_M2')):
            jobs.append((nm, tcoef(Pt, k), 12, Pt))
        for name, qf, L, full in jobs:
            Mm, T = quad_from(qf, name, R, L)
            Mi = Mint_at(name, R)
            c, ok, bad = ratio_check(Mm, Mi)
            # exact re-check of the identity at random full jets (no free-variable restriction)
            resid_ok = True
            for _ in range(3):
                J = [rq() for _ in range(5)]
                if not (zform(Mm, Tz(T, J)) == qf(J)):
                    resid_ok = False
            d = out.setdefault(name, {'exact_proportional_all_R': True, 'c_positive_all_R': True,
                                      'form_depends_only_on_Z_exact': True, 'n_radii': 0, 'c_samples': {}})
            d['exact_proportional_all_R'] &= ok
            d['c_positive_all_R'] &= (c is not None and c > 0)
            d['form_depends_only_on_Z_exact'] &= resid_ok
            d['n_radii'] += 1
            d['c_samples'][str(R)] = str(c)
            if not ok:
                d.setdefault('mismatch_entries', {})[str(R)] = bad
        # exact delta-quadratic check of tails at delta = 3, 7/2, 24
        for nm, fn in (('Ttail', Tt), ('Ptail', Pt)):
            J = [rq() for _ in range(5)]
            v0, v1, v2 = fn(J, 0), fn(J, 1), fn(J, 2)
            c2 = (v2 - 2 * v1 + v0) / 2; c1 = v1 - v0 - c2
            okq = all(fn(J, dd) == v0 + c1 * dd + c2 * dd * dd for dd in (Fq(3), Fq(7, 2), Fq(24)))
            out.setdefault(nm + '_exactly_quadratic_in_delta', True)
            out[nm + '_exactly_quadratic_in_delta'] &= okq
        if verbose:
            print('exact_b: R', R, 'done', file=sys.stderr, flush=True)

    return out


def main():
    return run_blocks(RADII)


if __name__ == "__main__":
    print(json.dumps(main(), indent=1))
