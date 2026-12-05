"""Truncated multivariate Taylor jets (forward-mode AD of arbitrary order),
vectorised over evaluation points.  Independent of the bundle's code."""
import itertools
import math
import numpy as np


class JetSpace:
    def __init__(self, nvars, order):
        self.nv = nvars
        self.N = order
        mons = []
        for d in range(order + 1):
            for e in itertools.product(range(d + 1), repeat=nvars):
                if sum(e) == d:
                    mons.append(e)
        self.mons = mons
        self.idx = {m: i for i, m in enumerate(mons)}
        self.deg = np.array([sum(m) for m in mons])
        I, J, K = [], [], []
        for i, a in enumerate(mons):
            for j, b in enumerate(mons):
                c = tuple(x + y for x, y in zip(a, b))
                if sum(c) <= order:
                    I.append(i); J.append(j); K.append(self.idx[c])
        self.I = np.array(I); self.J = np.array(J)
        nm = len(mons)
        S = np.zeros((nm, len(I)))
        S[K, np.arange(len(I))] = 1.0
        self.S = S
        # derivative maps: d/dx_v coefficient of mon m = (m_v+1)*c[m+e_v]
        self.dmap = []
        for v in range(nvars):
            src, dst, fac = [], [], []
            for i, m in enumerate(mons):
                mp = list(m); mp[v] += 1; mp = tuple(mp)
                if mp in self.idx:
                    src.append(self.idx[mp]); dst.append(i); fac.append(m[v] + 1)
            self.dmap.append((np.array(src), np.array(dst), np.array(fac, float)))


class Jet:
    __array_priority__ = 1000

    def __init__(self, sp, c, n=None):
        self.sp = sp
        self.c = c
        self.n = sp.N if n is None else n

    @staticmethod
    def var(sp, v, x0):
        x0 = np.asarray(x0, float)
        c = np.zeros((len(sp.mons),) + x0.shape)
        c[0] = x0
        e = [0] * sp.nv; e[v] = 1
        c[sp.idx[tuple(e)]] = 1.0
        return Jet(sp, c)

    def const_like(self, val):
        c = np.zeros_like(self.c)
        c[0] = val
        return Jet(self.sp, c, self.sp.N)

    def _trunc(self, c, n):
        c = c.copy()
        c[self.sp.deg > n] = 0.0
        return c

    def __add__(self, o):
        if isinstance(o, Jet):
            n = min(self.n, o.n)
            return Jet(self.sp, self._trunc(self.c + o.c, n), n)
        c = self.c.copy(); c[0] = c[0] + o
        return Jet(self.sp, c, self.n)
    __radd__ = __add__

    def __neg__(self):
        return Jet(self.sp, -self.c, self.n)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if isinstance(o, Jet):
            n = min(self.n, o.n)
            prod = self.c[self.sp.I] * o.c[self.sp.J]
            c = np.tensordot(self.sp.S, prod, axes=(1, 0))
            return Jet(self.sp, self._trunc(c, n), n)
        return Jet(self.sp, self.c * o, self.n)
    __rmul__ = __mul__

    def compose(self, derivs):
        """g(self) given derivs[k] = g^{(k)}(a0) arrays, k=0..N."""
        a0 = self.c[0]
        d = self - a0  # nilpotent part
        out = self.const_like(derivs[0])
        out.n = self.n
        p = None
        for k in range(1, self.n + 1):
            p = d if p is None else p * d
            out = out + p * (derivs[k] / math.factorial(k))
        return out

    def powr(self, q):
        a0 = self.c[0]
        ders = []
        coef = 1.0
        for k in range(self.n + 1):
            ders.append(coef * a0 ** (q - k))
            coef *= (q - k)
        return self.compose(ders)

    def __truediv__(self, o):
        if isinstance(o, Jet):
            return self * o.powr(-1)
        return self * (1.0 / o)

    def __rtruediv__(self, o):
        return self.powr(-1) * o

    def sqrt(self):
        return self.powr(0.5)

    def exp(self):
        e = np.exp(self.c[0])
        return self.compose([e] * (self.n + 1))

    def d(self, v):
        src, dst, fac = self.sp.dmap[v]
        c = np.zeros_like(self.c)
        c[dst] = self.c[src] * fac.reshape((-1,) + (1,) * (self.c.ndim - 1))
        n = self.n - 1
        return Jet(self.sp, self._trunc(c, n), n)

    @property
    def val(self):
        return self.c[0]

    def coef(self, e):
        return self.c[self.sp.idx[tuple(e)]]


# ---------- vector helpers (lists of 3 jets) ----------
def grad(f):
    return [f.d(0), f.d(1), f.d(2)]


def curl(V):
    return [V[2].d(1) - V[1].d(2), V[0].d(2) - V[2].d(0), V[1].d(0) - V[0].d(1)]


def div(V):
    return V[0].d(0) + V[1].d(1) + V[2].d(2)


def lap(f):
    return f.d(0).d(0) + f.d(1).d(1) + f.d(2).d(2)


def vlap(V):
    return [lap(c) for c in V]


def cross(A, B):
    return [A[1] * B[2] - A[2] * B[1], A[2] * B[0] - A[0] * B[2], A[0] * B[1] - A[1] * B[0]]


def dot(A, B):
    return A[0] * B[0] + A[1] * B[1] + A[2] * B[2]


def strain(V):
    G = [[V[i].d(j) for j in range(3)] for i in range(3)]  # G[i][j] = d_j V_i
    return [[(G[i][j] + G[j][i]) * 0.5 for j in range(3)] for i in range(3)]
