"""Real spherical harmonics (as solid harmonics), VSH fields T_{l,m}[f], P_{l,m}[f]
built directly from the MANUSCRIPT.md Section 3.2 definitions (v2 sign convention
T[f] := (f/r) grad_S Y x yhat), Theorem A weights (Section 3.3), and sphere quadrature.
The v1 convention T_v1[f] := (f/r) yhat x grad_S Y = -T[f] is kept as field_T_v1 so the
Section 3.2 sign erratum can be confirmed."""
import itertools
import numpy as np
from numpy.polynomial import polynomial as Pnp
from jets import Jet, JetSpace, grad, curl, cross, dot

Fr = lambda p, q: p / q

# ---------------- Theorem A constants (MANUSCRIPT Sec 3.3) ----------------
THETA = 7 / 10
A_ = 2 * THETA          # 7/5
B_ = 1 - THETA          # 3/10
MA = 209 / 50
EPS_D = 1e-4
EPS_E = 1e-4


def eta(r):
    return (0.5 + 0.3 / (1 + r)) * (1 + r * r / 80) / (1 + r * r / 500)


def w_P1(r):
    s = 1 / (1 + r)
    return 3 / 50 - (54 / 25) * s + (29 / 25) * s * s + (43 / 25) * 16 / (16 + r * r)


def w_P2(r):
    s = 1 / (1 + r)
    return 2 / 25 - (21 / 100) * s - (17 / 25) * s * s + (121 / 100) * 40 / (40 + r * r)


def c_T1(r):
    s = 1 / (1 + r)
    return 11 / 100 + (9 / 100) * s - (1 / 25) * s * s


def w_T1(r):
    return (1 - c_T1(r)) / eta(r)


def psi_T1(r):
    return -(9 / 10) * r * r / (3 + r * r) * w_T1(r)


def c_BG(r):
    s = 1 / (1 + r)
    return 0.5 - 0.3 * s


def w_BG(r):
    return (1 - c_BG(r)) / eta(r)


def zero_w(r):
    return r * 0.0


def weights_for(kind, l):
    """Return (w, psi) functions for channel kind 'T'/'P' and degree l."""
    if kind == 'T':
        return (w_T1, psi_T1) if l == 1 else (w_BG, zero_w)
    if l == 1:
        return (w_P1, zero_w)
    if l == 2:
        return (w_P2, zero_w)
    return (w_BG, zero_w)


# ---------------- sphere quadrature ----------------
def sphere_quad(nt=14, nph=28):
    xg, wg = np.polynomial.legendre.leggauss(nt)
    ph = 2 * np.pi * np.arange(nph) / nph
    ct, PH = np.meshgrid(xg, ph, indexing='ij')
    st = np.sqrt(1 - ct ** 2)
    pts = np.stack([st * np.cos(PH), st * np.sin(PH), ct], 0).reshape(3, -1)
    w = (wg[:, None] * np.full(nph, 2 * np.pi / nph)[None, :]).reshape(-1)
    return pts, w


QPTS, QW = sphere_quad()


# ---------------- real solid harmonics ----------------
def homog_monos(l):
    return [e for e in itertools.product(range(l + 1), repeat=3) if sum(e) == l]


def solid_harmonics(l):
    """Orthonormal (on S^2, dOmega) basis of degree-l harmonic homogeneous polys,
    returned as list of dict{exponent: coeff}."""
    mon = homog_monos(l)
    mon2 = homog_monos(l - 2) if l >= 2 else []
    idx2 = {e: i for i, e in enumerate(mon2)}
    Lap = np.zeros((len(mon2), len(mon)))
    for j, e in enumerate(mon):
        for v in range(3):
            if e[v] >= 2:
                e2 = list(e); e2[v] -= 2
                Lap[idx2[tuple(e2)], j] += e[v] * (e[v] - 1)
    if len(mon2):
        _, sv, Vt = np.linalg.svd(Lap)
        rank = int((sv > 1e-10).sum())
        N = Vt[rank:].T
    else:
        N = np.eye(len(mon))
    if N.shape[1] != 2 * l + 1:
        raise RuntimeError(f"harmonic space of degree {l} has dimension {N.shape[1]}, expected {2 * l + 1}")
    # evaluate on quadrature, Gram-orthonormalise
    V = np.array([np.prod(QPTS ** np.array(e)[:, None], axis=0) for e in mon])  # (nmon, npts)
    B = N.T @ V  # (2l+1, npts)
    G = (B * QW) @ B.T
    Lc = np.linalg.cholesky(G)
    C = np.linalg.solve(Lc, N.T)  # rows: coefficient vectors
    out = []
    for row in C:
        out.append({e: c for e, c in zip(mon, row) if abs(c) > 1e-14})
    return out


def eval_poly_jet(poly, X):
    acc = None
    for e, c in poly.items():
        t = None
        for v in range(3):
            for _ in range(e[v]):
                t = X[v] if t is None else t * X[v]
        term = t * c
        acc = term if acc is None else acc + term
    return acc


# ---------------- radial test functions ----------------
class Radial:
    """f(r) = p(r) * exp(-alpha r^2); exact derivatives f^(k) = p_k(r) exp(-alpha r^2)."""

    def __init__(self, coeffs, alpha=1.0):
        self.alpha = alpha
        self.p = [np.array(coeffs, float)]
        for _ in range(6):
            pk = self.p[-1]
            self.p.append(Pnp.polysub(Pnp.polyder(pk), Pnp.polymul([0, 2 * alpha], pk)))

    def deriv_jet(self, k, rj):
        """k-th derivative evaluated on a jet r."""
        pk = self.p[k]
        acc = rj * 0.0 + pk[-1]
        for c in pk[-2::-1]:
            acc = acc * rj + c
        return acc * (-(rj * rj) * self.alpha).exp()

    def d(self, k, r):
        return Pnp.polyval(r, self.p[k]) * np.exp(-self.alpha * r * r)


# ---------------- 3D fields at radius R on quadrature ----------------
SP3 = JetSpace(3, 4)


def base_jets(R):
    X = [Jet.var(SP3, v, R * QPTS[v]) for v in range(3)]
    rj = (X[0] * X[0] + X[1] * X[1] + X[2] * X[2]).sqrt()
    return X, rj


def Yjet(poly, l, X, rj):
    return eval_poly_jet(poly, X) * rj.powr(-l)


def field_T(poly, l, f, X, rj):
    """v2 convention: T[f] = f(r)/r * (grad_S Y x yhat) = f(r)/r * (grad(Yhom) cross x) / r^l"""
    Y = Yjet(poly, l, X, rj)
    gY = grad(Y)
    fr = f.deriv_jet(0, rj) / rj
    xc = cross(gY, X)
    return [fr * c for c in xc]


def field_T_v1(poly, l, f, X, rj):
    """v1 convention (erratum): T_v1[f] = f(r)/r * (yhat x grad_S Y) = -T[f]"""
    return [-c for c in field_T(poly, l, f, X, rj)]


def field_P(poly, l, f, X, rj):
    """P[f] = L f/r^2 Y yhat + f'/r grad_S Y = L f/r^3 Y x + f' grad(Yhom)"""
    L = l * (l + 1)
    Y = Yjet(poly, l, X, rj)
    gY = grad(Y)
    a = f.deriv_jet(0, rj) * Y * rj.powr(-3) * L
    fp = f.deriv_jet(1, rj)
    return [a * X[v] + fp * gY[v] for v in range(3)]


def field_T_tan(poly, l, g, X, rj):
    """T[g] (v2 convention) for g given as a jet-valued function of r."""
    Y = Yjet(poly, l, X, rj)
    gY = grad(Y)
    xc = cross(gY, X)
    gr = g(rj) / rj
    return [gr * c for c in xc]


def wmod(Uf, w, psi, X, rj):
    """W_mod(U) = curl(w omega + psi omega_r yhat), MANUSCRIPT.md Section 3.2."""
    om = curl(Uf)
    wj = w(rj)
    pj = psi(rj)
    om_r = dot(om, X) / rj
    K = [wj * om[v] + pj * om_r * X[v] / rj for v in range(3)]
    return curl(K), om
