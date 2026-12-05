"""Part (a): Section 3.2 sphere identities + Schur orthogonality, from explicit 3D fields.

Every identity is checked in the v2 sign convention T[f] := (f/r) grad_S Y x yhat.
Two extra entries prefixed "erratum:" record the v1 convention (yhat x grad_S Y), under
which the printed vorticity identities are off by a sign (expected mismatch ~ 2)."""
import json
import sys
import numpy as np
from jets import Jet, JetSpace, grad, curl, cross, dot, div, vlap, strain
from fields import *

SP1 = JetSpace(1, 3)
rng = np.random.default_rng(20261202)


def r1(R):
    return Jet.var(SP1, 0, np.array(R, float))


def jet1(fn, R):
    """value and first derivative of a weight function at R"""
    j = fn(r1(R))
    return float(j.c[0]), float(j.c[1])


def Iq(R, L, g):
    return R * R / L * np.sum(QW * g)


def vnorm2(V):
    return sum(c.val ** 2 for c in V)


def vdot(A, B):
    return sum(a.val * b.val for a, b in zip(A, B))


def S2(S):
    return sum(S[i][j].val ** 2 for i in range(3) for j in range(3))


def Sdot(S, T):
    return sum(S[i][j].val * T[i][j].val for i in range(3) for j in range(3))


def rel(a, b):
    return abs(a - b) / max(abs(a), abs(b), 1e-300)


def test_functions(l):
    out = [Radial(np.r_[np.zeros(l + 1), [1.0, 0, 0.7, 0, -0.15]]),        # smooth: r^{l+1}(even poly) e^{-r^2}
           Radial(np.r_[np.zeros(l + 1), rng.normal(size=5)]),           # generic jets
           Radial(np.r_[np.zeros(l + 1), rng.normal(size=4)], alpha=0.45)]
    return out


RADII = [0.35, 1.0, 2.2, 3.7]
res = {}


def upd(key, v):
    res[key] = max(res.get(key, 0.0), float(v))


def main():
    for l in range(1, 6):
        L = l * (l + 1)
        Hs = solid_harmonics(l)
        for kind in ('T', 'P'):
            wf, pf = weights_for(kind, l)
            for f in test_functions(l):
                for R in RADII:
                    X, rj = base_jets(R)
                    u = [f.d(k, R) for k in range(5)]
                    w0, w1 = jet1(wf, R)
                    p0, p1 = jet1(pf, R)
                    Hu = -u[2] + L * u[0] / R ** 2
                    for m, h in enumerate(Hs):
                        Y = Yjet(h, l, X, rj)
                        gY = grad(Y)
                        Yv = Y.val
                        gYv = np.array([g.val for g in gY])
                        Xv = R * QPTS
                        xhat = QPTS
                        Tshape = np.cross(gYv.T, Xv.T).T / R          # T[g] = g(R) * Tshape (v2 convention)
                        def Pval(g0, g1):                              # P[g] value from g(R), g'(R)
                            return L * g0 / R ** 3 * Yv * Xv + g1 * gYv
                        tag = f"{kind}"
                        if kind == 'T':
                            U = field_T(h, l, f, X, rj)
                            W, om = wmod(U, wf, pf, X, rj)
                            omv = np.array([c.val for c in om])
                            Pu = Pval(u[0], u[1])
                            upd("T: curl T = P[u] (pointwise, rel)", np.abs(omv - Pu).max() / np.abs(Pu).max())
                            # v1 convention T_v1 = -T, so curl T_v1 = -omv; v1 printed curl T_v1 = +P[u]
                            upd("erratum: curl T_v1 = +P[u] as printed in v1 (pointwise, rel; expect ~2)", np.abs(-omv - Pu).max() / np.abs(Pu).max())
                            omr = (omv * xhat).sum(0)
                            omp = omv - omr * xhat
                            upd("T: (1/L)int|om_perp|^2 r^2 = (u')^2", rel(Iq(R, L, (omp ** 2).sum(0)), u[1] ** 2))
                            upd("T: (1/L)int om_r^2 r^2 = L(u/r)^2", rel(Iq(R, L, omr ** 2), L * (u[0] / R) ** 2))
                            lapU = vlap(U)
                            lv = np.array([c.val for c in lapU])
                            upd("T: -Lap T = T[H u] (pointwise, rel)", np.abs(-lv - Hu * Tshape).max() / np.abs(Hu * Tshape).max())
                            upd("T: (1/L)int|Lap T|^2 r^2 = (H u)^2", rel(Iq(R, L, (lv ** 2).sum(0)), Hu ** 2))
                            Sm = strain(U)
                            upd("T: (1/L)int|S(T)|^2 r^2 = 1/2(u'-2u/r)^2+1/2(L-2)(u/r)^2",
                                rel(Iq(R, L, S2(Sm)), 0.5 * (u[1] - 2 * u[0] / R) ** 2 + 0.5 * (L - 2) * (u[0] / R) ** 2))
                            Wrad = w0 * Hu - w1 * u[1] + p0 * L * u[0] / R ** 2
                            Wv = np.array([c.val for c in W])
                            upd("T: W_mod(T[u]) = T[W_rad] (pointwise, rel)", np.abs(Wv - Wrad * Tshape).max() / max(np.abs(Wv).max(), 1e-300))
                            upd("T: (1/L)int(-Lap T).W r^2 = (Hu) W_rad", rel(Iq(R, L, (-lv * Wv).sum(0)), Hu * Wrad))
                            upd("T: (1/L)int|W|^2 r^2 = W_rad^2", rel(Iq(R, L, (Wv ** 2).sum(0)), Wrad ** 2))
                            upd("T: div W_mod = 0 (abs/|W|)", np.abs(div(W).val).max() / np.abs(Wv).max() if W[0].n >= 1 else 0)
                            upd("T: div T = 0 (abs/|T|)", np.abs(div(U).val).max() / max(np.abs(np.array([c.val for c in U])).max(), 1e-300))
                        else:
                            U = field_P(h, l, f, X, rj)
                            W, om = wmod(U, wf, pf, X, rj)
                            omv = np.array([c.val for c in om])
                            # v = H u and derivative
                            vj = -f.deriv_jet(2, r1(R)) + L * f.deriv_jet(0, r1(R)) / (r1(R) * r1(R))
                            v0, v1 = float(vj.c[0]), float(vj.c[1])
                            Tv = v0 * Tshape
                            upd("P: curl P = T[v] (pointwise, rel)", np.abs(omv - Tv).max() / np.abs(Tv).max())
                            # v1 convention: T_v1[v] = -Tv; v1 printed curl P = T_v1[v]
                            upd("erratum: curl P = T_v1[v] as printed in v1 (pointwise, rel; expect ~2)", np.abs(omv + Tv).max() / np.abs(Tv).max())
                            upd("P: omega_r = 0 (abs/|omega|)", np.abs((omv * xhat).sum(0)).max() / np.abs(omv).max())
                            upd("P: (1/L)int|omega|^2 r^2 = v^2", rel(Iq(R, L, (omv ** 2).sum(0)), v0 ** 2))
                            lapU = vlap(U)
                            lv = np.array([c.val for c in lapU])
                            Pv = Pval(v0, v1)
                            upd("P: -Lap P = P[v] (pointwise, rel)", np.abs(-lv - Pv).max() / np.abs(Pv).max())
                            upd("P: (1/L)int|Lap P|^2 r^2 = v'^2+L(v/r)^2", rel(Iq(R, L, (lv ** 2).sum(0)), v1 ** 2 + L * (v0 / R) ** 2))
                            Sm = strain(U)
                            Sref = (u[2] - u[1] / R) ** 2 + 2 * L * (u[1] / R - 2 * u[0] / R ** 2) ** 2 + L * (L - 2) * (u[0] / R ** 2) ** 2 - 0.5 * v0 ** 2
                            upd("P: (1/L)int|S(P)|^2 r^2 = (u''-u'/r)^2+2L(u'/r-2u/r^2)^2+L(L-2)(u/r^2)^2-v^2/2", rel(Iq(R, L, S2(Sm)), Sref))
                            if l == 1:
                                q0 = u[1] / R - 2 * u[0] / R ** 2
                                upd("P1: u''-u'/r = -(q0+v1)", rel(u[2] - u[1] / R, -(q0 + v0)))
                                upd("P1: (1/2)int|S|^2 r^2 = 5q0^2+2q0 v1+v1^2/2", rel(0.5 * R * R * np.sum(QW * S2(Sm)), 5 * q0 ** 2 + 2 * q0 * v0 + 0.5 * v0 ** 2))
                            Wv = np.array([c.val for c in W])
                            g0, g1 = w0 * v0, w1 * v0 + w0 * v1
                            Pw = Pval(g0, g1)
                            upd("P: W_mod(P[u]) = P[w v] (pointwise, rel)", np.abs(Wv - Pw).max() / np.abs(Pw).max())
                            upd("P: (1/L)int(-Lap P).W r^2 = w(v'^2+Lv^2/r^2)+w' v v'",
                                rel(Iq(R, L, (-lv * Wv).sum(0)), w0 * (v1 ** 2 + L * (v0 / R) ** 2) + w1 * v0 * v1))
                            upd("P: (1/L)int|W|^2 r^2 = w^2(v'^2+Lv^2/r^2)+2ww'vv'+w'^2v^2",
                                rel(Iq(R, L, (Wv ** 2).sum(0)), w0 ** 2 * (v1 ** 2 + L * (v0 / R) ** 2) + 2 * w0 * w1 * v0 * v1 + w1 ** 2 * v0 ** 2))
                            upd("P: div P = 0 (abs/|P|)", np.abs(div(U).val).max() / np.abs(np.array([c.val for c in U])).max())
                            upd("P: div W_mod = 0 (abs/|W|)", np.abs(div(W).val).max() / np.abs(Wv).max())
        print("check_a: done l", l, file=sys.stderr, flush=True)

    # ---------------- Schur orthogonality ----------------
    schur = {}
    for R in (0.6, 1.7):
        X, rj = base_jets(R)
        recs = []
        for l in range(1, 6):
            for kind in ('T', 'P'):
                wf, pf = weights_for(kind, l)
                for m, h in enumerate(solid_harmonics(l)):
                    f = Radial(np.r_[np.zeros(l + 1), rng.normal(size=5)])
                    U = field_T(h, l, f, X, rj) if kind == 'T' else field_P(h, l, f, X, rj)
                    W, om = wmod(U, wf, pf, X, rj)
                    recs.append(dict(lab=(kind, l, m), om=om, S=strain(U), lap=vlap(U), W=W))
        n = len(recs)
        G = {k: np.zeros((n, n)) for k in ('omega', 'S', 'LapU', 'W', 'LapU_W')}
        for i in range(n):
            for j in range(n):
                a, b = recs[i], recs[j]
                G['omega'][i, j] = np.sum(QW * vdot(a['om'], b['om']))
                G['S'][i, j] = np.sum(QW * Sdot(a['S'], b['S']))
                G['LapU'][i, j] = np.sum(QW * vdot(a['lap'], b['lap']))
                G['W'][i, j] = np.sum(QW * vdot(a['W'], b['W']))
                G['LapU_W'][i, j] = np.sum(QW * vdot(a['lap'], b['W']))
        for k, M in G.items():
            if k == 'LapU_W':
                d1 = np.sqrt(np.diag(G['LapU'])); d2 = np.sqrt(np.diag(G['W']))
                N = M / np.outer(d1, d2)
            else:
                d = np.sqrt(np.diag(M)); N = M / np.outer(d, d)
            off = N - np.diag(np.diag(N))
            schur[k] = max(schur.get(k, 0.0), float(np.abs(off).max()))
        print("check_a: schur R", R, n, "fields", file=sys.stderr, flush=True)

    out = {"identities_max_rel_err": res, "schur_max_normalised_offdiag": schur,
           "radii": RADII, "l_range": [1, 5], "quadrature": "Gauss-Legendre 14 x trapezoid 28"}
    return out


if __name__ == "__main__":
    print(json.dumps(main(), indent=1))
