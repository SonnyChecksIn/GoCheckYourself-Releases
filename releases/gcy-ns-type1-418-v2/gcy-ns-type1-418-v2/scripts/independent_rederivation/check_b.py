"""Part (b): independent re-derivation of channel integrands I_k and fluxes F_k from the
Section 3.4 energy identity (Steps 1-3), compared against certs/cert_theorem_A_Wmod.json M_int(r).
Only the JSON *data* (flux Chebyshev coefficients, M_int polynomials) is read; no formulas
from scripts/verify_bundle.py are reused. Floating-point consistency check; the decisive
comparison is the exact-rational one in exact_b.py / exact_scale.py."""
import json
import math
import sys
from fractions import Fraction as Fq
from pathlib import Path
import numpy as np
from jets import Jet, JetSpace, curl, dot, vlap, strain
from fields import *

CERT_PATH = Path(__file__).resolve().parents[2] / "certs" / "cert_theorem_A_Wmod.json"
CERT = json.loads(CERT_PATH.read_text(encoding="utf-8"))
FL = CERT['fluxes']
BL = CERT['blocks']
SP1 = JetSpace(1, 3)
rng = np.random.default_rng(7)


# --------- flux coefficient functions B(s), s = 1/(1+r), Chebyshev T_n(2s-1) ---------
def cheb_fn(coeffs, den):
    def B(r):
        s = 1 / (1 + r)
        x = 2 * s - 1
        T0, T1 = x * 0.0 + 1.0, x
        acc = T0 * (coeffs[0] / den)
        if len(coeffs) > 1:
            acc = acc + T1 * (coeffs[1] / den)
        for c in coeffs[2:]:
            T0, T1 = T1, 2 * x * T1 - T0
            acc = acc + T1 * (c / den)
        return acc
    return B


def fl_list(name):
    d = FL[name]
    return [cheb_fn(c, d['den']) for c in d['cheb_int']]


def fl_dict(name):
    d = FL[name]
    return {k: cheb_fn(c, d['den']) for k, c in d['cheb_int'].items()}


B_T1 = fl_list('T1'); B_P1 = fl_list('P1'); B_P2 = fl_dict('P2')
B_Tt = fl_list('Ttail')  # layout [B_{0,0}, B_{1,0}, B_{2,0}, B_{0,1}] (verifier unpack order)
B_Pt = fl_dict('Ptail')


def cw_BG(r):
    return c_BG(r) * w_BG(r) - EPS_D


# ------------------------ re-derived channel integrands (Section 3.4 Steps 1-3) ------------------------
def I_T(r, U, L, wf, pf):
    u0, u1, u2 = U[0], U[1], U[2]
    Hu = -u2 + L * u0 / (r * r)
    w = wf(r); wp = w.d(0); ps = pf(r); pp = ps.d(0)
    et = eta(r); s = 1 / (1 + r)
    Wr = w * Hu - wp * u1 + ps * L * u0 / (r * r)
    ur = u0 / r
    E = u1 * u1 + L * ur * ur                                    # (1/L)int|omega|^2
    Sf = 0.5 * (u1 - 2 * ur) * (u1 - 2 * ur) + 0.5 * (L - 2) * ur * ur
    return (Hu * Wr - et * Wr * Wr                                # <-Lap U, W> - eta|W|^2
            + 0.25 * (w - r * wp) * u1 * u1                       # Step 1 weight-derivative, omega_perp
            + 0.25 * (w + ps - r * (wp + pp)) * L * ur * ur       # Step 1 weight-derivative, omega_r
            - EPS_D * Hu * Hu - EPS_E * E
            - MA * MA * s * s / (4 * et) * (A_ * Sf + B_ * E))


def I_P(r, U, L, wf):
    u0, u1, u2 = U[0], U[1], U[2]
    v = -u2 + L * u0 / (r * r)
    vp = v.d(0)
    w = wf(r); wp = w.d(0)
    et = eta(r); s = 1 / (1 + r)
    G = vp * vp + L * v * v / (r * r)                             # (1/L)int|Lap P|^2
    LW = w * G + wp * v * vp
    WW = w * w * G + 2 * w * wp * v * vp + wp * wp * v * v
    Sf = (u2 - u1 / r) * (u2 - u1 / r) \
        + 2 * L * (u1 / r - 2 * u0 / (r * r)) * (u1 / r - 2 * u0 / (r * r)) \
        + L * (L - 2) * (u0 / (r * r)) * (u0 / (r * r)) - 0.5 * v * v
    return (LW - et * WW + 0.25 * (w - r * wp) * v * v
            - EPS_D * G - EPS_E * v * v
            - MA * MA * s * s / (4 * et) * (A_ * Sf + B_ * v * v))


# ------------------------ fluxes (manuscript Step 4 definitions) ------------------------
def F_T1(r, U, L, delta=0):
    B0, B1, B2 = [b(r) for b in B_T1]
    ur = U[0] / r
    return B0 / r * ur * ur + 2 * B1 / r * ur * U[1] + B2 * U[1] * U[1]


def F_Tt(r, U, L, delta):
    B00, B10, B20, B01 = [b(r) for b in B_Tt]
    ur = U[0] / r
    return (B00 + delta * B01) / r * ur * ur + 2 * (B10 - delta * cw_BG(r)) / r * ur * U[1] + B20 * U[1] * U[1]


def F_P1(r, U, L, delta=0):
    B0, B1, B2 = [b(r) for b in B_P1]
    q0 = U[1] / r - 2 * U[0] / (r * r)
    v = -U[2] + L * U[0] / (r * r)
    return B0 / r * q0 * q0 + 2 * B1 / r * q0 * v + B2 * v * v


def F_Yform(r, U, L, Bd, extra=None, delta=0):
    Y = [U[0] / (r * r), U[1] / r, -U[2] + L * U[0] / (r * r)]
    acc = None
    for i in range(3):
        for j in range(3):
            k = f"{min(i, j)}{max(i, j)}"
            P = Bd[k](r) if (i == 2 and j == 2) else Bd[k](r) / r
            if extra is not None and k in ('00', '01'):
                P = P + delta * Bd[k + '_1'](r) / r
            t = Y[i] * P * Y[j]
            acc = t if acc is None else acc + t
    return acc


def F_P2(r, U, L, delta=0):
    return F_Yform(r, U, L, B_P2)


def F_Pt(r, U, L, delta):
    return F_Yform(r, U, L, B_Pt, extra=True, delta=delta)


# ------------------------ evaluation helpers ------------------------
def ujets(R, J):
    """u^{(k)} as 1D jets at r = R + h from the Taylor data J[k] = u^{(k)}(R) (vectorised)."""
    n = J.shape[1]
    out = []
    for k in range(4):
        c = np.zeros((len(SP1.mons), n))
        for j in range(SP1.N + 1):
            if k + j < J.shape[0]:
                c[j] = J[k + j] / math.factorial(j)
        out.append(Jet(SP1, c))
    return out


def lhs(kind, R, J, L, wf, pf, Ffn, delta):
    rj = Jet.var(SP1, 0, np.full(J.shape[1], float(R)))
    U = ujets(R, J)
    I = I_T(rj, U, L, wf, pf) if kind == 'T' else I_P(rj, U, L, wf)
    F = Ffn(rj, U, L, delta)
    return I.val - F.d(0).val


def Mint_at(name, R):
    Rq = Fq(R).limit_denominator(10 ** 6)
    M = BL[name]['M_int']
    m = len(M)
    out = np.zeros((m, m))
    for i in range(m):
        for j in range(m):
            acc = Fq(0)
            for c in reversed(M[i][j]):
                acc = acc * Rq + c
            out[i, j] = float(acc)
    return out


def fit_sym(Z, vals):
    """least-squares symmetric M with vals = z^T M z; returns M, rel. residual"""
    m = Z.shape[0]
    feats, idx = [], []
    for i in range(m):
        for j in range(i, m):
            feats.append(Z[i] * Z[j] * (1 if i == j else 2)); idx.append((i, j))
    A = np.array(feats).T
    sol, *_ = np.linalg.lstsq(A, vals, rcond=None)
    resid = np.abs(A @ sol - vals).max() / np.abs(vals).max()
    M = np.zeros((m, m))
    for (i, j), c in zip(idx, sol):
        M[i, j] = M[j, i] = c
    return M, float(resid)


def compare(Mder, Mint):
    c = np.sum(Mint * Mder) / np.sum(Mder * Mder)
    err = np.abs(Mint - c * Mder).max() / np.abs(Mint).max()
    return float(c), float(err)


def Zvecs(name, R, J, L):
    u, u1, u2, u3 = J[0], J[1], J[2], J[3]
    om = R / (1 + R); s = 1 / (1 + R)
    v = -u2 + L * u / R ** 2
    vp = -u3 + L * u1 / R ** 2 - 2 * L * u / R ** 3
    q0 = u1 / R - 2 * u / R ** 2
    return {
        'T1': np.array([u / (R * om), u1 / om, u2]),
        'Ttail_M0': np.array([u / (R * om), u1 / om, u2]),
        'Ttail_M1': np.array([u / (R * om), s * u1 / om]),
        'Ttail_M2': np.array([s * u / (R * om)]),
        'P1': np.array([q0 / R, v / om, vp]),
        'P2': np.array([4 * u / R ** 3, 4 * u1 / R ** 2, v / om, vp]),
        'Ptail_M0': np.array([u / R ** 3, u1 / R ** 2, v / om, vp]),
        'Ptail_M1': np.array([u / R ** 3, u1 / R ** 2, s * v / om]),
        'Ptail_M2': np.array([u / R ** 3]),
    }[name]


def main():
    RADII = [0.02, 0.1, 0.35, 0.8, 1.5, 3.0, 7.0, 20.0, 80.0]
    NS = 80
    results = {}
    scales = {}

    def rec(name, R, resid, c, err):
        d = results.setdefault(name, {'max_fit_resid': 0, 'max_prop_err': 0, 'min_scale': np.inf, 'radii': 0})
        d['max_fit_resid'] = max(d['max_fit_resid'], resid)
        d['max_prop_err'] = max(d['max_prop_err'], err)
        d['min_scale'] = min(d['min_scale'], c)
        d['radii'] += 1
        scales[(name, R)] = c


    for R in RADII:
        # ---- T1 ----
        J = rng.normal(size=(5, NS))
        val = lhs('T', R, J, 2, w_T1, psi_T1, F_T1, 0)
        M, res = fit_sym(Zvecs('T1', R, J, 2), val)
        c, e = compare(M, Mint_at('T1', R)); rec('T1', R, res, c, e)
        # ---- P1, P2 ----
        for name, L, wf, Ff in (('P1', 2, w_P1, F_P1), ('P2', 6, w_P2, F_P2)):
            J = rng.normal(size=(5, NS))
            val = lhs('P', R, J, L, wf, zero_w, Ff, 0)
            M, res = fit_sym(Zvecs(name, R, J, L), val)
            c, e = compare(M, Mint_at(name, R)); rec(name, R, res, c, e)
        # ---- Toroidal tail: L = 6 + delta, variables (u, u', u'') fixed ----
        J = rng.normal(size=(5, NS))
        ds = [0.0, 1.0, 2.0]
        V = np.array([lhs('T', R, J, 6 + d, w_BG, zero_w, F_Tt, d) for d in ds])
        C0 = V[0]; C2 = (V[2] - 2 * V[1] + V[0]) / 2; C1 = V[1] - V[0] - C2
        quad_err = 0
        for dt in (3.0, 6.5, 24.0):
            vt = lhs('T', R, J, 6 + dt, w_BG, zero_w, F_Tt, dt)
            quad_err = max(quad_err, np.abs(vt - (C0 + C1 * dt + C2 * dt * dt)).max() / np.abs(vt).max())
        results.setdefault('Ttail_delta_quadratic', 0)
        results['Ttail_delta_quadratic'] = max(results['Ttail_delta_quadratic'], float(quad_err))
        for name, Cv in (('Ttail_M0', C0), ('Ttail_M1', C1), ('Ttail_M2', C2)):
            M, res = fit_sym(Zvecs(name, R, J, 6), Cv)
            c, e = compare(M, Mint_at(name, R)); rec(name, R, res, c, e)
        # ---- Poloidal tail: L = 12 + delta, variables X = (u, u', v_l, v_l') fixed ----
        X = rng.normal(size=(4, NS))

        def J_from_X(L):
            u, u1, v, vp = X
            u2 = L * u / R ** 2 - v
            u3 = -vp + L * u1 / R ** 2 - 2 * L * u / R ** 3
            return np.array([u, u1, u2, u3, rng.normal(size=NS)])
        V = np.array([lhs('P', R, J_from_X(12 + d), 12 + d, w_BG, zero_w, F_Pt, d) for d in ds])
        C0 = V[0]; C2 = (V[2] - 2 * V[1] + V[0]) / 2; C1 = V[1] - V[0] - C2
        quad_err = 0
        for dt in (3.0, 6.5, 24.0):
            vt = lhs('P', R, J_from_X(12 + dt), 12 + dt, w_BG, zero_w, F_Pt, dt)
            quad_err = max(quad_err, np.abs(vt - (C0 + C1 * dt + C2 * dt * dt)).max() / np.abs(vt).max())
        results.setdefault('Ptail_delta_quadratic', 0)
        results['Ptail_delta_quadratic'] = max(results['Ptail_delta_quadratic'], float(quad_err))
        J12 = J_from_X(12)
        for name, Cv in (('Ptail_M0', C0), ('Ptail_M1', C1), ('Ptail_M2', C2)):
            M, res = fit_sym(Zvecs(name, R, J12, 12), Cv)
            c, e = compare(M, Mint_at(name, R)); rec(name, R, res, c, e)
        print("check_b: R", R, "done", file=sys.stderr, flush=True)

    # ------------------------ end-to-end: 3D fields -> I_k - F_k' vs certified M_int ------------------------
    def I_3D(kind, l, f, R):
        L = l * (l + 1)
        wf, pf = weights_for(kind, l)
        X, rj = base_jets(R)
        h = solid_harmonics(l)[0]
        U = field_T(h, l, f, X, rj) if kind == 'T' else field_P(h, l, f, X, rj)
        W, om = wmod(U, wf, pf, X, rj)
        lapU = vlap(U)
        Sm = strain(U)
        xh = QPTS
        omv = np.array([c.val for c in om]); Wv = np.array([c.val for c in W]); lv = np.array([c.val for c in lapU])
        omr = (omv * xh).sum(0); omp2 = (omv ** 2).sum(0) - omr ** 2
        wj = wf(rj); pj = pf(rj)
        # r w'(r) computed in 3D as x . grad w
        rwp = sum(X[v].val * wj.d(v).val for v in range(3))
        rpp = sum(X[v].val * pj.d(v).val for v in range(3))
        wv, pv = wj.val, pj.val
        et = eta(R); s = 1 / (1 + R)
        S2v = sum(Sm[i][j].val ** 2 for i in range(3) for j in range(3))
        om2 = (omv ** 2).sum(0)
        dens = ((-lv * Wv).sum(0) - et * (Wv ** 2).sum(0)
                + 0.25 * (wv - rwp) * omp2 + 0.25 * (wv + pv - rwp - rpp) * omr ** 2
                - EPS_D * (lv ** 2).sum(0) - EPS_E * om2
                - MA ** 2 * s ** 2 / (4 * et) * (A_ * S2v + B_ * om2))
        return R * R / L * np.sum(QW * dens)


    e2e = {}
    for R in (0.35, 1.5, 7.0):
        for kind, l in (('T', 1), ('T', 2), ('T', 3), ('T', 5), ('P', 1), ('P', 2), ('P', 3), ('P', 4), ('P', 5)):
            L = l * (l + 1)
            errs = []
            for t in range(6):
                f = Radial(np.r_[np.zeros(l + 1), rng.normal(size=5)], alpha=rng.uniform(0.3, 1.0))
                J = np.array([[f.d(k, R)] for k in range(5)])
                I3 = I_3D(kind, l, f, R)
                if kind == 'T' and l == 1:
                    Ff, d, blocks = F_T1, 0, [('T1', 1)]
                elif kind == 'T':
                    Ff, d, blocks = F_Tt, L - 6, [('Ttail_M0', 1), ('Ttail_M1', L - 6), ('Ttail_M2', (L - 6) ** 2)]
                elif l == 1:
                    Ff, d, blocks = F_P1, 0, [('P1', 1)]
                elif l == 2:
                    Ff, d, blocks = F_P2, 0, [('P2', 1)]
                else:
                    Ff, d, blocks = F_Pt, L - 12, [('Ptail_M0', 1), ('Ptail_M1', L - 12), ('Ptail_M2', (L - 12) ** 2)]
                rj = Jet.var(SP1, 0, np.full(1, float(R)))
                Fp = Ff(rj, ujets(R, J), L, d).d(0).val[0]
                lhs3 = I3 - Fp
                rhs = 0.0
                for bn, mult in blocks:
                    Zb = Zvecs(bn, R, J, L)[:, 0]
                    rhs += mult * Zb @ Mint_at(bn, R) @ Zb / scales[(bn, R)]
                errs.append(abs(lhs3 - rhs) / max(abs(lhs3), abs(rhs)))
            e2e[f"{kind}{l}@R={R}"] = float(max(errs))


    # ------------------------ boundary flux behaviour at r -> 0 for smooth u ------------------------
    def flux_small_r(Ff, l, L, d):
        f = Radial(np.r_[np.zeros(l + 1), [1.0, 0, 0.8, 0, 0.3]])
        out = []
        for R in (1e-3, 1e-2):
            J = np.array([[f.d(k, R)] for k in range(5)])
            rj = Jet.var(SP1, 0, np.full(1, float(R)))
            out.append(abs(Ff(rj, ujets(R, J), L, d).val[0]))
        return float(np.log10(out[1] / out[0]))  # observed power of r


    flux0 = {'T1': flux_small_r(F_T1, 1, 2, 0), 'P1': flux_small_r(F_P1, 1, 2, 0), 'P2': flux_small_r(F_P2, 2, 6, 0),
             'T_l=2': flux_small_r(F_Tt, 2, 6, 0), 'T_l=3': flux_small_r(F_Tt, 3, 12, 6),
             'P_l=3': flux_small_r(F_Pt, 3, 12, 0), 'P_l=4': flux_small_r(F_Pt, 4, 20, 8)}
    return {'block_checks': {k: v for k, v in results.items()}, 'end_to_end_3D_rel_err': e2e,
            'flux_small_r_observed_power': flux0, 'radii': RADII,
            'scale_factors_c(r)': {f"{k[0]}@{k[1]}": float(v) for k, v in scales.items()}}


if __name__ == "__main__":
    print(json.dumps(main(), indent=1, default=float))
