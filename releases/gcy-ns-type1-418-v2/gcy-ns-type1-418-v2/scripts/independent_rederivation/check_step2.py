"""Part 4: Step 2 pointwise bound |A_theta(U)U|^2 <= |U|^2 (2 theta |S|_F^2 + (1-theta)|omega|^2)
for trace-free grad U (div U = 0), A_theta = 2 theta S + (1-theta) omega x (.).

Floating-point sampling/optimisation plus an exact rational check: with U = e_z (the ratio
is O(3)-invariant and homogeneous in U), sup over trace-free G of the ratio equals the
largest generalised eigenvalue of (K^T K, Q); it is exactly 1 iff Q - K^T K is positive
semidefinite (all principal minors >= 0) and singular, with Q positive definite."""
import itertools
import json
from fractions import Fraction as Fq
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(42)
E3 = np.eye(3)
# basis of trace-free 3x3 matrices (8-dim)
basis = []
for i in range(3):
    for j in range(3):
        if i != j:
            M = np.zeros((3, 3)); M[i, j] = 1; basis.append(M)
basis.append(np.diag([1., -1, 0])); basis.append(np.diag([1., 1, -2]) / np.sqrt(3))
basis = np.array(basis)


def parts(G):
    """G[i,j] = d_j U_i.  S = sym G, omega = curl U."""
    S = 0.5 * (G + G.T)
    om = np.array([G[2, 1] - G[1, 2], G[0, 2] - G[2, 0], G[1, 0] - G[0, 1]])
    return S, om


def ratio(G, U, th):
    S, om = parts(G)
    AU = 2 * th * S @ U + (1 - th) * np.cross(om, U)
    rhs = (U @ U) * (2 * th * np.sum(S * S) + (1 - th) * om @ om)
    return (AU @ AU) / rhs


def gen_eig_sup(th, tracefree=True):
    """floating-point sup over G (trace-free) for U = e_z: generalised eigenvalue problem."""
    B = basis if tracefree else np.array([np.outer(E3[i], E3[j]) for i in range(3) for j in range(3)])
    e = np.array([0., 0, 1])
    K = np.array([2 * th * parts(b)[0] @ e + (1 - th) * np.cross(parts(b)[1], e) for b in B]).T
    n = len(B)
    Q = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            Si, oi = parts(B[i]); Sj, oj = parts(B[j])
            Q[i, j] = 2 * th * np.sum(Si * Sj) + (1 - th) * oi @ oj
    w, V = np.linalg.eigh(Q)
    Qih = V @ np.diag(w ** -0.5) @ V.T
    return float(np.linalg.eigvalsh(Qih @ K.T @ K @ Qih).max())


def _det(M):
    M = [row[:] for row in M]
    n = len(M)
    det = Fq(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return Fq(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            det = -det
        det *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            if f:
                M[i] = [M[i][k] - f * M[c][k] for k in range(n)]
    return det


def exact_sup_is_one(th):
    """exact: returns (Q positive definite, Q-K^TK PSD, det(Q-K^TK) == 0)."""
    th = Fq(th)
    B = []
    for i in range(3):
        for j in range(3):
            if i != j:
                M = [[Fq(0)] * 3 for _ in range(3)]; M[i][j] = Fq(1); B.append(M)
    B.append([[Fq(1), 0, 0], [0, Fq(-1), 0], [0, 0, Fq(0)]])
    B.append([[Fq(1), 0, 0], [0, Fq(1), 0], [0, 0, Fq(-2)]])

    def sym(G):
        return [[(Fq(G[i][j]) + G[j][i]) / 2 for j in range(3)] for i in range(3)]

    def vort(G):
        return [Fq(G[2][1]) - G[1][2], Fq(G[0][2]) - G[2][0], Fq(G[1][0]) - G[0][1]]

    def AU(G):  # U = e_z
        S, om = sym(G), vort(G)
        Se = [S[i][2] for i in range(3)]
        oxe = [om[1], -om[0], Fq(0)]  # om x e_z
        return [2 * th * Se[i] + (1 - th) * oxe[i] for i in range(3)]

    n = len(B)
    K = [AU(b) for b in B]
    Q = [[Fq(0)] * n for _ in range(n)]
    N = [[Fq(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            Si, Sj = sym(B[i]), sym(B[j])
            oi, oj = vort(B[i]), vort(B[j])
            Q[i][j] = 2 * th * sum(Si[a][b] * Sj[a][b] for a in range(3) for b in range(3)) \
                + (1 - th) * sum(oi[a] * oj[a] for a in range(3))
            N[i][j] = Q[i][j] - sum(K[i][a] * K[j][a] for a in range(3))
    q_pd = all(_det([row[:k] for row in Q[:k]]) > 0 for k in range(1, n + 1))
    psd = True
    for k in range(1, n + 1):
        for idx in itertools.combinations(range(n), k):
            if _det([[N[a][b] for b in idx] for a in idx]) < 0:
                psd = False
                break
        if not psd:
            break
    return q_pd, psd, _det(N) == 0


def main():
    out = {}
    th = 0.7
    # random sampling
    mx = 0
    for _ in range(100000):
        G = rng.normal(size=(3, 3)) * rng.exponential(size=(3, 3)); G -= np.trace(G) / 3 * E3
        U = rng.normal(size=3)
        mx = max(mx, ratio(G, U, th))
    out['random_100k_max_ratio_theta_0.7'] = mx

    # adversarial optimisation
    def negr(x):
        G = x[:9].reshape(3, 3); G = G - np.trace(G) / 3 * E3
        return -ratio(G, x[9:], th)

    best = 0
    for _ in range(300):
        x0 = rng.normal(size=12)
        r = minimize(negr, x0, method='Nelder-Mead', options={'maxiter': 20000, 'xatol': 1e-12, 'fatol': 1e-15})
        r = minimize(negr, r.x, method='BFGS')
        best = max(best, -r.fun)
    out['optimizer_300_starts_max_ratio_theta_0.7'] = best
    out['float_gen_eig_sup_theta_0.7'] = gen_eig_sup(0.7)
    out['float_gen_eig_sup_theta_0.75'] = gen_eig_sup(0.75)
    out['float_gen_eig_sup_theta_0.8 (expected > 1, outside [0,3/4])'] = gen_eig_sup(0.8)
    out['float_gen_eig_sup_theta_0.7_without_tracefree (div U != 0)'] = gen_eig_sup(0.7, tracefree=False)
    out['float_gen_eig_sup_over_theta_grid_[0.01,0.75]'] = max(gen_eig_sup(t) for t in np.linspace(0.01, 0.75, 75))
    # identity check: (U.grad)U = A_theta U - (theta-1/2) grad|U|^2 (pointwise algebra in G,U)
    err = 0
    for _ in range(1000):
        G = rng.normal(size=(3, 3)); U = rng.normal(size=3)
        S, om = parts(G)
        adv = G @ U                     # (U.grad)U_i = sum_j U_j d_j U_i
        gradU2 = 2 * G.T @ U            # d_i |U|^2 = 2 sum_j U_j d_i U_j
        A = 2 * th * S @ U + (1 - th) * np.cross(om, U)
        err = max(err, np.abs(adv - (A - (th - 0.5) * gradU2)).max())
    out['identity_(U.grad)U=A_theta U-(theta-1/2)grad|U|^2_max_abs_err'] = err
    for name, t in (("7/10", Fq(7, 10)), ("3/4", Fq(3, 4)), ("4/5", Fq(4, 5))):
        q_pd, psd, sing = exact_sup_is_one(t)
        out[f"exact_rational_theta_{name}"] = {"Q_pos_def": q_pd, "Q_minus_KtK_psd": psd,
                                               "Q_minus_KtK_singular": sing, "sup_exactly_1": q_pd and psd and sing,
                                               "sup_le_1": q_pd and psd}
    return out


if __name__ == "__main__":
    print(json.dumps(main(), indent=1))
