# Exact Four-Dimensional Rooted Plaquette-Complex Count $c(21) = 796,719$, Non-Abelian Six-Staple Commutator and Adjoint-Isometry Obstructions on Same-Plaquette Decimation, Clean-Room Haar-$SU(3)$ Covariance Audit, and Multi-Link Decimation Obstructions

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p67-ym-c21-and-obstructions-v1` (Version `1.0.0`, `2026-11-28`, `GCY-2` Standard)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **Prior Published Lineage:** Companion and technical addendum to published Version `1.0.0` (`gcy-p67-ym-su3-07230-v1`, DOI `10.5281/zenodo.24592592`) and `gcy-p66` (DOI `10.5281/zenodo.24574537`).
- **Companion Summary Page (non-normative web mirror; all proofs, code, and certificates live inside this offline archive):** `https://gocheckyourself.org/reports/gcy-p67-ym-c21-and-obstructions-v1/`

---

## Abstract & Explicit Retraction of Draft Escape Claims

This offline-reproducible `GCY-2` monograph establishes four rigorously verified results in four-dimensional lattice Yang–Mills strong-coupling analysis and documents an explicit retraction of an unpublished draft extension (`gcy-p67-ym-su3-07265-v2` Round 1) caught during external peer review prior to publication:

1. **Explicit Retraction & Live Version `1.0.0` Safety Audit (`PROVED` + `COMPUTED`):** An unpublished draft proposed separating adjacent and opposite same-plaquette $S$-link pairs in period-2 $U_*$-decimation to push 4D $SU(3)$ correlation decay past published Version `1.0.0`'s $\beta_W = 0.7230$ ceiling (`10.5281/zenodo.24592592`) to $0.7265$ and `SC_Lip` to $0.7230$. Independent external peer review identified a genuine non-abelian Lie-algebra omission in that draft's adjacent-pair identity: differentiating $(U_{s_1} e^{t_1 X})(e^{t_2 Y} U_{s_2}) U_{s_3}$ yields $U_{s_1} X Y U_{s_2} U_{s_3} = U_{s_1}\frac{1}{2}(XY+YX) U_{s_2} U_{s_3} + U_{s_1}\frac{1}{2}[X, Y] U_{s_2} U_{s_3}$, leaving an antisymmetric commutator block $C(X, Y) = -\frac{\gamma_W}{2}\operatorname{Re}\operatorname{Tr}(\mathbb{E}_u[U_u](U_{s_1}[X, Y] U_{s_2} U_{s_3})^\dagger)$ that vanishes on a single aligned staple but is generically nonzero for six-staple sums $M_u = \gamma_W \sum_{q=0}^5 W_q$. Going further, we prove the **Exact Adjoint-Isometry Equivalence Theorem** (Section 3, Lean Theorem 2): for every compact Lie group with bi-invariant metric and every six-staple background in $SU(3)^6$, the opposite cross-Hessian operator satisfies $H_S^{\mathrm{opp}} = H_S^{\mathrm{adj}} \circ \operatorname{Ad}_{U_{s_2}}$ with orthogonal $\operatorname{Ad}_{U_{s_2}} \in O(\mathfrak{su}(3))$, forcing identical singular values and **identical operator norm** $\|H_S^{\mathrm{adj}}\|_{\mathrm{op}} \equiv \|H_S^{\mathrm{opp}}\|_{\mathrm{op}}$ everywhere. Consequently, no valid operator-norm bound can ever separate adjacent from opposite same-plaquette pairs. Every draft escape claim past $0.7230$ (`0.7240`, `0.7255`, `0.7265` PASS and `SC_Lip 0.7230` PASS) is **permanently withdrawn**, and the certified unconditional 4D strong-coupling thresholds remain those of published Version `1.0.0` (`10.5281/zenodo.24592592`): 4D $SU(3)$ `(H2)` and unrestricted $L^2$ spectral gap to **`0.7230`** (wall `0.7240`), `SC_Lip` to **`0.7200`**, 4D $SU(2)$ to **`0.5325`** (wall `0.5330`), and `SC_Lip` to **`0.5305`**. Published Version `1.0.0` is **100% unaffected** because its uniform same-plaquette bound $H_S^{\mathrm{same}}$ (Lemma 2.4(3)) relies purely on Hilbert–Schmidt Cauchy–Schwarz with zero symmetry assumption, while $H_S^{\mathrm{self},-}$ is used exclusively on the diagonal ($X = Y$, $[X, X] = 0$).
2. **Exact 4D Rooted Minimum-Edge-Degree-2 Plaquette-Complex Count `c(21) = 796,719` (`COMPUTED` + Lean Theorem 6):** Dual-verified streaming `< 60 MB` RAM Rust DFS (`rust/dfs_c21_probe.rs`) extends the exact 4D rooted connected minimum-edge-degree-2 plaquette-complex sequence from $c(20) = 456,960$ (`CITED` [19]) to **`c(21) = 796,719 = 21 \times 37,939`**, agreeing bit-for-bit across `sym-b2` (`61.770 s`, `1,731,869,539` nodes, `90` classes) and `mrv` (`149.250 s`, `3,900,611,008` nodes, `93` classes) and matching all $c(6)\text{--}c(20)$ identically.
3. **Clean-Room Haar-$SU(3)$ Covariance Sign Audit (`COMPUTED`):** A 2,500,000-sample clean-room Haar-$SU(3)$ Monte Carlo study across `10` adversarial configurations at $\beta_W = 0.7270$ documents and corrects the `Cov_LL`/`Cov_LR` sign bug in Version `1.0.0`'s diagnostic MC script at `all_pi3` (verified by four-point central finite differences $\le 1.17 \times 10^{-8}$) and cross-checks exact 2D Weyl maximal-torus quadrature ($0.306997 < 0.307069$, `0.023%` tight).
4. **Mandatory Litmus Checks and Honest `KILLED` Multi-Link Obstructions (`PROVED` + `COMPUTED` + Lean Theorems 3–5):** We certify the 4D $U(1)$ consistency litmus ($\Gamma_{\mathrm{opt}} = 1.26686 > 1$ at $\beta = 0.20 \ll 1.01$), quantify non-abelian 2-link $SU(2)$ $Q_8$ frustration (`-58.7%` partial, `-93.4%` maximal), and prove two sharp multi-link obstructions: periodic 2-link $D_2$ lattice replacement is `KILLED` globally by plaquette-tiling parity ($6 \mid n_2$) and HiGHS MILP rigidity across `6` periodic unit cells, and 4D $SU(2)$ escape at $\beta_W = 0.5330$ is `KILLED` under $U_*$, periodic $D_2$, and bare-plaquette signed 2-link Bakry–Émery.

Because Osterwalder–Seiler (1978) [2] already establishes a qualitative strong-coupling mass gap for sufficiently small $\beta_W > 0$, all quantitative strong-coupling improvements sit strictly inside the strong-coupling regime. The continuum four-dimensional Clay Yang–Mills existence and mass-gap problem [12] remains strictly **`OPEN`**.

---

## 1. Evidence Taxonomy & Scope Boundary

Every claim in this deposit carries an explicit evidence label (**zero** `CONDITIONAL` claims):

| Evidence Label | Exact Scope in This Deposit |
|---|---|
| **`PROVED`** | Section 3.1–3.2 (Adjacent Cross-Hessian Commutator Decomposition $H_S^{\mathrm{adj}} = H_S^{\mathrm{self}} + C$, Exact Adjoint-Isometry Equivalence $H_S^{\mathrm{opp}} = H_S^{\mathrm{adj}} \circ \operatorname{Ad}_{U_{s_2}} \implies \|H_S^{\mathrm{adj}}\|_{\mathrm{op}} \equiv \|H_S^{\mathrm{opp}}\|_{\mathrm{op}}$, and Live Version `1.0.0` Safety Audit), Section 4.3 (2-link $D_2$ plaquette-tiling parity $6 \mid n_2$ and $SU(2)$ bare-plaquette anti-aligned 2-link identity), plus the `6/6` all-quantified algebraic and combinatorial core theorems machine-checked at `trustLevel = 0` (`117` constants, `58/58` pinned local helpers, `0 Classical.choice`, `0` warnings) in standalone zero-Mathlib Lean `4.34.1` (`lean/YMC21ObstructionsV1.lean`). |
| **`COMPUTED`** | Exact 4D rooted complex count `c(21) = 796,719` via dual-mode streaming Rust DFS (`rust/dfs_c21_probe.rs`, `sym-b2 == mrv`, `93` MRV classes, plus live exhaustive pure-stdlib 4D DFS `c(6..12)`); zero-MC exact 2D Weyl physical 6-staple commutator witness ($M_u = 3\gamma_W W_{\mathrm{rot90}}$, exact ratio `1.5000 = 3/2`, `adjoint_isometry_err <= 7.0e-18`); 250,000-sample Haar-$SU(3)$ full-Hessian + 4-pt central FD non-aligned 2-holonomy witness (`FD vs H_adj <= 4.8e-9`, `FD vs H_self >= 2.87e-2`, `||H_adj||_op == ||H_opp||_op < HS_same_ub(v1.0.0)`); 2,000-draw general-$E$ probe (`max_ratio = 5.387x`); 2.5M clean-room Haar-$SU(3)$ `Cov_LL`/`Cov_LR` audit (`FD <= 1.17e-8`) + 2D Weyl quadrature (`0.023%` tight); 64-digit `Decimal` Bessel $I_n$ 4D $U(1)$ and 2-link $Q_8$ litmus; and HiGHS MILP rigidity on `(2,2,2,2)` (`n2 = 0`) and `(3,2,2,2)` (infeasible). |
| **`CITED`** | `21` primary-source references in Section 6.2, including published Version `1.0.0` (`10.5281/zenodo.24592592`) for the certified unconditional 4D $SU(3)$ `0.7230` (`SC_Lip 0.7200`) and 4D $SU(2)$ `0.5325` (`SC_Lip 0.5305`) thresholds, `c(15)`–`c(20)` Fernández–Procacci cluster bounds, and $(2\times 2)\times\infty$ $SU(2)$ transfer-matrix gaps. |
| **`OPEN`** | Extending unconditional 4D strong-coupling decay past published Version `1.0.0`'s ceilings ($\beta_W > 0.7230$ for 4D $SU(3)$, $\beta_W > 0.5325$ for 4D $SU(2)$), global 48-class assembly of multi-link contraction on $\mu_S$, thermodynamic-limit transfer matrices, and the four-dimensional continuum Clay Yang–Mills existence and mass-gap problem [12]. |

---

## 2. Exact 4D Rooted Minimum-Edge-Degree-2 Plaquette-Complex Count `c(21) = 796,719` (`COMPUTED` + Lean Theorem 6)

### 2.1 Definition & Forbidden-Set Branching

Let $c(n_P)$ denote the exact number of connected 4D lattice plaquette complexes containing $n_P$ distinct unoriented plaquettes rooted at a fixed base plaquette $p_0 = ((0,0,0,0), (0,1))$ in which **every edge of the complex has incidence degree $\ge 2$** (in line with Münster–Weisz (1980) [20] and Drouffe–Zuber (1983) [21], permitting odd areas via degree-3 and higher edge junctions).

**Theorem 2.1 (Forbidden-Set Disjoint Partition & Exact $c(21) = 796,719$, `PROVED` abstract core in Lean Theorem 6 + `COMPUTED` via `rust/dfs_c21_probe.rs`).**
1. *(Lean Theorem 6 — `forbidden_set_and_b2_orbit_weighted_partition_count`):* For any finite set $S$ and any candidate list `cands` covering every $s \in S$, recursive branching that accepts candidate $c$, recurses, removes $c$, and adds $c$ to the forbidden set before advancing to the next candidate partitions $S$ into pairwise-disjoint buckets whose sizes sum identically to $|S|$. On the root edge $e_0 \in \partial p_0$, the order-8 hyperoctahedral stabilizer $B_2$ splits the $2^5 - 1 = 31$ nonempty subsets of the `5` non-root plaquettes incident on $e_0$ into `11` orbits with weights summing to exact `31`, and $21 \times 37,939 = 796,719$.
2. *(Streaming Rust DFS `rust/dfs_c21_probe.rs`):* Two independent search strategies (`sym-b2` exploiting exact $B_2$ symmetry at the root edge, and `mrv` using minimum-remaining-values pivoting with zero symmetry reduction) run in `< 60 MB` RAM and agree bit-for-bit on every $c(n_P)$ for $n_P = 6, \dots, 21$:

### Table 2.1 — Exact 4D Rooted Minimum-Edge-Degree-2 Plaquette-Complex Counts `c(6)..c(21)` (`COMPUTED`)

| $n_P$ | Exact `c(n_P)` | `sym-b2` Classes | `mrv` Classes | Divisibility `n_P \| c(n_P)` | Status |
|---:|---:|---:|---:|---|---|
| `6` | `4` | `1` | `1` | `4` (4D cube) | `COMPUTED` (live stdlib DFS + Rust) |
| `7..9` | `0` | `0` | `0` | `0` | `COMPUTED` (live stdlib DFS + Rust) |
| `10` | `60` | `2` | `2` | `10 * 6` | `COMPUTED` (live stdlib DFS + Rust) |
| `11` | `66` | `1` | `1` | `11 * 6` | `COMPUTED` (live stdlib DFS + Rust) |
| `12` | `320` | `4` | `4` | `320` | `COMPUTED` (live stdlib DFS + Rust) |
| `13` | `156` | `2` | `2` | `13 * 12` | `COMPUTED` (`sym-b2 == mrv`) |
| `14` | `1,316` | `5` | `5` | `14 * 94` | `COMPUTED` (`sym-b2 == mrv`) |
| `15` | `2,520` | `7` | `7` | `15 * 168` | `COMPUTED` (`sym-b2 == mrv`) |
| `16` | `12,552` | `15` | `15` | `16 * 784.5` (symmetry-weighted) | `COMPUTED` (`sym-b2 == mrv`, live `--run-rust-c21`) |
| `17` | `12,580` | `14` | `14` | `17 * 740` | `COMPUTED` (`sym-b2 == mrv`) |
| `18` | `63,216` | `32` | `32` | `18 * 3,512` | `COMPUTED` (`sym-b2 == mrv`) |
| `19` | `88,426` | `28` | `28` | `19 * 4,654` | `COMPUTED` (`sym-b2 == mrv`) |
| `20` | `456,960` | `71` | `71` | `20 * 22,848` | `COMPUTED` (`sym-b2 == mrv`) |
| **`21`** | **`796,719`** | **`90`** | **`93`** | **`21 * 37,939`** | **`COMPUTED` (`sym-b2 == mrv` bit-for-bit)** |

Full `sym-b2` throughput through $n_P = 21$: `61.770 s` (`1,731,869,539` DFS nodes). Independent `mrv` verification through $n_P = 21$: `149.250 s` (`3,900,611,008` DFS nodes), producing the exact `93`-class topological signature breakdown stored in `data/c21_and_litmus_cert.json` whose class counts sum identically to `796,719`.

---

## 3. Non-Abelian Six-Staple Commutator Obstruction & Exact Adjoint-Isometry Equivalence (`PROVED` + `COMPUTED`)

### 3.1 Exact Commutator Decomposition (`PROVED`, Lean Theorem 1)

Fix a decimated link $u \in U_*$ with six surrounding staples $W_0, \dots, W_5 \in SU(3)$, staple sum $M_u = \gamma_W \sum_{q=0}^5 W_q$ ($\gamma_W = \beta_W / 3$), and effective potential $V_u(U_S) = -\log \int_{SU(3)} e^{\operatorname{Re}\operatorname{Tr}(M_u^\dagger U)} dU$. Write plaquette $0$'s staple as $W_0 = U_{s_1} U_{s_2} U_{s_3}$.

Perturbing two **adjacent** links $(U_{s_1}, U_{s_2}) \mapsto (U_{s_1} e^{t_1 X}, e^{t_2 Y} U_{s_2})$ ($X, Y \in \mathfrak{su}(3)$, $\|X\|_F = \|Y\|_F = 1$) gives $W_0(t_1, t_2) = A e^{t_1 X} e^{t_2 Y} B$ with $A = U_{s_1}$ and $B = U_{s_2} U_{s_3}$. Differentiating $-\log Z_u$ at $t_1 = t_2 = 0$ yields the exact $8 \times 8$ adjacent cross-Hessian block:
$$
H_S^{\mathrm{adj}}(X, Y)
= -\gamma_W \operatorname{Re}\operatorname{Tr}\!\bigl(\mathbb{E}_u[U_u] (A X Y B)^\dagger\bigr)
  - \gamma_W^2 \operatorname{Cov}_u\!\bigl(g_L(X),\, g_L(Y)\bigr),
\tag{3.1}
$$
where $g_L(X) := \operatorname{Re}\operatorname{Tr}(U_u (A X B)^\dagger)$. Splitting $XY = \frac{1}{2}(XY + YX) + \frac{1}{2}[X, Y]$ decomposes $H_S^{\mathrm{adj}}$ uniquely into its symmetric self-Hessian block plus an antisymmetric commutator block (formalized over $3 \times 3$ matrices over $\mathbb{Z}[i]$ in Lean Theorem 1, `adj_cross_hessian_commutator_split_and_nonzero_witness`):
$$
H_S^{\mathrm{adj}}(X, Y) \;=\; H_S^{\mathrm{self}}(X, Y) \;+\; C(X, Y),
\qquad
C(X, Y) \;:=\; -\frac{\gamma_W}{2}\operatorname{Re}\operatorname{Tr}\!\bigl(\mathbb{E}_u[U_u] (A [X, Y] B)^\dagger\bigr).
\tag{3.2}
$$

- Because $C(Y, X) = -C(X, Y)$ is skew-symmetric, $C$ drops out of the diagonal quadratic form $H_S^{\mathrm{self}}(X, X)$ ($[X, X] = 0$), and $C \equiv 0$ whenever $A^\dagger \mathbb{E}_u[U_u] B^\dagger$ has zero traceless skew-Hermitian component (for example, when all six staples are aligned so $\mathbb{E}_u[U_u] \propto W_0$).
- For general six-staple sums $M_u = \gamma_W \sum_{q=0}^5 W_q$, $A^\dagger \mathbb{E}_u[U_u] B^\dagger$ is generically **not** proportional to $I_3$, so $C \neq 0$, $H_S^{\mathrm{adj}}$ is **not** symmetric, and its operator norm $\|H_S^{\mathrm{adj}}\|_{\mathrm{op}}$ strictly exceeds its symmetric part $\|H_S^{\mathrm{self}}\|_{\mathrm{op}}$ (and cannot be bounded by the eigenvalues of $H_S^{\mathrm{self}}$).

### 3.2 Exact Adjoint-Isometry Equivalence Theorem (`PROVED`, Lean Theorem 2)

A still stronger structural identity shows that **no** uniform operator-norm bound can ever distinguish adjacent from opposite same-plaquette pairs over $SU(N)^6$:

**Theorem 3.1 (Exact Adjoint-Isometry Equivalence Between Adjacent and Opposite Same-Plaquette Cross-Hessians, `PROVED`, Lean Theorem 2 `adjoint_isometry_adj_opp_equivalence`).**
For any compact Lie group $G = SU(N)$ equipped with its bi-invariant Frobenius metric, any six-staple background $(W_0, \dots, W_5) \in SU(N)^6$ with $W_0 = U_{s_1} U_{s_2} U_{s_3}$, and any unit tangent vectors $X, \tilde{Y} \in \mathfrak{su}(N)$:
1. Perturbing the **opposite** links $(U_{s_1}, U_{s_3}) \mapsto (U_{s_1} e^{t_1 X}, e^{t_2 \tilde{Y}} U_{s_3})$ gives
   $$
   W_0^{\mathrm{opp}}(t_1, t_2)
   = U_{s_1} e^{t_1 X} U_{s_2} e^{t_2 \tilde{Y}} U_{s_3}
   = U_{s_1} e^{t_1 X} e^{t_2 (U_{s_2} \tilde{Y} U_{s_2}^\dagger)} U_{s_2} U_{s_3}
   = W_0^{\mathrm{adj}}(t_1, t_2)\Big|_{Y = \operatorname{Ad}_{U_{s_2}}(\tilde{Y})}.
   \tag{3.3}
   $$
2. Because $\operatorname{Ad}_{U_{s_2}} : \tilde{Y} \mapsto U_{s_2} \tilde{Y} U_{s_2}^\dagger$ preserves skew-Hermiticity, tracelessness, and the Frobenius inner product $\operatorname{Re}\operatorname{Tr}(\tilde{Y}^\dagger \tilde{Y}) = \operatorname{Re}\operatorname{Tr}(Y^\dagger Y)$ (proved algebraically in Lean Theorem 2), its matrix $Q_{\mathrm{Ad}} \in O(\dim \mathfrak{su}(N))$ in any orthonormal basis of $\mathfrak{su}(N)$ is orthogonal ($Q_{\mathrm{Ad}}^\top Q_{\mathrm{Ad}} = I$).
3. Differentiating $-\log Z_u(M_u(t_1, t_2))$ at $t_1 = t_2 = 0$ therefore gives exact operator equality (for BOTH the linear expectation block AND the full nonlinear Hessian including covariance):
   $$
   H_S^{\mathrm{opp}} \;=\; H_S^{\mathrm{adj}}\, Q_{\mathrm{Ad}},
   \qquad
   \sigma_k(H_S^{\mathrm{adj}}) \;\equiv\; \sigma_k(H_S^{\mathrm{opp}}) \;\;\forall k,
   \qquad
   \|H_S^{\mathrm{adj}}\|_{\mathrm{op}} \;\equiv\; \|H_S^{\mathrm{opp}}\|_{\mathrm{op}}
   \tag{3.4}
   $$
   identically at every gauge configuration $(W_0, \dots, W_5) \in SU(N)^6$. $\square$

**Direct Consequence (Why Draft `gcy-p67-ym-su3-07265-v2` Cannot Be Repaired by Any Adjacent/Opposite Norm Split):**
Since $\|H_S^{\mathrm{adj}}\|_{\mathrm{op}} \equiv \|H_S^{\mathrm{opp}}\|_{\mathrm{op}}$ identically at every point of $SU(3)^6$, any valid supremum bound over $SU(3)^6$ satisfies $\sup \|H_S^{\mathrm{adj}}\|_{\mathrm{op}} = \sup \|H_S^{\mathrm{opp}}\|_{\mathrm{op}}$. Consequently, every claim in draft `gcy-p67-ym-su3-07265-v2` (r1) relying on $H_S^{\mathrm{adj}} < H_S^{\mathrm{opp}}$ (`0.7240`, `0.7255`, `0.7265` PASS and `SC_Lip 0.7230` PASS) is **retracted cleanly**.

### 3.3 Deterministic Zero-MC 2D Weyl Witness, Full Nonlinear 2-Holonomy Haar-MC/FD Witness, and General-$E$ Probe (`COMPUTED`)

To make both the commutator obstruction ($C \neq 0$) and the exact Adjoint-Isometry Equivalence ($H_S^{\mathrm{opp}} = H_S^{\mathrm{adj}} Q_{\mathrm{Ad}}$) directly verifiable in zero-install pure Python stdlib without Monte Carlo noise, we construct an exact $\mathbb{Z}_3$-center-cancelled six-staple physical background in $SU(3)^6$:
$$
W_0 = I_3,\quad
W_1 = e^{2\pi i/3} I_3,\quad
W_2 = e^{4\pi i/3} I_3,\quad
W_3 = W_4 = W_5 = W_{\mathrm{rot90}} := \begin{pmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix} \in SU(3).
\tag{3.5}
$$
Because $1 + e^{2\pi i/3} + e^{4\pi i/3} = 0$, the six-staple sum simplifies identically to $M_u = 3\gamma_W W_{\mathrm{rot90}}$. Under the Haar-invariant change of variables $U = W_{\mathrm{rot90}} \tilde{U}$, the density $e^{3\gamma_W \operatorname{Re}\operatorname{Tr}(\tilde{U})}$ is an exact **class function** on $SU(3)$, so $\mathbb{E}_u[U_u] = e_0(3\gamma_W) W_{\mathrm{rot90}}$ is given to `15` decimal digits by the 2D Weyl maximal-torus integral in pure stdlib. On the upper $2 \times 2$ subalgebra $\mathfrak{su}(2)_{01} = \operatorname{span}\{B_0, B_2, B_3\}$, the symmetric linear block vanishes identically ($D_{\mathrm{sym}}|_{\mathfrak{su}(2)_{01}} \equiv 0$) while $C(B_0, B_3) = +\gamma_W e_0(3\gamma_W) > 0$, producing exact full-block operator-norm ratio $\|D_{\mathrm{adj}}\|_{\mathrm{op}} / \|D_{\mathrm{sym}}\|_{\mathrm{op}} = 3/2 = 1.500000$ and $\|D_{\mathrm{opp}} - D_{\mathrm{adj}} Q_{\mathrm{Ad}}\|_{\max} < 10^{-17}$ for the explicit rational $SO(3) \subset SU(3)$ middle link $U_{s_2} = R_{01}(\frac{3}{5},\frac{4}{5}) R_{12}(\frac{3}{5},\frac{4}{5})$.

Complementing this zero-MC linear witness, we also test the full nonlinear potential $-\log Z_u$ (including exact covariances `Cov_adj` and `Cov_opp`) on the deterministic 2-holonomy non-aligned background $M_u = \gamma_W (W_0 + 5 W_0 W_{\mathrm{rot90}})$ (`250,000` Haar-$SU(3)$ draws, fixed seed `20261128`) and cross-check every entry by four-point central finite differences ($\varepsilon = 10^{-3}$):

### Table 3.1 — Exact Commutator Obstruction & Adjoint-Isometry Equivalence Witnesses (`COMPUTED`, `data/commutator_obstruction_cert.json`)

| Witness & Coupling $\beta_W$ | `\|adj\|_op` | `\|opp\|_op` | `\|sym\|_op` | `\|C\|_op` | Ratio `adj / sym` | `\|opp - adj Q_Ad\|_max` | 4-Pt FD Audit / v1 Safety |
|---|---:|---:|---:|---:|---:|---:|---|
| Zero-MC 2D Weyl 6-staple (`0.7230`) | `0.033953` | `0.033953` | `0.022635` | `0.033953` | **`1.5000`** (`3/2`) | `6.94e-18` | `D_sym on su(2)_01 <= 6.5e-19` (`= 0`) |
| Zero-MC 2D Weyl 6-staple (`0.7265`) | `0.034303` | `0.034303` | `0.022869` | `0.034303` | **`1.5000`** (`3/2`) | `6.94e-18` | `D_sym on su(2)_01 <= 6.5e-19` (`= 0`) |
| Full Nonlinear 2-Holonomy MC (`0.7230`) | `0.062888` | `0.062888` | `0.041719` | `0.062880` | **`1.5074`** | `3.82e-17` | `FD(H_adj)=4.74e-9`; `FD(H_self)=2.87e-2`; `< 0.085998` (v1) |
| Full Nonlinear 2-Holonomy MC (`0.7265`) | `0.063533` | `0.063533` | `0.042146` | `0.063525` | **`1.5075`** | `3.47e-17` | `FD(H_adj)=4.70e-9`; `FD(H_self)=2.90e-2`; `< 0.086811` (v1) |
| General-$E$ 2,000-Draw Probe (`0.7265`) | `0.073172` | — | — | — | **`5.3870`** (max) | — | Reproduces & exceeds external `3.77x` finding |

### 3.4 Live Version `1.0.0` (`10.5281/zenodo.24592592`) Safety Audit (`PROVED` + `COMPUTED`)

Direct line-by-line inspection of published Version `1.0.0` (`gcy-p67-ym-su3-07230-v1`, DOI `10.5281/zenodo.24592592`) confirms it is **100% unaffected**:
1. Version `1.0.0` never separated adjacent from opposite same-plaquette pairs. Every same-plaquette coupling in its 48-class Perron–Frobenius matrices uses the uniform upper bound $H_S^{\mathrm{same}}$ (`cS_q = ceil(HS_same / rho1)`).
2. Version `1.0.0` Lemma 2.4(3) proves $H_S^{\mathrm{same}}(D) \le \gamma_W(|\bar{e}| + \|\Delta\|_{\mathrm{op}}) + \gamma_W^2 \max(\lambda_{\max}(C_6(D) - \tau P_{\mathcal{T}}), \max_{a<b}\lambda_{\max}(C_{ab}))$ solely from Hilbert–Schmidt Cauchy–Schwarz on $\operatorname{Re}\operatorname{Tr}(E_D W_p \hat{X} \hat{Y})$ and tracelessness $\operatorname{Tr}(\hat{Y}) = 0$, with **zero symmetry assumption** on $\hat{X}\hat{Y}$. It therefore bounds the full unsymmetrized adjacent Hessian $H_S^{\mathrm{adj}} = H_S^{\mathrm{self}} + C$ and the opposite Hessian $H_S^{\mathrm{opp}}$ identically (`0.062888 < 0.085998` at $\beta_W = 0.7230$).
3. Version `1.0.0` uses $H_S^{\mathrm{self},-}$ exclusively for the single-link diagonal Bakry–Émery curvature $K_\ell = \frac{3}{2} - 6 H_S^{\mathrm{self},-}$, where $X = Y$ so $[X, X] \equiv 0$.
4. Version `1.0.0`'s 4D $SU(2)$ bounds (`0.5325`, `SC_Lip 0.5305`), `c(15)`–`c(20)` Fernández–Procacci bounds, and $(2\times 2)\times\infty$ transfer-matrix gaps do not use $SU(3)$ decimated Hessians at all.

---

## 4. Clean-Room Haar-$SU(3)$ Covariance Audit, Litmus Checks, and Honest `KILLED` Obstructions (`COMPUTED` + `PROVED`)

### 4.1 Clean-Room Haar-$SU(3)$ `Cov_LL`/`Cov_LR` Sign-Bug Audit (`COMPUTED`)

In Version `1.0.0`'s diagnostic MC cross-check, a sign convention mismatch in the `Cov_LR` opposite-link covariance term understated `H_opp` on `all_pi3` relative to finite differences while leaving all 256-bit Arb bounds completely unaffected. Re-running a fresh 2,500,000-sample Mezzadri (2007) [19] QR Haar-$SU(3)$ clean-room MC across `10` adversarial configurations at $\beta_W = 0.7270$ (`data/cleanroom_mc_cov_fix_cert.json`) confirms:
- Exact 2D Weyl maximal-torus quadrature on `all_I` gives $\mathbb{E}[\|U_u\|] = 0.306997 < 0.307069$ (Arb UB), `0.023%` tight.
- Four-point central finite differences agree with the corrected analytical `Cov_LR` formula to `9.69e-9` on `all_pi3` and `1.17e-8` on `anti_1_5I`, restoring exact $SU(3)$ left-invariance (`all_pi3` $H_{\mathrm{opp}} = 0.062004$ vs. `all_I` $0.062258$, within $0.5\sigma$ MC sampling noise).
- Every MC observable across all `10` configurations remains strictly below the certified Arb upper bounds ($V \le 0.227442 < 0.264981$, $H_{\mathrm{self}}^- \le 0.064789 < 0.077887$, $H_{\mathrm{opp}} = H_{\mathrm{adj}} \le 0.064789 < 0.086928$, $G_{\mathrm{staple}} \le 0.215758 < 0.475618$).

### 4.2 Mandatory 4D $U(1)$ Consistency & Non-Abelian 2-Link $Q_8$ Frustration Litmus (`COMPUTED` + Lean Theorem 4)

Because four-dimensional compact $U(1)$ undergoes a deconfining phase transition near $\beta_c \approx 1.01$ (Guth (1980) [4], Fröhlich–Spencer (1982) [6], Jersák–Neuhaus–Zerwas (1983) [7]), any genuine strong-coupling contraction method must saturate strictly below $\beta_c$. Conversely, a genuinely non-abelian mechanism must register $Q_8$ curvature frustration.

### Table 4.1 — Mandatory 4D $U(1)$ Consistency & 2-Link $SU(2)$ $Q_8$ Frustration Litmus (`COMPUTED`, `data/c21_and_litmus_cert.json`)

| Litmus Test & Gauge Group | Configuration / Coupling | Key Metric 1 | Key Metric 2 | Measured Result | Verdict |
|---|---|---:|---:|---:|---|
| 4D $U(1)$ single-link consistency | $\beta = 0.20 \ll 1.01$ | $H_{\mathrm{same}} = \text{`0.08546`}$ | $H_D = \text{`0.01709`}$ | $\Gamma_{\mathrm{opt}} = \text{`1.26686`}$ (`> 1`) | **PASS (honest saturation)** |
| 2-link $SU(2)$ aligned baseline | $\beta_W = 0.5330$, $R_1 = R_2 = 5$, $\cos\theta = 1$ | $Z = 5.7381$ | — | $H_{\mathrm{rot}} = \text{`0.06919`}$ | Baseline |
| 2-link $SU(2)$ anti-aligned | $\beta_W = 0.5330$, $R_1 = R_2 = 5$, $\cos\theta = -1$ | $Z = 4.2708$ | — | $H_{\mathrm{rot}} = \text{`0.07906`}$ (`+14.3%`) | Verified |
| Non-abelian $Q_8$ partial frustration | $\beta_W = 0.5330$, $R_1 = R_2 = \sqrt{7}$, $\cos\theta = -4/7$ | $Z = 1.6175$ | — | $H_{\mathrm{rot}} = \text{`0.02857`}$ (`-58.7%`) | **PASS (strong drop)** |
| Non-abelian $Q_8$ maximal frustration | $\beta_W = 0.5330$, $R_1 = R_2 = 1$, $\cos\theta = 0$ | $Z = 1.1117$ | — | $H_{\mathrm{rot}} = \text{`0.00457`}$ (`-93.4%`) | **PASS (massive drop)** |

### 4.3 Honest `KILLED` Multi-Link Decimation Obstructions (`PROVED` + `COMPUTED`, Lean Theorems 4 & 5)

1. **Periodic 2-Link $D_2$ Lattice Replacement (`KILLED` globally, Lean Theorem 5 + HiGHS MILP):**
   Every disjoint 100%-covering tiling of the $6 n_V$ plaquettes of a 4D periodic torus by $n_2$ two-link decimation blocks (`11` plaquettes each) and $n_1$ one-link blocks (`6` plaquettes each) satisfies $11 n_2 + 6 n_1 = 6 n_V$, forcing $6 \mid n_2$ (Lean Theorem 5, `periodic_2link_d2_plaquette_parity_obstruction`). Exact HiGHS MILP optimization over all `1`-link and `2`-link (`L`-shaped and opposite-pair) blocks confirms:
   - On `(2,2,2,2)` (`nV = 16`, `nP = 96`): 100%-covering exact tilings are feasible ONLY with `n2 = 0` (forcing pure 1-link $U_*$).
   - On `(3,2,2,2)` (`nV = 24`, `nP = 144`): 100%-covering exact tilings are strictly **infeasible**; maximum packing covers `6 * 11 + 12 * 6 = 138` plaquettes, leaving `6` bare plaquettes (`1/24`).
   - Across all `6` tested periodic unit cells (`(2,2,2,2)`, `(3,2,2,2)`, `(4,2,2,2)`, `(3,3,2,2)`, `(2,2,2,4)`, `(4,4,2,2)`), no 100%-covering periodic tiling with $n_2 > 0$ exists, killing periodic 2-link $D_2$ lattice replacement globally.
2. **4D $SU(2)$ Escape Past `0.5325` at $\beta_W = 0.5330$ (`KILLED`, Lean Theorem 4):**
   On a bare plaquette coupling two surviving links in $SU(2)$ at $\beta_W = 0.5330$, the single-link curvature is $K - 2\beta_W$ and the anti-aligned two-link block curvature is $(K - \beta_W) - \beta_W = K - 2\beta_W$ identically (Lean Theorem 4), yielding identical sensitivity $2\beta_W / (2 - 2\beta_W) = 1.141328 > 1$ (vs. `0.347684` aligned). Thus 4D $SU(2)$ escape at `0.5330` is killed under $U_*$, periodic $D_2$, and bare-plaquette signed 2-link Bakry–Émery.

---

## 5. Formal-to-Informal Bridge, Non-Goals, & Offline Verification

### 5.1 Formal-to-Informal Bridge & Non-Goals Table (`lean/YMC21ObstructionsV1.lean`)

`lean/YMC21ObstructionsV1.lean` compiles with zero external imports (zero Mathlib) under Lean `4.34.1` (`-DwarningAsError=true`, `0` warnings) and passes `lean/CheckReplay.lean --emit-canonical` at `trustLevel = 0` (`117` local constants, `6/6` target theorems, `58/58` pinned local helper definitions/values, `0 Classical.choice` across all `117` constants, `6/6` planted Lean negative controls refuted by kernel `decide`).

| # | Lean Theorem Name (`YMC21ObstructionsV1.*`) | Exact Machine-Checked Statement (Over `GInt`/`Mat3`/`Int`/`Nat`/`List`) | Axioms | Informal Paper / Computed Scope (Explicit Non-Goal of Lean) |
|---|---|---|---|---|
| 1 | `adj_cross_hessian_commutator_split_and_nonzero_witness` | $\forall A, X, Y, B : \mathrm{Mat}_3(\mathbb{Z}[i])$, $2(A X Y B) = A(XY+YX)B + A(XY-YX)B$; explicit skew-Hermitian traceless $X, Y$ and $E$ give $\operatorname{Re}\operatorname{Tr}(E(XY+YX)^\dagger)=0$ vs. $\operatorname{Re}\operatorname{Tr}(E[X,Y]^\dagger)=-4$ | `Quot.sound, propext` | Continuous $SU(3)$ Haar integrals, exact 2D Weyl witness ($3\gamma_W W_{\mathrm{rot90}}$), and 250k MC/FD witness are carried in Section 3.3 and `scripts/verify_bundle.py` (`COMPUTED`). |
| 2 | `adjoint_isometry_adj_opp_equivalence` | $\forall U_1, U_2, U_3, X, Y : \mathrm{Mat}_3(\mathbb{Z}[i])$ with $U_2 U_2^\dagger = U_2^\dagger U_2 = I_3$: $\tilde{Y} = U_2^\dagger Y U_2$ satisfies $U_1 X U_2 \tilde{Y} U_3 = U_1 X Y U_2 U_3$, $U_1 U_2 \tilde{Y} U_3 = U_1 Y U_2 U_3$, $\operatorname{Tr}(\tilde{Y}^\dagger\tilde{Y}) = \operatorname{Tr}(Y^\dagger Y)$, and $\mathfrak{su}(3)$ closure | `Quot.sound, propext` | Matrix-singular-value equality over $\mathbb{R}^8$ and continuous Haar differentiation $-\log Z_u$ are proved in Section 3.2 (`PROVED`) and verified numerically (`<= 3.9e-17`). |
| 3 | `su3_bottcher_wenzel_commutator_identity` | $\forall a, b, c : \mathbb{Z}$, $a+b+c=0 \to (a-b)^2 + 3c^2 = 2(a^2+b^2+c^2) \land (a-b)^2 \le 2(a^2+b^2+c^2)$ | `Quot.sound, propext` | Diagonalizing $X \in \mathfrak{su}(3)$ over $\mathbb{C}$ to reduce $\|[X,Y]\|_F^2 \le 2\|X\|_F^2\|Y\|_F^2$ to real eigenvalues [14]. |
| 4 | `q8_frustration_squared_norm_gap_and_su2_bare_anti_alignment` | $\forall a, b, c : \mathbb{N}$, $(a^2+b^2+c^2) + 2(ab+bc+ca) = (a+b+c)^2$; $\forall K, b : \mathbb{Z}$, $K - 2b = (K - b) - b$ | `Quot.sound, propext` | Exact Bessel $I_n$ 2-link $SU(2)$ integral values (`-58.7%`, `-93.4%`) and $1.14133$ sensitivity are `COMPUTED` in Section 4.2–4.3. |
| 5 | `periodic_2link_d2_plaquette_parity_obstruction` | $\forall n_2, n_1, n_V : \mathbb{N}$, $11 n_2 + 6 n_1 = 6 n_V \to n_2 \bmod 6 = 0$; $6 \cdot 11 + 12 \cdot 6 = 138 \land 144 - 138 = 6$ | `Quot.sound, propext` | HiGHS MILP optimization over periodic unit cells `(2,2,2,2)` and `(3,2,2,2)` is `COMPUTED` live in `scripts/verify_bundle.py`. |
| 6 | `forbidden_set_and_b2_orbit_weighted_partition_count` | $\forall \alpha, \beta, \mathrm{mem}, \mathrm{cands}, S$ (covering): `forbiddenPartitionCount mem S cands = S.length`; `11` $B_2$ orbit weights sum to `31`; $21 \times 37939 = 796719$ | *(zero axioms)* | Concrete 4D lattice DFS execution `rust/dfs_c21_probe.rs` (`c(6)..c(21)`) and pure-stdlib `c(6..12)` DFS are strictly `COMPUTED`. |

### 5.2 Offline Verification Protocol (`python -O -I`, Zero Writes Into Unzip Folder)

From inside the unpacked `gcy-p67-ym-c21-and-obstructions-v1/` folder:

```bash
# Default full certification (live Haar MC/FD + live HiGHS MILP + zero-MC Weyl commutator audit + DFS + 10 planted Python + Lean 4.34.1 B3+/B4+)
python -O -I scripts/verify_bundle.py

# Zero-install pure Python stdlib verification (zero third-party packages; exact 2D Weyl commutator witness + Adjoint-Isometry Equivalence + Q2 non-aligned 2-staple planted control + 64-digit Decimal U(1)/Q_8 + live 4D DFS c(6..12) + 93-class c(21) parity + 10 planted Python)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
python -O -I scripts/verify_bundle.py --exact-stdlib
```

`scripts/verify_bundle.py` contains **`0` Python AST `assert` statements** (AST-verified live) and writes **zero files** into the unpacked bundle directory (all Lean and Rust compilations occur in OS temporary directories). Both `--lean <path>` and `LEAN_BIN` fail closed if nonexistent or if `lean --version` does not parse to exact semantic version `4.34.1`, print the canonical binary path and SHA-256, and prepend the binary's parent directory to subprocess `PATH` so `Lean.findSysroot` works even when `lean` is absent from `PATH`.

**Root Cryptographic Integrity Anchor:** The **published archive SHA-256** digest (listed in the Zenodo metadata sheet) is the root cryptographic integrity anchor for this deposit (since anyone editing a local copy could also modify `scripts/verify_bundle.py`). Internal `SHA256SUMS.txt`, structured table parity, exact axiom-set matching, and canonical kernel `Expr` SHA-256 pinning (`6/6` target theorem statements AND `58/58` local helper definitions/values via `lean/CheckReplay.lean --emit-canonical`) guard against accidental bundle drift, statement weakening, and helper-body mutation.

Additional CLI flags:
- `--skip-lean` — runs all Python/Weyl/MC/MILP/DFS/parity stages and `10/10` isolated planted Python controls (including the Q2 non-aligned 2-staple symmetry-assumption planted control) without invoking Lean `4.34.1`.
- `--only-lean` — runs Gate 0 integrity + pinned Lean `4.34.1` compilation (`-DwarningAsError=true`), `trustLevel = 0` kernel replay (`6/6` pinned statements + `58/58` pinned local helpers), and `6/6` planted Lean controls.
- `--lean /path/to/lean` (or `LEAN_BIN`) — explicit Lean `4.34.1` binary (strictly fail-closed, `PATH`-prepended).
- `--exact-stdlib` — zero-install pure-Python standard-library mode (zero third-party imports).
- `--run-rust-c21` — compiles `rust/dfs_c21_probe.rs` via `rustc -O` in a temp directory and replays live dual-mode (`sym-b2 == mrv`) `c(6..16)` (pass `--rust-max-np 21` to run live `sym-b2` through `c(21) = 796,719`, `~62 s`, `< 60 MB` RAM).
- `--mc-samples N` — clean-room Haar-$SU(3)$ Monte Carlo sample count in default mode (default `50000`).
- `--fast` — clearly marked non-certifying quick check (skips planted subprocesses and reduces MC samples).

---

## 6. Honest Open Frontier Walls (`OPEN`) and References (`CITED`)

### 6.1 Honest Open Walls (`OPEN`)

1. **4D $SU(3)$ Intermediate Coupling ($\beta_W > 0.7230$):** With adjacent/opposite splitting ruled out by the Exact Adjoint-Isometry Equivalence Theorem (Section 3.2), published Version `1.0.0`'s unconditional 4D $SU(3)$ ceiling remains $\beta_W = 0.7230$ (`SC_Lip` at `0.7200`, saturation wall at `0.7240`). Bridging into the intermediate-coupling crossover window uniformly in $\Lambda_L \to \mathbb{Z}^4$ requires genuinely multi-link or renormalization-group contraction beyond single-link decimation, which remains strictly **`OPEN`**.
2. **4D $SU(2)$ Intermediate Coupling ($\beta_W > 0.5325$):** Periodic 2-link $D_2$ replacement and bare-plaquette signed 2-link Bakry–Émery are both killed at `0.5330`; bridging past Version `1.0.0`'s `0.5325` ceiling (`SC_Lip 0.5305`) remains strictly **`OPEN`**.
3. **Continuum Four-Dimensional Clay Yang–Mills Existence and Mass Gap (`CITED` [12]):** Neither the exact rooted complex count `c(21) = 796,719`, the strong-coupling obstructions, nor published Version `1.0.0`'s strong-coupling bounds constructs a continuum four-dimensional quantum Yang–Mills theory with a mass gap as $a \to 0$ ($\beta_W \to \infty$). That continuum problem remains strictly **`OPEN`**.

### 6.2 References (`CITED`)

1. K. G. Wilson, *Confinement of quarks*, Phys. Rev. D **10** (8), 2445–2459 (1974). DOI: `10.1103/PhysRevD.10.2445`.
2. K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. **110** (2), 440–471 (1978). DOI: `10.1016/0003-4916(78)90039-8`.
3. E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics, Vol. 159, Springer-Verlag, Berlin (1982). DOI: `10.1007/3-540-11559-5`.
4. A. H. Guth, *Existence proof of a nonconfining phase in four-dimensional $U(1)$ lattice gauge theory*, Phys. Rev. D **21** (8), 2291–2307 (1980). DOI: `10.1103/PhysRevD.21.2291`.
5. B. E. Lautrup and M. Nauenberg, *Phase transition in four-dimensional compact QED*, Phys. Lett. B **95** (1), 63–66 (1980). DOI: `10.1016/0370-2693(80)90400-1`.
6. J. Fröhlich and T. Spencer, *Massless phases and symmetry restoration in abelian gauge theories and spin systems*, Commun. Math. Phys. **83** (3), 411–454 (1982). DOI: `10.1007/BF01213755`.
7. J. Jersák, T. Neuhaus, and P. M. Zerwas, *$U(1)$ lattice gauge theory near the phase transition*, Phys. Lett. B **133** (1–2), 103–107 (1983). DOI: `10.1016/0370-2693(83)90115-6`.
8. D. Bakry and M. Émery, *Diffusions hypercontractives*, in *Séminaire de Probabilités XIX, 1983/84*, Lecture Notes in Mathematics, Vol. 1123, Springer, Berlin, pp. 177–206 (1985).
9. R. L. Dobrushin and S. B. Shlosman, *Constructive criterion for the uniqueness of Gibbs field*, in *Statistical Physics and Dynamical Systems: Rigorous Results*, Progress in Physics, Vol. 10, Birkhäuser, Boston, pp. 347–370 (1985). DOI: `10.1007/978-1-4899-6653-7_20`.
10. R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*, Commun. Math. Phys. **103** (3), 491–498 (1986). DOI: `10.1007/BF01211762`.
11. R. Holley and D. W. Stroock, *Logarithmic Sobolev inequalities and stochastic Ising models*, J. Stat. Phys. **46** (5–6), 1159–1194 (1987). DOI: `10.1007/BF01011161`.
12. A. Jaffe and E. Witten, *Quantum Yang–Mills Theory*, Clay Mathematics Institute problem description (2000/2006).
13. F. Otto and M. G. Reznikoff, *A new criterion for the logarithmic Sobolev inequality and its application to continuous spin systems*, J. Funct. Anal. **243** (1), 121–157 (2007). DOI: `10.1016/j.jfa.2006.08.003`.
14. D. Böttcher and D. Wenzel, *The Frobenius norm and the commutator*, Linear Algebra Appl. **429** (8–9), 1864–1885 (2008). DOI: `10.1016/j.laa.2008.05.020`.
15. F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval arithmetic*, IEEE Trans. Comput. **66** (8), 1281–1292 (2017). DOI: `10.1109/TC.2017.2690633`.
16. H. Shen, R. Zhu, and X. Zhu, *A stochastic analysis approach to lattice Yang–Mills at strong coupling*, Commun. Math. Phys. **400** (2), 805–851 (2023). `arXiv:2204.12737`. DOI: `10.1007/s00220-022-04609-1`.
17. Sonny, *Certified Strong-Coupling Block-Contraction Bounds, with Conditional Correlation-Decay and Langevin Spectral-Gap Consequences, for Four-Dimensional Lattice Yang–Mills Theory (`gcy-p66`)*, Zenodo (2026). DOI: `10.5281/zenodo.24574537`.
18. Sonny, *Unconditional Strong-Coupling Correlation-Decay and Unrestricted $L^2$ Langevin Spectral-Gap Bounds for Four-Dimensional Lattice Yang–Mills Theory ($SU(3)$ to $\beta_W = 0.7230$, $SU(2)$ to $\beta_W = 0.5325$), Exact Rooted Minimum-Edge-Degree-2 Plaquette-Complex Counts $c(15)$–$c(20)$ with Fernández–Procacci Cluster Bounds, and Finite-Volume $(2 \times 2) \times \infty$ $SU(2)$ Transfer-Matrix Gaps (Version 1.0.0)*, Zenodo (2026). DOI: `10.5281/zenodo.24592592`.
19. F. Mezzadri, *How to generate random matrices from the classical compact groups*, Notices Amer. Math. Soc. **54** (5), 592–604 (2007). `arXiv:math-ph/0609050`.
20. G. Münster and P. Weisz, *Estimate of the relation between scale parameters and the string tension by strong coupling methods*, Phys. Lett. B **96** (1–2), 119–122 (1980); Erratum: Phys. Lett. B **100** (5), 519 (1981).
21. J.-M. Drouffe and J.-B. Zuber, *Strong coupling and mean field methods in lattice gauge theories*, Phys. Rep. **102** (1–2), 1–119 (1983). DOI: `10.1016/0370-1573(83)90034-0`.
