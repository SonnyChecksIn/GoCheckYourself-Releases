# Certified Strong-Coupling Block-Contraction Bounds, with Conditional Correlation-Decay and Langevin Spectral-Gap Consequences, for Four-Dimensional Lattice Yang–Mills Theory: $SU(3)$ to $\beta_W = 0.6800$, $SU(2)$ to $\beta_W = 0.5073$, and Closed-2-Surface Fernández–Procacci Expansions

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p66-ym-su3-06800-strong-end-v1` (Version `1.0.0`, `2026-11-26`, `GCY-1` Standard)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **Claim Taxonomy:** Every claim below is labeled explicitly as **`PROVED`** (all-quantified theorem proved in the Lean 4.34.1 kernel with `0 Classical.choice` and `0 Quot.sound`, or complete analytic derivation in this manuscript), **`COMPUTED`** (256-bit FLINT Arb ball arithmetic, exact `fmpq_mat` rational linear algebra, or exhaustive 4D combinatorial DFS (sound bound `len(d1) <= 4*rem` only), paired where stated with Lean 4.34.1 rational checking), **`CONDITIONAL / STATED`** (analytical block-to-global bridges stated explicitly in §2.4 alongside primary references, not proved in this deposit), **`CITED`** (published primary scholarship with verified DOIs/arXiv identifiers), or **`OPEN`**.

---

## Abstract

We present three reproducible strong-coupling verification suites (**Theorems 1–3**) for four-dimensional Euclidean lattice Yang–Mills theory on periodic even hypercubic tori $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^4$ with standard Wilson action $S_W(U) = \frac{\beta_W}{N}\sum_{p} \operatorname{Re}\operatorname{Tr}(U_p)$ ($\gamma_W := \beta_W / N$):

1. **Theorem 1 — Four-Dimensional $SU(3)$ Direct-Variance Schur Taylor-Model Push to $\beta_W = 0.6800$ (`COMPUTED` (256-bit Arb / exact `fmpq_mat`) contraction bounds, conditional on the analytical block-to-global bridges stated in §2.4; paired with `PROVED` 18D Schur / `TM4` / 16-corner reductions and `PROVED` Lean 4.34.1 algebraic lemmas & rational checks):**
   Integrating out the period-2 link sublattice $U_* \subset E(\Lambda_L)$ ($|U_*| = \frac{1}{4}|E|$, every plaquette meeting $U_*$ once) onto the girth-6 surviving lattice $S = E \setminus U_*$, we replace the Bakry–Émery variance bound $H_D \le \gamma_W^2 / K_u$ (which diverges as $\beta_W \to 3/4$) by the direct 18-dimensional covariance bound $H_D \le \gamma_W^2 \sup_{\|H\|_{\mathrm{op}} \le 6} V_{18}(H)$, where $V_{18}(H) := \sup_{\|Z\|_F = 1} \operatorname{Var}_{\mu_H}(\operatorname{Re}\operatorname{Tr}(U Z))$. Using $SU(3) \times SU(3)$ singular-value reduction and maximal-torus conjugation ($U \mapsto D U D^{-1}$, $D \in T \subset SU(3)$) to block-diagonalize the $18 \times 18$ covariance into one $6 \times 6$ diagonal block $C_6$ and three $4 \times 4$ off-diagonal root blocks, combined with a precompiled `220`-monomial Schur-character series ($L_{\max} = 11$, $Q_{\max} = 6$), degree-1 Taylor Models (`TM4`), and 16-corner convexity with 256-bit Arb Cholesky positive-definiteness across `1,482` adaptive boxes, we compute strict block contraction bounds up to **`\beta_W = 0.6800`** ($> 3.626\times$ the Shen–Zhu–Zhu [13] $SU(3)$ threshold $3/16 = 0.1875$); conditional on the analytical block-to-global bridges stated in §2.4, these contractions give:
   - Pure-Wilson fine-lattice uniform exponential correlation decay `(H2)` on `S-P_{30}` ($\Gamma_0 \le 0.985841 < 1$) and `S-P_{50}` (**$\Gamma_0 \le 0.980858 < 1$**);
   - Full unbounded-polymer fine-lattice `(H2)` on $\mathrm{SC}_{\mathrm{Lip}}(1/1000, 1/1000, \log 4)$ (`S-P_{30}`: $G_\eta \le 0.991550$; `S-P_{50}`: **$G_\eta \le 0.986749 < 1$**, $\eta = 10^{-5}$);
   - Volume-independent positive **Langevin (dynamical) spectral gap** via Two-Scale Variance on $E = U_* \sqcup S$ ($K_u = \frac{3}{2} - 2\beta_W = 0.1400 > 0$, $\Lambda_{AB} = 2\sqrt{3}\beta_W$, conditional on the §2.4 marginal-gap bridges): global gauge-invariant gap **$\rho_{\mathrm{GI}} \ge 3.937 \times 10^{-5}$** on $L^2_{\mathrm{GI}}(\mathrm{SU}(3)^E, \mu_W)$ and **full unrestricted $L^2(\mathrm{SU}(3)^E, \mu_W)$ Langevin gap $\rho_{\mathrm{unr}} \ge 4.947 \times 10^{-6}$** (without Holley–Stroock loss because the exact full-block interior row norm attains $\|M_{\mathrm{int}}^{\mathrm{full}}\|_1 = 8 c_S + 24 c_D = 0.9290896 < 1$ at interior spine links, while even the coordinatewise envelope satisfies $8 c_S + 26 c_D = 0.9566932 < 1$);
   - At **`\beta_W = 0.6360`** on the $6 \times 6$ octahedron block `S-P_1` (`612` boxes), exact rational contraction **$\Gamma_0 = 402404385657 / 405337068868 \le 0.992765 < 1$**, `SC_Lip` $G_\eta \le 0.996486$, and (conditional on §2.4) full unrestricted $L^2$ Langevin gap $\rho_{\mathrm{unr}} \ge 5.358 \times 10^{-5}$, with the $6 \times 6$ rational matrix inverse and contraction checked in Lean 4.34.1 (`axioms = []`).

2. **Theorem 2 — Four-Dimensional $SU(2)$ Tightened Parity-Code Decimation to $\beta_W = 0.5073$ & Bare Multi-Link Incidence Ceilings (`PROVED` Barta–Poincaré & bare incidence ceilings + `COMPUTED` 256-bit Arb / Lean rational contractions, with `(H2)` / Langevin transfer conditional on §2.4):**
   On the parity-code decimation $E = U_E \sqcup S_E$ ($V_{\mathrm{code}} = \{0000, 1111\} \bmod 2$), combining a self-contained Barta–Poincaré proof of $C_\sharp(b) \le 1/4$ for all $b \ge 5/2$ with four tightening refinements (centered one-sided two-star oscillation $a_{\mathrm{two\text{-}stars}} = g_{\mathrm{hi}} - g_{\mathrm{lo}}$, exact 1D LP box majorant for $u_{2,\mathrm{avg}}^{\mathrm{deg}6}$, degree-6 sixth-moment cubic majorant `M6_deg6`, and `SE-P_{100}` $502 \times 502$ Arb inversion) certifies:
   - Single-star exact rational contractions at **`V_{1,3} @ 0.4682`** ($\Gamma_0 = 4260217081702 / 4263164920591 \le 0.999309$, full unrestricted $L^2$ Langevin gap $\ge 8.190 \times 10^{-6}$) and **`V_2 @ 0.4706`** ($\Gamma_0 = 200072989264057480267 / 200099940810151260931 \le 0.999866$, full unrestricted $L^2$ Langevin gap $\ge 1.587 \times 10^{-6}$), both rational inverses checked in Lean 4.34.1;
   - Tube blocks through **`SE-P_{100} @ 0.5073`** pure-Wilson fine `(H2)` ($\Gamma_0 \le 0.999860$, `6.0876x` Shen–Zhu–Zhu's $1/12$, $|b_{\mathrm{lin,tot}}| \le 2.155008 < 5/2$) and **`0.5068`** full unbounded-polymer `SC_Lip(1/1000, 1/1000, \log 4)` ($G_\eta \le 0.999840$), with explicit observable-class scoping: global gauge-invariant Langevin gap **$\rho_{\mathrm{GI}} \ge 1.451 \times 10^{-5}$** (pool $\|M_{\mathrm{int}}\|_1 \le 0.565144 < 1$), $S_E$-gauge-invariant $\rho_8$ Langevin gap $\ge 1.162 \times 10^{-6}$, and strictly positive unrestricted $L^2$ Langevin gap via pure Holley–Stroock (since full $\|M_{\mathrm{int}}^{\mathrm{full}}\|_1 = 1.1233296 > 1$ for $k \ge 2$);
   - Sharp ceilings of the bare multi-link **per-incidence Dobrushin–Shlosman counting bound** with zero interior gauge-fixing vertices: $1/4$ (2-link), $4/15$ (4-link plaquette), $1/3$ (12-link 3D cube), and $4/9 < 1/2$ (32-link 4D hypercube), with the all-quantified $d \ge 9 \implies \beta_W < 1/2$ step proved in Lean 4.34.1.

3. **Theorem 3 — Four-Dimensional Closed-2-Surface Enumeration ($n_P \le 14$), Fernández–Procacci vs. Kotecký–Preiss Dominance, and Periodic Axial-Gauge Audit (`PROVED` + `COMPUTED`):**
   Exhaustive rooted 4D DFS (sound bound `len(d1) <= 4*rem` only) on $\mathbb{Z}^4$ establishes **`c(13) = 0`** and **`c(14) = 1316`** (`1092` degree-2 surfaces + `224` degree-3 complexes, all `224` having exact degree-2 component partition `(2, 4, 8)`, yielding $S_{14,\mathrm{d3}} \le \|F\|_2^4 r_F^{10}$ by $(L^\infty, L^2, L^2)$ Hölder). Deriving the Fernández–Procacci ($W_0 - 1$) criterion on site-supported closed-surface polymers and evaluating exact $N \times N$ Bars–Green Toeplitz norms in 256-bit Arb yields strict **`FP > KP`** convergence thresholds across four gauge groups: **`U(1): 0.1618 > 0.1616`**, **`SU(2): 0.2343 > 0.2337`**, **`SU(3): 0.4570 > 0.4566`** (`KP` verified to fail at `0.4570` with ratio $\ge 1.027294 > 1$), and **`SU(4): 0.6905 > 0.6888`**. A periodic $L = 6$ 4-torus axial-gauge audit confirms `14` bulk, `16` spatial-wrap, and `18` temporal Polyakov-wrap active neighbors, blocking periodic single-link contraction at $2/9$.

Finally, all `9` strong-coupling criteria evaluated on compact four-dimensional Abelian $U(1)$ stay $\le 0.3798 < 0.45 \ll \beta_c^{U(1)} \approx 1.01$; we label this explicitly as a **non-discriminating strong-coupling consistency check** (because compact 4D $U(1)$ is confining below $\beta_c^{U(1)} \approx 1.01$). Extending uniform-in-volume mass-gap bounds across the intermediate crossover regime ($\beta_W > 0.6800$ for $SU(3)$, $\beta_W > 0.5073$ for $SU(2)$) and into the four-dimensional continuum limit remains strictly **`OPEN`**.

---

## 1. Conventions, Evidence Boundaries, and Headline Summary

### 1.1 Lattice Action, Normalization, and Mass-Gap vs. Langevin-Gap Distinction (`PROVED` / `CITED`)

Let $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^4$ be a finite four-dimensional hypercubic torus of even side length $L \ge 6$ with oriented edge set $E(\Lambda_L)$ ($|E| = 4 L^4$) and unoriented plaquette set $\mathcal{P}(\Lambda_L)$ ($|\mathcal{P}| = 6 L^4$). For a compact matrix gauge group $G \in \{SU(N), U(1)\}$ equipped with normalized Haar measure $dU$ and Wilson coupling $\beta_W > 0$, we define $\gamma_W := \beta_W / N$ (for $SU(N)$, $N \ge 2$; for $U(1)$, $S_W(U) = \beta \sum_p \operatorname{Re}(U_p)$) and the pure-Wilson Gibbs measure [1]:
$$
d\mu_W(U) \;=\; \frac{1}{Z_W} \exp\!\Bigl(\gamma_W \sum_{p \in \mathcal{P}(\Lambda_L)} \operatorname{Re}\operatorname{Tr}(U_p)\Bigr) \prod_{e \in E(\Lambda_L)} dU_e.
\tag{1}
$$
In the standard Frobenius bi-invariant metric $\langle X, Y \rangle_F = -\operatorname{Tr}(X Y)$ on $\mathfrak{su}(N)$, the Ricci curvature of $SU(N)$ is $\operatorname{Ric}_{SU(N)} = \kappa_{SU(N)} g$ with $\kappa_{SU(N)} = N/2$ (so $\kappa_{SU(3)} = 3/2$ and $\kappa_{SU(2)} = 1$, matching $\operatorname{Ric}_{S^3} = 2 g_{S^3}$ under the unit-quaternion $S^3$ metric where $\|X\|_{S^3}^2 = \frac{1}{2}\|X\|_F^2$ and $\frac{1}{2}\operatorname{Tr}(U) = \langle U, I \rangle_{\mathbb{R}^4}$).

**Exact translation to Shen–Zhu–Zhu (2023) [13] (`CITED`):** Shen, Zhu, and Zhu [13] write the Wilson action in 't Hooft scaling $\beta_{\mathrm{SZZ}} N \sum_p \operatorname{Re}\operatorname{Tr}(U_p)$ and establish strong-coupling uniqueness, exponential decay, and functional inequalities on $SU(N)$ in dimension $d > 1$ for $|\beta_{\mathrm{SZZ}}| < \frac{1}{16(d-1)}$. In $d = 4$, equating $\beta_{\mathrm{SZZ}} N = \gamma_W = \beta_W / N$ gives $\beta_W = N^2 \beta_{\mathrm{SZZ}}$, so their 4D threshold corresponds to
$$
\beta_{\mathrm{SZZ}}^{\mathrm{Wilson}}(N) \;=\; \frac{N^2}{48} \qquad \Bigl(\frac{1}{12} \approx 0.083333 \text{ for } SU(2),\quad \frac{3}{16} = 0.1875 \text{ for } SU(3),\quad \frac{1}{3} \text{ for } SU(4)\Bigr).
$$

**Explicit distinction between physical mass gap and Langevin spectral gap (`CITED` / `CONDITIONAL / STATED`):**
1. **Uniform exponential decay `(H2)` and Euclidean transfer-matrix mass gap:** Under the conditional overlapping-block analytical bridge stated in §2.4 (eq. (7)), a Dobrushin–Shlosman contraction $\Gamma_0 < 1$ (and weighted $\Gamma_\eta < 1$ with $\eta > 0$) yields volume-independent exponential decay $|\operatorname{Cov}_{\mu_W}(f, \tau_q g)| \le A_c (1 + \rho)^4 e^{-\eta q} \|f\|_\infty \|g\|_\infty$ for gauge-invariant bounded Borel observables supported on balls of radius $\rho$ separated by Euclidean time $q$. Via Osterwalder–Seiler reflection positivity [2, 3] (`CITED`), uniform exponential decay of gauge-invariant correlations implies a strictly positive physical Hamiltonian / transfer-matrix mass gap $m_{\mathrm{phys}} \ge \eta > 0$.
2. **Langevin (dynamical) spectral gap:** Separately, under the conditional marginal-gap transfer inequalities stated in §2.4 (and applied in §3.3) together with the Two-Scale Variance formula [10, 18], one obtains lower bounds on the spectral gap $\rho_{\mathrm{GI}}$ (on gauge-invariant $L^2_{\mathrm{GI}}(G^E, \mu_W)$) and $\rho_{\mathrm{unr}}$ (on full unrestricted $L^2(G^E, \mu_W)$) of the reversible Langevin diffusion generator $-\mathcal{L}_W$ associated with $\mu_W$. Throughout this work, $\rho_{\mathrm{GI}}$ and $\rho_{\mathrm{unr}}$ are strictly labeled **Langevin (dynamical) spectral gaps**, never conflated with the physical transfer-matrix mass gap.

### 1.2 Strict Evidence Boundary Table

| Component | Exact Evidence Classification | Scope & Honest Boundary |
|---|---|---|
| `7` all-quantified algebraic lemmas (`Part A` of `lean/YMStrongEndCertified.lean`) | **`PROVED` (Lean 4.34.1 kernel, `trustLevel = 0`, `0 Classical.choice`, `0 Quot.sound`)** | Cauchy cubic root bound, $2 \times 2$ root-block quadratic-form bound, exact $SU(3)$ 2-step SD elimination, Two-Scale Variance algebraic discriminant identity & positivity (algebraic identity only, not functional-analytic gap transfer), centered oscillation inequality (`axioms = []`), bare DS incidence ceiling ($d \ge 9 \implies \beta_W < 1/2$), FP vs. KP cubic Taylor gap (`6` use only `Init` `propext`, `1` strictly `axioms = []`). |
| `5` exact rational linear-algebra & arithmetic certificates (`Part B` of `lean/YMStrongEndCertified.lean`) | **`COMPUTED` (256-bit Arb / exact DFS) + rational inverse & inequalities checked in Lean 4.34.1 (`axioms = []`)** | Inputs $(c_S, c_D)$ and $SU(2)$ couplings come from 256-bit Arb; Lean checks bit-exact $M G = I$, $G > 0$, $\|M_{\mathrm{int}}^{\mathrm{full}}\|_1 < 1$, $\Gamma_0 < 1$ for `S-P_1 @ 0.6360`, `V_{1,3} @ 0.4682`, `V_2 @ 0.4706`, full-block norm at `0.6800`, and surface/axial/$U(1)$ integer arithmetic (`5/5` strictly `axioms = []`). |
| Analytic reductions: $H_D \le \gamma_W^2 V_{18}$, maximal-torus block-diagonalization, 16-corner convexity, Barta $C_\sharp \le 1/4$, centered $a_{\mathrm{two\text{-}stars}}$, $(L^\infty, L^2, L^2)$ Hölder chain, FP tree-graph bound | **`PROVED` (analytic, derived in §§2.2–2.3, 3.1–3.2, 4.1–4.2)** | Derived explicitly in this manuscript without external unpublished dependencies; Lean checks the algebraic/rational steps listed above rather than formalizing Riemannian geometry or measure theory. |
| §2.4 analytical block-to-global bridges: eq. (7) overlapping-block Glauber–Poisson `(H2)` resolvent cancellation, `SC_Lip` global lift (eq. (8)), and marginal Langevin spectral-gap transfer bounds $\rho_{B,\mathrm{GI}}$, $\rho_{B,\mathrm{unr}}$ | **`CONDITIONAL / STATED` (not proved in this deposit)** | Stated alongside `CITED` [5–7, 10, 18]; relies on prior block-Dobrushin–Shlosman / cluster-expansion and spectral-gap transfer bridges not proved in this deposit. The Lean lemma checks only the algebraic discriminant/contraction identity and exact rational norm bounds, not the functional-analytic block-to-global transfer. |
| `SU(3)` `TM4` simplex (`612` / `1,482` boxes), `S-P_{30}` / `S-P_{50}` @ `0.6800`, `SU(2)` `SE-P_{10}..SE-P_{100}` @ `0.5073`, Bars–Green norms & `FP > KP` | **`COMPUTED` (256-bit FLINT Arb [19] & exact `fmpq_mat` in `scripts/verify_bundle.py`; global `(H2)` / `SC_Lip` / Langevin gap transfer conditional on §2.4)** | Every lower bound rounded strictly DOWN; every upper bound rounded strictly UP. Independent `10/10` planted Python negative controls + `4/4` planted Lean negative controls rejected. |
| Closed-2-surface counts `c(6..14)`, `(2,4,8)` breakdown, periodic $L = 6$ axial-gauge counts `14/16/18` | **`COMPUTED` (Exhaustive 4D DFS / exact torus enumeration)** | Exhaustive 4D DFS (sound bound `len(d1) <= 4*rem` only); `n_P \le 12` replayed live in every default run, `n_P \le 14` (`c(13) = 0, c(14) = 1316`) replayed live with `--full-dfs14`. |
| Foundational frameworks (Wilson, Osterwalder–Seiler, Seiler, Bars–Green, Dobrushin–Shlosman, Bakry–Émery, Kotecký–Preiss, Holley–Stroock, Fernández–Procacci, Otto–Reznikoff, Guth, Fröhlich–Spencer, Shen–Zhu–Zhu, Barta, Lautrup–Nauenberg, Jersák–Neuhaus–Zerwas, Jaffe–Witten, Bauerschmidt–Bodineau, Johansson) | **`CITED` (§7, `19` verified references with DOIs/arXiv IDs)** | Foundational theorems and published comparison benchmarks credited explicitly to their primary sources. |
| Intermediate crossover ($\beta_W > 0.6800$ for $SU(3)$, $\beta_W > 0.5073$ for $SU(2)$) and 4D continuum Yang–Mills mass gap | **`OPEN`** | Strong-coupling bounds do not bridge the crossover window or construct a continuum mass gap. |

### 1.3 Headline Summary Table (Strict Outward Rounding)

| Gauge Group & Result | Certified $\beta_W$ | Primary Metric (Outward-Rounded) | Langevin Spectral Gap (Strictly Down, cond. §2.4) | Comparison vs. Shen–Zhu–Zhu [13] | Evidence |
|---|---:|---|---|---|---|
| **4D `SU(3)` `S-P_1` (`6x6`)** | **`0.6360`** | Pure $\Gamma_0 = \frac{402404385657}{405337068868} \le 0.992765$; `SC_Lip` $G_\eta \le 0.996486$ | Full unr. $L^2$: **$\ge 5.358 \times 10^{-5}$** (`full = 0.362544 < 1`) | **`3.392x`** (`0.1875`) | `COMPUTED` (Arb `TM4`, cond. on §2.4) + Lean `6x6` check |
| **4D `SU(3)` `S-P_{30}` (`122x122`)** | **`0.6800`** | Pure $\Gamma_0 \le 0.985841$; `SC_Lip` $G_\eta \le 0.991550$ | $L^2_{\mathrm{GI}} \ge 2.913 \times 10^{-5}$; **Full unr. $L^2 \ge 3.660 \times 10^{-6}$** | **`> 3.626x`** (`0.1875`) | `COMPUTED` (Arb 256, `1,482` boxes, cond. on §2.4) + Lean full-norm check |
| **4D `SU(3)` `S-P_{50}` (`202x202`)** | **`0.6800`** | Pure **$\Gamma_0 \le 0.980858$**; `SC_Lip` **$G_\eta \le 0.986749$** | $L^2_{\mathrm{GI}} \ge 3.937 \times 10^{-5}$; **Full unr. $L^2 \ge 4.947 \times 10^{-6}$** | **`> 3.626x`** (`0.1875`) | `COMPUTED` (Arb 256, `1,482` boxes, cond. on §2.4) + Lean full-norm check |
| **4D `SU(2)` `V_{1,3}` / `V_2`** | **`0.4682` / `0.4706`** | $\Gamma_0 \le 0.999309$ / $\Gamma_0 \le 0.999866$ (exact rationals) | Full unr. $L^2$: $\ge 8.190 \times 10^{-6}$ / $\ge 1.587 \times 10^{-6}$ | `5.618x` / `5.647x` (`1/12`) | `COMPUTED` (Arb 256, cond. on §2.4) + Lean `6x6`/`8x8` check |
| **4D `SU(2)` `SE-P_{100}` (`502x502`)** | **`0.5073`** (`0.5068` `SC_Lip`) | Pure **$\Gamma_0 \le 0.999860$**; `SC_Lip` **$G_\eta \le 0.999840$** | $L^2_{\mathrm{GI}} \ge 1.451 \times 10^{-5}$; $S_E$-GI $\ge 1.162 \times 10^{-6}$; HS unr. $> 0$ | **`> 6.087x`** (`1/12`) | `COMPUTED` (Arb 256, cond. on §2.4; pooled vs. full scoped) |
| **4D `SU(2)` Bare Multi-Link DS** | `< 1/4, 4/15, 1/3, 4/9` | Sharp ceilings of per-incidence counting bound (all `< 1/2`) | — | — | `PROVED` (analytic + Lean `d >= 9`) |
| **4D Closed-2-Surface `FP > KP`** | `SU(3) 0.4570`, `SU(4) 0.6905`, `SU(2) 0.2343`, `U(1) 0.1618` | Exact `c(13) = 0`, `c(14) = 1316` (`1092 d2 + 224 d3 (2,4,8)`) | — | `SU(3): 2.437x`, `SU(4): 2.071x` | `PROVED` (FP derivation) + `COMPUTED` (DFS/Arb) |
| **4D `U(1)` Consistency Check** | All `9` bounds `<= 0.3798` | Strictly `< 0.45 << \beta_c^{U(1)} \approx 1.01` (`0` violations) | — | Non-discriminating sanity check | `COMPUTED` (Arb 256) + Lean arithmetic check |

---

## 2. Theorem 1 — Four-Dimensional $SU(3)$ Direct-Variance Schur `TM4` Push to $\beta_W = 0.6800$

### 2.1 Period-2 $U_*$-Decimation and Exact `S-P_k` Full-Block Degree Profiles (`PROVED` / `COMPUTED`)

Partition the link set $E(\Lambda_L) = S \sqcup U_*$ by placing a link $e = (x, \mu)$ in $U_*$ whenever $x \bmod 2 \in A_\mu$, where
$$
\begin{aligned}
A_0 &= \{0110, 1110, 0001, 1001\}, & A_1 &= \{1000, 1100, 0011, 0111\}, \\
A_2 &= \{0000, 0010, 1101, 1111\}, & A_3 &= \{0100, 1010, 0101, 1011\}.
\end{aligned}
$$
Direct enumeration on $\Lambda_L$ ($L \ge 6$ even) confirms four exact structural properties:
1. $|U_*| = \frac{1}{4}|E|$ and $|S| = \frac{3}{4}|E|$; every vertex has degree $2$ in $U_*$ and degree $6$ in $S$.
2. Every plaquette $p \in \mathcal{P}(\Lambda_L)$ contains **exactly one** link in $U_*$ and three links in $S$, so conditioned on $V = U_S$, the $U_*$-links are mutually independent with product law $\mu_W(dU_{U_*} \mid V) = \prod_{u \in U_*} \mu_{H_u(V)}(du)$, where $H_u(V) = \sum_{p \ni u} S_p(V)$ is the sum of the six $SU(3)$ staples of $u$ ($\|H_u(V)\|_{\mathrm{op}} \le 6$).
3. Every $S$-link belongs to exactly $6$ $U_*$-stars; $S$ has girth $6$ (no 4-cycles for $L \ge 6$ even), and the symmetry group $\operatorname{Aut}(\Lambda_L, U_*)$ of order `768` acts transitively on all $48$ mod-2 $S$-link classes.
4. Integrating out $U_*$ gives the exact marginal measure on $S$:
   $$
   d\mu_D(V) \;\propto\; \exp\!\Bigl(\sum_{u \in U_*} \Phi_u(V)\Bigr)\prod_{e \in S} dV_e, \qquad \Phi_u(V) := \log \int_{SU(3)} \exp\!\bigl(\gamma_W \operatorname{Re}\operatorname{Tr}(u H_u(V))\bigr)\,du.
   \tag{2}
   $$

For any integer $k \ge 1$ on an even torus $L \ge \max(6, 2k + 4)$, define the straight $S$-tube block $B(S\text{-}P_k)$ centered on the vertex path $V_{\mathrm{int}} = \{(j, 0, 0, 0) : 0 \le j < k\}$ as the set of all $S$-links incident to $V_{\mathrm{int}}$, with interior spine $T(B) := \{e \in B : \partial e \subset V_{\mathrm{int}}\}$ and boundary spoke pool $P_k := B \setminus T(B)$. Because every vertex along $(j, 0, 0, 0)$ has parity $(j \bmod 2, 0, 0, 0) \notin A_0$, all $k - 1$ spine edges lie in $S$, giving exact block sizes $|B(S\text{-}P_k)| = 5k + 1$, $|T(B)| = k - 1$, and $|P_k| = 4k + 2$: specifically `|B| = 6, |P_1| = 6` (`138` external $S$-links) for `S-P_1`, `|B| = 151, |P_{30}| = 122` (`1,936` external links) for `S-P_{30}`, and `|B| = 251, |P_{50}| = 202` (`3,176` external links) for `S-P_{50}`.

Crucially, for the **full unfixed block** $B(S\text{-}P_k)$ (including all interior spine links in $T(B)$, needed for full unrestricted $L^2$ Langevin spectral gaps in §2.4), let $(d_S(e), d_D(e))$ count the same-plaquette and different-plaquette interior $B$-neighbors of each link $e \in B$ across shared $U_*$-stars. Exact enumeration yields the complete degree profiles:
- **`S-P_1` (`|B| = 6`, `|P_1| = 6`):** all `6` links have $(d_S, d_D) = (4, 10)$, so $\|M_{\mathrm{int}}^{\mathrm{full}}\|_1 = 4 c_S + 10 c_D$.
- **`S-P_{30}` (`|B| = 151`, `|P_{30}| = 122`):** `{(4, 12): 2, (4, 18): 4, (4, 25): 4, (4, 26): 52, (5, 12): 4, (6, 14): 56, (8, 22): 2, (8, 24): 27}`.
- **`S-P_{50}` (`|B| = 251`, `|P_{50}| = 202`):** `{(4, 12): 2, (4, 18): 4, (4, 25): 4, (4, 26): 92, (5, 12): 4, (6, 14): 96, (8, 22): 2, (8, 24): 47}`.

Therefore, on `S-P_{30}` and `S-P_{50}` whenever $c_S > c_D$, the **exact maximum full-block row norm** is attained at the interior spine links with $(d_S, d_D) = (8, 24)$:
$$
\bigl\|M_{\mathrm{int}}^{\mathrm{full}}\bigr\|_1 \;=\; \max_{(d_S, d_D)}\bigl(d_S c_S + d_D c_D\bigr) \;=\; 8 c_S + 24 c_D \;<\; 8 c_S + 26 c_D,
\tag{3}
$$
where $8 c_S + 26 c_D$ is the strictly looser coordinatewise upper envelope formed from $\max d_S = 8$ (spine links) and $\max d_D = 26$ (interior transverse spokes with $(4, 26)$). At $\beta_W = 0.6800$ with exact Arb rational ceilings $c_S = 186827/2500000 = 747308/10^7$ and $c_D = 69009/5000000 = 138018/10^7$, Lean 4.34.1 (`su3_SP50_06800_full_block_norm_and_curvature_cert`) verifies both the exact norm **`8 c_S + 24 c_D = 9290896 / 10^7 = 0.9290896 < 1`** and the looser envelope **`8 c_S + 26 c_D = 9566932 / 10^7 = 0.9566932 < 1`**.

### 2.2 Exact 18D Direct-Variance Covariance Bound and Maximal-Torus Block-Diagonalization (`PROVED`)

**Lemma 2.1 (Exact Direct-Variance Hessian Bounds $H_D$ and $H_S$, `PROVED`).**
Fix a $U_*$-link $u$ with staple sum $H = \sum_{p \ni u} S_p(V)$ ($\|H\|_{\mathrm{op}} \le 6$) and single-link measure $d\mu_H(U) \propto \exp(\gamma_W \operatorname{Re}\operatorname{Tr}(U H))\,dU$ on $SU(3)$ with metric $\langle X, Y\rangle_F = -\operatorname{Tr}(XY)$. Define the 18-dimensional covariance spectral norm
$$
V_{18}(H) \;:=\; \sup_{\|Z\|_F = 1} \operatorname{Var}_{\mu_H}\!\bigl(\operatorname{Re}\operatorname{Tr}(U Z)\bigr) \qquad \Bigl(V_{18}(0) = \frac{1}{6}\Bigr).
$$
Then for any two distinct $S$-links $V_\ell, V_m$ touching $u$ and any unit tangent vectors $X, Y \in \mathfrak{su}(3)$ ($\|X\|_F = \|Y\|_F = 1$):
1. **(Different plaquettes $p \neq q$):** Since $V_\ell \in p$ and $V_m \in q$ enter $\operatorname{Re}\operatorname{Tr}(u H)$ additively, the direct second derivative vanishes and
   $$
   \partial_{V_\ell, X}\partial_{V_m, Y}\Phi_u(V) \;=\; \operatorname{Cov}_{\mu_H}\!\bigl(\gamma_W \operatorname{Re}\operatorname{Tr}(u Z_1),\; \gamma_W \operatorname{Re}\operatorname{Tr}(u Z_2)\bigr),
   $$
   where $Z_1 = A_p X B_p$ and $Z_2 = A_q Y B_q$ ($A_p, B_p, A_q, B_q \in SU(3)$) satisfy $\|Z_1\|_F = \|X\|_F = 1$ and $\|Z_2\|_F = \|Y\|_F = 1$. By Cauchy–Schwarz,
   $$
   \bigl|\partial_{V_\ell, X}\partial_{V_m, Y}\Phi_u(V)\bigr| \;\le\; \gamma_W^2 \sqrt{\operatorname{Var}_{\mu_H}(\operatorname{Re}\operatorname{Tr}(u Z_1))}\sqrt{\operatorname{Var}_{\mu_H}(\operatorname{Re}\operatorname{Tr}(u Z_2))} \;\le\; \gamma_W^2 \sup_{\|H\|_{\mathrm{op}} \le 6} V_{18}(H) \;=:\; H_D.
   \tag{4}
   $$
2. **(Same plaquette $p = q$):** Adding the direct mixed derivative $\gamma_W \operatorname{Re}\operatorname{Tr}(\mathbb{E}_{\mu_H}[u] A X B Y C)$ and applying von Neumann's trace inequality $|\operatorname{Tr}(M A X B Y C)| \le \|M\|_{\mathrm{op}}\|X\|_F\|Y\|_F = \|M\|_{\mathrm{op}}$ gives
   $$
   \bigl|\partial_{V_\ell, X}\partial_{V_m, Y}\Phi_u(V)\bigr| \;\le\; \sup_{\|H\|_{\mathrm{op}} \le 6}\Bigl(\gamma_W \bigl\|\mathbb{E}_{\mu_H}[u]\bigr\|_{\mathrm{op}} + \gamma_W^2 V_{18}(H)\Bigr) \;=:\; H_S.
   \tag{5}
   $$
3. **(Self-Hessian and Bakry–Émery Influence Coefficients):** Summing over the $6$ $U_*$-stars touching $V_\ell$ yields single-link Bakry–Émery curvature $K_\ell := \frac{3}{2} - 6 H_S$ on $(SU(3), \langle\cdot,\cdot\rangle_F)$. Whenever $K_\ell > 0$, Bakry–Émery Poincaré [6] (`CITED`) gives the Dobrushin influence upper bounds $c_S := H_S / K_\ell$ and $c_D := H_D / K_\ell$, completely eliminating the $1/K_u = (\frac{3}{2} - 2\beta_W)^{-1}$ pole from $H_D$. $\square$

**Lemma 2.2 (Singular-Value Reduction and Maximal-Torus Block-Diagonalization, `PROVED`).**
By left-right bi-invariance of Haar measure on $SU(3)$, any $H \in \mathbb{C}^{3 \times 3}$ with $\|H\|_{\mathrm{op}} \le 6$ admits a singular-value decomposition $H = V \operatorname{diag}(x_1, x_2, x_3) e^{i\phi} W^\dagger$ with $V, W \in SU(3)$, $6\gamma_W \ge \gamma_W x_1 \ge \gamma_W x_2 \ge \gamma_W x_3 \ge 0$, and (using the $\mathbb{Z}_3$ center $e^{2\pi i/3} I_3 \in SU(3)$ and complex conjugation $U \mapsto \bar{U}$) $\phi \in [0, \pi/3]$. Writing $M = \gamma_W H_{\mathrm{diag}} = \operatorname{diag}(m_1, m_2, m_3)$ with $m_k = \tilde{x}_k e^{i\phi}$ ($\tilde{x}_k := \gamma_W x_k \in [0, 6\gamma_W]$), the diagonal density $d\mu_M(U) \propto \exp(\operatorname{Re}\operatorname{Tr}(U M))\,dU$ is strictly invariant under **maximal-torus conjugation** $U \mapsto D U D^{-1}$ for every $D = \operatorname{diag}(e^{i\theta_1}, e^{i\theta_2}, e^{i\theta_3}) \in T \subset SU(3)$ ($\theta_1 + \theta_2 + \theta_3 = 0$). Under conjugation, $U_{ab} \mapsto e^{i(\theta_a - \theta_b)} U_{ab}$ carries weight $\alpha_{ab} = e_a - e_b$:
- Diagonal entries $U_{kk}$ carry zero weight (`0`), while off-diagonal entries $U_{ij}$ ($i \neq j$) carry nonzero root weights $\alpha_{ij}$; the only nonzero-root pairs summing to zero are opposite roots $\{U_{ij}, U_{ji}\}$ ($i < j$).
- Consequently, all covariances between distinct weight pairs vanish identically, and the $18 \times 18$ real covariance matrix of $(\operatorname{Re} U_{ab}, \operatorname{Im} U_{ab})$ block-diagonalizes identically into:
  1. One $6 \times 6$ diagonal block $C_6$ on $(\operatorname{Re} U_{kk}, \operatorname{Im} U_{kk})_{k=1}^3$; and
  2. Three $4 \times 4$ off-diagonal root blocks $C_{ij}$ ($0 \le i < j \le 2$) on $(\operatorname{Re} U_{ij}, \operatorname{Im} U_{ij}, \operatorname{Re} U_{ji}, \operatorname{Im} U_{ji})$, each governed by $p_{ij} := \mathbb{E}[|U_{ij}|^2] = \mathbb{E}[|U_{ji}|^2] > 0$ and $q_{ij} := \mathbb{E}[U_{ij} U_{ji}] \in \mathbb{C}$, so that in real coordinates every $C_{ij}$ splits into two identical $2 \times 2$ quadratic forms whose largest eigenvalue equals $\frac{1}{2}(p_{ij} + |q_{ij}|)$ (with the algebraic quadratic-form upper bound $p(a^2+b^2) + 2abq \le (p+q)(a^2+b^2)$ for all $a, b, p, q \in \mathbb{Z}$, $q \ge 0$ formally proved in Lean 4.34.1 `su3_root_block_quadratic_form_bound`). $\square$

*(Remark on 2-step Schwinger–Dyson invertibility at $N = 3$.)* Independently of the Schur series, applying the $SU(3)$ Laplace–Beltrami operator $\Delta_{SU(3)}$ to the basis $(X_1, X_2, X_3) = (u H u, \operatorname{Tr}(u H) u, \operatorname{Tr}(H^\dagger u^\dagger) u)$ gives the closed system $\Delta X_1 = -\frac{14}{3} X_1 - 2 X_2$, $\Delta X_2 = -2 X_1 - \frac{14}{3} X_2$, $\Delta X_3 = -6 X_3 + 2 H^\dagger$ with strictly positive Casimir eigenvalues $(20/3, 8/3, 6)$ and all-quantified exact elimination $80 x_1 = 21 r_1 - 9 r_2$, $80 x_2 = 21 r_2 - 9 r_1$ (proved in Lean 4.34.1 `su3_2step_sd_exact_elimination`).

### 2.3 Exact Schur-Character Series, Degree-1 Taylor Model `TM4`, and 16-Corner SPD Certification (`PROVED` / `COMPUTED`)

Define the elementary symmetric polynomials in $u_k := \tilde{x}_k^2 / 4$ ($k = 1, 2, 3$):
$$
e_1 = u_1 + u_2 + u_3, \qquad e_2 = u_1 u_2 + u_1 u_3 + u_2 u_3, \qquad e_3 = u_1 u_2 u_3, \qquad w = \frac{\tilde{x}_1 \tilde{x}_2 \tilde{x}_3 e^{3i\phi}}{8}.
$$
Expanding $\exp(\operatorname{Re}\operatorname{Tr}(U M))$ over irreducible $SU(3)$ characters via the Bars–Green Toeplitz determinant [4] (`CITED`) expresses the exact partition function on the entire 4D orbit space as a convergent power series in $(e_1, e_2, e_3, w, \bar{w})$:
$$
Z(M) \;=\; F_0(e_1, e_2, e_3) \;+\; \sum_{q=1}^{\infty} (w^q + \bar{w}^q)\, F_q(e_1, e_2, e_3), \qquad F_q(e) = \sum_{l_1 > l_2 > l_3 \ge 0} \frac{2\,\Delta(l_1, l_2, l_3)}{\prod_{j=1}^3 l_j!\,(l_j + q)!}\, s_{(l_1 - 2, l_2 - 1, l_3)}(u_1, u_2, u_3),
\tag{6}
$$
where $\Delta(l_1, l_2, l_3) = (l_1 - l_2)(l_1 - l_3)(l_2 - l_3)$ and each Schur polynomial $s_{(a, b, c)}(u)$ is an exact polynomial with rational coefficients in $(e_1, e_2, e_3)$ via the Jacobi–Trudi identity. Truncating at $L_{\max} = 11$ and $Q_{\max} = 6$ produces `220` precompiled monomials $e_1^{i_1} e_2^{i_2} e_3^{i_3}$ whose values and mixed $e$-derivatives through order `2` determine $\mathbb{E}[U_{kk}]$, all entries of $C_6$, and all $(p_{ij}, q_{ij})$ algebraically via $\partial_{m_k} Z$, $\partial_{m_k}\partial_{m_l} Z$, and $\partial_{m_k}\partial_{\bar{m}_l} Z$.

**Rigorous Cauchy polydisc tail bound (`PROVED` + `COMPUTED`):** Choosing polydisc radii $r_e = r_w = 1/8$ around the domain $|e_1| \le 3 U_{\max}$, $|e_2| \le 3 U_{\max}^2$, $|e_3| \le U_{\max}^3$, $|w| \le \tilde{x}_{\max}^3/8$ ($U_{\max} = \tilde{x}_{\max}^2/4$) and any $\rho > 0$ satisfying $R_1/\rho + R_2/\rho^2 + R_3/\rho^3 < 1$ (where $R_1 = 3U_{\max} + r_e$, $R_2 = 3U_{\max}^2 + r_e$, $R_3 = U_{\max}^3 + r_e$), Lemma `su3_cauchy_cubic_root_bound_general` (`PROVED` in Lean 4.34.1) guarantees that every complex root $u$ of $t^3 - e_1 t^2 + e_2 t - e_3 = 0$ on the polydisc obeys $|u| < \rho$. Bounding the omitted $l_1 > L_{\max}$ and $q > Q_{\max}$ sums by convergent geometric tails yields explicit rigorous error bounds `err_Z`, `err_Ze`, `err_Zee`, `err_Zw`, `err_Zww`, `err_Zwe` ($\le 2 \times 10^{-7}$ at $\beta_W = 0.6800$) via Cauchy's integral estimates.

**Degree-1 Taylor Model `TM4` and 16-Corner Convexity (`PROVED` + `COMPUTED` [19]):** On every axis-aligned box $B \subset \{0 \le \tilde{x}_3 \le \tilde{x}_2 \le \tilde{x}_1 \le 6\gamma_W\} \times [0, \pi/3]$, we represent every intermediate scalar function over normalized coordinates $t \in [-1, 1]^4$ as a degree-1 Taylor model $f(t) \in v + \sum_{j=0}^3 g_j t_j + [-r, r]$ with midpoint-collapsed 128-bit Arb [19] coefficients and rigorous outward-rounded remainder $r \ge 0$ (propagated through addition, scaling, multiplication, squaring, reciprocal on strictly positive intervals, $\cos$, and $\sin$). On any box $B$:
- The affine symmetric matrix part $C_6^{\mathrm{lin}}(t) = C_6^{(0)} + \sum_{j=0}^3 t_j C_6^{(j)}$ has convex maximum eigenvalue $t \mapsto \lambda_{\max}(C_6^{\mathrm{lin}}(t))$, so its global maximum over $[-1, 1]^4$ is attained at one of the `16` corners $s \in \{-1, +1\}^4$. At each corner $s$, `arb_cholesky_spd` certifies $\mu_s I_6 - C_6^{\mathrm{lin}}(s) \succ 0$ via exact Arb Cholesky factorization; adding the symmetric perturbation norm $\mathrm{rem}_{C_6} := \min(\max_a \sum_b r_{ab},\; (\sum_{a,b} r_{ab}^2)^{1/2})$ bounds $\lambda_{\max}(C_6(t)) \le \max_{s} \mu_s + \mathrm{rem}_{C_6}$ globally on $B$.
- Likewise, the moduli $|\mathbb{E}[U_{kk}]^{\mathrm{lin}}(t)|$ and $\frac{1}{2}(p_{ij}^{\mathrm{lin}}(t) + |q_{ij}^{\mathrm{lin}}(t)|)$ are convex functions of $t \in [-1, 1]^4$, so their global maxima on $B$ are attained at the `16` corners plus the corresponding remainder radii.
- Adaptive priority-queue bisection across the 4D simplex yields certified uniform upper bounds $(H_S, V_{18}, H_D)$ and lower bound $K_\ell = \frac{3}{2} - 6 H_S > 0$ using `612` boxes at $\beta_W = 0.6360$ and `1,482` boxes at $\beta_W = 0.6800$.

### 2.4 Overlapping-Block `(H2)`, Unbounded-Polymer `SC_Lip`, and Full Unrestricted $L^2$ Langevin Spectral Gap (`CONDITIONAL / STATED` Analytical Bridges, `CITED` [5–7, 10, 18], & Lean Algebraic Identity)

1. **Overlapping-Block Glauber–Poisson `(H2)` (`CONDITIONAL / STATED` — not proved in this deposit; relies on prior block-Dobrushin–Shlosman / cluster-expansion bridge alongside `CITED` [5, 7]):** Given any regular $m$-fold overlapping cover $\{B_\alpha\}$ of $S$ formed by the `768`-element symmetry orbit of $S\text{-}P_k$, let $M = I - c_S M_S - c_D M_D$ on the boundary pool $P_k$ satisfy $M^{-1} = G \ge 0$ (M-matrix condition). Optimizing over the single fixed gauge spoke $a \in P_k$ for each external link $e_{\mathrm{ext}} \notin B$ defines the per-block contraction quantity (`COMPUTED` in 256-bit Arb / exact `fmpq_mat` and Lean rational checks)
   $$
   \Gamma_0(S\text{-}P_k) \;=\; \frac{1}{|B|} \sum_{e_{\mathrm{ext}} \notin B} \min_{a \in P_k} \Bigl(\sum_{i \in P_k} s_i r_i(e_{\mathrm{ext}}) - \frac{s_a}{G_{aa}} \sum_{j \in P_k} G_{aj} r_j(e_{\mathrm{ext}})\Bigr), \qquad s_i := \sum_{j \in P_k} G_{ji}.
   \tag{7}
   $$
   **Explicit scope boundary (`CONDITIONAL / STATED`):** The analytical bridge taking $\Gamma_0(S\text{-}P_k) < 1$ in eq. (7) to global `(H2)` correlation decay — namely, that continuity in the time-weight $\eta > 0$ gives $\Gamma_\eta < 1$ and that the Poisson–Dirichlet resolvent cancels the cover multiplicity $m$ and volume $|S|$ identically — is **stated here as a conditional analytical bridge and is not proved in this deposit** (it relies on the prior block-Dobrushin–Shlosman / cluster-expansion bridge alongside `CITED` [5, 7]). Under that stated bridge, projecting arbitrary bounded Borel gauge-invariant Wilson observables $f, g$ (permitted to depend on $U_*$) via $\tilde{f}(V) = \mathbb{E}_{\mu_W}[f \mid V]$, $\tilde{g}(V) = \mathbb{E}_{\mu_W}[g \mid V]$ gives $\operatorname{Cov}_{\mu_W}(f, g) = \operatorname{Cov}_{\mu_D}(\tilde{f}, \tilde{g})$ for $q \ge 3$ (by conditional independence on $U_*$), yielding full fine-lattice `(H2)` with polynomial prefactor $(1 + \rho)^4$ and physical transfer-matrix mass gap $\ge \eta > 0$ via `CITED` [2, 3].
2. **Unbounded-Polymer `SC_Lip(1/1000, 1/1000, \log 4)` Lift (`COMPUTED` contraction in eq. (8), `CONDITIONAL / STATED` global `(H2)` lift built on `CITED` [7] and eq. (7)):** Consider perturbed weights $w(V, U) \propto \exp(\gamma_W \sum_p \operatorname{Re}\operatorname{Tr}(U_p) + \sum_X \Phi_X(V, U))$ where connected gauge-invariant polymers satisfy $|\Phi_X| \le a_X$, $\operatorname{Lip}_e(\Phi_X) \le l_X$, $\sum_{X \ni x} e^{\kappa |X|} a_X \le \varepsilon$, $\sum_{X \ni x} e^{\kappa |X|} l_X \le L_{\mathrm{Lip}}$ ($\varepsilon = L_{\mathrm{Lip}} = 10^{-3}$, $\kappa = \log 4$). By forest-constancy on bipartite $\Lambda_L$ and girth-6 $S$, active pure-$S$ polymers have $|X| \ge 6$ and $U_*$-touching polymers have $|X| \ge 4$. Solving the $U_*$-branching inequality $e^{a_*} \varepsilon e^{-4\alpha_\mu}/(1 + B_\mu) \le \log(1 + B_\mu)$ ($\alpha_\mu = \kappa - \mu - B_\mu - \log(1 + B_\mu) > 0$, $a_* = \varepsilon e^{-4\kappa}$) yields absolute Kotecký–Preiss [7] cluster convergence of $\log Z_{\mathrm{cond}}(V)$ with single-link tilt amplitude $a_{\mathrm{poly}} = \varepsilon e^{-6\kappa} + 6 B_0 + (1 + B_0)\log(1 + B_0)$, direct/indirect sensitivity bounds $L_{\mathrm{eff,int}}, L_{\mathrm{eff,out}}(\eta)$ ($\gamma_{\mathrm{ind}} = \gamma_W / \sqrt{K_u}$, slack $\sigma = 1/4$, $\eta = 10^{-5}$), rescaled couplings $(c_S^{\mathrm{SC}}, c_D^{\mathrm{SC}}) = e^{2 a_{\mathrm{poly}}}(c_S, c_D)$, and the Neumann contraction bound (`COMPUTED` in 256-bit Arb)
   $$
   G_\eta \;=\; \frac{e^{(k+3)\eta}\,\Gamma_{\mathrm{pure}}(S\text{-}P_k; c_S^{\mathrm{SC}}, c_D^{\mathrm{SC}}) + e^{(k+1)\eta}\,\lambda_{\mathrm{poly}} L_{\mathrm{eff,out}} s_{\max}}{1 - \lambda_{\mathrm{poly}} L_{\mathrm{eff,int}} s_{\max}} \;<\; 1, \qquad \lambda_{\mathrm{poly}} := \frac{e^{a_{\mathrm{poly}}}}{\sqrt{K_\ell}}.
   \tag{8}
   $$
   Conditional on the eq. (7) overlapping-block bridge, combining (8) with the Law of Total Covariance and bounded-Borel smoothing approximation ($F_n, G_n \in C^\infty \to F, G$ in $L^2$) extends uniform fine-lattice `(H2)` to all bounded Borel gauge-invariant observables.
3. **Two-Scale Variance Global Langevin Spectral Gap (`CITED` [6, 10, 18] + `PROVED` Lean algebraic discriminant identity + `CONDITIONAL / STATED` marginal-gap transfer bounds for $\rho_B$):** Split $E = U_* \sqcup S$. Given $V \in SU(3)^S$, the conditional product measure $\mu_W(\cdot \mid V)$ has Bakry–Émery curvature $\rho_A = K_u = \frac{3}{2} - 2\beta_W > 0$ for all $\beta_W < 3/4$. Each $U_*$-link shares plaquettes with $18$ $S$-links and each $S$-link with $6$ $U_*$-links, giving exact Schur cross-Hessian norm $\Lambda_{AB} = \gamma_W \sqrt{18 \cdot 6} = 6\sqrt{3}\gamma_W = 2\sqrt{3}\beta_W$. By the Law of Total Variance and Young's inequality (`CITED` [10, 18]), for any marginal spectral gap $\rho_B > 0$ on $S$, the global Langevin generator on $G^E$ has spectral gap
   $$
   \rho_{\mathrm{global}} \;\ge\; \frac{2\,\rho_A\,\rho_B}{A + \rho_B + \sqrt{(A - \rho_B)^2 + 4\rho_A\rho_B g^2}} \;>\; 0, \qquad g := \frac{\Lambda_{AB}}{\rho_A}, \quad A := \rho_A(1 + g^2),
   \tag{9}
   $$
   whose exact algebraic discriminant identity $(A - \rho_B)^2 + 4\rho_A\rho_B g^2 = (A + \rho_B)^2 - 4\rho_A\rho_B \ge 0$ and algebraic positivity are proved in Lean 4.34.1 (`two_scale_variance_discriminant_identity`; note that this Lean lemma checks only the algebraic discriminant/contraction identity, not the functional-analytic block-to-global spectral-gap transfer). For the marginal gap $\rho_B$, both transfer bounds below are **`CONDITIONAL / STATED` (not proved in this deposit; the Lean lemma checks only the algebraic discriminant/contraction identity and exact rational norm bounds, not the functional-analytic block-to-global spectral-gap transfer)**:
   - **`CONDITIONAL / STATED` ($L^2_{\mathrm{GI}}$ marginal gap):** On gauge-invariant observables $L^2_{\mathrm{GI}}(SU(3)^E, \mu_W)$, interior vertex gauge-fixing reduces each block $B_\alpha$ to its boundary pool $P_\alpha$, giving the stated marginal-gap transfer inequality $\rho_{B,\mathrm{GI}} \ge (1 - \Gamma_0) K_\ell / s_{\max}$ (not proved in this deposit).
   - **`CONDITIONAL / STATED` (full unrestricted $L^2$ marginal gap):** On **full unrestricted $L^2(SU(3)^E, \mu_W)$**, no gauge fixing is permitted on the interior spine $T(B_\alpha)$; because even the unfixed full-block matrix satisfies $\|M_{\mathrm{int}}^{\mathrm{full}}\|_1 < 1$ on `S-P_1` (`0.362544`), `S-P_{30}` (`0.929090`), and `S-P_{50}` (`0.929090`), the stated direct Dobrushin–Poincaré full-block marginal-gap transfer inequality yields $\rho_{B,\mathrm{unr}} \ge (1 - \Gamma_0) K_\ell (1 - \|M_{\mathrm{int}}^{\mathrm{full}}\|_1) > 0$ (not proved in this deposit) with **zero Holley–Stroock exponential loss**.

### 2.5 Certified 4D $SU(3)$ Results Table (`COMPUTED`, Conditional on §2.4 Analytical Bridges, + Lean 4.34.1 Checks)

| $\beta_W$ | `TM4` Boxes | $H_S$ (ub) / $V_{18}$ (ub) / $K_\ell$ (lb) | Block | Pure `(H2)` $\Gamma_0$ (ub) | `SC_Lip` $G_\eta$ (ub) | `pool` / `full` $\|M_{\mathrm{int}}\|_1$ (ub) | $L^2_{\mathrm{GI}}$ Langevin Gap (lb) | **Full Unrestricted $L^2$ Langevin Gap (lb)** | Verification Layer |
|---:|---:|---|---|---:|---:|---:|---:|---:|---|
| **`0.6360`** | `612` | `0.067213` / `0.286488` / `1.096724` | **`S-P_1`** (`6x6`) | **`402404385657 / 405337068868`** (`0.992765`) | **`0.996486`** | `0.362544` / `0.362544` | **`5.358e-5`** | **`5.358e-5`** | `COMPUTED` (Arb `TM4`, cond. on §2.4) + Lean `6x6` check (`axioms=[]`) |
| **`0.6800`** | `1,482` | `0.077394` / `0.278207` / `1.035636` | **`S-P_{30}`** (`122x122`) | **`0.985841`** | **`0.991550`** | `0.436942` / **`0.929090`** | **`2.913e-5`** | **`3.660e-6`** | `COMPUTED` (Arb 256, cond. on §2.4) + Lean full-norm check (`axioms=[]`) |
| **`0.6800`** | `1,482` | `0.077394` / `0.278207` / `1.035636` | **`S-P_{50}`** (`202x202`) | **`0.980858`** | **`0.986749`** | `0.436942` / **`0.929090`** | **`3.937e-5`** | **`4.947e-6`** | `COMPUTED` (Arb 256, cond. on §2.4) + Lean full-norm check (`axioms=[]`) |

*(All lower bounds above are rounded strictly DOWN and all upper bounds strictly UP from exact 256-bit Arb enclosures; e.g., at `S-P_{50} @ 0.6800`, exact Arb lower bounds are $3.93789 \times 10^{-5}$ and $4.94784 \times 10^{-6}$, and exact full-block norm is $8(747308/10^7) + 24(138018/10^7) = 9290896/10^7 = 0.9290896$. At $\beta_W = 0.6450$ on `S-P_1` and $\beta_W = 0.6950$ on `S-P_{30}`, the verifier rejects contraction as planted negative controls `#1` and `#3`.)*

---

## 3. Theorem 2 — Four-Dimensional $SU(2)$ Tightened Parity-Code Decimation to $\beta_W = 0.5073$ & Bare Multi-Link Incidence Ceilings

### 3.1 Sharp Ceilings of Bare Multi-Link Dobrushin–Shlosman Incidence-Counting Bounds (`PROVED`)

Before decimation, consider any finite link block $B \subset E(\mathbb{Z}^4)$ with **zero interior gauge-fixing vertices**. In the per-incidence Dobrushin–Shlosman counting framework for $SU(2)$ (where each external-to-interior plaquette incidence contributes single-link influence $\beta_W / 4$), summing over all external incidences per block link yields the exact incidence-counting contraction condition $d_{\mathrm{ext}}(B)\,(\beta_W / 4) < 1$, where $d_{\mathrm{ext}}(B)$ is the average number of external-link incidences per link of $B$:
- **Single link (`|B| = 1`):** $d_{\mathrm{ext}} = 18 \implies \beta_W < 4/18 = \mathbf{2/9} \approx 0.2222$.
- **2-link corner or parallel pair (`|B| = 2`):** $d_{\mathrm{ext}} = 16 \implies \beta_W < 4/16 = \mathbf{1/4 = 0.2500}$.
- **4-link single plaquette (`|B| = 4`):** $d_{\mathrm{ext}} = 15 \implies \beta_W < 4/15 \approx \mathbf{0.2667}$.
- **12-link bare 3D cube (`|B| = 12`):** $d_{\mathrm{ext}} = 12 \implies \beta_W < 4/12 = \mathbf{1/3} \approx 0.3333$.
- **32-link bare 4D hypercube (`|B| = 32`):** $d_{\mathrm{ext}} = 9 \implies \beta_W < 4/9 \approx \mathbf{0.4444 < 1/2}$.

*Scope clarification (`PROVED`, Lean 4.34.1 `su2_bare_ds_incidence_ceiling_lt_half`):* These bounds are sharp ceilings of the **per-incidence Dobrushin–Shlosman counting bound** (not ceilings over every conceivable joint coupling). Whenever $d_{\mathrm{ext}} \ge 9$, the all-quantified Lean theorem proves $\beta_W < 1/2$, confirming that interior vertex gauge-fixing / star decimation is structurally necessary to cross $\beta_W = 1/2$ in the linear Dobrushin framework.

### 3.2 Self-Contained Barta–Poincaré Sharp Quarter ($b \ge 5/2$) and Parity-Code Decimation (`PROVED`)

**Proposition 3.1 (Sharp-Quarter Bound $C_\sharp(b) \le 1/4$ for All $b \ge 5/2$, `PROVED`).**
Let $d\mu_b(U) \propto e^{b\cos\theta}\,d\mathrm{Haar}_{S^3}(U)$ on $S^3 \cong SU(2)$ ($\cos\theta = \frac{1}{2}\operatorname{Tr}(U)$), $A(b) = I_2(b)/I_1(b)$, and $C_\sharp(b) := \sup_{\|f\|_{\mathrm{Lip}}\le 1, |w|=1}|\operatorname{Cov}_{\mu_b}(f, \langle U, w\rangle)|$. With radial generator $-L_b^{(\ell)} g = -g'' - (2\cot\theta - b\sin\theta)g' + \frac{\ell(\ell+1)}{\sin^2\theta} g$ on $(0, \pi)$ and $c = \cos\theta \in [-1, 1]$:
1. *(Transverse modes $\ell \ge 1$):* Applying Barta's inequality [14] (`CITED`) to $u(\theta) = \sin\theta \exp(-\frac{b}{5}\cos\theta + \frac{1}{20}\cos^2\theta) > 0$ gives
   $$
   \frac{-L_b^{(1)} u}{u} \;=\; \frac{7}{2} + \frac{16b^2 - 6bc - c^2 - 60}{100}(1 - c^2) \;\ge\; \frac{7}{2} \qquad (\forall b \ge 5/2),
   $$
   since $16b^2 - 6bc - c^2 - 60 \ge 16(b - \frac{5}{2})^2 + 74(b - \frac{5}{2}) + 24 \ge 24 > 0$.
2. *(Radial modes $\ell = 0$):* Differentiating any nonconstant radial eigenfunction $g$ gives $h = g'$ satisfying $(-L_b^{(1)} + b\cos\theta) h = \lambda h$; testing with $v_0(\theta) = \sin\theta \exp(-\frac{2b}{5}\cos\theta + \frac{1}{20}\cos^2\theta) > 0$ gives $(-L_b^{(1)} + b\cos\theta)v_0 / v_0 = \frac{7}{2} + \frac{24b^2 - 2bc - c^2 - 60}{100}(1 - c^2) \ge \frac{7}{2}$ for all $b \ge 5/2$. Hence $\lambda_1(\mu_b) \ge 7/2$ for all $b \ge 5/2$ (and with exponent $0$, $\lambda_1(\mu_b) \ge 3$ for all $b \ge 0$).
3. *(Variance bound):* Writing $t = b^2/4 \ge 25/16$ and $A(b)/b = S_2(t)/(4 S_1(t))$ with $S_1(t) = \sum_{k \ge 0} \frac{t^k}{k!(k+1)!}$, $S_2(t) = 2\sum_{k \ge 0} \frac{t^k}{k!(k+2)!}$, termwise Wronskian negativity gives $\operatorname{Var}_{\mu_b}(\cos\theta) = A'(b) < A(b)/b$, and
   $$
   7 S_1(t) - 8 S_2(t) \;=\; \Bigl(-1 + \frac{5}{6}t\Bigr) + \sum_{k \ge 2} \Bigl(7 - \frac{16}{k+2}\Bigr)\frac{t^k}{k!(k+1)!} \;\ge\; \frac{29}{96} \;>\; 0 \quad \Longrightarrow \quad \frac{A(b)}{b} < \frac{7}{32}.
   $$
   Therefore $C_\sharp(b) \le \sqrt{\operatorname{Var}_{\mu_b}(\cos\theta)/\lambda_1(\mu_b)} < \sqrt{(7/32)/(7/2)} = 1/4$ for all $b \ge 5/2$ (and for $b \in [0, 5/2]$, $\operatorname{Var}_{\mu_b} \le 1/4$ and direct radial evaluation certify $C_\sharp(b) \le 1/4$ uniformly). $\square$

**Parity-Code Decimation $E = U_E \sqcup S_E$ and Four Tightening Refinements (`PROVED` / `COMPUTED`):**
Let $V_{\mathrm{code}} = \{x \in \Lambda_L : x \equiv (0,0,0,0) \text{ or } (1,1,1,1) \bmod 2\}$ be the Hamming-distance-4 parity code, $U_E$ the disjoint union of 8-stars centered at $V_{\mathrm{code}}$ ($|U_E| = \frac{1}{4}|E|$), and $S_E = E \setminus U_E$ ($|S_E| = \frac{3}{4}|E|$). Every plaquette is either Type-A (`2` links in $U_E$, `2` in $S_E$, contributing `24` edges of $K_{2,2,2,2}$ per $v \in V_{\mathrm{code}}$) or Type-B (`4` links in $S_E$). Integrating out every disjoint 8-star $B_v \subset U_E$ leaves an effective Hamiltonian on $S_E$ with `4` surviving Wilson plaquettes and `2` decimated 7-spin $K_{2,2,2,2}$ stars per $S_E$-link (transitive across all `48` mod-2 classes under the `768`-element symmetry group). On $S_E$, we implement four certified tightenings (verified bit-for-bit in 256-bit Arb):
1. **Centered One-Sided Two-Star Amplitude (`PROVED`, Lean 4.34.1 `su2_centered_oscillation_strictly_tighter`, `axioms = []`):** Shifting the two-star potential $\Psi$ by the constant midpoint $C_0 = \frac{1}{2}(g_{\mathrm{hi}} + g_{\mathrm{lo}})$ leaves the tilted conditional measures invariant, preserves Holley–Stroock [8] oscillation, and enters the Gronwall tilted-quarter bound $\theta_G(a) = \frac{e^a}{4} + \frac{e^a(e^a - 1)}{\sqrt{12}}$ solely through $\sup|\Psi - C_0| = \frac{1}{2}(g_{\mathrm{hi}} - g_{\mathrm{lo}})$. With $g_{\mathrm{hi}} = \log(1 + R_2/(1 - q))$ and $g_{\mathrm{lo}} = \min(\log(1 - q - R_2) + q,\; \log(1 + q - R_2) - q)$, the two-star oscillation $a_{\mathrm{two\text{-}stars}} = g_{\mathrm{hi}} - g_{\mathrm{lo}}$ strictly improves the uncentered $2(-g_{\mathrm{lo}})$ bound whenever $0 < g_{\mathrm{hi}} < -g_{\mathrm{lo}}$ (`-32.6%` at $\beta_W = 0.5052$, and $a_{\mathrm{two\text{-}stars}} \le 0.004446$ at $\beta_W = 0.5073$).
2. **Exact 1D LP Box Majorant for $u_{2,\mathrm{avg}}^{\mathrm{deg}6}$:** Replaces the coarse linear bound $(\beta_W^2/24) M_{2,\mathrm{deg}6}$ with an exact 1D polynomial majorant certified across `120` 256-bit Arb boxes on $u \in [0, 36]$ using $(M_{2,\mathrm{deg}6}, M_{4,\mathrm{deg}6})$.
3. **Exact Degree-6 Sixth-Moment Cubic Majorant (`bound_M6_general`):** Extends degree-5 sixth-moment bounds $M_{6, H_0}$ to degree-6 stars ($K_{\mathrm{adj}}[1], K_{\mathrm{adj}}[4]$), upgrading `F1_6_L2`, `F1_6_grad`, and `F1_6_pm_L2` from quadratic to cubic polynomial majorants.
4. **Extended Tube Blocks (`SE-P_{10}..SE-P_{100}`):** Extends exact 256-bit Arb inversion to `SE-P_{100}` ($502 \times 502$, checking $\|M G - I\|_\infty < 10^{-50}$ and entrywise non-negativity $G_{ij} \ge -10^{-60}$), with linear field $|b_{\mathrm{lin,tot}}| = 4\beta_W + 2q \le 2.155008 < 5/2$ throughout.

### 3.3 Certified 4D $SU(2)$ Thresholds and Pooled vs. Full-Block Langevin Gap Scope (`COMPUTED`, Conditional on §2.4 Analytical Bridges, + Lean 4.34.1 Checks)

On $E = U_E \sqcup S_E$, every $U_E$-link has $12$ cross $S_E$-neighbors and every $S_E$-link has $4$ cross $U_E$-neighbors, giving Schur cross-Hessian norm $\Lambda_{U_E, S_E} = 4\sqrt{3}\beta_W$. Inside each 8-star $B_v \subset U_E$, gauge-fixing one spoke leaves a 7-spin $K_{1,2,2,2}$ star with spectral radius $2 + \sqrt{10}$, giving 7-spin conditional gap $\rho_7 = 3(1 - \frac{2+\sqrt{10}}{4}\beta_W) > 0$ (for all $\beta_W < 0.774852$) and unrestricted 8-spin fiber-base gap $\rho_8 = \frac{1}{2}((8\rho_7 + 3) - \sqrt{(8\rho_7 + 3)^2 - 12\rho_7}) > 0$. Applying Two-Scale Variance (9) under the conditional §2.4 analytical marginal-gap bridges strictly distinguishes the observable class of each gap column:
- **Single-star blocks `V_{1,3}` ($6 \times 6$) and `V_2` ($8 \times 8$):** Here $T(B) = \emptyset$, so $M_{\mathrm{int}}^{\mathrm{full}} = M_{\mathrm{int}}$ satisfies $\|M_{\mathrm{int}}^{\mathrm{full}}\|_1 \le 0.505624 < 1$ and $0.501355 < 1$. Thus $\rho_8$ + Dobrushin gives a **full unrestricted $L^2((S^3)^E, \mu_W)$ Langevin gap** directly (conditional on the §2.4 marginal-gap bridge).
- **Multi-vertex tube blocks `SE-P_{10}..SE-P_{100}` ($k \ge 2$):** Interior spine links in $T(B)$ have $8$ internal Type-B plaquette neighbors, making full $\|M_{\mathrm{int}}^{\mathrm{full}}\|_1 \in [1.11208, 1.12333] > 1$ while the gauge-fixed boundary pool satisfies $\|M_{\mathrm{int}}\|_1 \le 0.565144 < 1$. Consequently: (i) $\rho_7$ + pool-Dobrushin certifies the headline **global gauge-invariant Langevin gap $\rho_{\mathrm{GI}}$** on $L^2_{\mathrm{GI}}((S^3)^E, \mu_W)$; (ii) $\rho_8$ + pool-Dobrushin applies strictly to **$S_E$-gauge-invariant observables** (invariant on $V \setminus V_{\mathrm{code}}$, unrestricted at $V_{\mathrm{code}}$); and (iii) **full unrestricted $L^2((S^3)^E, \mu_W)$** Langevin gap positivity still holds via $\rho_8$ paired with pure Holley–Stroock $\rho_{\mathrm{blk,HS}} = 3 \exp(-(2\beta_W N_{P,\mathrm{TypeB}} + \Omega_E(\beta_W) N_{V_{\mathrm{code}}})) > 0$ covering all $|B|$ links with zero gauge fixing.

| Block (`n_P x n_P`) | Pure `(H2)` $\beta_W$ | Pure $\Gamma_0$ (ub) | `SC_Lip` $\beta_W$ (`G_\eta` ub) | `pool` / `full` $\|M_{\mathrm{int}}\|_1$ | $L^2_{\mathrm{GI}}$ Langevin Gap (lb) | $\rho_8$ Gap (lb) & Exact Scope | Verification |
|---|---:|---:|---|---:|---:|---|---|
| **`V_{1,3}` (`6x6`)** | **`0.4682`** | `4260217081702 / 4263164920591` (`0.999309`) | — | **`0.505624 / 0.505624`** | `1.205e-4` | **`8.190e-6` (Full unr. $L^2$)** | Arb + Lean `6x6` check |
| **`V_2` (`8x8`)** | **`0.4706`** | `200072989264057480267 / 200099940810151260931` (`0.999866`) | — | **`0.501355 / 0.501355`** | `2.314e-5` | **`1.587e-6` (Full unr. $L^2$)** | Arb + Lean `8x8` check |
| **`SE-P_{10}` (`52x52`)** | **`0.5037`** | `0.999808` (exact `fmpq_mat`) | — | `0.559247` / `1.112084` | `2.098e-5` | `1.652e-6` ($S_E$-GI); HS unr. $> 0$ | Exact `fmpq_mat` + Arb |
| **`SE-P_{20}` (`102x102`)** | **`0.5057`** | `0.999843` | — | `0.562511` / `1.118312` | `1.664e-5` | `1.322e-6` ($S_E$-GI); HS unr. $> 0$ | Arb 256 (`arb_mat`) |
| **`SE-P_{50}` (`252x252`)** | **`0.5069`** | `0.999857` | **`0.5064`** (`0.999345`) | `0.564484` / `1.122072` | `1.498e-5` | `1.197e-6` ($S_E$-GI); HS unr. $> 0$ | Arb 256 (`arb_mat`) |
| **`SE-P_{80}` (`402x402`)** | **`0.5072`** | `0.999858` | **`0.5067`** (`0.999637`) | `0.564979` / `1.123015` | `1.474e-5` | `1.180e-6` ($S_E$-GI); HS unr. $> 0$ | Arb 256 (`arb_mat`) |
| **`SE-P_{100}` (`502x502`)** | **`0.5073`** (`> 6.087x` SZZ) | **`0.999860`** | **`0.5068`** (**`0.999840`**) | `0.565144` / `1.123330` | **`1.451e-5`** | **`1.162e-6`** ($S_E$-GI); HS unr. $> 0$ | Arb 256 (`arb_mat`) |

### 3.4 Honest Boundary Diagnosis at $\beta_W = 0.5073$ (`COMPUTED` / `OPEN`)

Sensitivity accounting at $\beta_W \approx 0.5070$ identifies the exact structural bottleneck limiting the $SU(2)$ parity-code tube threshold at `0.5073`: the single 7-spin $K_{2,2,2,2}$ adjacent-triangle coupling `adj_tri` contributes `+0.2188` of $\Gamma_0 \approx 1.0007$, and both `disp7(0, 2, 4)` and the Gronwall slope $\frac{1}{4} + \frac{1}{\sqrt{12}}$ are sharp within 1-step Lipschitz bounds. Pushing 4D $SU(2)$ significantly beyond `0.5073` requires a non-perturbative multi-spin coupling or exact 7-spin integration on $K_{2,2,2,2}$ and remains **`OPEN`**.

---

## 4. Theorem 3 — Four-Dimensional Closed-2-Surface Cluster Expansion ($n_P \le 14$), Fernández–Procacci Dominance, and Periodic Axial-Gauge Audit

### 4.1 Exhaustive 4D DFS Closed-2-Surface Enumeration Through $n_P = 14$ (`COMPUTED` / `PROVED`)

On $\mathbb{Z}^4$, a **closed plaquette 2-complex** rooted at a fixed plaquette $p_0 = ((0,0,0,0), 0, 1)$ is a connected finite set $P$ of plaquettes in which every edge has degree $\ge 2$ (no degree-1 boundary edges). Our standalone verifier (`scripts/verify_bundle.py`) performs an exhaustive 4D DFS branching on the lexicographically minimum degree-1 edge (when $d_1 \neq \emptyset$) and over all incident exterior plaquettes (when $d_1 = \emptyset$), using **only** the sound bound `len(d1) <= 4*rem` (since each added plaquette can eliminate at most `4` degree-1 edges).

| Area $n_P$ | Exact Count $c(n_P)$ | $S$-Link Multiplicity $3 c(n_P)$ | Exact Structural Breakdown `(nE, maxDeg, nOdd, deg2Comps)` | Exact Activity Upper Bound |
|---:|---:|---:|---|---|
| `1..5` | `0` | `0` | None exist on $\mathbb{Z}^4$ | `0` |
| `6` | **`4`** | `12` | `4 × (12, 2, 0, (6,))` (3-cubes) | $S_6 = \|F\|_2^2 r_F^4$ |
| `7..9` | `0` | `0` | None exist on $\mathbb{Z}^4$ | `0` |
| `10` | **`60`** | `180` | `60 × (20, 2, 0, (10,))` (joined double cubes) | $S_{10} = \|F\|_2^2 r_F^8$ |
| `11` | **`66`** | `198` | `66 × (20, 3, 4, (1, 5, 5))` (shared-face cubes + cap) | $S_{11} = (\|F\|_2 r_F^4)^2 \|F\|_\infty$ |
| `12` | **`320`** | `960` | `80 × (24, 2, 0, (12,))` + `240 × (23, 4, 0, (6, 6))` | $S_{12} = \|F\|_2^2 r_F^{10}$ and $S_6^2$ |
| **`13`** | **`0`** | **`0`** | None exist on $\mathbb{Z}^4$ | **`0`** |
| **`14`** | **`1316`** | **`3948`** | **`1092 × (28, 2, 0, (14,))`** + **`224 × (25, 3, 6, (2, 4, 8))`** | $S_{14,\mathrm{d2}} = \|F\|_2^2 r_F^{12}$, $S_{14,\mathrm{d3}} = \|F\|_2^4 r_F^{10}$ |

**Lemma 4.1 (Degree-3 Activity Chain at $n_P = 14$, `PROVED` + `COMPUTED`).**
Exhaustive 4D DFS (sound bound `len(d1) <= 4*rem` only) confirms that **every single one** of the `224` degree-3 closed complexes at $n_P = 14$ has exact degree-2 component sizes `(2, 4, 8)` ($2 + 4 + 8 = 14$). Integrating over degree-2 interior links along each component yields three factors $(\Psi_2, \Psi_4, \Psi_8)$ meeting along the shared degree-3 seam; by $(L^\infty, L^2, L^2)$ Hölder's inequality and Schur orthogonality, $\|\Psi_2\|_\infty \le \|F\|_2^2$, $\|\Psi_4\|_2 \le \|F\|_2 r_F^3$, and $\|\Psi_8\|_2 \le \|F\|_2 r_F^7$, giving
$$
S_{14,\mathrm{d3}} \;\le\; \|\Psi_2\|_\infty \|\Psi_4\|_2 \|\Psi_8\|_2 \;\le\; \|F\|_2^4 r_F^{10}
\tag{10}
$$
with zero $\|F\|_\infty$ loss. $\square$

### 4.2 Self-Contained Fernández–Procacci ($W_0 - 1$) vs. Kotecký–Preiss ($\log W_0$) Derivation and Certified Bounds (`PROVED` / `COMPUTED`)

**Proposition 4.2 (Fernández–Procacci Tree-Graph Criterion on Site-Supported Closed-Surface Polymers, `PROVED` / `CITED` [7, 9]).**
Consider an abstract polymer gas on the $S$-link lattice with site-overlap incompatibility ($\gamma \not\sim \gamma'$ whenever their link supports intersect, $\operatorname{supp}(\gamma) \cap \operatorname{supp}(\gamma') \neq \emptyset$) and polymer activities $w(\gamma)$. Under the Fernández–Procacci (2007) theorem [9] (`CITED`), the cluster expansion converges absolutely whenever there exists a nonnegative weight function $\mu(\gamma) \ge 0$ such that for every polymer $\gamma$,
$$
|w(\gamma)|\, \Xi_{\mathrm{incompat}}(\gamma; \mu) \;\le\; \mu(\gamma), \qquad \Xi_{\mathrm{incompat}}(\gamma; \mu) \;:=\; \sum_{\substack{\{\gamma_1, \dots, \gamma_m\} \text{ pairwise compat.} \\ \forall j,\, \gamma_j \not\sim \gamma}} \prod_{j=1}^m \mu(\gamma_j).
\tag{11}
$$
Because any pairwise-compatible collection $\{\gamma_1, \dots, \gamma_m\}$ of polymers intersecting $\operatorname{supp}(\gamma)$ assigns **at most one** polymer $\gamma_j$ to each link $x \in \operatorname{supp}(\gamma)$ (two polymers sharing the same link $x$ are incompatible), expanding the product over $x \in \operatorname{supp}(\gamma)$ strictly dominates $\Xi_{\mathrm{incompat}}(\gamma; \mu)$:
$$
\Xi_{\mathrm{incompat}}(\gamma; \mu) \;\le\; \prod_{x \in \operatorname{supp}(\gamma)} \Bigl(1 + \sum_{\gamma' \ni x} \mu(\gamma')\Bigr).
\tag{12}
$$
Setting $\mu(\gamma) := |w(\gamma)| W_0^{|\operatorname{supp}(\gamma)|}$ for a scalar parameter $W_0 > 1$, condition (11)–(12) holds uniformly whenever
$$
\sup_{x} \sum_{\gamma' \ni x} |w(\gamma')|\, W_0^{|\operatorname{supp}(\gamma')|} \;\le\; W_0 - 1 \qquad \text{(Fernández–Procacci)},
\tag{13}
$$
strictly improving the Kotecký–Preiss [7] sufficient condition $\sup_x \sum_{\gamma' \ni x} |w(\gamma')|\, W_0^{|\operatorname{supp}(\gamma')|} \le \log W_0$, since $\log(1 + x) < x$ for every $x = W_0 - 1 > 0$ (with the explicit cubic Taylor inequality $x - x^2/2 + x^3/3 < x$ for $x = p/q \in (0, 3/2)$ proved in Lean 4.34.1 `attack2_fp_gt_kp_cubic_taylor_gap`). $\square$

Evaluating the exact $N \times N$ Bars–Green Toeplitz character norms [4] (`CITED`, Parseval residual $< 10^{-25}$), all $\mathbb{Z}_N$ charge-selection Kraft inequalities (`km < 1`), and the pure-Wilson closed-surface activity sum $R_{\mathrm{pure}}$ (using exact $n_P \le 14$ counts from Table 4.1 plus the $n_P \ge 15$ Kraft tail) in 256-bit Arb yields strict **`FP > KP`** analyticity and mass-gap thresholds across all four gauge groups:

| Group | Mode | Certified $\beta_W$ | Rational Witness `(W_0, \rho, r_{\max})` | $\max$ Kraft (ub) | $R_{\mathrm{pure}}$ (ub) vs. RHS (lb) | Ratio $R/\mathrm{rhs}$ (ub) | Result |
|---|---|---:|---|---:|---|---:|---|
| **`U(1)`** | `KP` | `0.1616` | `(1051/1000, 900/1000, 661/1000)` | `0.999687` | `0.049569 < 0.049742` | `0.996518` | `<< 1.01` |
| **`U(1)`** | **`FP`** | **`0.1618`** | `(1053/1000, 898/1000, 665/1000)` | `0.999793` | `0.052452 < 0.053000` | `0.989659` | **`FP > KP`** (`<< 1.01`) |
| **`SU(2)`** | `KP` | `0.2337` | `(1050/1000, 905/1000, 665/1000)` | `0.999596` | `0.048281 < 0.048790` | `0.989545` | `2.804x` SZZ |
| **`SU(2)`** | **`FP`** | **`0.2343`** | `(1054/1000, 906/1000, 677/1000)` | `0.999860` | `0.053921 < 0.054000` | `0.998527` | **`FP > KP`** (`2.811x` SZZ) |
| **`SU(3)`** | `KP` | `0.4566` | `(1050/1000, 920/1000, 655/1000)` | `0.999770` | `0.048712 < 0.048790` | `0.998398` | `KP` fails at `0.4570` (`R/\mathrm{rhs} \ge 1.027294`) |
| **`SU(3)`** | **`FP`** | **`0.4570`** | `(1056/1000, 921/1000, 671/1000)` | `0.999602` | `0.055976 < 0.056000` | `0.999561` | **`FP > KP`** (`2.437x` SZZ) |
| **`SU(4)`** | `KP` | `0.6888` | `(1052/1000, 928/1000, 667/1000)` | `0.999531` | `0.050679 < 0.050693` | `0.999713` | `2.066x` SZZ |
| **`SU(4)`** | **`FP`** | **`0.6905`** | `(1048/1000, 917/1000, 647/1000)` | `0.999919` | `0.047748 < 0.048000` | `0.994742` | **`FP > KP`** (`2.071x` SZZ) |

### 4.3 Periodic 4-Torus Axial-Gauge Neighbor Audit (`COMPUTED`)

Fixing temporal links $U_{(x, 0)} = I$ for $0 \le x_0 \le L - 2$ on the periodic 4-torus $\Lambda_6 = (\mathbb{Z}/6\mathbb{Z})^4$ leaves active-link neighbor counts (computed exactly in `scripts/verify_bundle.py`):
- `spatial_bulk` ($x_0 = 2$): **`14`** active neighbors (lifting an *open*-slab single-link `SU(2)` threshold from $2/9$ to $2/7 \approx 0.2857$);
- `spatial_wrap` ($x_0 = 0$): **`16`** active neighbors;
- `temporal_wrap` ($x_0 = L - 1$, Polyakov-loop slice): **`18`** active neighbors.

Thus on any periodic 4-torus, temporal axial gauge retains a worst-case degree of `18` along the Polyakov wrap slice, blocking volume-uniform single-link contraction at $4/18 = 2/9 \approx 0.2222$, while simultaneously consuming the vertex gauge freedom required by the local star decimations of Sections 2 and 3.

---

## 5. Honest Strong-Coupling $U(1)$ Consistency Check and Open Boundary

### 5.1 Strong-Coupling $U(1)$ Consistency Check (`COMPUTED` / `CITED`)

Four-dimensional compact Abelian $U(1)$ lattice gauge theory undergoes a confinement-to-Coulomb phase transition near $\beta_c^{U(1)} \approx 1.01$ (`CITED` [15, 16]; rigorous massless Coulomb phase for large $\beta$ proved in [11, 12]). Every valid strong-coupling correlation-decay method evaluated on 4D $U(1)$ must therefore stop strictly below $\beta_c^{U(1)} \approx 1.01$. All `9` strong-coupling criteria evaluated on 4D $U(1)$ in `scripts/verify_bundle.py` satisfy this necessary consistency check by a wide margin (`<= 0.3798 < 0.45 << 1.01`):

| Strong-Coupling Criterion Evaluated on 4D $U(1)$ | Certified $U(1)$ Threshold (ub) | Margin Below $1.01$ | Consistency Status |
|---|---:|---:|---|
| $U_*$-Decimation `S-P_{30}` strict Bakry–Émery ($\mathrm{Ric}(S^1) = 0$) | `0.0000` | `-1.0100` | **CONSISTENT (`< 0.45`)** |
| Bare 2-link DS (`U(1)` geodesic $2/\pi$ / chord $4/(3\pi)$) | `0.0982` / `0.1473` | `-0.9118` / `-0.8627` | **CONSISTENT (`< 0.45`)** |
| Bare 4-link plaquette DS (`U(1)` geodesic / chord) | `0.1048` / `0.1571` | `-0.9052` / `-0.8529` | **CONSISTENT (`< 0.45`)** |
| $U_*$-Decimation `S-P_{30}` idealized ($\lambda_1(S^1) = 1$; verified fails at `0.1400`) | `0.1318` | `-0.8782` | **CONSISTENT (`< 0.45`)** |
| Closed-2-Surface Cluster Expansion (`U(1)` `KP` / `FP`) | `0.1616` / `0.1618` | `-0.8484` / `-0.8482` | **CONSISTENT (`< 0.45`)** |
| Parity-Code `SE-P_{50}` Wilson-only (`U(1)` geodesic / chord) | `0.2532` / `0.3798` | `-0.7568` / `-0.6302` | **CONSISTENT (`< 0.45`)** |

**Explicit Non-Discrimination Caveat:** Because compact 4D $U(1)$ is genuinely confining with a strictly positive mass gap for $\beta < \beta_c^{U(1)} \approx 1.01$, passing a strong-coupling upper check below $1.01$ is a **necessary sanity check only** — it does **not** serve as a weak-coupling non-Abelian discriminator, and cannot detect an error that only manifests at weak coupling.

### 5.2 Open Mathematical Frontier (`OPEN`)

None of the theorems in this deposit establishes a mass gap across the intermediate-coupling crossover or constructs a continuum four-dimensional quantum Yang–Mills theory with mass gap in the sense of the Jaffe–Witten Millennium Problem [17] (`CITED`). Specifically:
- Bridging the intermediate window beyond $\beta_W = 0.6800$ (for 4D $SU(3)$) and $\beta_W = 0.5073$ (for 4D $SU(2)$) across the crossover region into weak coupling remains strictly **`OPEN`**.
- Constructing a volume-uniform non-Abelian mass gap that survives the continuum limit $a \to 0$ ($\beta_W \to \infty$) remains strictly **`OPEN`**.

---

## 6. Offline Formal and Computational Verification Protocol

This deposit is an offline-reproducible verification archive (conditional on the §2.4 analytical bridges stated explicitly) that verifies end-to-end from the unpacked `gcy-p66-ym-su3-06800-strong-end-v1/` directory using Python 3 (`python-flint`, `numpy`, `scipy`) and standalone zero-Mathlib Lean `4.34.1`:

```bash
python -I scripts/verify_bundle.py
```

*(Identical behavior under `python -O -I scripts/verify_bundle.py`: `0` Python `assert` statements exist anywhere in `scripts/verify_bundle.py`. Pass `--skip-lean` to run all manifest, 256-bit Arb, DFS, parity, and `10/10` planted Python checks without invoking Lean; pass `--full-dfs14` to also replay the full exhaustive $n_P = 14$ 4D DFS (sound bound `len(d1) <= 4*rem` only) live; pass `--lean /path/to/lean` to specify the Lean `4.34.1` binary.)*

`scripts/verify_bundle.py` enforces six independent gates:
1. **Zero-`assert` AST & Exact SHA-256 Manifest Gate:** Confirms `0` Python `assert` nodes via `ast.parse`, exact `8` bundle files on disk (`0` missing, `0` extra), and bit-exact SHA-256 digests on all `7` sealed payload files in `SHA256SUMS.txt`.
2. **Full 256-Bit Arb + Exact `fmpq_mat` + Exhaustive 4D DFS Mathematical Suite:** Re-certifies every `SU(3)` (`0.6360` `S-P_1`, `0.6800` `S-P_{30}` and `S-P_{50}`), `SU(2)` (`V_{1,3}`, `V_2`, `SE-P_{10..100}` pure & `SC_Lip`), Closed-2-surface / FP–KP suite (`c(6..12)` exhaustive DFS with sound bound `len(d1) <= 4*rem` only live, `c(13..14)` with `--full-dfs14`, and all `8` `FP`/`KP` benchmarks), periodic $L = 6$ axial-gauge counts (`14/16/18`), and all `9` `U(1)` consistency bounds.
3. **Structured Cross-File Parity Gate (`Computed <-> Lean <-> MANUSCRIPT.md`):** Verifies bit-exact parity between live Arb / `fmpq_mat` constants and `lean/YMStrongEndCertified.lean`, and parses title, Abstract, headline summary table, Section 2.5, Section 3.3, Section 4.1–4.2, and Section 5.1 of `MANUSCRIPT.md` to confirm exact outward-rounded values and counts (rejecting any upward headline mutation of the certified thresholds even if `SHA256SUMS.txt` is re-signed).
4. **Ten Isolated `python -O -I` Planted Negative Controls (`10/10` rejected, `exit = 1`):** `#1` `SU(3) S-P_1 @ 0.6450`, `#2` invalid Cauchy root radius $\rho = 1$, `#3` `SU(3) S-P_{30} @ 0.6950`, `#4` `SU(2) V_{1,3} @ 0.4750`, `#5` `SU(2) SE-P_{50} @ 0.5100`, `#6` false claim `SE-P_{10}` full $\|M_{\mathrm{int}}\|_1 < 1$, `#7` under-certified 1D box majorant (`-0.01`), `#8` `SU(3)` `KP` claimed to pass at `0.4570`, `#9` false claim `temporal_wrap <= 14`, `#10` bogus `U(1)` bound `1.02 >= 1.01`.
5. **Pinned Lean `4.34.1` Compile & `trustLevel = 0` Kernel Replay:** Compiles `lean/YMStrongEndCertified.lean` with `-DwarningAsError=true` (`0` errors, `0` warnings) and replays all `12/12` target declarations (`18` constants: `7` Part A all-quantified algebraic theorems + `5` Part B rational linear-algebra & arithmetic certificates) through `lean/CheckReplay.lean` at `trustLevel = 0`, confirming `0 Classical.choice` and `0 Quot.sound` (`6/12` strictly `axioms = []` including all `5/5` Part B rational certificates plus `su2_centered_oscillation_strictly_tighter`, and `6/12` `axioms = [propext]`).
6. **Four Planted Lean Negative Controls (`4/4` refuted, `exit != 0`):** Compiles `lean/YMStrongEndCertified_planted_fail.lean` (importing `YMStrongEndCertified`) and confirms all `4` deliberately false propositions are genuinely refuted by kernel `decide`.

---

## 7. References (`CITED`)

1. K. G. Wilson, *Confinement of quarks*, Phys. Rev. D **10** (8), 2445–2459 (1974). DOI: `10.1103/PhysRevD.10.2445`.
2. K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. **110** (2), 440–471 (1978). DOI: `10.1016/0003-4916(78)90039-8`.
3. E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics, Vol. 159, Springer-Verlag, Berlin (1982). DOI: `10.1007/3-540-11559-5`.
4. I. Bars and F. Green, *Complete integration of $U(N)$ lattice gauge theory in a large-$N$ limit*, Phys. Rev. D **20** (12), 3311–3330 (1979). DOI: `10.1103/PhysRevD.20.3311`.
5. R. L. Dobrushin and S. B. Shlosman, *Constructive criterion for the uniqueness of Gibbs field*, in *Statistical Physics and Dynamical Systems: Rigorous Results*, Progress in Physics, Vol. 10, Birkhäuser, Boston, pp. 347–370 (1985). DOI: `10.1007/978-1-4899-6653-7_20`.
6. D. Bakry and M. Émery, *Diffusions hypercontractives*, in *Séminaire de Probabilités XIX, 1983/84*, Lecture Notes in Mathematics, Vol. 1123, Springer, Berlin, pp. 177–206 (1985).
7. R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*, Commun. Math. Phys. **103** (3), 491–498 (1986). DOI: `10.1007/BF01211762`.
8. R. Holley and D. W. Stroock, *Logarithmic Sobolev inequalities and stochastic Ising models*, J. Stat. Phys. **46** (5–6), 1159–1194 (1987). DOI: `10.1007/BF01011161`.
9. R. Fernández and A. Procacci, *Cluster expansion for abstract polymer models. New bounds from an old approach*, Commun. Math. Phys. **274** (1), 123–140 (2007). `arXiv:math-ph/0605041`. DOI: `10.1007/s00220-007-0279-2`.
10. F. Otto and M. G. Reznikoff, *A new criterion for the logarithmic Sobolev inequality and its application to continuous spin systems*, J. Funct. Anal. **243** (1), 121–157 (2007). DOI: `10.1016/j.jfa.2006.08.003`.
11. A. H. Guth, *Existence proof of a nonconfining phase in four-dimensional $U(1)$ lattice gauge theory*, Phys. Rev. D **21** (8), 2291–2307 (1980). DOI: `10.1103/PhysRevD.21.2291`.
12. J. Fröhlich and T. Spencer, *Massless phases and symmetry restoration in abelian gauge theories and spin systems*, Commun. Math. Phys. **83** (3), 411–454 (1982). DOI: `10.1007/BF01213755`.
13. H. Shen, R. Zhu, and X. Zhu, *A stochastic analysis approach to lattice Yang–Mills at strong coupling*, Commun. Math. Phys. **400** (2), 805–851 (2023). `arXiv:2204.12737`. DOI: `10.1007/s00220-022-04609-1`.
14. J. Barta, *Sur la vibration fondamentale d'une membrane*, C. R. Acad. Sci. Paris **204**, 472–473 (1937).
15. B. E. Lautrup and M. Nauenberg, *Phase transition in four-dimensional compact QED*, Phys. Lett. B **95** (1), 63–66 (1980). DOI: `10.1016/0370-2693(80)90400-1`.
16. J. Jersák, T. Neuhaus, and P. M. Zerwas, *$U(1)$ lattice gauge theory near the phase transition*, Phys. Lett. B **133** (1–2), 103–107 (1983). DOI: `10.1016/0370-2693(83)90115-6`.
17. A. Jaffe and E. Witten, *Quantum Yang–Mills Theory*, Clay Mathematics Institute Millennium Prize Problems (2000/2006).
18. R. Bauerschmidt and T. Bodineau, *A very simple proof of the LSI for high temperature spin systems*, J. Funct. Anal. **276** (8), 2582–2588 (2019). `arXiv:1712.03676`. DOI: `10.1016/j.jfa.2019.01.007`.
19. F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval arithmetic*, IEEE Trans. Comput. **66** (8), 1281–1292 (2017). DOI: `10.1109/TC.2017.2690633`.
