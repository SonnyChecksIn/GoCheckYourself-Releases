# Explicit-Constant Finite-Time Type I Blowup Exclusion for 3D Navier–Stokes Beyond Uniform L^3 Bounds (209/50 = 4.1800) and Sharp 256-Bit Arb Structural Ceilings on Isotropic Quadratic Curl Multipliers

- **Author:** Sonny
- **Standard:** GCY-2 Verification Standard (`gcy-ns-type1-418-v1`)
- **Primary Formal Core:** `lean/NSType1Cert418.lean` (Standalone Zero-Mathlib Lean 4.34.1, `43/43` target theorems, `300` local constants, `69/69` transitively pinned helper and matrix definitions, `trustLevel = 0`, `0 Classical.choice`)
- **Explicit Scope Statement (`OPEN`):** Unconditional 3D Navier–Stokes global regularity, arbitrary-constant non-axisymmetric Type I blowup exclusion, and localized large-constant Type I exclusion on parabolic cylinders remain strictly **`OPEN`**. Nothing in this deposit resolves the Clay Navier–Stokes Millennium Problem.
- **Root Cryptographic Integrity Anchor:** The published archive SHA-256 digest is the root cryptographic integrity anchor; internal `SHA256SUMS.txt` manifests and Stage 4 verifier parity checks guard against accidental drift across local files.

---

## Abstract

We establish an explicit-constant finite-time Type I blowup exclusion theorem in physical variables for general (non-axisymmetric, non-self-similar, non-periodic) finite-energy smooth solutions of the unforced 3D incompressible Navier–Stokes equations, paired with zero-quadrature 256-bit Arb upper ceilings mapping the exact structural limits of isotropic quadratic curl-multiplier inequalities.

- **Exact Subsumption Boundary (`CITED` + `PROVED`):** Steady, rotating steady, periodic pulsing, and discretely self-similar Leray profiles in $H^2_\sigma(\mathbb{R}^3) \subset L^3(\mathbb{R}^3)$ — and all steady profiles obeying $|U(y)| \le M_1/(1+|y|) \in \bigcap_{q>3} L^q(\mathbb{R}^3)$ — are already unconditionally zero for every $M_1 < \infty$ by Nečas–Růžička–Šverák (1996), Tsai (1998, 1999), and Escauriaza–Seregin–Šverák (2003). We make zero non-existence claims on any of those profile classes.
- **Theorem A (`PROVED` — Physical-Space Non-ESS Finite-Time Blowup Exclusion at `209/50 = 4.1800`):** Let $u \in C([0, T); H^1_\sigma(\mathbb{R}^3))$ be a smooth finite-energy solution of unforced 3D Navier–Stokes on $[0, T)$ without assuming symmetry, self-similarity, periodicity, or a uniform-in-time $L^3(\mathbb{R}^3)$ bound. If there exist $x_0 \in \mathbb{R}^3$ and $t_0 \in (0, T)$ such that
  $$|u(x, t)| \le \frac{209/50}{\sqrt{T - t} + |x - x_0|} \qquad \text{for all } x \in \mathbb{R}^3,\; t \in [t_0, T),$$
  then $u$ extends smoothly past $t = T$. An explicit smooth solenoidal Schwartz family $u_\varepsilon \in \mathcal{S}(\mathbb{R}^3)$ (and its non-axisymmetric rotation sum $\tilde{u}_\varepsilon$) satisfies uniform $L^2(\mathbb{R}^3)$ energy ($\le 62.952029$ at $M_1 = 209/50$) and exact envelope $|u_\varepsilon(x)| \le M_1/(\varepsilon + |x|)$ while both global $\|u_\varepsilon\|_{L^3(\mathbb{R}^3)}$ and local $\|u_\varepsilon\|_{L^3(B_{0.1}(0))}$ diverge like $M_1(\ln(1/\varepsilon))^{1/3} \to \infty$, proving this hypothesis lies outside Escauriaza–Seregin–Šverák (2003). Differentiating the mode-adaptive enstrophy functional $E_{\mathrm{mod}}(t)$ directly in physical time avoids any $y\cdot\nabla U \in L^2$ assumption and forces $\frac{1}{2}(T-t)\frac{d}{dt} E_{\mathrm{mod}}(t) \le -\frac{1}{10000}(D(s) + E(s)) \le -\frac{1}{14000} E_{\mathrm{mod}}(t)$, whence $(T-t)^{1/2}\|\nabla u(t)\|_{L^2}^2 \le C(T-t)^{1/7000}$, placing $u \in L^4([t_0, T]; \dot{H}^1(\mathbb{R}^3)) \hookrightarrow L^4([t_0, T]; L^6(\mathbb{R}^3))$ and closing smoothness across $t = T$ via Leray (1934) and Ladyzhenskaya–Prodi–Serrin without Caffarelli–Kohn–Nirenberg $\varepsilon$-regularity. Every channel matrix $M_{\mathrm{int}}(r)$ is explicitly derived from the 3D Navier–Stokes energy identity and rebuilt symbolically from scratch in exact rational arithmetic inside `scripts/verify_bundle.py`, matching both the sealed JSON certificates and the Lean literal matrices bit-for-bit. Theorem A trades localization (global-in-space envelope versus local small-constant weak-$L^3$ criteria) for an explicit, certified $O(1)$ constant (`4.1800`).
- **Proposition B (`PROVED` — Certified Linear Spectral Calibration at `22/5 = 4.4000`; Explicitly NOT a Leray Non-Existence Threshold):** On the exact operator domain $\mathcal{D}(G_{\mathrm{lin}}) := \{U \in H^2_\sigma(\mathbb{R}^3) : y\cdot\nabla U \in L^2(\mathbb{R}^3)\}$ (strictly smaller than $H^2_\sigma(\mathbb{R}^3)$, as shown by an explicit toroidal counterexample), the unweighted linear drift-diffusion operator $G_{\mathrm{lin}}(U) = -\Delta U + \frac{1}{2}(y\cdot\nabla U + U)$ satisfies a certified coercive spectral inequality at $M = \frac{22}{5} = 4.4000$. Proposition B makes no Leray non-existence claim and is not a nonlinear blowup criterion; it solely calibrates the exact linear spectral bracket `4.4000 <= C_max(G_lin) <= 4.487782` (`98.04%` floor of Theorem C.3's wall, gap `< 1.96%`).
- **Theorem C (`PROVED`, Zero-Quadrature 256-Bit Arb — Structural Upper Ceilings):** Explicit rational divergence-free test fields in $C^\infty(\mathbb{R}^3) \cap \mathcal{D}(G_{\mathrm{lin}})$, integrated via exact algebraic partial-fraction decompositions over $\mathbb{Q}[r]$ and evaluated at 256-bit Arb precision with strict upward ceiling rounding, prove: (C.1) the prior single-weight anisotropic curl multiplier $W_{w,\psi}$ (`413/100 = 4.1300`) is capped at $\le 4.162875$ (strict separation $\ge +0.017125$ below Theorem A); (C.2) Theorem A's mode-adaptive multiplier $W_{\mathrm{mod}}$ is capped at $\le 4.209634$ (`99.29%` tightness floor); and (C.3) every unweighted ($\eta \equiv 1$) isotropic-operator-norm quadratic multiplier on $G_{\mathrm{lin}}$ across all $\theta \in [0, 1]$ is capped at $\le 4.484883$ (Pareto Branch I+II) and $\le 4.487782$ (all feasible $(a, b)$ dominating $|A_\theta(U)U|^2$).

---

## 1. Claim Taxonomy, Master Result Table, and Formal Bridge

Every claim in this manuscript carries an explicit evidence tag: **`PROVED`** (complete analytic deduction and/or kernel-checked formal proof at the stated scope), **`COMPUTED`** (reproducible finite arithmetic or rigorous interval calculation replayed from scratch by `scripts/verify_bundle.py`), **`CITED`** (published external literature with exact scope), or **`OPEN`** (unsettled problem wall or non-goal).

All displayed numerical lower bounds and tightness percentages truncate strictly downward; all displayed upper ceilings and bracket widths round strictly upward.

### 1.1 Master Result Table

| Result | Exact Scope and Honest Caveats | Exact Rational / Strict Bound | Certification Stack | Evidence Tag |
|---|---|---|---|---|
| **Theorem A (`W_mod`)** | General (non-axisymmetric, non-self-similar, non-periodic) smooth finite-energy 3D NS $u \in C([0, T); H^1_\sigma(\mathbb{R}^3))$, without assuming a uniform-in-$t$ $L^3(\mathbb{R}^3)$ bound, global-in-space envelope $\lvert u(x, t)\rvert \le \frac{M_1}{\sqrt{T-t}+\lvert x-x_0\rvert}$ on $\mathbb{R}^3 \times [t_0, T)$ | **`209/50 = 4.1800`** (exact lower bound, $\varepsilon_D = \varepsilon_E = 10^{-4}$; $E_{\mathrm{mod}} \le \frac{7}{5} E$; Leray + Prodi–Serrin $L^4_t L^6_x$ exponent $-\frac{3499}{3500} > -1$) | Exact $\mathbb{Q}[r]$ symbolic PDE-to-matrix rebuild + 9 exact $\mathbb{Z}[r]$ Matrix-SOS blocks (all $\ell \ge 1$) + 2,000-interval 256-bit Arb ellipticity + Lean 4.34.1 `trustLevel = 0` (`B3+`/`B4+`) + physical-time PDE proof | `PROVED` |
| **Proposition B (`G_lin`)** | Linear spectral calibration on $\mathcal{D}(G_{\mathrm{lin}}) = \{U \in H^2_\sigma : y\cdot\nabla U \in L^2\}$; **NOT a Leray non-existence threshold** (steady/rotating $H^2_\sigma$ profiles are unconditionally zero for all $M_1$ by NRS 1996, Tsai 1998, ESS 2003) | **`22/5 = 4.4000`** (exact linear spectral lower bound calibrating `4.4000 <= C_max(G_lin) <= 4.487782`) | Exact $\mathbb{Q}[r]$ symbolic PDE-to-matrix rebuild + 8 exact $\mathbb{Z}[r]$ Matrix-SOS blocks (all $\ell \ge 1$) + 256-bit Arb + Lean 4.34.1 `trustLevel = 0` (`B3+`/`B4+`) | `PROVED` |
| **Theorem C.1 (`W_{w,\psi}` ceiling)** | Explicit $T_1$ divergence-free rational witness on prior single-weight $W_{w,\psi}$ baseline ($\theta_0 = 17/25$, certified floor `413/100 = 4.1300`) | **$\le 4.162875$** (strict upward ceiling; proves separation $\ge +0.017125$ below Theorem A) | Exact $\mathbb{Q}[r]$ partial-fraction identity (zero quadrature) + 256-bit Arb | `PROVED` |
| **Theorem C.2 (`W_mod` ceiling)** | Explicit $P_2$ divergence-free rational witness on Theorem A's fixed $W_{\mathrm{mod}}$ ($\theta = 7/10$); tightness floor **`99.29%`** (`4.1800 / 4.209634`) | **$\le 4.209634$** (strict upward ceiling) | Exact $\mathbb{Q}[r]$ partial-fraction identity (zero quadrature) + 256-bit Arb | `PROVED` |
| **Theorem C.3 (`G_lin` all-$\theta$ wall)** | Every unweighted ($\eta \equiv 1$) isotropic-operator-norm quadratic multiplier on $G_{\mathrm{lin}}$ across all $\theta \in [0, 1]$; Proposition B calibration floor **`98.04%`** (`4.4000 / 4.487782`, gap `< 1.96%`) | **$\le 4.484883$** (Pareto Branch I+II) / **$\le 4.487782$** (all feasible $(a, b)$) | Explicit rational pair $(U_{T_1}^*, U_{P_2}^*)$ + exact $\mathbb{Q}[r]$ partial fractions + 1,000-interval 256-bit Arb covering | `PROVED` |

### 1.2 Separate Nonlinear Blowup and Linear Spectral Ordering Brackets, and Prior-Draft Scope Correction

Because Theorem A (a nonlinear finite-time blowup exclusion theorem) and Proposition B (a linear unweighted spectral calibration on $\mathcal{D}(G_{\mathrm{lin}})$) measure distinct mathematical objects, their certified brackets are stated separately so that Proposition B's larger linear constant is never mistaken for a stronger blowup-exclusion theorem:

1. **Nonlinear Finite-Time Blowup Exclusion Bracket (Theorem A vs. Theorems C.1 and C.2):**
$$
\underbrace{\frac{413}{100} = 4.1300}_{\substack{\text{Single-weight } W_{w,\psi} \\ \text{baseline (prior draft)}}}
\;<\;
\underbrace{4.162875}_{\substack{W_{w,\psi}\ T_1\text{ ceiling} \\ \text{(Thm C.1, PROVED)}}}
\;<\;
\underbrace{\frac{209}{50} = \mathbf{4.1800}}_{\substack{\text{Theorem A: Physical-space} \\ \text{non-ESS blowup exclusion (PROVED)}}}
\;<\;
\underbrace{4.209634}_{\substack{W_{\mathrm{mod}}\ P_2\text{ ceiling} \\ \text{(Thm C.2, PROVED)}}}
\;\ll\;
\underbrace{\text{Unconditional 3D NS}}_{\text{OPEN}}.
$$
2. **Linear Unweighted Spectral Calibration Bracket on $\mathcal{D}(G_{\mathrm{lin}})$ (Proposition B vs. Theorem C.3; NOT a Nonlinear Blowup Threshold):**
$$
\underbrace{\frac{22}{5} = \mathbf{4.4000}}_{\substack{\text{Proposition B: } G_{\mathrm{lin}}\text{ linear} \\ \text{spectral calibration (PROVED)}}}
\;<\;
\underbrace{4.484883}_{\substack{\text{All-}\theta\text{ Pareto } G_{\mathrm{lin}} \\ \text{wall (Thm C.3, PROVED)}}}
\;<\;
\underbrace{4.487782}_{\substack{\text{All-}\theta,\text{ all-}(a,b)\ G_{\mathrm{lin}} \\ \text{unweighted wall (Thm C.3, PROVED)}}}.
$$

**Prior-Draft Scope Correction Remark:** Earlier internal single-weight `4.13` draft notes stated corollaries excluding steady, rotating steady, periodic pulsing, and discretely self-similar profiles in $H^2_\sigma(\mathbb{R}^3)$. As established explicitly in Section 2 below, all four $H^2_\sigma(\mathbb{R}^3)$ profile classes are unconditionally ruled out for every $M_1 < \infty$ by Nečas–Růžička–Šverák (1996), Tsai (1998), and Escauriaza–Seregin–Šverák (2003). Those profile corollaries are deleted completely here, and the same correction applies to any prior `4.13` single-weight curl-multiplier draft: only the general time-dependent physical-space finite-time blowup exclusion without assuming a uniform-in-time $L^3(\mathbb{R}^3)$ bound survives outside NRS/Tsai/ESS.

### 1.3 Formal-to-Informal Bridge and Non-Goals Table

We draw a sharp line between the finite-dimensional algebraic/polynomial/Matrix-SOS core formalized over `Int` in standalone zero-Mathlib Lean 4.34.1 (`lean/NSType1Cert418.lean`, `43/43` targets, `300` local constants, `69/69` transitively pinned helper and matrix definitions, `trustLevel = 0`, `0 Classical.choice`), the exact $\mathbb{Q}[r]$ symbolic PDE-to-matrix rebuild and zero-quadrature 256-bit Arb layers in `scripts/verify_bundle.py`, and classical 3D PDE analysis.

**Explicit `r : Int` to $r \in \mathbb{R}_{\ge 0}$ Bridge Notice:** `lean/NSType1Cert418.lean` does **NOT** import Mathlib and does **NOT** quantify over `r : Real` or `v : Nat -> Real`. Every polynomial positivity and Matrix-SOS theorem in `NSType1Cert418.lean` is proved over integer radial arguments `r : Int` (`0 <= r`), integer vectors `v : Nat -> Int`, and integer tail shift `delta : Int` (`0 <= delta`). Lifting from `r : Int` to all real $r \in [0, \infty) \subset \mathbb{R}$ and $v \in \mathbb{R}^m$ is a **1-line paper step** outside Lean:
1. For each Matrix-SOS block, Lean's kernel verifies (`checkMatrixSOS cert = true` via `decide`) the exact coefficient-by-coefficient polynomial identity in $\mathbb{Z}[r]^{m\times m}$,
   $$K^2 M_{\mathrm{int}}(r) = \sum_{a=1}^{n_A} A_a(r) A_a(r)^T + r \sum_{b=1}^{n_B} B_b(r) B_b(r)^T + \sum_{k=0}^{\deg_r} r^k D_k,$$
   with $K > 0$ and every constant integer matrix $D_k$ symmetric and strictly diagonally dominant. Because this is an exact identity in $\mathbb{Z}[r] \hookrightarrow \mathbb{R}[r]$, evaluating at any real $r \ge 0$ and any $v \in \mathbb{R}^m$ immediately yields $K^2 v^T M_{\mathrm{int}}(r) v = \sum_a (A_a(r)^T v)^2 + r \sum_b (B_b(r)^T v)^2 + \sum_k r^k v^T D_k v \ge 0$ (Gershgorin's disk theorem over $\mathbb{R}$ gives $v^T D_k v \ge 0$ for every $v \in \mathbb{R}^m$).
2. For each all-nonnegative ellipticity/coercivity numerator `evalPoly cs r`, Lean's kernel verifies `cs.all (fun c => decide (0 <= c)) = true`, so $\sum_k c_k r^k \ge 0$ holds immediately for every real $r \ge 0 \in \mathbb{R}$.
3. **Lean 4.34.1 does NOT formalize real analysis, 3D Lebesgue integration, Sobolev spaces $H^1_\sigma(\mathbb{R}^3)$ or $H^2_\sigma(\mathbb{R}^3)$, or the 3D Navier–Stokes PDE.**

| Proof Component | Formalized in Standalone Zero-Mathlib Lean 4.34.1 (`trustLevel = 0`, `0 Classical.choice`)? | External Verification / Analytic Layer | Explicit Non-Goal / Scope Boundary |
|---|---|---|---|
| **Pareto Branch I pointwise dominance** ($\forall \theta \in [0, 3/4]$ and $\theta = 7/10$) | **YES, over `Int`** (`pareto_branch1_general_dom`, `pareto_theta_7_10_dom`) | Exact $\mathbb{Z}$ SOS excess identity (lifts to $\mathbb{R}$ identically as a polynomial identity) | Pointwise trace-free matrix algebra; Leray projection contraction is standard Hilbert-space analysis (`CITED`). |
| **Cauchy–Schwarz ceiling, orthogonal split, reduced $\mathbf{P}_1$ strain, sphere orthogonality** | **YES, over `Int`** (`cauchy_schwarz_ceiling_ge`, `glin_orthogonal_norm_split`, `poloidal_P1_reduced_strain_identity`, `mode_adaptive_sphere_orthogonality`) | Exact polynomial identities over $\mathbb{Z} \hookrightarrow \mathbb{R}$ + $O(3)$ Schur parity decoupling | VSH completeness on $H^k_\sigma(\mathbb{R}^3)$ is classical spectral theory (`CITED`). |
| **ESS-escape peak ratio & Prodi–Serrin scaling / separate threshold brackets** | **YES, over `Int`** (`ess_escape_pointwise_peak_algebra`, `prodi_serrin_closure_and_threshold_order`) | Exact `sinh`-substitution Simpson + rigorous closed-form interval check of $u_\varepsilon$ $L^2$/$L^3$ norms in `verify_bundle.py` | Integrability of $(T-t)^{-3499/3500}$ and Prodi–Serrin regularity theorem (`CITED`, Prodi 1959, Serrin 1962, Ladyzhenskaya 1967) live in Section 3. |
| **Soundness of Matrix-SOS, strict diagonal dominance, and $\delta \ge 0$ infinite-tail dominance** | **YES, over `r : Int`, `v : Nat -> Int`, `delta : Int`** (`quadFormConst_nonneg_of_strictDiagDom`, `checkMatrixSOS_sound`, `infinite_tail_quadratic_dom`) | Independent big-int + 256-bit Arb / `--exact-stdlib` checker | Lean quantifies over `r : Int` (`0 <= r`) and `v : Nat -> Int`; lift to all real $r \ge 0 \in \mathbb{R}$ and $v \in \mathbb{R}^m$ is a 1-line paper step via exact $\mathbb{Z}[r] \hookrightarrow \mathbb{R}[r]$ polynomial identity and Gershgorin positivity. |
| **Theorem A global ellipticity & upper/lower coercivity polynomials** (11 bounds, incl. $w_k \le \frac{7}{5}$) | **YES, over `r : Int`** (`eta_minus_half_nonneg`, `four_minus_eta_nonneg`, `one_plus_phi_T1_minus_tenth_nonneg`, `c_T1_minus_tenth_nonneg`, `c_BG_minus_tenth_nonneg`, `c_P1_minus_twentieth_nonneg`, `c_P2_minus_twentieth_nonneg`, `seven_fifths_minus_w_{P1,P2,T1,BG}_nonneg`) | 2,000-interval gap-free 256-bit Arb covering on $s \in [0, 1]$ (`verify_bundle.py` Stage 2) | Cleared numerators proved $\ge 0$ for `r : Int` (`r >= 0`) via all-nonnegative coefficients or 1D SOS in Lean; lift to real $r \ge 0$ is a 1-line paper step; denominators are explicit sums of positive squares. |
| **Symbolic PDE-to-matrix derivation ($M, \theta, \eta, w_k, \psi_k, F_k, \ell \mapsto M_{\mathrm{int}}(r)$)** | **NO** (symbolic rational assembly lives in Python `fractions.Fraction` + Sections 3.4 & 4.2) | Exact `fractions.Fraction` polynomial rebuilder `build_channel_matrix_symbolic` in `verify_bundle.py` Stage 1A verifying `rebuilt == JSON == Lean literal` bit-for-bit on all 17 blocks + `NC-13` (`M = 419/100` non-PSD refutation) | Connects the physical 3D Navier–Stokes PDE identity directly to every integer polynomial entry of `mat_ThmA_*` and `mat_PropB_*` in Lean. |
| **Theorem A 9 Matrix-SOS blocks + 2 infinite-tail corollaries** (all $\ell \ge 1$) | **YES, over `r : Int`** (`thmA_T1_psd`, `thmA_P1_psd`, `thmA_P2_psd`, `thmA_Ttail_M2_psd`, `thmA_Ttail_M0_psd`, `thmA_Ttail_M1_psd`, `thmA_Ptail_M0_psd`, `thmA_Ptail_M1_psd`, `thmA_Ptail_M2_psd`, `thmA_Ttail_all_l_ge_2`, `thmA_Ptail_all_l_ge_3`) | Exact symbolic rebuild + big-int + 256-bit Arb verification (`verify_bundle.py` Stage 1) | 1D radial flux integration-by-parts identities, boundary vanishing along $R_n \to \infty$, physical-time DCT differentiation, and Prodi–Serrin blowup closure are proved analytically in Section 3. |
| **Proposition B 8 Matrix-SOS blocks + 2 infinite-tail corollaries** (all $\ell \ge 1$) | **YES, over `r : Int`** (`propB_T1_psd`, `propB_P1_psd`, `propB_P2_psd`, `propB_Ttail_M0_psd`, `propB_Ttail_M1_psd`, `propB_Ptail_M0_psd`, `propB_Ptail_M1_psd`, `propB_Ptail_M2_psd`, `propB_Ttail_all_l_ge_2`, `propB_Ptail_all_l_ge_3`) | Exact symbolic rebuild + big-int + 256-bit Arb verification (`verify_bundle.py` Stage 1) | Linear spectral calibration on $\mathcal{D}(G_{\mathrm{lin}})$ only; NOT a Leray non-existence claim. |
| **Theorem C closed-form rational partial-fraction ceilings** (`<= 4.162875`, `<= 4.209634`, `<= 4.487782`) | **NO** (transcendental $\pi, \ln$ values) | Exact $\mathbb{Q}[r]$ partial-fraction polynomial identity check + 256-bit Arb / 280-bit dyadic interval evaluation (`verify_bundle.py` Stage 3, zero numerical quadrature) | `PROVED` via exact algebraic partial fractions + rigorous 256-bit interval arithmetic; not ported into Lean. |
| **Unconditional 3D Navier–Stokes global regularity or arbitrary-$M_1$ / localized Type I blowup exclusion** | **NO (`OPEN`)** | — | Explicitly `OPEN`; see Section 6.3. |

---

## 2. Exact Subsumption Boundary Against NRS (1996), Tsai (1998), and ESS (2003)

### 2.1 Why Steady, Rotating, Pulsing, and Discretely Self-Similar Profiles in $H^2_\sigma(\mathbb{R}^3)$ Are Already Unconditionally Excluded (`PROVED` + `CITED`)

Three foundational theorems in the Navier–Stokes literature already exclude every profile class lying uniformly in $H^2_\sigma(\mathbb{R}^3)$ (or obeying steady $O(1/(1+|y|))$ decay) with **no constant threshold $M_1$**:

1. **Nečas–Růžička–Šverák (1996, `CITED` [10]):** By 3D Sobolev embedding $H^1(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$ and Hölder interpolation, every $U \in H^2_\sigma(\mathbb{R}^3)$ satisfies
   $$\|U\|_{L^3(\mathbb{R}^3)} \le \|U\|_{L^2(\mathbb{R}^3)}^{1/2}\,\|U\|_{L^6(\mathbb{R}^3)}^{1/2} \le C_S^{1/2}\,\|U\|_{L^2}^{1/2}\,\|\nabla U\|_{L^2}^{1/2} < \infty.$$
   Nečas, Růžička, and Šverák [10] proved that every weak solution $U \in W^{1,2}_{\mathrm{loc}}(\mathbb{R}^3) \cap L^3(\mathbb{R}^3)$ of the steady Leray system $-\Delta U + a(U + y\cdot\nabla U) + U\cdot\nabla U + \nabla P = 0$, $\operatorname{div} U = 0$ ($a > 0$), satisfies $U \equiv 0$, with no restriction on $M_1$.
2. **Tsai (1998, Erratum 1999, `CITED` [11]):** Even if $U \in H^2_\sigma(\mathbb{R}^3)$ is dropped entirely and only the pointwise decay $|U(y)| \le \frac{M_1}{1+|y|}$ is retained, exact radial integration gives, for every $q > 3$,
   $$\int_{\mathbb{R}^3} |U(y)|^q\,dy \le 4\pi M_1^q \int_0^\infty \frac{r^2\,dr}{(1+r)^q} = \frac{8\pi M_1^q}{(q-1)(q-2)(q-3)} < \infty.$$
   Tsai [11] proved that every weak steady Leray profile in $L^q(\mathbb{R}^3)$ ($3 < q \le \infty$) satisfying local energy estimates is identically zero for every $M_1 < \infty$.
3. **Escauriaza–Seregin–Šverák (2003, `CITED` [13]):** For any rotating steady profile $U \in H^2_\sigma(\mathbb{R}^3) \subset L^3(\mathbb{R}^3)$ with rotation speed $\alpha \in \mathbb{R}$, the physical solution $u(x, t) = (T-t)^{-1/2}\mathcal{R}_{\alpha s} U((T-t)^{-1/2}\mathcal{R}_{\alpha s}^T x)$ ($s = -\ln(T-t)$, $\mathcal{R}_{\alpha s} \in SO(3)$) preserves the scale-invariant $L^3(\mathbb{R}^3)$ norm identically: $\|u(\cdot, t)\|_{L^3(\mathbb{R}^3)} \equiv \|U\|_{L^3(\mathbb{R}^3)} < \infty$. Likewise, any periodic pulsing or backward discretely self-similar trajectory $U \in C_{\mathrm{per}}(\mathbb{R}; H^2_\sigma(\mathbb{R}^3))$ satisfies $\sup_{t < T}\|u(\cdot, t)\|_{L^3(\mathbb{R}^3)} = \sup_s \|U(\cdot, s)\|_{L^3(\mathbb{R}^3)} < \infty$. Escauriaza, Seregin, and Šverák [13] (where $L_{3,\infty} = L^\infty_t L^3_x$, not weak Lorentz $L^{3,\infty}_x$) proved that every suitable weak solution in $L^\infty(T-1, T; L^3(\mathbb{R}^3))$ is smooth across $t = T$, forcing $U \equiv 0$ for all $M_1 < \infty$ and all $\alpha \in \mathbb{R}$. *(Remark: B. Pineau and V. Vicol [24], `arXiv:2607.09619`, analyze rotating backwards self-similar profiles specifically in the non-$L^3$ regime $L^{3,\infty} \setminus L^3$, where ESS [13] does not apply and NRS's Bernoulli maximum principle breaks down for $\alpha \ne 0$.)*

Consequently, **no finite-constant exclusion theorem on steady, rotating steady, periodic pulsing, or discretely self-similar profiles in $H^2_\sigma(\mathbb{R}^3)$ improves upon NRS (1996), Tsai (1998), or ESS (2003).**

### 2.2 Explicit Smooth Solenoidal $\mathcal{S}(\mathbb{R}^3)$ Counterexample Family Escaping ESS (2003) (`PROVED` + `COMPUTED`)

In contrast, for a **general** time-dependent classical finite-energy solution $u \in C([0, T); H^1_\sigma(\mathbb{R}^3))$ obeying the Type I spatial envelope
$$|u(x, t)| \le \frac{M_1}{\sqrt{T - t} + |x - x_0|} \qquad \text{on } \mathbb{R}^3 \times [t_0, T),$$
finite kinetic energy $\|u(\cdot, t)\|_{L^2(\mathbb{R}^3)} \le \|u_0\|_{L^2(\mathbb{R}^3)}$ combined with the pointwise Type I envelope does **NOT** imply $\sup_{t < T}\|u(\cdot, t)\|_{L^3(\mathbb{R}^3)} < \infty$ (nor even boundedness in local $L^3(B_\rho(x_0))$), because $L^2(\mathbb{R}^3) \cap L^{3,\infty}(\mathbb{R}^3) \not\subset L^3(\mathbb{R}^3)$ by a logarithmic factor.

**Explicit Solenoidal Family:** Set $c_0 := 2(\sqrt{2} - 1) \approx 0.828427$ and, for $\varepsilon = \sqrt{T - t} > 0$, define
$$u_\varepsilon(x) := c_0 M_1\,\frac{e^{-|x|^2}}{|x|^2 + \varepsilon^2}\,(-x_2, x_1, 0) \in \mathcal{S}(\mathbb{R}^3) \subset \bigcap_{k \ge 0} H^k_\sigma(\mathbb{R}^3),$$
and to break axisymmetry completely, define the $90^\circ$-rotated average $\tilde{u}_\varepsilon(x) := \frac{1}{2} u_\varepsilon(x) + \frac{1}{2}\mathcal{R}_{\pi/2} u_\varepsilon(\mathcal{R}_{\pi/2}^T x) \in \mathcal{S}(\mathbb{R}^3)$ (where $\mathcal{R}_{\pi/2}$ swaps the $x_1$- and $x_3$-axes). Then:
1. **Exact divergence-free smoothness (`PROVED`):** $\operatorname{div} u_\varepsilon \equiv 0$ and $\operatorname{div} \tilde{u}_\varepsilon \equiv 0$ identically, with $u_\varepsilon, \tilde{u}_\varepsilon \in \mathcal{S}(\mathbb{R}^3)$.
2. **Exact pointwise envelope (`PROVED`, mechanized in Lean over `Int` as `ess_escape_pointwise_peak_algebra`):** Setting $r = |x|$, Lean proves the polynomial inequality for all $r, \varepsilon \in \mathbb{Z}$ (hence all real $r, \varepsilon > 0$ identically via $\mathbb{Z}[r,\varepsilon] \hookrightarrow \mathbb{R}[r,\varepsilon]$):
   $$\big(2r(r+\varepsilon) - (r^2+\varepsilon^2)\big)^2 \le 2(r^2+\varepsilon^2)^2 \;\Longleftrightarrow\; \frac{r(r+\varepsilon)}{r^2+\varepsilon^2} \le \frac{1+\sqrt{2}}{2} = \frac{1}{c_0}.$$
   Since $|(-x_2, x_1, 0)| \le r$ and $e^{-r^2} \le 1$, it follows that $|u_\varepsilon(x)| \le \frac{M_1}{\varepsilon + |x|}$ and $|\tilde{u}_\varepsilon(x)| \le \frac{M_1}{\varepsilon + |x|}$ everywhere on $\mathbb{R}^3$ for every $\varepsilon > 0$.
3. **Uniform kinetic energy with logarithmic $L^3$ blowup (`PROVED` + `COMPUTED`, checked in `verify_bundle.py` Stage 2):** Since $\frac{r^4}{(r^2+\varepsilon^2)^2} < 1$ for all $r \ge 0$ and $\varepsilon > 0$, the kinetic energy obeys the exact closed-form uniform upper bound
   $$\|u_\varepsilon\|_{L^2(\mathbb{R}^3)}^2 = \frac{8\pi}{3}(c_0 M_1)^2 \int_0^\infty \frac{r^4 e^{-2r^2}}{(r^2+\varepsilon^2)^2}\,dr < \frac{2\sqrt{2}\,\pi^{3/2}}{3}(c_0 M_1)^2 \le 62.952029 \qquad (M_1 = 209/50),$$
   whereas both the global and local $L^3$ cubes diverge logarithmically (with $e^{-3r^2} \ge \frac{97}{100}$ on $[0, 0.1]$ giving the exact analytic lower bound $\|u_\varepsilon\|_{L^3(B_{0.1}(0))}^3 \ge \frac{97}{100}\frac{3\pi^2}{8}(c_0 M_1)^3\big[\ln(1 + 10^{-2}/\varepsilon^2) - \frac{3}{2} + \frac{2}{1 + 10^{-2}/\varepsilon^2} - \frac{1}{2(1 + 10^{-2}/\varepsilon^2)^2}\big] \ge 4581.88$ at $\varepsilon = 10^{-8}$):
   $$\|u_\varepsilon\|_{L^3(\mathbb{R}^3)}^3 = \frac{3\pi^2}{4}(c_0 M_1)^3 \ln\!\left(\frac{1}{\varepsilon}\right) + O(1) \longrightarrow +\infty.$$
   Evaluating via the smooth change of variable $r = \varepsilon\sinh(t)$ (matching both Arb and `--exact-stdlib` identically to all printed digits at $M_1 = 209/50 = 4.1800$) gives:
   - Global $\|u_\varepsilon\|_{L^3(\mathbb{R}^3)}^3$: `264.11` ($\varepsilon = 10^{-1}$), `2342.86` ($\varepsilon = 10^{-4}$), `5173.78` ($\varepsilon = 10^{-8}$).
   - Local $\|u_\varepsilon\|_{L^3(B_{0.1}(0))}^3$: `10.27` ($\varepsilon = 10^{-1}$), `1888.10` ($\varepsilon = 10^{-4}$), `4719.02` ($\varepsilon = 10^{-8}$).
   - Kinetic energy $\|u_\varepsilon\|_{L^2(\mathbb{R}^3)}^2$: `43.620` ($\varepsilon = 10^{-1}$), `62.928` ($\varepsilon = 10^{-4}$), `62.952` ($\varepsilon = 10^{-8}$).

Therefore, neither global nor local Escauriaza–Seregin–Šverák (2003) [13] (nor Seregin 2012 [18]), nor NRS (1996) [10], nor Tsai (1998) [11] applies to the hypothesis of Theorem A.

### 2.3 Honest Comparison to Existing Type I Regularity Criteria (`CITED`)

- **Axisymmetric 3D (all $M_1 < \infty$):** Finite-time Type I blowup is already excluded unconditionally for every $M_1 < \infty$ in the axisymmetric class by Chen–Strain–Tsai–Yau (2008, 2009) [16], Koch–Nadirashvili–Seregin–Šverák (2009) [17], and Seregin–Šverák (2009) [12]. Theorem A's genuine setting is therefore **general non-axisymmetric 3D**.
- **Local small-constant weak-$L^3$ / Type I $\varepsilon$-regularity:** Under $|u(x, t)| \le \frac{M_1}{\sqrt{T-t} + |x-x_0|}$, one has $\|u(t)\|_{L^{3,\infty}} \lesssim M_1$ and $r^{-2}\iint_{Q_r} |u|^3 \lesssim M_1^3$. Local $\varepsilon$-regularity theorems — Caffarelli–Kohn–Nirenberg (1982) [6], Struwe (1988) [7], Takahashi (1990) [8], Kim–Kozono (2004, 2006) [14], Gustafson–Kang–Tsai (2007) [15], Phuc (2015) [19], Barker (2018) [21], and Barker–Prange (2020, 2021) [23] — guarantee regularity at $(x_0, T)$ under a purely **local** bound in a parabolic cylinder $Q_r(x_0, T)$, provided $M_1 < \varepsilon_0$ for a tiny, typically non-explicit constant $\varepsilon_0 \ll 1$.
- **Exact Tradeoff of Theorem A:** Theorem A requires the **global-in-space** envelope $|u(x, t)| \le \frac{209/50}{\sqrt{T-t} + |x-x_0|}$ on all of $\mathbb{R}^3 \times [t_0, T)$, trading localization for a large, explicit, $O(1)$, machine-checked rational constant `209/50 = 4.1800` via an elementary pressure-free weighted-curl energy inequality without compactness arguments or Carleman estimates.

---

## 3. Theorem A (`PROVED`): Physical-Space Finite-Time Type I Blowup Exclusion at `209/50 = 4.1800`

### 3.1 Exact Theorem Statement and Normalization

**Theorem A (`PROVED`).** *Let $u \in C([0, T); H^1_\sigma(\mathbb{R}^3))$ be a smooth finite-energy solution of the unforced 3D incompressible Navier–Stokes equations*
$$\partial_t u + (u\cdot\nabla)u - \Delta u + \nabla p = 0, \qquad \operatorname{div} u = 0 \qquad \text{on } \mathbb{R}^3 \times (0, T),$$
*without assuming symmetry, self-similarity, periodicity, or a uniform-in-$t$ $L^3(\mathbb{R}^3)$ bound. Suppose there exist $x_0 \in \mathbb{R}^3$ and $t_0 \in (0, T)$ such that*
$$|u(x, t)| \le \frac{209/50}{\sqrt{T - t} + |x - x_0|} \qquad \text{for all } x \in \mathbb{R}^3,\; t \in [t_0, T).$$
*Then $u \in L^4([t_0, T]; L^6(\mathbb{R}^3))$ and $u$ extends smoothly past $t = T$.*

**Exact Rescaling Normalization:** With drift coefficient $a = \frac{1}{2}$ in $G_{\mathrm{lin}}(U) := -\Delta U + \frac{1}{2}(y\cdot\nabla U + U)$, the exact self-similar rescaling is $\lambda(t) = \sqrt{2a(T-t)} = \sqrt{T-t}$ (since $-\lambda\lambda' = \frac{1}{2}$):
$$y := \frac{x - x_0}{\sqrt{T - t}}, \qquad s := -\ln(T - t), \qquad u(x, t) = \frac{1}{\sqrt{T - t}}\,U(y, s).$$
Under this normalization, $|U(y, s)| \le \frac{M_1}{1 + |y|}$ is identically equivalent to $|u(x, t)| \le \frac{M_1}{\sqrt{T-t} + |x - x_0|}$ (denominator $\sqrt{T - t}$, never with a factor of $2$ inside the radical).

### 3.2 Poloidal–Toroidal $O(3)$ Decomposition and Exact 3D Sphere Identities

By parabolic smoothing for classical finite-energy Navier–Stokes solutions, $u \in C^\infty([t_0, t_1]; H^k_\sigma(\mathbb{R}^3))$ for every compact $[t_0, t_1] \subset (0, T)$ and every $k \ge 0$ (`CITED`, [1, 4]). At each fixed $t \in [t_0, T)$, translating $x_0$ to the origin, $U(\cdot, s)$ admits a unique $L^2(\mathbb{R}^3)$-orthogonal and sphere-by-sphere $L^2(S^2_r)$-orthogonal vector-spherical-harmonic (VSH) expansion with zero $\ell = 0$ mode:
$$U(y) = \sum_{\ell=1}^\infty \sum_{m=-\ell}^\ell \Big(\mathbf{T}_{\ell,m}[u_{\ell,m}] + \mathbf{P}_{\ell,m}[v_{\ell,m}]\Big),$$
where $\{Y_{\ell,m}\}$ are $L^2(S^2)$-orthonormal real spherical harmonics satisfying $\Delta_{S^2} Y_{\ell,m} = -L Y_{\ell,m}$ with $L := \ell(\ell+1) \ge 2$, and for any smooth radial scalar potential $f(r)$ (denoting $H_\ell f := -f'' + \frac{L}{r^2} f$):
$$\mathbf{T}_{\ell,m}[f] := \frac{f(r)}{r}\,\hat{y}\times\nabla_{S^2} Y_{\ell,m}, \qquad \mathbf{P}_{\ell,m}[f] := \mathrm{curl}\big(\mathbf{T}_{\ell,m}[f]\big) = \frac{L f(r)}{r^2} Y_{\ell,m}\hat{y} + \frac{f'(r)}{r}\nabla_{S^2} Y_{\ell,m}.$$
Because $\mathbf{T}_{\ell,\cdot}$ and $\mathbf{P}_{\ell,\cdot}$ carry inequivalent $O(3)$ representations (inversion parity $(-1)^{\ell+1}$ versus $(-1)^\ell$), Schur's lemma enforces exact sphere-by-sphere orthogonality of $|\omega|^2$, $|W_{\mathrm{mod}}(U)|^2$, $|\Delta U|^2$, and $|S(U)|_F^2$ across all $(\mathbf{T}/\mathbf{P}, \ell, m)$ at every fixed $r > 0$.

On the mode-adaptive multiplier $W_{\mathrm{mod}}$ defined channel-by-channel by
$$W_{\mathrm{mod}}(\mathbf{P}_1[u]) := \mathrm{curl}\big(w_{P_1}(r)\,\omega(\mathbf{P}_1[u])\big), \qquad W_{\mathrm{mod}}(\mathbf{P}_2[u]) := \mathrm{curl}\big(w_{P_2}(r)\,\omega(\mathbf{P}_2[u])\big),$$
$$W_{\mathrm{mod}}(\mathbf{T}_1[u]) := \mathrm{curl}\big(w_{T_1}(r)\,\omega(\mathbf{T}_1[u]) + \psi_{T_1}(r)\,\omega_r(\mathbf{T}_1[u])\hat{y}\big),$$
$$W_{\mathrm{mod}}(\mathbf{T}_\ell[u]) := \mathrm{curl}\big(w_{\mathrm{BG}}(r)\,\omega(\mathbf{T}_\ell[u])\big)\; (\ell \ge 2), \qquad W_{\mathrm{mod}}(\mathbf{P}_\ell[u]) := \mathrm{curl}\big(w_{\mathrm{BG}}(r)\,\omega(\mathbf{P}_\ell[u])\big)\; (\ell \ge 3),$$
every output is a curl, so $\operatorname{div} W_{\mathrm{mod}}(U) \equiv 0$ (zero pressure term). Sharing one positive radial Young weight $\eta(r)$ across all channels preserves sphere-by-sphere orthogonality identically (`mode_adaptive_sphere_orthogonality` in Lean). Direct spherical vector calculus yields the exact sphere-integrated identities (independent of $m$, with every formula checked symbolically in 3D spherical coordinates):

- **Toroidal channel $\mathbf{T}_{\ell,m}[u]$** (vorticity $\omega = \mathbf{P}_{\ell,m}[u] = \frac{L u}{r^2} Y\hat{y} + \frac{u'}{r}\nabla_{S^2} Y$, $-\Delta \mathbf{T}[u] = \mathbf{T}[H_\ell u]$, and $W_{\mathrm{mod}}(\mathbf{T}[u]) = \mathbf{T}[W_{\mathrm{rad},k}(u)]$ where $W_{\mathrm{rad},k}(u) := w_k H_\ell u - w_k' u' + \psi_k \frac{L u}{r^2}$):
  $$\frac{1}{L}\int_{S^2_r} |\omega_\perp|^2 r^2 d\Omega = (u')^2, \qquad \frac{1}{L}\int_{S^2_r} \omega_r^2 r^2 d\Omega = L\left(\frac{u}{r}\right)^2, \qquad \frac{1}{L}\int_{S^2_r} |\Delta \mathbf{T}|^2 r^2 d\Omega = (H_\ell u)^2,$$
  $$\frac{1}{L}\int_{S^2_r} |S(\mathbf{T})|_F^2 r^2 d\Omega = \frac{1}{2}\left(u' - \frac{2u}{r}\right)^2 + \frac{1}{2}(L - 2)\left(\frac{u}{r}\right)^2,$$
  $$\frac{1}{L}\int_{S^2_r} (-\Delta \mathbf{T})\cdot W_{\mathrm{mod}}(\mathbf{T})\,r^2 d\Omega = (H_\ell u)\,W_{\mathrm{rad},k}(u), \qquad \frac{1}{L}\int_{S^2_r} |W_{\mathrm{mod}}(\mathbf{T})|^2 r^2 d\Omega = W_{\mathrm{rad},k}(u)^2.$$
- **Poloidal channel $\mathbf{P}_{\ell,m}[u]$** (vorticity $\omega = \mathbf{T}_{\ell,m}[v_\ell]$ with $v_\ell := H_\ell u = -u'' + \frac{L u}{r^2}$ so $\omega_r \equiv 0$, $-\Delta \mathbf{P}[u] = \mathbf{P}[v_\ell]$, and $W_{\mathrm{mod}}(\mathbf{P}[u]) = \mathbf{P}[w_k v_\ell]$):
  $$\frac{1}{L}\int_{S^2_r} |\omega|^2 r^2 d\Omega = v_\ell^2, \qquad \frac{1}{L}\int_{S^2_r} |\Delta \mathbf{P}|^2 r^2 d\Omega = (v_\ell')^2 + L\left(\frac{v_\ell}{r}\right)^2,$$
  $$\frac{1}{L}\int_{S^2_r} |S(\mathbf{P})|_F^2 r^2 d\Omega = \left(u'' - \frac{u'}{r}\right)^2 + 2L\left(\frac{u'}{r} - \frac{2u}{r^2}\right)^2 + L(L - 2)\left(\frac{u}{r^2}\right)^2 - \frac{1}{2} v_\ell^2,$$
  $$\frac{1}{L}\int_{S^2_r} (-\Delta \mathbf{P})\cdot W_{\mathrm{mod}}(\mathbf{P})\,r^2 d\Omega = w_k\left((v_\ell')^2 + L\left(\frac{v_\ell}{r}\right)^2\right) + w_k' v_\ell v_\ell',$$
  $$\frac{1}{L}\int_{S^2_r} |W_{\mathrm{mod}}(\mathbf{P})|^2 r^2 d\Omega = w_k^2\left((v_\ell')^2 + L\left(\frac{v_\ell}{r}\right)^2\right) + 2 w_k w_k' v_\ell v_\ell' + (w_k')^2 v_\ell^2.$$
  On $\mathbf{P}_1$ ($L = 2$), $L(L-2) = 0$ and setting $q_0 := \frac{u'}{r} - \frac{2u}{r^2}$ gives $u'' - \frac{u'}{r} = -(q_0 + v_1)$ (`poloidal_P1_reduced_strain_identity`), reducing the strain density to $\frac{1}{2}\int_{S^2_r} |S(\mathbf{P}_1)|_F^2 r^2 d\Omega = 5 q_0^2 + 2 q_0 v_1 + \frac{1}{2} v_1^2$.

### 3.3 Exact Rational Weights and 2,000-Interval 256-Bit Arb Ellipticity

Set $\theta = \frac{7}{10} \in [0, \frac{3}{4}]$, $a = 2\theta = \frac{7}{5}$, $b = 1 - \theta = \frac{3}{10}$, $M_A = \frac{209}{50} = 4.1800$, and $\varepsilon_D = \varepsilon_E = \frac{1}{10000}$. Define ($s := \frac{1}{1+r} \in [0, 1]$):

| Weight | Exact Rational Formula on $r \in [0, \infty)$ | 256-Bit Arb Enclosure (2,000 Gap-Free Subintervals) | Lean 4.34.1 Positivity Theorems (`r : Int`, `0 <= r`) |
|---|---|---|---|
| **Shared $\eta(r)$** | $\displaystyle \left(\frac{1}{2} + \frac{3}{10(1+r)}\right)\frac{1 + r^2/80}{1 + r^2/500}$ | $\eta(r) \in [0.621309,\; 3.128442] \subset (\tfrac{1}{2}, 4)$ | `eta_minus_half_nonneg`, `four_minus_eta_nonneg` |
| **$\mathbf{P}_1$ weight $w_{P_1}(r)$** | $\displaystyle \frac{3}{50} - \frac{54}{25(1+r)} + \frac{29}{25(1+r)^2} + \frac{43}{25}\frac{16}{16 + r^2}$ | $w_{P_1} \in [0.020647,\; 0.898671] \subset (0, \tfrac{7}{5}]$, $c_{P_1} = 1-\eta w_{P_1} \in [0.375117,\; 0.968215]$ | `c_P1_minus_twentieth_nonneg`, `seven_fifths_minus_w_P1_nonneg` |
| **$\mathbf{P}_2$ weight $w_{P_2}(r)$** | $\displaystyle \frac{2}{25} - \frac{21}{100(1+r)} - \frac{17}{25(1+r)^2} + \frac{121}{100}\frac{40}{40 + r^2}$ | $w_{P_2} \in [0.079633,\; 1.040549] \subset (0, \tfrac{7}{5}]$, $c_{P_2} = 1-\eta w_{P_2} \in [0.342732,\; 0.752963]$ | `c_P2_minus_twentieth_nonneg`, `seven_fifths_minus_w_P2_nonneg` |
| **$\mathbf{T}_1$ pair $(c_{T_1}, \psi_{T_1})$** | $\displaystyle c_{T_1} = \frac{11}{100} + \frac{9}{100(1+r)} - \frac{1}{25(1+r)^2}$, $w_{T_1} = \frac{1-c_{T_1}}{\eta}$, $\psi_{T_1} = -\frac{9r^2}{10(3+r^2)}w_{T_1}$ | $w_{T_1} \in [0.284457,\; 1.395842] \subset (0, \tfrac{7}{5}]$, $c_{T_1} \in [0.109999,\; 0.160021]$, $1+\phi_{T_1} \ge \frac{1}{10}$ | `c_T1_minus_tenth_nonneg`, `one_plus_phi_T1_minus_tenth_nonneg`, `seven_fifths_minus_w_T1_nonneg` |
| **Background tail $c_{\mathrm{BG}}$** | $\displaystyle c_{\mathrm{BG}} = \frac{1}{2} - \frac{3}{10(1+r)}$, $w_{\mathrm{BG}} = \frac{1-c_{\mathrm{BG}}}{\eta}$, $\psi_{\mathrm{BG}} = 0$ | $w_{\mathrm{BG}} \in [0.159838,\; 1.001025] \subset (0, \tfrac{7}{5}]$, $c_{\mathrm{BG}} \in [0.199999,\; 0.500001]$ | `c_BG_minus_tenth_nonneg`, `seven_fifths_minus_w_BG_nonneg` |

Combining the per-channel lower and upper enclosures with $1 + \phi_{T_1}(r) \ge \frac{1}{10}$ and $\psi_{T_1}(r) \le 0$ gives the certified global coercive enstrophy equivalence on all of $H^1_\sigma(\mathbb{R}^3)$:
$$0.020647\,E(s) \;\le\; E_{\mathrm{mod}}(t) \;\le\; 1.395842\,E(s) \;<\; \frac{7}{5}\,E(s), \qquad E(s) := \|\omega_U(\cdot, s)\|_{L^2(\mathbb{R}^3)}^2 = (T - t)^{1/2}\,\|\nabla u(\cdot, t)\|_{L^2(\mathbb{R}^3)}^2.$$

### 3.4 Complete Step-by-Step PDE-to-Matrix Energy Identity and 9-Block Matrix-SOS Proof

**Step 1: Direct Physical-Time Evolution of $E_{\mathrm{mod}}(t)$ (Bypassing $y\cdot\nabla U \in L^2$).** Define $E_{\mathrm{mod}}(t)$ directly in physical coordinates on $[t_0, T)$ (with $x_0 = 0$):
$$E_{\mathrm{mod}}(t) := (T - t)^{1/2}\sum_{\ell=1}^\infty \sum_{m=-\ell}^\ell \int_{\mathbb{R}^3}\left[w_{k(\ell)}\!\left(\frac{|x|}{\sqrt{T-t}}\right)|\omega_{\perp,\ell,m}(x, t)|^2 + \big(w_{k(\ell)} + \psi_{k(\ell)}\big)\!\left(\frac{|x|}{\sqrt{T-t}}\right)\omega_{r,\ell,m}(x, t)^2\right]dx.$$
On any compact subinterval $[t_0, t_1] \subset (0, T)$, $u \in C^\infty([t_0, t_1]; H^k_\sigma(\mathbb{R}^3))$ for all $k \ge 0$, so $|\omega|^2 \in L^1(\mathbb{R}^3)$ and $\partial_t u \in L^2_\sigma(\mathbb{R}^3)$. Differentiating the smooth time-dependent weight gives, with $r := |x|/\sqrt{T-t}$,
$$(T - t)^{1/2}\,\partial_t\!\left[(T - t)^{1/2}\,w_k\!\left(\frac{|x|}{\sqrt{T-t}}\right)\right] = -\frac{1}{2}\Big(w_k(r) - r w_k'(r)\Big).$$
For every channel $k \in \{P_1, P_2, T_1, \mathrm{BG}\}$, $w_k(r) - r w_k'(r)$ (and $\psi_{T_1}(r) - r\psi_{T_1}'(r)$) is $C^\infty$ and uniformly bounded on $[0, \infty)$ with exact finite limits checked algebraically in `verify_bundle.py` Stage 2 (`P1: 39/50 -> 3/50`, `P2: 2/5 -> 2/25`, `T1: 21/20 -> 178/625`, `BG: 1 -> 4/25`, `psi_T1: 0 -> -801/3125`). Dominated convergence therefore justifies differentiating under the integral sign with **zero integration by parts of $y\cdot\nabla U$ at infinity**. Integrating the $\partial_t\omega = \mathrm{curl}\,\partial_t u$ term by parts in $x$ against $w_k \omega_\perp + (w_k + \psi_k)\omega_r\hat{x}$ yields $2(T-t)^{1/2}\langle W_{\mathrm{mod},x}(u), \partial_t u\rangle_{L^2_x}$, where $\partial_t u = \Delta_x u - (u\cdot\nabla_x)u - \nabla_x p$ and the pressure drops out identically since $\operatorname{div}_x W_{\mathrm{mod},x}(u) \equiv 0$. Changing variables to $y = x/\sqrt{T-t}$, $U(y, s) = \sqrt{T-t}\,u(x, t)$ (under which $W_{\mathrm{mod},x}(u) = (T-t)^{-3/2} W_{\mathrm{mod}}(U)$ and $dx = (T-t)^{3/2} dy$) and multiplying by $\frac{1}{2}(T-t)$ gives the exact evolution identity:
$$\frac{1}{2}(T - t)\frac{d}{dt} E_{\mathrm{mod}}(t) = -\langle -\Delta U,\, W_{\mathrm{mod}}(U)\rangle_{L^2} - \frac{1}{4}\sum_{\ell,m}\int_{\mathbb{R}^3}\Big[(w_k - r w_k')|\omega_{U,\perp}|^2 + \big(w_k+\psi_k - r(w_k'+\psi_k')\big)\omega_{U,r}^2\Big]\,dy - \langle (U\cdot\nabla)U,\, W_{\mathrm{mod}}(U)\rangle_{L^2}.$$
*(Remark on self-similar form: for fields in $\mathcal{D}(G_{\mathrm{lin}})$, the drift pairing $\langle \frac{1}{2}(y\cdot\nabla U + U), W_{\mathrm{mod}}(U)\rangle_{L^2}$ equals the exact same $\frac{1}{4}\int[\cdots]\,dy$ bulk integral after radial integration by parts with explicit boundary fluxes $F_{\mathrm{drift},T} = L\big(-\frac{1}{4} r w_k (u')^2 + \frac{1}{4} L(w_k+\psi_k)\frac{u^2}{r}\big)$ and $F_{\mathrm{drift},P} = L\big(\frac{1}{4} r w_k v_\ell^2 + \frac{1}{2} r w_k v_\ell u''\big)$; differentiating $E_{\mathrm{mod}}(t)$ directly in physical time obtains this exact bulk term without assuming $y\cdot\nabla U \in L^2$.)*

**Step 2: Nonlinear Term Bound via $A_\theta$, Pareto Branch I, Envelope $|U| \le M_A/(1+r)$, and Young's Inequality with $\eta(r)$.** Since $\operatorname{div} U = 0$, the exact vector calculus identities $2 S(U)U = (U\cdot\nabla)U + \frac{1}{2}\nabla|U|^2$ and $\omega \times U = (U\cdot\nabla)U - \frac{1}{2}\nabla|U|^2$ give, for every $\theta \in [0, 1]$,
$$(U\cdot\nabla)U = A_\theta(U)U - \left(\theta - \frac{1}{2}\right)\nabla|U|^2, \qquad A_\theta(U) := 2\theta S(U) + (1 - \theta)\,\omega\times(\cdot).$$
Because $\operatorname{div} W_{\mathrm{mod}}(U) \equiv 0$, the gradient term integrates to zero against $W_{\mathrm{mod}}(U)$. Decomposing $S\hat{e} = \alpha\hat{e} + \beta\hat{e}_\perp$ for $\hat{e} = U/|U|$ and using $\mathrm{tr}\,S = 0 \implies |S|_F^2 \ge \frac{3}{2}\alpha^2 + 2\beta^2$ gives the exact Branch I Pareto dominance (`pareto_branch1_general_dom` and `pareto_theta_7_10_dom` in Lean) at $\theta = \frac{7}{10}$ ($a = \frac{7}{5}$, $b = \frac{3}{10}$):
$$|A_{7/10}(U)U|^2 \;\le\; |U|^2\left(\frac{7}{5}|S(U)|_F^2 + \frac{3}{10}|\omega(U)|^2\right) \;\le\; \frac{M_A^2}{(1+r)^2}\left(\frac{7}{5}|S(U)|_F^2 + \frac{3}{10}|\omega(U)|^2\right), \qquad M_A = \frac{209}{50}.$$
Applying weighted Young's inequality with $\eta(r) > 0$ pointwise in $y$,
$$\big|\langle A_{7/10}(U)U,\, W_{\mathrm{mod}}(U)\rangle_{L^2}\big| \;\le\; \int_{\mathbb{R}^3} \eta(r)\,|W_{\mathrm{mod}}(U)|^2\,dy + \frac{M_A^2}{4}\int_{\mathbb{R}^3}\frac{\frac{7}{5}|S(U)|_F^2 + \frac{3}{10}|\omega(U)|^2}{\eta(r)(1+r)^2}\,dy.$$

**Step 3: Exact Unweighted Palinstrophy $D(s)$ and Enstrophy $E(s)$ Margin.** Define the unweighted rescaled palinstrophy and enstrophy (noting $\|\nabla\omega_U\|_{L^2}^2 = \|\Delta U\|_{L^2}^2$ by Plancherel since $\operatorname{div} U = 0$):
$$D(s) := \|\nabla\omega_U(\cdot, s)\|_{L^2(\mathbb{R}^3)}^2 = \|\Delta U(\cdot, s)\|_{L^2(\mathbb{R}^3)}^2, \qquad E(s) := \|\omega_U(\cdot, s)\|_{L^2(\mathbb{R}^3)}^2 = (T-t)^{1/2}\|\nabla u(\cdot, t)\|_{L^2(\mathbb{R}^3)}^2.$$
Substituting Step 2 into Step 1 and subtracting $\varepsilon_D D(s) + \varepsilon_E E(s)$ with $\varepsilon_D = \varepsilon_E = \frac{1}{10000}$ decomposes the total excess across all $(\mathbf{T}/\mathbf{P}, \ell, m)$ as $\sum_{\ell,m} L \int_0^\infty \mathcal{I}_k(r)\,dr$, where showing $\int_0^\infty \mathcal{I}_k(r)\,dr \ge 0$ on every channel proves
$$\frac{1}{2}(T - t)\frac{d}{dt} E_{\mathrm{mod}}(t) \;\le\; -\frac{1}{10000}\Big(D(s) + E(s)\Big).$$

**Step 4: Exact Channel Excess Densities $\mathcal{I}_k(r)$, Radial Fluxes $F_k(r)$, Jet Vectors $Z_k(r)$, and Assembly of $M_{\mathrm{int}}(r)$.** Set $s := \frac{1}{1+r}$, $\omega_s := \frac{r}{1+r}$, and $c_k := 1 - \eta w_k$. Every radial flux coefficient $B_j(s) = \sum_{n=0}^{d_s} \frac{c_{j,n}}{\mathrm{den}}\,T_n(2s - 1)$ is an explicit rational polynomial in $s \in [0, 1]$ stored in `certs/cert_theorem_A_Wmod.json` under `"fluxes"`. Using the exact 3D sphere identities from Section 3.2:

1. **Toroidal $\mathbf{T}_1$ ($\ell = 1, L = 2$, $3\times 3$, $\deg 26$):** With $H_1 u = -u'' + \frac{2u}{r^2}$ and $W_1 = w_{T_1} H_1 u - w_{T_1}' u' + \frac{2\psi_{T_1} u}{r^2}$,
   $$\mathcal{I}_{T_1} = H_1 u\,W_1 - \eta W_1^2 + \frac{1}{4}(w_{T_1} - r w_{T_1}')(u')^2 + \frac{1}{2}\big(w_{T_1}+\psi_{T_1} - r(w_{T_1}'+\psi_{T_1}')\big)\!\left(\frac{u}{r}\right)^2 - \varepsilon_D(H_1 u)^2 - \varepsilon_E\Big((u')^2 + 2\left(\frac{u}{r}\right)^2\Big) - \frac{M_A^2 s^2}{4\eta}\left[\frac{a}{2}\left(u' - \frac{2u}{r}\right)^2 + b\Big((u')^2 + 2\left(\frac{u}{r}\right)^2\Big)\right],$$
   $$F_{T_1}(r) := \frac{B_0(s)}{r}\left(\frac{u}{r}\right)^2 + 2\frac{B_1(s)}{r}\left(\frac{u}{r}\right)u' + B_2(s)(u')^2, \qquad Z_{T_1} := \left(\frac{u}{r\omega_s},\; \frac{u'}{\omega_s},\; u''\right)^T.$$
   Differentiating $F_{T_1}$ gives the exact identity $\mathcal{I}_{T_1} - F_{T_1}' \equiv Z_{T_1}^T (Q_{T_1} - P_{T_1}) Z_{T_1}$, where $Q_{T_1}(r)$ collects the algebraic coefficients of $\mathcal{I}_{T_1}$ in the basis $Z_{T_1}$ and
   $$P_{T_1} = \begin{pmatrix} s\omega_s B_0' - 3 s^2 B_0 & s\omega_s B_1' + s^2(B_0 - 2B_1) & s B_1 \\ s\omega_s B_1' + s^2(B_0 - 2B_1) & \omega_s^2 B_2' + 2 s^2 B_1 & \omega_s B_2 \\ s B_1 & \omega_s B_2 & 0 \end{pmatrix}.$$
2. **Poloidal $\mathbf{P}_1$ ($\ell = 1, L = 2$, reduced $3\times 3$, $\deg 24$):** With $v_1 = -u'' + \frac{2u}{r^2}$ and $q_0 = \frac{u'}{r} - \frac{2u}{r^2}$ (noting $q_0' = -\frac{v_1}{r} - \frac{3 q_0}{r}$):
   $$\mathcal{I}_{P_1} = (c_{P_1} w_{P_1} - \varepsilon_D)\left((v_1')^2 + 2\left(\frac{v_1}{r}\right)^2\right) + (2 c_{P_1} - 1) w_{P_1}' v_1 v_1' + \left(-\eta(w_{P_1}')^2 + \frac{1}{4}(w_{P_1} - r w_{P_1}') - \varepsilon_E\right)v_1^2 - \frac{M_A^2 s^2}{4\eta}\left(5 a q_0^2 + 2 a q_0 v_1 + \left(\frac{a}{2} + b\right)v_1^2\right),$$
   $$F_{P_1}(r) := \frac{B_0(s)}{r} q_0^2 + 2\frac{B_1(s)}{r} q_0 v_1 + B_2(s) v_1^2, \qquad Z_{P_1} := \left(\frac{q_0}{r},\; \frac{v_1}{\omega_s},\; v_1'\right)^T,$$
   yielding $\mathcal{I}_{P_1} - F_{P_1}' \equiv Z_{P_1}^T(Q_{P_1} - P_{P_1}) Z_{P_1}$ with
   $$P_{P_1} = \begin{pmatrix} r B_0' - 7 B_0 & \omega_s B_1' - s(B_0 + 4 B_1) & B_1 \\ \omega_s B_1' - s(B_0 + 4 B_1) & \omega_s^2 B_2' - 2 s^2 B_1 & \omega_s B_2 \\ B_1 & \omega_s B_2 & 0 \end{pmatrix}.$$
3. **Poloidal $\mathbf{P}_2$ ($\ell = 2, L = 6$, $4\times 4$, $\deg 24$):** With $v_2 = -u'' + \frac{6u}{r^2}$, $Y_2 := (\frac{u}{r^2}, \frac{u'}{r}, v_2)^T$ obeying $Y_2' = D_Y X_2$ for $X_2 = (Y_2^T, v_2')^T$, symmetric $3\times 3$ flux matrix $P_{\mathrm{raw},ij} = B_{ij}(s)/r$ ($(i,j) \ne (2,2)$) and $P_{\mathrm{raw},22} = B_{22}(s)$, scaling $D_{\mathrm{full}} = \mathrm{diag}(r, r, \omega_s, 1)$, and balance $S_{\mathrm{bal}} = \mathrm{diag}(\frac{1}{4}, \frac{1}{4}, 1, 1)$:
   $$F_{P_2}(r) := Y_2^T P_{\mathrm{raw}}(r) Y_2, \qquad Z_{P_2} := S_{\mathrm{bal}}^{-1} D_{\mathrm{full}}^{-1} X_2 = \left(\frac{4u}{r^3},\; \frac{4u'}{r^2},\; \frac{v_2}{\omega_s},\; v_2'\right)^T,$$
   yielding $\mathcal{I}_{P_2} - F_{P_2}' \equiv Z_{P_2}^T S_{\mathrm{bal}}(Q_{P_2} - P_{P_2}) S_{\mathrm{bal}} Z_{P_2}$.
4. **Toroidal Infinite Tail $\mathbf{T}_\ell$ (all $\ell \ge 2$, $L = 6 + \delta$, $\delta \ge 0$):** Using background weight $(w_{\mathrm{BG}}, c_{\mathrm{BG}}, \psi_{\mathrm{BG}} = 0)$, $c_w := c_{\mathrm{BG}} w_{\mathrm{BG}} - \varepsilon_D$, and $\delta$-linear flux $F_{T,\delta}(r) = \frac{B_{0,0} + \delta B_{0,1}}{r}(\frac{u}{r})^2 + 2\frac{B_{1,0} - \delta c_w}{r}(\frac{u}{r}) u' + B_{2,0}(u')^2$, the exact parametric identity splits quadratically in $\delta \ge 0$ with $Z_{T,0} = (\frac{u}{r\omega_s}, \frac{u'}{\omega_s}, u'')^T$, $Z_{T,1} = (\frac{u}{r\omega_s}, \frac{s u'}{\omega_s})^T$, and $Z_{T,2} = \frac{s u}{r\omega_s}$:
   $$\mathcal{I}_{T,6+\delta} - F_{T,\delta}' \;\equiv\; Z_{T,0}^T M_{\mathrm{rat},T0} Z_{T,0} + \delta\,Z_{T,1}^T M_{\mathrm{rat},T1} Z_{T,1} + \delta^2\,c_w(r)\,Z_{T,2}^2.$$
5. **Poloidal Infinite Tail $\mathbf{P}_\ell$ (all $\ell \ge 3$, $L = 12 + \delta$, $\delta \ge 0$):** With $Y_\ell = (\frac{u}{r^2}, \frac{u'}{r}, v_\ell)^T$, flux $F_{P,\delta}(r) = Y_\ell^T\big(P_{\mathrm{raw},0} + \delta P_{\mathrm{raw},1}\big)Y_\ell$ (where $P_{\mathrm{raw},1}$ has nonzero entries $(0,0) = B_{00,1}/r$ and $(0,1) = (1,0) = B_{01,1}/r$), and $Z_{P,0} = (\frac{u}{r^3}, \frac{u'}{r^2}, \frac{v_\ell}{\omega_s}, v_\ell')^T$, $Z_{P,1} = (\frac{u}{r^3}, \frac{u'}{r^2}, \frac{s v_\ell}{\omega_s})^T$, $Z_{P,2} = \frac{u}{r^3}$:
   $$\mathcal{I}_{P,12+\delta} - F_{P,\delta}' \;\equiv\; Z_{P,0}^T M_{\mathrm{rat},P0} Z_{P,0} + \delta\,Z_{P,1}^T M_{\mathrm{rat},P1} Z_{P,1} + \delta^2\,M_{\mathrm{rat},P2}\,Z_{P,2}^2.$$

**Clearing Positive Denominators to $M_{\mathrm{int}}(r) \in \mathbb{Z}[r]^{m\times m}$:** Every entry of $M_{\mathrm{rat},k}(r)$ has denominator dividing a product of the strictly positive polynomials on $[0, \infty)$,
$$f_1 = 1 + r, \quad f_2 = 8 + 5r, \quad f_3 = 80 + r^2, \quad f_4 = 500 + r^2, \quad f_{\mathrm{ch}} \in \{3 + r^2,\; 16 + r^2,\; 40 + r^2\}$$
(every intermediate $1/r$ factor cancels identically). Multiplying $M_{\mathrm{rat},k}(r)$ by its minimal positive polynomial common denominator (plus one factor $(1+r)$ whenever the resulting maximum degree in $r$ is odd), clearing rational coefficients by $\mathrm{lcm}_d$, and dividing by the global integer content $g_{\mathrm{all}}$ produces the exact symmetric integer polynomial matrix $M_{\mathrm{int},k}(r) \in \mathbb{Z}[r]^{m\times m}$. **Stage 1A of `scripts/verify_bundle.py` performs this entire symbolic construction from scratch in exact `fractions.Fraction` arithmetic and verifies bit-for-bit equality against BOTH `certs/cert_theorem_A_Wmod.json` AND every literal `mat_ThmA_*` in `lean/NSType1Cert418.lean`.**

**Boundary Flux Vanishing ($r \to 0^+$ and Along a Sequence $R_n \to \infty$):** For any smooth field $u(\cdot, t) \in H^3_\sigma(\mathbb{R}^3)$ at fixed $t \in [t_0, T)$:
- *At $r \to 0^+$:* Smoothness at the origin forces $u(r) = c_{\ell+1} r^{\ell+1} + c_{\ell+3} r^{\ell+3} + O(r^{\ell+5})$ for every $\ell \ge 1$. Direct series expansion yields $F_{T_1}(r) = O(r)$, $F_{P_1}(r) = O(r^3)$ (since $q_0 = 2 c_4 r^2 + O(r^4)$ and $v_1 = -10 c_4 r^2 + O(r^4)$), $F_{P_2}(r) = O(r)$, $F_{T,\ell\ge 2}(r) = O(r^{2\ell-1})$, and $F_{P,\ell\ge 3}(r) = O(r^{2\ell-3})$, so $\lim_{r\to 0^+} F_k(r) = 0$ on every channel.
- *As $r \to \infty$:* Every flux coefficient $B_j(s)$ is uniformly bounded on $[0, \infty)$ ($|B_j(s)| \le C_k$), and on $[1, \infty)$ we have $1/r \le 1$, while $u/r, u', u/r^2, q_0, v_\ell \in L^2([1, \infty), dr)$ from $u(\cdot, t) \in H^3_\sigma(\mathbb{R}^3)$. Consequently, $F_k \in L^1([1, \infty), dr)$ on every channel, so $\liminf_{R\to\infty}|F_k(R)| = 0$: there exists a sequence $R_n \to \infty$ along which $F_k(R_n) \to 0$. Integrating $\mathcal{I}_k - F_k' \ge 0$ on $[\delta_n, R_n]$ with $\delta_n \to 0^+$ and $R_n \to \infty$ and applying Fatou's lemma / monotone convergence to the nonnegative excess yields $\int_0^\infty \mathcal{I}_k(r)\,dr \ge 0$.

Each cleared matrix $M_{\mathrm{int}}(r)$ obeys the exact big-integer Matrix-SOS certificate $K^2 M_{\mathrm{int}}(r) = \sum_a A_a(r) A_a(r)^T + r\sum_b B_b(r) B_b(r)^T + \sum_k r^k D_k$ where every $D_k$ is symmetric and strictly diagonally dominant:

| Theorem A Block | Channel / Coverage | Matrix Size & Degree | Scale $K$ | Factors $(n_A, n_B)$ | Symbolic Rebuild Err | Exact Big-Int SOS Err | Exact $\min \mathrm{DD}(D_k)$ | Lean 4.34.1 Theorem |
|---|---|---|---:|---:|---:|---:|---:|---|
| `T1` | $\ell = 1$ toroidal | $3\times 3$, $\deg 26$ | `1` | `(42, 39)` | `0` | `0` | `4,090,933` | `thmA_T1_psd` |
| `P1` | $\ell = 1$ poloidal (reduced) | $3\times 3$, $\deg 24$ | `1` | `(38, 35)` | `0` | `0` | `61,424` | `thmA_P1_psd` |
| `P2` | $\ell = 2$ poloidal | $4\times 4$, $\deg 24$ | `2` | `(52, 48)` | `0` | `0` | `349,700` | `thmA_P2_psd` |
| `Ttail_M0` | $\ell \ge 2$ toroidal ($\delta^0$) | $3\times 3$, $\deg 18$ | `1` | `(29, 27)` | `0` | `0` | `549,158` | `thmA_Ttail_M0_psd` |
| `Ttail_M1` | $\ell \ge 2$ toroidal ($\delta^1$) | $2\times 2$, $\deg 14$ | `1` | `(16, 14)` | `0` | `0` | `34,359` | `thmA_Ttail_M1_psd` |
| `Ttail_M2` | $\ell \ge 2$ toroidal ($\delta^2$) | $1\times 1$, $\deg 4$ | `1` | `(0, 0)` | `0` | `0` | `799` | `thmA_Ttail_M2_psd` |
| `Ptail_M0` | $\ell \ge 3$ poloidal ($\delta^0$) | $4\times 4$, $\deg 18$ | `2` | `(40, 36)` | `0` | `0` | `1,256,352` | `thmA_Ptail_M0_psd` |
| `Ptail_M1` | $\ell \ge 3$ poloidal ($\delta^1$) | $3\times 3$, $\deg 10$ | `1` | `(18, 15)` | `0` | `0` | `173,957` | `thmA_Ptail_M1_psd` |
| `Ptail_M2` | $\ell \ge 3$ poloidal ($\delta^2$) | $1\times 1$, $\deg 8$ | `1` | `(4, 3)` | `0` | `0` | `6,687,889` | `thmA_Ptail_M2_psd` |

Infinite-tail corollaries `thmA_Ttail_all_l_ge_2` (all $\ell \ge 2$ toroidal, $\delta = L - 6 \ge 0$) and `thmA_Ptail_all_l_ge_3` (all $\ell \ge 3$ poloidal, $\delta = L - 12 \ge 0$) close all harmonics simultaneously with zero mode truncation. Combining $\frac{1}{2}(T-t)\frac{d}{dt} E_{\mathrm{mod}}(t) \le -\frac{1}{10000}(D(s) + E(s))$ with the certified global upper bound $E_{\mathrm{mod}}(t) \le 1.395842\,E(s) \le \frac{7}{5}\,E(s)$ (Section 3.3, implying $E(s) \ge \frac{5}{7}\,E_{\mathrm{mod}}(t)$) yields, for every $t \in [t_0, T)$,
$$\frac{1}{2}(T - t)\frac{d}{dt} E_{\mathrm{mod}}(t) \;\le\; -\frac{1}{10000}\Big(D(s) + E(s)\Big) \;\le\; -\frac{1}{10000}\,E(s) \;\le\; -\frac{1}{14000}\,E_{\mathrm{mod}}(t).$$

### 3.5 Complete Leray and Ladyzhenskaya–Prodi–Serrin ($L^4_t L^6_x$) Blowup Closure (No CKN Needed)

Integrating $\frac{d}{dt}\ln E_{\mathrm{mod}}(t) \le -\frac{1}{7000(T-t)}$ from $t_0$ to $t \in [t_0, T)$ gives
$$E_{\mathrm{mod}}(t) \;\le\; E_{\mathrm{mod}}(t_0)\left(\frac{T - t}{T - t_0}\right)^{1/7000}.$$
Applying the certified global coercivity equivalence $0.020647\,E(s) \le E_{\mathrm{mod}}(t) \le 1.395842\,E(s)$ with $E(s) = (T-t)^{1/2}\|\nabla u(\cdot, t)\|_{L^2(\mathbb{R}^3)}^2$ yields
$$\|\nabla u(\cdot, t)\|_{L^2(\mathbb{R}^3)}^2 \;\le\; \frac{1.395842}{0.020647}\,\|\nabla u(\cdot, t_0)\|_{L^2(\mathbb{R}^3)}^2\,(T - t_0)^{\frac{1}{2} - \frac{1}{7000}}\,(T - t)^{-\frac{1}{2} + \frac{1}{7000}} \;=\; C_0\,(T - t)^{-\frac{1}{2} + \frac{1}{7000}}.$$
This immediately rules out finite-time blowup at $t = T$ via two independent classical regularity criteria (without invoking Caffarelli–Kohn–Nirenberg $\varepsilon$-regularity):

1. **Leray (1934) $H^1$ blowup lower bound (`CITED` [1]):** From $\frac{d}{dt}\|\nabla u\|_{L^2}^2 \le C_*\|\nabla u\|_{L^2}^6$, any solution blowing up at $t = T$ must obey $\|\nabla u(t)\|_{L^2}^2 \ge (2C_*)^{-1/2}(T - t)^{-1/2}$, contradicting $(T - t)^{1/2}\|\nabla u(t)\|_{L^2}^2 \le C_0 (T - t)^{1/7000} \to 0$.
2. **Ladyzhenskaya–Prodi–Serrin $L^4_t L^6_x$ criterion (`CITED` [2, 3, 4]):** Squaring gives $\|\nabla u(t)\|_{L^2}^4 \le C_0^2 (T - t)^{-3499/3500}$, which is integrable on $[t_0, T]$ since $-3499/3500 > -1$ (exact rational check in Lean theorem `prodi_serrin_closure_and_threshold_order`). By 3D Sobolev embedding $\dot{H}^1(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$,
   $$\int_{t_0}^{T} \|u(\cdot, t)\|_{L^6(\mathbb{R}^3)}^4\,dt \;\le\; C_S^4 \int_{t_0}^{T} \|\nabla u(\cdot, t)\|_{L^2(\mathbb{R}^3)}^4\,dt \;\le\; 3500\,C_S^4 C_0^2\,(T - t_0)^{1/3500} \;<\; \infty.$$
   Since $\frac{2}{4} + \frac{3}{6} = 1$ with $p = 6 > 3$, the Ladyzhenskaya–Prodi–Serrin theorem implies that $u$ extends smoothly past $t = T$. $\square$

---

## 4. Proposition B (`PROVED`): Certified Linear Spectral Calibration at `22/5 = 4.4000` (NOT a Leray Non-Existence Threshold)

**Explicit Scope Disclaimer:** Steady Leray profiles in $H^2_\sigma(\mathbb{R}^3)$ (or obeying $|U(y)| \le M_1/(1+|y|)$) and rotating steady profiles in $H^2_\sigma(\mathbb{R}^3)$ are already unconditionally zero for every $M_1 < \infty$ by Nečas–Růžička–Šverák (1996) [10], Tsai (1998) [11], and Escauriaza–Seregin–Šverák (2003) [13]. **Proposition B makes no Leray non-existence claim.** Its sole mathematical role is as a sharp linear coercive spectral lower bound on the unweighted drift-diffusion operator $G_{\mathrm{lin}}(U) = -\Delta U + \frac{1}{2}(y\cdot\nabla U + U)$, calibrating the exact linear spectral bracket `4.4000 <= C_max(G_lin) <= 4.487782` together with Theorem C.3 (achieving at least `98.04%` of the unweighted isotropic-operator-norm structural wall, gap `< 1.96%`).

### 4.1 Exact Operator Domain Counterexample ($H^2_\sigma(\mathbb{R}^3) \not\subset \mathcal{D}(G_{\mathrm{lin}})$)

As a standalone linear spectral inequality, $U \in H^2_\sigma(\mathbb{R}^3)$ does **not** guarantee $y\cdot\nabla U \in L^2(\mathbb{R}^3)$: taking the smooth toroidal field $U = \mathbf{T}_{1,0}[u]$ with
$$u(r) := \frac{r^2}{(1 + r^2)^{4/3}}\sin(r),$$
we have $u, u', u'' = O(r^{-2/3}) \in L^2((0, \infty), dr)$, so $U \in \bigcap_{k \ge 0} H^k_\sigma(\mathbb{R}^3)$, yet $\|y\cdot\nabla U + U\|_{L^2(\mathbb{R}^3)}^2 = 2\int_0^\infty (r u'(r))^2\,dr = \int^\infty \Omega(r^{2/3})\,dr = +\infty$. The exact natural domain is therefore
$$\mathcal{D}(G_{\mathrm{lin}}) := \big\{U \in H^2_\sigma(\mathbb{R}^3) : y\cdot\nabla U \in L^2(\mathbb{R}^3)\big\}.$$

### 4.2 Exact Statement, Step-by-Step Channel Derivation, and 8-Block Matrix-SOS Certification

**Proposition B (`PROVED` — Certified Linear Spectral Calibration on $\mathcal{D}(G_{\mathrm{lin}})$).** *Every divergence-free vector field $U \in \mathcal{D}(G_{\mathrm{lin}}) = \{U \in H^2_\sigma(\mathbb{R}^3) : y\cdot\nabla U \in L^2(\mathbb{R}^3)\}$ obeys the strict coercive linear spectral inequality across all spherical harmonics $\ell \ge 1$:*
$$\|G_{\mathrm{lin}}(U)\|_{L^2(\mathbb{R}^3)}^2 - \left(\frac{22}{5}\right)^2 \int_{\mathbb{R}^3}\frac{\frac{7}{5}|S(U)|_F^2 + \frac{3}{10}|\omega(U)|^2}{(1 + |y|)^2}\,dy \;\ge\; \frac{1}{10000}\Big(\|\nabla\omega(U)\|_{L^2(\mathbb{R}^3)}^2 + \|\omega(U)\|_{L^2(\mathbb{R}^3)}^2\Big).$$
*(Together with Theorem C.3 below, this certifies `4.4000 <= C_max(G_lin) <= 4.487782` for unweighted isotropic-operator-norm quadratic multipliers.)*

**Exact Channel-by-Channel Spectral Identity and Density:** Because the quadratic form is continuous in the graph norm $\|U\|_{\mathcal{D}(G_{\mathrm{lin}})}^2 := \|U\|_{H^2}^2 + \|y\cdot\nabla U\|_{L^2}^2$ and smooth radial-potential truncations $u_R(r) := \chi(r/R) u(r)$ ($\chi \in C^\infty_c([0, 2))$, $\chi \equiv 1$ on $[0, 1]$) preserve $\operatorname{div} \mathbf{T}_{\ell,m}[u_R] \equiv \operatorname{div} \mathbf{P}_{\ell,m}[u_R] \equiv 0$ identically and converge to $u$ in graph norm on every $(\mathbf{T}/\mathbf{P}, \ell, m)$ sector, it suffices to prove the inequality for smooth compactly supported radial potentials $u \in C^\infty([0, \infty))$ vanishing for $r \ge 2R$ with $u(r) = c_{\ell+1} r^{\ell+1} + c_{\ell+3} r^{\ell+3} + \cdots$ near $r = 0$. Using the exact 3D identities:
- **Toroidal $\mathbf{T}_{\ell,m}[u]$:** $G_{\mathrm{lin}}(\mathbf{T}[u]) = \mathbf{T}[H_\ell u + \frac{1}{2} r u']$, and expanding the square gives
  $$\frac{1}{L}\int_{S^2_r}|G_{\mathrm{lin}}(\mathbf{T}[u])|^2 r^2 d\Omega = (H_\ell u)^2 + \frac{1}{2}\Big((u')^2 + L\left(\frac{u}{r}\right)^2\Big) + \frac{1}{4} r^2 (u')^2 + \frac{d}{dr}\!\left(-\frac{1}{2} r (u')^2 + \frac{L u^2}{2r}\right).$$
  - For $\mathbf{T}_1$ ($L = 2$), using $Z_{T_1,B} = (\frac{u}{r\omega_s s}, \frac{u'}{\omega_s s}, u'')^T$ and radial flux $F_{T_1,B} = \frac{B_0(s)(1+r)^4}{r}(\frac{u}{r})^2 + 2\frac{B_1(s)(1+r)^2}{r}(\frac{u}{r})u' + B_2(s)(1+r)(u')^2$ (vanishing as $O(r)$ at $r \to 0$ and identically for $r \ge 2R$) yields the $3\times 3$, $\deg 10$ block `T1`.
  - For $\mathbf{T}_{\ell \ge 2}$ ($L = 6 + \delta$, $\delta \ge 0$), dropping the nonnegative term $+\frac{1}{4} r^2 (u')^2 \ge 0$ conservatively and applying the same $\delta$-linear flux template as Theorem A (with $c_w = 1 - \varepsilon_D = \frac{9999}{10000}$) yields `Ttail_M0` ($3\times 3$, $\deg 8$), `Ttail_M1` ($2\times 2$, $\deg 8$), and constant $\delta^2$ coefficient $9999/10000 > 0$.
- **Poloidal $\mathbf{P}_{\ell,m}[u]$:** Setting $v_\ell = H_\ell u$, $w_0 := \frac{u'}{r} - \frac{u}{r^2}$, and $w_1 := u'' = \frac{L u}{r^2} - v_\ell$, direct 3D spherical calculus yields
  $$\frac{1}{L}\int_{S^2_r}|G_{\mathrm{lin}}(\mathbf{P}[u])|^2 r^2 d\Omega = (v_\ell')^2 + \left(\frac{L}{r^2} + \frac{1}{2}\right)v_\ell^2 + \frac{1}{4} r^2 w_1^2 + \frac{1}{4} L r^2 w_0^2 + \frac{d}{dr}\!\left(\frac{1}{2} r v_\ell^2 + r v_\ell u''\right).$$
  - For $\mathbf{P}_1$ ($L = 2$) and $\mathbf{P}_2$ ($L = 6$), using $Z_W = (\frac{w_0}{\omega_s s}, \frac{w_1}{\omega_s s}, \frac{v_\ell}{\omega_s}, v_\ell')^T$ and flux $\Phi_{\mathrm{tot}} = Y_X^T P_X Y_X + \frac{H_0(s)(1+r)^4}{r} w_0^2 + 2\frac{H_{02}(s)(1+r)^2}{r} w_0 v_\ell$ (where for $\mathbf{P}_1$ the five exact $r = 0$ equations $H_0(1) = 0$, $B_{00}(1)+2B_{01}(1) = 0$, $B_{01}(1)+2B_{11}(1) = 0$, $B_{02}(1)+2B_{12}(1)+H_{02}(1) = 0$, and $(B_{00}' + 4B_{01}' + 4B_{11}' + H_0')_s(1) = 0$ are explicitly verified in exact $\mathbb{Q}$ arithmetic inside `verify_bundle.py`, guaranteeing $\lim_{r\to 0^+} \Phi_{\mathrm{tot}}(r) = 0$ and exact pole cancellation under the congruence $Z_{\mathrm{eval}} = \mathrm{diag}(\omega_s, 1, 1, 1) U_k^{-1} Z_W$) yields `P1` ($4\times 4$, $\deg 8$) and `P2` ($4\times 4$, $\deg 12$).
  - For $\mathbf{P}_{\ell \ge 3}$ ($L = 12 + \delta$, $\delta \ge 0$), dropping $+\frac{1}{4} r^2(w_1^2 + L w_0^2) \ge 0$ conservatively and applying Theorem A's $\delta$-linear poloidal flux template yields `Ptail_M0`, `Ptail_M1`, `Ptail_M2`.

All 8 blocks are rebuilt symbolically from scratch in exact `fractions.Fraction` arithmetic in `scripts/verify_bundle.py` Stage 1A and matched bit-for-bit against both `certs/cert_proposition_B_Glin.json` and `lean/NSType1Cert418.lean`:

| Proposition B Block | Channel / Coverage | Matrix Size & Degree | Scale $K$ | Factors $(n_A, n_B)$ | Symbolic Rebuild Err | Exact Big-Int SOS Err | Exact $\min \mathrm{DD}(D_k)$ | Lean 4.34.1 Theorem |
|---|---|---|---:|---:|---:|---:|---:|---|
| `T1` | $\ell = 1$ toroidal | $3\times 3$, $\deg 10$ | `32` | `(17, 14)` | `0` | `0` | `6,668` | `propB_T1_psd` |
| `P1` | $\ell = 1$ poloidal | $4\times 4$, $\deg 8$ | `8` | `(19, 16)` | `0` | `0` | `128,458` | `propB_P1_psd` |
| `P2` | $\ell = 2$ poloidal | $4\times 4$, $\deg 12$ | `64` | `(26, 24)` | `0` | `0` | `447,606` | `propB_P2_psd` |
| `Ttail_M0` | $\ell \ge 2$ toroidal ($\delta^0$) | $3\times 3$, $\deg 8$ | `1` | `(14, 11)` | `0` | `0` | `2,485` | `propB_Ttail_M0_psd` |
| `Ttail_M1` | $\ell \ge 2$ toroidal ($\delta^1$) | $2\times 2$, $\deg 8$ | `1` | `(9, 7)` | `0` | `0` | `6,605` | `propB_Ttail_M1_psd` |
| `Ptail_M0` | $\ell \ge 3$ poloidal ($\delta^0$) | $4\times 4$, $\deg 8$ | `128` | `(19, 15)` | `0` | `0` | `353,577` | `propB_Ptail_M0_psd` |
| `Ptail_M1` | $\ell \ge 3$ poloidal ($\delta^1$) | $3\times 3$, $\deg 6$ | `1` | `(11, 9)` | `0` | `0` | `1,044` | `propB_Ptail_M1_psd` |
| `Ptail_M2` | $\ell \ge 3$ poloidal ($\delta^2$) | $1\times 1$, $\deg 4$ | `1` | `(2, 1)` | `0` | `0` | `21,616` | `propB_Ptail_M2_psd` |

*(On the toroidal tail $\ell \ge 2$, the $\delta^2$ coefficient is the exact positive constant $1 - \varepsilon_D = 9999/10000$, embedded directly in `propB_Ttail_all_l_ge_2`, alongside `propB_Ptail_all_l_ge_3` for all $\ell \ge 3$ poloidal.)*

---

## 5. Theorem C (`PROVED`): Zero-Quadrature 256-Bit Arb Structural Upper Ceilings

To map both the strict separation of Theorem A past the prior single-weight curl-multiplier baseline and the exact mathematical wall capping isotropic-operator-norm quadratic curl multipliers, we construct four explicit closed-form rational divergence-free test fields in $C^\infty(\mathbb{R}^3) \cap \mathcal{D}(G_{\mathrm{lin}})$. Every one of the 10 resulting rational integrals $\int_0^\infty \frac{P(r)}{Q(r)}\,dr$ is decomposed into exact partial fractions over $\mathbb{Q}[r]$ (stored in `certs/cert_theorem_C_witnesses.json`), verified algebraically as an exact polynomial identity over $\mathbb{Q}[r]$ with zero residual and exact $\ln R$ tail cancellation, and evaluated in closed form in $\mathbb{Q} + \mathbb{Q}\pi + \mathbb{Q}\ln(\mathbb{Z}_{>0})$ using 256-bit Arb (and independently 280-bit dyadic integer intervals under `--exact-stdlib`) with **zero numerical quadrature error** and strict upward ceiling rounding.

### 5.1 Theorem C.1 — Strict Separation Past the Single-Weight $W_{w,\psi}$ Baseline (`<= 4.162875`)

Consider the prior single-weight anisotropic curl multiplier $W_{w,\psi} = \mathrm{curl}(w_0(r)\omega + \psi_0(r)\omega_r \hat{y})$ at $\theta_0 = \frac{17}{25}$ ($a_0 = \frac{34}{25}, b_0 = \frac{8}{25}$) with exact rational weights
$$w_0(r) = \frac{2(500 + r^2)}{25(40 + r^2)}, \qquad \psi_0(r) = -\frac{3r^2}{4(40+r^2)}w_0(r), \qquad c_0(r) = \frac{5 + 12r}{25(1+r)}, \qquad \eta_0(r) = \frac{1 - c_0(r)}{w_0(r)}$$
(certified floor `413/100 = 4.1300`). On the $\ell = 1$ toroidal channel $\mathbf{T}_1$, take $U_{\mathrm{SW}}^* = \mathbf{T}_{1,0}[u_{\mathrm{SW}}]$ with $z := \frac{1}{4}r^2$:
$$u_{\mathrm{SW}}(r) := \frac{r^2\big(27 + 95 z + 200 z^2 + 135 z^3 + 68 z^4\big)}{(1 + z)^6} \in C^\infty([0,\infty)).$$
Exact closed-form evaluation in 256-bit Arb yields $[4.162874,\; 4.162875]$. Hence **no proof using the fixed single-weight multiplier $W_{w,\psi}$ can exceed `4.162875`**, proving a strict separation of at least `+0.017125` below Theorem A's certified `209/50 = 4.1800`.

### 5.2 Theorem C.2 — Tightness Upper Ceiling for Theorem A's $W_{\mathrm{mod}}$ (`<= 4.209634`)

On the binding $\ell = 2$ poloidal channel $\mathbf{P}_2$, take $U_{W_{\mathrm{mod}}}^* = \mathbf{P}_{2,0}[v_{W_{\mathrm{mod}}}]$ with $z := \frac{1}{16}r^2$:
$$v_{W_{\mathrm{mod}}}(r) := \frac{r^3\big(-41 - 66 z - 200 z^2 - 29 z^3 - 55 z^4\big)}{(1 + z)^6}.$$
Exact closed-form 256-bit Arb evaluation on Theorem A's $W_{\mathrm{mod}}$ functional ($\theta = 7/10$) yields $[4.209633,\; 4.209634]$. Thus Theorem A (`4.1800`) achieves a strictly floored tightness ratio of at least **`99.29%`** (`4.1800 / 4.209634 = 0.992960...`) of its proved upper ceiling.

### 5.3 Theorem C.3 — All-$\theta \in [0, 1]$, All-Feasible-$(a, b)$ Structural Wall for Unweighted $G_{\mathrm{lin}}$ Multipliers (`<= 4.487782`)

Take the explicit rational pair $(U_{T_1}^*, U_{P_2}^*) \subset C^\infty(\mathbb{R}^3) \cap \mathcal{D}(G_{\mathrm{lin}})$ with $z := \frac{1}{8}r^2$:
$$u_{T_1}^*(r) := \frac{r^2\big(31 + 50 z + 25 z^2 + 12 z^3\big)}{(1 + z)^5}, \qquad v_{P_2}^*(r) := \frac{r^3\big(-41 - 100 z - 91 z^2 - 39 z^3\big)}{(1 + z)^5}.$$
Their exact closed-form quadratic integrals yield opposing strain-to-enstrophy ratios:
- **$U_{T_1}^*$:** $I_{G_{\mathrm{lin}}} \approx 6840.289987$, $I_S \approx 123.060003$, $I_\omega \approx 569.857449$ ($I_S/I_\omega \approx 0.216$, vorticity-dominated; $M(\theta = 7/10) \in [4.464137, 4.464138]$).
- **$U_{P_2}^*$:** $I_{G_{\mathrm{lin}}} \approx 292236.032852$, $I_S \approx 8116.450154$, $I_\omega \approx 10412.884209$ ($I_S/I_\omega \approx 0.779$, strain-dominated; $M(\theta = 7/10) \in [4.491373, 4.491374]$).

By Cauchy–Schwarz (`cauchy_schwarz_ceiling_ge` in Lean), any unweighted ($\eta \equiv 1$) multiplier $W$ satisfies
$$\sup_{W \ne 0}\frac{\langle G_{\mathrm{lin}}(U), W\rangle_{L^2}}{\|W\|_{L^2}\sqrt{a I_S(U) + b I_\omega(U)}} \;\le\; \sqrt{\frac{I_{G_{\mathrm{lin}}}(U)}{a I_S(U) + b I_\omega(U)}}.$$
Covering all $\theta \in [0, 1]$ with **1,000 gap-free 256-bit Arb subintervals** proves:
- **All $\theta \in [0, 1]$, Pareto Branch I+II:** $C_{\max}^{\mathrm{Pareto}} \le \mathbf{4.484883}$ (attained near $\theta \approx 0.7095$).
- **All $\theta \in [0, 1]$ and all feasible $(a, b)$ dominating $|A_\theta(U)U|^2$:** $C_{\max}^{\mathrm{all}\,(a,b)} \le \mathbf{4.487782}$ (attained near $\theta \approx 0.7115$).

Therefore, Proposition B (`22/5 = 4.4000`) achieves a strictly floored calibration ratio of **`98.04%`** (`4.4000 / 4.487782 = 0.980439...`, gap `< 1.96%`) of the exact structural wall for unweighted isotropic-operator-norm quadratic multipliers on $G_{\mathrm{lin}}$. Surpassing `4.487782` provably requires escaping isotropic pointwise $|A_\theta(U)|_{\mathrm{op}}$ bounds (for example via directional vorticity-alignment depletion [9] or signed cubic vorticity-stretching cancellation).

---

## 6. Offline Verification, Planted Negative Controls, and Explicit `OPEN` Walls

### 6.1 Standalone Zero-Assert, Zero-Write Offline Verifier (`scripts/verify_bundle.py`)

Unpacking `gcy-ns-type1-418-v1-rc2.zip` into a clean directory and running:
```bash
python -O -I scripts/verify_bundle.py
```
executes all seven stages (Stages 0–6) from scratch with **0 Python AST `assert` statements** and **0 bytes written inside the unpacked directory** (measured reference wall times: `~11s` for `--skip-lean`, `~13s` for `--exact-stdlib --skip-lean`, and `~8.5 min` full replay including standalone Lean 4.34.1 compile, `trustLevel = 0` `B3+` replay, and `5/5` planted Lean refutations):
- **Stage 0 (Integrity):** Verifies `0` AST `assert`s, exact 11-file and 3-directory manifest (`certs`, `lean`, `scripts`, zero symlinks or stray directories), and bit-exact `SHA256SUMS.txt` on all 10 sealed files.
- **Stage 1 (Exact Symbolic PDE-to-Matrix Rebuild & Matrix-SOS):** Rebuilds EVERY ONE of the 17 polynomial matrices $M_{\mathrm{int}}(r)$ (`9` Theorem A at $M = 209/50$ + `8` Proposition B at $M = 22/5$) from scratch directly from $(M, \theta, \varepsilon_D, \varepsilon_E, \eta, w_k, \psi_k, F_k, \ell)$ in pure-Python `fractions.Fraction` polynomial arithmetic (including exact verification of the 5 $r = 0$ boundary-flux vanishing equations on Proposition B $\mathbf{P}_1$), checks `M_exact` numerically as a `Fraction`, asserts bit-for-bit equality against **BOTH** the stored JSON matrices **AND** the literal `mat_ThmA_*` / `mat_PropB_*` matrices parsed from `lean/NSType1Cert418.lean`, and replays exact big-int + 256-bit interval symmetry, polynomial SOS identity (`0` residual), strict diagonal dominance (`> 0`), and stored `min_dd_int` parity on all 17 blocks.
- **Stage 2 (Ellipticity, Honest Prodi–Serrin, & Non-ESS Family):** Replays the 2,000-subinterval gap-free 256-bit ellipticity and upper coercivity covering on $s \in [0, 1]$ (actively validating every stored floor/ceil bound plus $w_k \le \frac{7}{5}$), physical-time weight derivative limits, honest Prodi–Serrin exponents ($E_{\mathrm{mod}}$ decay `1/7000`, $L^4_t \dot{H}^1_x$ exponent `-3499/3500 > -1`), and the explicit non-ESS solenoidal family $u_\varepsilon$ via smooth $r = \varepsilon\sinh(t)$ Simpson quadrature plus rigorous closed-form interval bounds (matching `5173.78` and `4719.02` identically in both Arb and `--exact-stdlib`).
- **Stage 3 (Theorem C Ceilings):** Reconstructs all 10 rational integrands directly from the witness polynomials in pure $\mathbb{Q}[r]$, verifies all 10 partial-fraction identities algebraically (`0` residual) and $\ln R$ tail cancellations, evaluates every integral at 256-bit precision with zero numerical quadrature, runs the 1,000-interval $\theta \in [0, 1]$ covering, and actively checks every stored bound.
- **Stage 4 (Strict Parity):** Enforces title, table, constant, ESS-escape digit parity (`5173.78`, `4719.02`, `2342.86`, `1888.10`, `264.11`, `10.27`), tightness-floor, attribution (`Nečas`, `Tsai`, `Escauriaza`, `B. Pineau`), `r : Int` bridge honesty, root integrity anchor, and anti-overclaim parity across computed values, Lean declarations, `MANUSCRIPT.md`, and `README.md`.
- **Stage 5 (13 Planted Python Negative Controls):** Spawns 13 isolated `python -B -O -I` subprocesses mutating real bundle files/certificates/manuscript text through real verifier code paths — including `NC-03` (isolated diagonal-dominance margin `= 0` with compensating `M_int`), `NC-05` (remainder matrix asymmetry), and **`NC-13`** (swapping Theorem A's `M_exact` from `209/50 = 4.18` to `419/100 = 4.19`, symbolically rebuilding `M_int(r)` at `M = 4.19`, confirming both exact SOS certificate rejection AND exact rational non-PSD refutation $v^T M_{419}(r) v < 0$ on `T1`, `P1`, and `P2`, and confirming verification exits `1`) — asserting both `exit = 1` and the exact expected rejection substring on every control.
- **Stage 6 (Zero-Mathlib Lean 4.34.1 `B3+` & `B4+`):** Locates Lean 4.34.1 via `--lean` / `LEAN_BIN` (failing closed with `exit = 1` and zero fallback on invalid/missing paths, prepending the binary's directory to `PATH`, setting `LEAN_SYSROOT`, checking exact semantic version `== 4.34.1` via regex, and printing binary path + SHA-256), compiles `NSType1Cert418.lean` in a temporary directory with `-DwarningAsError=true` (`0` warnings), replays all `300` constants at `trustLevel = 0` via `CheckReplay.lean` with `0 Classical.choice`, exact `==` axiom sets, `43/43` pinned canonical `Expr` theorem types and `69/69` pinned transitive local helper/matrix values independently cross-checked by Python `hashlib.sha256`, and verifies `5/5` planted Lean negative controls in `NSType1Cert418_planted_fail.lean` are refuted by kernel `decide`.
- **Zero-Install Option (`--exact-stdlib`):** Passing `--exact-stdlib --skip-lean` replays Stages 0–5 (including the full exact $\mathbb{Q}[r]$ symbolic matrix rebuild and `NC-13`) using **zero third-party Python packages** (pure Python 3 standard library with outward-rounded 280-bit dyadic integer intervals).

### 6.2 Independent Numerical Cross-Check Summary (`COMPUTED`)

Independent $C^1$ cubic / $C^2$ quintic Hermite finite-element eigensolvers on $T_1..T_6$ and $P_1..P_6$ together with 1,400 adversarial divergence-free vector fields (wavepackets, boundary layers, heavy tails, multi-scale superpositions, and 3D $S^2_r$ spherical-grid mixed fields) observed minimum quotients `4.192547` (binding on $\mathbf{P}_2$, margin `+0.012547` above `4.1800`) for Theorem A and `4.449178` (binding on $\mathbf{T}_1$, margin `+0.049178` above `4.4000`) for Proposition B, with `0/1,400` violations and sphere-by-sphere VSH orthogonality residual `1.776e-15`.

### 6.3 Explicit `OPEN` Walls and Non-Goals

1. **Unconditional 3D Navier–Stokes global regularity (`OPEN`):** Excluding finite-time blowup for arbitrary large-$M_1$ Type I solutions or any Type II blowup scenario remains strictly `OPEN` (see also Tao [20] on supercritical energy-only barriers).
2. **Localizing large-$O(1)$-constant Type I exclusion (`OPEN`):** Extending Theorem A's explicit `4.1800` exclusion from the global-in-space envelope on $\mathbb{R}^3 \times [t_0, T)$ to a purely local parabolic cylinder $Q_r(x_0, T)$ without shrinking $M_1$ to a tiny $\varepsilon_0 \ll 1$ remains `OPEN`.
3. **Escaping the `4.487782` isotropic quadratic wall (`OPEN`):** Theorem C.3 proves no unweighted isotropic-operator-norm quadratic curl-multiplier inequality on $G_{\mathrm{lin}}$ can exceed `4.487782`; surpassing this barrier requires non-isotropic vorticity-alignment depletion or signed cubic cancellation.
4. **Slow $O(1/r)$ rotating self-similar tails in $L^{3,\infty}(\mathbb{R}^3) \setminus L^2(\mathbb{R}^3)$ (`OPEN`):** Non-$L^2$ rotating self-similar profile analysis (cf. B. Pineau & V. Vicol [24]) lies outside our finite-energy $H^1_\sigma$ framework.

---

## 7. References (`CITED`)

- [1] J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63** (1934), 193–248.
- [2] G. Prodi, *Un teorema di unicità per le equazioni di Navier–Stokes*, Ann. Mat. Pura Appl. **48** (1959), 173–182.
- [3] J. Serrin, *On the interior regularity of weak solutions of the Navier–Stokes equations*, Arch. Ration. Mech. Anal. **9** (1962), 187–195.
- [4] O. A. Ladyzhenskaya, *On uniqueness and smoothness of generalized solutions to the Navier–Stokes equations*, Zap. Nauchn. Sem. LOMI **5** (1967), 169–185; *Unique global solvability of the three-dimensional Cauchy problem for the Navier–Stokes equations in the presence of axial symmetry*, Zap. Nauchn. Sem. LOMI **7** (1968), 155–177.
- [5] M. R. Ukhovskii and V. I. Yudovich, *Axially symmetric flows of ideal and viscous fluids filling the whole space*, J. Appl. Math. Mech. **32** (1968), 52–61.
- [6] L. Caffarelli, R. Kohn, and L. Nirenberg, *Partial regularity of suitable weak solutions of the Navier–Stokes equations*, Comm. Pure Appl. Math. **35** (1982), 771–831.
- [7] M. Struwe, *On partial regularity results for the Navier–Stokes equations*, Comm. Pure Appl. Math. **41** (1988), 437–458.
- [8] S. Takahashi, *On interior regularity criteria for weak solutions of the Navier–Stokes equations*, Manuscripta Math. **69** (1990), 237–254.
- [9] P. Constantin and C. Fefferman, *Direction of vorticity and the problem of global regularity for the Navier–Stokes equations*, Indiana Univ. Math. J. **42** (1993), 775–789.
- [10] J. Nečas, M. Růžička, and V. Šverák, *On Leray's self-similar solutions of the Navier–Stokes equations*, Acta Math. **176** (1996), 283–294.
- [11] T.-P. Tsai, *On Leray's self-similar solutions of the Navier–Stokes equations satisfying local energy estimates*, Arch. Ration. Mech. Anal. **143** (1998), 29–51; Erratum, Arch. Ration. Mech. Anal. **147** (1999), 363.
- [12] G. Seregin and V. Šverák, *Navier–Stokes equations with lower bounds on the pressure*, Arch. Ration. Mech. Anal. **163** (2002), 65–86; *On Type I singularities of the local axi-symmetric solutions of the Navier–Stokes equations*, Comm. Partial Differential Equations **34** (2009), 171–201.
- [13] L. Escauriaza, G. Seregin, and V. Šverák, *$L_{3,\infty}$-solutions of the Navier–Stokes equations and backward uniqueness*, Russian Math. Surveys **58** (2003), 211–250.
- [14] H. Kim and H. Kozono, *Interior regularity criteria in weak spaces for the Navier–Stokes equations*, Manuscripta Math. **115** (2004), 85–100; *A removable isolated singularity theorem for the stationary Navier–Stokes equations*, J. Differential Equations **220** (2006), 68–84.
- [15] S. Gustafson, K. Kang, and T.-P. Tsai, *Interior regularity criteria for suitable weak solutions of the Navier–Stokes equations*, Comm. Math. Phys. **273** (2007), 161–176.
- [16] C.-C. Chen, R. M. Strain, T.-P. Tsai, and H.-T. Yau, *Lower bound on the blow-up rate of the axisymmetric Navier–Stokes equations*, Int. Math. Res. Not. (2008); *II*, Comm. Partial Differential Equations **34** (2009), 203–232.
- [17] G. Koch, N. Nadirashvili, G. Seregin, and V. Šverák, *Liouville theorems for the Navier–Stokes equations and applications*, Acta Math. **203** (2009), 83–105.
- [18] G. Seregin, *A certain necessary condition of potential blow up for Navier–Stokes equations*, Comm. Math. Phys. **312** (2012), 833–845.
- [19] N. C. Phuc, *The Navier–Stokes equations in nonendpoint borderline Lorentz spaces*, J. Math. Fluid Mech. **17** (2015), 741–760.
- [20] T. Tao, *Finite time blowup for an averaged three-dimensional Navier–Stokes equation*, J. Amer. Math. Soc. **29** (2016), 601–674.
- [21] T. Barker, *Uniqueness results for weak Leray–Hopf solutions of the Navier–Stokes system with initial values in critical spaces*, J. Math. Fluid Mech. **20** (2018), 133–160.
- [22] W. S. Ożański and B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern review of "Sur le mouvement d'un liquide visqueux emplissant l'espace"*, in *Partial Differential Equations in Fluid Mechanics*, LMS Lecture Note Ser. **452** (2018), 113–203.
- [23] T. Barker and C. Prange, *Localized smoothing for the Navier–Stokes equations and concentration of critical norms near singularities*, Arch. Ration. Mech. Anal. **236** (2020), 1487–1541; *Quantitative regularity for the Navier–Stokes equations via spatial concentration*, Comm. Math. Phys. **385** (2021), 717–792.
- [24] B. Pineau and V. Vicol, *On rotated backwards self-similar solutions of the incompressible 3D Navier–Stokes equations*, preprint, `arXiv:2607.09619` (2026).
