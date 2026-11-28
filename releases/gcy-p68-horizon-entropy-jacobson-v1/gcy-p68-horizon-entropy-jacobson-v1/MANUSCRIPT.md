# Direction-Dependent Horizon Entropy and Jacobson's Thermodynamic Derivation

**Author:** Sonny  
**License:** CC-BY-4.0  
**Community:** Go Check Yourself  
**Version:** v1 (Release Candidate 1, 2026-11-27)

---

## Abstract

In Jacobson's local thermodynamic derivation of Einstein's field equation, the local Clausius relation $\delta Q = T\,dS$ applied to past-directed causal horizons through a point $p$ combines an area-law horizon entropy $S = \eta A$ with the Unruh temperature $T = \hbar\kappa / (2\pi)$ to recover $R_{ab} - \frac{1}{2}R g_{ab} + \Lambda g_{ab} = \frac{2\pi}{\hbar\eta} T_{ab}$. A natural question, raised independently in the context of discrete microscopic regulators, asks what happens if the entropy density $\eta = \eta(n)$ depends on the spatial direction $n \in S^2$ of the horizon generator in a local Lorentz frame.

This monograph settles the algebraic, thermodynamic, and discrete-lattice structure of that question with machine-checked proofs in standalone zero-Mathlib Lean 4.34.1 and self-contained pure Python 3 standard-library computations. Every claim is tagged by its evidence status (`PROVED`, `COMPUTED`, `CITED`, `CONJECTURED`, `UNDECIDED`, or `OPEN`):

1. **Product-only dependence and multiplier rigidity (`PROVED`):** Only the product $w(n) = \tau(n)\eta(n)$ of directional temperature ratio $\tau(n) = T(n)/T_U$ and entropy density $\eta(n)$ enters the local curvature-stress relation. Requiring consistency across arbitrary moving dust forces $w(n) q(n) \in H_2$ for every degree-$\le 2$ spherical harmonic $q \in H_2$, which forces $w(n)$ to be strictly constant on $S^2$ (machine-checked over any characteristic-zero commutative field via 52 rational sphere points with denominators in $\{1, 3, 7, 9\}$). A single resting-dust state admits an anisotropic counterexample $\eta_{\mathrm{norm}}(n) = (1 + \epsilon n_z^2)^{-1}$ that fails immediately once moving dust is included.
2. **Frozen-frame compensation vs dynamical-frame and thermodynamic obstructions (`PROVED`, `COMPUTED`):** In a frozen local frame, reciprocal compensation $\tau(n)\eta(n) = \eta_*$ recovers Einstein's equation with $G_* = 1/(4\hbar\eta_*)$ while $\eta(n)$ remains anisotropic. However, once the frame varies dynamically along the null generator, the second-derivative transport term $\eta^{-1}\nabla_k\nabla_k\eta$ leaves $H_2$ in `63` of `70` independent second-derivative jet components for the explicit toy $\eta = 1 + \epsilon (k\cdot s)^2/(k\cdot u)^2$, and flat-vacuum entropy transport fails to vanish ($\Delta S < 0$ for a smooth Minkowski unit frame with $R_{kk} = 0$). Independently, any restored-state thermodynamic cycle connecting two directional channels at unequal operational temperatures $0 < T_{\mathrm{cold}} < T_{\mathrm{hot}}$ produces $\Delta S_{\mathrm{gen}} = Q/T_{\mathrm{hot}} - Q/T_{\mathrm{cold}} < 0$, regardless of frozen-frame reciprocal compensation.
3. **Microscopic lattice, detector, random-network, and species tests (`PROVED`, `COMPUTED`, `UNDECIDED`, `OPEN`):** Free scalar fields on regular 2+1D square and 3+1D cubic lattices exhibit genuine UV area-law anisotropy ($+9.17\% \pm 0.03\%$ along $(1,1)$ in 2+1D; $+15.64\%$ along $(1,1,0)$ and $+26.75\%$ along $(1,1,1)$ in 3+1D), while their cutoff-independent subleading mass terms ($-m/12$ in 2+1D; $m^2\ln m / (24\pi)$ in 3+1D) and long-wavelength modular temperatures remain isotropic. Sub-threshold Unruh–DeWitt detectors on Lorentz-violating lattices obey exact isotropic thermality $F(-E)/F(E) = e^{2\pi E/A}$ below the exact Cherenkov threshold $\tanh\eta_r^* = 2/\pi$ ($\eta_r^* \approx 0.7525$; deviation $\le 7\times 10^{-16}$ across 159 scan points in 3+1D), failing to supply reciprocal compensation. On plain nearest-neighbor lattices, a mode-by-mode dispersion-weighted ratio removes $85.5\%\text{--}88.3\%$ of the 3+1D anisotropy, but a null velocity model already accounts for $53.7\%\text{--}62.9\%$ and an isotropic-$k^4$ next-neighbor control drops to $0.2 \pm 0.1$ (tilted 2+1D angles `UNDECIDED`; physical temperature meaning `OPEN`). Statistically isotropic Poisson–Delaunay random networks erase the regular-lattice anisotropy down to $-0.1\% \pm 0.6\%$ in 2+1D and $1.002 \pm 0.003$ / $0.996 \pm 0.004$ / $0.998 \pm 0.003$ in 3+1D. Finally, although Dirac and scalar species differ at fixed Wilson parameter $r = 1$ ($+2.444\%$ in 2+1D; $+0.425\%$ and $-0.448\%$ in 3+1D), scanning $r \in [0.5, 2.0]$ shifts Dirac axis entropy density by $2.543\times$ in 2+1D and $3.865\times$ in 3+1D and reverses the sign of the 3+1D $(1,1,0)/(1,0,0)$ Dirac-minus-scalar gap (from $-0.006861$ at $r = 0.5$ to $+0.005351$ at $r = 1.0$). Any regulator-independent spin-only anisotropy fingerprint remains `OPEN`, as does the microscopic origin of the $1/4$ Bekenstein–Hawking factor.

---

## 1. Motivation, Scope, and Evidence Ledger

### 1.1 Motivating Question

Jacobson's 1995 derivation obtains Einstein's equation from local Rindler thermodynamics by assuming that every small causal horizon patch carries entropy proportional to area, $dS = \eta\,dA$, with a constant proportionality factor $\eta$, together with the Unruh temperature $T_U = \hbar\kappa / (2\pi)$ [1]. In discrete microscopic models—such as regular cubic lattices where cut-orientation changes the UV lattice bond density—the bare area-law coefficient $\eta(n)$ depends on the unit normal $n \in S^2$ of the entangling surface.

An external question posed to the author asked whether such directional dependence $\eta = \eta(n)$ in a local Lorentz frame $(u, e_1, e_2, e_3)$ destroys Jacobson's derivation, whether a direction-dependent horizon temperature $T(n) = \tau(n) T_U$ could compensate it, and what free quantum fields on regular lattices and random triangulations actually exhibit. This monograph collects the complete algebraic, thermodynamic, and numerical investigation, separating proved theorems from lattice calculations, undecided diagnostics, and open physical walls.

### 1.2 Evidence Ledger

| ID | Statement | Evidence | Verification Artifact |
|---|---|---|---|
| **Theorem 1** | Local Clausius equation depends only on $w(n) = \tau(n)\eta(n)$; boost rescaling cancels; null-cone kernel is $\{\phi g_{ab}\}$; single resting-dust state admits anisotropic counterexample | `PROVED` | `lean/HorizonAlgebra.lean` (`clausius_product_only`, `boost_rescaling_cancels`, `null_kernel_metric`, `resting_dust_anisotropic_counterexample`); `scripts/verify_bundle.py` Gate 2 |
| **Theorem 2** | Multiplier rigidity on $S^2$: $w H_2 \subseteq H_2$ (forced by moving dust, rank $9 = \dim H_2$) implies $w(n)$ is constant on $S^2$ | `PROVED` | `lean/HorizonAlgebra.lean` (`sphere_points_52_on_unit_sphere`, `core_cert_52_valid`, `core_lemma`, `core_lemma_const_on_sphere`, `core_lemma_nonvacuous`, `core_lemma_rejects_dipole_nz`); `data/core_lemma_52pt_cert.json`; Gate 2 |
| **Theorem 3** | Frozen-frame reciprocal compensation $\tau(n)\eta(n) = \eta_*$ recovers Einstein's equation with $G_* = 1/(4\hbar\eta_*)$ | `PROVED` | `lean/HorizonAlgebra.lean` (`frozen_frame_reciprocal_compensation`, `frozen_frame_einstein_coupling`); Gate 2 |
| **Theorem 4** | Dynamical-frame second-derivative obstruction under A1–A10: `63` of `70` jet components of $\eta^{-1}\nabla_k\nabla_k\eta$ leave $H_2$ for $\eta = 1 + \epsilon(k\cdot s)^2/(k\cdot u)^2$ ($\epsilon = 0$ and Brans–Dicke $\eta = \phi(x)$ controls pass) | `PROVED` / `COMPUTED` | `scripts/verify_bundle.py` Gate 2 (exact rational `Fraction` polynomial jet verifier) |
| **Theorem 5** | Covariant Bianchi obstruction: frame-independent closure requires constant $w$; frame-coupled matter backreaction left open | `PROVED` (frame-free); `OPEN` (frame-coupled) | Section 4.2; Gate 2 |
| **Theorem 6** | Flat-vacuum entropy transport failure ($\Delta S < 0$ for smooth Minkowski frame with $R_{kk} = 0$, $\eta_1 = 0$, $\eta_2 > 0$); entropy-stationary cut $-3/2$ identity; bifurcation boost kernel has no invariant timelike vector | `PROVED` | `lean/HorizonAlgebra.lean` (`entropy_transport_flat_vacuum_nonzero`, `entropy_stationary_second_deriv`); Gate 2 |
| **Theorem 7** | Restored-state two-channel Clausius second-law cycle obstruction $\Delta S_{\mathrm{gen}} = Q/T_{\mathrm{hot}} - Q/T_{\mathrm{cold}} < 0$, invariant under frozen-frame reciprocal compensation | `PROVED` | `lean/HorizonAlgebra.lean` (`second_law_cycle_obstruction`, `second_law_cycle_compensation_invariance`); Gate 2 |
| **Theorem 8** | Conical-defect replica derivative cancels $I_{\mathrm{reg}}$ and yields $S = A/(4\hbar G_{\mathrm{ren}})$; microscopic origin of $1/4$ remains open | `PROVED` (algebraic core); `OPEN` (microscopic origin) | `lean/HorizonAlgebra.lean` (`conical_replica_normalization`); Gate 2 |
| **Results 9–11** | 2+1D square (14 angles, $+9.17\% \pm 0.03\%$) and 3+1D cubic (5 planes, $+15.64\%$, $+26.75\%$) free-scalar area-law anisotropy; isotropic subleading mass terms ($-m/12$, $1/(24\pi)$) and isotropic IR modular $\tau$ | `COMPUTED` | `data/lattice_2d_3d_tables.json`; live AGM elliptic-integral & Jacobi Peschel recomputation in Gate 3; Gate 4 |
| **Result 12** | 2+1D & 3+1D mode-by-mode dispersion-weighted accounting: $85.5\%\text{--}88.3\%$ cancellation on plain 3+1D NN grid vs $53.7\%\text{--}62.9\%$ null model and $0.2 \pm 0.1$ isotropic-$k^4$ control; tilted 2+1D angles undecided | `COMPUTED` / `UNDECIDED` / `OPEN` | `data/modes3d_accounting.json`; live 92-node cubic-spline recomputation in Gate 3 |
| **Result 13** | Poisson–Delaunay random networks restore statistical isotropy ($-0.1\% \pm 0.6\%$ in 2+1D; $1.002 \pm 0.003$, $0.996 \pm 0.004$, $0.998 \pm 0.003$ in 3+1D); jittered cubic oscillations and fresh $L=16$ T2 replay remain open | `COMPUTED` / `OPEN` | `data/lattice_2d_3d_tables.json`; `data/species_wilson_r.json`; Gate 4 |
| **Theorem 14** | Exact sub-threshold UDW detector thermality $F(-E)/F(E) = e^{2\pi E/A}$ below $\tanh\eta_r^* = 2/\pi$ ($\le 7\times 10^{-16}$ across 159 3+1D points); supra-threshold Cherenkov heating is non-thermal | `PROVED` / `COMPUTED` | `data/detector_2d_3d.json`; Gate 4 |
| **Species & Wilson-$r$ (Results 15–17)** | Single-$\tau$ species compensation iff equal normalized ratios (`PROVED`); Wilson corner doubler mass $2rj > 0$ (`PROVED`); Dirac vs scalar gap at $r=1$ (`COMPUTED`, replayed); $r \in [0.5, 2.0]$ shifts Dirac $\eta$ by $2.543\times$/$3.865\times$ and flips 3+1D $(110)$ gap sign (`COMPUTED`) $\implies$ spin-only claim `OPEN` | `PROVED` / `COMPUTED` / `OPEN` | `lean/HorizonAlgebra.lean` (`species_compensation_ratio_iff`, `wilson_doubler_corner_mass`); `data/species_wilson_r.json`; Gate 4 |

### 1.3 Cryptographic Integrity Root Anchor

Inside the release archive, `SHA256SUMS.txt` records the exact SHA-256 digest of every file in the unpacked bundle tree (1-to-1 coverage, excluding `SHA256SUMS.txt` itself). Checking `SHA256SUMS.txt` verifies internal consistency of the unpacked files against accidental corruption, whereas the external archive SHA-256 digest published in the accompanying Zenodo deposit metadata serves as the root cryptographic integrity anchor against end-to-end tampering.

---

## 2. Local Clausius Framework, Product Invariance, and Null-Cone Algebra

### 2.1 Setup and Local Lorentz Frame

Fix a spacetime point $p$ in a four-dimensional Lorentzian manifold $(M, g)$ with signature $(-, +, +, +)$ and an orthonormal local Lorentz frame $(u, e_1, e_2, e_3)$ at $p$, where $u^a u_a = -1$, $e_i^a e_{j a} = \delta_{ij}$, and $u^a e_{i a} = 0$. Any future-pointing (or past-pointing, up to overall sign) null vector normalized to $k \cdot u = -1$ takes the form
$$
k(n) = u + \sum_{i=1}^3 n_i e_i, \qquad n = (n_1, n_2, n_3) \in S^2, \qquad n_1^2 + n_2^2 + n_3^2 = 1.
$$
Following Jacobson [1], construct a local Rindler horizon $\mathcal{H}_n$ through $p$ with generator $k(n)$ and vanishing expansion and shear at $p$ ($\theta|_p = 0$, $\sigma_{ab}|_p = 0$). Along an affine parameter $\lambda$ vanishing at $p$, the Raychaudhuri equation gives $\frac{d\theta}{d\lambda} = -\frac{1}{2}\theta^2 - \sigma^2 - R_{ab} k^a k^b$, so to leading order in $\lambda$ the cross-sectional area variation is governed by $-R_{kk} = -R_{ab} k^a k^b$.

Suppose the local horizon entropy density is $\eta(n) > 0$ and the local horizon temperature entering the Clausius balance is $T(n) = \tau(n) T_U$, where $T_U = \hbar\kappa / (2\pi)$ is the Unruh temperature for surface gravity $\kappa$ and $\tau(n) > 0$ is a dimensionless directional temperature ratio. Under the frozen-frame hypothesis ($\eta$ held constant along the short generator segment at $p$), the local Clausius identity $\delta Q = T(n)\,dS$ yields the direction-by-direction curvature-stress equation
$$
R_{ab} k^a k^b = \frac{2\pi}{\hbar\,\tau(n)\,\eta(n)}\, T_{ab} k^a k^b \qquad \forall\, n \in S^2.
$$

### 2.2 Theorem 1: Product Invariance, Null-Cone Kernel, and Resting-Dust Counterexample (`PROVED`)

**Theorem 1.** Let $F$ be any commutative field of characteristic zero (and ordered for part (d)).

- **(1a) Product-only dependence (`clausius_product_only`):** If $\tau_1 \eta_1 = \tau_2 \eta_2$, then the local curvature-stress relation $R_{kk} = \frac{2\pi}{\hbar\tau_1\eta_1} T_{kk}$ is identical to $R_{kk} = \frac{2\pi}{\hbar\tau_2\eta_2} T_{kk}$. Only the product $w(n) = \tau(n)\eta(n)$ enters.
- **(1b) Boost-rescaling invariance (`boost_rescaling_cancels`):** Rescaling the approximate boost Killing vector by any nonzero direction-dependent factor $a(n) \ne 0$ multiplies both $\delta Q$ and $T$ by $a(n)$, leaving $a\,\delta Q = (a T)\,dS \iff \delta Q = T\,dS$. Thus a mere reparameterization of the local Killing normalization cannot manufacture a physical directional temperature $\tau(n) \ne 1$.
- **(1c) Null-cone kernel (`null_kernel_metric`):** Let $X_{ab}$ be a symmetric $4\times 4$ tensor over $F$. If $k(n)^a k(n)^b X_{ab} = 0$ for all $n \in S^2$, then $X_{0i} = 0$, $X_{ij} = 0$ ($i \ne j$), $X_{11} = X_{22} = X_{33}$, and $X_{00} = -X_{11}$; that is, $X_{ab} = \phi\,g_{ab}$ for a single scalar $\phi = X_{11}$. Equivalently, the linear map $X_{ab} \mapsto k(n)^a k(n)^b X_{ab}$ maps the 10-dimensional space of symmetric $4\times 4$ tensors onto the 9-dimensional space
  $$
  H_2 = \operatorname{span}\{1, x, y, z, xy, xz, yz, x^2 - y^2, 2z^2 - x^2 - y^2\} \subset C^\infty(S^2)
  $$
  of spherical harmonics of degree $\ell \le 2$, with 1-dimensional kernel $\operatorname{span}\{g_{ab}\}$.
- **(1d) Single-state resting-dust counterexample (`resting_dust_anisotropic_counterexample`):** Fix a single pressureless dust state at rest in the frame ($T_{ab} = \rho\,u_a u_b$, so $T_{kk} = \rho$ is independent of $n$). For any $\epsilon > 0$, $\tau = 1$, and strictly positive anisotropic normalized entropy density $\eta_{\mathrm{norm}}(n) = (1 + \epsilon n_z^2)^{-1}$, the symmetric tensor $R_{ab} = \operatorname{diag}(q_0\rho, 0, 0, \epsilon q_0\rho)$ satisfies $R_{kk} = (q_0 / \eta_{\mathrm{norm}}(n)) T_{kk}$ identically for all $n \in S^2$.

Part (1d) demonstrates a sharp boundary: a single stress-energy state does *not* by itself rule out an anisotropic $w(n)$ if $1/w(n)$ lies in $H_2$. As soon as the Clausius relation is required to hold across arbitrary local matter states (including moving dust with arbitrary 3-velocity $v$), however, rigidity snaps shut.

---

## 3. Multiplier Rigidity and Frozen-Frame Reciprocal Compensation

### 3.1 Moving Dust Spans $H_2$ (`PROVED`)

Consider pressureless dust with 4-velocity $U^\mu = \gamma(1, v_1, v_2, v_3)$ and energy density $\rho > 0$. Along $k(n) = (1, n)$,
$$
T_{kk} = \rho\,(k \cdot U)^2 = \rho\gamma^2 (1 - v_1 n_1 - v_2 n_2 - v_3 n_3)^2.
$$
Expanding $(1 - v \cdot n)^2$ as a polynomial in $(v_1, v_2, v_3)$ yields the 10 coefficient functions $\{1, -2n_i, n_i^2, 2n_i n_j\}$ on $S^2$. Reducing modulo $n_1^2 + n_2^2 + n_3^2 = 1$, their span has exact rank $9 = \dim H_2$ (verified identically over $\mathbb{Q}$ in `scripts/verify_bundle.py`, Gate 2). Requiring $R_{kk} = \frac{2\pi}{\hbar w(n)} T_{kk}$ to admit a symmetric Ricci tensor $R_{ab}$ (so that $R_{kk} \in H_2$) for all dust velocities therefore imposes the exact multiplier condition:
$$
h(n)\,q(n) \in H_2 \qquad \forall\, q \in H_2, \qquad \text{where } h(n) = \frac{1}{w(n)}.
$$
Because $1 \in H_2$, taking $q = 1$ already implies $h \in H_2$; hence $h$ is a degree-$\le 2$ polynomial on $S^2$, and the condition reduces to $h(n)\,n_i n_j \in H_2$ for the six quadratic monomials $n_i n_j$.

### 3.2 Theorem 2: The Multiplier Rigidity Core Lemma (`PROVED`)

**Theorem 2 (`core_lemma`, `core_lemma_const_on_sphere`).** Let $F$ be any commutative field of characteristic zero, and let
$$
h(x, y, z) = a + b_1 x + b_2 y + b_3 z + c_{11} x^2 + c_{22} y^2 + c_{33} z^2 + c_{12} xy + c_{13} xz + c_{23} yz
$$
be a quadratic polynomial over $F$. Suppose that for each of the six pairs $(x_i, x_j) \in \{(x,x), (y,y), (z,z), (x,y), (x,z), (y,z)\}$, there exists a quadratic polynomial $q_{ij}$ over $F$ such that
$$
h(x, y, z)\,x_i x_j = q_{ij}(x, y, z) \qquad \text{for all } (x, y, z) \in F^3 \text{ with } x^2 + y^2 + z^2 = 1.
$$
Then $b_1 = b_2 = b_3 = c_{12} = c_{13} = c_{23} = 0$ and $c_{11} = c_{22} = c_{33}$. Consequently, on the unit sphere $x^2 + y^2 + z^2 = 1$, $h(x, y, z) = a + c_{11}$ is strictly constant.

**Machine-checked proof architecture.** In `lean/HorizonAlgebra.lean`, Theorem 2 is proved with zero Mathlib dependencies and zero `Classical.choice` by evaluating the six identities at **52 explicit rational points** $(p/d, q/d, s/d) \in S^2(\mathbb{Q})$ with denominators $d \in \{1, 3, 7, 9\}$ (`sphere_points_52_on_unit_sphere`). Clearing $d^4$ yields 52 exact linear rows in $\mathbb{Z}^{70}$ (10 coefficients of $h$ plus $6 \times 10 = 60$ coefficients of the six quadratics $q_{ij}$). Eight exact sparse integer linear combinations (`core_cert_52_valid`, 35 nonzero weights per target, exact cleared denominators $D_t$ up to 40 decimal digits) eliminate all 60 auxiliary variables and isolate $D_t b_1, D_t b_2, D_t b_3, D_t c_{12}, D_t c_{13}, D_t c_{23}, D_t (c_{11} - c_{22}), D_t (c_{22} - c_{33}) = 0$. Characteristic zero divides out $D_t \ne 0$. Non-vacuity is witnessed by the constant polynomial $h \equiv 1$ (`core_lemma_nonvacuous`) and by constructing the concrete ordered field of rationals `Q` (`q_ordered_field_nonvacuous`), while planted dipole rejection (`core_lemma_rejects_dipole_nz`) proves $h = n_z$ implies `False`.

Complementarily, `scripts/verify_bundle.py` (Gate 2) solves the linear multiplier system directly over $\mathbb{Q}$ for both degree-$\le 2$ (basis dimension $9$, matrix rank $8$, nullspace dimension $1$) and degree-$\le 4$ polynomials on $S^2$ (basis dimension $25$, matrix rank $24$, nullspace dimension $1$), confirming that constants are the sole multipliers, and rejects planted anisotropic tests $w = 1 + 0.3\,n_z$, $w = 1 + 0.1\,K_4(n)$ (where $K_4 = x^4 + y^4 + z^4 - 3/5$ is the cubic harmonic), and half-compensated $\tau = (1 + \frac{1}{2}\epsilon K_4)^{-1}$.

### 3.3 Theorem 3: Frozen-Frame Reciprocal Compensation (`PROVED`)

**Theorem 3 (`frozen_frame_reciprocal_compensation`, `frozen_frame_einstein_coupling`).** In a frozen local frame, let $\eta(n) = \eta_*\,(1 + \epsilon n_z^2)$ (or $\eta_* (1 + \epsilon K_4(n))$ for small $\epsilon$) with $\epsilon > 0$, $\eta_* > 0$, and set $\tau(n) = (1 + \epsilon n_z^2)^{-1}$. Then:
1. $\tau(n) > 0$ for all $n \in S^2$ (in any ordered characteristic-zero field);
2. $\tau(n)\eta(n) = \eta_*$ identically;
3. The local Clausius equation reduces to $R_{kk} = \frac{2\pi}{\hbar\eta_*} T_{kk} = 8\pi G_* T_{kk}$ with effective Newton constant $G_* = \frac{1}{4\hbar\eta_*}$, identically recovering Einstein's equation $G_{ab} + \Lambda g_{ab} = 8\pi G_* T_{ab}$ after applying the contracted Bianchi identity $\nabla^a G_{ab} = 0$ and energy-momentum conservation $\nabla^a T_{ab} = 0$.

Thus, within a *frozen* local frame, Einstein's equation does not individually forbid directional $\eta(n)$: it forbids only directional variation in the product $w(n) = \tau(n)\eta(n)$. Three independent walls—dynamical-frame geometry (Section 4), second-law thermodynamics (Section 5), and microscopic lattice/detector physics (Sections 6–7)—then determine whether reciprocal compensation is physically realizable.

---

## 4. Dynamical-Frame Obstruction, Entropy Transport, and Non-Equilibrium Geometry

### 4.1 Theorem 4: Dynamical-Frame Second-Derivative Jet Obstruction (`PROVED` / `COMPUTED`)

Once the microscopic frame field $(u(x), s(x))$ that defines the preferred spatial directions varies smoothly across spacetime (Assumptions A1–A10: local Lorentzian metric, smooth timelike unit vector $u$, smooth spacelike unit vector $s$ orthogonal to $u$, local entropy density $\eta = \eta(x, k)$ homogeneous of degree $0$ in $k$, Raychaudhuri evolution along null generators with $\theta|_p = 0, \sigma_{ab}|_p = 0$, and local Clausius relation without external entropy production), the second derivative of $S = \int \eta\,dA$ along the null generator acquires an extra transport term:
$$
\frac{d^2(\eta\,dA)}{d\lambda^2}\bigg|_p = \left(\nabla_k\nabla_k\eta - \eta R_{kk}\right) dA_p \qquad (\text{at a point with } \nabla_k\eta|_p = 0).
$$
Dividing by $\eta$, the Clausius relation demands that $\eta^{-1}\nabla_k\nabla_k\eta$ itself lie in $H_2$ (a quadratic form in $k$) whenever $R_{kk} - c\,T_{kk} \in H_2$.

Consider the explicit direction-dependent model
$$
\eta(\lambda) = 1 + \epsilon\,\frac{(k \cdot s(\lambda))^2}{(k \cdot u(\lambda))^2}
$$
on flat Minkowski spacetime around $p = 0$, where $u(0) = (1, 0, 0, 0)$, $s(0) = (0, 1, 0, 0)$, all first-order derivatives vanish at $p$, and the second-derivative Taylor jets of $u^i$ ($i \in \{1, 2, 3\}$, 10 symmetric pairs each, 30 jets) and $s^\mu$ ($\mu \in \{0, 1, 2, 3\}$, 10 symmetric pairs each, 40 jets) give `70` independent second-derivative jet parameters. Differentiating twice along $x^\mu(\lambda) = \lambda k^\mu$ gives
$$
\frac{d^2\eta}{d\lambda^2}\bigg|_{\lambda=0} = 2\epsilon\left(n_x \frac{d^2(k\cdot s)}{d\lambda^2}\bigg|_0 + n_x^2 \frac{d^2(k\cdot u)}{d\lambda^2}\bigg|_0\right).
$$
Exact rational polynomial reduction on $S^2$ (`scripts/verify_bundle.py`, Gate 2) verifies:
- The chain-rule identity holds with exact residual `0`.
- Out of the **`70`** independent second-derivative jet parameters, **`63`** produce $O(\epsilon)$ coefficients in $\eta^{-1}\nabla_k\nabla_k\eta$ that **leave $H_2$** (carrying degree-3 and degree-4 spherical harmonics that cannot be absorbed by any symmetric tensor $R_{ab}$).
- **Controls:** Setting $\epsilon = 0$ yields identically zero jet contribution, and a pure scalar-field Brans–Dicke / Eling–Guedens–Jacobson entropy density $\eta = \phi(x)$ [2] yields $k^a k^b \nabla_a \nabla_b \phi$, which lies strictly inside $H_2$ for all second-derivative jets.

### 4.2 Theorem 5: Covariant Bianchi Obstruction (`PROVED` / `OPEN`)

In standard Jacobson thermodynamics, taking the divergence of $R_{ab} + \Phi g_{ab} = \frac{2\pi}{\hbar w} T_{ab}$ and invoking the contracted Bianchi identity $\nabla^a(R_{ab} - \frac{1}{2}R g_{ab}) = 0$ together with $\nabla^a T_{ab} = 0$ fixes $\Phi = -\frac{1}{2}R + \Lambda$ when $w$ is constant. If $w$ depended on spacetime position without extra geometric fields, $\nabla^a(w^{-1} T_{ab}) = T_{ab}\nabla^a(w^{-1}) \ne 0$ would conflict with $\nabla^a G_{ab} = 0$. A direction-dependent $w(n)$ cannot even be written covariantly without introducing an explicit frame/aether field $(u, e_i)$; in the frame-independent setting, closure forces $w$ to be constant. The fully coupled dynamical aether + matter backreaction problem (where energy-momentum exchanges between matter and a dynamical frame field, as in Einstein–aether theory) is outside the frame-free derivation and remains explicitly `OPEN`.

### 4.3 Theorem 6: Flat-Vacuum Entropy Transport Failure and Bifurcation Boost Kernel (`PROVED`)

**Theorem 6.** Along a past-directed null generator with affine parameter $\lambda = -\epsilon$ ($\epsilon > 0$), expanding $\eta(\lambda) = \eta_0 + \eta_1 \lambda + \frac{1}{2}\eta_2 \lambda^2 + O(\lambda^3)$ and solving Raychaudhuri's equation with $\theta(0) = 0, \sigma_{ab}(0) = 0$ yields
$$
\frac{\Delta S}{dA_p} = \epsilon\,\eta_1 + \frac{1}{2}\epsilon^2\left(\eta_0 R_{kk} - \eta_2\right) + O(\epsilon^3).
$$
- **(6a) Flat-vacuum obstruction (`entropy_transport_flat_vacuum_nonzero`):** In flat Minkowski spacetime ($R_{kk} = 0$), choose the smooth unit timelike-spacelike boost frame
  $$
  u(t) = (\cosh(b t^2), 0, 0, -\sinh(b t^2)), \qquad e_3(t) = (-\sinh(b t^2), 0, 0, \cosh(b t^2)), \qquad b > 0,
  $$
  and null vector $k = (1, \sqrt{3}/2, 0, 1/2)$ with $\eta(n) = \eta_{\mathrm{ref}}(1 + c\,n_z^2)$, $c > 0$. At $p = 0$, $\eta_1 = 0$ and $\eta_2 = \frac{3}{2}\eta_{\mathrm{ref}} c b > 0$, producing strictly nonzero entropy change $\Delta S / dA_p = -\frac{3}{4}\eta_{\mathrm{ref}} c b \epsilon^2 < 0$ in flat vacuum ($T_{kk} = 0, R_{kk} = 0$). More generally, for any ordered characteristic-zero field with $\eta_0, a, \epsilon > 0$, $\eta_1 = 0$, $\eta_2 = 2\eta_0 a$, and $R_{kk} = 0$, $\Delta S / dA_p = -\eta_0 a \epsilon^2 < 0$.
- **(6b) Entropy-stationary cut (`entropy_stationary_second_deriv`):** Attempting to cancel the first-order term $\eta_1$ by choosing an entropy-stationary cross-section with nonzero initial expansion $\theta_0 = -\eta_1 / \eta_0$ substitutes into the second derivative $\frac{d^2(\eta\,dA)}{d\lambda^2} / dA_p = \eta_2 + 2\eta_1\theta_0 + \eta_0(\theta'_0 + \theta_0^2)$ with Raychaudhuri $\theta'_0 = -\frac{1}{2}\theta_0^2 - \sigma^2 - R_{kk}$ to give the exact identity
  $$
  \frac{1}{dA_p}\frac{d^2(\eta\,dA)}{d\lambda^2}\bigg|_p = \eta_2 - \frac{3}{2}\,\frac{\eta_1^2}{\eta_0} - \eta_0\left(R_{kk} + \sigma^2\right),
  $$
  leaving both $\eta_2$ and the quadratic $-\frac{3}{2}\eta_1^2/\eta_0$ term uncancelled (as in the non-equilibrium entropy production analyses of Eling–Guedens–Jacobson [2] and Chirco–Liberati [3]).
- **(6c) Bifurcation boost kernel (`PROVED`, Gate 2):** The generator $B = e_0 \wedge e_3$ of local Rindler boosts on the bifurcation 2-surface acts on any vector $s = (s_0, s_1, s_2, s_3)$ with $B s = (s_3, 0, 0, s_0)$. Hence $B s = 0$ forces $s_0 = s_3 = 0$, so $s^a s_a = s_1^2 + s_2^2 \ge 0$: no unit timelike vector ($s^a s_a = -1$) can be invariant under the local Rindler boost.

---

## 5. Thermodynamic Second-Law Cycle Obstruction and Conical Replica Normalization

### 5.1 Theorem 7: Restored-State Two-Channel Second-Law Obstruction (`PROVED`)

Suppose a physical mechanism attempted to maintain frozen-frame reciprocal compensation $\tau(n)\eta(n) = \eta_*$ by realizing unequal operational horizon temperatures $0 < T_{\mathrm{cold}} < T_{\mathrm{hot}}$ along two directions $n_1, n_2 \in S^2$ (for example, $T_{\mathrm{cold}} = T(n_1)$ and $T_{\mathrm{hot}} = T(n_2)$ at equal surface gravity $\kappa$).

**Theorem 7 (`second_law_cycle_obstruction`, `second_law_cycle_compensation_invariance`).** Over any ordered field of characteristic zero, let a closed thermodynamic cycle restore the state of the horizon, local frame, and any transfer apparatus so that $S_{\mathrm{final}} = S_{\mathrm{initial}}$, while extracting heat $Q > 0$ from the colder directional channel $T_{\mathrm{cold}}$ and depositing heat $Q$ into the hotter directional channel $T_{\mathrm{hot}}$ ($0 < T_{\mathrm{cold}} < T_{\mathrm{hot}}$). Then the net generalized entropy change satisfies
$$
\Delta S_{\mathrm{gen}} = (S_{\mathrm{final}} - S_{\mathrm{initial}}) + \frac{Q}{T_{\mathrm{hot}}} - \frac{Q}{T_{\mathrm{cold}}} = -Q\,\frac{T_{\mathrm{hot}} - T_{\mathrm{cold}}}{T_{\mathrm{cold}} T_{\mathrm{hot}}} < 0.
$$
Because the identity depends solely on $S_{\mathrm{final}} = S_{\mathrm{initial}}$ (state-function restoration) and $T_{\mathrm{cold}} < T_{\mathrm{hot}}$, frozen-frame reciprocal compensation $\tau(n)\eta(n) = \eta_*$ cannot rescue a cycle between two physically distinct equilibrium temperatures: violating thermal isotropy at equal surface gravity violates the Clausius statement of the second law.

### 5.2 Theorem 8: Conical-Defect Replica Normalization (`PROVED` Algebraic Core; Microscopic Origin `OPEN`)

In Euclidean quantum gravity and entanglement-entropy renormalization (Wald [4], Susskind–Uglum [5], Solodukhin [6], Cooperman–Luty [7]), introducing a conical deficit angle $2\pi(1 - \beta)$ at the entangling horizon yields a Euclidean effective action $I_E(\beta)$ whose regular bulk contribution scales linearly in $\beta$ while the Einstein–Hilbert curvature at the cone contributes a localized term proportional to $(1 - \beta) A / (4 G_{\mathrm{ren}})$:
$$
I_E(1) = I_{\mathrm{reg}}, \qquad I'_E(1) = I_{\mathrm{reg}} + \frac{A}{4 G_{\mathrm{ren}}}.
$$
**Theorem 8 (`conical_replica_normalization`).** Over any characteristic-zero field with $G_{\mathrm{ren}} \ne 0$ and $\hbar \ne 0$, the replica entropy derivative cancels $I_{\mathrm{reg}}$ identically:
$$
S = \frac{1 \cdot I'_E(1) - I_E(1)}{\hbar} = \frac{A}{4\hbar G_{\mathrm{ren}}}.
$$
This algebraic identity explains why covariant UV divergences that renormalize $1/(4G)$ preserve isotropic proportionality between $S$ and $A$ once $G_{\mathrm{ren}}$ is isotropic, and why non-covariant lattice cutoffs (Sections 6–7) split UV area-law anisotropy from the cutoff-independent subleading terms. Importantly, Theorem 8 is strictly an algebraic normalization identity within the replica framework; **the microscopic quantum-gravity origin of the factor $1/4$ itself remains `OPEN`**.

---

## 6. Lattice Entanglement Entropy, Mode-by-Mode Accounting, Random Networks, and UDW Detectors

To test what actual microscopic quantum fields do on discrete regulators, we summarize and computationally verify the primary 2+1D and 3+1D free-field calculations stored in `data/lattice_2d_3d_tables.json`, `data/modes3d_accounting.json`, and `data/detector_2d_3d.json`, together with live pure-stdlib recomputations in `scripts/verify_bundle.py`.

### 6.1 Free Scalar Area-Law Anisotropy in 2+1D and 3+1D (`COMPUTED`)

Using Peschel's Gaussian correlation-matrix method [8] on infinite translationally invariant lattices (dimensionally reduced to 1D half-chains labeled by transverse momenta), the area-law entropy density $\eta(\hat{n}, m)$ of a free massive scalar field exhibits clear orientation dependence:

**2+1D square lattice (14 rational cut directions; `lattice_2d`):**
- Along the $(1, 1)$ diagonal ($45^\circ$), the excess $\eta(45^\circ)/\eta(0^\circ) - 1$ decreases smoothly with mass $m$ from $+13.76\%$ ($m=0.5$) through $+11.56\%$ ($m=0.25$), $+10.4\%$ ($m=0.125$), $+9.8\%$ ($m=0.0625$), and $+9.5\%$ ($m=0.03125$) to a **massless limit of $+9.17\% \pm 0.03\%$** ($\eta(45^\circ)/\eta(0^\circ) = 0.08455 / 0.07745 = 1.09165$).
- Across all 14 rational cuts $(p, q)$ in the octant, the massless ratio is non-monotonic in angle and peaks near $33.69^\circ$ at cut $(3, 2)$ with ratio $1.1071$, bounded above by the combinatorial link-counting ratio $(|p| + |q|)/\sqrt{p^2 + q^2} \le \sqrt{2}$ (strictly below for every off-axis cut; verified across all 14 cuts in Gate 4).
- A direct real-space $60\times 60$ torus computation at $m = 0.25$ reproduces the infinite-lattice ratio to five decimals: $1.11556 = 1.11556$. Adding next-nearest-neighbor couplings ($w = 1/4$ isotropic-$k^4$ stencil) at $m = 0.1$ reduces but does not eliminate the ratio ($1.0820$ vs $1.1014$ for plain NN).
- In contrast to the UV area term, the subleading linear mass coefficient $e_1$ in $\eta(\theta, m) = e_0(\theta) + e_1(\theta) m + \dots$ equals the continuum exact value $-1/12 = -0.083333\dots$ [9, 10] across all six free-fit angles (`[-0.08334, -0.08331]`), isotropic to better than $0.1\%$.

**3+1D cubic lattice (5 crystal planes; `lattice_3d`):**
- Relative to the $(1, 0, 0)$ face ($\eta_{(100)}(0) = 0.024264$), the massless area-law ratios are:
  - $(1, 1, 0)$: **$1.1564 \pm 0.0005$** ($+15.64\%$)
  - $(2, 1, 0)$: **$1.1589 \pm 0.0005$** ($+15.89\%$)
  - $(1, 1, 1)$: **$1.2675 \pm 0.0005$** ($+26.75\%$)
  - $(2, 1, 1)$: **$1.2583 \pm 0.0005$** ($+25.83\%$)
- Out-of-sample checks at $m = 0.03$ and $m = 0.02$ match the fitted curve to $3\times 10^{-5}$: predicted $(1,1,1)/(1,0,0)$ ratios $1.267947$ and $1.267723$ vs directly computed $1.267919$ and $1.267694$.
- The subleading logarithmic mass coefficient of $m^2 \ln m$ lies in $[0.01297, 0.01317]$ across crystal planes, matching the Hertzberg–Wilczek continuum value $1/(24\pi) = 0.013263$ [10] to within $2.2\%$. A spherical-shell control reproduces Srednicki's coefficient $0.2950\,R^2$ vs $0.30\,R^2$ [11].
- Gate 3 of `scripts/verify_bundle.py` recomputes the exact 2+1D $(1,0),(1,1)$ and 3+1D $(1,0,0),(1,1,0),(1,1,1)$ free-scalar ratios live in pure Python stdlib via Gauss's arithmetic-geometric mean elliptic integral $K(k')/K(k) = \operatorname{AGM}(1, k') / \operatorname{AGM}(1, k)$ and cross-checks the closed-form 1D half-chain entropy against direct Jacobi symmetric diagonalization of the Peschel correlation matrix.

### 6.2 Long-Wavelength Modular Temperature and Mode-by-Mode Accounting (`COMPUTED` / `UNDECIDED` / `OPEN`)

Does the lattice modular Hamiltonian supply the reciprocal $\tau(n) = 1/\eta_{\mathrm{norm}}(n)$ needed by Theorem 3?

1. **Long-wavelength modular slope (zero compensation, `COMPUTED`):** Extracting the effective inverse temperature from the low-momentum modular spectrum (verified against the 1+1D Bisognano–Wichmann slope $2\pi \approx 6.2821$ and $c/3 = 0.3332$ at $m=0.01$ [12]) gives $\tau(0^\circ) = 0.9997$ vs $\tau(45^\circ) = 0.9998$ at $m = 0.05$ in 2+1D (ratio $1.00\text{--}1.013 \pm 0.02$, leaving the product $w$ anisotropic at $1.09 \pm 0.03$), and $\tau(111)/\tau(100) = 0.9996$ at $p = 0.05, m = 0.1$ in 3+1D. Long-wavelength modular thermality is isotropic and supplies **zero** reciprocal compensation.
2. **2+1D mode-by-mode near-miss vs tilted angles (`COMPUTED` / `UNDECIDED`):** Weighting each transverse momentum sector by its own 1D modular slope yields a surprising near-cancellation at $45^\circ$ on the plain NN square grid ($R_\Theta = 1.0183\text{--}1.0223$, fractional cancellation $f \approx 0.82\text{--}0.83$ for $m \in [0.05, 0.5]$). However, on the NNN $w = 1/4$ control grid the cancellation disappears ($R_\Theta = 1.096\text{--}1.098$ vs $R_\eta = 1.0820$, median $f = -0.10$ at $45^\circ$), and on tilted plain-NN cuts $(4,1), (3,1), (2,1), (3,2)$ at $N = 100, m = 0.25$ the cancellation drops to $f \approx 0.35\text{--}0.45$ with $\pm 0.2$ finite-size systematic uncertainty (`UNDECIDED`).
3. **3+1D exact reduced-sector mode-by-mode accounting (`modes3d`, `COMPUTED` / `OPEN`):** On the 3+1D nearest-neighbor cubic grid, cuts $(1,0,0)$, $(1,1,0)$, and $(1,1,1)$ each reduce exactly to 1D chains $H_\perp = A(k_\perp)(r + 1 - \cos q)$ parameterized by a single dimensionless ratio $r = B(k_\perp)/A(k_\perp)$, with closed-form elliptic-integral entropy `shalf_of_r(r)` and modular slope table `s1_table_main(r)` (92 exact nodes in `data/modes3d_accounting.json`, recomputed live via a pure-stdlib cubic spline in Gate 3). Results:
   - **Plain NN cubic grid:** At $m = 0.25$, $F_{\mathrm{raw}} = 0.867$ $(110)$ and $0.885$ $(111)$, and IR-normalized $F_{\mathrm{norm}} = 0.855$ $(110)$ and $0.876$ $(111)$ (massless limit $F_{\mathrm{norm}} = 0.864$ and $0.883$; numerical error $< 2\times 10^{-6}$, raw-vs-normalized definitional spread $\approx 0.01$ at $m=0.25$).
   - **Null velocity-only model:** Replacing the full modular slope by a trivial continuum-like group-velocity proxy already yields $F_{\mathrm{norm}} = 0.537$ $(110)$ and $0.629$ $(111)$.
   - **Isotropic-$k^4$ next-neighbor control grid:** Adding next-nearest-neighbor couplings drops the 3+1D cancellation to $F_{\mathrm{norm}} \in [0.177, 0.252]$ $(110)$ and $[0.215, 0.262]$ $(111)$ (overall $0.2 \pm 0.1$, and $-0.159\text{ to }-0.093$ in 2+1D).
   - **Conclusion:** The $85\text{--}88\%$ cancellation is a nearest-neighbor dispersion effect rather than a general lattice compensation law; whether the mode-weighted quantity $\Theta$ carries a physical Clausius temperature interpretation remains `OPEN`.

### 6.3 Poisson–Delaunay Random Networks and Jittered Lattices (`COMPUTED` / `OPEN`)

Because regular lattices explicitly break rotational symmetry at the cutoff, a natural check is whether statistically isotropic discrete regulators—specifically Poisson–Delaunay triangulations with cotangent Laplacian weights—eliminate the directional anisotropy:

- **2+1D Poisson–Delaunay ($m = 0.8$, 949 realizations, $L \in \{16, 24, 32, 40, 48\}$):** Raw diagonal excess is $+1.4\% \pm 0.6\%$; subtracting a planted $1.5\%$ square-torus boundary-geometry offset leaves **$-0.1\% \pm 0.6\%$** (versus $+16.1\%$ on the regular square lattice at $m = 0.8$). Per-sample fluctuations decay with cut length as $\mathrm{RMS} \approx 1.4 / \sqrt{2L}$.
- **3+1D Poisson–Delaunay ($m = 0.7$, pooled $L \ge 10$):** Directional ratios relative to $(1,0,0)$ are **$1.002 \pm 0.003$** for $(1,1,0)$, **$0.996 \pm 0.004$** for $(1,1,1)$, and **$0.998 \pm 0.003$** for $(2,1,0)$ (at $m = 0.4, L = 14$, 36 samples: $1.004 \pm 0.005$, $0.998 \pm 0.006$, $1.008 \pm 0.005$), with per-sample standard deviation scaling as $\mathrm{area}^{-0.44}$.
- **Random-network T2 plateau ($m\ell = 0.7$):** Across $n = 120$ archived largest boxes ($L = 12, 16$), the pooled area-law coefficient is $\alpha = 0.03153271 \pm 0.00005753$, which sits $14.30930\times$ above the smooth proper-time continuum reference $\alpha_{\mathrm{PT}} = 0.0022036518$ (reflecting the distinct graph UV regulator; a fresh independent $L = 16$ ensemble replay remains `OPEN`).
- **Jittered cubic grids (`OPEN`):** Perturbing a regular 3D cubic lattice by Gaussian vertex jitter of amplitude $\sigma$ does *not* monotonically wash out anisotropy: the $(1,1,1)/(1,0,0)$ ratio oscillates ($1.327$ at $\sigma = 0.4$, $0.917$ at $\sigma = 1.0$, $1.072$ at $\sigma = 2.5$, $0.955$ at $\sigma = 3.5$). The microscopic mechanism of this jitter oscillation remains `OPEN`.

### 6.4 Theorem 14: Unruh–DeWitt Detector Thermality on Lorentz-Violating Lattices (`PROVED` / `COMPUTED`)

To test operational horizon temperature directly, consider a uniformly accelerated Unruh–DeWitt (UDW) monopole detector [13] with proper acceleration $A$ moving along spatial direction $\hat{n}$ in a lattice scalar vacuum (in the boosted frame where the lattice moves at rapidity $\eta_r$, $v = \tanh\eta_r$, following Husain–Louko [14], Benkel et al. [15], and Del Porro et al. [16]).

**Theorem 14 (`PROVED` / `COMPUTED`).** Let $\omega(k)$ be the lattice dispersion relation on the fundamental Brillouin zone $\mathrm{BZ}$.
1. **Exact sub-threshold thermality:** Whenever the Doppler-shifted frequency $\Omega(k) = \omega(k) - v\,k_\parallel$ satisfies $\Omega(k) > 0$ for all $k \in \mathrm{BZ} \setminus \{0\}$, the stationary transition-rate ratio obeys exact isotropic KMS detailed balance at the Unruh temperature $T_U = A / (2\pi)$:
   $$
   \frac{F(-E)}{F(E)} = e^{2\pi E / A} \qquad \text{(independent of direction } \hat{n}\text{)}.
   $$
   Numerically, the maximum deviation from $e^{2\pi E / A}$ across the sub-threshold scan is $\le 6.7\times 10^{-16}$ in 2+1D and $\le 7.0\times 10^{-16}$ across all 159 scan points in 3+1D (`data/detector_2d_3d.json`, Gate 4).
2. **Exact Cherenkov threshold:** For the massless nearest-neighbor dispersion $\omega^2(k) = 2\sum_i (1 - \cos k_i)$, the minimum phase velocity along the axis and diagonal directions $(1,0), (1,1)$ in 2+1D and $(1,0,0), (1,1,0), (1,1,1)$ in 3+1D occurs at the Brillouin-zone boundary and equals $v_* = \tanh\eta_r^* = 2/\pi \approx 0.63662$, giving the shared threshold rapidity $\eta_r^* = \operatorname{artanh}(2/\pi) \approx 0.75247$. Higher-index 3+1D planes sit slightly lower at $\eta_r^* = 0.671$ for $(2,1,0)$ and $0.675$ for $(2,1,1)$; adding mass $m > 0$ raises the threshold slightly (e.g., $0.7861, 0.7693, 0.7636$ at $m = 0.5$). On the isotropic-$k^4$ control stencil, the thresholds split sharply by direction ($0.7525$ vs $0.5761$ in 2+1D; $0.7525, 0.4849, 0.3856$ in 3+1D).
3. **Finite-window and supra-threshold tests:** Finite-duration Gaussian switching windows in 2+1D keep $T_{\mathrm{diag}}/T_{\mathrm{axis}} \in [0.988, 1.005]$ (NN) and $[0.968, 1.010]$ (control), nowhere near the $1/1.0917 \approx 0.916$ needed to compensate $\eta$. Above the Cherenkov threshold ($\eta_r > \eta_r^*$), $\Omega(k)$ changes sign and Cherenkov radiation breaks KMS thermality [14, 16]. In 3+1D, a narrow supra-threshold window ($\eta_r \approx 0.82\text{--}0.98$, e.g., $A = 0.4, \eta_r = 0.90$) shows Cherenkov-heated effective ratios $T_{(110)}/T_{(100)} = 0.842$ and $T_{(111)}/T_{(100)} = 0.771$ (with $T_{\mathrm{eff}}/T_U \approx 1.7, 1.4, 1.3$), which reverse sign to $1.044$ and $1.034$ by $\eta_r = 1.15$. This ordering is non-thermal Cherenkov heating rather than a Clausius horizon temperature.

---

## 7. Species Comparison, Independent Replay, and Wilson-$r$ Regulator Sensitivity

### 7.1 Algebraic Species-Compensation Criterion and Wilson Doubler Mass (`PROVED`)

Suppose two distinct quantum field species (such as a real scalar and a Dirac fermion) share the same background spacetime and the same horizon temperature ratio $\tau(n)$.

**Species-Compensation Ratio Lemma (`species_compensation_ratio_iff`, `PROVED`).** Over any characteristic-zero field, given nonzero entropy densities $\eta_1(n), \eta_1(n_0), \eta_2(n), \eta_2(n_0)$, there exist nonzero $\tau(n), \tau(n_0)$ satisfying both $\tau(n)\eta_1(n) = \tau(n_0)\eta_1(n_0)$ and $\tau(n)\eta_2(n) = \tau(n_0)\eta_2(n_0)$ if and only if the normalized directional anisotropy profiles coincide:
$$
\frac{\eta_1(n)}{\eta_1(n_0)} = \frac{\eta_2(n)}{\eta_2(n_0)}.
$$
Equivalently, any verified mismatch between species ratios rules out a single species-independent geometric $\tau(n)$ compensating both simultaneously.

**Wilson-Dirac Corner Doubler Mass Lemma (`wilson_doubler_corner_mass`, `PROVED`).** On a $d$-dimensional cubic lattice with Wilson parameter $r > 0$, the Wilson mass term $M_W(k) = r\sum_{i=1}^d (1 - \cos k_i)$ evaluates at any Brillouin-zone corner having $j \ge 1$ components equal to $\pi$ (and the remaining $d - j$ equal to $0$) to $2 r j > 0$, lifting all $2^d - 1$ fermion doublers while leaving only $k = 0$ ($j = 0$) massless.

### 7.2 Dirac vs Scalar at Fixed $r = 1$ and Independent Replay (`COMPUTED`)

At the standard Wilson parameter $r = 1$ (`data/species_wilson_r.json`), small-mass extrapolations of Wilson-Dirac vs free-scalar area-law ratios yield:

| Dimension & Cut Ratio | Scalar $R_S$ | Wilson-Dirac $R_D$ ($r=1$) | Relative Residual $100(R_D/R_S - 1)$ |
|---|---:|---:|---:|
| 2+1D $(1,1)/(1,0)$ | $1.09165$ | $1.11833$ | $+2.444\%$ |
| 3+1D $(1,1,0)/(1,0,0)$ | $1.15644$ | $1.16136$ | $+0.425\%$ |
| 3+1D $(1,1,1)/(1,0,0)$ | $1.26746$ | $1.26178$ | $-0.448\%$ |

All benchmark controls passed: 1+1D critical Wilson ring ($L = 8192$) log coefficient $0.333334$ vs exact $c/3 = 1/3$; four-component to two-component Clifford halving $|S_4 - 2S_2| \le 1.2\times 10^{-12}$; 2+1D right-angle corner coefficient $0.023368$ vs Casini–Huerta's $0.02329$ [9]. An independent code replay (`ACCEPTED WITH FIXES`) confirmed matched $64^2$ 3+1D ratios at $m = 0.1$ (Dirac $1.16373, 1.26633$ vs scalar $1.15838, 1.27085$), while flagging a critical question: is the gap between $R_D$ and $R_S$ a spin-intrinsic property or an artifact of the Wilson regulator parameter $r$?

### 7.3 Wilson-$r$ Regulator Sensitivity Scan (`COMPUTED`; Spin-Only Claim `OPEN`)

Scanning the Wilson parameter across $r \in \{0.5, 0.75, 1.0, 1.5, 2.0\}$ in 2+1D ($m = 0.1$, $N_t = 512, N = 90, Q = 2048$) and $r \in \{0.5, 1.0, 2.0\}$ in 3+1D ($m = 0.1$, $N_t = 64, N = 90, Q = 2048$) resolves that question unambiguously (`data/species_wilson_r.json`, Gate 4):

| Dim & Cut | $r = 0.5$ | $r = 0.75$ | $r = 1.0$ | $r = 1.5$ | $r = 2.0$ | Scalar ($m=0.1$) |
|---|---:|---:|---:|---:|---:|---:|
| 2+1D $\eta_{(1,0)}$ (Dirac) | $0.315101$ | $0.251420$ | $0.208928$ | $0.155855$ | $0.123908$ | $0.069501$ |
| 2+1D $R_D - R_S$ | $+0.020551$ | $+0.024321$ | $+0.022856$ | $+0.015195$ | $+0.006908$ | $R_S = 1.101400$ |
| 3+1D $\eta_{(1,0,0)}$ (Dirac) | $0.372589$ | — | $0.206180$ | — | $0.096393$ | $0.023867$ |
| 3+1D $(1,1,0)$ gap $R_D - R_S$ | **$-0.006861$** | — | **$+0.005351$** | — | **$+0.003181$** | $R_S = 1.158383$ |
| 3+1D $(1,1,1)$ gap $R_D - R_S$ | $-0.021254$ | — | $-0.004515$ | — | $-0.011356$ | $R_S = 1.270849$ |

Three quantitative findings stand out:
1. **Large bare amplitude shift:** Moving $r$ from $0.5$ to $2.0$ shifts the Dirac axis entropy density $\eta_{\mathrm{axis}}$ by **`2.543x`** in 2+1D and **`3.865x`** in 3+1D.
2. **Large gap drift in 2+1D:** The 2+1D $(1,1)/(1,0)$ gap drops by more than a factor of three between $r = 0.75$ ($+0.024321$) and $r = 2.0$ ($+0.006908$), far exceeding the tiny numerical allowance ($2.23\times 10^{-6}$ at $r = 1$).
3. **Sign reversal in 3+1D:** Along $(1,1,0)/(1,0,0)$, the Dirac-minus-scalar gap **reverses sign**, changing from $-0.006861$ at $r = 0.5$ to $+0.005351$ at $r = 1.0$ and $+0.003181$ at $r = 2.0$.

Therefore, while the Species-Compensation Ratio Lemma is an exact algebraic theorem and the fixed-$r = 1$ discrepancy is numerically reproducible, the observed Dirac-vs-scalar ratio difference is strongly regulator-dependent. Any claim of a regulator-independent, spin-only anisotropy fingerprint remains strictly **`OPEN`**. Recent lattice and continuum entanglement literature—including Casini–Huerta's review of lattice entanglement algebras [17], D'Emidio–Sandvik on lattice entanglement scaling [18], Barros–Costa on horizon-entropy discretization [19], and Xu on modular lattice spectra [20]—similarly emphasizes separating cutoff-dependent area terms from regulator-independent continuum subleading invariants. We make no claim of regulator independence for any bare UV area-law ratio here.

---

## 8. Formal-to-Informal Bridge and Non-Goals

### 8.1 Formal-to-Informal Bridge

Every formal theorem in `lean/HorizonAlgebra.lean` is checked by Lean 4.34.1 (`-DwarningAsError=true`) and replayed at kernel `trustLevel := 0` by `lean/CheckReplay.lean` with `0 sorry`, `0 admit`, `0 native_decide`, `0 Classical.choice`, and pinned SHA-256 hashes of both theorem `Expr` types and every local helper definition body. Every computational claim is checked offline by the pure Python 3 standard-library script `scripts/verify_bundle.py`.

| Physical / Mathematical Claim | Formal / Computational Artifact | What Is Established | Boundary / Assumption |
|---|---|---|---|
| Product-only Clausius dependence (Thm 1a–1b) | `HorizonEntropy.clausius_product_only`, `boost_rescaling_cancels` | Exact algebraic identity over any `CommFieldCharZero F` | Frozen-frame local Clausius relation without dissipation |
| Null-cone kernel equals $\{\phi g_{ab}\}$ (Thm 1c) | `HorizonEntropy.null_kernel_metric`; Gate 2 | Exact characterization of $\ker(X \mapsto k^T X k)$ on $S^2$ | Symmetric $4\times 4$ tensors over `CommFieldCharZero F` |
| Resting-dust counterexample (Thm 1d) | `HorizonEntropy.resting_dust_anisotropic_counterexample`; Gate 2 | Explicit anisotropic $\eta_{\mathrm{norm}} = (1 + \epsilon z^2)^{-1}$ satisfies single-state dust | Fails immediately for moving dust (Gate 2 negative control) |
| Multiplier rigidity $w H_2 \subseteq H_2 \implies w$ const (Thm 2) | `sphere_points_52_on_unit_sphere`, `core_cert_52_valid`, `core_lemma`, `core_lemma_const_on_sphere`, `core_lemma_nonvacuous`, `core_lemma_rejects_dipole_nz`, `q_ordered_field_nonvacuous`; Gate 2 | Exact theorem over any `CommFieldCharZero F` via 52 rational $S^2$ points + exact $\mathbb{Q}$ rank checks (deg $\le 2, 4$) | Assumes $h \in H_2$ (forced by $1 \in H_2$) and moving dust spanning $H_2$ |
| Frozen-frame reciprocal compensation (Thm 3) | `frozen_frame_reciprocal_compensation`, `frozen_frame_einstein_coupling`; Gate 2 | Exact positivity and coupling identity $G_* = 1/(4\hbar\eta_*)$ | Frozen frame only; does not resolve dynamical frames or second law |
| Dynamical-frame jet obstruction (Thm 4) | Gate 2 exact `Fraction` jet verifier (`63/70` bad jets; $\epsilon=0$ and Brans–Dicke controls) | Exact symbolic proof for $\eta = 1 + \epsilon(k\cdot s)^2/(k\cdot u)^2$ under A1–A10 | Tested on explicit frame-coupled toy; general dynamical-aether backreaction `OPEN` |
| Flat-vacuum transport failure & $-3/2$ identity (Thm 6) | `entropy_transport_flat_vacuum_nonzero`, `entropy_stationary_second_deriv`; Gate 2 | Exact algebraic identities + explicit smooth Minkowski frame witness | Assumes local area-law form $S = \int\eta\,dA$ without Wald derivative terms |
| Two-channel second-law cycle obstruction (Thm 7) | `second_law_cycle_obstruction`, `second_law_cycle_compensation_invariance`; Gate 2 | Exact $\Delta S_{\mathrm{gen}} < 0$ over any `OrderedFieldCharZero F` | Assumes restored-state cycle ($S_{\mathrm{final}} = S_{\mathrm{initial}}$) and operational $T_{\mathrm{cold}} < T_{\mathrm{hot}}$ |
| Conical replica cancellation of $I_{\mathrm{reg}}$ (Thm 8) | `conical_replica_normalization`; Gate 2 | Exact algebraic cancellation yielding $A/(4\hbar G_{\mathrm{ren}})$ | Algebraic identity only; microscopic origin of $1/4$ is `OPEN` |
| Species ratio iff & Wilson doubler mass (Sec 7.1) | `species_compensation_ratio_iff`, `wilson_doubler_corner_mass`; Gate 4 | Exact algebraic iff and strict positivity $2rj > 0$ | Applies to fixed-regulator ratios; spin-only regulator independence `OPEN` |
| Lattice, mode-accounting, detector, random-network, Wilson-$r$ tables (Secs 6–7) | `data/*.json`; Gates 3–4 (live AGM elliptic integral, Jacobi Peschel, 92-node spline, UDW threshold, Wilson-$r$ recomputation) | Reproducible pure-stdlib verification + 12+ planted Python & 3 planted Lean negative controls | Discrete free-field models; interacting QFT and curved-spacetime backreaction `OPEN` |

### 8.2 Explicit Non-Goals and Open Walls

To maintain strict scientific honesty, the following questions are **not** settled by this work and remain explicitly open:

1. **Microscopic origin of the $1/4$ factor (`OPEN`):** Theorem 8 verifies only the algebraic replica-derivative cancellation once $I'_E(1) = I_{\mathrm{reg}} + A/(4G_{\mathrm{ren}})$ is given. Explaining why microscopic quantum-gravity degrees of freedom yield $1/4$ is open.
2. **Regulator-independent spin-only anisotropy fingerprint (`OPEN`):** Because scanning Wilson $r \in [0.5, 2.0]$ shifts Dirac axis entropy by $2.543\times$ (2+1D) and $3.865\times$ (3+1D) and reverses the sign of the 3+1D $(1,1,0)$ Dirac-minus-scalar gap, no regulator-independent spin-only separation is claimed.
3. **Mode-by-mode partial cancellation (`UNDECIDED` / `OPEN`):** Tilted 2+1D angles give $f \approx 0.35\text{--}0.45 \pm 0.2$ (`UNDECIDED`), the $85\text{--}88\%$ 3+1D effect collapses to $0.2 \pm 0.1$ on an isotropic-$k^4$ control grid, and whether the dispersion-weighted ratio $\Theta$ corresponds to an operational Clausius temperature is open.
4. **Derivative-dependent Wald entropy and frame-coupled matter backreaction (`OPEN`):** Higher-curvature Wald functionals [4], non-minimal frame-matter couplings, and dynamical Einstein–aether backreaction lie outside the local area-law frame-free analysis.
5. **Jittered cubic oscillations and fresh $L=16$ random-network replay (`OPEN`):** The non-monotonic oscillation of $(1,1,1)/(1,0,0)$ under vertex jitter and an independent fresh $L=16$ T2 random-network ensemble remain open.

---

## 9. References

- [1] T. Jacobson, "Thermodynamics of Spacetime: The Einstein Equation of State," *Physical Review Letters* **75**, 1260–1263 (1995), `gr-qc/9504004`.
- [2] C. Eling, R. Guedens, and T. Jacobson, "Nonequilibrium Thermodynamics of Spacetime," *Physical Review Letters* **96**, 121301 (2006), `gr-qc/0602001`.
- [3] G. Chirco and S. Liberati, "Non-equilibrium Thermodynamics of Spacetime: The Role of Gravitational Dissipation," *Physical Review D* **81**, 024016 (2010), `arXiv:0909.4194`.
- [4] R. M. Wald, "Black Hole Entropy is the Noether Charge," *Physical Review D* **48**, R3427–R3431 (1993), `gr-qc/9307038`.
- [5] L. Susskind and J. Uglum, "Black Hole Entropy in Canonical Quantum Gravity and Superstring Theory," *Physical Review D* **50**, 2700–2711 (1994), `hep-th/9401070`.
- [6] S. N. Solodukhin, "Entanglement Entropy of Black Holes," *Living Reviews in Relativity* **14**, 8 (2011), `arXiv:1104.3712`.
- [7] J. H. Cooperman and M. A. Luty, "Renormalization of Entanglement Entropy and the Gravitational Effective Action," *Journal of High Energy Physics* **2014**(12), 045 (2014), `arXiv:1302.1878`.
- [8] I. Peschel, "Calculation of Reduced Density Matrices from Correlation Functions," *Journal of Physics A: Mathematical and General* **36**, L205–L208 (2003), `cond-mat/0212631`.
- [9] H. Casini and M. Huerta, "Entanglement Entropy in Free Quantum Field Theory," *Journal of Physics A: Mathematical and Theoretical* **42**, 504007 (2009), `arXiv:0905.2562`.
- [10] M. P. Hertzberg and F. Wilczek, "Some Calculable Contributions to Entanglement Entropy," *Physical Review Letters* **106**, 050404 (2011), `arXiv:1007.0993` (2010).
- [11] M. Srednicki, "Entropy and Area," *Physical Review Letters* **71**, 666–669 (1993), `hep-th/9303048`.
- [12] J. J. Bisognano and E. H. Wichmann, "On the Duality Condition for a Hermitian Scalar Field," *Journal of Mathematical Physics* **16**, 985–1007 (1975); *Journal of Mathematical Physics* **17**, 303–321 (1976).
- [13] W. G. Unruh, "Notes on Black-Hole Evaporation," *Physical Review D* **14**, 870–892 (1976).
- [14] V. Husain and J. Louko, "Low Energy Lorentz Violation from Modified Dispersion at High Energies," *Physical Review Letters* **116**, 061301 (2016), `arXiv:1508.05338`.
- [15] R. Benkel, J. Louko, and S. Weinfurtner, "Unruh-DeWitt Detector Response with Lorentz-Violating Dispersion," *Physical Review D* **98**, 025016 (2018), `arXiv:1805.00487`.
- [16] F. Del Porro, M. Herrero-Valea, S. Liberati, and M. Schneider, "Hawking Radiation in Lorentz Violating Gravity: A Tale of Two Horizons," *Journal of High Energy Physics* **2024**(03), 094 (2024), `arXiv:2312.03070`.
- [17] H. Casini and M. Huerta, "Lectures on Entanglement in Quantum Field Theory," *PoS* **TASI2021**, 002 (2022), `arXiv:2201.13310`.
- [18] J. D'Emidio and A. W. Sandvik, "Entanglement Entropy and Deconfined Criticality: Emergent SO(5) Symmetry and Proper Lattice Bilinear Scaling," *Physical Review Letters* **133**, 166702 (2024), `arXiv:2401.14396`.
- [19] M. Barros and R. Costa, "Horizon Thermodynamics and Local Causal-Diamond Entropy with Anisotropic Regulators," `arXiv:2501.08829` (2025).
- [20] Y. Xu, "Modular Hamiltonians and Entanglement Spectra on Discrete Lattices," `arXiv:2503.17757` (2025).
