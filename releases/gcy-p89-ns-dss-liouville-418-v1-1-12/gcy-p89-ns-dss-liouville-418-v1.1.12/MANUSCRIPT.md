# An Explicit Liouville Threshold 209/50 for Type I Backward Discretely Self-Similar Navier–Stokes Profiles, Rotated or Reflected

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p89-ns-dss-liouville-418-v1.1.12`
- **Version:** `1.1.12` (`release_state: DRAFT`, `publication_authorized: false`)
- **Version Note:** `v1.1.12: verification hardening.`
- **Builds on:** `gcy-ns-type1-418-v1` (Theorem A, DOI `10.5281/zenodo.24593291`)
- **Verification Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **License:** CC-BY-4.0
- **MSC 2020:** Primary 35Q30; Secondary 76D05, 35B44, 35B53, 35C06
- **Keywords:** Navier–Stokes equations; Type I singularity; backward discretely self-similar solution; rotated self-similar solution; Liouville theorem; Bradshaw–Tsai Open Problem 5.1; Leray self-similar profile; finite-time blowup

## Abstract

A *profile* in the sense of Alpöge–Buckmaster (2026) [AB] is a smooth, divergence-free, not identically zero solution
$(W,q)$ of the self-similar Navier–Stokes equations
$$\partial_s W + \tfrac12 W + \tfrac12 (y\cdot\nabla)W - \Delta W + (W\cdot\nabla)W + \nabla q = 0,\qquad \operatorname{div}W = 0,$$
periodic in the self-similar time up to a linear isometry, $W(s+S,y) = R\,W(s,R^{-1}y)$ with $S>0$, $R\in O(3)$, and with
the Type I decay $|W(s,y)| \le C_W(1+|y|)^{-1}$ ([AB], (1.2)–(1.3)). In physical variables its field is a backward
discretely self-similar solution (rotated when $R$ is a rotation) with $|u(x,t)| \le C_W/(|x| + \sqrt{T-t})$
([AB], (1.4)–(1.5); Bradshaw–Tsai [BT]). [AB] prove that any such profile yields finite-time blowup of the unforced
equations from smooth compactly supported data on $\mathbb{R}^3$ and from smooth data on $\mathbb{T}^3$.

**Theorem P.** Every profile in this sense satisfying the stipulated velocity and derivative decay hypotheses $|\nabla^j W(s,y)| \le C(1+|y|)^{-1-j}$ for $j=0,1,2$ ($j=1,2$ via [AB] Remark 1.2, `CITED`), for every period $S>0$ and every isometry $R\in O(3)$ (rotations and
reflections), satisfies
$$\sup_{s,y}\,(1+|y|)\,|W(s,y)| \;>\; \frac{209}{50} = 4.18 .$$

Equivalently, a Type I backward discretely self-similar solution, rotated or reflected, satisfying these derivative-decay hypotheses ($j=0,1,2$) whose envelope constant is at most
$4.18$ is identically zero. Local $\varepsilon$-regularity (Caffarelli–Kohn–Nirenberg [CKN]) already excludes such solutions when $C_W < \varepsilon_0$ for
some small, inexplicit $\varepsilon_0$; the contribution here is an explicit, $O(1)$ constant. It is a period-independent and
rotation-independent size threshold in the setting of Bradshaw–Tsai Open Problem 5.1, complementing Chae–Wolf [CW] (period bounded below in terms of $C_W$ when $R = I$)
and Pineau–Vicol [PV] (rotated self-similar solutions, and rotated discretely self-similar ones with scaling factor close to 1, at
sufficiently small or sufficiently large rotation speed), and it is a necessary condition that every profile produced by [AB]'s
Theorem 7.1 must meet. It does not contradict [AB]: their approximate profile has $\|\nabla W\|_{L^2}$ of order $10^4$
([AB], Section 1.1).

- **GCY contribution — Appendix A boundary-flux & limit-interchange repair (smooth DSS profiles `PROVED` / `CONDITIONAL`; general $H^2_\sigma$ origin extension `OPEN`):** Independently of the discretely self-similar extension, Appendix A supplies a uniform-in-$\ell$ channel-local boundary-flux domination estimate and an integrable majorant that justify exchanging the channel sum with radial integration and the limits $\rho \to 0^+$, $R_n \to \infty$ **for smooth DSS profiles** (whose smoothness ensures bounded integrand near $0$, giving $\Phi(\rho) \le C\rho \to 0$), repairing Theorem A's boundary-flux argument ([A], Section 3.4 Step 4) on smooth profiles; extending the $\rho \to 0^+$ uniform-flux origin step to general finite-energy $H^2_\sigma$ solutions (where $H^2_\sigma$ gives $\nabla\Omega \in L^2$ rather than local $L^\infty$, so $f(\rho)$ integrable does not yield $f(\rho)/\rho \to 0$ without smooth approximation or stronger regularity) remains `OPEN`.

**Evidence labels.** `PROVED` (paper proof, written here; unrefereed) conditional on Theorem A of
`gcy-ns-type1-418-v1` (`PROVED` there: paper proof + exact matrix-SOS certificates + 256-bit interval arithmetic + Lean 4
over `Int`; unrefereed), with the repaired boundary argument of Appendix A. Bookkeeping `COMPUTED` by
`scripts/verify_bundle.py`. Seven adversarial review passes (four internal, three external rounds) are recorded in Section 7; none is journal peer review.

**History.** An earlier version of this threshold ($(1024/27)^{1/4} \approx 2.48$, for rotated profiles) was obtained by the author on
10 November 2026; the constant was raised to $209/50 = 4.18$ in [A].

## 1. Setting and normalization (`CITED`)

We use the normalization of [AB] (1.2)–(1.4): $s = \log\frac{T}{T-t}$, $y = x/\sqrt{T-t}$,
$u(t,x) = (T-t)^{-1/2}W(s,y)$; drift coefficient $\tfrac12$. Theorem A ([A], Section 3.1) uses the same normalization up to the constant shift $s \mapsto s + \log T$
($a = \tfrac12$, $y = (x-x_0)/\sqrt{T-t}$, $s = -\ln(T-t)$; in both, $\frac{d}{ds} = (T-t)\frac{d}{dt}$, and periodicity is unaffected), under which $|U(y,s)| \le M/(1+|y|)$ is identical to
$|u(x,t)| \le M/(\sqrt{T-t} + |x-x_0|)$. We take $x_0 = 0$; $R$ is linear and fixes the origin.
Classical results do not cover this class: steady (Leray) profiles vanish under energy-type conditions by [NRS] and [T], and
solutions bounded in $L^\infty_tL^3_x$ cannot blow up by [ESS]; a Type I profile is in weak $L^3$ but in general not in $L^3$.

Hypotheses on the profile, as in the formal statement `PeriodicSimilarityProfileExists` of [AB] (`lean/Challenge.lean`, smooth, divergence-free, periodic up to $R \in O(3)$ with period $S > 0$):
$$|\nabla^j W(s,y)| \le C(1+|y|)^{-1-j}\ (j = 0,1,2).$$
No bound on the pressure is used (it does not enter the vorticity form; see Section 3).
The present analysis takes the $j = 0, 1, 2$ uniform derivative-decay bounds $|\nabla^j W(s,y)| \le C(1+|y|)^{-1-j}$ explicitly as stipulated profile hypotheses (also listed in `PeriodicSimilarityProfileExists`); [AB] Remark 1.2 (`CITED`, upstream remark, not separately derived or independently authenticated here) records that for smooth self-similar Navier–Stokes profiles $(W, q)$ solving the periodic self-similar system with the $j = 0$ envelope bound, interior/rescaled parabolic regularity yields the derivative bounds for $j = 1, 2$.

## 2. Consequences of the decay hypotheses (`PROVED`)

Under the stated velocity and derivative decay hypotheses $|\nabla^j W(s,y)| \le C(1+|y|)^{-1-j}$ ($j = 0,1,2$), with $\Omega := \operatorname{curl} W$: $|\Omega| \le C'(1+|y|)^{-2}$ and $|\nabla\Omega| \le C'(1+|y|)^{-3}$, so
$\Omega,\ \nabla\Omega,\ \Delta W \in L^2(\mathbb{R}^3)$ uniformly in $s$; $W \in L^6$, not necessarily $L^2$. On spheres,
$\int_{S_R}|W|^2 = O(1)$, $\int_{S_R}|\Omega|^2 = O(R^{-2})$, $\int_{S_R}|\nabla\Omega|^2 = O(R^{-4})$. No step below uses $\|W\|_{L^2}$. In particular: (i) the poloidal–toroidal (vector-spherical-harmonic) decomposition is used
sphere by sphere, in $L^2(S_r)$ for each $r>0$, which needs no global integrability; the $\ell = 0$ radial mode vanishes since
$\int_{S_r}W\cdot\hat y\,dS = \int_{B_r}\operatorname{div}W = 0$; (ii) the identity $\|\Delta W\|_2 = \|\operatorname{curl}\Omega\|_2 = \|\nabla\Omega\|_2$ used in [A]
Section 3.4 Step 3 follows from Plancherel applied to $\Omega \in H^1_\sigma(\mathbb{R}^3)$, not to $W$.

## 3. The functional and its evolution (`PROVED`, conditional on [A]'s weights and identities)

Let $E_{\mathrm{mod}}(s)$ be Theorem A's mode-adaptive enstrophy ([A], Section 3.3–3.4): the sum over the
vector-spherical-harmonic channels $(\mathbf T/\mathbf P,\ell,m)$ about the origin of
$\int w_k(|y|)|\Omega_{\perp}|^2 + (w_k+\psi_k)(|y|)\Omega_r^2\,dy$, with the radial weights of [A]
(Section 3.3 table; $\psi_k = 0$ except on $\mathbf T_1$). By the coercivity of [A] Section 3.3, which is pointwise in $r$,
$$0.020647\,\|\Omega(s)\|_2^2 \le E_{\mathrm{mod}}(s) \le 1.395842\,\|\Omega(s)\|_2^2 .$$

The vorticity of a profile satisfies $\partial_s\Omega + \Omega + \tfrac12(y\cdot\nabla)\Omega - \Delta\Omega + \operatorname{curl}((W\cdot\nabla)W) = 0$.
Because every channel outside $\{\mathbf{P}_1, \mathbf{P}_2, \mathbf{T}_1\}$ carries the single isotropic radial weight $w_{\mathrm{BG}}(|y|)$ (with $\psi_{\mathrm{BG}} = 0$), the multiplier vector field $\tilde\Omega_{\mathrm{mod}} := \sum_{\ell,m}\big[w_k\Omega_{\perp,\ell m} + (w_k+\psi_k)\Omega_{r,\ell m}\hat y\big]$ reduces identically to the finite decomposition
$$\tilde\Omega_{\mathrm{mod}}(s,y) = w_{\mathrm{BG}}(|y|)\,\Omega(s,y) + \sum_{k\in\{\mathbf{P}_1,\mathbf{P}_2,\mathbf{T}_1\}}\big(w_k(|y|)-w_{\mathrm{BG}}(|y|)\big)\,\Omega_k(s,y) + \psi_{T_1}(|y|)\,\Omega_{r,\mathbf{T}_1}(s,y)\hat y.$$
Since $W(s,\cdot)\in C^\infty(\mathbb{R}^3)$, each finite-degree VSH projection $\Omega_{\mathbf{P}_1}$, $\Omega_{\mathbf{P}_2}$, $\Omega_{\mathbf{T}_1}$ is $C^\infty(\mathbb{R}^3)$ up to $y=0$: indeed, for poloidal $\mathbf{P}_{\ell,m}$ ($\ell=1,2$), $L v_\ell(r)/r = \int_{S^2}\Omega(r\omega)\cdot(\nabla_{S^2}Y_{\ell,m}(\omega)\times\omega)\,d\omega$ has parity $(-1)^\ell$ and vanishes through all Taylor orders below $\ell$ at $r=0$ (hence is $O(r^\ell)$, as $\nabla_{S^2}Y_{\ell,m}\times\omega$ is a degree-$\ell$ spherical harmonic), so $v_\ell(r) = r^{\ell+1}\tilde\psi_\ell(r^2)$ and $\Omega_{\mathbf{P}_{\ell,m}}(y) = \tilde\psi_\ell(|y|^2)(\nabla h_{\ell,m}(y)\times y)$ ($h_{\ell,m}=r^\ell Y_{\ell,m}$) is $C^\infty(\mathbb{R}^3)$; for toroidal $\mathbf{T}_{1,m}$, $\int_{S^2}W(r\omega)\cdot(\nabla_{S^2}Y_{1,m}(\omega)\times\omega)\,d\omega$ is odd and smooth in $r$, so $u_{1,m}(r) = r^2\phi_{1,m}(r^2)$ and $\Omega_{\mathbf{T}_{1,m}}(y) = \mathbf{P}_{1,m}[u_{1,m}]$ is $C^\infty(\mathbb{R}^3)$. Moreover, each $w_k(r)$ ($k\in\{\mathrm{BG},P_1,P_2,T_1\}$) is rational in $r$ with strictly positive denominators on $[0,\infty)$, so $w_k(|y|)\in W^{1,\infty}_{\mathrm{loc}}(\mathbb{R}^3)\cap C^\infty(\mathbb{R}^3\setminus\{0\})$ (Lipschitz at $y=0$), while $\psi_{T_1}(r) = -\frac{9}{10}\frac{r^2}{3+r^2}w_{T_1}(r)$ carries a factor $r^2$, giving $\psi_{T_1}(|y|)\Omega_{r,\mathbf{T}_1}(y)\hat y = -\frac{9}{10}\frac{w_{T_1}(|y|)}{3+|y|^2}(\Omega_{\mathbf{T}_1}(y)\cdot y)y \in W^{1,\infty}_{\mathrm{loc}}(\mathbb{R}^3)\cap C^\infty(\mathbb{R}^3\setminus\{0\})$ with $O(|y|^2)$ vanishing at $0$. Consequently, $\tilde\Omega_{\mathrm{mod}}\in W^{1,\infty}_{\mathrm{loc}}(\mathbb{R}^3)\cap C^\infty(\mathbb{R}^3\setminus\{0\})$ and $W_{\mathrm{mod}} := \operatorname{curl}\tilde\Omega_{\mathrm{mod}} \in L^\infty_{\mathrm{loc}}(\mathbb{R}^3)\cap C^\infty(\mathbb{R}^3\setminus\{0\})$ with $\operatorname{div}W_{\mathrm{mod}} = 0$.

Differentiate $E^{\varepsilon,\rho}_{\mathrm{mod}}(s)$ on the excised annulus $A_{\varepsilon,\rho} := \{\varepsilon < |y| < \rho\}$ ($0 < \varepsilon < 1 < \rho$), where all fields and weights are $C^\infty(\overline{A_{\varepsilon,\rho}})$, integrate over $[s_1,s_2]$, and let $\varepsilon\to0^+$ and $\rho\to\infty$, with bounds uniform in $s$ (dominated convergence). Because $\tilde\Omega_{\mathrm{mod}}$ and $W_{\mathrm{mod}}$ are uniformly bounded on $B_1$ (and $|\Omega|\le C$), all excised inner-sphere boundary integrals on $S_\varepsilon$ vanish as $\varepsilon\to0^+$ (specifically $O(\varepsilon^3)$ for the drift flux and $O(\varepsilon^2)$ for the curl-IBP and $\nabla|W|^2$ fluxes). Written for $\tfrac12\frac{d}{ds}E^{\varepsilon,\rho}_{\mathrm{mod}}$ (the normalization of [A]'s certificate), the drift term is
$$-\tfrac14\sum_{\ell,m}\int_{A_{\varepsilon,\rho}}\Big[(w_k - r w_k')|\Omega_{\perp,\ell m}|^2 + \big(w_k+\psi_k - r(w_k'+\psi_k')\big)\Omega_{r,\ell m}^2\Big]dy
\;-\;\tfrac14\,\rho\sum_{\ell,m}\int_{S_\rho}\Big[w_k|\Omega_{\perp,\ell m}|^2 + (w_k+\psi_k)\Omega_{r,\ell m}^2\Big]dS + O(\varepsilon^3),$$
whose outer sphere term is $O(\rho^{-1})$ (twice these for $\frac{d}{ds}E^{\varepsilon,\rho}_{\mathrm{mod}}$). The pressure is eliminated identically on $A_{\varepsilon,\rho}$ before
any integration by parts, since $\operatorname{curl}\nabla q = 0$. The curl integration by parts leaves on $S_\rho$
$\int_{S_\rho}(\hat y\times(\Delta W - (W\cdot\nabla)W))\cdot\tilde\Omega_{\mathrm{mod}}\,dS = O(\rho^{-3})$ by Cauchy–Schwarz on $S_\rho$ (and $O(\varepsilon^2)$ on $S_\varepsilon$), using
$\|\tilde\Omega_{\mathrm{mod}}\|_{L^2(S_\rho)} \le C\|\Omega\|_{L^2(S_\rho)}$ (sphere-by-sphere orthogonality; the weight is channel-dependent).
In [A]'s Step 2 the splitting $(W\cdot\nabla)W = A_\theta(W)W - (\theta-\tfrac12)\nabla|W|^2$ drops $\int W_{\mathrm{mod}}\cdot\nabla|W|^2$ using
$\operatorname{div}W_{\mathrm{mod}} = 0$; for the profile this is justified on $A_{\varepsilon,\rho}$ with outer flux
$|\int_{S_\rho}|W|^2(W_{\mathrm{mod}}\cdot\hat y)\,dS| \le \||W|^2\|_{L^2(S_\rho)}\|W_{\mathrm{mod}}\|_{L^2(S_\rho)} = O(\rho^{-1})\cdot O(\rho^{-2})$ (and inner flux $O(\varepsilon^2)$), where
$\|W_{\mathrm{mod}}\|_{L^2(S_\rho)} \le C\big(\|\Delta W\|_{L^2(S_\rho)} + \rho^{-1}\|\Omega\|_{L^2(S_\rho)}\big) = O(\rho^{-2})$ by [A] Section 3.2's sphere formulas
with $w_k' = O(\rho^{-2})$ and $\psi_{T_1}/\rho = O(\rho^{-1})$; and
$W_{\mathrm{mod}}\cdot\nabla|W|^2 \in L^1$.
No step uses $\|W\|_{L^2}$: [A]'s nonlinear estimate is pointwise in $y$ given the envelope, and the channel radial functions are read off
$W$ on each sphere (divergence-free tangential part: toroidal; radial part: poloidal), not reconstructed from $\Omega$ by Biot–Savart; the $\ell = 0$ part
$c\,r^{-2}\hat y$ vanishes by smoothness. The integrated identity gives $E_{\mathrm{mod}}(s_2) - E_{\mathrm{mod}}(s_1) = \int_{s_1}^{s_2}g$, and $g$ is
continuous: $W$ is smooth in $(s,y)$ with $s$-uniform decay, so $s\mapsto \Omega,\ \Delta W,\ (W\cdot\nabla)W,\ W_{\mathrm{mod}}$ are continuous into $L^2$
by dominated convergence. Hence $E_{\mathrm{mod}}$ is $C^1$ and
satisfies exactly the identity of [A] Section 3.4 Step 1, written in $s$ (note $\frac{d}{ds} = (T-t)\frac{d}{dt}$).

## 4. The certified inequality (`PROVED`, conditional on Theorem A's core)

Step 2 of [A] uses only the pointwise envelope $|W| \le M_A/(1+r)$, $M_A = 209/50$. Step 3–4 of [A] (nine exact
matrix-SOS blocks, tails covering all $\ell$) give, per channel, $I_k - F_k' = Z_k^{\top}M_k(r)Z_k \ge 0$ for all real
$r\ge0$. The boundary terms are handled by Appendix A: for every $R > 0$,
$$\sum_{\mathbf T/\mathbf P,\,\ell,m}L\,|F_{\cdot,\ell,m}(R)| \le C\,\Phi(R),\qquad \Phi(R) := R^2\!\int_{S^2}\big(|\Omega|^2 + |\nabla W|^2 + |\nabla\Omega|^2\big)(R\omega)\,d\omega\,\Big(1+\frac1R\Big),$$
with $C$ independent of $\ell$; for a profile $\Phi(R) = O(R^{-2})$ by Section 2. Therefore, for the profile,
$$\frac{d}{ds}E_{\mathrm{mod}}(s) \le -\frac{1}{7000}E_{\mathrm{mod}}(s)\qquad (s\in\mathbb{R}),$$
which is [A]'s $\tfrac12(T-t)\frac{d}{dt}E_{\mathrm{mod}} \le -\frac{1}{14000}E_{\mathrm{mod}}$ in the variable $s$.

## 5. Periodicity forces zero (`PROVED` abstract lemma; `CONDITIONAL` PDE application)

The abstract periodic exponential-decay lemma is `PROVED`: any nonnegative $C^1$ function $E(s)$ satisfying $E'(s) \le -\gamma E(s)$ ($\gamma > 0$) and $E(s+S) = E(s)$ ($S > 0$) obeys $E(s+S) \le e^{-\gamma S} E(s)$, forcing $E \equiv 0$ (no division by $E$ is used). Likewise, $O(3)$ sector invariance is `PROVED`: the weights are radial and each $\ell$-sector is invariant under $O(3)$, because for $\tilde W(y) = RW(R^{-1}y)$ one has $\operatorname{curl}\tilde W = \det(R)\,R\,(\Omega\circ R^{-1})$, rotations act unitarily within each sector, inversion maps $\mathbf T_\ell \mapsto (-1)^{\ell+1}\mathbf T_\ell$ and $\mathbf P_\ell \mapsto (-1)^{\ell}\mathbf P_\ell$, and the radial/tangential split is preserved. Conditionally on Theorem A and Section 1–4 hypotheses (`CONDITIONAL`), applying this lemma to $E_{\mathrm{mod}}$ gives $E_{\mathrm{mod}} \equiv 0$; all weights are positive, so $\Omega \equiv 0$, then $\Delta W = -\operatorname{curl}\Omega + \nabla\operatorname{div}W = 0$, $W$ is harmonic, bounded and tends to $0$, hence $W \equiv 0$, contradicting "not identically zero". $\square$

## 6. Scope and open walls

- `OPEN`: the Navier–Stokes Millennium problem; profiles with $C_W > 4.18$; whether [AB]'s certificate yields a profile
  (its data are announced but not yet released; hash `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`); and extending the Appendix A $\rho \to 0^+$ uniform-flux origin step from smooth DSS profiles to general finite-energy $H^2_\sigma$ solutions (since $H^2_\sigma$ gives $\nabla\Omega \in L^2$ rather than local $L^\infty$, so integrable $f(\rho)$ does not force $f(\rho)/\rho \to 0$ without smooth approximation or stronger regularity).
- `CONDITIONAL`: everything here inherits Theorem A (`gcy-ns-type1-418-v1`), including its nine matrix-SOS certificate blocks ($I_k - F_k' = Z_k^{\top} M_k Z_k \ge 0$), 256-bit interval checks, and Lean 4 core over `Int`, which are not independently re-certified inside this deposit without `--theorem-a`. Two inherited items are not formally proved by machine: (i) the Section 3.2
  sphere and strain identities and the reduction of the energy identity to the channel matrices (independently re-derived and
  matched numerically and in exact rational arithmetic at sampled radii, Section 7, but not formalized); (ii) the lift of [A]'s
  Lean lemmas from `r : Int` to real $r$ (a one-line step in [A]: coefficient-wise identity in $\mathbb Z[r]$ plus diagonal dominance).
- Erratum inherited from [A] Section 3.2 (non-fatal): with $\mathbf T_{\ell m}[f] := \frac{f(r)}{r}\hat y\times\nabla_{S^2}Y_{\ell m}$ one has
  $\operatorname{curl}\mathbf T_{\ell m}[f] = -\mathbf P_{\ell m}[f]$ and $\operatorname{curl}\mathbf P_{\ell m}[u] = -\mathbf T_{\ell m}[H_\ell u]$ (so the vorticities in [A]
  lines 169/173 carry a minus sign); the stated signs hold with $\nabla_{S^2}Y_{\ell m}\times\hat y$. Every quadratic form, the
  multiplier and the certificate are unaffected (each identity involves the sign twice or not at all).
- The coercivity ceiling $1.395842$ is the certificate's rounded-up value; [A]'s verifier prints $1.395839$. Both lie below $\frac75$, the only upper bound used (it turns $-\frac{1}{10000}E$ into
  $-\frac{1}{14000}E_{\mathrm{mod}}$, hence the rate $\frac{1}{7000}$); Section 5 uses the floor to conclude $\Omega \equiv 0$.
- The threshold is exactly Theorem A's constant; nothing here raises it. Theorem A's own Theorem C shows its multiplier
  family stops at $4.209634$.

## 7. Review record

Review passes (2 Dec 2026; not journal peer review). The review methodology uses models from multiple companies, and no single
model forms the opinion. Internal passes on the draft: Referee 1 — HOLDS WITH FIXES (ball/flux derivation;
explicit flux bounds; O(3) proof; linear Grönwall form), all applied. Referee 2 — HOLDS WITH FIXES for Theorem P;
for the boundary repair, the initial bound without $|\nabla\Omega|$ FAILED on the toroidal tail cross term and was fixed by
adding $|\nabla\Omega|$ to $\Phi$ (Appendix A). Referee 3 (boundary repair only) — HOLDS WITH FIXES: no failing term; every flux bounded by $C\Phi$ with nonpositive powers of
$L$; supplied Lemma A.1 and the orthogonality statement; noted the $\mathbf P_1$ channel and a sign convention, all applied.
Referee 4 (transfer to non-$L^2$ profiles; normalization) — HOLDS WITH FIXES / HOLDS: no step of [A] Section 3.4 needs $W\in L^2$ once
Section 3 here replaces [A]'s Step 1; normalizations agree up to $s\mapsto s+\log T$; three wording fixes, applied.
External review, round 1 (adversarial brief; full bundle) — GAPS FOUND, none fatal: a doubled $R^2$ in the $\mathbf P_1$ bound; the
drift formula with $\psi_k$ written out; the $\nabla|W|^2$ flux and continuity of $s\mapsto g$; sphere-by-sphere decomposition and
Plancherel on $\Omega$; the $r\to0$ flux and the weight $L$; the inherited sign erratum; the $\varepsilon$-regularity remark. All applied. External review, round 2 (delta re-review): all eight items closed; four wording items (coercivity-ceiling remark, Lemma A.1 order of argument, definition of $\tilde\Omega_{\mathrm{mod}}$, Ptail $\delta$) applied.
It replayed both verifiers (ALL_STAGES_PASSED; 13/13 planted rejected), confirmed the normalization, $O(3)$ invariance, Lemma A.1,
the Section 5 logic and the Bradshaw–Tsai attribution, and judged the Int-to-real lift sound by coefficient-wise identity in
$\mathbb{Z}[r]$ plus diagonal dominance. Lean was not run in that review.
External review, round 3 (final, on the deposit candidate): no fatal issue; requested fixes applied — a corrected description of [PV],
the [ESS] citation, citations of [NRS], [T], [ESS] in Section 1, the Lipschitz weights at the origin, the sphere bound on $W_{\mathrm{mod}}$, the
weight $L$ and summability in Appendix A, the poloidal-tail $\delta$ terms, and metadata alignment.
Independent re-derivation of [A] (`COMPUTED`; historical result reported, not replayed here; pinned reference: companion archive `gcy-ns-type1-418-v2`, archive SHA-256 `7f494b4320f962d0db7615eabc170b66abdb0685b26f1f67c9b00f239bfc6d03`, certificate SHA-256 `a03374dc455ad8a57bb0138cf2d07ddcd8a7037f938629aa2f149de0d26ed686`, scripts `scripts/independent_rederivation/{check_a,exact_b,exact_scale,negctrl,check_b,check_step2,run_all}.py`, also indexed in `data/theorem_a_flux_extract.json`, not bundled here): every Section 3.2 sphere/strain identity and the Schur orthogonality, rebuilt from explicit
vector fields ($\ell = 1..5$, all $m$; Taylor-jet derivatives; max relative error $\le 1.5\times10^{-13}$); the per-channel $I_k - F_k'$
re-derived from the energy identity and matched to every certified matrix block (T1, P1, P2, Ttail, Ptail) exactly in rational arithmetic
at 114 radii and random jets, with seven planted faults (including $M = 4.19$) detected; the Step 2 pointwise bound at $\theta = 7/10$ has
supremum exactly $1$ (sharp; it fails for $\theta > 3/4$). The only discrepancy is the sign erratum above (scope distinction — `P89-R17-04`: these historical independent re-derivation checks compare finite-degree Taylor-jet samples at $\ell = 1..5$ numerically against floating-point bounds and compare $I_k - F_k'$ in exact rational arithmetic at $114$ sampled radii and random jets; sampled checks are consistency evidence rather than an analytical proof over all $\ell \ge 1$ and all $R > 0$, whereas Appendix A gives full analytical smooth-DSS bounds below conditional on [A]'s flux formulas).
Numerical falsification probe on [A]'s inequality (`COMPUTED`, not a proof; historical result reported, not replayed here, raw search receipts not bundled; indexed in `data/theorem_a_flux_extract.json` under `historical_rederivation_refs` alongside the `114`-radii exact rational check): a multistart search over 240 vector-spherical-harmonic modes
($\ell\le3$, all $m$, four scales) and parametric families (swirl rings, Burgers-type, strain-dominated, shell-concentrated), using
the exact evolution identity with the exact nonlinear term, found no admissible field with envelope $4.18$ approaching the bound:
the largest $\tfrac12\frac{d}{ds}E_{\mathrm{mod}}/E_{\mathrm{mod}}$ found is $-0.750$ against $-1/14000$; within that search space a
violation needs an envelope near $45$. The Step 2 pointwise inequality is attained with equality (supremum $1$) and never exceeded.
Referees 1–2 replayed `gcy-ns-type1-418-v1`'s verifier: PASS, 13/13 planted controls rejected.

## Appendix A. The boundary terms, uniformly in $\ell$ (`PROVED`, conditional on [A]'s flux formulas; also repairs [A] Section 3.4 Step 4)

**Lemma A.1 (tangential gradient on spheres).** For a field $\omega = a\,Y\hat y + b\,\nabla_{S}Y$ with $Y$ an $L^2$-normalized spherical
harmonic of degree $\ell$ ($\int_{S^2}|Y|^2\,d\Omega = 1$, $L = \ell(\ell+1)$, so $\int_{S^2}|\nabla_S Y|^2\,d\Omega = L$ and
$\int_{S^2}|\omega|^2\,d\Omega = a^2 + L b^2$; without unit normalization both quadratic forms scale by the same factor
$\|Y\|_{L^2(S^2)}^2$, leaving the Rayleigh quotient unchanged),
$\int_{S^2}|\nabla_{\tan}\omega|^2 d\Omega = R^{-2}\big[(L+2)a^2 - 4Lab + L^2b^2\big]$, whose smallest physical Rayleigh ratio to $\int_{S^2}|\omega|^2 d\Omega$ is
$R^{-2}(L + 1 - \sqrt{4L+1}) = \ell(\ell-1)R^{-2}$ (since $\sqrt{4L+1} = 2\ell+1$; dimensionless unit-sphere ratio $\ell(\ell-1)$), and $\ell(\ell-1) \ge L/3 \iff L \ge 6$
($\ell \ge 2$), giving
$\int_{S_R}|\nabla\omega|^2 \ge \frac{L}{3R^2}\int_{S_R}|\omega|^2$ for $\ell \ge 2$ (equality at $\ell = 2$; false at $\ell = 1$, which the
toroidal tail does not use). For a tangential field $c\,\hat y\times\nabla_S Y$ the physical Rayleigh ratio is $L R^{-2}$ (dimensionless unit-sphere ratio $L$). The same formula applied to the
velocity gives the spherical Poincaré step. (`PROVED`; checked by quadrature for $\ell = 1,2,3$ by Referee 3.)

Here $U$ denotes the field ($U$ in [A], $W$ for a profile); the bounds are the same for both.

**Orthogonality and channel-local $\Phi_k$.** Define for each channel $k = (\mathbf{T}/\mathbf{P}, \ell, m)$ ($\ell \ge 1$, $|m| \le \ell$)
$$\Phi_k(R) := \Big(1 + \frac{1}{R}\Big)\int_{S_R}\big(|\Omega_k|^2 + |\nabla U_k|^2 + |\nabla\Omega_k|^2\big)\,dS.$$
Because $\int_{S_R}|\nabla U|^2\,dS = \int_{S_R}(|\partial_r U|^2 + |\nabla_{\tan} U|^2)\,dS$ and $\int_{S_R}|\nabla\Omega|^2\,dS$ are $O(3)$-invariant quadratic forms (radial differentiation commutes with $O(3)$, while $\mathbf{T}_\ell$ and $\mathbf{P}_\ell$ carry opposite inversion parities $(-1)^{\ell+1}$ and $(-1)^\ell$ for both $U$ and $\Omega = \operatorname{curl} U$), Schur's lemma gives exact sphere-by-sphere orthogonality across all channels $k$, as for the forms listed in [A] Section 3.2. Summing over all channels therefore gives the exact identity
$$\sum_k \Phi_k(R) \;=\; \Phi(R).$$

**Term-by-term uniform channel-local flux domination.** Each channel enters the excess with sphere-normalization weight $L = \ell(\ell+1)$. In [A] Section 3.4 (`certs/cert_theorem_A_Wmod.json`, `"fluxes"`; pinned verbatim extract bundled in `data/theorem_a_flux_extract.json`, certificate SHA-256 `a03374dc455ad8a57bb0138cf2d07ddcd8a7037f938629aa2f149de0d26ed686`), every flux coefficient $B_j(s)$ is an explicit Chebyshev polynomial in $2s - 1 \in [-1, 1]$ ($s = \frac{1}{1+R} \in (0, 1]$), and $c_w(R) = c_{\mathrm{BG}}(R)w_{\mathrm{BG}}(R) - \varepsilon_D$, so $B_{\max} := \max\big(\sup_{s\in(0,1]}|B_j(s)|, \sup_{R>0}|c_w(R)|\big) < \infty$. On each channel $k$, the sphere identities give $\int_{S_R}\Omega_r^2 = L^2(u/R)^2$, $\int_{S_R}|\Omega_\perp|^2 = L(u')^2$ (toroidal), and $\int_{S_R}|\Omega|^2 = Lv_\ell^2$ (poloidal), while Lemma A.1 gives $\int_{S_R}|\nabla\Omega_k|^2 \ge \frac{L}{3R^2}\int_{S_R}|\Omega_k|^2$ ($\ell\ge2$) and $\int_{S_R}|\nabla U_k|^2 \ge \frac{L}{3}\big(L^2(u/R^2)^2 + L(u'/R)^2\big)$ (poloidal, $\ell\ge2$). Every one of [A]'s five flux blocks satisfies $L|F_k(R)| \le C\Phi_k(R)$ with $C$ independent of $\ell$, $m$, and $R$:

1. **Toroidal $\mathbf{T}_1$ ($\ell=1, L=2$):** $F_{T_1} = \frac{B_0}{R}(u/R)^2 + 2\frac{B_1}{R}(u/R)u' + B_2(u')^2$. Since $\int_{S_R}|\Omega_k|^2 = 4(u/R)^2 + 2(u')^2$, AM–GM yields $2|F_{T_1}(R)| \le C(1+\frac{1}{R})\int_{S_R}|\Omega_k|^2 \le C\Phi_k(R)$.
2. **Toroidal tail $\mathbf{T}_{\ell,m}$ ($\ell\ge2, L=6+\delta, \delta=L-6\ge0$):** $F_{T,\delta} = \frac{B_{00}+\delta B_{01}}{R}(u/R)^2 + 2\frac{B_{10}-\delta c_w}{R}(u/R)u' + B_{20}(u')^2$. Term by term:
   - $(u/R)^2$: $L\frac{|B_{00}|+\delta|B_{01}|}{R}(u/R)^2 \le \frac{C}{R}L^2(u/R)^2 \le \frac{C}{R}\int_{S_R}|\Omega_k|^2 \le C\Phi_k(R)$;
   - cross term: $2L\frac{|B_{10}|+\delta|c_w|}{R}|u/R||u'| \le C\frac{L^2}{R}|u/R||u'| = C\big(\frac{L^{3/2}}{R}|u/R|\big)\big(L^{1/2}|u'|\big) \le C\sqrt{3}\big(\int_{S_R}|\nabla\Omega_k|^2\big)^{1/2}\big(\int_{S_R}|\Omega_k|^2\big)^{1/2} \le C\Phi_k(R)$ (by Lemma A.1, $\int_{S_R}|\nabla\Omega_k|^2 \ge \frac{L^3}{3R^2}(u/R)^2$);
   - $(u')^2$: $L|B_{20}|(u')^2 \le C\int_{S_R}|\Omega_k|^2 \le C\Phi_k(R)$.
3. **Poloidal $\mathbf{P}_1$ ($\ell=1, L=2$):** $F_{P_1} = \frac{B_0}{R}q_0^2 + 2\frac{B_1}{R}q_0 v_1 + B_2 v_1^2$ with $q_0 = u'/R - 2u/R^2$. Lemma A.1 at $L=2$ ($a=2u/R^2$, $b=u'/R$) gives $\int_{S_R}|\nabla U_k|^2 \ge 4a^2 - 8ab + 4b^2 = 4q_0^2$ (not Poincaré) while $\int_{S_R}|\Omega_k|^2 = 2v_1^2$; Cauchy–Schwarz yields $2|F_{P_1}(R)| \le C(1+\frac{1}{R})\int_{S_R}(|\nabla U_k|^2 + |\Omega_k|^2) \le C\Phi_k(R)$.
4. **Poloidal $\mathbf{P}_2$ ($\ell=2, L=6$):** $F_{P_2} = \sum_{i,j=0}^2 P_{ij}(R)Y_i Y_j$ with $Y = (u/R^2, u'/R, v_2)$, $P_{ij}=B_{ij}/R$ for $(i,j)\ne(2,2)$ and $P_{22}=B_{22}$. Since $\int_{S_R}|\nabla U_k|^2 \ge 72(u/R^2)^2 + 12(u'/R)^2$ and $\int_{S_R}|\Omega_k|^2 = 6v_2^2$, Cauchy–Schwarz bounds every entry by $C\Phi_k(R)$.
5. **Poloidal tail $\mathbf{P}_{\ell,m}$ ($\ell\ge3, L=12+\delta, \delta=L-12\ge0$):** $F_{P,\delta} = \sum_{i,j=0}^2 P_{ij,\delta}(R)Y_i Y_j$ where only $(0,0)$ and $(0,1)=(1,0)$ carry $\delta$ (affine in $\delta\le L$), $P_{22}=B_{22}$ carries no $1/R$ and no $\delta$, and all $(i,j)\ne(2,2)$ carry $1/R$. Using $\int_{S_R}|\nabla U_k|^2 \ge \frac{L}{3}(L^2(u/R^2)^2 + L(u'/R)^2)$ and $\int_{S_R}|\Omega_k|^2 = Lv_\ell^2$:
   - $(0,0)$: $L\frac{|B_{00}|+\delta|B_{00,1}|}{R}(u/R^2)^2 \le C\frac{L^2}{R}(u/R^2)^2 \le \frac{3C}{LR}\int_{S_R}|\nabla U_k|^2 \le C\Phi_k(R)$;
   - $(0,1)$: $2L\frac{|B_{01}|+\delta|B_{01,1}|}{R}|u/R^2||u'/R| \le C\frac{L^2}{R}|u/R^2||u'/R| \le \frac{3C}{L^{1/2}R}\int_{S_R}|\nabla U_k|^2 \le C\Phi_k(R)$;
   - $(1,1)$: $L\frac{|B_{11}|}{R}(u'/R)^2 \le \frac{3C}{LR}\int_{S_R}|\nabla U_k|^2 \le C\Phi_k(R)$;
   - $(0,2)$: $2L\frac{|B_{02}|}{R}|u/R^2||v_\ell| \le \frac{2C\sqrt{3}}{LR}\big(\int_{S_R}|\nabla U_k|^2\big)^{1/2}\big(\int_{S_R}|\Omega_k|^2\big)^{1/2} \le C\Phi_k(R)$;
   - $(1,2)$: $2L\frac{|B_{12}|}{R}|u'/R||v_\ell| \le \frac{2C\sqrt{3}}{L^{1/2}R}\big(\int_{S_R}|\nabla U_k|^2\big)^{1/2}\big(\int_{S_R}|\Omega_k|^2\big)^{1/2} \le C\Phi_k(R)$;
   - $(2,2)$: $L|B_{22}|v_\ell^2 \le C\int_{S_R}|\Omega_k|^2 \le C\Phi_k(R)$.

Summing over all $k = (\mathbf{T}/\mathbf{P},\ell,m)$ yields $\sum_k L\,|F_k(R)| \le C\sum_k\Phi_k(R) = C\Phi(R)$. At the origin **for smooth DSS profiles**, $\lim_{r\to0^+}F_k(r) = 0$ by smoothness ($u(r) = c_{\ell+1}r^{\ell+1} + O(r^{\ell+3})$, as in [A] Section 3.4), and $\Phi(\rho) \le C\rho \to 0$ as $\rho\to0^+$ since the smooth integrand is bounded near $0$. (Extension of this $\rho \to 0^+$ uniform-flux origin step to general finite-energy $H^2_\sigma$ solutions, where $H^2$ yields $\nabla\Omega \in L^2$ rather than local $L^\infty$ so integrable $f(\rho)$ need not satisfy $f(\rho)/\rho \to 0$ without smooth approximation or continuity, remains `OPEN`.)

**Absolute channel summability and limit.** Define the channel-local summable majorant density on $S_r$:
$$\mathcal{M}_k(r) := \int_{S_r}\big(|\Delta U_k|^2 + |\Omega_k|^2 + |S(U_k)|_F^2\big)\,dS.$$
Because $w_k$, $w_k'$, $w_k - r w_k'$, $\psi_{T_1} - r\psi_{T_1}'$, and $\psi_{T_1}(r)/r = -\frac{9r}{10(3+r^2)}w_{T_1}(r)$ are uniformly bounded on $[0,\infty)$ while $\eta(r) \ge 1/2$ and $(1+r)^{-2} \le 1$, each channel integrand $L|\mathcal{I}_k(r)|$ of [A] Section 3.4 is dominated uniformly in $\ell, m, r$ by $C_0\mathcal{M}_k(r)$:
- On toroidal $\mathbf{T}_{\ell,m}[u]$: $L(H_\ell u)^2 = \int_{S_r}|\Delta U_k|^2$, $L(u')^2 + L^2(u/r)^2 = \int_{S_r}|\Omega_k|^2$, $\frac{L}{2}\big((u'-2u/r)^2 + (L-2)(u/r)^2\big) = \int_{S_r}|S(U_k)|_F^2$, and $W_{\mathrm{rad},k} = w_k H_\ell u - w_k' u' + \psi_k\frac{Lu}{r^2}$ satisfies $L W_{\mathrm{rad},k}^2 = \int_{S_r}|W_{\mathrm{mod}}(U_k)|^2 \le C\int_{S_r}(|\Delta U_k|^2 + |\Omega_k|^2)$ (using $L=2$ on $\mathbf{T}_1$ where $\psi_k\ne0$); applying $|H_\ell u\cdot W_{\mathrm{rad},k}| \le \frac{1}{2}(H_\ell u)^2 + \frac{1}{2}W_{\mathrm{rad},k}^2$ bounds every term of $L|\mathcal{I}_{T,k}(r)|$ by $C_0\mathcal{M}_k(r)$.
- On poloidal $\mathbf{P}_{\ell,m}[u]$: $L((v_\ell')^2 + L(v_\ell/r)^2) = \int_{S_r}|\Delta U_k|^2$, $Lv_\ell^2 = \int_{S_r}|\Omega_k|^2$, $\int_{S_r}|S(U_k)|_F^2$ equals the strain quadratic form in $\mathcal{I}_{P,k}$, the cross term obeys $L|w_k' v_\ell v_\ell'| \le \frac{1}{2}\|w_k'\|_\infty\int_{S_r}(|\Omega_k|^2 + |\Delta U_k|^2)$, and $\int_{S_r}|W_{\mathrm{mod}}(U_k)|^2 = L(w_k^2((v_\ell')^2+L(v_\ell/r)^2) + 2w_k w_k' v_\ell v_\ell' + (w_k')^2 v_\ell^2) \le C\int_{S_r}(|\Delta U_k|^2 + |\Omega_k|^2)$; hence every term of $L|\mathcal{I}_{P,k}(r)|$ is bounded by $C_0\mathcal{M}_k(r)$.

By sphere-by-sphere $O(3)$ Schur orthogonality of $\Delta U$, $\Omega$, and $S(U)$, integrating and summing over all channels yields
$$\sum_k L\int_0^\infty |\mathcal{I}_k(r)|\,dr \;\le\; C_0\sum_k \int_0^\infty \mathcal{M}_k(r)\,dr \;=\; C_0\Big(\|\Delta U\|_{L^2(\mathbb{R}^3)}^2 + \|\Omega\|_{L^2(\mathbb{R}^3)}^2 + \|S(U)\|_{L^2(\mathbb{R}^3)}^2\Big) \;<\; \infty,$$
both for a profile $U = W$ (by Section 2, $|\nabla^j W| \le C(1+|y|)^{-1-j}$ gives $\Delta W, \Omega, S(W) \in L^2(\mathbb{R}^3)$) and for finite-energy $H^2_\sigma$ solutions (Theorem A).
For a smooth profile, $\Phi(R)=O(R^{-2})\to0$ directly as $R\to\infty$; for finite-energy $H^2_\sigma$ solutions (Theorem A), $\int_1^\infty\Phi\,dR \le C(\|\Omega\|^2 + \|\nabla U\|^2 + \|\nabla\Omega\|^2) < \infty$ gives $\Phi(R_n)\to0$ along some $R_n\to\infty$ at infinity (while the $\rho\to0^+$ origin step for general $H^2_\sigma$ remains `OPEN` as noted above). Per channel $\int_\rho^{R}Z_k^\top M_kZ_k\,dr = \mathrm{bulk}_k(\rho,R) - F_k(R) + F_k(\rho)$, so with
$Z_k^\top M_kZ_k\ge0$ the bulk on $\{\rho < |y| < R_n\}$ is $\ge -\sum_k L|F_k(R_n)| - \sum_k L|F_k(\rho)| \ge -C(\Phi(R_n)+\Phi(\rho))\to0$ for smooth DSS profiles, and
Fubini/dominated convergence against the integrable majorant $\sum_k L\int_0^\infty |\mathcal{I}_k(r)|\,dr < \infty$ justifies exchanging the channel sum with $\int_\rho^{R_n}$ and with $\rho\to0^+$, $R_n\to\infty$ for smooth DSS profiles. This replaces the Fatou step of [A] Section 3.4 on smooth DSS profiles (Fatou was applied to $I_k$, which is not shown nonnegative, and the sum over $\ell$ was exchanged with $R\to\infty$ without a uniform bound). No certified constant of [A] changes.

## References

- [A] Sonny, *Explicit-Constant Finite-Time Type I Blowup Exclusion for 3D Navier–Stokes Beyond Uniform L^3 Bounds
  (209/50 = 4.1800)…*, `gcy-ns-type1-418-v1`, Zenodo, 2026. doi:10.5281/zenodo.24593291.
- [AB] L. Alpöge and T. Buckmaster, *Finite-time blow-up for the Navier–Stokes equations*, 20 Nov 2026,
  https://github.com/tristanbuckmaster/navier-stokes (paper + Lean 4 formalization, commit ad53419).
- [BT] Z. Bradshaw and T.-P. Tsai, *Rotationally corrected scaling invariant solutions to the Navier–Stokes equations*,
  Comm. PDE 42 (2017), 1065–1087. doi:10.1080/03605302.2017.1323922. (Open Problems 5.1, 5.2.)
- [CW] D. Chae and J. Wolf, *Removing discretely self-similar singularities for the 3D Navier–Stokes equations*,
  Comm. PDE 42 (2017), 1359–1374. doi:10.1080/03605302.2017.1358275.
- [PV] B. Pineau and V. Vicol, *On rotated backwards self-similar solutions of the incompressible 3D Navier–Stokes
  equations*, arXiv:2607.09619 (2026).
- [NRS] J. Nečas, M. Růžička and V. Šverák, *On Leray's self-similar solutions of the Navier–Stokes equations*,
  Acta Math. 176 (1996), 283–294. doi:10.1007/BF02551584.
- [T] T.-P. Tsai, *On Leray's self-similar solutions of the Navier–Stokes equations satisfying local energy estimates*,
  Arch. Rational Mech. Anal. 143 (1998), 29–51. doi:10.1007/s002050050099.
- [CKN] L. Caffarelli, R. Kohn and L. Nirenberg, *Partial regularity of suitable weak solutions of the Navier–Stokes equations*,
  Comm. Pure Appl. Math. 35 (1982), 771–831. doi:10.1002/cpa.3160350604.
- [ESS] L. Escauriaza, G. A. Seregin and V. Šverák, *$L_{3,\infty}$-solutions of Navier–Stokes equations and backward uniqueness*,
  Russian Math. Surveys 58 (2003), 211–250. doi:10.1070/RM2003v058n02ABEH000609.
