# Certified Nonlinear Upper Bound Below the 2020 Barnard-Steinerberger Barrier for the Autocorrelation Constant C_1c

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p78-autocorrelation-1c-upper-v1`
- **Verification Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report URL:** `https://gocheckyourself.org/reports/gcy-p78-autocorrelation-1c-upper-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **AMS / MSC Classification:** Primary `42A85`; Secondary `26D10`, `42A82`, `65G20`, `03B35`

---

## 1. Scope, Evidence Taxonomy, Root Integrity Anchor, and Trust Boundary

### 1.1 Problem Definition and Barrier Context

For every non-negative $f \in L^1(\mathbb{R})$ with $\int_{\mathbb{R}} f(x)\,dx = 1$, its autocorrelation is the even non-negative measurable function
$$(f \star f)(t) := \int_{\mathbb{R}} f(x) f(x+t)\,dx \in [0, +\infty],$$
which by Tonelli's theorem satisfies $\int_{\mathbb{R}} (f \star f)(t)\,dt = \left(\int_{\mathbb{R}} f(x)\,dx\right)^2 = 1$ and is therefore finite almost everywhere on $\mathbb{R}$. The Barnard-Steinerberger autocorrelation constant [1, 2] (constant `1c` in `teorth/optimizationproblems` and Problem 6 of Georgiev, Gómez-Serrano, Tao, and Wagner [5]; see also [3] for the equivalent normalization $\tau = C_{1c}^{-1/2}$ linked to $g$-difference bases and [4] for the averaged-lag variant) is
$$C_{1c} := \sup_{\substack{f \in L^1(\mathbb{R}),\; f \ge 0 \\ \int_{\mathbb{R}} f = 1}} \min_{0 \le t \le 1} (f \star f)(t).$$
(More generally, our proof applies to $\operatorname{ess\,inf}_{0 \le t \le 1} (f \star f)(t)$, which is at least $\inf_{0 \le t \le 1} (f \star f)(t)$.)

Let $x^* \in (\pi, 3\pi/2)$ be the unique solution of $\sin x - x \cos x = 0$ on $(\pi, 3\pi/2)$, and define
$$\theta_0 := -\frac{\sin x^*}{x^*} = -\cos x^*, \qquad L_0 := \frac{2\pi}{x^*}, \qquad D_0 := \frac{1}{2(1 + \theta_0)}.$$
Barnard and Steinerberger [1] introduced the constant and established the upper bound $C_{1c} \le 0.411$; Madrid and Ramos [2, eq. (1.2)] wrote out its exact closed form
$$C_{1c} \;\le\; D_0 = \frac{1}{2(1 + \theta_0)} = 0.41076748818940533767\dots$$
and proved [2, Thm. 4.1] that **no linear dual test-function argument of this Bochner / positive-definite type on $g = f \star f$ can improve $D_0$**, while showing non-quantitatively that $D_0$ is not sharp within a restricted class of functions. More recently, `SeanSagait` [12] constructed an explicit two-component rational mixture $\lambda_1 (f_1 \star f_1) + \lambda_2 (f_2 \star f_2)$ (independently replayed in exact arithmetic by Canli [10]) with $\min_{[0,1]} (\lambda_1 f_1 \star f_1 + \lambda_2 f_2 \star f_2) = 0.4106833868\dots$, proving that no linear test-measure inequality of the form $\min_{[0,1]} (f \star f) \le \int_0^1 (f \star f)\,d\nu \le \lambda$ (including any copositive relaxation of a single linear test measure $\nu$) can certify an upper bound below $0.4106833868\dots$.

The exact structural obstruction behind $D_0$ is transparent on the periodized circle $\mathbb{T}_{L_0} := \mathbb{R}/(L_0 \mathbb{Z})$: the signed-free positive-definite measure
$$G_0(t) := (1 - 2 D_0)\,\delta_0 + D_0 W(t), \qquad W(t) := \sum_{n \in \mathbb{Z}} \mathbf{1}_{[-1, 1]}(t + n L_0),$$
has total mass $1$, satisfies $G_0 \ge D_0 W$, and has Fourier coefficients $\hat{G}_0(\pm 1) = 0$ and $\hat{G}_0(n) > 0$ for every $n \neq \pm 1$. Thus $G_0$ is feasible for every positive-definite linear relaxation on $G = F \star_{\mathbb{T}} F$, yet **$G_0$ cannot be realized as $F \star_{\mathbb{T}} F$ for any non-negative $F \in L^1(\mathbb{T}_{L_0})$**: the singular atom $(1 - 2 D_0)\delta_0$ forces $F$ itself to carry a concentrated spike of mass $a \approx \sqrt{1 - 2 D_0} \approx 0.4224$, which generates an unavoidable nonlinear cross-correlation $2(F_S \star_{\mathbb{T}} F_B)$ against the remaining bulk $F_B$. Exploiting this nonlinear rank-1 spike-bulk structure yields our main theorem:
$$C_{1c} \;\le\; \frac{1{,}643{,}069}{4{,}000{,}000} \;=\; 0.41076725 \;<\; D_0 \qquad (D_0 - U \ge 2.3818940533767 \times 10^{-7}).$$

### 1.2 Evidence Taxonomy and Root Cryptographic Integrity Anchor

Every statement in this deposit carries an explicit evidence tag matching its verification artifact:

- **`PROVED`:** Established unconditionally inside the standalone zero-Mathlib Lean `4.34.1` kernel (`lean/Autocorrelation1cCertified.lean`, `262` kernel constants, `9` pinned target theorems, `108` pinned local definitions, `trustLevel = 0`, `0` uses of `Classical.choice`, `0` uses of `sorry`, `0` uses of `native_decide`, `0` custom axioms, `7/7` planted Lean refutations).
- **`COMPUTED (160-bit Pure Stdlib)`:** Established by rigorous outward-rounded 160-bit integer-dyadic interval arithmetic implemented using only the Python 3 standard library (`scripts/verify_bundle.py --exact-stdlib --skip-lean`, zero third-party packages, zero floating-point comparisons in any interval step).
- **`COMPUTED (256-bit FLINT/Arb)`:** Established independently by rigorous outward-rounded 256-bit ball arithmetic (`python-flint`, `ctx.dps = 80`, `scripts/verify_bundle.py` Stage 5), cross-checked leaf-by-leaf against the 160-bit pure-stdlib engine.
- **`COMPUTED`:** Uncertified floating-point numerical diagnostic reported transparently with discretization size and residual (used solely for the exploratory $C_{1c}$ lower-bound KKT audit in Section 4).
- **`PAPER PROOF (UNREFEREED)`:** A self-contained written analytic argument in Section 2 that is not yet mechanized inside Lean and has not yet undergone external journal peer review.
- **`CONDITIONAL`:** The headline bound $C_{1c} \le 1{,}643{,}069/4{,}000{,}000$ obtained by combining our Lean `4.34.1` algebraic and rational core (`PROVED`), our rigorous outward-rounded 160-bit stdlib and 256-bit FLINT/Arb interval certifications (`COMPUTED`), the written analytic reduction in Section 2 (`PAPER PROOF (UNREFEREED)`), and the problem formulation of [1, 2] (`CITED`).
- **`CITED`:** A prior theorem, published bound, or publicly archived certificate attributed strictly to its authors.
- **`OPEN`:** A mathematical target or formalization boundary explicitly outside what is established here.

The published archive SHA-256 digest of `gcy-p78-autocorrelation-1c-upper-v1.zip` is the **root cryptographic integrity anchor** for this deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`9` sealed payload files plus `SHA256SUMS.txt`, `10` total files across `3` directories `data/`, `lean/`, `scripts/`). Running `python -B -O -I scripts/verify_bundle.py` (or `--exact-stdlib --skip-lean`) from an unpacked read-only copy writes `0` bytes inside the unpacked directory.

### 1.3 Formal-to-Informal Bridge, Trust Boundary, and Non-Goals

The table below separates (i) what `lean/Autocorrelation1cCertified.lean` proves literally inside the Lean `4.34.1` kernel (`trustLevel = 0`, `0 Classical.choice`), (ii) what `scripts/verify_bundle.py` certifies rigorously in both pure-Python stdlib 160-bit integer-dyadic interval arithmetic and 256-bit FLINT/Arb, and (iii) what is established in written mathematical prose (`PAPER PROOF (UNREFEREED)`).

| Verification Layer | Artifact | Literal Scope Checked | Evidence Tag | Explicit Boundary / Unformalized Dependency |
|---|---|---|---|---|
| **Lean 4.34.1 Kernel Core** | `lean/Autocorrelation1cCertified.lean` + `lean/CheckReplay.lean` + `lean/Autocorrelation1cCertified_planted_fail.lean` | `262` constants, `9` pinned target theorems (`8 [Quot.sound, propext]`, `1 []`), `108` pinned local helper definitions, `0 Classical.choice`, `7/7` planted Lean refutations: (1) `bs2020_int_deficit_iff` (cross-multiplied integer deficit equivalence); (2) `scaled_quadratic_duality_int` ($w(2ug) - g^2 \le w(w u^2)$ in `Int`); (3) `int_square_decomp_and_double_sum` ($(a+b)^2 = a^2 + 2ab + b^2$, finite double-sum factorization, $2ab \ge 0$); (4) `int_monotone_convex_combination_bounds` (three integer monotone replacement chains for Pass 1 and Pass 2); (5) `convex_quadratic_interval_negativity_int` (convex quadratic negativity on $[J, x_{\mathrm{lb}}]$ from endpoint negativity in `Int`); (6) `finite_com_cancellation_and_pairwise_variance_int` (finite weighted COM linear cancellation and $2\operatorname{Var} = A \cdot \text{PairwiseSq}$); (7) `affine_endpoint_nonnegativity_int` ($a \in [a_{\mathrm{lo}}, a_{\mathrm{hi}}]$ affine endpoint non-negativity in `Int`); (8) `contiguous_interval_cover_soundness` (list-induction gap-free cover soundness on `Nat`); and (9) `c1c_frozen_cover_and_pd_cert` (`decide`, `axioms=[]`: 7 frozen leaves contiguously covering $[4059/10000, 4489/10000]$, all `175` PD modes $w_n > 0$ with $w_0 + 2\sum_{n=1}^{24} w_n = 1$, all `175` dual modes $q_n$ of length `25`, $u_{1,\mathrm{den}} > 0$, exact concentration parameter arithmetic, and `[Sag2026]_ub < 1643069/4000000 < D_0_lb` with $D_{0,\mathrm{lb}} - U > 238/10^9$). | **`PROVED`** | Does **not** formalize Lebesgue integration, Tonelli/Fubini, real trigonometric functions, or outward interval arithmetic inside Lean. Verbatim equality of all `7` leaves (`350/350` `w_n` and `q_n` rational modes, `u_0`, `u_1`, intervals) between `lean/Autocorrelation1cCertified.lean` and `data/cert_1c_upper_nonlinear.json` is enforced by Stage 2 of `scripts/verify_bundle.py`. |
| **Pure-Python Stdlib 160-Bit Interval Replay** | `scripts/verify_bundle.py --exact-stdlib --skip-lean` | Zero third-party imports, zero floats in interval arithmetic: Machin $\pi$ enclosure, unique root $x^* \in (4.4934, 4.4935)$ with $x^*\sin x^* < 0$, $\theta_0, L_0, D_0, D_0 - U > 0, \Delta > 0$, $C_\tau$ over `2048` subintervals, all `10` geometric domain inequalities (including $L_0/2 - 2 r_1 - \rho > d_{B2}$), Pass-1 + Pass-2 pure-rational exclusion on $[176/1000, 4059/10000]$ over `64` subintervals (with strict positive-discriminant check), adaptive 2nd-order Taylor trigonometric certification of all `7` inequalities on $[0, \pi]$, all `7` contradiction gaps $\ge +0.002839422618406$, strict outward receipt checks, verbatim `350/350` Lean-to-JSON mode parity, and `10/10` isolated planted Python controls. | **`COMPUTED` (160-bit Pure Stdlib)** | Connects to $C_{1c}$ through the written analytic reduction in Section 2 (`PAPER PROOF (UNREFEREED)`). |
| **256-Bit FLINT/Arb Independent Replay** | `scripts/verify_bundle.py` (Stage 5) + `data/arb_certification_receipt.json` | Independent 256-bit (`ctx.dps = 80`) outward-rounded ball certification of the entire `data/cert_1c_upper_nonlinear.json` certificate, leaf-by-leaf cross-agreement (`< 10^{-12}`) against the 160-bit pure-stdlib engine, strict outward verification of every receipt field, plus `2` additional Arb planted controls (`12/12` planted Python total). | **`COMPUTED` (256-bit FLINT/Arb)** | Relies on FLINT/Arb soundness and the written analytic reduction in Section 2. |
| **Analytic Reduction to $C_{1c}$ (Steps 0-3)** | Section 2 of `MANUSCRIPT.md` | Self-contained derivations of Step 0 (Tonelli periodization & Fubini deficit identity), Step 1 (flat-top trapezoid concentration & $L^1$ continuity maximum attainment), Step 2 (Pass-1 quadratic snap & Pass-2 Chebyshev core exclusion with explicit wrap-around geometry), and Step 3 (finite-polynomial Fubini bulk-bulk duality & COM Lagrange Taylor cancellation). | **`PAPER PROOF (UNREFEREED)`** + **`CONDITIONAL`** on **`CITED`** [1, 2] | Not yet formalized inside Lean; not yet externally journal-refereed. |

### 1.4 Explicitly `OPEN` Walls (Non-Goals)

1. **Exact Value of $C_{1c}$ Remains `OPEN`:** Combining the published lower bound $C_{1c} \ge 0.4103781957225154\dots$ of `SeanSagait` [11] with our upper bound $C_{1c} \le 1{,}643{,}069/4{,}000{,}000 = 0.41076725$ narrows the gap by $2.381894 \times 10^{-7}$ while leaving an interval of width $3.89054 \times 10^{-4}$ strictly `OPEN`.
2. **Crossing the `[Sag2026b]` Linear-Mixture Floor Remains `OPEN`:** Our single-radius flat-top trapezoid certificate breaks the 2020 Barnard-Steinerberger linear barrier $D_0$, while remaining above the two-component mixture floor $0.4106833868\dots$ of [12]. Sharpening the concentration geometry (for example via multi-radius kernels or coupled bulk constraints) to push further down remains `OPEN`.
3. **Global Optimality of `[Sag2026]` on the Lower Side Remains `OPEN`:** Section 4 reports an uncertified `COMPUTED` $N = 2500$ KKT dual audit and $K = 2048$ extended-support search that found no witness above `[Sag2026]`; proving whether a multi-spike maximizer exists above `[Sag2026]` remains strictly `OPEN`.
4. **Full Analytic Lean Formalization and External Peer Review Remain `OPEN`:** Mechanizing Lebesgue integration, trigonometric enclosures, and Steps 0-3 inside Lean, as well as independent specialist journal peer review, remain `OPEN`.

---

## 2. Theorem 2.1: Certified Nonlinear Upper Bound $C_{1c} \le 1{,}643{,}069 / 4{,}000{,}000 = 0.41076725$

**Theorem 2.1 (`PROVED` algebraic/rational core + `COMPUTED` 160-bit stdlib & 256-bit FLINT/Arb + `PAPER PROOF (UNREFEREED)` + `CONDITIONAL` on [1, 2]).** *For every non-negative $f \in L^1(\mathbb{R})$ with $\int_{\mathbb{R}} f(x)\,dx = 1$,*
$$\operatorname{ess\,inf}_{0 \le t \le 1} \int_{\mathbb{R}} f(x) f(x+t)\,dx \;<\; \frac{1{,}643{,}069}{4{,}000{,}000} = 0.41076725.$$
*In particular, $C_{1c} \le \frac{1{,}643{,}069}{4{,}000{,}000} = 0.41076725 < D_0 = \frac{1}{2(1+\theta_0)}$, improving the 2020 Barnard-Steinerberger upper bound $D_0$ by at least $2.3818940533767 \times 10^{-7}$.*

### 2.1 Rigorous Constants and Assumption for Contradiction

Consider $g_{\mathrm{root}}(x) := \sin x - x \cos x$ on $[4.4934, 4.4935] \subset (\pi, 3\pi/2)$. Its derivative is $g_{\mathrm{root}}'(x) = x \sin x$. Both the 160-bit pure-stdlib engine and 256-bit FLINT/Arb certify $g_{\mathrm{root}}(4.4934) > 0$, $g_{\mathrm{root}}(4.4935) < 0$, and $x \sin x < 0$ across the entire enclosure, establishing a unique root $x^* \in [4.49340945790906417530,\, 4.49340945790906417531]$ and outward enclosures (`data/arb_certification_receipt.json`):
- $\theta_0 := -\frac{\sin x^*}{x^*} \in [0.21723362821122165740,\, 0.21723362821122165741]$,
- $L_0 := \frac{2\pi}{x^*} \in [1.39831131928568239327,\, 1.39831131928568239328]$,
- $D_0 := \frac{1}{2(1 + \theta_0)} \in [0.41076748818940533767,\, 0.41076748818940533768]$.

Assume for contradiction that there exists $f \in L^1(\mathbb{R})$ with $f \ge 0$, $\int_{\mathbb{R}} f(x)\,dx = 1$, and
$$\operatorname{ess\,inf}_{0 \le t \le 1} (f \star f)(t) \;\ge\; m := \frac{1{,}643{,}069}{4{,}000{,}000} = 0.41076725.$$
Since $(f \star f)(-t) = (f \star f)(t)$, we have $(f \star f)(t) \ge m$ for almost every $t \in [-1, 1]$. Define the Barnard-Steinerberger deficit
$$\Delta := 1 - 2 m (1 + \theta_0) \in [5.7986430812129 \times 10^{-7},\; 5.7986430812130 \times 10^{-7}], \qquad D_0 - m \ge 2.3818940533767 \times 10^{-7} > 0.$$

### 2.2 Step 0 — Exact $L^1$ Periodization onto $\mathbb{T}_{L_0}$ and Fourier Deficit Identity (`PAPER PROOF (UNREFEREED)`)

Identify $\mathbb{T}_{L_0} := \mathbb{R}/(L_0 \mathbb{Z})$ with its fundamental domain $[-L_0/2, L_0/2)$, and define the $L_0$-periodization
$$F(u) := \sum_{k \in \mathbb{Z}} f(u + k L_0) \qquad (u \in \mathbb{T}_{L_0}).$$
By Tonelli's theorem for non-negative measurable functions, $F \ge 0$ is measurable on $\mathbb{T}_{L_0}$ with $\int_{\mathbb{T}_{L_0}} F(u)\,du = \int_{\mathbb{R}} f(x)\,dx = 1$, hence $F \in L^1(\mathbb{T}_{L_0})$ and $F(u) < \infty$ a.e. Define the periodic autocorrelation $G := F \star_{\mathbb{T}} F$ on $\mathbb{T}_{L_0}$ by
$$G(t) := \int_{\mathbb{T}_{L_0}} F(u) F(u + t)\,du \qquad (t \in \mathbb{T}_{L_0}).$$
By Tonelli's theorem,
$$G(t) = \int_{-L_0/2}^{L_0/2} \sum_{j, k \in \mathbb{Z}} f(u + j L_0) f(u + t + k L_0)\,du = \sum_{n \in \mathbb{Z}} \int_{\mathbb{R}} f(x) f(x + t + n L_0)\,dx = \sum_{n \in \mathbb{Z}} (f \star f)(t + n L_0)$$
for almost every $t \in [-L_0/2, L_0/2)$, with $\int_{\mathbb{T}_{L_0}} G(t)\,dt = \left(\int_{\mathbb{T}_{L_0}} F\right)^2 = 1$ (so $G \in L^1(\mathbb{T}_{L_0})$).

Because $L_0 \in (1.39831, 1.39832)$, we have $0 < L_0 - 1 < L_0/2 < 1 < 2 L_0 - 1 - L_0/2$. Checking the integer shifts $t + n L_0$ for $t \in [-L_0/2, L_0/2)$:
- For $|t| < L_0 - 1$: $n = 0$ lands in $(-1, 1)$, while $|t \pm L_0| > L_0 - (L_0 - 1) = 1$, so **exactly $1$** shift lands in $[-1, 1]$.
- For $L_0 - 1 \le |t| < L_0/2$: both $n = 0$ (giving $t \in (-1, 1)$) and $n = -\operatorname{sgn}(t)$ (giving $|t - \operatorname{sgn}(t) L_0| = L_0 - |t| \le 1$) land in $[-1, 1]$, while every other integer shift satisfies $|t + n L_0| \ge 2 L_0 - L_0/2 = \frac{3}{2} L_0 > 2 > 1$, so **exactly $2$** shifts land in $[-1, 1]$.

Defining $W(t) := \sum_{n \in \mathbb{Z}} \mathbf{1}_{[-1, 1]}(t + n L_0)$, we have $W(t) = 1$ on $|t| < L_0 - 1$, $W(t) = 2$ on $L_0 - 1 \le |t| < L_0/2$, $\int_{\mathbb{T}_{L_0}} W(t)\,dt = 2$, and
$$G(t) \ge m W(t) \quad \text{a.e. on } \mathbb{T}_{L_0}.$$
Set $H(t) := G(t) - m W(t) \ge 0$ a.e. Then $H \in L^1(\mathbb{T}_{L_0})$ with $\int_{\mathbb{T}_{L_0}} H(t)\,dt = 1 - 2m$.

For every $n \in \mathbb{Z}$, define the unnormalized torus Fourier coefficient $\hat{F}(n) := \int_{\mathbb{T}_{L_0}} F(x) e^{-i n x^* x}\,dx$. Since $F \in L^1(\mathbb{T}_{L_0})$ and $|\cos(x^*(x - y))| \le 1$, Fubini's theorem (requiring no $L^2$ assumption on $F$) yields
$$\int_{\mathbb{T}_{L_0}} G(t) \cos(x^* t)\,dt = \iint_{\mathbb{T}_{L_0}^2} F(x) F(y) \cos(x^*(x - y))\,dx\,dy = |\hat{F}(1)|^2.$$
Meanwhile, because $\cos(x^* t)$ is $L_0$-periodic ($x^* L_0 = 2\pi$),
$$\int_{\mathbb{T}_{L_0}} W(t) \cos(x^* t)\,dt = \int_{-1}^{1} \cos(x^* t)\,dt = \frac{2 \sin x^*}{x^*} = -2\theta_0.$$
Integrating $H(t) = G(t) - m W(t)$ against $1 - \cos(x^* t) \ge 0$ gives the exact Fourier deficit identity:
$$\int_{\mathbb{T}_{L_0}} H(t)\bigl(1 - \cos(x^* t)\bigr)\,dt + |\hat{F}(1)|^2 = (1 - 2m) - 2 m \theta_0 = 1 - 2 m (1 + \theta_0) = \Delta.$$
Since both left-hand terms are non-negative, we conclude immediately:
$$\int_{\mathbb{T}_{L_0}} H(t)\bigl(1 - \cos(x^* t)\bigr)\,dt \;\le\; \Delta, \qquad |\hat{F}(1)| \;\le\; \sqrt{\Delta}. \tag{2.1}$$

### 2.3 Step 1 — Flat-Top Trapezoid Concentration (`PAPER PROOF (UNREFEREED)` + `COMPUTED`)

Fix exact rational concentration parameters (`data/cert_1c_upper_nonlinear.json`, verified in `Autocorrelation1cCertified.c1c_frozen_cover_and_pd_cert`):
$$r = \frac{1}{250}, \quad \alpha = \frac{3}{10}, \quad r_1 = \frac{1+\alpha}{2} r = \frac{13}{5000}, \quad r_2 = \frac{1-\alpha}{2} r = \frac{7}{5000}, \quad S = \frac{7}{500}, \quad \rho = \frac{1}{625}.$$
Note that $r_1 + r_2 = r$, $r_1 - r_2 = \alpha r = 3/2500$, $0 < \rho \le r_1 < S$, and $2S = 7/250 = 0.028 < L_0 - 1 \approx 0.39831$.

Define the even flat-top trapezoid kernel $\tau : \mathbb{T}_{L_0} \to [0, 1]$ by
$$\tau(t) := \frac{1}{2 r_2} (\mathbf{1}_{[-r_1, r_1]} \star_{\mathbb{T}} \mathbf{1}_{[-r_2, r_2]})(t) = \begin{cases} 1, & |t| \le \alpha r, \\ \dfrac{r - |t|}{2 r_2}, & \alpha r < |t| \le r, \\ 0, & r < |t| \le L_0/2. \end{cases}$$
Because $x^* r < \pi$, the denominator $1 - \cos(x^* t)$ is strictly positive and strictly increasing on $(0, L_0/2]$. On $t \in [r, L_0/2]$, $1 - \tau(t) = 1$, so $\frac{1 - \tau(t)}{1 - \cos(x^* t)} \le \frac{1}{1 - \cos(x^* r)}$. On each of `2048` uniform subintervals $[a_k, b_k]$ covering $[\alpha r, r]$, the numerator $1 - \tau(t) = (t - \alpha r)/(2 r_2)$ is strictly increasing and the denominator $1 - \cos(x^* t)$ is strictly increasing, so $\sup_{t \in [a_k, b_k]} \frac{1 - \tau(t)}{1 - \cos(x^* t)} \le \frac{(b_k - \alpha r)/(2 r_2)}{1 - \cos(x^* a_k)}$. Taking the maximum over $k = 0, \dots, 2047$ and the tail bound at $t = r$ yields a rigorous constant
$$C_\tau \;\le\; 7378.66867720 < 7378.6687 \quad \text{such that} \quad 1 - \tau(t) \le C_\tau\bigl(1 - \cos(x^* t)\bigr) \;\;\forall t \in \mathbb{T}_{L_0}.$$
Since $r < L_0 - 1$, $W \equiv 1$ on $[-r, r]$ and $\int_{\mathbb{T}_{L_0}} \tau(t)\,dt = 2 r_1$. Combining $G = m W + H$ with (2.1) gives
$$I_\tau := \int_{\mathbb{T}_{L_0}} G(t)\,\tau(t)\,dt = 2 m r_1 + \int_{\mathbb{T}_{L_0}} H(t)\,dt - \int_{\mathbb{T}_{L_0}} H(t)\bigl(1 - \tau(t)\bigr)\,dt \ge (1 - 2m) + 2 m r_1 - C_\tau \Delta =: J_\tau.$$
Both interval verifiers certify $J_\tau \ge J_{\tau,\mathrm{lb}} := 0.176322863092 > 0.17632286 > 176/1000$.

Now define the smoothed probability measure $d\mu(u) := \left(\frac{1}{2 r_2} \int_{u - r_2}^{u + r_2} F(y)\,dy\right) du$ on $\mathbb{T}_{L_0}$ ($\mu(\mathbb{T}_{L_0}) = 1$) and the sliding-window mass
$$A_1(u) := \int_{u - r_1}^{u + r_1} F(x)\,dx \qquad (u \in \mathbb{T}_{L_0}).$$
Because $F \in L^1(\mathbb{T}_{L_0})$, translation $u \mapsto F(\cdot + u)$ is continuous in $L^1(\mathbb{T}_{L_0})$, so $A_1$ is **continuous on the compact circle $\mathbb{T}_{L_0}$** and attains its global maximum $a_1 := \max_{u \in \mathbb{T}_{L_0}} A_1(u)$. Translating $F$ on $\mathbb{T}_{L_0}$ (which leaves $G$, $H$, $I_\tau$, and $|\hat{F}(1)|$ invariant), we may assume without loss of generality that $A_1(0) = a_1$. By Tonelli's theorem,
$$I_\tau = \int_{\mathbb{T}_{L_0}} A_1(u)\,d\mu(u). \tag{2.2}$$
Set $a := \int_{-S}^{S} F(x)\,dx$. Since $r_1 < S$ and $F \ge 0$, we have $J_\tau \le I_\tau \le a_1 \le a$. Moreover, for $x, y \in [-S, S]$ we have $x - y \in [-2S, 2S]$ with $2S < L_0 - 1$ (no wrap-around, $W \equiv 1$ on $[-2S, 2S]$), so by Tonelli's theorem and $\int H = 1 - 2m$,
$$a^2 = \iint_{[-S, S]^2} F(x) F(y)\,dx\,dy \le \int_{-2S}^{2S} G(t)\,dt = 4 m S + \int_{-2S}^{2S} H(t)\,dt \le (1 - 2m) + 4 m S.$$
Taking square roots yields $a \le a_{\max} := \sqrt{(1 - 2m) + 4 m S} \le 0.448852387763 < 0.44885239 < 4489/10000 < 1$.

### 2.4 Step 2 — Pass-1 Quadratic Snap and Pass-2 Core Chebyshev Exclusion (`PAPER PROOF (UNREFEREED)` + `COMPUTED`)

Let $\mu_{\mathrm{in}} := \mu(\{u \in \mathbb{T}_{L_0} : |u| \le S - r_1\})$. Whenever $|u| \le S - r_1$ and $|y - u| \le r_2$, we have $|y| \le S - r_1 + r_2 = S - \alpha r < S$, so Tonelli's theorem gives
$$\mu_{\mathrm{in}} = \int_{|u| \le S - r_1} \frac{1}{2 r_2} \int_{u - r_2}^{u + r_2} F(y)\,dy\,du \le \int_{-S}^{S} F(y)\,dy = a.$$

**Pass 1 (Off-window lag bound and quadratic snap):** Let $u \in [-L_0/2, L_0/2]$ satisfy $|u| > S - r_1$. For every $y \in [-r_1, r_1]$ and $x \in [u - r_1, u + r_1]$, the difference $t = x - y$ lies in the arc $[u - 2 r_1, u + 2 r_1] \subset \mathbb{T}_{L_0}$ of length $4 r_1$. By Tonelli's theorem,
$$a_1 A_1(u) = \int_{-r_1}^{r_1} \int_{u - r_1}^{u + r_1} F(y) F(x)\,dx\,dy \le \int_{u - 2 r_1}^{u + 2 r_1} G(t)\,dt = m \int_{u - 2 r_1}^{u + 2 r_1} W(t)\,dt + \int_{u - 2 r_1}^{u + 2 r_1} H(t)\,dt.$$
Let $d(t) := \operatorname{dist}(t, L_0 \mathbb{Z}) \in [0, L_0/2]$. Separate two exhaustive ranges:
- *Case A1 ($S - r_1 < |u| \le (L_0 - 1) - 2 r_1$):* Every $t \in [u - 2 r_1, u + 2 r_1]$ satisfies $d_{A1} := S - 3 r_1 \le |t| \le L_0 - 1 < L_0/2$, so $W(t) = 1$ a.e. on the arc and $d(t) \ge d_{A1} > 0$. By (2.1) and monotonicity of $1 - \cos(x^* s)$ on $[0, L_0/2]$, $a_1 A_1(u) \le 4 m r_1 + \Delta / (1 - \cos(x^* d_{A1})) =: E_{A1}$.
- *Case B1 ($(L_0 - 1) - 2 r_1 < |u| \le L_0/2$):* Here $W(t) \le 2$, so $\int W \le 8 r_1$. On the inner side, $|t| > (L_0 - 1) - 4 r_1 =: d_{B1} > 0$; on the wrap-around side, $L_0 - |t| \ge L_0 - (L_0/2 + 2 r_1) = L_0/2 - 2 r_1$. Both verifiers certify $L_0/2 - 2 r_1 > d_{B1} > 0$, whence $d(t) \ge d_{B1}$ across the entire arc and $a_1 A_1(u) \le 8 m r_1 + \Delta / (1 - \cos(x^* d_{B1})) =: E_{B1}$.

Setting $E_1 := \max(E_{A1}, E_{B1}) \le E_{1,\mathrm{ub}} := 0.008544453820$, we have $A_1(u) \le E_{1,\mathrm{ub}} / a_1$ for all $|u| > S - r_1$. Splitting (2.2) into $|u| \le S - r_1$ (where $A_1(u) \le a_1$) and $|u| > S - r_1$ gives
$$J_{\tau,\mathrm{lb}} \le J_\tau \le \mu_{\mathrm{in}} a_1 + (1 - \mu_{\mathrm{in}}) \frac{E_{1,\mathrm{ub}}}{a_1}.$$
Both interval verifiers certify $J_{\tau,\mathrm{lb}}^2 > E_{1,\mathrm{ub}}$, so $a_1^2 \ge J_{\tau,\mathrm{lb}}^2 > E_{1,\mathrm{ub}}$, and hence $a_1 > E_{1,\mathrm{ub}} / a_1$. Using $\mu_{\mathrm{in}} \le a$ and $a_1 \le a$ (monotone replacement chain; integer form in `Autocorrelation1cCertified.int_monotone_convex_combination_bounds`),
$$J_{\tau,\mathrm{lb}} \le a a_1 + (1 - a) \frac{E_{1,\mathrm{ub}}}{a_1} \le a a_1 + (1 - a_1) \frac{E_{1,\mathrm{ub}}}{a_1},$$
which rearranges (multiplying by $a_1 > 0$) to the convex quadratic inequality
$$q_a(a_1) := a a_1^2 - (J_{\tau,\mathrm{lb}} + E_{1,\mathrm{ub}}) a_1 + E_{1,\mathrm{ub}} \;\ge\; 0.$$
Let $B_0 := J_{\tau,\mathrm{lb}} + E_{1,\mathrm{ub}}$. Both verifiers certify that the discriminant $B_0^2 - 4 a_{\max,\mathrm{ub}} E_{1,\mathrm{ub}} > 0$ (hence $B_0^2 - 4 a E_{1,\mathrm{ub}} > 0$ for all $a \le a_{\max,\mathrm{ub}}$) and that the smaller root at $a_{\max,\mathrm{ub}}$ satisfies
$$r_-(a) = \frac{B_0 - \sqrt{B_0^2 - 4 a E_{1,\mathrm{ub}}}}{2a} = \frac{2 E_{1,\mathrm{ub}}}{B_0 + \sqrt{B_0^2 - 4 a E_{1,\mathrm{ub}}}} \;\le\; r_-(a_{\max,\mathrm{ub}}) \;<\; J_{\tau,\mathrm{lb}} \;\le\; a_1$$
(since $r_-(a)$ is strictly increasing in $a$). Because $q_a(t)$ is strictly convex with $q_a(t) < 0$ on $(r_-(a), r_+(a))$ (integer form in `Autocorrelation1cCertified.convex_quadratic_interval_negativity_int`), $q_a(a_1) \ge 0$ and $a_1 > r_-(a)$ force
$$a_1 \;\ge\; r_+(a) := \frac{B_0 + \sqrt{B_0^2 - 4 a E_{1,\mathrm{ub}}}}{2a}, \tag{2.3}$$
where $r_+(a)$ is strictly decreasing in $a$ on $(0, a_{\max,\mathrm{ub}}]$.

**Pass 2 (Pairwise variance and Chebyshev core exclusion):** For any $R \in \{r_1, S\}$, we have $2R < L_0 - 1$ and $2 x^* R < \pi$. Define $g_0(\theta) := \frac{1 - \cos\theta}{\theta^2} = \frac{1}{2}\left(\frac{\sin(\theta/2)}{\theta/2}\right)^2$ on $(0, \pi]$. Since $(u \cos u - \sin u)' = -u \sin u < 0$ on $(0, \pi/2]$, $u \mapsto \frac{\sin u}{u}$ is strictly positive and strictly decreasing on $(0, \pi/2]$, so $\theta \mapsto \theta^2 / (1 - \cos\theta) = 1/g_0(\theta)$ is strictly increasing on $(0, \pi]$. By Tonelli's theorem, $W \equiv 1$ on $[-2R, 2R]$, and (2.1),
$$\iint_{[-R, R]^2} (x - y)^2 F(x) F(y)\,dx\,dy \le \int_{-2R}^{2R} t^2 G(t)\,dt = m \int_{-2R}^{2R} t^2\,dt + \int_{-2R}^{2R} t^2 H(t)\,dt \le \frac{16}{3} m R^3 + \frac{(2R)^2}{1 - \cos(2 x^* R)} \Delta =: T_2(2R). \tag{2.4}$$
Let $F_1 := F \cdot \mathbf{1}_{[-r_1, r_1]}$ (mass $a_1 > 0$) with center of mass $\mu_1 := a_1^{-1} \int_{-r_1}^{r_1} y F_1(y)\,dy \in [-r_1, r_1]$. Expanding $\iint_{[-r_1, r_1]^2} (x - y)^2 F_1(x) F_1(y)\,dx\,dy = 2 a_1 \int_{-r_1}^{r_1} (y - \mu_1)^2 F_1(y)\,dy$ (finite-sum analogue in `Autocorrelation1cCertified.finite_com_cancellation_and_pairwise_variance_int`) and applying Markov/Chebyshev's inequality to $B_\rho := [\mu_1 - \rho, \mu_1 + \rho] \cap [-r_1, r_1]$ yields
$$a_\rho := \int_{B_\rho} F(y)\,dy = a_1 - \int_{[-r_1, r_1] \setminus B_\rho} F_1(y)\,dy \ge a_1 - \frac{1}{\rho^2} \int_{-r_1}^{r_1} (y - \mu_1)^2 F_1(y)\,dy \ge a_1 - \frac{T_2(2 r_1)}{2 a_1 \rho^2}. \tag{2.5}$$
For any $|u| > S - r_1$, every $y \in B_\rho$ and $x \in [u - r_1, u + r_1]$ satisfy $t = x - y \in [u - \mu_1 - (r_1 + \rho),\, u - \mu_1 + (r_1 + \rho)]$, an arc of length $2(r_1 + \rho)$. Using $|\mu_1| \le r_1$:
- *Case A2 ($S - r_1 < |u| \le (L_0 - 1) - 2 r_1 - \rho$):* Every $t$ in this arc satisfies $d_{A2} := S - 3 r_1 - \rho < |t| \le L_0 - 1 < L_0/2$, so $W \equiv 1$ on the arc and $a_\rho A_1(u) \le 2 m (r_1 + \rho) + \Delta / (1 - \cos(x^* d_{A2})) =: \mathrm{num}_{A2}$.
- *Case B2 ($(L_0 - 1) - 2 r_1 - \rho < |u| \le L_0/2$):* Here $W \le 2$, so $\int W \le 4(r_1 + \rho)$. On the inner side, $|t| > (L_0 - 1) - 4 r_1 - 2\rho =: d_{B2} > 0$; on the wrap-around side, $L_0 - |t| \ge L_0 - (|u| + |\mu_1| + r_1 + \rho) \ge L_0/2 - 2 r_1 - \rho$. Both verifiers explicitly certify $L_0/2 - 2 r_1 - \rho > d_{B2} > 0$ (and $L_0/2 - r_1 - \rho > d_{B2}$), whence $d(t) \ge d_{B2}$ on the entire arc and $a_\rho A_1(u) \le 4 m (r_1 + \rho) + \Delta / (1 - \cos(x^* d_{B2})) =: \mathrm{num}_{B2}$.

With $\mathrm{num}_2 := \max(\mathrm{num}_{A2}, \mathrm{num}_{B2})$, whenever $a_\rho > 0$ we obtain $A_1(u) \le M_2 := \mathrm{num}_2 / a_\rho$ for all $|u| > S - r_1$. Partitioning $[176/1000,\, 4059/10000]$ (after certifying $176/1000 < J_{\tau,\mathrm{lb}}$) into `64` uniform exact rational subintervals $[a_\ell, a_h]$, on every subinterval with $a_h \ge J_{\tau,\mathrm{lb}}$ both interval verifiers rigorously check:
1. $d_{\mathrm{hi}} := B_0^2 - 4 a_h E_{1,\mathrm{ub}} > 0$ strictly (failing explicitly if violated), yielding $a_1 \ge r_+(a_h) \ge a_{1,\mathrm{lb}}$;
2. Either $a_{1,\mathrm{lb}} > a_h$ (immediate contradiction since $a_1 \le a \le a_h$), OR $a_{\rho,\mathrm{lb}} := a_{1,\mathrm{lb}} - \frac{T_{2,\mathrm{ub}}(2 r_1)}{2 a_{1,\mathrm{lb}} \rho^2} > 0$, $M_{2,\mathrm{ub}} := \mathrm{num}_{2,\mathrm{ub}} / a_{\rho,\mathrm{lb}} \le \max(a_\ell, J_{\tau,\mathrm{lb}}) \le a$, and (by `int_monotone_convex_combination_bounds` parts (b) and (c) applied to (2.2))
   $$J_{\tau,\mathrm{lb}} \le \mu_{\mathrm{in}} a_1 + (1 - \mu_{\mathrm{in}}) M_{2,\mathrm{ub}} \le a^2 + (1 - a) M_{2,\mathrm{ub}} \le a_h^2 + (1 - a_h) M_{2,\mathrm{ub}} < J_{\tau,\mathrm{lb}},$$
   a contradiction.

Therefore every hypothetical counterexample MUST satisfy
$$a \in \left[\frac{4059}{10000},\; \frac{4489}{10000}\right]. \tag{2.6}$$

### 2.5 Step 3 — Nonlinear Rank-1 Spike-Bulk Decomposition and COM-Variance Super-Dual (`PAPER PROOF (UNREFEREED)` + `COMPUTED` + `PROVED`)

Decompose $F = F_S + F_B$ where $F_S := F \cdot \mathbf{1}_{[-S, S]}$ (mass $a$) and $F_B := F - F_S \ge 0$ (mass $1 - a$). Shift coordinates on $\mathbb{T}_{L_0}$ by the center of mass $\mu_S := a^{-1} \int_{-S}^{S} y F_S(y)\,dy \in [-S, S]$ so that the shifted spike $F_S$ is supported in $[-2S, 2S]$ with exact zero mean $\int y F_S(y)\,dy = 0$ and exact second moment (by (2.4))
$$\int y^2 F_S(y)\,dy = \frac{1}{2 a} \iint (y_1 - y_2)^2 F_S(y_1) F_S(y_2)\,dy_1\,dy_2 \;\le\; \frac{T_2(2S)}{2 a}. \tag{2.7}$$
This translation preserves $G = F \star_{\mathbb{T}} F$, $H$, $I_\phi$, and $|\hat{F}(1)| \le \sqrt{\Delta}$.

In `data/cert_1c_upper_nonlinear.json`, the interval $[4059/10000, 4489/10000]$ is covered contiguously without gaps by `7` rational leaf intervals $[a_{\mathrm{lo}}, a_{\mathrm{hi}}]$ (verified in `Autocorrelation1cCertified.c1c_frozen_cover_and_pd_cert` and `contiguous_interval_cover_soundness`). Each leaf specifies exact rational modes $w_0, \dots, w_{24} > 0$ with $w_0 + 2 \sum_{n=1}^{24} w_n = 1$, exact rational dual modes $q_0, \dots, q_{24}$, and exact rational scalars $u_0 \in \mathbb{Q}$, $u_1 \in \mathbb{Q}_{\ge 0}$. Define the even $L_0$-periodic finite trigonometric polynomials
$$\phi(t) := w_0 + 2 \sum_{n=1}^{24} w_n \cos(n x^* t), \qquad h(t) := q_0 + 2 \sum_{n=1}^{24} q_n \cos(n x^* t).$$

**Upper bound on $I_\phi := \int_{\mathbb{T}_{L_0}} G(t)\,\phi(t)\,dt$:** Since $w_n > 0$ and $w_0 + 2 \sum_{n=1}^{24} w_n = 1$, we have $|\phi(t)| \le 1$ everywhere on $\mathbb{T}_{L_0}$. Using $G = m W + H$, $H \ge 0$, $\int H = 1 - 2m$, and $L_0$-periodicity of $\phi$,
$$I_\phi = m \int_{-1}^{1} \phi(t)\,dt + \int_{\mathbb{T}_{L_0}} H(t)\,\phi(t)\,dt \;\le\; m W_{\mathrm{int}} + (1 - 2m), \qquad W_{\mathrm{int}} := 2 w_0 + 4 \sum_{n=1}^{24} w_n \frac{\sin(n x^*)}{n x^*}. \tag{2.8}$$

**Lower bound on $I_\phi$ via $F = F_S + F_B$:** Expanding $G = (F_S + F_B) \star_{\mathbb{T}} (F_S + F_B)$ (algebraic template in `int_square_decomp_and_double_sum`) gives $I_\phi = I_{SS} + I_{BB} + 2 I_{SB}$, bounded individually as follows:

1. **Spike-spike term $I_{SS}$:** Let $\kappa := \sum_{n=1}^{24} w_n (n x^*)^2 > 0$. Because $1 - \cos u \le u^2 / 2$ for all $u \in \mathbb{R}$ and $w_n > 0$, we have $1 - \phi(t) = 2 \sum_{n=1}^{24} w_n (1 - \cos(n x^* t)) \le \kappa t^2$. Hence by (2.4),
   $$I_{SS} = a^2 - \iint F_S(x) F_S(y)\bigl(1 - \phi(x - y)\bigr)\,dx\,dy \;\ge\; a^2 - \kappa T_2(2S) \;\ge\; a_{\mathrm{lo}}^2 - \kappa T_2(2S).$$

2. **Bulk-bulk term $I_{BB}$ (Finite-polynomial Fubini + Cauchy-Schwarz duality):** Because $\phi$ is a finite bounded trigonometric polynomial and $F_B \in L^1(\mathbb{T}_{L_0})$, Fubini's theorem (with zero $L^2$ assumption) gives the exact identity
   $$I_{BB} = \iint_{\mathbb{T}_{L_0}^2} F_B(x) F_B(y) \phi(x - y)\,dx\,dy = w_0 \hat{F}_B(0)^2 + 2 \sum_{n=1}^{24} w_n |\hat{F}_B(n)|^2.$$
   For each $n \in \{0, \dots, 24\}$, completing the square $w_n (\operatorname{Re}\hat{F}_B(n) - q_n / w_n)^2 \ge 0$ (integer form in `scaled_quadratic_duality_int`) gives $w_n |\hat{F}_B(n)|^2 \ge w_n (\operatorname{Re}\hat{F}_B(n))^2 \ge 2 q_n \operatorname{Re}\hat{F}_B(n) - q_n^2 / w_n$. Summing over $n = 0, \dots, 24$ yields
   $$I_{BB} \;\ge\; 2 \int_{\mathbb{T}_{L_0}} F_B(x) h(x)\,dx - N_2, \qquad N_2 := \frac{q_0^2}{w_0} + 2 \sum_{n=1}^{24} \frac{q_n^2}{w_n} \in \mathbb{Q}_{>0}.$$

3. **Spike-bulk term $2 I_{SB}$ (COM Lagrange Taylor cancellation):** Set $M_2 := 2\kappa = 2 \sum_{n=1}^{24} w_n (n x^*)^2 \ge \sup_\xi |\phi''(\xi)|$. By Taylor's theorem with Lagrange remainder, $\phi(x - y) \ge \phi(x) - \phi'(x) y - \frac{1}{2} M_2 y^2$ for all $x, y$. Integrating against $2 F_S(y) F_B(x) \ge 0$ kills the linear term because $\int y F_S(y)\,dy = 0$, and (2.7) gives
   $$2 I_{SB} = 2 \iint F_S(y) F_B(x) \phi(x - y)\,dx\,dy \;\ge\; 2 \int_{\mathbb{T}_{L_0}} F_B(x)\,a \phi(x)\,dx - (1 - a) \frac{M_2 T_2(2S)}{2 a}.$$

**Global trigonometric inequality and bulk-cosine lower bound:** On each leaf $[a_{\mathrm{lo}}, a_{\mathrm{hi}}]$, both the 160-bit pure-stdlib verifier (via 2nd-order convex Taylor adaptive subdivision) and 256-bit FLINT/Arb certify for all $\theta \in [0, \pi]$ at both endpoints $a \in \{a_{\mathrm{lo}}, a_{\mathrm{hi}}\}$ that
$$P_a(\theta) := \bigl(a w_0 + q_0 - u_0\bigr) + \bigl(2(a w_1 + q_1) + u_1\bigr)\cos\theta + 2 \sum_{n=2}^{24} (a w_n + q_n) \cos(n \theta) \;>\; 0.$$
Because $P_a(\theta)$ is affine in $a$ for each fixed $\theta$, endpoint positivity implies $P_a(\theta) > 0$ for **all** $a \in [a_{\mathrm{lo}}, a_{\mathrm{hi}}]$ (`affine_endpoint_nonnegativity_int`), and by evenness and $2\pi$-periodicity, $a \phi(x) + h(x) \ge u_0 - u_1 \cos(x^* x)$ for all $x \in \mathbb{T}_{L_0}$.

Integrating against $2 F_B(x) \ge 0$ yields $2 \int F_B(x)(a \phi(x) + h(x))\,dx \ge 2 u_0 (1 - a) + 2 u_1 (-\operatorname{Re}\hat{F}_B(1))$. Using $\hat{F} = \hat{F}_S + \hat{F}_B$, $|\operatorname{Re}\hat{F}(1)| \le |\hat{F}(1)| \le \sqrt{\Delta}$, $1 - \cos(x^* y) \le \frac{1}{2}(x^* y)^2$, and (2.7),
$$-\operatorname{Re}\hat{F}_B(1) = \operatorname{Re}\hat{F}_S(1) - \operatorname{Re}\hat{F}(1) = \int \cos(x^* y) F_S(y)\,dy - \operatorname{Re}\hat{F}(1) \ge a - \frac{(x^*)^2 T_2(2S)}{4 a} - \sqrt{\Delta}.$$
Since $a \mapsto a - C/a$ is strictly increasing and $a \mapsto (1 - a)/(2a)$ is strictly decreasing on $[a_{\mathrm{lo}}, a_{\mathrm{hi}}]$, and $u_1 \ge 0$, setting $a_{\mathrm{end}} := a_{\mathrm{hi}}$ if $u_0 \ge 0$ and $a_{\mathrm{end}} := a_{\mathrm{lo}}$ if $u_0 < 0$ yields a uniform lower bound $I_\phi \ge \mathrm{LHS}_{\mathrm{lb}}$ across all $a \in [a_{\mathrm{lo}}, a_{\mathrm{hi}}]$:
$$\mathrm{LHS}_{\mathrm{lb}} := \bigl(a_{\mathrm{lo}}^2 - \kappa T_2(2S)\bigr) + 2 u_0 (1 - a_{\mathrm{end}}) + 2 u_1 \left(a_{\mathrm{lo}} - \frac{(x^*)^2 T_2(2S)}{4 a_{\mathrm{lo}}} - \sqrt{\Delta}\right) - N_2 - (1 - a_{\mathrm{lo}}) \frac{M_2 T_2(2S)}{2 a_{\mathrm{lo}}}.$$
On all `7` leaves, both the 160-bit pure-stdlib verifier and 256-bit FLINT/Arb certify $\mathrm{LHS}_{\mathrm{lb}} - \bigl(m W_{\mathrm{int}} + (1 - 2m)\bigr) > 0$, contradicting (2.8) for every $a \in [4059/10000, 4489/10000]$ and completing the proof of Theorem 2.1. $\blacksquare$

---

## 3. Certified Leaf Summary and Outward-Rounded Verification Table

Frozen certificate: `data/cert_1c_upper_nonlinear.json` (`11,887` bytes, LF-normalized, SHA-256 `5eac508a10bbfb7468df671e0f226e81c47dd15a3961e2b7a0f7af4340ed02d1`). Outward-rounded receipt: `data/arb_certification_receipt.json` (checked strictly field-by-field by both Stage 1 pure-stdlib 160-bit interval arithmetic and Stage 5 256-bit FLINT/Arb).

| Leaf | Exact Rational Interval $[a_{\mathrm{lo}}, a_{\mathrm{hi}}]$ | $u_1$ | Outward Gap Lower Bound (`gap_lb_outward`, both 160-bit Stdlib & 256-bit Arb) | 160-Bit Stdlib Trig Slack LB | 256-Bit Arb Trig Slack LB | Verdict |
|---:|---|---|---:|---:|---:|---|
| `0` | `[4059/10000, 254/625]` (`[0.4059, 0.4064]`) | `9/20` | **`+0.002839422618406`** | `+1.640e-05` | `+3.862e-08` | **PASS** |
| `1` | `[254/625, 4071/10000]` (`[0.4064, 0.4071]`) | `9/20` | **`+0.005205682691477`** | `+1.046e-07` | `+1.057e-08` | **PASS** |
| `2` | `[4071/10000, 1021/2500]` (`[0.4071, 0.4084]`) | `9/20` | **`+0.005597647465946`** | `+1.070e-05` | `+2.301e-08` | **PASS** |
| `3` | `[1021/2500, 4109/10000]` (`[0.4084, 0.4109]`) | `19/40` | **`+0.004905548031628`** | `+1.954e-05` | `+6.724e-08` | **PASS** |
| `4` | `[4109/10000, 4159/10000]` (`[0.4109, 0.4159]`) | `1/2` | **`+0.012934632954874`** | `+1.626e-06` | `+5.917e-08` | **PASS** |
| `5` | `[4159/10000, 4259/10000]` (`[0.4159, 0.4259]`) | `29/40` | **`+0.028094159046708`** | `+1.955e-05` | `+4.477e-08` | **PASS** |
| `6` | `[4259/10000, 4489/10000]` (`[0.4259, 0.4489]`) | `17/20` | **`+0.062791598265669`** | `+3.113e-06` | `+2.501e-08` | **PASS** |

*Note on outward rounding:* `data/cert_1c_upper_nonlinear.json` preserves the original frozen rational leaf vectors alongside its generator summary strings (`arb_gap_lower`, `arb_trig_slack_lower`). All strict outward-rounded lower and upper decimal enclosures (using exact `ROUND_FLOOR` for lower bounds and `ROUND_CEILING` for upper bounds) live in `data/arb_certification_receipt.json` and are re-verified dynamically in both Stage 1 (160-bit pure stdlib) and Stage 5 (256-bit FLINT/Arb).

---

## 4. Literature Comparison and Exploratory $C_{1c}$ Lower-Bound KKT Audit

### 4.1 Known Bounds for $C_{1c}$ (`CITED` vs. This Work)

| Bound Type | Reference | Value | Notes | Evidence |
|---|---|---|---|---|
| Upper | Trivial | `1/2 = 0.5` | Even autocorrelation with integral $1$ | `CITED` |
| Upper | Barnard & Steinerberger [1]; Madrid & Ramos [2] | $D_0 = \frac{1}{2(1+\theta_0)} = 0.4107674881894053\dots$ | Linear dual optimum; sharp for linear Bochner duals [2, Thm. 4.1] | `CITED` |
| **Upper (This Work)** | **`data/cert_1c_upper_nonlinear.json`** | **`1,643,069 / 4,000,000 = 0.41076725`** | **Strictly below $D_0$ by $\ge 2.381894 \times 10^{-7}$ via nonlinear rank-1 spike-bulk dual** | **`PROVED` (Lean core) + `COMPUTED` (160-bit stdlib & 256-bit Arb) + `CONDITIONAL`** |
| Linear-mixture floor | `SeanSagait` [12] (replayed by Canli [10]) | `0.4106833868...` | No single linear test-measure inequality $\min_{[0,1]} f \star f \le \int (f \star f)\,d\nu$ can go below this | `CITED` |
| Lower | `SeanSagait` [11] (replayed by Canli [10]) | `0.4103781957225154...` | Piecewise degree-20 polynomial + spike of width $2^{-120}$ | `CITED` |
| Lower | Canli [10] | `0.4103780000*` | $K = 2^{20}$ step function (spike-and-profile) | `CITED` |
| Lower | Julner [9] (`[Esc2026]`) | `0.4103735*` | $K = 98{,}304$ step function | `CITED` |
| Lower | Julsgaard [8] (`[J2026]`) | `0.4103538918*` | $K = 98{,}304$ step function | `CITED` |
| Lower | Koshta [7] (`[Kos2026]`) | `0.4103333` | $K = 24{,}576$ step function (replayed [6, 10]) | `CITED` |
| Lower | `rozetyp` [6] (`[R2026]`, replayed by Toledo [13]) | `0.4103287` | $K = 6{,}144$ step function | `CITED` |
| Lower | Barnard & Steinerberger [1] | `0.37` | Explicit example | `CITED` |

### 4.2 Exploratory $C_{1c}$ Lower-Bound KKT Audit (`COMPUTED / OPEN`)

As a separate diagnostic (not required for Theorem 2.1 and not certified in interval arithmetic), we evaluated the discretized linear-order KKT dual integral equation
$$a\,\mu(x) + \int_{t_1}^{1} \bigl(h_{\mathrm{norm}}(x+t) + h_{\mathrm{norm}}(x-t)\bigr)\,\mu(t)\,dt = 2 T_{\mathrm{norm}} \qquad (x \in [t_1, 1])$$
around the `[Sag2026]` piecewise-polynomial maximizer [11] ($a = (1 + M)^{-1} \approx 0.4014$, $t_1 \approx 0.160197$, $T_{\mathrm{norm}} \approx 0.4103781957225154$) on uniform grids of sizes $N = 1000$ and $N = 2500$:
- At $N = 2500$, the computed dual weights satisfy $\sum w_j = 0.9999316060$ and $\Phi(0) = 0.8207561317$ versus $2 T_{\mathrm{norm}} = 0.8207563914$ (difference $-2.60 \times 10^{-7}$).
- Across all tested exterior regions ($x \in (-2, 0)$, $x \in [0.001, t_1)$, and $x \in (1, 2.5)$), $\Phi(x) < 2 T_{\mathrm{norm}}$ strictly (excess $-5.15 \times 10^{-3}$ at $x = -0.005$, $-1.21 \times 10^{-5}$ at $x = +0.001$, $-8.56 \times 10^{-3}$ at $x = +0.05$, $-7.37 \times 10^{-2}$ at $x = +0.15$, and $-3.55 \times 10^{-2}$ on $(1, 2.5)$); a small $+1.67 \times 10^{-4}$ midpoint artifact at $x = +0.0005 \approx 1.5\,\Delta t$ shrinks under grid refinement and reflects the jump discontinuity of $h$ at $t_1$ and $1$.
- Unconstrained soft-min L-BFGS-B runs at $K = 2048$ on extended supports $[0, 1 + \eta]$ returned to the one-spike `[Sag2026]` basin without surpassing `0.4103781957225155`.

These `COMPUTED` observations are consistent with `[Sag2026]` sitting in a clean local optimum; proving global optimality or finding a strictly better multi-spike construction remains strictly `OPEN`.

---

## 5. Pre-Registered Prediction Accounting and Standalone Verification Architecture

### 5.1 Pre-Registered Predictions (`C_1c` Scope)

Prior to running optimization or dual certificate construction, falsifiable predictions were SHA-256 sealed (`a4c5cf2373b0df8539d4880c8399018646ade9d044af0ff35439317dadb10f4b`). For the $C_{1c}$ scope of this deposit:
- **P1a (Nonlinear spike-bulk dual certifies $C_{1c} < D_0$ with $\delta_U = D_0 - U > 10^{-8}$):** **HIT** ($\delta_U \ge 2.381894 \times 10^{-7}$, exceeding the $10^{-8}$ threshold by $23.8\times$).
- **P1b (Single-session sharpening pushes $\delta_U \ge 10^{-5}$):** **MISS** ($\delta_U = 2.382 \times 10^{-7}$; reaching $\ge 10^{-5}$ remains `OPEN` and likely needs multi-radius concentration or coupled bulk-bulk constraints).
- **P2 ($C_{1c}$ lower-bound KKT audit — predicted P2b local optimality slightly more likely than P2a violation):** **HIT (P2b)** (`COMPUTED` $N = 2500$ KKT audit and $K = 2048$ extended-support search returned to the `[Sag2026]` basin; global optimality remains `OPEN`).

### 5.2 Standalone Lean `4.34.1` Module (`PROVED`) and Offline Verifier (`COMPUTED`)

`lean/Autocorrelation1cCertified.lean` imports zero Mathlib modules, compiles cleanly under `lean -DwarningAsError=true`, and passes `lean/CheckReplay.lean` at `trustLevel = 0` (`262` constants, `9` pinned target theorems, `108` pinned local helper definitions, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `0` custom axioms).

| Target Theorem (`Autocorrelation1cCertified.*`) | Exact Kernel Axioms | Literal Formal Statement |
|---|---|---|
| `bs2020_int_deficit_iff` | `[Quot.sound, propext]` | `(2*p*(b+a) < q*b <-> 0 < q*b - 2*p*(b+a)) /\ ((q*b - 2*p*(b+a)) + 2*p*(b+a) = q*b)` |
| `scaled_quadratic_duality_int` | `[Quot.sound, propext]` | `w * (2 * u * g) - g * g <= w * (w * (u * u))` for all `w u g : Int` |
| `int_square_decomp_and_double_sum` | `[Quot.sound, propext]` | `(a+b)^2 = a^2 + 2ab + b^2`, `sumDoubleProd fs fs = (sumInt fs)^2`, and `0 <= a -> 0 <= b -> 0 <= 2ab` |
| `int_monotone_convex_combination_bounds` | `[Quot.sound, propext]` | Three integer monotone replacement inequalities used in Pass 1 and Pass 2 |
| `convex_quadratic_interval_negativity_int` | `[Quot.sound, propext]` | For `0 < a`, `J <= x <= xlb`, `q(J) < 0` and `q(xlb) < 0` imply `q(x) < 0` |
| `finite_com_cancellation_and_pairwise_variance_int` | `[Quot.sound, propext]` | `sumComLin A M xs = 0` and `2 * sumComVar A M xs = A * sumPairwiseSq xs xs` |
| `affine_endpoint_nonnegativity_int` | `[Quot.sound, propext]` | `alo <= a <= ahi`, `0 <= alo*p + h`, `0 <= ahi*p + h` imply `0 <= a*p + h` |
| `contiguous_interval_cover_soundness` | `[Quot.sound, propext]` | `coversRange lo hi ivs = true` and per-leaf `P` imply `P x` for all `lo <= x <= hi` |
| `c1c_frozen_cover_and_pd_cert` | `[]` | Exact `decide` check of 7-leaf cover of `[4059, 4489]`, `175` positive PD modes summing to `10^10`, `175` dual modes, concentration geometry, and `[Sag2026]_ub < 1643069/4000000 < D_0_lb` with margin `> 238/10^9` |

`lean/Autocorrelation1cCertified_planted_fail.lean` contains `7` planted false propositions (leaf-cover gap, perturbed PD normalization, zero PD mode, false bound above $D_0$, violated concentration geometry, short cover endpoint, and overclaimed margin $> 239/10^9$), each individually refuted by `Tactic \`decide\` proved that the proposition ... is false`.

`scripts/verify_bundle.py` contains `0` Python AST `assert` statements, runs cleanly under `python -B -O -I`, writes `0` bytes inside the unpacked bundle directory, supports zero-install pure-Python stdlib verification (`--exact-stdlib --skip-lean`) certifying 100% of the certificate in 160-bit integer-dyadic interval arithmetic alongside `10/10` isolated planted Python controls, and in default mode adds independent 256-bit FLINT/Arb certification (`+2` Arb planted controls, `12/12` total) plus full Lean `4.34.1` `B3+/B4+` replay.

---

## 6. References

- [1] `[BS2020]` Barnard, R. C.; Steinerberger, S. *Three convolution inequalities on the real line with connections to additive combinatorics.* J. Number Theory 207 (2020), 42-55. `arXiv:1903.08731`.
- [2] `[MR2020]` Madrid, J.; Ramos, J. P. G. *On optimal autocorrelation inequalities on the real line.* `arXiv:2003.06962` (2020).
- [3] `[K2021]` Kravitz, N. *Generalized difference sets and autocorrelation integrals.* `arXiv:2004.06611` (2021).
- [4] `[dDPM2021]` de Dios Pont, J.; Madrid, J. *On classical inequalities for autocorrelations and autoconvolutions.* `arXiv:2106.13873` (2021).
- [5] `[GGSWT2025]` Georgiev, B.; Gómez-Serrano, J.; Tao, T.; Wagner, A. Z. *Mathematical exploration and discovery at scale.* `arXiv:2511.02864` (2025).
- [6] `[R2026]` `rozetyp` (GitHub). *A lower bound for the Barnard-Steinerberger autocorrelation constant* (`K = 6144`, commit `19f3971`, 2026) and independent replay `[R2026b]` (commit `13e0ebc`, 2026).
- [7] `[Kos2026]` Koshta, D. *An improved step-function lower bound for the Barnard-Steinerberger autocorrelation constant* (`K = 24576`, commit `a4ee94ef29ff`, 2026).
- [8] `[J2026]` Julsgaard, K. *Step-function certificate for the Barnard-Steinerberger autocorrelation constant* (`K = 98304`, commit `91e47b1aa030`, 2026).
- [9] `[Esc2026]` Julner, M. H. *An improved step-function lower bound for the Barnard-Steinerberger autocorrelation constant* (`K = 98304`, commit `c0bcdfb`, 2026).
- [10] `[Can2026]` Canli, A. *Step-function certificate for the Barnard-Steinerberger autocorrelation constant* (`K = 1048576`, commit `101c945bed62`, 2026), and independent exact replays `[C2026]` (`ea6f8f5`, 2026) and `[C2026b]` (`0964849`, 2026).
- [11] `[Sag2026]` `SeanSagait` (GitHub). *Lower-bound certificates for the Barnard-Steinerberger autocorrelation constant* (`pwcert_p20_dps40_S120.json`, commit `308005a40a6d`, 2026).
- [12] `[Sag2026b]` `SeanSagait` (GitHub). *A limit for test-measure upper bounds on the Barnard-Steinerberger autocorrelation constant* (`mix_K4096_P2.json`, commit `0b6cbddd0566`, 2026).
- [13] `[T2026]` Toledo, C. *Independent replay of the step-function certificate for $C_{1c}$ (`[R2026]`)* (commit `d9a3942`, 2026).
