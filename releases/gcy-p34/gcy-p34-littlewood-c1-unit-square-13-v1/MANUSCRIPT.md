# Certified Exact Bounds Across Three Extremal Analysis Problems: Flat Littlewood Polynomials (`N = 71`), Autocorrelation Constant `C1`, and Heilbronn's Unit Square Problem (`n = 13`)

- **Deposit ID (`GCY-1`):** `gcy-p34-littlewood-c1-unit-square-13-v1`
- **Author:** Sonny
- **Release Date (UTC):** `2026-11-26`
- **Verification Standard:** Standalone Zero-Mathlib Lean 4.34.1 (`Kernel.Environment.replay`, `trustLevel = 0`, `0` sorry, `0` warnings, `0` custom axioms, `0 Classical.choice`, `0` floating-point arithmetic, `3/3` paired planted Lean negative controls refuted) plus independent arbitrary-precision Python 3 standard-library verification (`7/7` planted certificate negative controls rejected).

---

## Abstract

We present a self-contained, zero-float verification bundle certifying explicit rational bounds for three classical extremal problems in harmonic analysis, additive combinatorics, and discrete geometry:

1. **Theorem 1 — Flat Littlewood Polynomials (`N = 71`, degree `70`; `PROVED` algebraically in Lean 4.34.1 over every linearly ordered commutative ring, with real instantiation on paper):** We exhibit an explicit degree-70 binary polynomial $g_{71}(z) = \sum_{k=0}^{70} c_k z^k$ with $c_k \in \{-1, +1\}$ and an exact integer Fejér–Riesz spectral factor $H_{71}(z)$ at integer scale $D = 10^7$. Inside standalone zero-Mathlib Lean 4.34.1 (`lean/FlatLittlewoodFejerRiesz.lean`), we prove over every linearly ordered commutative ring $R$ (`OrdCommRing R`) and every pair $(c, s) \in R^2$ satisfying $c^2 + s^2 = 1$ that
   $$D^2 \bigl((\mathrm{Re}\, g_{71}(c, s))^2 + (\mathrm{Im}\, g_{71}(c, s))^2\bigr) \le K_{71} = 11728234114364398,$$
   together with the exact integer inequality $K_{71} / (71 D^2) < (1285249 / 10^6)^2$. Instantiating $R = \mathbb{R}$ with $(c, s) = (\cos\theta, \sin\theta)$ on paper (§3.2) yields, with zero floating-point arithmetic and zero grid discretization error,
   $$C^+(g_{71}) = \frac{\sup_{|z|=1} |g_{71}(z)|}{\sqrt{71}} \le \sqrt{\frac{11728234114364398}{71 \cdot 10^{14}}} = 1.2852485984313\ldots < \mathbf{1.285249}.$$
   For context on the nearby but **distinct** 70-coefficient (degree-69) problem normalized by $1/\sqrt{71}$, Georgiev, Gómez-Serrano, Tao, and Wagner (2025, `arXiv:2511.02864`, Problem 6.28, `CITED`) report `1.340925` and the `EinsteinArena` public leaderboard (2026, `CITED`) lists `1.280727`. Because `g71` has 71 coefficients (degree 70) rather than 70 coefficients (degree 69), those figures correspond to a different problem instance and are not directly comparable as an improvement. Determining the exact minimum of $C^+(g)$ over all length-71 Littlewood polynomials remains `OPEN`.

2. **Theorem 2 — Autocorrelation Inequality $C_1$ (`n = 2,880` discrete rational core `PROVED` in Lean 4.34.1 + continuum step-function reduction `PROVED` on paper in §4.1; `n = 77,760` `COMPUTED` in exact Python):** Using exact Kronecker base-$2^{64}$ polynomial reflection on $n = 2{,}880$ uniform bins ($S = 100{,}000{,}005$, $X = 622{,}431$, $M = 2{,}612{,}706{,}956{,}354$), Lean 4.34.1 (`lean/AutocorrelationC1Certified.lean`) certifies the discrete core $\forall k,\; (A * A)_k \le M$, the exact rational ratio inequality $2 n M / S^2 < 1504920 / 10^6$, and a discrete weighted-average arithmetic corollary (`c1_witness_continuous_certified_ub`). Combining this Lean-certified discrete core with the pen-and-paper step-function continuum reduction in §4.1 (`Proposition`, proving $C_1 \le 2 n M / S^2$) establishes
   $$C_1 \le \frac{2 \cdot 2880 \cdot 2612706956354}{100000005^2} = \frac{15049192068599040}{10000001000000025} = 1.50491905636799\ldots < \mathbf{1.504920} < \mathbf{1.5050}.$$
   This improves on Matolcsi and Vinuesa (2010, `1.5098`, `CITED`) and on Novikov et al. (2025, `arXiv:2506.13131`, `1.50529396844... < 1.5053`, `CITED`, by `0.000380`). At higher resolution (`n = 77,760`, $S = 99{,}999{,}999{,}970$, $M = 96{,}756{,}933{,}209{,}445{,}904$), exact integer Kronecker squaring in pure Python yields
   $$C_1 \le \frac{15047638252733026990080}{9999999994000000000900} = 1.50476382617616\ldots < \mathbf{1.504763826177} < \mathbf{1.504764} \qquad (\texttt{COMPUTED}).$$
   Tighter upper bounds have been published since Novikov et al. (2025): Georgiev et al. (2025, `arXiv:2511.02864`, `1.5032`, `CITED`), Wang et al. / ThetaEvolve (2025, `arXiv:2511.23473`, `1.50314`, `CITED`), Yuksekgonul et al. (2026, `arXiv:2601.16175`, `< 1.5029`, `CITED`), and the `EinsteinArena` public leaderboard (2026, `1.502745`, `CITED`). Closing the remaining gaps (`+0.001719` to `1.5032`, `+0.001779` to `1.50314`, and `+0.002174` to `1.502745` from our Lean witness; `+0.001564`, `+0.001624`, and `+0.002019` from our `n = 77,760` Python witness) remains `OPEN`.

3. **Theorem 3 — Heilbronn's Problem in the Unit Square (`n = 13`; `PROVED` in Lean 4.34.1 on the exact integer lattice, with $1 / (2 S^2)$ scaling on paper):** On the exact integer lattice $[0, 10^{12}]^2$, Lean 4.34.1 (`lean/HeilbronnSquare13Certified.lean`) certifies 13 explicit points whose $\binom{13}{3} = 286$ doubled triangle areas all satisfy $|(x_j - x_i)(y_k - y_i) - (y_j - y_i)(x_k - x_i)| \ge 54039833337531255185330$. Scaling by $10^{-12}$ places all 13 points in $[0, 1]^2$ and yields
   $$H_{\square}(13) \ge \frac{54039833337531255185330}{2 \cdot 10^{24}} = \frac{5403983333753125518533}{2 \cdot 10^{23}} = 0.027019916668765627592665 > \mathbf{0.027019916668}.$$
   This formally certifies a 13-point configuration agreeing to within `3.46e-13` (exact difference `3.4547...e-13`) of the best-known refined Karpov–Friedman–Stead value `0.02701991666911110` (`CITED`), while exceeding the superseded August 2011 coordinate bound `0.02701927224` of P. Karpov (`CITED`) as historical context. Surpassing `0.02701991666911110` remains `OPEN`.

---

## 1. Standing on the Shoulders of Giants (Verified Literature, `CITED`)

This deposit builds directly on published mathematical work across all three problems:

- **Flat Littlewood Polynomials:** J. E. Littlewood (1966) posed the flatness question for $\pm 1$ polynomials on the unit circle; J.-P. Kahane (1980) established ultraflat unimodular polynomials; P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba (2020, `arXiv:1907.09464`) proved that flat Littlewood polynomials exist for all degrees $n \ge 2$. Our exact zero-float algebraic certification uses the trigonometric spectral factorization theorem of L. Fejér (1916) and F. Riesz (1916). For the nearby 70-coefficient (degree-69) benchmark normalized by $1/\sqrt{71}$, B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025, `arXiv:2511.02864`, Problem 6.28) report `1.340925` and the `EinsteinArena` public leaderboard (2026) lists `1.280727`.
- **Autocorrelation Inequality $C_1$:** Studied via Fourier-analytic and step-function bounds by M. Matolcsi and C. Vinuesa (2010, `arXiv:0907.1379`, upper bound `1.5098`, explicit construction $\approx 1.50973$), A. Cloninger and S. Steinerberger (2017, `arXiv:1403.7988`), and R. C. Barnard and S. Steinerberger (2020, `arXiv:1903.08731`). Subsequent step-function upper bounds include A. Novikov et al. (2025, `arXiv:2506.13131`, `1.50529396844... < 1.5053`), B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025, `arXiv:2511.02864`, `1.5032`), Y. Wang et al. / ThetaEvolve (2025, `arXiv:2511.23473`, `1.50314`), M. Yuksekgonul et al. (2026, `arXiv:2601.16175`, `< 1.5029`), and the `EinsteinArena` public leaderboard (2026, `1.502745`).
- **Heilbronn's Problem in the Unit Square:** Formulated by H. Heilbronn and reported with the earliest asymptotic upper bound by K. F. Roth (1951). Explicit small-$n$ computational constructions include F. Comellas and J. L. A. Yebra (2002, covering $7 \le n \le 12$), P. Karpov (August 2011, `n = 13` construction $\ge 0.02701927224$, cataloged in E. Friedman's Packing Center, T. Stead's Heilbronn square tables, and `leapsinbounds.org`, with the refined 17-digit value `0.02701991666911110` listed in *Wolfram MathWorld* and Stead's tables), and N. Sudermann-Merx (2026, `arXiv:2603.11107`, exact MINLP optimality certification for $n \le 9$).

---

## 2. Benchmark Summary & Evidence Ledger

Every inequality below uses outward rounding (upper bounds rounded strictly upward; lower bounds rounded strictly downward).

| Problem | Evidence Label & Exact Scope | Certified Exact Bound | Literature Context (`CITED`) | Open Status |
|---|---|---|---|---|
| **Flat Littlewood (`N = 71`, deg `70`)** | `PROVED` (Lean 4.34.1 over all `OrdCommRing R`, Fejér–Riesz SOS; `R = ℝ` instantiation on paper in §3.2) | `C+(g71) <= sqrt(11728234114364398 / (71 * 10^14)) = 1.2852485984313... < 1.285249` | Distinct 70-coeff (deg-69) problem over $\sqrt{71}$: Georgiev et al. 2025 (`1.340925`), `EinsteinArena` (`1.280727`) — **not comparable as an improvement** | Exact minimum of $C^+(g)$ at length `N = 71` remains `OPEN` |
| **Autocorrelation `C1` (`n = 2,880`)** | `PROVED` (discrete rational core in Lean 4.34.1 via Kronecker $2^{64}$: `∀ k, (A*A)_k ≤ M` & `2nM/S² < 1.504920`; continuum step-function reduction `C1 ≤ 2nM/S²` on paper in §4.1) | `C1 <= 15049192068599040 / 10000001000000025 = 1.50491905636799... < 1.504920 < 1.5050` | Below Matolcsi–Vinuesa 2010 (`1.5098`) and Novikov et al. 2025 (`1.5053`, `-0.000380`). Tighter published bounds: Georgiev et al. 2025 (`1.5032`), ThetaEvolve 2025 (`1.50314`), Yuksekgonul et al. 2026 (`< 1.5029`), `EinsteinArena` (`1.502745`) | Gaps `+0.001719` (`1.5032`), `+0.001779` (`1.50314`), `+0.002174` (`1.502745`) remain `OPEN` |
| **Autocorrelation `C1` (`n = 77,760`)** | `COMPUTED` (Zero-float pure-Python exact integer Kronecker; continuum step-function reduction on paper in §4.1) | `C1 <= 15047638252733026990080 / 9999999994000000000900 = 1.50476382617616... < 1.504763826177 < 1.504764` | Below Matolcsi–Vinuesa 2010 (`1.5098`) and Novikov et al. 2025 (`1.5053`, `-0.000536`). Tighter published bounds: `1.5032`, `1.50314`, `< 1.5029`, `1.502745` | Exact integer witness only (not Lean-compiled); gaps `+0.001564` (`1.5032`), `+0.001624` (`1.50314`), `+0.002019` (`1.502745`) remain `OPEN` |
| **Heilbronn Unit Square (`n = 13`)** | `PROVED` (Lean 4.34.1 certifies all 13 points in `[0, 10^12]^2` and all 286 doubled areas `>= T13`; $1 / (2 S^2)$ scaling on paper in §5.1) | `H_sq(13) >= 5403983333753125518533 / (2 * 10^23) = 0.027019916668765627592665 > 0.027019916668` | Best-known Karpov–Friedman–Stead value: `0.02701991666911110` (within `3.46e-13`); historical Aug 2011 initial coordinate bound: `0.02701927224` | Surpassing `0.02701991666911110` remains `OPEN` |

---

## 3. Theorem 1: Algebraic Fejér–Riesz SOS Certification of Flat Littlewood (`N = 71`, Degree `70`)

### 3.1 Problem Definition & Normalization
A **Littlewood polynomial** of length $N$ (degree $d = N - 1$) is a polynomial
$$g(z) = \sum_{k=0}^{N-1} c_k z^k, \qquad c_k \in \{-1, +1\}.$$
By Parseval's identity on the unit circle $\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$,
$$\frac{1}{2\pi} \int_0^{2\pi} |g(e^{i\theta})|^2 \, d\theta = \sum_{k=0}^{N-1} c_k^2 = N,$$
so the $L^2(\mathbb{T})$ norm is $\sqrt{N}$. The upper flatness ratio is
$$C^+(g) = \frac{\sup_{|z|=1} |g(z)|}{\sqrt{N}}.$$
For $N = 71$ (degree $70$), $1/\sqrt{N} = 1/\sqrt{71}$. By contrast, Georgiev et al. (2025, `arXiv:2511.02864`, Problem 6.28, `1.340925`) and `EinsteinArena` (2026, `1.280727`) fix **70 coefficients (degree 69)** and divide by $\sqrt{71}$. Because the two formulations have different polynomial lengths (`71` vs. `70` coefficients), they are distinct problem instances; `1.340925` and `1.280727` are cited here strictly as nearby literature context and not as a direct improvement claim.

### 3.2 Elimination of Grid Error via Unit-Circle Algebraic Identity (`PROVED`)
Direct numerical evaluation of $\sup_{\theta \in [0, 2\pi]} |g(e^{i\theta})|$ samples a finite angle grid and depends on floating-point trigonometry. To eliminate grid error and floating-point arithmetic, `lean/FlatLittlewoodFejerRiesz.lean` defines a minimal linearly ordered commutative ring class `OrdCommRing R` (instantiated by `Int` in the module as a consistency witness, and satisfied by $(\mathbb{R}, 0, 1, +, -, \cdot, \le, \iota)$ with the canonical ring homomorphism $\iota : \mathbb{Z} \to \mathbb{R}$). Given any $(c, s) \in R^2$ with $c^2 + s^2 = 1$, unit-circle powers are defined recursively by
$$(c_0, s_0) = (1, 0), \qquad (c_{k+1}, s_{k+1}) = (c_k c - s_k s,\; s_k c + c_k s).$$
For $R = \mathbb{R}$ and $(c, s) = (\cos\theta, \sin\theta)$, standard angle-addition induction on paper identifies $(c_k, s_k) = (\cos(k\theta), \sin(k\theta))$ for every $k \in \mathbb{N}$ and $\theta \in \mathbb{R}$. For any integer coefficient list $a = [a_0, \dots, a_d]$, define
$$\mathrm{polyRe}(c, s, 0, a) = \sum_{j=0}^d a_j c_j, \qquad \mathrm{polyIm}(c, s, 0, a) = \sum_{j=0}^d a_j s_j,$$
and the exact integer autocorrelation coefficients
$$r_k(a) = \sum_{j=0}^{d-k} a_j a_{j+k} \qquad (0 \le k \le d).$$
Inside standalone zero-Mathlib Lean 4.34.1 (`lean/FlatLittlewoodFejerRiesz.lean`, `0 Classical.choice`), we prove:
1. **Unit norm and cosine bound (`unitPow_norm_one`, `uCos_abs_le_one`):** $c_k^2 + s_k^2 = 1$ and $-1 \le c_k \le 1$ for all $k \in \mathbb{N}$.
2. **Exact Parseval–autocorrelation identity (`polyNormSq_eq_autocorr`, `autocorrList_getD_eq_sum`):**
   $$\mathrm{polyRe}(c, s, 0, a)^2 + \mathrm{polyIm}(c, s, 0, a)^2 = r_0(a) + 2 \sum_{k=1}^d r_k(a)\, c_k.$$
3. **General Fejér–Riesz SOS bound (`fejer_riesz_sos_bound`):** Given integers $K, D$ and integer lists $g, H$, define the exact integer residual coefficients
   $$\delta_0 = K - D^2 r_0(g) - r_0(H), \qquad \delta_k = -D^2 r_k(g) - r_k(H) \quad (k \ge 1).$$
   By linearity of the cosine polynomial and the identity above,
   $$K - D^2 |g(c, s)|^2 = |H(c, s)|^2 + \delta_0 + 2 \sum_{k=1}^d \delta_k c_k.$$
   Since $|H(c, s)|^2 = \mathrm{polyRe}(H)^2 + \mathrm{polyIm}(H)^2 \ge 0$ and $\delta_k c_k \ge -|\delta_k|$ (from $-1 \le c_k \le 1$),
   $$K - D^2 |g(c, s)|^2 \ge \delta_0 - 2 \sum_{k=1}^d |\delta_k|.$$
   Therefore the single exact integer inequality $2 \sum_{k=1}^d |\delta_k| \le \delta_0$ certifies $D^2 |g(c, s)|^2 \le K$ for every $(c, s) \in R^2$ with $c^2 + s^2 = 1$.

### 3.3 Concrete Degree-70 Witness (`N = 71`)
The witness `g71` (length `71`, $c_k \in \{-1, +1\}$) and integer Fejér–Riesz spectral factor `H71` at scale $D_{71} = 10^7$ (stored identically in `lean/FlatLittlewoodFejerRiesz.lean` and `certificates/exact_certificates.json`) satisfy:
- $K_{71} = 11728234114364398$,
- $\delta_0 = 1226613811$,
- $2 \sum_{k=1}^{70} |\delta_k| = 1226613810$,
- exact diagonal-dominance slack $\delta_0 - 2\sum_{k=1}^{70} |\delta_k| = 1 \ge 0$.

Lean 4.34.1 proves `g71_length`, `g71_is_littlewood`, `flat_littlewood_n71_sos_bound`, `flat_littlewood_n71_lt_1_285249` ($K_{71} \cdot 10^{12} < 71 D_{71}^2 \cdot 1285249^2$), `flat_littlewood_n71_lt_1_3016`, and `flat_littlewood_n71_lt_1_340925` ($K_{71} \cdot 10^{12} < 71 D_{71}^2 \cdot 1340925^2$, purely a numerical upper-threshold inequality). The paired negative control `lean/FlatLittlewoodFejerRiesz_planted_fail.lean` tightens $K_{71}$ by $-2$ (reducing slack from $1$ to $-1$) and is rejected by `decide` with exit code `1`.

---

## 4. Theorem 2: Autocorrelation Inequality $C_1$ (`n = 2,880` Lean + Paper §4.1; `n = 77,760` Python)

### 4.1 Problem Definition & Finite-to-Continuum Step-Function Reduction (`PROVED` on Paper)
The autocorrelation constant $C_1$ is defined by
$$C_1 = \inf_{\substack{f \in L^1([-1/4, 1/4]) \\ f \ge 0,\; \int f > 0}} \frac{\|f * f\|_{L^\infty(\mathbb{R})}}{\left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2}, \qquad (f * f)(t) = \int_{-\infty}^{\infty} f(x)\, f(t - x)\,dx.$$

**Proposition (Exact Step-Function Autoconvolution Formula).** Let $n \ge 1$, $h = \frac{1}{2n}$, and $A = (A_0, \dots, A_{n-1}) \in \mathbb{N}^n$ with $S = \sum_{j=0}^{n-1} A_j > 0$. Define the non-negative step function supported on $[-1/4, 1/4]$:
$$f(x) = \sum_{j=0}^{n-1} A_j \, \mathbf{1}_{[-1/4 + j h,\, -1/4 + (j+1) h)}(x).$$
Then:
1. $\int_{-1/4}^{1/4} f(x)\,dx = h \sum_{j=0}^{n-1} A_j = \frac{S}{2n}$.
2. Because $(\mathbf{1}_{[0, h)} * \mathbf{1}_{[0, h)})(u) = \max(0, h - |u - h|)$ is the continuous symmetric hat function $\Lambda_h(u - h)$ supported on $[0, 2h]$ with peak $h$ at $u = h$ and affine on $[0, h]$ and $[h, 2h]$, linearity of convolution gives
   $$(f * f)(t) = \sum_{i=0}^{n-1} \sum_{j=0}^{n-1} A_i A_j \, \Lambda_h\!\left(t - \Bigl(-\frac{1}{2} + (i + j + 1) h\Bigr)\right) = \sum_{k=0}^{2n-2} (A * A)_k \, \Lambda_h(t - t_k),$$
   where $(A * A)_k = \sum_{\substack{0 \le i, j \le n-1 \\ i + j = k}} A_i A_j$ and $t_k = -\frac{1}{2} + (k + 1) h$.
3. On each closed grid interval $[t_{m-1}, t_m]$ ($0 \le m \le 2n - 1$, setting $t_{-1} = -1/2$, $t_{2n-1} = 1/2$, and $(A * A)_{-1} = (A * A)_{2n-1} = 0$), every summand is affine, so $f * f$ is continuous on $\mathbb{R}$, vanishes outside $(-1/2, 1/2)$, equals $h (A * A)_k$ at each interior node $t_k$, and takes convex combinations $(1 - \lambda) h (A * A)_{m-1} + \lambda h (A * A)_m$ ($\lambda \in [0, 1]$) on $[t_{m-1}, t_m]$.
4. Consequently, $\|f * f\|_{L^\infty(\mathbb{R})} = \max_{0 \le k \le 2n-2} h (A * A)_k = \frac{M}{2n}$ where $M = \max_{0 \le k \le 2n-2} (A * A)_k$, and hence
   $$C_1 \le \frac{\|f * f\|_{L^\infty(\mathbb{R})}}{\left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2} = \frac{M / (2n)}{(S / (2n))^2} = \frac{2 n M}{S^2}. \qquad \square$$

### 4.2 Exact Kronecker Base-$B$ No-Carry Reflection (`PROVED` in Lean 4.34.1)
Direct $O(n^2)$ verification of all $2n - 1$ convolution sums inside the Lean kernel for $n = 2{,}880$ requires $\approx 8.3 \times 10^6$ multiplications. Instead, `lean/AutocorrelationC1Certified.lean` formalizes **Kronecker substitution** (`kronecker_cert_convSum_eq`):
- Given base $B > 0$ and lists `xs, ys` bounded entrywise by $X, Y$ such that `xs.length * (X * Y) < B`, every textbook convolution sum satisfies `convSum xs ys k < B` (`convSum_le_bound`).
- Defining radix-$B$ evaluation `polyEval B [a_0, ..., a_{m-1}] = \sum_i a_i B^i`, Lean proves `polyEval B (listConv xs ys) = polyEval B xs * polyEval B ys` (`polyEval_listConv`) and uniqueness of radix-$B$ digits (`polyEval_getD_eq`).
- Therefore a single certified candidate list `cs` satisfying `allLt B cs = true` and `polyEval B xs * polyEval B ys = polyEval B cs` proves `∀ k, convSum xs ys k = cs.getD k 0` with zero carries.

### 4.3 Sub-`1.5050` Discrete Core in Lean 4.34.1 (`PROVED`, `n = 2,880`)
For the exact integer witness `wA` (`n = 2,880`, stored identically in `lean/AutocorrelationC1Certified.lean` and `certificates/exact_certificates.json`):
- $S = \sum_{i=0}^{2879} A_i = 100{,}000{,}005$,
- $X = \max_i A_i = 622{,}431$, satisfying $n X^2 = 2880 \cdot 622431^2 = 1{,}115{,}770{,}607{,}311{,}680 < 2^{64} = 18{,}446{,}744{,}073{,}709{,}551{,}616$,
- $M = \max_{0 \le k \le 5758} (A * A)_k = 2{,}612{,}706{,}956{,}354$.

Inside standalone zero-Mathlib Lean 4.34.1 (`lean/AutocorrelationC1Certified.lean`, `11/11` targets, `trustLevel = 0`, `0 Classical.choice`), we formally certify the discrete rational core: `c1_witness_conv_bound` ($\forall k,\; \mathrm{convSum}\; wA\; wA\; k \le wM$), `c1_witness_certified_ub` ($2 n M / S^2 < 1504920 / 10^6$), `c1_witness_lt_1_505`, `c1_witness_lt_1_5053` (below Novikov et al. 2025, `1.5053`), `c1_witness_lt_1_5098` (below Matolcsi–Vinuesa 2010, `1.5098`), and the discrete weighted-average arithmetic corollary `c1_witness_continuous_certified_ub` (for any indices $k_1, k_2$ and integer weights $p + q = D > 0$, $(p \cdot \mathrm{convSum}\; k_1 + q \cdot \mathrm{convSum}\; k_2) / D$ obeys the same rational ratio bound). Lean itself does not define $L^1([-1/4, 1/4])$, step functions, or Lebesgue integrals; the reduction $C_1 \le 2 n M / S^2$ is the pen-and-paper Proposition in §4.1, giving
$$C_1 \le \frac{2 \cdot 2880 \cdot 2612706956354}{100000005^2} = \frac{15049192068599040}{10000001000000025} = 1.50491905636799\ldots < \frac{1504920}{1000000} < \frac{15050}{10000} < \frac{15053}{10000} < \frac{15098}{10000}.$$
The paired negative control `lean/AutocorrelationC1Certified_planted_fail.lean` tightens $wM$ by $-1$ and is refuted by `decide` with exit code `1`.

### 4.4 High-Resolution Exact Integer Witness (`COMPUTED`, `n = 77,760`)
In `certificates/exact_certificates.json` (`c1_highres_n77760`), we also ship a `77,760`-bin non-negative integer step witness with $S = 99{,}999{,}999{,}970$, $\max_i A_i = 26{,}396{,}757$, and $M = 96{,}756{,}933{,}209{,}445{,}904$. Pure-Python exact integer Kronecker squaring (cross-checked by direct $O(n)$ textbook sums at boundary and peak indices in `scripts/verify_bundle.py`), combined with the §4.1 step-function Proposition, yields with zero floats:
$$C_1 \le \frac{2 \cdot 77760 \cdot 96756933209445904}{99999999970^2} = \frac{15047638252733026990080}{9999999994000000000900} = 1.50476382617616\ldots < 1.504763826177 < 1.504764.$$
This witness is labeled `COMPUTED` (not Lean-compiled). Tighter upper bounds exist in the literature: Georgiev et al. (2025, `1.5032`, gap `+0.001564`), Wang et al. / ThetaEvolve (2025, `1.50314`, gap `+0.001624`), Yuksekgonul et al. (2026, `< 1.5029`), and `EinsteinArena` (2026, `1.502745`, gap `+0.002019`); closing these gaps remains `OPEN`.

---

## 5. Theorem 3: Heilbronn's Problem in the Unit Square (`n = 13`)

### 5.1 Problem Definition & Exact Integer-Lattice Formulation
Heilbronn's problem in the unit square $[0, 1]^2$ asks for
$$H_{\square}(n) = \sup_{P_1, \dots, P_n \in [0, 1]^2} \min_{1 \le i < j < k \le n} \mathrm{Area}(\triangle P_i P_j P_k).$$
Given an integer lattice scale $S > 0$ and $n$ integer lattice points $(x_i, y_i) \in \{0, \dots, S\}^2$, setting $P_i = (x_i / S, y_i / S) \in [0, 1]^2$ yields the exact shoelace triangle area
$$\mathrm{Area}(\triangle P_i P_j P_k) = \frac{|(x_j - x_i)(y_k - y_i) - (y_j - y_i)(x_k - x_i)|}{2 S^2}.$$
Hence if every ordered triple $0 \le i < j < k < n$ satisfies $|(x_j - x_i)(y_k - y_i) - (y_j - y_i)(x_k - x_i)| \ge T$, then $H_{\square}(n) \ge T / (2 S^2)$ with zero floating-point arithmetic.

### 5.2 Explicit 13-Point Integer Lattice Witness (`S = 10^{12}`) & Geometric Structure
Our exact witness on $[0, 10^{12}]^2$ (`pts13` in `lean/HeilbronnSquare13Certified.lean` and `certificates/exact_certificates.json`):

| Index | $x_i$ (in $[0, 10^{12}]$) | $y_i$ (in $[0, 10^{12}]$) | Location |
|---:|---:|---:|---|
| `P00` | `900738298846` | `1000000000000` | Top boundary ($y = 1$) |
| `P01` | `97468809814` | `103007735944` | Interior |
| `P02` | `98483871460` | `654922635153` | Interior |
| `P03` | `385565479071` | `912049483716` | Interior (shares $y$ with `P10`) |
| `P04` | `366693407267` | `671477013811` | Interior |
| `P05` | `1000000000000` | `251464173037` | Right boundary ($x = 1$) |
| `P06` | `0` | `1000000000000` | Top-left corner ($x = 0, y = 1$) |
| `P07` | `912368868725` | `35232236014` | Interior |
| `P08` | `558015868084` | `238638515305` | Interior |
| `P09` | `850754205410` | `499870484411` | Interior |
| `P10` | `1000000000000` | `912049483716` | Right boundary ($x = 1$, shares $y$ with `P03`) |
| `P11` | `0` | `344712261895` | Left boundary ($x = 0$) |
| `P12` | `538648539686` | `0` | Bottom boundary ($y = 0$) |

Structural features verified directly on this lattice configuration (`COMPUTED` numerical diagnostics, not formal optimality proofs):
- **6 boundary points** (including corner `P06 = (0, 1)`, giving `7` boundary equalities) and **7 interior points** (`COMPUTED`).
- **Exact horizontal alignment:** `P03` and `P10` share the exact integer ordinate $y = 912049483716$ ($y / 10^{12} = 0.912049483716$, `COMPUTED`).
- **Near-minimum triangle count (`COMPUTED` heuristic at a $10^{-7}$ threshold):** Exactly **20 of the 286 triangles** lie within $10^{-7}$ of the minimum area (the 20th smallest is `0.027019916669442...`, while the 21st jumps to `0.027097738084931...`), matching the count of `20` minimal triangles noted in T. Stead's table (`20` active triangle constraints + `7` boundary constraints = `27` constraints on `26` coordinate variables + `1` epigraph area variable).

### 5.3 Zero-Float Lean 4.34.1 Certification (`PROVED`)
`lean/HeilbronnSquare13Certified.lean` proves general index-quantified soundness bridges (`allInSquare_implies_get`, `allTriAreaGe_implies_forall_triple`) and certifies all `9/9` targets at `trustLevel = 0` (`0 Classical.choice`) with exact minimum doubled area $T_{13} = 54039833337531255185330$. Dividing by $2 S_{13}^2 = 2 \cdot 10^{24}$ on paper gives
$$H_{\square}(13) \ge \frac{54039833337531255185330}{2 \cdot 10^{24}} = \frac{5403983333753125518533}{200000000000000000000000} = 0.027019916668765627592665 > 0.027019916668 > 0.0270199 > 0.02701927224 > 0.027,$$
agreeing to within `3.46e-13` of the best-known Karpov–Friedman–Stead value `0.02701991666911110` (`CITED`). The paired negative control `lean/HeilbronnSquare13Certified_planted_fail.lean` tightens the minimum doubled area to $T_{13} + 1$ and is refuted by `decide` with exit code `1`.

---

## 6. Reproducibility & Offline Verification

From inside the unzipped `gcy-p34-littlewood-c1-unit-square-13-v1/` directory, run the zero-dependency verifier (Python 3 standard library + pinned Lean `4.34.1`):

```bash
python -I scripts/verify_bundle.py
```

*(Pass `--lean /path/to/lean` if Lean `4.34.1` is not in `~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/` or on `PATH`. The verifier checks that `lean --version` reports `4.34.1` and uses explicit `VerificationError` raises rather than `assert`, so running under `python -O -I` enforces every check identically.)*

This single command:
1. Verifies `SHA256SUMS.txt` against the exact `11`-file sealed payload set (rejecting any missing, modified, or extra file).
2. Independently verifies all 4 exact integer witnesses in `certificates/exact_certificates.json` using exact integer and `Fraction` arithmetic (zero floating-point operations).
3. Cross-checks bit-for-bit equality between the JSON witnesses and the literal constants embedded in all 3 `.lean` proof modules.
4. Executes `7/7` real Python planted negative controls (mutating genuine witnesses — including recomputed-derived-field mutations that pass all bookkeeping equalities and reach the mathematical inequality gates directly — and verifying that the real checker functions reject every fault for the expected reason).
5. Confirms Lean `4.34.1`, compiles all 3 zero-Mathlib Lean modules (`0` errors, `0` warnings, `0` sorry), runs `lean/CheckReplay.lean` at `trustLevel = 0` across all `31/31` target declarations enforcing `0 Classical.choice`, and confirms all `3/3` paired `*_planted_fail.lean` negative controls are rejected by `decide` with non-zero exit code.

---

## 7. References (Shoulders of Giants)

1. L. Fejér (1916), *Über trigonometrische Polynome*, Journal für die reine und angewandte Mathematik (Crelle's Journal), Vol. 146, pp. 53–82.
2. F. Riesz (1916), *Über ein Problem des Herrn Carathéodory*, Journal für die reine und angewandte Mathematik (Crelle's Journal), Vol. 146, pp. 83–87.
3. K. F. Roth (1951), *On a problem of Heilbronn*, Journal of the London Mathematical Society, Series 1, Vol. 26, Part 3, pp. 198–204.
4. J. E. Littlewood (1966), *On polynomials $\sum \pm z^m$, $\sum e^{\alpha_m i} z^m$, $z = e^{i\theta}$*, Journal of the London Mathematical Society, Series 1, Vol. 41, pp. 367–376.
5. J.-P. Kahane (1980), *Sur les polynômes à coefficients unimodulaires*, Bulletin of the London Mathematical Society, Vol. 12, Issue 5, pp. 321–342.
6. F. Comellas and J. L. A. Yebra (2002), *New Lower Bounds for Heilbronn Numbers*, The Electronic Journal of Combinatorics, Vol. 9(1), #R6.
7. M. Matolcsi and C. Vinuesa (2010), *Improved bounds on the supremum of autoconvolutions*, Journal of Mathematical Analysis and Applications, Vol. 372, Issue 2, pp. 439–447 (`arXiv:0907.1379`).
8. P. Karpov (2011), *Heilbronn's Problem* (`http://inversed.ru/Ascension.htm`, accessed 2026-11-26), August 2011 `n = 13` unit-square configuration ($\ge 0.02701927224$); collected with refined value `0.02701991666911110` in E. Friedman, *Erich's Packing Center* (`https://erich-friedman.github.io/packing/`, accessed 2026-11-26), T. Stead, *Heilbronn Point Configurations — Square* (`https://math.tejstead.com/heilbronn/square/`, accessed 2026-11-26), *Leaps in Bounds* (`https://leapsinbounds.org/constants/heilbronn-square-13/`, accessed 2026-11-26), and E. W. Weisstein, *Wolfram MathWorld*, "Heilbronn Triangle Problem" (`https://mathworld.wolfram.com/HeilbronnTriangleProblem.html`, accessed 2026-11-26).
9. A. Cloninger and S. Steinerberger (2017), *On suprema of autoconvolutions with an application to Sidon sets*, Proceedings of the American Mathematical Society, Vol. 145, No. 8, pp. 3191–3200 (`arXiv:1403.7988`).
10. R. C. Barnard and S. Steinerberger (2020), *Three Convolution Inequalities on the Real Line with Connections to Additive Combinatorics*, Journal of Number Theory, Vol. 207, pp. 42–55 (`arXiv:1903.08731`).
11. P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba (2020), *Flat Littlewood polynomials exist*, Annals of Mathematics, Vol. 192, Issue 3, pp. 977–1004 (`arXiv:1907.09464`).
12. A. Novikov et al. (2025), *AlphaEvolve: A coding agent for scientific and algorithmic discovery*, `arXiv:2506.13131` (reporting $C_1 \le 1.50529396844\ldots < 1.5053$).
13. B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025), *Mathematical exploration and discovery at scale*, `arXiv:2511.02864` (reporting $C_1 \le 1.5032$ and the 70-coefficient, degree-69 flat-polynomial benchmark `1.340925` in Problem 6.28).
14. Y. Wang, S.-R. Su, Z. Zeng, E. Xu, L. Ren, X. Yang, Z. Huang, X. He, L. Ma, B. Peng, H. Cheng, P. He, W. Chen, S. Wang, S. S. Du, and Y. Shen (2025), *ThetaEvolve: Test-time Learning on Open Problems*, `arXiv:2511.23473` (reporting $C_1 \le 1.50314$).
15. M. Yuksekgonul et al. (2026), *Learning to Discover at Test Time*, `arXiv:2601.16175` (reporting $C_1 < 1.5029$).
16. N. Sudermann-Merx (2026), *From Computational Certification to Exact Coordinates: Heilbronn's Triangle Problem on the Unit Square Using Mixed-Integer Optimization*, `arXiv:2603.11107`.
17. `EinsteinArena` (2026), public benchmark leaderboards (`https://einsteinarena.com`, accessed 2026-11-26) for 70-coefficient (degree-69) flat polynomials (`1.280727`, normalized by $1/\sqrt{71}$) and autocorrelation constant $C_1$ (`1.502745`).
