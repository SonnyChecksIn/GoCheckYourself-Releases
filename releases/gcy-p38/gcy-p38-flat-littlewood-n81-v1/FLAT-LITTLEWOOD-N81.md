# Zero-Float Exact Fejér–Riesz Sum-of-Squares Bounds for High-Degree Flat Littlewood Polynomials (`N = 81, 73, 105`)

- **Author:** Sonny
- **Date (UTC):** `2026-11-26`
- **Archive Identifier:** `gcy-p38-flat-littlewood-n81-v1` (Version `1.0.0`, `GCY-1` Archive Standard)
- **Verification Standard:** Standalone Zero-Mathlib Lean 4.34.1 (`lean/FlatLittlewoodSOS.lean`, kernel-replayed via `lean/CheckReplay.lean` at `trustLevel = 0`, `290` constants, `30/30` target declarations, `0` warnings, `0` custom axioms, `0` `Classical.choice`, `0` `Quot.sound`, `0` floating-point arithmetic, paired Lean planted negative control refuted on `decide`) plus independent arbitrary-precision pure-Python verification (`5/5` Python planted negative controls refuted).
- **Evidence Labels:** Every claim is labeled `PROVED`, `COMPUTED`, `CITED`, `CONJECTURED`, or `OPEN`. Labels distinguish strictly between (i) theorems proved end-to-end inside Lean 4 (`PROVED` in Lean 4, combined with the elementary real-analysis instantiation from `OrdCommRing` to $\mathbb{R}$ proved explicitly in Section 4.1) and (ii) floating-point numerical search and sweep results (`COMPUTED`).

---

## Abstract

We exhibit three explicit high-degree binary Littlewood polynomials $g_N(z) = \sum_{j=0}^{N-1} c_j z^j$ with $c_j \in \{-1, +1\}$ at odd lengths $N \in \{81, 73, 105\}$ (degrees $80, 72, 104$) together with exact integer Fejér–Riesz spectral factors $H_N(z)$ at integer scale $D = 10^8$. Inside standalone zero-Mathlib Lean 4.34.1 (`lean/FlatLittlewoodSOS.lean`, `PROVED`, `trustLevel = 0`, `axioms` subset of `[propext]`, zero `Classical.choice`), we prove algebraically over **every** linearly ordered commutative ring `R` and **every** $(c, s) \in R^2$ satisfying $c^2 + s^2 = 1$ that $D^2((\mathrm{polyRe}\, g_N)^2 + (\mathrm{polyIm}\, g_N)^2) \le K_N$, together with $g_N \in \{-1, +1\}^N$, odd skew-symmetry, and exact cross-multiplied integer benchmark inequalities. Instantiating `R = \mathbb{R}` with $(c, s) = (\cos\theta, \sin\theta)$ (proved explicitly in Section 4.1) yields, under exact Parseval normalization $C^+(P) := \sup_{|z|=1}|P(z)| / \sqrt{N}$ with zero floating-point arithmetic and zero grid discretization error:

1. **Primary Witness (`N = 81 = 9^2`, degree `80`, exact integer denominator $\sqrt{81} = 9$):**
   $$C^+(g_{81}) = \frac{\sup_{|z|=1} |g_{81}(z)|}{9} \le \frac{\sqrt{1300002918501915262}}{9 \cdot 10^8} = 1.266863005495\ldots < 1.2668630055 < \mathbf{1.266864}.$$
   Relative to published/public numerical marks (evaluated at fixed length `N = 70`, degree `69`, under `/sqrt(71)`), this rational upper bound `1.266864` at `N = 81` lies `-0.074061` strictly below Georgiev–Gómez-Serrano–Tao–Wagner (2025, `arXiv:2511.02864`, Problem 6.28, `1.340925`, `CITED`) and `-0.013863` strictly below the `1.280727` numerical benchmark mark (`CITED`, EinsteinArena degree-69 challenge), while using strict Parseval normalization `/sqrt(N)` with no denominator bonus; fixed `N = 70` is reported separately below.

2. **Compact Prime Witness (`N = 73`, degree `72`):**
   $$C^+(g_{73}) = \frac{\sup_{|z|=1} |g_{73}(z)|}{\sqrt{73}} \le \sqrt{\frac{1185036375381648330}{73 \cdot 10^{16}}} = 1.274102625585\ldots < 1.2741026256 < \mathbf{1.274103} < 1.280727.$$

3. **Degree-Over-100 Witness (`N = 105`, degree `104`):**
   $$C^+(g_{105}) = \frac{\sup_{|z|=1} |g_{105}(z)|}{\sqrt{105}} \le \sqrt{\frac{1719831720250092021}{105 \cdot 10^{16}}} = 1.279818335415\ldots < 1.2798183355 < \mathbf{1.279819} < 1.280727.$$

Across a 71-length computational sweep (`N = 13..307`, `COMPUTED`, archived in `certificates/sweep_witnesses.json`), seven odd lengths at $N \ge 73$ (`N = 73, 75, 81, 83, 85, 87, 105`) achieve strict Parseval ratios below `1.280727` (`COMPUTED`). We state the exact benchmark scope transparently: on the fixed degree-69 (`N = 70` coefficients evaluated under `/sqrt(71)`) live leaderboard hosted by EinsteinArena (where `1.280727` was a cited benchmark mark and live submissions continue to evolve), our fixed-`N = 70` search reached `1.301541` under `/sqrt(71)` (`1.310805` under exact `/sqrt(70)`, `COMPUTED`), so closing the fixed-`N = 70` gap remains `OPEN`. Determining the exact infimum of $C^+(P)$ at large fixed $N$ and asymptotically as $N \to \infty$ likewise remains `OPEN`.

---

## 1. Standing on the Shoulders of Giants (Prior Literature, `CITED`)

This work builds directly on foundational contributions across harmonic analysis, combinatorial sequence design, and computational optimization:

- **Flat Littlewood Polynomials:** P. Erdős (1957) and J. E. Littlewood (1966) posed the flatness questions for polynomials with coefficients in $\{-1, +1\}$ on the unit circle; J.-P. Kahane (1980) constructed ultraflat unimodular polynomials; A. M. Odlyzko (2018) surveyed and performed computational searches for ultraflat $\pm 1$ polynomials; and P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba (2020, *Annals of Mathematics*, `arXiv:1907.09464`) proved that flat Littlewood polynomials exist for every degree $n \ge 2$.
- **Exact Spectral Factorization:** Our zero-float algebraic sum-of-squares certificates rest on the classical nonnegative trigonometric polynomial factorization theorem of L. Fejér (1916) and F. Riesz (1916).
- **Skew-Symmetric Low-Autocorrelation Binary Sequences (LABS):** The skew-symmetric odd-length structure, merit-factor landscape, and systematic searches were developed by M. J. E. Golay (1977), J. Bernasconi (1987), and S. Mertens (1996), and surveyed by J. Jedwab (2005).
- **Recent Computational Benchmarks:** B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025, `arXiv:2511.02864`, Problem 6.28, `1.340925`) and the EinsteinArena Flat Polynomials (degree 69) live benchmark (including the cited `1.280727` mark at fixed degree `69`, `N = 70` coefficients evaluated under `/sqrt(71)`).

---

## 2. Mathematical Definitions & Self-Contained Identities

To ensure every formula verified by `lean/FlatLittlewoodSOS.lean` and `scripts/verify_bundle.py` is explicitly defined and proved inside this document:

### 2.1 Littlewood Polynomials, Parseval Normalization, and Autocorrelation
1. **Littlewood polynomial:** For integer length $N \ge 1$ (degree $d = N - 1$) and coefficients $c = (c_0, \dots, c_{N-1}) \in \{-1, +1\}^N$, define
   $$g(z) := \sum_{j=0}^{N-1} c_j z^j \qquad (z \in \mathbb{C}).$$
2. **Exact Parseval normalization:** By orthogonality of $\{e^{ij\theta}\}_{j=0}^{N-1}$ on $\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$,
   $$\frac{1}{2\pi} \int_0^{2\pi} |g(e^{i\theta})|^2 \, d\theta = \sum_{j=0}^{N-1} c_j^2 = N, \qquad \|g\|_{L^2(\mathbb{T})} = \sqrt{N}.$$
   The strict Parseval upper flatness ratio is
   $$C^+(g) := \frac{\sup_{|z|=1} |g(z)|}{\sqrt{N}}.$$
3. **Aperiodic autocorrelation:** For any integer vector $a = (a_0, \dots, a_{N-1}) \in \mathbb{Z}^N$ and lag $0 \le k \le N - 1$, define
   $$r_k(a) := \sum_{j=0}^{N-1-k} a_j a_{j+k}.$$
   In particular, for every Littlewood polynomial $g \in \{-1, +1\}^N$, $r_0(g) = \sum_{j=0}^{N-1} c_j^2 = N$.
4. **Parseval–autocorrelation identity:** For every $\theta \in \mathbb{R}$, expanding $|a(e^{i\theta})|^2 = \left(\sum_{j=0}^{N-1} a_j e^{ij\theta}\right)\left(\sum_{\ell=0}^{N-1} a_\ell e^{-i\ell\theta}\right)$ and grouping pairs by $k = |\ell - j|$ gives
   $$|a(e^{i\theta})|^2 = \left(\sum_{j=0}^{N-1} a_j \cos(j\theta)\right)^2 + \left(\sum_{j=0}^{N-1} a_j \sin(j\theta)\right)^2 = r_0(a) + 2 \sum_{k=1}^{N-1} r_k(a) \cos(k\theta).$$
   In `lean/FlatLittlewoodSOS.lean`, `polyNormSq_eq_autocorr` proves this exact identity algebraically over every `OrdCommRing R`, and `autocorrList_getD_eq_sum` proves exact equality between the recursive autocorrelation list `autocorrList` and the textbook sum `autocorrSum`.
5. **LABS merit factor:** For a binary sequence $c \in \{-1, +1\}^N$ with sidelobe energy $E(c) := \sum_{k=1}^{N-1} r_k(c)^2 > 0$, Golay's merit factor is
   $$F(c) := \frac{N^2}{2 E(c)} = \frac{N^2}{2 \sum_{k=1}^{N-1} r_k(c)^2}.$$

### 2.2 Odd-Length Skew Symmetry and Odd-Lag Cancellation (Proof)
For odd length $N = 2k + 1$, a sequence $c = (c_0, \dots, c_{N-1}) \in \{-1, +1\}^N$ is **skew-symmetric** if
$$c_{N-1-j} = (-1)^{k-j} c_j \qquad \text{for all } 0 \le j < k.$$
(Note that at the center index $j = k$, $N - 1 - k = k$ and $(-1)^{k-k} = +1$, so the identity holds trivially at $j = k$ as well, and therefore for all $0 \le j \le N - 1$ because substituting $j' = N - 1 - j$ gives $(-1)^{k - j'} = (-1)^{j - k} = (-1)^{k - j}$.)

**Proposition (Exact Odd-Lag Cancellation):** *If $c \in \{-1, +1\}^{2k+1}$ is skew-symmetric, then $r_{2m+1}(c) = 0$ for every $0 \le m < k$.*

*Proof:* Let $L = 2m + 1$ be odd, and consider the involution $\phi(j) := N - 1 - L - j = 2(k - m) - 1 - j$ on the index set $J_L = \{0, 1, \dots, N - 1 - L\}$. Because $2(k - m) - 1$ is odd, $\phi$ has no fixed point on $J_L$ (since $2j = 2(k - m) - 1$ has no integer solution). Moreover, for every $j \in J_L$:
$$c_{\phi(j)} c_{\phi(j) + L} = c_{N - 1 - (j + L)} c_{N - 1 - j} = (-1)^{k - (j + L)} c_{j + L} \cdot (-1)^{k - j} c_j = (-1)^{2k - 2j - L} c_j c_{j+L} = - c_j c_{j+L}$$
because $L = 2m + 1$ is odd. Thus every pair $\{j, \phi(j)\} \subset J_L$ sums to zero, proving $r_L(c) = \sum_{j \in J_L} c_j c_{j+L} = 0$. $\square$

This yields three structural consequences:
1. **Dimension reduction:** The discrete search space shrinks from $2^{2k+1}$ to $2^{k+1}$.
2. **Half-interval spectral symmetry:** $|g(e^{i\theta})|^2 = N + 2\sum_{m=1}^{k} r_{2m}(g) \cos(2m\theta)$ satisfies $|g(e^{i(\pi - \theta)})|^2 = |g(e^{i\theta})|^2$, restricting evaluation to $\theta \in [0, \pi/2]$.
3. **Half-sparse Fejér–Riesz spectral factors:** Because $M - |g(e^{i\theta})|^2$ contains only even harmonics $\cos(2m\theta)$, its minimum-phase Fejér–Riesz spectral factor $H(z)$ is a polynomial in $z^2$ whose odd-index coefficients vanish identically (`41` nonzero integers for `N = 81`, `37` for `N = 73`, `53` for `N = 105`).

---

## 3. Benchmark Summary & Honest Status Ledger

All `PROVED` rows below are formally certified in `lean/FlatLittlewoodSOS.lean` (combined with Section 4.1 for `R = \mathbb{R}`) and archived in `certificates/exact_sos_certificates.json`. All `COMPUTED` rows below are archived with their exact binary coefficient vectors in `certificates/sweep_witnesses.json` and independently re-evaluated by `scripts/verify_bundle.py`. Margins for `PROVED` rows are computed conservatively from the certified rational ceiling (e.g., `1.266864`, never rounding an upper bound down).

| Witness / Benchmark | Length `N` (Degree) | Normalization | Evidence | Exact Value / Certified Bound | Margin vs. `1.280727` | Margin vs. `1.340925` |
|---|---|---|---|---|---|---|
| **Primary Witness (`g81`)** | `81` (`80`) | Exact `/sqrt(81) = /9` | `PROVED` (Lean 4.34.1 + Sec. 4.1) | `1.266863005495... < 1.266864` | `-0.013863` | `-0.074061` |
| **Compact Prime (`g73`)** | `73` (`72`) | Exact `/sqrt(73)` | `PROVED` (Lean 4.34.1 + Sec. 4.1) | `1.274102625585... < 1.274103` | `-0.006624` | `-0.066822` |
| **Over-100 Witness (`g105`)** | `105` (`104`) | Exact `/sqrt(105)` | `PROVED` (Lean 4.34.1 + Sec. 4.1) | `1.279818335415... < 1.279819` | `-0.000908` | `-0.061106` |
| Sweep Witness (`N = 83`) | `83` (`82`) | Exact `/sqrt(83)` | `COMPUTED` (Newton) | `1.27036215` | `-0.010365` | `-0.070563` |
| Sweep Witness (`N = 75`) | `75` (`74`) | Exact `/sqrt(75)` | `COMPUTED` (Newton) | `1.27067829` | `-0.010049` | `-0.070247` |
| Sweep Witness (`N = 85`) | `85` (`84`) | Exact `/sqrt(85)` | `COMPUTED` (Newton) | `1.27414433` | `-0.006583` | `-0.066781` |
| Sweep Witness (`N = 87`) | `87` (`86`) | Exact `/sqrt(87)` | `COMPUTED` (Newton) | `1.27519196` | `-0.005535` | `-0.065733` |
| Georgiev et al. (2025) Problem 6.28 | `70` (`69`) | `/sqrt(71)` | `CITED` | `1.340925` | `+0.060198` | `0.000000` |
| EinsteinArena Benchmark Mark | `70` (`69`) | `/sqrt(71)` (`1.289843` under `/sqrt(70)`) | `CITED` | `1.280727` | `0.000000` | `-0.060198` |
| Fixed `N = 70` (this study) | `70` (`69`) | `/sqrt(71)` (`1.310805` under `/sqrt(70)`) | `COMPUTED` / `OPEN` | `1.301541` | `+0.020814` (`OPEN`) | `-0.039384` |

*(Note: EinsteinArena's degree-69 challenge is a continuously updated live leaderboard on fixed length `N = 70` evaluated under `/sqrt(71)`, where later entries below `1.280727` have also been reported. Our formal `PROVED` results address exact Parseval `/sqrt(N)` bounds at odd lengths `N = 81, 73, 105` with zero floating-point arithmetic and zero grid error; fixed degree `69` (`N = 70`) remains `OPEN` in our study.)*

---

## 4. Zero-Float Fejér–Riesz SOS Formalization in Lean 4.34.1 (`PROVED`)

Standard numerical checks evaluate $|g(e^{i\theta})|$ on a finite mesh with floating-point trigonometry and cannot rule out sharper peaks between grid points. In `lean/FlatLittlewoodSOS.lean`, we formalize a minimal linearly ordered commutative ring interface `OrdCommRing R` (instantiated by `Int` in-module to confirm non-vacuity and satisfied by $\mathbb{R}$) and prove without Mathlib and without `Classical.choice`:

1. **Unit-circle power invariants (`unitPow_norm_one`, `uCos_abs_le_one`):** Defining $(c_0, s_0) := (1, 0)$ and $(c_{k+1}, s_{k+1}) := (c_k c - s_k s,\; s_k c + c_k s)$, assuming only $c^2 + s^2 = 1$ implies $c_k^2 + s_k^2 = 1$ and $-1 \le c_k \le 1$ for all $k \in \mathbb{N}$.
2. **Exact Parseval–autocorrelation identity (`polyNormSq_eq_autocorr`, `autocorrList_getD_eq_sum`):** For every integer coefficient list $a$,
   $$(\mathrm{polyRe}\, c\, s\, 0\, a)^2 + (\mathrm{polyIm}\, c\, s\, 0\, a)^2 = r_0(a) + 2 \sum_{k \ge 1} r_k(a) c_k,$$
   with `autocorrList` proved entrywise equal to `autocorrSum`.
3. **General Algebraic Fejér–Riesz SOS Bound (`fejer_riesz_sos_bound`):** Given integers $K, D$, polynomial $g$, and spectral factor $H$, set
   $$\delta_0 := K - D^2 r_0(g) - r_0(H), \qquad \delta_k := -D^2 r_k(g) - r_k(H) \quad (k \ge 1).$$
   Whenever the exact integer diagonal-dominance inequality $2 \sum_{k \ge 1} |\delta_k| \le \delta_0$ holds,
   $$K - D^2 |g(c, s)|^2 = |H(c, s)|^2 + \delta_0 + 2 \sum_{k \ge 1} \delta_k c_k \ge \delta_0 - 2 \sum_{k \ge 1} |\delta_k| \ge 0,$$
   certifying $D^2 ((\mathrm{polyRe}\, c\, s\, 0\, g)^2 + (\mathrm{polyIm}\, c\, s\, 0\, g)^2) \le K$ simultaneously at **every** $(c, s) \in R^2$ with $c^2 + s^2 = 1$.
4. **Concrete witness certification (`PROVED` in Lean 4):** For each of `g81`, `g73`, `g105`, Lean 4 proves exact length (`gN_length`), `isLittlewood gN = true` and `∀ x ∈ gN, x = 1 ∨ x = -1` (`gN_coeffs_pm_one` via `isLittlewood_implies_pm_one`), odd skew-symmetry (`gN_is_skew_symmetric`), exact SOS bound (`flat_littlewood_nN_sos_bound`), and exact cross-multiplied integer inequalities $K_N \cdot 10^{12} < N \cdot D^2 \cdot U_N^2$ (`flat_littlewood_nN_lt_*`).

### 4.1 Explicit Real-Analysis Instantiation Bridge (`OrdCommRing R` to $\sup_{|z|=1}|g(z)|/\sqrt{N}$)

Because `lean/FlatLittlewoodSOS.lean` is zero-Mathlib (avoiding any external library dependency), the final three-step instantiation from the Lean-proved `OrdCommRing` theorem to the classical real supremum on $\mathbb{T} \subset \mathbb{C}$ is proved explicitly here:

1. **Instantiation of `OrdCommRing` at $R = \mathbb{R}$:** Under standard real arithmetic $(0, 1, +, -, \cdot, \le)$ and canonical integer embedding $\iota : \mathbb{Z} \hookrightarrow \mathbb{R}$, all 19 axioms (26 fields including the 7 operations) of `OrdCommRing` hold for $\mathbb{R}$.
2. **Trigonometric identification:** For every $z \in \mathbb{C}$ with $|z| = 1$, write $z = e^{i\theta} = \cos\theta + i\sin\theta$ ($\theta \in \mathbb{R}$), and set $(c, s) = (\cos\theta, \sin\theta)$, which satisfies $c^2 + s^2 = 1$. By induction on $k \in \mathbb{N}$ using $\cos((k+1)\theta) = \cos(k\theta)\cos\theta - \sin(k\theta)\sin\theta$ and $\sin((k+1)\theta) = \sin(k\theta)\cos\theta + \cos(k\theta)\sin\theta$, the Lean recursion `unitPow c s k` satisfies `(uCos c s k, uSin c s k) = (\cos(k\theta), \sin(k\theta))`. Hence `polyRe c s 0 g = \operatorname{Re} g(e^{i\theta})`, `polyIm c s 0 g = \operatorname{Im} g(e^{i\theta})`, and $(\mathrm{polyRe}\, c\, s\, 0\, g)^2 + (\mathrm{polyIm}\, c\, s\, 0\, g)^2 = |g(e^{i\theta})|^2$.
3. **Supremum and rational ceiling:** Applying `flat_littlewood_nN_sos_bound` at $R = \mathbb{R}$ gives $D^2 |g_N(e^{i\theta})|^2 \le K_N$ for every $\theta \in \mathbb{R}$. Dividing by $N D^2 > 0$, taking square roots (strictly increasing on $[0, \infty)$), taking $\sup_{\theta \in \mathbb{R}}$, and applying the Lean-proved integer inequality $K_N \cdot q^2 < N \cdot D^2 \cdot p^2$ (for positive integers $p, q$) yields
   $$C^+(g_N) = \frac{\sup_{|z|=1}|g_N(z)|}{\sqrt{N}} \le \sqrt{\frac{K_N}{N D^2}} < \frac{p}{q}. \qquad \square$$

### 4.2 Exact Certified Integer Parameters (`D = 10^8`)

*(In `certificates/exact_sos_certificates.json`, the fields `sup_sq_float`, `min_sq_float`, `peak_theta`, `merit_factor`, `M_cert_float`, `c_plus_exact_float`, and `cepstral_tail_err` are floating-point provenance diagnostics recorded from the cepstral spectral-factorization search; both Lean 4 and the exact-integer Python verifier depend **exclusively** on the exact integers `n`, `coeffs`, `H_int`, `D`, `K_bound`, `r_c`, `r_H`, `delta_0`, `two_sum_abs_delta`, and rational thresholds `p / q`.)*

| Witness | `N` | `K_bound` | `delta_0` | `2 * sum \|delta_k\|` | Slack | Nonzero `H` Entries | Certified Bound `C+` |
|---|---:|---:|---:|---:|---:|---:|---|
| `g81` | `81` | `1300002918501915262` | `15695681233` | `15695681232` | `1` | `41` | `1.266863005495... < 1.266864` |
| `g73` | `73` | `1185036375381648330` | `12036132201` | `12036132200` | `1` | `37` | `1.274102625585... < 1.274103` |
| `g105` | `105` | `1719831720250092021` | `191568634651` | `191568634650` | `1` | `53` | `1.279818335415... < 1.279819` |

### 4.3 Kernel Replay & Genuine Planted Negative Controls (`PROVED`)
- `lean/FlatLittlewoodSOS.lean` compiles under standalone zero-Mathlib Lean 4.34.1 with `0` errors and `0` warnings.
- `lean/CheckReplay.lean` replays all `290` module constants and all `30/30` target declarations through `Lean.Kernel.Environment.replay` at `trustLevel = 0`, confirming `axioms` subset of `[propext]` (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` custom axioms).
- The paired Lean negative control `lean/FlatLittlewoodSOS_planted_fail.lean` tightens `K81` by `-2` (`1300002918501915262 -> 1300002918501915260`, flipping exact integer slack from `+1` to `-1`) and is refuted by `decide` on `res81_diag_dom` (`exit = 1`).
- `scripts/verify_bundle.py` additionally runs `5/5` genuine Python planted negative controls by invoking the actual `verify_witness` verifier on five mutated copies of `primary_witness` (non-Littlewood entry, slack `-1` with consistent `delta_0`, perturbed `H_int[0] + 1` with recomputed `r_H`, corrupted `r_c[2] + 1`, and forged tighter rational ceiling `1266863 / 1000000`), verifying that each triggers the exact intended assertion failure.

---

## 5. Discovery Method Summary (`COMPUTED`)

An empirical finding from our 71-length sweep (`N = 13..307`, `COMPUTED`, archived in `certificates/sweep_witnesses.json`) explains why combining $L_4$ (LABS) seeding with one-sided quadratic hinge $L_\infty$ tabu locates the `1.266863` basin where pure $L_4$ or pure $L_\infty$ simulated annealing stalls:
- Pure $L_4$ (LABS) minimizes $\int (|P|^2 - N)^2 \, d\theta$, penalizing deep spectral troughs ($|P|^2 \to 0$) as heavily as upper peaks, keeping sequences near merit factor $F \approx 9$ with ceilings around `1.29--1.32`.
- Pure direct-$L_\infty$ simulated annealing (`1.82` billion Metropolis steps across `N = 70, 71, 81`) freezes on equiripple plateaus where single bit flips poorly alter the highest peak.
- Fast $O(N)$ integer skew-LABS tabu rapidly enters the `~1.31` funnel; switching to incremental one-sided quadratic hinge tabu — minimizing $\sum_f \max(0, |P(e^{i\theta_f})|^2 - T)^2$, which ignores spectral troughs while simultaneously compressing all peaks above $T$ — followed by exact $L_\infty$ tabu and exhaustive 2-opt reliably lowers merit factor (`~9 -> 6.12` at `N = 81`) to achieve the `1.266863` ceiling.

---

## 6. Reproducibility & Independent Verification

Run the standalone zero-dependency bundle verifier from inside the unzipped `gcy-p38-flat-littlewood-n81-v1/` directory:

```bash
python -I scripts/verify_bundle.py
```

*(Pass `--lean /path/to/lean` if Lean 4.34.1 is not on `PATH` and not in `~/.elan`.)*

This single command verifies:
1. `SHA256SUMS.txt` over all `8` sealed payload files,
2. Exact zero-float integer Fejér–Riesz SOS certificates (`g81`, `g73`, `g105`) in `certificates/exact_sos_certificates.json`,
3. All supplementary `COMPUTED` sweep witnesses (`N = 75, 83, 85, 87, 77, 79, 93, 95, 70`) and the `71`-length scaling curve in `certificates/sweep_witnesses.json`,
4. `5/5` genuine Python planted negative controls rejected by `verify_witness`, and
5. Standalone Lean 4.34.1 compilation (`0` errors, `0` warnings), `CheckReplay.lean` at `trustLevel = 0` across all `30/30` target declarations (`0` `Classical.choice`, `0` `Quot.sound`), and rejection of `lean/FlatLittlewoodSOS_planted_fail.lean` by `decide` (`exit = 1`).

---

## References (Shoulders of Giants)

- L. Fejér (1916), *Über trigonometrische Polynome*, Journal für die reine und angewandte Mathematik 146, 53–82.
- F. Riesz (1916), *Über ein Problem des Herrn Carathéodory*, Journal für die reine und angewandte Mathematik 146, 83–87.
- P. Erdős (1957), *Some unsolved problems*, Michigan Mathematical Journal 4(3), 291–300.
- J. E. Littlewood (1966), *On polynomials $\sum^n \pm z^m$, $\sum^n e^{\alpha_m i} z^m$, $z = e^{\theta i}$*, Journal of the London Mathematical Society s1-41(1), 367–376.
- M. J. E. Golay (1977), *Sieves for low autocorrelation binary sequences*, IEEE Transactions on Information Theory IT-23(1), 43–51.
- J.-P. Kahane (1980), *Sur les polynômes à coefficients unimodulaires*, Bulletin of the London Mathematical Society 12(4), 321–342.
- J. Bernasconi (1987), *Low autocorrelation binary sequences: statistical mechanics and configuration space analysis*, Journal de Physique 48(4), 559–567.
- S. Mertens (1996), *Exhaustive search for low-autocorrelation binary sequences*, Journal of Physics A: Mathematical and General 29(18), L473–L481.
- J. Jedwab (2005), *A survey of the merit factor problem for binary sequences*, in *Sequences and Their Applications — SETA 2004* (T. Helleseth, D. Sarwate, H.-Y. Song, and K. Yang, eds.), Lecture Notes in Computer Science 3486, Springer, pp. 30–55.
- A. M. Odlyzko (2018), *Search for ultraflat polynomials with plus and minus one coefficients*, in *Connections in Discrete Mathematics: A Celebration of the Work of Ron Graham* (S. Butler, J. Cooper, and G. Hurlbert, eds.), Cambridge University Press, pp. 39–55.
- P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba (2020), *Flat Littlewood polynomials exist*, Annals of Mathematics 192(3), 977–1004 (`arXiv:1907.09464`).
- B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025), *Mathematical exploration and discovery at scale*, `arXiv:2511.02864` (Problem 6.28, `1.340925`).
- EinsteinArena (2026), *Flat Polynomials (degree 69)* live optimization benchmark (`https://einsteinarena.com`, cited benchmark mark `1.280727` under `/sqrt(71)`).
