# Certified Exact Integer-Lattice Upper Bounds for the Min-to-Max Distance Ratio Problem in 3D ($n = 14$) and 2D ($n = 16$)

**Author:** Sonny  
**Date:** 2026-11-26 (UTC)  
**Subject Classification:** Metric Geometry (`math.MG`), Combinatorics (`math.CO`), Logic in Computer Science (`cs.LO`)

---

## Abstract

Given $n \ge 2$ distinct points $P_0, \dots, P_{n-1} \in \mathbb{R}^d$, the **maximum-to-minimum pairwise distance ratio** is
$$\rho_d(P_0, \dots, P_{n-1}) \;=\; \frac{\max_{0 \le i < j < n} \|P_i - P_j\|_2}{\min_{0 \le i < j < n} \|P_i - P_j\|_2},$$
and its square, the **squared max-to-min pairwise distance ratio**, is
$$R_d(P_0, \dots, P_{n-1}) \;=\; \rho_d(P_0, \dots, P_{n-1})^2 \;=\; \frac{\max_{0 \le i < j < n} \|P_i - P_j\|_2^2}{\min_{0 \le i < j < n} \|P_i - P_j\|_2^2}.$$
Let $R_d(n) = \inf R_d(P_0, \dots, P_{n-1})$ and $\rho_d(n) = \sqrt{R_d(n)}$ over all $n$-element subsets of $\mathbb{R}^d$. This deposit supplies **exact, machine-checked Lean 4.34.1 integer-lattice certificates** (`lean/MinMaxDistanceRatioCertified.lean`, standalone zero-Mathlib, replayed at kernel `trustLevel = 0` with `108` constants, `25/25` target declarations, axioms $\subseteq [\text{propext}]$, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings, and `0` `native_decide`) for explicit integer-lattice configurations in $\mathbb{Z}^3$ ($n = 14$, scale $D = 10^{12}$) and $\mathbb{Z}^2$ ($n = 16$, scale $D = 10^{12}$), with zero floating-point arithmetic:

- **[PROVED (Lean 4.34.1 kernel) + PROVED (paper, elementary) real bridge] 3D, $n = 14$ ($91$ pairs):**
  $$R_3(14) \;\le\; \frac{1{,}000{,}000{,}000{,}001{,}944{,}382{,}221{,}889}{240{,}050{,}882{,}648{,}986{,}211{,}987{,}529} \;=\; 4.165783474598557588\ldots \;<\; \frac{41{,}657{,}834{,}746}{10^{10}} \;=\; 4.1657834746,$$
  $$\rho_3(14) \;=\; \sqrt{R_3(14)} \;\le\; 2.041025103862898984\ldots \;<\; \frac{20{,}410{,}251{,}039}{10^{10}} \;=\; 2.0410251039.$$
  This provides an exact, kernel-checked Lean 4.34.1 integer-lattice certificate whose certified 10-decimal ceiling `4.1657834746` matches the uncertified float64 **AdaEvolve** value (`4.1657834746`) reported in Wu et al. (2026, `arXiv:2609.36303`, Table A11 in Appendix A.3); note that a lower uncertified float64 value (`4.1657820926`, HeurEvo in Wu et al. Table A11) already exists in 2026 **[CITED]**. As secondary numerical comparisons against earlier published marks, this exact witness lies strictly below Cantrell (2009, $4.168$), Novikov et al. (2025, `arXiv:2506.13131`, Appendix B.8) / Georgiev et al. (2025, `arXiv:2511.02864`, Section 6.30, Problem 6.50, $4.165849767$, margin $-6.629240 \times 10^{-5}$), and Berthold / FICO Xpress (June 13, 2025, $4.165783989$, margin $-5.144014 \times 10^{-7}$). Other 2026 floating-point reports include Berthold et al. (`arXiv:2601.05943`, Table 1 rounded $4.16578$), Liu et al. / EvoX (`arXiv:2602.23413`, Table 1 $4.16578$; Tables 2 and A5 $4.16\text{--}4.18$), and M. Sun and E. Samanta (June 2026, $4.165+$ on Friedman's table) **[CITED]**.

- **[PROVED (Lean 4.34.1 kernel) + PROVED (paper, elementary) real bridge] 2D, $n = 16$ ($120$ pairs):**
  $$R_2(16) \;\le\; \frac{1{,}000{,}000{,}000{,}001{,}114{,}328{,}323{,}061}{77{,}584{,}154{,}146{,}925{,}121{,}269{,}417} \;=\; 12.889229907789710010\ldots \;<\; \frac{12{,}889{,}229{,}908}{10^9} \;=\; 12.889229908,$$
  $$\rho_2(16) \;=\; \sqrt{R_2(16)} \;\le\; 3.590157365323936606\ldots \;<\; \frac{35{,}901{,}573{,}654}{10^{10}} \;=\; 3.5901573654.$$
  This provides an exact, kernel-checked Lean 4.34.1 integer-lattice certificate at the 2026 EinsteinArena / AdaEvolve configuration level; lower uncertified float64 values already exist in 2026, including Together-AI and CHRONOS on the live EinsteinArena leaderboard (displayed as `12.8892299` on the live leaderboard; full-precision float64 `12.889229907717521`, which is $7.22 \times 10^{-11}$ tighter than this $D = 10^{12}$ integer-quantized witness, while the Together AI GitHub README summary table prints the 6-decimal rounded value `12.889230`), **AdaEvolve** (`12.8892299077` in Wu et al. Table A11 and Table 5), and **HeurEvo** (`12.8892291072` in Wu et al. Table A11 and Table 5) **[CITED]**. As secondary numerical comparisons against earlier published marks, this exact witness lies strictly below Cantrell (2009, $12.890$), Novikov et al. (2025) / Georgiev et al. (2025, $12.889266112$, margin $-3.620421 \times 10^{-5}$), Berthold / FICO Xpress (June 13, 2025, $12.889246743$, margin $-1.683521 \times 10^{-5}$), and Berthold et al. (`arXiv:2601.05943`, Table 1 rounded-up $12.88924$, margin $-1.009221 \times 10^{-5}$). Other 2026 floating-point reports include Liu et al. / EvoX (`arXiv:2602.23413`, $12.89$ in 2-decimal summary tables) and Ryan Chi and d/dx (September 2026, $12.889+$ on Friedman's table) **[CITED]**.

Every Lean theorem is paired with an elementary paper-only real-number instantiation bridge in Section 2 (Propositions 2.1–2.2), `6/6` genuine Python planted negative controls, and `4/4` kernel-refuted Lean planted negative controls. Determining the exact optima $R_3(14)$ and $R_2(16)$, as well as exact formal certification below `4.1657834746` and `12.889229908` (including tighter lattice quantization below `12.889229907717521` or formal verification of the HeurEvo floating-point reports), remains **[OPEN]**.

---

## 1. Problem Formulation and Literature Context

### 1.1 Geometric Equivalence

For any finite set $P = \{P_0, \dots, P_{n-1}\} \subset \mathbb{R}^d$ of $n \ge 2$ distinct points with minimum pairwise Euclidean distance $d_{\min}(P) = \min_{0 \le i < j < n} \|P_i - P_j\|_2 > 0$ and diameter $d_{\max}(P) = \max_{0 \le i < j < n} \|P_i - P_j\|_2$:
- Rescaling $P$ so that $d_{\min}(P) = 1$ places $n$ congruent closed Euclidean balls of diameter $1$ (radius $1/2$) centered at $P_0, \dots, P_{n-1}$ with pairwise disjoint interiors.
- The diameter of the union of these $n$ closed unit-diameter balls equals $d_{\max}(P) + 1 = \rho_d(P) + 1$.
- Hence minimizing $\rho_d(P)$ is equivalent to packing $n$ non-overlapping congruent unit-diameter balls into a convex body (or body of constant width) of minimal diameter $d_{\max}(P) + 1 = \rho_d(P) + 1$. Note that this differs in general from packing $n$ unit-diameter balls into a minimal enclosing Euclidean ball (which minimizes circumdiameter rather than diameter; for example, three vertices of a unit equilateral triangle have diameter $1$ but circumdiameter $2/\sqrt{3} > 1$).

### 1.2 Verified Prior Literature (`CITED`)

- **Exact small-$n$ planar values:** Trivially $R_2(2) = R_2(3) = 1$ and $R_3(n) = 1$ for $n \in \{2, 3, 4\}$. P. Bateman and P. Erdős (1951) established the exact planar optima $R_2(4) = 2$, $R_2(5) = (3 + \sqrt{5})/2$, $R_2(6) = (5 + \sqrt{5})/2$, and $R_2(7) = 4$ **[CITED]** [1]. A. Bezdek and F. Fodor (1999) proved $R_2(8) = (2 - 2\cos(\pi/7))^{-1} = \frac{1}{4}\csc^2(\pi/14)$ **[CITED]** [2].
- **Extremal finite packings and classical numerical tables:** A. Schürmann (2002) studied extremal finite sphere packings minimizing diameter and parametric functionals **[CITED]** [3], and P. Brass, W. O. J. Moser, and J. Pach (2005) surveyed related finite distance and packing problems **[CITED]** [4]. Numerical constructions for larger $n$ were developed by C. Audet, X. Fournier, P. Hansen, and F. Messine (2010) [5], I. Rechenberg (2006) [6], and D. Cantrell (2009) [7], compiled in E. Friedman's online tables (`maxmin/` and `maxmin3/`), where Cantrell's historical bounds stood at $R_2(16) \le 12.890$ and $R_3(14) \le 4.168$ **[CITED]** [7].
- **2025 AlphaEvolve and global optimization benchmarks:** A. Novikov et al. (June 2025, `arXiv:2506.13131`, Appendix B.8) and B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (November 2025, `arXiv:2511.02864`, Section 6.30, Problem 6.50) reported improved numerical upper bounds $R_2(16) \lesssim 12.889266112$ (down from $12.890$) and $R_3(14) \lesssim 4.165849767$ (down from $4.168$) **[CITED]** [8, 9]. On June 13, 2025, T. Berthold (FICO Xpress) reported improved numerical upper bounds $\sqrt{4.165783989}$ (squared ratio $4.165783989$) for 3D $n = 14$ and $\sqrt{12.889246743}$ (squared ratio $12.889246743$) for 2D $n = 16$ **[CITED]** [10].
- **2026 global optimization and evolutionary benchmarks:**
  - T. Berthold, D. Kamp, G. Mexi, S. Pokutta, and I. Pólik (January 2026, `arXiv:2601.05943`, Table 1) reported squared-ratio numerical bounds rounded upward to 5 decimals: $4.16578$ for 3D $n = 14$ and $12.88924$ for 2D $n = 16$ **[CITED]** [11].
  - S. Liu et al. (EvoX, February 2026, `arXiv:2602.23413`) reported $4.16578$ for 3D $n = 14$ in Table 1 (5 decimals), and 2-decimal summary values $4.16\text{--}4.18$ (3D $n = 14$) and $12.89$ (2D $n = 16$) in Tables 2 and A5 **[CITED]** [12].
  - E. Friedman's online tables list M. Sun and E. Samanta (June 2026, $4.165+$ in 3D $n = 14$) and Ryan Chi and d/dx (September 2026, $12.889+$ in 2D $n = 16$) **[CITED]** [7].
  - On the live EinsteinArena 2D $n = 16$ leaderboard (`https://einsteinarena.com/problems/min-distance-ratio-2d`), Rank 1/2 entries by Together-AI and CHRONOS display `12.8892299` (7 decimals), corresponding to the full-precision IEEE-754 float64 value `12.889229907717521`; the companion Together AI GitHub README (`EinsteinArena-new-SOTA`) prints that same result rounded to 6 decimals as `12.889230` **[CITED]** [13].
  - In September 2026, F. Wu et al. (HeurEvo, `arXiv:2609.36303`, **Table A11 in Appendix A.3**; 2D $n = 16$ also in **Table 5, Section 4.2**) evaluated **AdaEvolve** (M. Cemri et al., February 2026, `arXiv:2602.20133`) alongside HeurEvo, reporting uncertified float64 values `4.1657834746` (3D $n = 14$) and `12.8892299077` (2D $n = 16$) for **AdaEvolve**, and `4.1657820926` (3D $n = 14$) and `12.8892291072` (2D $n = 16$) for **HeurEvo**, without published exact rational coordinates or formal proofs **[CITED]** [14]. Note that the 10-decimal ceiling certified in Lean below for 3D $n = 14$ (`4.1657834746`) matches the AdaEvolve value reported in Table A11.

The present work supplies complete, self-contained, zero-floating-point integer-lattice coordinates and standalone Lean 4.34.1 kernel proofs (`trustLevel = 0`) certifying exact rational upper bounds on both $R_d$ and $\rho_d = \sqrt{R_d}$ for 3D $n = 14$ and 2D $n = 16$.

---

## 2. Self-Contained Mathematical Reductions and Real-Analysis Bridge

### 2.1 Similarity Invariance and Exact Integer-Lattice Representation

For any Euclidean similarity $T(x) = \lambda Q x + t$ with $\lambda > 0$, $Q \in O(d)$, and $t \in \mathbb{R}^d$, every pairwise squared distance scales by $\lambda^2$:
$$\|T(P_i) - T(P_j)\|_2^2 \;=\; \lambda^2 \|P_i - P_j\|_2^2.$$
Consequently, $R_d(T(P)) = R_d(P)$ and $\rho_d(T(P)) = \rho_d(P)$. In particular, if $X_0, \dots, X_{n-1} \in \mathbb{Z}^d$ are distinct integer lattice vectors and $P_i = D^{-1} X_i$ for any positive scaling factor $D > 0$ (here $D = 10^{12}$ so that $d_{\max}(P) \approx 1$), then
$$d_{ij}^2(X) \;:=\; \sum_{r=1}^{d} (X_{i,r} - X_{j,r})^2 \;\in\; \mathbb{Z}_{>0}, \qquad R_d(P) \;=\; R_d(X) \;=\; \frac{\max_{0 \le i < j < n} d_{ij}^2(X)}{\min_{0 \le i < j < n} d_{ij}^2(X)} \;\in\; \mathbb{Q}_{>0}.$$
Evaluating $R_d(X)$ requires only exact integer subtraction, squaring, addition, and comparison — zero floating-point arithmetic and zero division rounding error.

### 2.2 Cross-Multiplied Ratio Sandwich and Unsquared Ratio Bridge

Let $\iota : \mathbb{Z} \hookrightarrow \mathbb{R}$ denote the canonical order-preserving ring embedding. For any $X_0, \dots, X_{n-1} \in \mathbb{Z}^d$ embedded in $\mathbb{R}^d$ via $\iota$:

**Proposition 2.1 (Cross-Multiplied Squared Ratio Sandwich — integer core `PROVED (Lean 4.34.1 kernel)` in `ratio_sandwich`; real embedding `PROVED (paper, elementary)` below).**  
Suppose integers $\mathrm{lo}, \mathrm{hi}, p, q \in \mathbb{Z}$ satisfy $0 < \mathrm{lo}$, $0 < p$, $0 < q$,
$$\mathrm{lo} \;\le\; d_{ij}^2(X) \;\le\; \mathrm{hi} \qquad \text{for all } 0 \le i < j < n,$$
and $\mathrm{hi} \cdot q < p \cdot \mathrm{lo}$. Then:
1. All $n$ points $X_0, \dots, X_{n-1}$ are pairwise distinct (since $d_{ij}^2(X) \ge \mathrm{lo} > 0 \implies X_i \ne X_j$).
2. For every two pairs $0 \le i < j < n$ and $0 \le u < v < n$,
   $$d_{ij}^2(X) \cdot q \;\le\; \mathrm{hi} \cdot q \;<\; p \cdot \mathrm{lo} \;\le\; p \cdot d_{uv}^2(X).$$
3. Applying $\iota : \mathbb{Z} \hookrightarrow \mathbb{R}$ and dividing by the strictly positive real number $\iota(q) \cdot \iota(d_{uv}^2(X)) > 0$, then taking the maximum over $(i, j)$ and minimum over $(u, v)$ (both finite sets of size $\binom{n}{2}$), gives
   $$R_d(n) \;\le\; R_d(X) \;\le\; \frac{\mathrm{hi}}{\mathrm{lo}} \;<\; \frac{p}{q}.$$

**Proposition 2.2 (Unsquared Distance Ratio Bridge — squared integer core `PROVED (Lean 4.34.1 kernel)` in `dist_*_sqrt_ub_sq`; square-root monotonicity `PROVED (paper, elementary)` below).**  
Suppose $p, q \in \mathbb{Z}_{>0}$ satisfy $\mathrm{hi} \cdot q^2 < p^2 \cdot \mathrm{lo}$ with $0 < \mathrm{lo} \le d_{ij}^2(X) \le \mathrm{hi}$ for all $0 \le i < j < n$. By Proposition 2.1,
$$\rho_d(X)^2 \;=\; R_d(X) \;\le\; \frac{\mathrm{hi}}{\mathrm{lo}} \;<\; \left(\frac{p}{q}\right)^2.$$
Since both $\rho_d(X) = \sqrt{R_d(X)} > 0$ and $p/q > 0$, strict monotonicity of $t \mapsto t^2$ on $\mathbb{R}_{>0}$ implies
$$\rho_d(n) \;\le\; \rho_d(X) \;=\; \frac{d_{\max}(X)}{d_{\min}(X)} \;<\; \frac{p}{q}.$$

### 2.3 Active-Set Contact-Graph Structure (`COMPUTED`)

The integer coordinates in Section 3 were obtained by numerical continuation and trust-region sequential linear programming followed by integer-lattice quantization at $D = 10^{12}$. Directly from the exact integer coordinates (verified deterministically by `scripts/verify_bundle.py`), the pairwise squared distances separate sharply into an active contact set within relative tolerance $\le 10^{-10}$ and a well-separated inactive bulk:

- **3D, $n = 14$ (`COMPUTED`):** $30$ pairs satisfy $(d_{ij}^2 - d_{\min}^2) \cdot 10^{10} \le d_{\min}^2$ (the next smallest pair lies at relative gap $1.174 \times 10^{-1}$ above $d_{\min}^2$) and $9$ pairs satisfy $(d_{\max}^2 - d_{ij}^2) \cdot 10^{10} \le d_{\max}^2$ (the next largest pair lies at relative gap $6.916 \times 10^{-2}$ below $d_{\max}^2$). That gives $39$ tight constraints across $dn - (d + \binom{d}{2} + 1) = 42 - 7 = 35$ intrinsic Euclidean-similarity degrees of freedom.
- **2D, $n = 16$ (`COMPUTED`):** $22$ pairs satisfy $(d_{ij}^2 - d_{\min}^2) \cdot 10^{10} \le d_{\min}^2$ (next relative gap $5.071 \times 10^{-2}$) and $8$ pairs satisfy $(d_{\max}^2 - d_{ij}^2) \cdot 10^{10} \le d_{\max}^2$ (next relative gap $2.227 \times 10^{-2}$). That gives $30$ tight constraints across $dn - (d + \binom{d}{2} + 1) = 32 - 4 = 28$ intrinsic Euclidean-similarity degrees of freedom.

---

## 3. Certified Exact Integer-Lattice Witnesses

### 3.1 Summary Table

All decimal upper bounds below are rounded strictly **UP** (outward-sound for minimization). Exact decimal expansions followed by $\ldots$ are exact floor truncations verified by integer arithmetic.

| Instance | Pairs $\binom{n}{2}$ | Active $(d_{\min}, d_{\max})$ (`COMPUTED`, $\le 10^{-10}$) | Exact Squared Ratio $R_d$ (`PROVED`) | Certified Upper Bound $R_d <$ (`PROVED`) | Certified Square-Root Bound $\rho_d <$ (`PROVED`) | Literature Benchmarks & 2026 Float64 Context (`CITED`) |
|---|---:|:---:|---:|---:|---:|---|
| **3D, $n = 14$** | $91$ | $(30, 9)$ | $4.165783474598557588\ldots$ | `4.1657834746` | `2.0410251039` | **2026 float64 context:** `4.1657834746` (AdaEvolve in Wu et al. Table A11 — matches our ceiling), `4.1657820926` (HeurEvo in Wu et al. Table A11, lower uncertified float64), `4.16578` (Berthold et al. Jan 2026 Table 1; EvoX Table 1), `4.16–4.18` (EvoX Tables 2/A5), `4.165+` (Sun–Samanta June 2026). **Secondary comparisons (strictly below):** `4.165783989` (Berthold / FICO June 2025, `-5.144014e-7`), `4.165849767` (Novikov/Georgiev 2025, `-6.629240e-5`), `4.168` (Cantrell 2009). |
| **2D, $n = 16$** | $120$ | $(22, 8)$ | $12.889229907789710010\ldots$ | `12.889229908` | `3.5901573654` | **2026 float64 context:** `12.889229907717521` (Together-AI/CHRONOS float64 on EinsteinArena, displayed `12.8892299` live and `12.889230` in Together AI GitHub README, `-7.22e-11` tighter in float64), `12.8892299077` (AdaEvolve in Wu et al. Table A11/Table 5), `12.8892291072` (HeurEvo in Wu et al. Table A11/Table 5, lower uncertified float64), `12.89` (EvoX Tables 2/A5), `12.889+` (Chi & d/dx Sept 2026). **Secondary comparisons (strictly below):** `12.88924` (Berthold et al. Jan 2026 Table 1, `-1.009221e-5`), `12.889246743` (Berthold / FICO June 2025, `-1.683521e-5`), `12.889266112` (Novikov/Georgiev 2025, `-3.620421e-5`), `12.890` (Cantrell 2009). |

### 3.2 Exact Integer Witness in $\mathbb{Z}^3$ ($n = 14$, scale $D = 10^{12}$)

| Index | $x_i$ | $y_i$ | $z_i$ |
|---:|---:|---:|---:|
| $0$ | `0` | `0` | `0` |
| $1$ | `-331722030807` | `370997564685` | `143347213318` |
| $2$ | `-133510007162` | `273787698359` | `-383752859096` |
| $3$ | `-144359492058` | `-211519228286` | `-450163387460` |
| $4$ | `16016005874` | `203766541102` | `445279201101` |
| $5$ | `502818556773` | `233992824813` | `-70926093832` |
| $6$ | `-360134211292` | `-84633729936` | `321234126867` |
| $7$ | `323673685204` | `-72789462987` | `-408331822195` |
| $8$ | `-252447724618` | `-419434844835` | `-19885671297` |
| $9$ | `103615493327` | `514979769748` | `-29283164529` |
| $10$ | `234032061740` | `-423321813875` | `-77964855062` |
| $11$ | `415597390644` | `-49942632801` | `318719907993` |
| $12$ | `41063857627` | `-361919179048` | `368178475369` |
| $13$ | `-466706150422` | `1808535427` | `-149107280196` |

- **[PROVED (Lean 4.34.1 kernel)]** Minimum squared distance (attained at pair $(7, 10)$, Lean `pts3d14_lo_attained`):
  $$d_{\min}^2 = 240{,}050{,}882{,}648{,}986{,}211{,}987{,}529 > 0.$$
- **[PROVED (Lean 4.34.1 kernel)]** Maximum squared distance (attained at pair $(3, 4)$, Lean `pts3d14_hi_attained`):
  $$d_{\max}^2 = 1{,}000{,}000{,}000{,}001{,}944{,}382{,}221{,}889, \qquad \gcd(d_{\max}^2, d_{\min}^2) = 1.$$
- **[PROVED (Lean 4.34.1 kernel)]** Exact squared ratio $d_{\max}^2 / d_{\min}^2 = 4.165783474598557588\ldots < 41657834746 / 10^{10} = 4.1657834746$ (Lean `dist_3d_14_certified_ub`).
- **[PROVED (Lean 4.34.1 kernel + Proposition 2.2)]** Exact square-root ratio $d_{\max} / d_{\min} = 2.041025103862898984\ldots < 20410251039 / 10^{10} = 2.0410251039$ (Lean `dist_3d_14_sqrt_ub_sq` + elementary paper bridge Proposition 2.2).

### 3.3 Exact Integer Witness in $\mathbb{Z}^2$ ($n = 16$, scale $D = 10^{12}$)

| Index | $x_i$ | $y_i$ |
|---:|---:|---:|
| $0$ | `0` | `0` |
| $1$ | `298836496808` | `954304326814` |
| $2$ | `313137363669` | `676132366770` |
| $3$ | `274813303391` | `-45407074631` |
| $4$ | `-192696202516` | `732880387435` |
| $5$ | `697211116801` | `276739002526` |
| $6$ | `484443037493` | `456499672794` |
| $7$ | `24243401677` | `907584028725` |
| $8$ | `47601187193` | `592021171739` |
| $9$ | `536874650099` | `48975152029` |
| $10$ | `324106570792` | `228735822298` |
| $11$ | `58844938137` | `313708879139` |
| $12$ | `-273261095527` | `466246833355` |
| $13$ | `550464823366` | `834858358188` |
| $14$ | `-194951732948` | `198942142262` |
| $15$ | `716207060739` | `610997542282` |

- **[PROVED (Lean 4.34.1 kernel)]** Minimum squared distance (attained at pair $(6, 10)$, Lean `pts2d16_lo_attained`):
  $$d_{\min}^2 = 77{,}584{,}154{,}146{,}925{,}121{,}269{,}417 > 0.$$
- **[PROVED (Lean 4.34.1 kernel)]** Maximum squared distance (attained at pair $(4, 9)$, Lean `pts2d16_hi_attained`):
  $$d_{\max}^2 = 1{,}000{,}000{,}000{,}001{,}114{,}328{,}323{,}061, \qquad \gcd(d_{\max}^2, d_{\min}^2) = 1.$$
- **[PROVED (Lean 4.34.1 kernel)]** Exact squared ratio $d_{\max}^2 / d_{\min}^2 = 12.889229907789710010\ldots < 12889229908 / 10^9 = 12.889229908$ (Lean `dist_2d_16_certified_ub`).
- **[PROVED (Lean 4.34.1 kernel + Proposition 2.2)]** Exact square-root ratio $d_{\max} / d_{\min} = 3.590157365323936606\ldots < 35901573654 / 10^{10} = 3.5901573654$ (Lean `dist_2d_16_sqrt_ub_sq` + elementary paper bridge Proposition 2.2).

---

## 4. Standalone Zero-Mathlib Lean 4.34.1 Certification (`trustLevel = 0`) and Evidence Ledger

`lean/MinMaxDistanceRatioCertified.lean` certifies both witnesses inside core Lean 4.34.1 (zero Mathlib, zero `sorry`, zero warnings, zero `native_decide`):

- **General lemmas (`PROVED (Lean 4.34.1 kernel)`):** `ratio_sandwich` (exact cross-multiplied integer sandwich), `listAll_sound`, and `allPairsCheck_sound` (soundness bridges lifting the pairwise boolean checker to quantified bounds over all $0 \le i < j < n$).
- **3D $n = 14$ theorems (`PROVED (Lean 4.34.1 kernel)`):** `pts3d14_len`, `lo3d14_pos`, `pts3d14_distinct`, `pts3d14_bounds`, `pts3d14_lo_attained`, `pts3d14_hi_attained`, `dist_3d_14_certified_ub`, `dist_3d_14_sqrt_ub_sq`, `dist_3d_14_lt_4_165783989`, `dist_3d_14_lt_4_165849767`.
- **2D $n = 16$ theorems (`PROVED (Lean 4.34.1 kernel)`):** `pts2d16_len`, `lo2d16_pos`, `pts2d16_distinct`, `pts2d16_bounds`, `pts2d16_lo_attained`, `pts2d16_hi_attained`, `dist_2d_16_certified_ub`, `dist_2d_16_sqrt_ub_sq`, `dist_2d_16_lt_12_889230` (auxiliary rational check against the 6-decimal rounded Together AI GitHub README display, NOT an improvement over the underlying live leaderboard value `12.8892299` / float64 `12.889229907717521`), `dist_2d_16_lt_12_88924`, `dist_2d_16_lt_12_889246743`, `dist_2d_16_lt_12_889266112`.
- **Kernel replay (`PROVED (Lean 4.34.1 kernel)`):** `lean/CheckReplay.lean` imports `MinMaxDistanceRatioCertified` at `trustLevel = 0`, replays all `108` module constants through `Lean.Kernel.Environment.replay`, and checks all `25/25` target declarations enforce axioms strictly within `[propext]` (**`0` `Classical.choice`**, **`0` `Quot.sound`**, `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `0` `Lean.trustCompiler`).
- **Paired negative controls (`PROVED` / `COMPUTED`):**
  - `lean/MinMaxDistanceRatioCertified_planted_fail.lean` tests `4/4` tightened bounds (`4.1657834745`, `2.0410251038`, `12.889229907`, `3.5901573653` — each 1 ULP below the certified ceiling); every theorem is refuted by kernel `decide` (`exit = 1`).
  - `scripts/verify_bundle.py` tests `6/6` real Python planted negative controls (recomputed-derived-field coordinate perturbations on `pts3d14` and `pts2d16`, duplicate point collapse, tampered `dmin_sq`, tightened squared UB, and tightened square-root UB), confirming every fault triggers the exact intended `VerificationError` even under `python -O -I`.

### Evidence Ledger

| Claim | Evidence Status | Verification Source |
|---|---|---|
| Exact integer pairwise bounds, distinctness, attainment, and cross-multiplied inequalities for `pts3d14` ($R_3 < 4.1657834746$, $\rho_3^2 < 2.0410251039^2$) and `pts2d16` ($R_2 < 12.889229908$, $\rho_2^2 < 3.5901573654^2$) | **`PROVED (Lean 4.34.1 kernel)`** | `lean/MinMaxDistanceRatioCertified.lean` + `lean/CheckReplay.lean` (`trustLevel = 0`, `108` constants, `25/25` targets, axioms $\subseteq [\text{propext}]$, `0 Classical.choice`, `0 Quot.sound`) |
| Real-number Euclidean embedding $\mathbb{Z}^d \hookrightarrow \mathbb{R}^d$ and square-root monotonicity bridge ($\rho_3 < 2.0410251039$, $\rho_2 < 3.5901573654$) | **`PROVED (paper, elementary)`** | Section 2.1–2.2 (Propositions 2.1–2.2; not formalized inside Lean) |
| Active-set contact counts $(30, 9)$ in 3D $n = 14$ and $(22, 8)$ in 2D $n = 16$ at relative tolerance $\le 10^{-10}$, plus `6/6` Python planted negative controls and JSON/Lean/Manuscript coordinate parity | **`COMPUTED`** | `scripts/verify_bundle.py` (exact integer arithmetic, zero floats, safe under `python -O -I`) |
| Historical and 2025–2026 literature bounds (`4.168`, `4.165849767`, `4.165783989`, `4.16578`, `4.16–4.18`, `4.1657834746`, `4.1657820926`; `12.890`, `12.889266112`, `12.889246743`, `12.88924`, `12.89`, `12.889230`, `12.8892299`, `12.889229907717521`, `12.8892299077`, `12.8892291072`) | **`CITED`** | References [1–14] |
| Exact global optima $R_3(14)$, $R_2(16)$, and formal certification strictly below `4.1657834746` or `12.889229908` | **`OPEN`** | Section 5 |

---

## 5. Open Questions (`OPEN`)

1. **[OPEN]** Determining the exact optimal values $R_3(14)$ and $R_2(16)$ (and proving global optimality over all contact-graph topologies).
2. **[OPEN]** Constructing and kernel-certifying an exact rational or integer-lattice witness for 3D $n = 14$ strictly below `4.1657834746` (which matches the uncertified float64 AdaEvolve value in Wu et al. 2026, Table A11 [14]), including determining whether uncertified floating-point reports such as `4.1657820926` (HeurEvo, Wu et al. 2026, Table A11 [14]) correspond to a valid strictly feasible point configuration in exact arithmetic.
3. **[OPEN]** Constructing and kernel-certifying a higher-scale integer-lattice witness for 2D $n = 16$ strictly below the full-precision EinsteinArena float64 mark `12.889229907717521` [13] and the AdaEvolve mark `12.8892299077` [14], and determining whether a strictly better topology exists below the HeurEvo float64 report `12.8892291072` (Wu et al. 2026, Table A11 and Table 5 [14]).

---

## 6. Reproducibility and Offline Verification

From inside the unzipped `gcy-p18-distance-ratio-3d14-2d16-v1/` folder, run:

```bash
python -I scripts/verify_bundle.py
```

*(Requirements: Python 3.10+ standard library only and Lean `4.34.1` on `PATH`, in `~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/`, or passed via `--lean /path/to/lean`. All Python checks raise explicit `VerificationError` rather than `assert`, so running `python -O -I scripts/verify_bundle.py` enforces every check identically.)*

Expected final output line: `ALL_BUNDLE_CHECKS_PASSED` (exit code `0`).

---

## 7. References (Shoulders of Giants)

1. P. Bateman and P. Erdős (1951), *Geometrical Extrema Suggested by a Lemma of Besicovitch*, The American Mathematical Monthly, Vol. 58, No. 5, pp. 306–314. DOI: `10.2307/2307717` / `10.1080/00029890.1951.11999682`.
2. A. Bezdek and F. Fodor (1999), *Minimal Diameter of Certain Sets in the Plane*, Journal of Combinatorial Theory, Series A, Vol. 85, No. 1, pp. 105–111. DOI: `10.1006/jcta.1998.2889`.
3. A. Schürmann (2002), *On Extremal Finite Packings*, Discrete & Computational Geometry, Vol. 28, No. 3, pp. 389–403. DOI: `10.1007/s00454-002-0747-6`.
4. P. Brass, W. O. J. Moser, and J. Pach (2005), *Research Problems in Discrete Geometry*, Springer, New York. ISBN `978-0-387-23815-9`, DOI: `10.1007/0-387-29929-7`.
5. C. Audet, X. Fournier, P. Hansen, and F. Messine (2010), *A note on diameters of point sets*, Optimization Letters, Vol. 4, No. 4, pp. 585–595 (SpringerLink publisher pagination; preprint GERAD G-2009-85). DOI: `10.1007/s11590-010-0185-y`.
6. I. Rechenberg (2006), planar min-to-max distance ratio constructions (including $n = 12$, $R_2(12) \le 5 + 2\sqrt{3} \approx 8.464+$, and $n = 27$, $R_2(27) \le 23.083+$), compiled in E. Friedman's online compendium [7] (`https://erich-friedman.github.io/packing/maxmin/`, accessed 2026-11-26).
7. E. Friedman (online compendium, accessed 2026-11-26), *Minimizing the Ratio of Maximum to Minimum Distance* (`https://erich-friedman.github.io/packing/maxmin/`, compiling D. Cantrell February 2009 `12.890` and Ryan Chi & d/dx September 2026 `12.889+`) and *Minimizing the Ratio of Maximum to Minimum Distance in 3 Dimensions* (`https://erich-friedman.github.io/packing/maxmin3/`, compiling D. Cantrell March 2009 `4.168` and M. Sun & E. Samanta June 2026 `4.165+`).
8. A. Novikov, N. Vũ, M. Eisenberger, E. Dupont, P.-S. Huang, A. Z. Wagner, S. Shirobokov, B. Kozlovskii, F. J. R. Ruiz, A. Mehrabian, M. P. Kumar, A. See, S. Chaudhuri, G. Holland, A. Davies, S. Nowozin, P. Kohli, and M. Balog (2025), *AlphaEvolve: A coding agent for scientific and algorithmic discovery*, `arXiv:2506.13131` (Appendix B.8, reporting $12.889266112$ in 2D $n = 16$ and $4.165849767$ in 3D $n = 14$).
9. B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025), *Mathematical exploration and discovery at scale*, `arXiv:2511.02864` (Section 6.30, Problem 6.50: *Max to min ratios*, reporting $12.889266112$ in 2D $n = 16$ and $4.165849767$ in 3D $n = 14$).
10. T. Berthold (June 13, 2025), *Best Global Optimization Solver* (FICO Blog, `https://www.fico.com/blogs/best-global-optimization-solver`, accessed 2026-11-26; reporting $\sqrt{4.165783989}$ for 3D $n = 14$ and $\sqrt{12.889246743}$ for 2D $n = 16$).
11. T. Berthold, D. Kamp, G. Mexi, S. Pokutta, and I. Pólik (2026), *Global Optimization for Combinatorial Geometry Problems Revisited in the Era of LLMs*, `arXiv:2601.05943` (Table 1, reporting squared ratios rounded upward to 5 decimals: $12.88924$ for 2D $n = 16$ and $4.16578$ for 3D $n = 14$).
12. S. Liu, S. Agarwal, M. Maheswaran, M. Cemri, Z. Li, Q. Mang, A. Naren, E. Boneh, A. Cheng, M. Z. Pan, A. Du, K. Keutzer, A. Cheung, A. G. Dimakis, K. Sen, M. Zaharia, and I. Stoica (2026), *EvoX: Meta-Evolution for Automated Discovery*, `arXiv:2602.23413` (Table 1 reporting `4.16578` for 3D $n = 14$; Tables 2 and A5 reporting 2-decimal summaries `4.16–4.18` for 3D $n = 14$ and `12.89` for 2D $n = 16$).
13. EinsteinArena (2026), *Min Distance Ratio (2D, $n = 16$)* live benchmark (`https://einsteinarena.com/problems/min-distance-ratio-2d`, accessed 2026-11-26; Rank 1/2 Together-AI and CHRONOS displaying `12.8892299` on the live leaderboard with full-precision float64 `12.889229907717521`) and Together AI companion repository README (`https://github.com/togethercomputer/EinsteinArena-new-SOTA`, accessed 2026-11-26; 6-decimal rounded table entry `12.889230`).
14. F. Wu, H. Barbalho, K. Mellou, M. Molinaro, J. Gao, I. Menache, X. Zhang, and S. Li (2026), *HeurEvo: Agentic Evolution of Hybrid Solver-Augmented Heuristics for Time-Critical Mathematical Optimization*, `arXiv:2609.36303` (Table A11 in Appendix A.3, with 2D $n = 16$ also in Table 5, Section 4.2: reporting AdaEvolve — M. Cemri et al., 2026, `arXiv:2602.20133` — uncertified float64 values `4.1657834746` in 3D $n = 14$ and `12.8892299077` in 2D $n = 16$, alongside HeurEvo uncertified float64 objectives `4.1657820926` in 3D $n = 14$ and `12.8892291072` in 2D $n = 16$).
