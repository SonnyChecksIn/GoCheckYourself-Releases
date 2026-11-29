# PR-#330-Free Certified Upper Bound Below 0.2518731 and Multi-Lattice Sixth-Polynomial Exclusion Evidence for the Zhang-Zagier Height Essential Minimum

- **Author:** Sonny
- **Series / Deposit ID:** `gcy-p81-zhang-zagier-82a-upper-v1` (GCY-2 Standard)
- **AMS / MSC Classification:** `11R06`, `11G50`, `11Y40`, `65G20`, `03B35`
- **Problem Context:** Problem `82a` (`constants/82a.md`) in `teorth/optimizationproblems`, continuing `gcy-p77-zhang-zagier-82a-v1` (`10.5281/zenodo.24638084`) [17] and `gcy-p79-zhang-zagier-limit-v1` (`10.5281/zenodo.24640795`) [18]
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

---

## Abstract

Let $C_{82a} := \liminf_{\alpha \in \overline{\mathbb{Q}}\setminus\{0,1\}} \bigl(h(\alpha) + h(1-\alpha)\bigr)$ denote the essential minimum of the Zhang-Zagier height, where $h$ is the absolute logarithmic Weil height and $T(z) = z(1 - z) = w$ projects algebraic numbers into the $w$-plane. Continuing our prior deposits `gcy-p77-zhang-zagier-82a-v1` (`10.5281/zenodo.24638084`, certifying $999{,}329 / 4{,}000{,}000 = 0.24983225 \le C_{82a} \le 0.253383$) and `gcy-p79-zhang-zagier-limit-v1` (`10.5281/zenodo.24640795`, certifying the unconditional five-polynomial ceiling $V_5 \le 0.249834913651 < 1/4$), this deposit establishes two complementary results:

1. **Certified PR-#330-Free Upper Bound Below `0.2518731` (`PROVED` + `COMPUTED (384-bit FLINT/Arb)` + `PAPER PROOF (UNREFEREED)` + `CITED`):** Using five newly constructed monic irreducible degree-`112` denominators $R_1, \dots, R_5 \in \mathbb{Z}[w]$ (every factor proved irreducible over $\mathbb{Z}[w]$ with exact unit resultants $|\operatorname{Res}(R_j, Q_k)| = 1$ for $k \in \{1, 2, 4, 5\}$ and leading factor height $h_Z(R_1) \in [0.25184730019599940,\, 0.25184730019599944]$) paired with `19` coprime integer numerators (`95/95` exact pairs $\gcd(S_i, R_j) = 1$, total degree $D = 999{,}999{,}952$, $\deg A / D \approx 0.91180820 < 1$), Doche's limit-point construction certified in 384-bit FLINT/Arb (`3,302` dyadic panels, `max_depth = 13`, `0` singularity panels) yields
   $$C_{82a} \;\le\; 0.25187302438384557 \;<\; \frac{2{,}518{,}731}{10{,}000{,}000} \;=\; 0.2518731.$$
   Measured from the headline rational bound `2518731/10000000 = 0.2518731`, this improves upon open pull request `#330` (`0.2519694759*`, as of 20 Nov 2026) [15] by `9.63759e-5` (strictly more than `96 / 1,000,000`), upon `gcy-p77` (`0.253383`) [17] by `1.5099e-3`, and upon merged `[Pin26]` (`0.2534449`) [14] by `1.5718e-3`. Measured from the 384-bit Arb bound `0.25187302438384557`, the corresponding margins are at least `9.64515e-5` against PR `#330`, `1.50997e-3` against `gcy-p77` headline (`1.50976e-3` against its calibrated Arb replay `0.25338279`), and `1.57187e-3` against `[Pin26]` headline (`1.57167e-3` against its calibrated Arb replay `0.25344470`). An exact provenance audit confirms **`0`** shared polynomials beyond the classical five active polynomials $Q_1, \dots, Q_5$ with open PR `#330`, and **`0`** shared denominators with `[Pin26]` (one independently rediscovered degree-`16` numerator `P1_0_d16` coincides mathematically with `[Pin26]`'s degree-`16` denominator `P9`). Combined with the certified lower bound from `gcy-p77`, the certified bracket narrows to
   $$0.24983225 \;=\; \frac{999{,}329}{4{,}000{,}000} \;\le\; C_{82a} \;\le\; \frac{2{,}518{,}731}{10{,}000{,}000} \;=\; 0.2518731, \qquad \text{width} = \frac{81{,}634}{40{,}000{,}000} = 0.00204085.$$
2. **Multi-Lattice Sixth-Polynomial Negative Search (`COMPUTED`):** Closing the $\mathbb{Z}[z]$-lattice, unimodular-basis, integral-CRT, and Dirichlet-unit CVP blind spots of `gcy-p79` Prong D across `125,911` factored integer vectors up to degree `56` (passing `4/4` blind positive-control rediscoveries of $Q_4$ and $Q_5$ in both $\mathbb{Z}[w]$ and $\mathbb{Z}[z]$) yields **`0` violating irreducible polynomials** ($\int \log|Q|\,d\tau_5^* < -10^{-7}$). The `1/4 = 0.25` lower-bound barrier remains strictly **`OPEN`**.

The certificate's structural specification (degrees, multiplicities, monicity flags, and exact degree slack $\deg A < D$), three exact integral Bézout identities in $\mathbb{Z}[w]$, monicity/primitivity/distinctness of $Q_1, \dots, Q_5, P_{16}$, scaled-complex symmetries, and rational ordering inequalities on input rational literals are mechanized in a standalone zero-Mathlib Lean `4.34.1` module (`lean/ZhangZagierLLLCertified.lean`, `183` kernel constants, `16/16` pinned target types, `123/123` pinned local helper definitions, `trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `8/8` planted Lean negative controls refuted by kernel `decide`). Exact $\mathbb{Q}[w]$ coprimality (`95/95`), exact unit resultants, $\mathbb{Z}[w]$ irreducibility, and 384-bit ball-arithmetic certification are verified separately by a zero-AST-`assert`, zero-write offline verifier (`scripts/verify_bundle.py`) supporting both zero-install pure-Python stdlib (`--exact-stdlib`) and full 384-bit FLINT/Arb plus Lean `4.34.1` replay.

---

## 1. Scope, Claim Taxonomy, Root Integrity Anchor, and Formal-to-Informal Bridge

### 1.1 Problem Definition and Evidence Taxonomy

For an algebraic number $\alpha \in \overline{\mathbb{Q}} \setminus \{0, 1\}$, the Zhang-Zagier height is $h_Z(\alpha) := h(\alpha) + h(1 - \alpha)$, where $h$ is the absolute logarithmic Weil height [1, 2, 3]. Because $h_Z(\alpha) = h_Z(1 - \alpha) = h_Z(\bar{\alpha})$, the height descends through the quadratic map $T(z) = z(1 - z) = w$, with the exact Mahler measure of a primitive irreducible $P(w) \in \mathbb{Z}[w]$ lifted via $P(T(z))$ satisfying $h_Z(\alpha) = \log M(P \circ T) / \deg P$ for every root $\alpha$ of $P \circ T$ [3, 7, 8]. The essential minimum is
$$C_{82a} := \liminf_{\alpha \in \overline{\mathbb{Q}} \setminus \{0, 1\}} h_Z(\alpha).$$

Every claim in this deposit carries an explicit evidence label:

- **`PROVED`:** Checked mechanically by the standalone zero-Mathlib Lean `4.34.1` kernel (`lean/ZhangZagierLLLCertified.lean`, replayed via `lean/CheckReplay.lean` at `trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 native_decide`).
- **`COMPUTED`:** Verified offline by deterministic Python computation in `scripts/verify_bundle.py`, separating zero-install pure-Python standard library arithmetic (`--exact-stdlib`) from live 384-bit strictly outward-rounded FLINT/Arb ball arithmetic (`python-flint 0.9.0`), as well as the recorded Phase 1 lattice search ledgers (`data/phase1_deep_lll_results.json`, `data/phase1_dirichlet_cvp_results.json`).
- **`PAPER PROOF (UNREFEREED)`:** Self-contained written mathematical deduction presented in this manuscript (not mechanized inside Lean and not yet peer-reviewed by an external journal referee).
- **`CONDITIONAL` / `CITED`:** Statements combining our certified computations and written proofs with external literature results (Doche [7, 8], Zagier [3], Smyth [4, 5], Rhin-Smyth [6], Pritsker [9], Aguirre-Peral-Serre [10], Flammang [11], Smith [12], Burgos Gil-Menares-Qu-Sombra [13], `[Pin26]` [14], open PR `#330` [15], `gcy-p77` [17], and `gcy-p79` [18]).
- **`OPEN`:** Mathematical problems and engineering boundaries explicitly not resolved by this deposit.

### 1.2 Root Cryptographic Integrity Anchor

The published archive `gcy-p81-zhang-zagier-82a-upper-v1.zip` SHA-256 digest is the **root cryptographic integrity anchor** for this deposit. Every non-checksum member inside the archive is listed 1-to-1 in `SHA256SUMS.txt` (and catalogued with exact byte counts and digests in `MANIFEST.json`), and Stage 0 of `scripts/verify_bundle.py` enforces exact directory structure, zero stray files, and 100% SHA-256 parity before any mathematical verification runs. Any modification to a single byte of any payload file breaks both `SHA256SUMS.txt` and the published archive SHA-256 anchor.

### 1.3 Formal-to-Informal Bridge and Non-Goals

To prevent any confusion between what Lean `4.34.1` proves and what 384-bit FLINT/Arb or written prose establishes, the exact trust boundary is itemized below:

| Component | Exact Mathematical Scope | Evidence Tag | Verified By |
|---|---|---|---|
| Scaled-complex symmetries of $T(z) = z(1-z)$, fundamental domain reduction, resultant lower bound $|r| \ge 1$ for $r \neq 0$, rational ordering transitivity, and Doche degree margin | `T_sym_one_minus`, `T_sym_conj`, `norm_swap_one_minus`, `norm_conj_invariant`, `fundamental_domain_valid`, `nonzero_int_resultant_ge_one`, `doche_degree_margin`, `qLt_trans` | **`PROVED`** | Standalone zero-Mathlib Lean `4.34.1` (`CheckReplay.lean`, `trustLevel = 0`) |
| Exact integral Bézout identities in $\mathbb{Z}[w]$ proving $\mathbb{Z}[w]/(Q_1 Q_2 Q_4 Q_5)$ splits integrally over $\mathbb{Z}$, plus monicity/primitivity/distinctness of $Q_1, \dots, Q_5, P_{16}$ | `bezout_Q1_Q2_exact`, `bezout_Q12_Q4_exact`, `bezout_M6_Q5_exact`, `active_and_runnerup_monic_distinct` | **`PROVED`** | Standalone zero-Mathlib Lean `4.34.1` (exact integer polynomial arithmetic, `[]` / `[propext]`) |
| Structural validity, exact degree $D = 999{,}999{,}952$, exact numerator degree slack $\deg A < D$, and rational ordering of target `2518731/10000000` vs `1/4`, PR `#330`, `gcy-p77`, `[Pin26]`, and bracket width `81634/40000000` | `upper_zz_lll_structural_valid`, `upper_zz_lll_degrees_exact`, `upper_zz_lll_beats_pr330_gcy_p77_pin26`, `upper_zz_lll_margin_and_bracket_width` *(Note: `2518731/10000000` is an input rational literal inside Lean; its analytic validity as an upper bound on $C_{82a}$ comes from 384-bit Arb + Doche's theorem, NOT from Lean)* | **`PROVED`** (arithmetic & structural spec) | Standalone zero-Mathlib Lean `4.34.1` + verbatim Lean-to-JSON integer parity check (Stage 2 of `scripts/verify_bundle.py`) |
| Exact `95/95` coprimality $\gcd(S_i, R_j) = 1$ in $\mathbb{Q}[w]$, exact unit resultants $|\operatorname{Res}(R_j, Q_k)| = 1$ ($k \in \{1, 2, 4, 5\}$), exact `Fraction` degree budget, strict outward-rounding receipt audit, Phase 1 ledger audit, and 9 stdlib planted negative controls | Full exact integer/rational verification with zero third-party packages | **`COMPUTED` (pure Python 3 stdlib)** | `scripts/verify_bundle.py --exact-stdlib --skip-lean` (Stages 0-4) |
| Exact irreducibility over $\mathbb{Z}[w]$ of all 5 deg-`112` denominators, 384-bit Arb branch-cut-safe root isolation (`1,120` lifted $z$-roots), Mahler measure `<= 0.25186696286224464`, gap-free `3,302`-panel dyadic integration (`0` singularity panels) `<= 6.061521600962026e-6`, total `<= 0.25187302438384557 < 2518731/10000000`, plus 4 Arb planted controls | Complete analytic ball-arithmetic certification of Doche's bound | **`COMPUTED` (384-bit FLINT/Arb)** | `scripts/verify_bundle.py` (Stage 5, `python-flint 0.9.0`) |
| Deduction that $C_{82a} \le B_{\mathrm{upper}}$ from Doche's prime-sequence rational-function construction and Taylor-panel quadrature error inequalities | Section 2.1 and Section 3.2 | **`PAPER PROOF (UNREFEREED)`** + **`CITED`** [7, 8, 14] | Written proof in this manuscript (not formalized in Lean) |
| Phase 1 multi-lattice sixth-polynomial search (`4/4` positive controls, `125,911` factored vectors across 4 lattice families, `0` violators) | Section 4 and `data/phase1_*.json` | **`COMPUTED`** | Recorded search ledgers verified in Stage 1 of `scripts/verify_bundle.py` |
| Lower bound $C_{82a} \ge 999{,}329/4{,}000{,}000 = 0.24983225$ and 5-polynomial ceiling $V_5 \le 0.249834913651 < 1/4$ | Bracket lower endpoint and obstruction context | **`CITED`** [17, 18] | Certified in companion Zenodo deposits `10.5281/zenodo.24638084` (`gcy-p77`) and `10.5281/zenodo.24640795` (`gcy-p79`) |

### 1.4 Explicitly `OPEN` Walls (Non-Goals)

The following items remain strictly **`OPEN`** and are explicit non-goals of this deposit:

1. **Crossing `1/4 = 0.25` from below for $C_{82a}$ (`OPEN`):** Our Phase 1 multi-lattice search found zero sixth violating auxiliary polynomials against $\mu_5^*$. Because `gcy-p79` [18] proved the continuous five-polynomial ceiling $V_5 \le 0.249834913651 < 1/4$, the certified lower bound remains `999,329 / 4,000,000 = 0.24983225` (`gcy-p77` [17]). Whether $C_{82a} > 1/4$ or $C_{82a} \le 1/4$ remains `OPEN`.
2. **Existence or non-existence of a sixth violating polynomial (`OPEN`):** Finding `0` violators across `125,911` lattice vectors up to degree `56` (and across our five degree-`112` denominators) provides strong computational evidence (`COMPUTED`) consistent with `gcy-p79` Theorem B2, not a proof that no higher-degree violating polynomial exists.
3. **Exact value of $C_{82a}$ (`OPEN`):** The certified bracket `[0.24983225, 0.2518731]` has width `0.00204085`; narrowing it further on either side remains `OPEN`.
4. **Full Lean mechanization of analytic bounds and external peer review (`OPEN`):** Formalizing Jensen's formula, FLINT/Arb complex ball arithmetic, and Doche's limit-point proof inside Lean/Mathlib, as well as independent specialist peer review, remain `OPEN`.

---

## 2. Mathematical Background and Doche's Limit-Point Construction

### 2.1 Historical Context (`CITED` [1-18])

Zhang [1, 2] established positivity of the essential minimum $C_{82a} > 0$ using Arakelov geometry on arithmetic surfaces and varieties. Zagier [3] gave an elementary auxiliary-polynomial proof yielding $C_{82a} \ge \frac{1}{2}\log\bigl((1 + \sqrt{5})/2\bigr) = 0.2406059\dots$ and studied small algebraic points near $0$ and $1$. Auxiliary-function lower bounds for heights and Mahler measures build directly on the methods of Smyth [4, 5], Rhin and Smyth [6], Doche [7, 8], Pritsker [9], Aguirre, Peral, and Serre [10], and Flammang [11], who improved the lower bound to $0.24874$. Recent work by Smith [12] and Burgos Gil, Menares, Qu, and Sombra [13] connected $C_{82a}$ directly to infinite-dimensional linear programming and logarithmic equilibrium potential theory.

On the upper-bound side, Dresden [16] gave $C_{82a} \le 0.39679$, and Doche [7, 8] introduced the rational-function perturbation construction that generates infinite sequences of algebraic numbers whose heights converge to an explicit integral upper bound. Recent benchmark upper-bound certificates on `teorth/optimizationproblems` Problem `82a` include Grinsztajn (`[Gri26]`), Épi (`[Epi26]`), Pinho (`[Pin26]`, $0.2534449$, independently replayed by Toledo `[T2026c]`) [14], our prior PR-#330-free deposit `gcy-p77` ($0.253383$) [17], and Pinho's open PR `#330` (`0.2519694759*`, as of 20 Nov 2026, building on Patankar PR `#280`) [15].

### 2.2 Analytic Bridge: Doche's Limit-Point Bound (`PAPER PROOF (UNREFEREED)` + `CITED` [8, 14])

Let $Q(w) = \prod_{j=1}^r R_j(w)^{m_j} \in \mathbb{Z}[w]$ be a monic integer polynomial of degree $D = \sum_{j=1}^r m_j \deg R_j$ ($m_j \in \mathbb{Z}_{>0}$) and let $A(w) = \prod_{i=1}^s S_i(w)^{q_i}$ ($S_i \in \mathbb{Z}[w] \setminus \{0\}$, $q_i \in \mathbb{Q}_{>0}$) satisfy:
- **(H1)** Every denominator factor $R_j(w) \in \mathbb{Z}[w]$ is monic (`lc == 1`) with $\deg R_j \ge 1$ and $m_j \in \mathbb{Z}_{>0}$;
- **(H2)** Strict degree condition $\deg A := \sum_{i=1}^s q_i \deg S_i < D$;
- **(H3)** Exact coprimality $\gcd(S_i, R_j) = 1$ in $\mathbb{Q}[w]$ for every pair $(i, j) \in \{1, \dots, s\} \times \{1, \dots, r\}$.

Choose a common positive integer denominator $b \in \mathbb{Z}_{>0}$ such that $b q_i \in \mathbb{Z}_{>0}$ for all $i$, and define the lifted integer polynomials $U(z) := \prod_{i=1}^s S_i(T(z))^{b q_i}$ and $W(z) := Q(T(z))^b$ in $\mathbb{Z}[z]$. Since $T(z) = z(1 - z) = -z^2 + z$, the leading coefficient of $W(z)$ is $(-1)^{b D} = \pm 1$, $\deg W = 2 b D$, $\deg U = 2 b \deg A < 2 b D$, and $\gcd(U, W) = 1$ in $\mathbb{Q}[z]$ by (H3).

Following Doche [8, eq. (9)] and the prime-sequence formulation in `[Pin26]` [14], consider for each rational prime $p$ the symmetric integer polynomial
$$G_p(z) := \frac{U(z)^p - W(z)^p}{U(z) - W(z)} = \sum_{k=0}^{p-1} U(z)^k W(z)^{p-1-k} \in \mathbb{Z}[z].$$
Because $\deg U < \deg W$, the polynomial $G_p(z)$ has degree $2 b D (p - 1)$ and leading coefficient $\pm 1$. Because $G_p(1 - z) = G_p(z)$, the roots of $G_p$ are invariant under $z \mapsto 1 - z$, so the arithmetic average of $h_Z(\alpha) = h(\alpha) + h(1 - \alpha)$ over all roots of $G_p$ equals $2 \log M(G_p) / \deg G_p$. By Jensen's formula on the unit circle $\mathbb{T} = \{e^{it} : t \in [-\pi, \pi]\}$, conjugate symmetry ($|G_p(e^{-it})| = |G_p(e^{it})|$), and the pointwise bound $|U^p - W^p| \le |U|^p + |W|^p$ with $|W(e^{it})|^p \max(1, |U/W|^p)$ dominating as $p \to \infty$ (with $\int_0^\pi \log|U(e^{it}) - W(e^{it})|\,dt$ bounded and divided by $p - 1 \to \infty$), we obtain
$$\limsup_{p \to \infty} \frac{2 \log M(G_p)}{\deg G_p} \;\le\; \frac{\log M(Q \circ T)}{D} + \frac{1}{\pi} \int_0^\pi \max\left(0,\, \frac{\log|A(T(e^{it}))|}{D} - \frac{\log|Q(T(e^{it}))|}{D}\right) dt \;=:\; B_{\mathrm{upper}}.$$
Here the factor of $2$ in $2 \log M(G_p)/\deg G_p$ cancels the factor of $2$ in $\deg(Q \circ T) = 2 D$. Next, suppose $\alpha \in \mathbb{C}$ is a common root of $G_p$ and $G_{p'}$ for distinct primes $p \neq p'$. If $W(\alpha) = 0$, then $G_p(\alpha) = U(\alpha)^{p-1} = 0$ would imply $U(\alpha) = W(\alpha) = 0$, contradicting $\gcd(U, W) = 1$. Hence $W(\alpha) \neq 0$, and setting $r := U(\alpha) / W(\alpha)$ gives $r^p = 1$ and $r^{p'} = 1$ (since $U(\alpha)^p = W(\alpha)^p$ and $U(\alpha)^{p'} = W(\alpha)^{p'}$); because $\gcd(p, p') = 1$, this forces $r = 1$, i.e., $U(\alpha) = W(\alpha) \neq 0$, whence $G_p(\alpha) = p W(\alpha)^{p-1} \neq 0$ in $\mathbb{C}$, a contradiction. Thus $\{G_p\}_{p \text{ prime}}$ are pairwise coprime in $\mathbb{Q}[z]$. Furthermore, for our certificate every root of $G_p$ avoids $\{0, 1\}$: since $T(0) = T(1) = 0$, the active numerator factor $Q_1(w) = w$ forces $U(0) = U(1) = 0$, while $|\operatorname{Res}(R_j, Q_1)| = |R_j(0)| = 1$ for every denominator factor $R_j$ forces $W(0) = W(1) = \pm 1$, so $G_p(0) = G_p(1) = W(0)^{p-1} = \pm 1 \neq 0$. Selecting an irreducible factor of each $G_p$ whose roots satisfy $h_Z(\alpha) \le 2 \log M(G_p)/\deg G_p$ therefore produces infinitely many distinct algebraic numbers in $\overline{\mathbb{Q}} \setminus \{0, 1\}$ with $\limsup h_Z(\alpha) \le B_{\mathrm{upper}}$, establishing $C_{82a} \le B_{\mathrm{upper}}$.

---

## 3. Construction, 384-Bit FLINT/Arb Certification, and Provenance Audit of the Upper Bound

### 3.1 Three Technical Mechanisms Behind the Degree-112 Denominator Family

Constructing monic irreducible denominators $R(w) \in \mathbb{Z}[w]$ strictly below open PR `#330`'s leading denominator (`C82r10`, $h_Z \approx 0.25196419$) without using any polynomial from PR `#330` or `[Pin26]` required overcoming three structural bottlenecks identified during denominator and numerator synthesis:

1. **Finite-Degree Energy-Shifted Equilibrium Potential $U_\varepsilon(d)$:**
   A finite-degree monic integer polynomial of degree $d$ cannot realize the zero-energy singular potential $U_{\tau_5^*}$ of the continuous five-polynomial equilibrium measure $\mu_5^*$ from `gcy-p79` [18]. Smoothing the root distribution at degree $d$ incurs finite-degree energy $\varepsilon(d) \approx 0.95 / d$ ($\varepsilon \approx 0.0085$ at $d = 112$), shifting the optimal Dirichlet unit exponent modulo $Q_4$ from the asymptotic slope $0.9099\,d$ down to approximately $0.89\,d$ ($s \in \{98, 100, 101\}$ at $d = 112$).
2. **Soft-$Q_5$-Root Gram Regularization on the Nyquist-Safe $M_6$ Lattice:**
   Hard-locking the degree-`14` ideal modulus $M_{14} = Q_1 Q_2 Q_4 Q_5$ over-constrained the lattice and degraded $h_Z$ by roughly `+0.00074`. Keeping the exact integral CRT modulus $M_6 = Q_1 Q_2 Q_4$ (guaranteeing $|\operatorname{Res}(R, Q_1)| = |\operatorname{Res}(R, Q_2)| = |\operatorname{Res}(R, Q_4)| = 1$ automatically via exact integral Bézout identities) while softly incorporating the four upper-half-plane roots of $Q_5(w)$ into the weighted Gram matrix (`q5_wt` $\in [0.025, 0.070]$) at Nyquist-safe grid resolution ($n_{\mathrm{cvp}} = 512 > 4 d = 448$) and high precision (`768` to `896` bits) collapsed $|\operatorname{Res}(R, Q_5)|$ from $10^5\text{--}10^7$ down to **$1$** while driving $h_Z(R)$ below `0.25185` at degree $112 = 14 \times 8$.
3. **Root-Separation Filtering and Clamped Active-Spike LLL Numerator Column Generation:**
   Filtering candidate denominators to maintain clean distance from $\mathbb{T} \cup (1 - \mathbb{T})$ (`min_dist_T >= 3.677e-5`) prevented both numerical overflow in active-spike weights and adaptive-panel stalls during 384-bit Arb quadrature. Closed-loop active-spike LLL numerator mining (with clamped logarithmic weights in $[-35, 35]$) reduced the Doche excess integral to **`6.061522e-6`** using `19` coprime integer numerators.

### 3.2 Certificate Specification and 384-Bit FLINT/Arb Certification (`PROVED` + `COMPUTED`)

The complete exact certificate is stored in `data/upper_certificate_zz_lll.json`. It combines **5 monic irreducible degree-`112` denominators** (total multiplicity $\sum m_j = 8{,}928{,}571$, total denominator degree $D = 8{,}928{,}571 \times 112 = 999{,}999{,}952$) and **19 coprime numerators** (common denominator $q_{\mathrm{den}} = 2^{20} = 1{,}048{,}576$):

| Denominator Name | Deg | Mult $m_j$ | Irred $\mathbb{Z}[w]$ | $|\operatorname{Res}(Q_1, Q_2, Q_4, Q_5)|$ | $|\operatorname{Res}(Q_3)|$ | `min_dist_T` | 384-Bit Arb Outward $h_Z(R_j)$ Bracket |
|---|---:|---:|:---:|:---:|---:|---:|---|
| `SP_d112_e85_q55_s101_a52b49_p_d0` | `112` | `3,268,926` | `True` | `(1, 1, 1, 1)` | `143` | `9.9069e-5` | `[0.25184730019599940, 0.25184730019599944]` |
| `SW_d112_e85_q7_s100_a48b52_m_d0` | `112` | `3,048,074` | `True` | `(1, 1, 1, 1)` | `73` | `3.6773e-5` | `[0.25185564094021157, 0.25185564094021162]` |
| `SP_d112_e85_q25_s101_a52b49_p_d0` | `112` | `602,466` | `True` | `(1, 1, 1, 1)` | `151` | `8.0697e-5` | `[0.25190225520857770, 0.25190225520857773]` |
| `SP_d112_e85_q25_s101_a52b49_p_d1` | `112` | `1,771,985` | `True` | `(1, 1, 1, 1)` | `47` | `1.1504e-4` | `[0.25190346018752330, 0.25190346018752335]` |
| `SP_d112_e90_q40_s98_a49b49_m_d0` | `112` | `237,120` | `True` | `(1, 1, 1, 1)` | `227` | `4.9182e-5` | `[0.25192115780757612, 0.25192115780757618]` |
| **Total Denominator Degree $D$** | — | **`999,999,952`** | **5/5** | **All `(1, 1, 1, 1)`** | — | — | **Weighted Mahler $\le 0.25186696286224464$** |

The leading denominator `SP_d112_e85_q55_s101_a52b49_p_d0` achieves $h_Z(R_1) \le 0.25184730019599944$, which is at least **`0.0001168898`** below open PR `#330`'s best denominator (`C82r10`, `0.25196419`).

The `19` active numerator factors comprise the `5` classical active polynomials ($Q_1, \dots, Q_5$, degrees `1, 1, 3, 4, 8`), `7` small-integral irreducibles discovered in Phase 1 (`P1_0_d16`, `P1_1_d3`, `P1_6_d9`, `P1_12_d6`, `P1_15_d14`, `P1_18_d13`, `P1_24_d16`, degrees `3` to `16`), and `7` clamped active-spike LLL numerators (`SPN1_*`, `SPN2_*`, `SPN3_*`, degrees `17` to `45`). Their exact rational total degree is
$$\deg A = \frac{956{,}100{,}145{,}585{,}308}{1{,}048{,}576} = \frac{239{,}025{,}036{,}396{,}327}{262{,}144} < D = 999{,}999{,}952, \qquad \frac{\deg A}{D} \approx 0.911808196524 < 1,$$
with exact scaled slack $D \cdot 2^{20} - \deg A \cdot 2^{20} = 92{,}475{,}804{,}083{,}044 > 0$ (verified in both Lean `4.34.1` and pure-Python stdlib). Exact coprimality $\gcd(S_i, R_j) = 1$ holds for all $19 \times 5 = 95$ pairs (verified independently in both pure-Python stdlib $\mathbb{Q}[w]$ Stage 1 and `flint.fmpz_poly` Stage 5).

**Multiprecision Replay Note:** The degree-`112` denominators in `data/upper_certificate_zz_lll.json` have integer coefficients reaching approximately $7.5 \times 10^{23}$. Standard IEEE-754 `float64` root finders suffer catastrophic cancellation on polynomials of this degree and coefficient size; rigorous Mahler-measure certification therefore operates at `384`-bit FLINT/Arb precision (`python-flint 0.9.0`).

**Dyadic-Panel Quadrature Rigor (`PAPER PROOF (UNREFEREED)` + `COMPUTED (384-bit FLINT/Arb)`):**
For each panel $[t_L, t_R] \subseteq [0, \pi]$ of width $w = t_R - t_L$ and midpoint $c = (t_L + t_R)/2$, let $h = w/2$ and $z_0 = e^{ic}$, $w_0 = T(z_0) = z_0 - z_0^2$. For every $t \in [t_L, t_R]$, $|z(t) - z_0| \le |t - c| \le h$ and $|z(t) + z_0| \le 2$, so
$$|T(e^{it}) - w_0| = |(z - z_0)(1 - z - z_0)| \le 3 h.$$
Evaluating each polynomial $P(w)$ by exact C-speed Taylor shift $P(w_0 + u) = \sum_{m=0}^d a_m u^m$ bounds $|P(w) - a_0| \le \sum_{m=1}^d |a_m| (3h)^m$, $|P'(w)| \le \sum_{m=1}^d m |a_m| (3h)^{m-1}$, and $|P''(w)| \le \sum_{m=2}^d m(m-1) |a_m| (3h)^{m-2}$ uniformly on $[t_L, t_R]$. Since $|T'(e^{it})| = |i(e^{it} - 2e^{2it})| \le 3$ and $|T''(e^{it})| = |-e^{it} + 4e^{2it}| \le 5$, the second derivative of $g(t) = \sum_i x_i \log|S_i(T(e^{it}))| - \sum_j y_j \log|R_j(T(e^{it}))|$ on any zero-free panel satisfies
$$|g''(t)| \;\le\; \sum_{P \in \{S_i, R_j\}} w_P \left(\frac{9 q_{2,P} + 5 q_{1,P}}{q_{\mathrm{lo},P}} + 9 \left(\frac{q_{1,P}}{q_{\mathrm{lo},P}}\right)^2\right) =: M_2.$$
Thus: (a) if $g(c) + |g'(c)| h + \frac{1}{2} M_2 h^2 < 0$, then $\max(0, g) \equiv 0$ on $[t_L, t_R]$ (`zero_panel`); (b) if $g(c) - |g'(c)| h - \frac{1}{2} M_2 h^2 > 0$, then by the midpoint rule $\int_{t_L}^{t_R} g(t)\,dt \le w g(c) + M_2 w^3 / 24$ (`pos_panel`); (c) on sign-crossing panels (`mix_panel`), $\int_{t_L}^{t_R} \max(0, g(t))\,dt \le w \max(0, g(c)) + |g'(c)| w^2 / 4 + M_2 w^3 / 24$.

**Handling Numerator Zeros on the Integration Path ($t = 0$ and $t = \pi/3$):**
Two active numerators vanish directly on the path $w(t) = T(e^{it})$: $Q_1(w) = w$ vanishes at $t = 0$ ($z = 1$, $T(1) = 0$), and $Q_2(w) = w - 1$ vanishes at $t = \pi/3$ ($T(e^{i\pi/3}) = 1$). On any panel containing such a point, $q_{\mathrm{lo}, S_i} \le 0$ so $M_2$ is undefined and the zero-free rules (a)–(c) cannot apply. Instead, whenever every denominator stays strictly bounded away from zero on $[t_L, t_R]$ ($q_{\mathrm{lo}, R_j} > 0$, guaranteed here because `min_dist_T >= 3.677e-5`), Stage 5 of `scripts/verify_bundle.py` evaluates the direct interval supremum bound
$$g_{\mathrm{up}} := \sum_i x_i \log\bigl(q_{\mathrm{hi}, S_i}\bigr) - \sum_j y_j \log\bigl(q_{\mathrm{lo}, R_j}\bigr),$$
setting $g_{\mathrm{up}} = -\infty$ if any $q_{\mathrm{hi}, S_i} \le 0$. Because $g(t) \le g_{\mathrm{up}}$ pointwise on $[t_L, t_R]$ (and $g(t) \to -\infty$ at numerator zeros), certifying $g_{\mathrm{up}} < 0$ rigorously establishes $\max(0, g) \equiv 0$ on the entire panel (`zero_panel`) without requiring $q_{\mathrm{lo}, S_i} > 0$. If $g_{\mathrm{up}} \ge 0$ on a denominator-safe panel where some numerator is not yet certified zero-free (`all_den_pos` and not `all_pos`), the verifier bounds the panel contribution by $w \max(0, g_{\mathrm{up}})$ once below tolerance (`sing_panel`, or bisects otherwise). On this certificate, every refined panel enclosing $t = 0$ or $t = \pi/3$ satisfies $g_{\mathrm{up}} < 0$, which is why the certification closes with **`0` singularity panels**.

Running Stage 5 of `scripts/verify_bundle.py` at `384`-bit FLINT/Arb precision (`N_init = 256`, `tol = 2e-6`) yields (`data/arb_certification_receipt.json`):
- **Root isolation:** All $5 \times 224 = 1{,}120$ lifted $z$-roots isolated with branch-cut-safe square roots (`0` roots at $w = 1/4$), yielding strictly outward Mahler upper bound $\log M(Q \circ T)/D \le 0.25186696286224464$.
- **Dyadic-panel integral:** `3,302` panels total (`2,023` zero panels, `1,198` positive panels, `81` mixed panels, **`0` singularity panels**, `max_depth = 13`), yielding strictly outward integral upper bound $\le 6.061521600962026 \times 10^{-6}$.
- **Combined certified upper bound:** Exact 384-bit Arb ball `[0.251873024383845559884766897184... +/- 1.77e-116]`, strict outward float64 `0.25187302438384557`, certifying
  $$C_{82a} \;\le\; 0.251873024384 \;<\; \frac{2{,}518{,}731}{10{,}000{,}000} \;=\; 0.2518731$$
  with strict margin $\ge 7.561615443 \times 10^{-8}$ below `2518731/10000000` (and $\ge 9.756161544 \times 10^{-7}$ below the 6-digit threshold `251874/1000000 = 0.251874`).

### 3.3 Exact Provenance Independence Audit and Frontier Comparison

Comparing the exact polynomial coefficient vectors of `data/upper_certificate_zz_lll.json` against open PR `#330` and merged `[Pin26]` (`data/arb_certification_receipt.json`) yields:
- **Against open PR `#330` [15]:** **`0`** shared denominators and **`0`** shared numerators beyond the classical active set $\{Q_1, \dots, Q_5\}$ (`100%` disjoint beyond $Q_1, \dots, Q_5$).
- **Against merged `[Pin26]` [14]:** **`0`** shared denominators; **`1`** numerator beyond $\{Q_1, \dots, Q_5\}$ — namely `P1_0_d16` ($\deg 16$, $w^{16} - 4w^{15} + 10w^{14} - 17w^{13} + 26w^{12} - 47w^{11} + 119w^{10} - 298w^9 + 592w^8 - 878w^7 + 963w^6 - 780w^5 + 464w^4 - 199w^3 + 59w^2 - 11w + 1$, independently rediscovered in Phase 1 LLL as the smallest non-active irreducible against $\tau_5^*$ and used here solely as a *numerator*) — coincides mathematically with `[Pin26]`'s degree-`16` denominator `P9`.

| Bound Type | Source / Reference | Value / Target | Status | Margin vs. This Deposit |
|---|---|---|---|---:|
| Lower | Zhang [1, 2] | $> 0$ | Published theorem (`CITED`) | — |
| Lower | Zagier [3] ($\frac{1}{2}\log\phi$) | `0.2406059` | Published (`CITED`) | — |
| Lower | Doche [7] | `0.24824` | Published (`CITED`) | — |
| Lower | Flammang [11] | `0.24874` | Merged table (`CITED`) | — |
| Lower | Giraudin / Tomar / PR `#440` [15] | `0.2497815` .. `0.2498304*` | Preprints / open PR (`CITED`) | — |
| Lower | `gcy-p77` [17] (`10.5281/zenodo.24638084`) | `999329/4000000 = 0.24983225` | Published deposit (`CITED`) | Bracket lower endpoint |
| Lower (5-poly limit) | `gcy-p79` [18] (`10.5281/zenodo.24640795`) | `V_5 <= 0.2498349137 < 1/4` | Published deposit (`CITED`) | 5-poly ceiling below `1/4` |
| Benchmark | Landmark threshold `1/4` | `0.25000000` | Uncrossed from below (`OPEN`) | — |
| **Upper (This Deposit)** | **`data/upper_certificate_zz_lll.json`** | **`2518731/10000000 = 0.2518731`** | **PR-#330-free (`PROVED` + `COMPUTED`)** | **Arb `0.251873024384` (rat. `0.2518731`)** |
| Upper | Open PR `#330` [15] (as of 20 Nov 2026) | `0.2519694759*` | Open PR (`CITED`) | `9.63759e-5` (rat.) / `>= 9.64515e-5` (Arb) |
| Upper | `gcy-p77` [17] (`10.5281/zenodo.24638084`) | `253383/1000000 = 0.253383` | Published deposit (`CITED`, cal. `0.25338279`) | `1.5099e-3` (rat.) / `>= 1.50997e-3` (Arb; `1.50976e-3` vs cal.) |
| Upper | Merged `[Pin26]` [14] (replayed `[T2026c]`) | `0.2534449` | Merged table (`CITED`, cal. `0.25344470`) | `1.5718e-3` (rat.) / `>= 1.57187e-3` (Arb; `1.57167e-3` vs cal.) |
| Upper | Dresden [16] | `0.39679` | Historical merged row (`CITED`) | `0.1449169` (rat.) / `>= 0.1449169` (Arb) |

---

## 4. Multi-Lattice Sixth-Polynomial Hunt and Integral CRT Structure

### 4.1 Exact Integral CRT Splitting of the Active Polynomials (`PROVED`)

The five active auxiliary polynomials in $w = z(1 - z)$ from Zagier [3], Doche [7], Flammang [11], `gcy-p77` [17], and `gcy-p79` [18] are
$$Q_1(w) = w, \quad Q_2(w) = w - 1, \quad Q_3(w) = w^3 + w^2 - 2w + 1, \quad Q_4(w) = w^4 - 2w^3 + 4w^2 - 3w + 1,$$
$$Q_5(w) = w^8 - 3w^7 + 8w^6 - 16w^5 + 26w^4 - 27w^3 + 17w^2 - 6w + 1.$$
In `lean/ZhangZagierLLLCertified.lean`, we prove three exact integer Bézout identities in $\mathbb{Z}[w]$ (`bezout_Q1_Q2_exact`, `bezout_Q12_Q4_exact`, `bezout_M6_Q5_exact`):
$$1 \cdot Q_1(w) + (-1) \cdot Q_2(w) = 1, \qquad (-w^2 + w - 3) Q_1(w) Q_2(w) + 1 \cdot Q_4(w) = 1,$$
$$(55w^7 - 111w^6 + 311w^5 - 535w^4 + 793w^3 - 516w^2 + 147w - 9) M_6(w) + (-55w^5 + 111w^4 - 201w^3 + 148w^2 - 3w + 1) Q_5(w) = 1,$$
where $M_6 = Q_1 Q_2 Q_4$. This proves unconditionally that the Chinese Remainder Theorem isomorphism
$$\mathbb{Z}[w]/(Q_1 Q_2 Q_4 Q_5) \;\cong\; \mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}[w]/(Q_4) \times \mathbb{Z}[w]/(Q_5)$$
holds integrally over $\mathbb{Z}$ with zero denominator loss, enabling exact affine-sublattice CVP over unit residue classes without rational scaling denominators.

### 4.2 Four-Family Lattice Sweep and Blind Positive Controls (`COMPUTED`)

To test whether any sixth irreducible polynomial $Q_6 \in \mathbb{Z}[w]$ (or $P_6 \in \mathbb{Z}[z]$) violates the five-polynomial equilibrium measure $\mu_5^*$ from `gcy-p79` [18] ($\int \log|Q_6|\,d\tau_5^* < -10^{-7}$), we audited four lattice families recorded in `data/phase1_deep_lll_results.json` (`114,103` factored vectors, `37,707` unique non-active irreducibles, `58.5s`) and `data/phase1_dirichlet_cvp_results.json` (`11,808` factored vectors, `11,788` unique non-active irreducibles, `22.85s`) — **`125,911` factored integer vectors total** (note that the two separate run files share overlapping irreducibles such as `P1_0_d16`, including `12` polynomials shared between their respective top-25 and top-20 lists, so the per-run unique counts are reported separately rather than claimed as a deduplicated union):

1. **Positive-Control Gate (`4/4` Passed):** Blind leave-one-out rediscoveries confirmed full search sensitivity in both $\mathbb{Z}[w]$ and direct $\mathbb{Z}[z]$ lattices:
   - `ctrl_1a_mu4_Q5_Zw` ($\mu_4^* \to Q_5$ in $\mathbb{Z}[w]$): hit = `True`, integral = `-0.0858601029`;
   - `ctrl_1b_mu3_Q4_Zw` ($\mu_3^* \to Q_4$ in $\mathbb{Z}[w]$): hit = `True`, integral = `-0.2757266109`;
   - `ctrl_1c1_mu3_Q4_Zz` ($\mu_3^* \to Q_4$ in $\mathbb{Z}[z]$): hit = `True`, integral = `-0.2757266109`;
   - `ctrl_1c2_mu4_Q5_Zz` ($\mu_4^* \to Q_5(T(z))$ in $\mathbb{Z}[z]$): hit = `True`, integral = `-0.0858601029`.
2. **Track 1A (Direct $\mathbb{Z}[z]$-Lattice LLL, $d_z \le 48$):** Asymmetric balanced and `75/25`-tilted $\mathbb{T}/(1 - \mathbb{T})$ lattices ($d_z = 2..44$) plus reciprocal sublattices ($d_z = 4..48$). Result: `0` violators.
3. **Track 1B (Unimodular $Q_5$-Preconditioned $\mathbb{Z}[w]$ LLL + IRLS, $d \le 48$):** FLINT $\delta = 0.99$ LLL across uniform, potential-tilted ($\lambda \in \{0.5, 0.85, 0.95, 1.0, 1.05, 1.15\}$), arc-endpoint, and iteratively reweighted least-squares Gram matrices, plus pairwise/3-way basis combinations and greedy descent. Result: `0` violators.
4. **Track 1C (Integral-CRT Unit-Residue CVP mod $M_6$ and $M_{14}$, $d \le 48$):** Affine-sublattice CVP enforcing $|\operatorname{Res}(Q, Q_k)| = 1$. Result: `0` violators.
5. **Track 1D (Calibrated Dirichlet-Unit CVP mod $M_6$ and $M_{14}$, $d \le 56$):** Calibrating Dirichlet-unit log-potential slopes from $U_{\tau_5^*}$ gave $s_4^*(d) = 0.909917\,d$ mod $Q_4$ and $(0.150768, -0.007984, 0.210184)\,d$ for $(w, 1-w, Q_4)$ mod $Q_5$ (max residual `8.34e-4`), followed by exact `512`-bit Arb Gram-Schmidt and arbitrary-precision Babai CVP. Result: `0` violators.

### 4.3 Selected Per-Degree Minimum $\tau_5^*$-Integrals (`COMPUTED`)

| Degree $d$ | Min $\int \log|Q|\,d\tau_5^*$ | Per-Degree $\frac{1}{d}\int \log|Q|\,d\tau_5^*$ | Leading Coeff | Source Lattice Tag |
|---:|---:|---:|---:|---|
| `2` | `+0.19469848` | `+0.09734924` | `1` | `T1A_Z_bal_a0.00_d10_r10` |
| `3` | `+0.12685715` | `+0.04228572` | `1` | `T1A_Z_bal_a0.50_d25_p2_3` |
| `6` | `+0.16858483` | `+0.02809747` | `2` | `T1A_Z_bal_a0.50_d44_p2_4` |
| `8` | `+0.17500503` | `+0.02187563` | `1` | `T1A_Z_bal_a0.50_d27_m2_3` |
| `11` | `+0.14275052` | `+0.01297732` | `1` | `T1A_Z_bal_a1.00_d31_r13` |
| **`16`** | **`+0.06980322`** | **`+0.00436270`** | **`1`** | **`T1A_Z_tilt75_a1.00_d22_m3_5` (`P1_0_d16`)** |
| `17` | `+0.19138873` | `+0.01125816` | `1` | `T1B_W_tau5_a0.85_d33_r16` |
| `20` | `+0.24928003` | `+0.01246400` | `1` | `T1B_W_tau5_a0.85_d44_r18` |
| `27` | `+0.38029935` | `+0.01408516` | `1` | `T1B_W_tau5_a0.95_d47_r18` |
| `32` | `+12.19442064` | `+0.38107565` | `1` | `CVP_M6_d32_res43_k5` |
| `40` | `+15.59543436` | `+0.38988586` | `1` | `CVP_M6_d40_res42_k3` |
| `48` | `+19.17367694` | `+0.39945160` | `1` | `CVP_M6_d48_res43_k1` |

Across all four independent lattice families — and across our five degree-`112` monic unit-resultant denominators (whose $\tau_5^*$-integrals evaluate strictly positively between `+1.5028` and `+1.6786`, or `+0.0134` per degree) — the smallest non-active irreducible polynomial remains `P1_0_d16` (`+0.0698032236`, `+0.00436270` per degree). This negative evidence is consistent with the uniform-disk $w$-plane obstruction of `gcy-p79` Theorem B2 ($C_{\tilde{\tau}} \le 1.625512$) [18].

---

## 5. Pre-Registered Prediction Accounting

Before executing any lattice search, optimization, or certification, four quantitative hypotheses (`P1`–`P4`) were sealed with SHA-256 digest `c10beca004c1c69e1ca164fd9e0b1638cd4184dd4e6ff5d9cdb1212ec826584e` (recorded in `data/arb_certification_receipt.json` under `sha256.pre_registration_digest`):

| ID | Pre-Registered Prediction | Outcome | Measured Result |
|---|---|---|---|
| **P1** | Blind positive-control rediscovery of $Q_5$ from $\mu_4^*$ (`< -0.085`) and $Q_4$ from $\mu_3^*$ (`< -0.10`) in both $\mathbb{Z}[w]$ and $\mathbb{Z}[z]$ | **CONFIRMED (4/4)** | `Q_5` at `-0.0858601029` and `Q_4` at `-0.2757266109` in both $\mathbb{Z}[w]$ and $\mathbb{Z}[z]$. |
| **P2** | Primary hypothesis (Outcome 2A): zero violating irreducibles (`< -1e-7`) across expanded $\mathbb{Z}[z]$, unimodular $\mathbb{Z}[w]$, and CRT/Dirichlet CVP lattices through $d \le 48$ (extended to $d \le 56$) | **CONFIRMED (Outcome 2A)** | `125,911` factored integer vectors, `0` violators; minimum non-active irreducible remains `P1_0_d16` (`+0.0698032236`). |
| **P3** | Construct PR-#330-free irreducible monic denominators ($d \ge 104$) with $h_Z < 0.25195$ and certify a PR-#330-free Doche upper bound `< 0.2519694759` | **CONFIRMED (EXCEEDED)** | Best deg-`112` denom reaches $h_Z \le 0.2518473002 < 0.25195$; certified 384-bit Arb bound `0.251873024384 < 2518731/10000000 = 0.2518731` (`9.63759e-5` below PR `#330` from `0.2518731`, `>= 9.64515e-5` from Arb bound). |
| **P4** | 256+ bit Arb + pure-stdlib cross-check + zero-AST-`assert`, zero-write verifier + standalone zero-Mathlib Lean `4.34.1` `B3+` core with planted controls refuted | **CONFIRMED (100%)** | `scripts/verify_bundle.py` passes all 7 stages (0 AST asserts, 0 bytes written, 384-bit Arb, pure-stdlib `--exact-stdlib`, Lean `4.34.1` `16/16` targets + `123/123` helpers, `13/13` Python/Arb + `8/8` Lean planted controls rejected). |

---

## 6. Standalone Lean `4.34.1` Core and Multi-Stage Offline Verification Architecture

### 6.1 Lean `4.34.1` Module Summary (`PROVED`)

The standalone zero-Mathlib Lean `4.34.1` module `lean/ZhangZagierLLLCertified.lean` (`lean/lean-toolchain`: `leanprover/lean4:v4.34.1`) compiles cleanly with `-DwarningAsError=true` (`0` errors, `0` warnings) and replays inside `lean/CheckReplay.lean` via `Lean.Kernel.Environment.replay` at **`trustLevel = 0`** with **`183` kernel constants**, **`0 Classical.choice`**, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `0 opaque`, and `0 unsafe`:

- **16/16 Pinned Target Theorems (`DECL_TYPE` SHA-256 + Exact Per-Theorem Axiom Sets):**
  - `7` empty axiom set (`[]`): `bezout_Q1_Q2_exact`, `bezout_Q12_Q4_exact`, `bezout_M6_Q5_exact`, `upper_zz_lll_structural_valid`, `upper_zz_lll_degrees_exact`, `upper_zz_lll_beats_pr330_gcy_p77_pin26`, `upper_zz_lll_margin_and_bracket_width`;
  - `4` `[propext]`: `T_sym_conj`, `norm_conj_invariant`, `qLt_trans`, `active_and_runnerup_monic_distinct`;
  - `5` `[Quot.sound, propext]`: `T_sym_one_minus`, `norm_swap_one_minus`, `fundamental_domain_valid`, `nonzero_int_resultant_ge_one`, `doche_degree_margin`.
- **123/123 Pinned Transitive Local Helper Definitions (`B3+`):** Every non-theorem constant in the module is individually serialized `(kind, levelParams, type, value)` and matched against pinned SHA-256 digests plus the bundle digest `bfc34ce3922546ebde8ad0ca285144157c09addaf5c5cb1d10561f9a93177745` (`lean/b3_expr_pins.json`).
- **8/8 Planted Lean Negative Controls (`lean/ZhangZagierLLLCertified_planted_fail.lean`):** Every planted false theorem (false upper bound below `1/4`, PR `#330` beating `0.2518731`, non-monic denominator, zero multiplicity, Doche H2 violation, corrupted Bézout cofactor sign, non-primitive polynomial `2 * Q_4`, overstated margin `> 1/10000`) is individually refuted by the Lean kernel with the diagnostic `Tactic \`decide\` proved that the proposition ... is false`.

### 6.2 Multi-Stage Offline Verifier (`scripts/verify_bundle.py`)

The standalone verifier `scripts/verify_bundle.py` contains **`0` Python AST `assert` statements**, is safe under `python -B -O -I`, writes **`0` bytes** inside the unpacked bundle directory (compiling Lean artifacts exclusively in a temporary directory), and executes seven stages by default:

- **Stage 0 (Manifest, AST Zero-Assert & SHA-256 Integrity):** Verifies `0` AST asserts, exact `19`-file / `3`-directory manifest, 1-to-1 `SHA256SUMS.txt` parity (`18/18` sealed payload files), `MANIFEST.json` parity, and pinned SHA-256 digests of all 4 `data/` files.
- **Stage 1 (Pure-Python 3 Stdlib Exact Checks — Zero Third-Party Installs):** Verifies all structural invariants of `data/upper_certificate_zz_lll.json`, exact `Fraction` degree budget `deg A < D`, exact pure-stdlib polynomial coprimality `gcd(S_i, R_j) = 1` across all `95/95` pairs in $\mathbb{Q}[w]$, exact pure-stdlib integer resultants $|\operatorname{Res}(R_j, Q_k)| = 1$ ($k \in \{1, 2, 4, 5\}$) and $|\operatorname{Res}(R_j, Q_3)| \in \{143, 73, 151, 47, 227\}$ via exact integer modular reduction and Bézout/subresultant computation, strict outward-rounding audit of every stored bound and comparison margin in `data/arb_certification_receipt.json`, and Phase 1 ledger audit (`4/4` positive controls, `125,911` factored vectors, `0` violators).
- **Stage 2 (Verbatim Lean-to-JSON Parity):** Parses `lean/ZhangZagierLLLCertified.lean` directly and verifies 100% verbatim integer parity of the Lean structural-specification tuples `(deg, mult, lc)` in `zzUpperRecordDens` (5 denominators) and `(deg, qNum, qDen, lc)` in `zzUpperRecordNums` (19 numerators) against `data/upper_certificate_zz_lll.json`, together with full ascending coefficient lists for `polyQ1..polyQ5` and `polyP1BestD16` and the input target literals `zzUpperTargetNum/Den` and `gcyLowerTargetNum/Den`. (The Lean module does not embed the 113-entry degree-`112` denominator coefficient vectors; those live in `data/upper_certificate_zz_lll.json` and are verified in Stages 1 and 5.)
- **Stage 3 (Prose, Citation & Hygiene Parity):** Enforces numeric consistency, 1-to-1 `[1]`–`[18]` bibliography parity, root cryptographic integrity anchor presence, and zero PII/local-path/restricted-word leaks across all packaged Markdown files.
- **Stage 4 (9 Isolated Planted Python Stdlib Negative Controls):** Exercises 9 in-memory corrupted certificates and receipts (`P1`–`P9`), asserting strict rejection with exact error diagnostics.
- **Stage 5 (Live 384-Bit FLINT/Arb Certification + 4 Arb Planted Controls; skipped under `--exact-stdlib` or `--only-lean`):** Lazily imports `flint`, proves exact irreducibility over $\mathbb{Z}[w]$ of all 5 deg-`112` denominators, cross-checks all `95/95` `flint.fmpz_poly` coprime pairs and Sylvester resultants, executes the full 384-bit Arb root-isolation and `3,302`-panel dyadic-quadrature proof strictly below `2518731/10000000`, asserts every stored field of `data/arb_certification_receipt.json` strictly outward against the live Arb intervals, and rejects 4 Arb planted controls (`A1`–`A4`, bringing total Python/Arb controls to `13/13`).
- **Stage 6 (Standalone Zero-Mathlib Lean `4.34.1` `B3+/B4+` Replay; skipped under `--skip-lean`):** Fail-closed `--lean` / `LEAN_BIN` resolution with `PATH` prepending, explicit `lean --version` verification, escape-hatch scan, `-DwarningAsError=true` temp-dir compilation, `CheckReplay.lean` replay (`183` constants, `16/16` targets + exact axiom sets, `123/123` individual helper pins + bundle hash, `0 Classical.choice`, `trustLevel = 0`), and `8/8` kernel refutations of `lean/ZhangZagierLLLCertified_planted_fail.lean`.

---

## 7. References (Shoulders of Giants)

- [1] S. Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. (2) 136 (1992), no. 3, 569–587. (`[Zha92]`)
- [2] S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. 8 (1995), no. 1, 187–221. (`[Zha95]`)
- [3] D. Zagier, *Algebraic numbers close to both 0 and 1*, Math. Comp. 61 (1993), no. 203, 485–491. (`[Zag93]`)
- [4] C. J. Smyth, *On the measure of totally real algebraic integers*, J. Austral. Math. Soc. Ser. A 30 (1980/81), no. 2, 137–149. (`[S80]`)
- [5] C. J. Smyth, *The mean values of totally real algebraic integers*, Math. Comp. 42 (1984), no. 166, 663–681. (`[S84]`)
- [6] G. Rhin and C. J. Smyth, *On the absolute Mahler measure of polynomials having all zeros in a sector*, Math. Comp. 64 (1995), no. 209, 295–304. (`[RS95]`)
- [7] Ch. Doche, *On the spectrum of the Zhang–Zagier height*, Math. Comp. 70 (2001), no. 233, 419–430. (`[Doc01a]`)
- [8] Ch. Doche, *Zhang–Zagier heights of perturbed polynomials*, J. Théor. Nombres Bordeaux 13 (2001), no. 1, 103–110. (`[Doc01b]`)
- [9] I. E. Pritsker, *Small polynomials with integer coefficients*, J. Anal. Math. 96 (2005), 151–190 (arXiv:math/0101166). (`[Pri05]`)
- [10] J. Aguirre and J. C. Peral (with an appendix by J.-P. Serre), *The trace problem for totally positive algebraic integers*, in *Number Theory and Polynomials* (J. McKee and C. Smyth, eds.), London Math. Soc. Lecture Note Ser., vol. 352, Cambridge Univ. Press (2008), 1–19. (`[AP08]`)
- [11] V. Flammang, *On the Zhang–Zagier measure*, Int. J. Number Theory 14 (2018), no. 10, 2663–2671. (`[F18]`)
- [12] A. Smith, *Algebraic integers with conjugates in a prescribed distribution*, Ann. of Math. (2) 200 (2024), no. 1, 71–122 (arXiv:2111.12660). (`[Smi24]`)
- [13] J. I. Burgos Gil, R. Menares, B. Qu, and M. Sombra, *Closing the gap around the essential minimum of height functions with linear programming*, arXiv:2601.18978 (v1 January 2026; v2 March 2026). (`[BMQS]`)
- [14] R. Pinho, *Certificate and checkers for $C_{82} < 0.2534449$*, GitHub repository `rpinho/c82-height-certificate` (October 2026) (`[Pin26]`); together with M. Grinsztajn (`[Gri26]`, `maaxgrin/zhang-zagier-c82-bound`, 2026), Épi (`[Epi26]`, `BakeLab/Epi-results`, September 2026), and C. Toledo (`[T2026c]`, `cert-machine` commit `d9a3942`, 2026).
- [15] R. Pinho (with V. Patankar, open PR `#280`), *C82: candidate upper bound 0.2519694759\* (as of 20 Nov 2026) from a degree-104 certificate*, open pull request `#330` on `teorth/optimizationproblems` (November 2026); together with `willk30` (open PR `#440`, 2026), Giraudin (2026), T. S. Tomar (2026), T. Tao (`teorth/optimizationproblems`, `constants/82a.md`), F. Johansson & FLINT/Arb contributors (`python-flint 0.9.0`), and the Lean 4 team (`leanprover/lean4` `v4.34.1`).
- [16] G. P. Dresden, *Sums of heights of algebraic numbers*, Math. Comp. 72 (2003), no. 243, 1487–1499. (`[D03]`)
- [17] Sonny, *Certified Lower and Upper Bounds and Potential-Theoretic Obstructions for the Essential Minimum of the Zhang-Zagier Height*, Zenodo deposit `gcy-p77-zhang-zagier-82a-v1`, DOI `10.5281/zenodo.24638084` (2026). (`[p77]`)
- [18] Sonny, *Unconditional Off-Circle Support Reduction, Certified Five-Polynomial Ceiling Below 1/4, and Sublevel Capacity Threshold for the Zhang-Zagier Height Essential Minimum*, Zenodo deposit `gcy-p79-zhang-zagier-limit-v1`, DOI `10.5281/zenodo.24640795` (2026). (`[p79]`)
