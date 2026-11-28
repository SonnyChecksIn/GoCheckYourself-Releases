# Certified Lower and Upper Bounds and Potential-Theoretic Obstructions for the Essential Minimum of the Zhang-Zagier Height

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p77-zhang-zagier-82a-v1`
- **Verification Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report URL:** `https://gocheckyourself.org/reports/gcy-p77-zhang-zagier-82a-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **AMS / MSC Classification:** Primary `11R06`; Secondary `11G50`, `31A15`, `65G20`, `03B35`

---

## 1. Scope, Claim Taxonomy, Root Integrity Anchor, and Formal-to-Informal Bridge

### 1.1 Problem Definition and Evidence Taxonomy

For an algebraic number $\alpha \in \overline{\mathbb{Q}}$ with primitive irreducible minimal polynomial $P(X) = a \prod_{i=1}^d (X - \alpha_i) \in \mathbb{Z}[X]$ ($a > 0$), the absolute logarithmic Weil height is
$$h(\alpha) := \frac{1}{d}\left(\log a + \sum_{i=1}^d \log\max(1, |\alpha_i|)\right).$$
The Zhang-Zagier height is $h_Z(\alpha) := h(\alpha) + h(1 - \alpha)$, and its essential minimum (constant `82a` / $C_{82}$ in `teorth/optimizationproblems`) is
$$C_{82a} := \sup \left\{ H \in \mathbb{R} : \{\alpha \in \overline{\mathbb{Q}} : h_Z(\alpha) \le H\} \text{ is finite} \right\}.$$

Every mathematical and computational statement in this deposit carries an explicit evidence tag matching its underlying verification artifact:

- **`PROVED`:** Established unconditionally inside standalone zero-Mathlib Lean `4.34.1` (`lean/ZhangZagier82aCertified.lean`, `184` kernel constants, `16` pinned target theorems, `119` pinned local definitions, `trustLevel = 0`, `0` uses of `Classical.choice`, `0` uses of `sorry`, `0` uses of `native_decide`, `0` custom axioms).
- **`COMPUTED (256-bit FLINT/Arb)`:** Established by rigorous outward-rounded 256-bit ball arithmetic (`python-flint 0.9.0`, `scripts/verify_bundle.py`) with gap-free global coverage, exact integer structural checks, and strict outward rounding (lower bounds truncated strictly downward; upper bounds rounded strictly upward). Exact integer/rational structural checks and all `190` polynomial coprimality checks are also independently replayed in zero-install pure Python 3 standard library (`--exact-stdlib`).
- **`COMPUTED`:** Established by exact integer/rational or numerical computation reported transparently with method and precision (for example, the continuous $K = \infty$ primal QP limit estimate and the exploratory polynomial-pool and off-circle numerical diagnostics in Section 4).
- **`PAPER PROOF (UNREFEREED)`:** A self-contained written analytic argument in this manuscript (Sections 2, 3, and 4) that is **not yet mechanized inside Lean** and has **not yet undergone external journal peer review**.
- **`CONDITIONAL`:** A statement obtained by combining machine-checked or computed artifacts with explicitly stated hypotheses (such as Proposition 4.1's primal-existence, strong-duality, and complementary-slackness assumptions) or with the written analytic bridge (`PAPER PROOF (UNREFEREED)`) and explicitly cited published theorems (`CITED`).
- **`CITED`:** A prior theorem, published bound, preprint, or live open pull request attributed strictly to its authors and public records.
- **`OPEN`:** A mathematical target or formalization boundary explicitly outside what is established here.

### 1.2 Root Cryptographic Integrity Anchor

The published archive SHA-256 digest of `gcy-p77-zhang-zagier-82a-v1.zip` is the **root cryptographic integrity anchor** for this deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`11` sealed payload files plus `SHA256SUMS.txt` itself, `12` total files across `3` directories `data/`, `lean/`, `scripts/`). Running `python -B -O -I scripts/verify_bundle.py` from an unpacked read-only copy verifies the exact manifest, `SHA256SUMS.txt`, all `4` pinned `data/` hashes, exact pure-Python stdlib structural and coprimality checks, `12/12` isolated planted Python negative controls (`10/10` in `--exact-stdlib` mode), full 256-bit FLINT/Arb global lower and upper certification, and standalone Lean `4.34.1` B3+/B4+ kernel replay plus `8/8` planted Lean refutations while writing `0` bytes inside the unpacked directory.

### 1.3 Formal-to-Informal Bridge and Non-Goals

The table below separates (i) what `lean/ZhangZagier82aCertified.lean` proves unconditionally inside the Lean `4.34.1` kernel (`trustLevel = 0`, `0 Classical.choice`), (ii) what `scripts/verify_bundle.py` verifies in exact pure-Python stdlib and 256-bit FLINT/Arb ball arithmetic, and (iii) the unformalized written analytic bridge (`PAPER PROOF (UNREFEREED)`) and cited theorems (`CITED`) connecting those certificates to $C_{82a}$.

| Verification Layer | Artifact | Scope Checked | Exact Evidence Tag | Unformalized Bridge / External Dependency |
|---|---|---|---|---|
| **Lean 4.34.1 Structural & Arithmetic Guard Core** | `lean/ZhangZagier82aCertified.lean` + `lean/CheckReplay.lean` + `lean/ZhangZagier82aCertified_planted_fail.lean` | `184` kernel constants, `16/16` pinned target theorems (`5 []`, `5 [propext]`, `6 [Quot.sound, propext]`, `0 Classical.choice`), `119/119` pinned local definitions, `8/8` planted Lean controls refuted: (a) scaled-complex symmetries `T_sym_one_minus`, `T_sym_conj`, `norm_swap_one_minus`, `norm_conj_invariant`, `fundamental_domain_valid`; (b) elementary **arithmetic guard lemmas**: `nonzero_int_resultant_ge_one` ($r \neq 0 \Rightarrow 1 \le |r|$), `strict_budget_implies_pos_tail_slope` ($B < D \Rightarrow 0 < 2(D-B)$), `qLt_trans`, `superharmonic_global_bound` (rational cross-multiplication bookkeeping), plus the standalone auxiliary ring identity `lucas_norm_identity` (under $zw = 1$, not invoked by the main bound chain); (c) lower-cert full-coefficient primitivity, positive lead, distinctness, exact budget $B = 5102044669424564/10^{16} < 1$, and record inequalities (`24874/100000 < 19518/78125 < 999329/4000000 < 1/4`); (d) upper-cert **hand-transcribed** `deg`, `mult`, and `lc` metadata checks (`D = 99,999,964`, `deg A = 97,104,926,568,715/1,048,576 < D`, `999329/4000000 < 253383/1000000 < 2534449/10000000`). | **`PROVED`** | Does **not** formalize complex analysis, `log`, Arb interval arithmetic, polynomial resultants, root isolation, or the `190`-pair polynomial GCD check inside Lean. For the upper certificate, Lean checks hand-transcribed `deg`/`mult`/`lc` metadata fields rather than full coefficient arrays; full coefficient-level parity against `data/upper_certificate.json` is enforced by Python Stage 2 (`check_lean_data_parity`). |
| **Pure-Python Stdlib Exact Structural & Coprimality Replay** | `scripts/verify_bundle.py --exact-stdlib --skip-lean` | Zero-install exact verification of `SHA256SUMS.txt`, C82F1 <-> JSON exact integer identity, lower primitivity/budget/same-circle rational energy sum, upper full-coefficient monicity (`coeffs_desc[0] == 1`) & `deg A < D`, **exact $\gcd(S_i, R_j) = 1$ for all `19 x 10 = 190` active pairs** via prime-modulus Gauss-lemma witness + exact Euclidean fallback, Lean-to-data coefficient/parameter parity (`check_lean_data_parity`), prose parity, and `10/10` isolated planted Python controls. | **`COMPUTED` (Exact Stdlib)** | Does **not** evaluate transcendental `log`/`sin`/`cos` global bounds without FLINT/Arb. |
| **256-bit FLINT/Arb Global Interval Certification** | `scripts/verify_bundle.py` (Stage 5) + `data/arb_certification_receipt.json` | Outward-rounded 256-bit ball certification of: (a) lower-bound energy $E = L I(\nu)$ via exact same-circle sum + Composite Simpson on $[0, \pi/3]$ and $[\pi/3, \pi]$ with rigorous Peano remainder + `98,323` gap-free panels on $[0, \pi]$ (`0.24983225070409895... > 999329/4000000`) + analytical $|z| \ge 8$ tail ($\ge +1.836215$) (plus `35` off-circle 2D check points $\ge +0.261692$ as a redundant numerical sanity check); (b) upper-bound complete root isolation + outward-upper Mahler measure (`0.25336539956890003...`) + `5,229` dyadic panels (`sing_panels = 0`, `integral <= 1.735995206372047e-5`, total `0.25338275952096373 < 253383/1000000`); plus `2` Arb planted numerical controls (`12/12` planted Python total). | **`COMPUTED (256-bit FLINT/Arb)`** | Relies on FLINT/Arb (`python-flint 0.9.0`) ball arithmetic soundness and the analytic bridge below. |
| **Analytic Bridge to $C_{82a}$ & Structural Obstruction Analysis** | Sections 2.1, 3.1, 4.1, 4.2 of `MANUSCRIPT.md` | Self-contained derivations of (a) resultant + discriminant + Fuglede energy non-positivity + superharmonic minimum principle + Northcott finiteness yielding $C_{82a} \ge 999329/4000000$; (b) Doche limit-point prime-sequence construction yielding $C_{82a} \le 253383/1000000$; (c) Proposition 4.1 (2D off-circle support reduction, explicitly conditional on primal existence, strong duality with $\nu^* = \mu^*$, complementary slackness, and $L^* > 0$); and (d) Theorem 4.2 (quantitative asymptotic univariate obstruction). | **`PAPER PROOF (UNREFEREED)`** + **`CONDITIONAL`** on **`CITED`** [1–5, 19] | Not yet formalized inside Lean; not yet externally journal-refereed. |

### 1.4 Explicitly `OPEN` Walls (Non-Goals)

To maintain strict scientific hygiene, the following boundaries are stated up front:

1. **The `1/4 = 0.25` Barrier and Auxiliary-Function Limit Remain `OPEN`:** Our certified lower bound `999,329 / 4,000,000 = 0.24983225` lies strictly below `1/4 = 0.25` (verified by `ZhangZagier82a.lower_record_beats_flammang_and_pr440` and planted Lean control 1). Whether $C_{82a} > 1/4$ or $C_{82a} \le 1/4$, and whether higher-degree or cumulative small cuts in the growing-basis LP limit of `[BMQS]` [7] cross `1/4 = 0.25`, remain strictly `OPEN`.
2. **Exact Value of $C_{82a}$ Remains `OPEN`:** Combining our certified lower bound (`0.24983225`) with our independent PR-#330-free upper bound (`0.253383`) — or with the tighter open PR `#330` candidate (`0.2519694759*`, `CITED`) — still leaves an open interval containing `0.25`.
3. **Upper-Bound Comparison Against Open PR `#330` (`OPEN`):** Our upper bound `0.25338275952096373 < 253,383 / 1,000,000` strictly improves the merged `teorth/optimizationproblems` table record (`[Pin26]` `0.2534449`) using zero PR `#330` or PR `#280` factors, but live open PR `#330` (Pinho merging V. Patankar PR `#280`, candidate `0.2519694759*`) remains tighter on the upper side. Improving below PR `#330` remains `OPEN`.
4. **Full Analytic Lean Formalization and External Peer Review (`OPEN`):** Formalizing complex analysis, FLINT/Arb interval arithmetic, Fuglede energy non-positivity, Doche's limit-point theorem, and Proposition 4.1 / Theorem 4.2 inside Lean, together with external specialist peer review, remains `OPEN`.

---

## 2. Certified Lower Bound: $C_{82a} \ge 999{,}329 / 4{,}000{,}000 = 0.24983225$

### 2.1 Analytic Bridge (`PAPER PROOF (UNREFEREED)` + `CITED` [1–4, 15, 19])

Let $P(X) = a \prod_{i=1}^d (X - \alpha_i) \in \mathbb{Z}[X]$ ($a > 0$) be primitive and irreducible of degree $d$, set $l := (\log a)/d \ge 0$, $\mu := d^{-1}\sum_{i=1}^d \delta_{\alpha_i}$, $g(z) := \log\max(1, |z|) + \log\max(1, |1-z|)$, $T(z) := z(1-z)$, and $S(z) := 1 - z$. Because $X \mapsto 1 - X$ is a ring involution preserving primitivity and irreducibility,
$$h_Z(\alpha) = 2l + \int g\,d\mu.$$

1. **Resultant integrality:** For any auxiliary primitive polynomial $Q_j(w) \in \mathbb{Z}[w]$ of degree $e_j \ge 1$ with positive leading coefficient, let $R_j(z) := Q_j(T(z)) \in \mathbb{Z}[z]$ ($\deg R_j = 2 e_j$). Whenever $P \nmid R_j$, the resultant $\operatorname{Res}(P, R_j) \in \mathbb{Z} \setminus \{0\}$ satisfies $|\operatorname{Res}(P, R_j)| = a^{2 e_j} \prod_{i=1}^d |R_j(\alpha_i)| \ge 1$, whence
   $$\int \log|R_j|\,d\mu \;\ge\; -2 e_j l.$$
2. **Degree-1 exclusion, discriminant, and Fuglede energy inequality:** For degree $d = 1$ (rational numbers $\alpha = p/q \in \mathbb{Q}$ in lowest terms), any sublevel bound $h_Z(\alpha) \le H$ forces $\max(|p|, |q|) \le e^H$, so only finitely many rational numbers satisfy $h_Z(\alpha) \le H$; hence degree-$1$ algebraic numbers cannot affect the essential minimum $C_{82a}$, and we may restrict to $d \ge 2$. For $d \ge 2$, the nonzero integer discriminant $\operatorname{Disc}(P) \in \mathbb{Z} \setminus \{0\}$ gives
   $$\frac{1}{d^2}\sum_{i \neq j} \log|\alpha_i - \alpha_j| \;\ge\; -2\left(1 - \frac{1}{d}\right) l.$$
   Given real Fourier moments $L = a_0 > 0, a_1, \dots, a_K$, define the real signed measure $d\rho(e^{it}) = (L + 2\sum_{k=1}^K a_k \cos(kt))\frac{dt}{2\pi}$ on $\mathbb{T}$ and the symmetrized unit-mass signed reference measure $\nu := (\rho + S_*\rho)/(2L)$ on $\mathbb{T} \cup (1-\mathbb{T})$. Write $U_\eta(z) := \int \log|z - y|\,d\eta(y)$ and $I(\eta, \xi) := \int U_\eta\,d\xi$, $I(\eta) := I(\eta, \eta)$. Because $\nu$ has bounded density on two unit circles, its total variation satisfies $|\nu|(B(z, r)) \le C r$ uniformly for $0 < r < 1$, giving $\int_{|z-y| < \varepsilon} \log(\varepsilon/|z-y|)\,d|\nu|(y) \le C\varepsilon$. Replacing each atom $\delta_{\alpha_i}$ by the uniform probability circle of radius $\varepsilon = 1/d$ yields a measure $\sigma$ with $I(\sigma) \ge d^{-2}\sum_{i \neq j}\log|\alpha_i - \alpha_j| + d^{-1}\log\varepsilon$ and $|I(\sigma, \nu) - \int U_\nu\,d\mu| \le C\varepsilon$. By Fuglede's energy non-positivity for compactly supported zero-mass signed measures of finite energy ($I(\sigma - \nu) \le 0$, proved via $\log u = \frac{1}{2}\int_0^\infty (e^{-t} - e^{-u^2 t})\,dt/t$ and expanding $e^{2t x \cdot y}$ into positive-coefficient squared moments), we have $2 I(\sigma, \nu) - I(\nu) \ge I(\sigma)$, hence
   $$2\int U_\nu\,d\mu - I(\nu) \;\ge\; -2\left(1 - \frac{1}{d}\right) l - \frac{\log d + 2C}{d}.$$
3. **Dual potential and superharmonic reduction to $[0, \pi]$:** For weights $c_j > 0$ obeying the strict leading-coefficient budget $B := L + \sum_{j=1}^m c_j e_j < 1$, define
   $$F(z) := g(z) - \sum_{j=1}^m c_j \log|Q_j(T(z))| - 2L U_\nu(z) + L I(\nu).$$
   Outside $\mathbb{T} \cup (1-\mathbb{T})$ and the finite zero set of $\prod R_j$, $F$ is harmonic; at zeros of $R_j$, $F = +\infty$. Thus $F$ is superharmonic on every connected component of $\mathbb{C} \setminus (\mathbb{T} \cup (1-\mathbb{T}))$. Because $U_\nu(z) = \log|z| + o(1)$ as $|z| \to \infty$, we have $F(z) = 2(1 - B)\log|z| + O(1) \to +\infty$. By the minimum principle for superharmonic functions and exact invariance of $F$ under $S(z) = 1-z$ and $z \mapsto \bar{z}$,
   $$\inf_{z \in \mathbb{C}} F(z) = \inf_{t \in [0, \pi]} F(e^{it}).$$
   If $\inf_{t \in [0, \pi]} F(e^{it}) \ge m_{\mathrm{target}}$, then for every $\alpha \in \overline{\mathbb{Q}}$ of degree $d \ge 2$ outside the explicit finite exceptional set $\mathcal{E} := \{ \alpha \in \overline{\mathbb{Q}} : \prod_{j=1}^5 Q_j(T(\alpha)) = 0 \}$,
   $$h_Z(\alpha) \;\ge\; m_{\mathrm{target}} + 2(1 - B) l + \frac{2L l}{d} - \frac{L(\log d + 2C)}{d}.$$
   Since $1 - B > 0$ and $l \ge 0$, for every $H < m_{\mathrm{target}}$ all algebraic numbers of degree $d \ge 2$ outside $\mathcal{E}$ with $h_Z(\alpha) \le H$ have bounded degree $d \le d_0(H)$, and hence finitely many minimal polynomials by Northcott's finiteness estimate (coefficients bounded by $2^d e^{dH}$). Together with the finiteness of degree-$1$ rationals of height $\le H$, this proves $C_{82a} \ge m_{\mathrm{target}}$.
4. **Explicit Domain Edge-Case Accounting ($z = 0$, $z = 1$, $z = \infty$, and Roots of $Q_1, \dots, Q_5$):**
   - **Neighborhood of $z = \infty$:** Covered rigorously without truncation by the exact analytical tail bound at $R = 8$. Because $1 - B = 4{,}897{,}955{,}330{,}575{,}436 / 10^{16} > 0$, $F(z) = 2(1 - B)\log|z| + O(1) \to +\infty$ as $|z| \to \infty$, and Stage 5 certifies analytically in 256-bit Arb that $F(z) \ge +1.83621557 > 0.24983225$ for every $z \in \mathbb{C}$ with $|z| \ge 8$.
   - **Points $z \in \{0, 1\}$ and all roots of $Q_1 \circ T, \dots, Q_5 \circ T$:** Note that $z = 0$ and $z = 1$ are precisely the roots of $R_1(z) = Q_1(T(z)) = z(1 - z)$, and the primitive sixth roots of unity $e^{\pm i\pi/3}$ are the roots of $R_2(z) = Q_2(T(z)) = z(1 - z) - 1$. Analytically, at every root of $R_j$ ($j = 1, \dots, 5$) we have $-c_j \log|R_j(z)| = +\infty$, hence $F(z) = +\infty$, preserving superharmonicity and local lower semicontinuity; on any unit-circle panel containing a zero of $R_j$ (such as $t = \pi/3$), the interval verifier certifies $F(z) > m_{\mathrm{target}}$ via the upper modulus bound `poly_ub` without evaluating $\log 0$. Arithmetically, the resultant step $\operatorname{Res}(P, R_j) \neq 0$ excludes precisely the finite exceptional set $\mathcal{E} = \{ \alpha \in \overline{\mathbb{Q}} : \prod_{j=1}^5 Q_j(T(\alpha)) = 0 \}$, whose cardinality is at most $\sum_{j=1}^5 2 \deg Q_j = 34$ (explicitly containing $0$, $1$, and $e^{\pm i\pi/3}$). Because the *essential* minimum $C_{82a} = \sup\{ H \in \mathbb{R} : \#\{\alpha \in \overline{\mathbb{Q}} : h_Z(\alpha) \le H\} < \infty \}$ depends only on finiteness of the sublevel set, excluding any fixed finite exceptional set $\mathcal{E}$ of at most `34` algebraic numbers cannot change $C_{82a}$.

### 2.2 Certificate Specification and 256-Bit FLINT/Arb Certification (`PROVED` + `COMPUTED (256-bit FLINT/Arb)`)

Our lower-bound certificate `data/lower_record_K1600.cert` (mirrored identically in `data/lower_certificate.json`) uses common denominator $D = 10^{16}$, Fourier degree $K = 1600$, mass $L = a_0 = 866{,}791{,}644{,}146{,}034 / 10^{16}$, target $999{,}329 / 4{,}000{,}000 = 0.24983225$, and the five primitive integer polynomials $Q_1, \dots, Q_5 \in \mathbb{Z}[w]$:

| Index | Polynomial $Q_j(w)$ | $\deg Q_j$ | Weight Numerator $w_j$ ($c_j = w_j / 10^{16}$) | Exact Budget Contribution $w_j \deg Q_j$ |
|---:|---|---:|---:|---:|
| $Q_1$ | $w$ | `1` | `2,239,227,748,839,148` | `2,239,227,748,839,148` |
| $Q_2$ | $w - 1$ | `1` | `1,745,571,079,887,102` | `1,745,571,079,887,102` |
| $Q_3$ | $w^3 + w^2 - 2w + 1$ | `3` | `19,465,381,676` | `58,396,145,028` |
| $Q_4$ | $w^4 - 2w^3 + 4w^2 - 3w + 1$ | `4` | `46,715,756,284,297` | `186,863,025,137,188` |
| $Q_5$ | $w^8 - 3w^7 + 8w^6 - 16w^5 + 26w^4 - 27w^3 + 17w^2 - 6w + 1$ | `8` | `7,941,596,908,758` | `63,532,775,270,064` |
| $a_0$ | Reference measure mass $L$ | — | `866,791,644,146,034` | `866,791,644,146,034` |
| **Total** | **Exact budget $B = L + \sum c_j \deg Q_j$** | — | — | **`5,102,044,669,424,564 / 10^16`** |

Slack $1 - B = 4{,}897{,}955{,}330{,}575{,}436 / 10^{16} > 0$ (`ZhangZagier82a.lower_record_budget_exact`, `ZhangZagier82a.lower_record_structural_valid`).

On $z = e^{it}$ ($t \in [0, \pi]$), writing $s = |1 - e^{it}|^2 = 2 - 2\cos t$, $f(t) = \frac{1}{2}\log\max(1, s)$, $p(u) = \sum_{k=1}^K (a_k/k) u^k$, and $v(t) = 1 - e^{it}$ on $[0, \pi/3]$ versus $v(t) = (1 - e^{it})^{-1}$ on $[\pi/3, \pi]$, term-by-term Fourier integration gives $V(t) = 2L U_\nu(e^{it}) = L f(t) - \operatorname{Re} p(e^{it}) - \operatorname{Re} p(v(t))$ and
$$E = L I(\nu) = \frac{1}{2L}\left(-\sum_{k=1}^K \frac{a_k^2}{k} + \frac{1}{\pi}\int_0^\pi D(t) V_{\mathrm{cross}}(t)\,dt\right), \qquad F(e^{it}) = f(t) - V(t) + E - \sum_{j=1}^5 c_j \log|Q_j(T(e^{it}))|.$$

In Stage 5 of `scripts/verify_bundle.py`, 256-bit FLINT/Arb certifies every component with strict outward rounding:
1. **Energy $E = L I(\nu)$:** Computes the exact same-circle sum $-\sum_{k=1}^{1600} a_k^2 / k$ plus Composite Simpson separately on $[0, \pi/3]$ and $[\pi/3, \pi]$ with $N_{\mathrm{sim}} = 98{,}304$ ($6 \mid N_{\mathrm{sim}}$, so $\pi/3$ is an exact even node), evaluating $D(t_j)$ via C-speed 256-bit Arb DFT (`flint.acb.dft`), evaluating $p(v(t_j))$ via **block-64 polar evaluation** (avoiding $\sqrt{2}^K$ rectangular complex-ball radius inflation at $K = 1600$), and adding the rigorous Peano remainder $\pm M_4 h^4 / 180$ directly into the Arb ball radius ($E \in [\pm 1.43 \times 10^{-9}]$, outward lower endpoint $\ge -1.225573964362681 \times 10^{-9}$).
2. **Global gap-free coverage of $[0, \pi]$:** Reuses exact DFT values of $B_0(t_j) = f(t_j) - V(t_j) + E$ across all `98,304` grid panels with exact 2nd-order chord bounds ($|B_0''| \le M_{2, B_0}$) and exact cancellation-free C-speed Taylor shifts $Q_j(w_0 + \delta) = Q_j(\text{acb\_poly}([w_0, 1]))$; any panel not cleared on pass 1 recurses into adaptive monotonicity + 2nd-order Taylor + chord bisection. For `lower_record_K1600.cert`, `98,285` panels clear on pass 1 and `38` subpanels clear at depth `1` (`98,323` certified panels total, zero gaps), proving
   $$\inf_{t \in [0, \pi]} F(e^{it}) \;\ge\; 0.24983225070409895 \;>\; \frac{999{,}329}{4{,}000{,}000} = 0.24983225 \quad (\text{margin } \ge +7.040989 \times 10^{-10}).$$
3. **Analytical large-$|z|$ tail and redundant 2D numerical sanity check:** Analytically certifies $F(z) \ge +1.83621557 > 0.24983225$ for ALL $|z| \ge R = 8$. Together with item 2 and the superharmonic minimum principle on $\mathbb{C} \setminus (\mathbb{T} \cup (1-\mathbb{T}))$, this completes global coverage of $\mathbb{C}$. As a redundant numerical sanity check (not required for coverage), Stage 5 also evaluates `35` off-circle 2D complex points inside $\{ \operatorname{Re}(z) \ge 1/2, \operatorname{Im}(z) \ge 0, |z| \le 8 \} \setminus (\mathbb{T} \cup (1-\mathbb{T}))$ (minimum $\ge +0.26169226 > 0.24983225$).

---

## 3. Independent PR-#330-Free Certified Upper Bound: $C_{82a} \le 253{,}383 / 1{,}000{,}000 = 0.253383$

### 3.1 Analytic Bridge: Doche Limit-Point Construction (`PAPER PROOF (UNREFEREED)` + `CITED` [5, 11])

Let $Q(w) = \prod_{j=1}^r R_j(w)^{m_j} \in \mathbb{Z}[w]$ be monic of degree $D = \sum_j m_j \deg R_j$ ($m_j \in \mathbb{Z}_{>0}$) and let $A(w) = \prod_{i=1}^s S_i(w)^{q_i}$ ($S_i \in \mathbb{Z}[w]$ nonzero, $q_i \in \mathbb{Q}_{>0}$) satisfy:
- **(H1)** Every denominator factor $R_j(w)$ is monic (`lc == 1`) with $m_j > 0$;
- **(H2)** Strict degree condition $\deg A := \sum_i q_i \deg S_i < D$;
- **(H3)** Exact coprimality $\gcd(S_i, R_j) = 1$ in $\mathbb{Q}[w]$ for all active pairs $(i, j)$.

Following Doche [5, eq. (9)] and the direct prime-sequence proof in `[Pin26]` [11], let $b \in \mathbb{Z}_{>0}$ be a common denominator of all $q_i$ and set $U(z) := \prod_i S_i(T(z))^{b q_i}$ and $W(z) := Q(T(z))^b$. Then $U, W \in \mathbb{Z}[z]$ are coprime, $W$ is monic up to sign of degree $2 b D$, and $\deg U < \deg W$. For each prime $p$, the symmetric monic-up-to-sign integer polynomial $G_p(z) := (U(z)^p - W(z)^p)/(U(z) - W(z))$ has degree $2 b D (p - 1)$, and $G_p, G_{p'}$ are pairwise coprime for distinct primes $p \neq p'$. Because $G_p(1 - z) = G_p(z)$, the root-average of $h_Z$ over $G_p$ equals $2 \log M(G_p) / \deg G_p$, which by Jensen's formula in $z$ and phase converges as $p \to \infty$ to
$$B_{\mathrm{upper}} := \frac{\log M(Q \circ T)}{D} + \frac{1}{\pi}\int_0^\pi \max\left(0,\, \frac{\log|A(T(e^{it}))|}{D} - \frac{\log|Q(T(e^{it}))|}{D}\right) dt.$$
Each $G_p$ has an irreducible factor whose roots satisfy $h_Z(\alpha) \le 2\log M(G_p)/\deg G_p$, and pairwise coprimality yields infinitely many distinct algebraic numbers with $\limsup h_Z(\alpha) \le B_{\mathrm{upper}}$. Hence $C_{82a} \le B_{\mathrm{upper}}$.

### 3.2 Certificate Specification and 256-Bit FLINT/Arb Certification (`PROVED` + `COMPUTED (256-bit FLINT/Arb)`)

Starting strictly from the published `[Pin26]` factor library (Doche [4, 5], Grinsztajn [9], Épi [10], Pinho [11]; zero factors taken from open PR `#330` or PR `#280`), unimodular $Q_5$-preconditioned ideal LLL-basis descent discovered five active higher-degree monic denominators of degrees `56`, `100`, and `112`. Solving the joint Doche LP at $M = 65{,}536$ and rationalizing yields `data/upper_certificate.json` (`10` monic denominators, `19` coprime numerators, common denominator $q_{\mathrm{den}} = 2^{20} = 1{,}048{,}576$):

| Denominator Factor | Deg | Multiplicity $m_j$ | Origin |
|---|---:|---:|---|
| `Q1` | `28` | `576,335` | Doche (`[Pin26]` library, `CITED`) |
| `Q2` | `28` | `194,610` | Doche (`[Pin26]` library, `CITED`) |
| `P7` | `12` | `41,716` | Doche (`[Pin26]` library, `CITED`) |
| `P9` | `16` | `702,508` | Doche (`[Pin26]` library, `CITED`) |
| `Ed5` | `28` | `98,426` | Épi (`[Pin26]` library, `CITED`) |
| `ub56_Q1Ed5_s0_st0` | `56` | `125,095` | Ideal LLL descent (this work) |
| `ub100_Q1Q2Ed5P9_s0_st0` | `100` | `9,632` | Ideal LLL descent (this work) |
| `ub100_Q1Q2Ed5P9_s0_st1` | `100` | `103,836` | Ideal LLL descent (this work) |
| `ub112_Q1Q2Ed5P9P7_s1_st1` | `112` | `95,008` | Ideal LLL descent (this work) |
| `ub112_Q1Q2Ed5P9P7_s1_st2` | `112` | `311,820` | Ideal LLL descent (this work) |
| **Total Denominator Degree $D$** | — | **`99,999,964`** | Exact (`ZhangZagier82a.upper_record_degrees_exact`) |

The `19` active numerator factors (all from the published `[Pin26]` library, degrees `1` through `42`) have exact total degree $\deg A = 97{,}104{,}926{,}568{,}715 / 1{,}048{,}576 \approx 92{,}606{,}474.47 < D = 99{,}999{,}964$ ($\deg A / D \approx 0.92606508 < 1$), and exact coprimality $\gcd(S_i, R_j) = 1$ holds for all $19 \times 10 = 190$ pairs (verified in both pure-Python stdlib Stage 2 and FLINT Stage 5 of `scripts/verify_bundle.py`).

**Multiprecision Replay Note:** The degree-100 and degree-112 denominator factors in `data/upper_certificate.json` have integer coefficients reaching approximately `2e24`. Standard IEEE-754 `float64` root finders (such as `numpy.roots`) suffer severe catastrophic cancellation on these polynomials; independent Mahler-measure replays therefore require exact integer or multiprecision arithmetic (for example 256-bit FLINT/Arb root isolation or exact Python-integer Graeffe iteration).

In Stage 5 of `scripts/verify_bundle.py`, 256-bit FLINT/Arb certifies:
- Complete root isolation of all $2 \deg R_j$ roots of each irreducible factor of $R_j(z(1-z))$ (with exact multiplicity count check), giving outward-upper Mahler measure $\log M(Q \circ T)/D \le 0.25336539956890003$;
- Gap-free dyadic-panel integration over $[0, \pi]$ via exact C-speed Taylor shifts (`5,229` panels: `1,742` zero panels, `3,405` positive panels, `82` mixed panels, `0` singular panels, `max_depth = 16`), giving outward-upper integral $\le 1.735995206372047 \times 10^{-5}$;
- Combined strict outward upper bound
  $$C_{82a} \;\le\; 0.25338275952096373 \;<\; \frac{253{,}383}{1{,}000{,}000} = 0.253383 \;<\; 0.2534449 \quad (\text{margin below target } \ge 2.40479 \times 10^{-7}).$$

### 3.3 Literature and Live Frontier Comparison (`2026-11-28`)

| Bound Type | Source / Reference | Value / Target | Status (`2026-11-28`) | Evidence |
|---|---|---|---|---|
| Lower | Zhang [1] (`[Zha95]`) | $> 0$ | Published theorem | `CITED` |
| Lower | Zagier [2] (`[Zag93]`, $\frac{1}{2}\log\phi$) | `0.2406059` | Published calibration | `CITED` (external replay `0.2406059012`) |
| Lower | Doche [4] (`[Doc01a]`) | `0.24824` | Published calibration | `CITED` (external replay `0.2482477806`) |
| Lower | Flammang [6] (`[F18]`, 24 polys) | `0.24874` | Merged table record | `CITED` (external replay `0.2487458038`) |
| Lower | Giraudin [13] (2026) | `0.2497815` | Preprint | `CITED` |
| Lower | Tomar [14] (2026) | `0.24982933` | Preprint | `CITED` |
| Lower | Open PR `#440` [15] (`willk30`, $K = 1000$) | `19518/78125 = 0.2498304*` | Live open PR `#440` | `CITED` (external replay `0.2498305288`) |
| **Lower (This Work)** | **`data/lower_record_K1600.cert` ($K = 1600$)** | **`999329/4000000 = 0.24983225`** | **Improves merged & PR `#440`** | **`PROVED` (Lean core) + `COMPUTED (256-bit FLINT/Arb)` (`0.2498322507...`) + `CONDITIONAL`** |
| Lower (5-poly ceiling) | Continuous $K = \infty$ 5-poly supremum | `~0.24983269` | Theoretical 5-poly limit | `COMPUTED` ($N = 1800, 2000$ GL primal QP) |
| Benchmark | Landmark threshold $1/4$ | `0.25000000` | Uncrossed from below | **`OPEN`** |
| Upper | Open PR `#330` [16] (Pinho + Patankar `#280`) | `0.2519694759*` | Live open PR `#330` (tighter) | `CITED` |
| **Upper (This Work)** | **`data/upper_certificate.json` (PR-#330-free)** | **`253383/1000000 = 0.253383`** | **Improves merged `[Pin26]`** | **`PROVED` (Lean core) + `COMPUTED (256-bit FLINT/Arb)` (`0.2533827595...`) + `CONDITIONAL`** |
| Upper | Pinho [11] (`[Pin26]`, replayed [12] `[T2026c]`) | `0.2534449` | Merged table record | `CITED` (external replay `0.2534446970`) |
| Upper | Dresden [8] (`[D03]`, Section 7) | `0.39679` | Historical merged row | `CITED` |

---

## 4. Potential-Theoretic Obstructions on the `1/4 = 0.25` Barrier

To diagnose why the continuous five-polynomial relaxation saturates at `~0.24983269 < 0.25`, we analyze the two structural levers of the dual lower-bound problem.

### 4.1 Proposition 4.1: Conditional 2D Off-Circle Support Reduction (`PAPER PROOF (UNREFEREED)` + `CONDITIONAL` + `COMPUTED`)

**Proposition 4.1 (Conditional on Primal Existence, Strong Duality, Complementary Slackness, and $L^* > 0$).** *Fix a finite set of primitive integer polynomials $Q_1, \dots, Q_m \in \mathbb{Z}[w]$, and assume:*
- *(a) a primal optimal probability measure $\mu^*$ exists minimizing $\int g\,d\mu$ subject to $\int \log|Q_j \circ T|\,d\mu \ge 0$ ($j = 1, \dots, m$) and $I(\mu) \ge 0$;*
- *(b) strong duality holds with dual variables $(c_j^*, L^*)$ obeying $c_j^* \ge 0$, $L^* > 0$, $B^* := L^* + \sum_{j=1}^m c_j^* \deg Q_j < 1$, and optimal dual reference measure $\nu^* = \mu^*$, giving dual potential $F^*(z) := g(z) - \sum_{j=1}^m c_j^* \log|Q_j(T(z))| - 2 L^* U_{\mu^*}(z) + L^* I(\mu^*)$; and*
- *(c) complementary slackness holds: $\operatorname{supp}(\mu^*) \subseteq \operatorname{argmin}_{z \in \mathbb{C}} F^*(z)$.*

*Then $\operatorname{supp}(\mu^*) \subseteq \mathbb{T} \cup (1-\mathbb{T})$. Consequently, under hypotheses (a)–(c) with $L^* > 0$, restricting the dual reference measure $\nu$ to $\mathbb{T} \cup (1-\mathbb{T})$ loses zero dual value.*

*Proof (`PAPER PROOF (UNREFEREED)`, conditional on (a)–(c) and $L^* > 0$).* Consider the open complement $U := \mathbb{C} \setminus (\mathbb{T} \cup (1-\mathbb{T}))$. On every connected component $V$ of $U$, $g(z) = \log^+|z| + \log^+|1-z|$ is harmonic, $-\sum_{j=1}^m c_j^* \log|Q_j(T(z))|$ is superharmonic, and because $\mu^*$ is a nonnegative probability measure and $L^* > 0$, the logarithmic potential $-2 L^* U_{\mu^*}(z) = 2 L^* \int (-\log|z - y|)\,d\mu^*(y)$ is superharmonic everywhere on $\mathbb{C}$ with distributional Laplacian $-\Delta(-2 L^* U_{\mu^*}) = 4\pi L^* \mu^* \ge 0$. Hence $F^*$ is superharmonic on every connected component $V$ of $U$ and satisfies $F^*(z) = 2(1 - B^*)\log|z| + O(1) \to +\infty$ as $|z| \to \infty$. Suppose for contradiction that $\mu^*(U) > 0$, so there exists a connected component $V$ of $U$ with $\mu^*(V) > 0$. By complementary slackness (c), there exists a point $z_0 \in \operatorname{supp}(\mu^*) \cap V$ at which $F^*$ attains its global minimum $m^* := \inf_{z \in \mathbb{C}} F^*(z)$. By the minimum principle for superharmonic functions on the connected open set $V$, a superharmonic function attaining its global minimum at an interior point $z_0 \in V$ must be identically constant ($F^* \equiv m^*$) on all of $V$. On the unbounded component of $U$, constancy is contradicted directly by $F^*(z) \to +\infty$ as $|z| \to \infty$. On any bounded component $V$ of $U$, constancy $F^* \equiv m^*$ forces the distributional Laplacian $-\Delta F^*$ to vanish identically on $V$; however, since $-\Delta F^* \ge 4\pi L^* \mu^*$ as nonnegative Radon measures on $V$ and $L^* > 0$, this forces $\mu^*(V) = 0$, contradicting $\mu^*(V) > 0$. Therefore $\mu^*(U) = 0$, i.e., $\operatorname{supp}(\mu^*) \subseteq \mathbb{T} \cup (1-\mathbb{T})$. $\square$

*Remark on hypotheses (a)–(c) and the $L^* = 0$ boundary case:* Proving existence and strong duality (a)–(b) for this specific quadratic-energy relaxation is outside our formalization scope (compare `[BMQS]` [7] for strong duality in the general LP framework). For the pure auxiliary-function case $L^* = 0$ (no logarithmic-energy term), $-\Delta(-2 L^* U_{\mu^*}) = 0$, so the distributional-Laplacian argument above does not rule out a hypothetical zero-free bounded component of $U$ on which $F^*$ is identically constant; excluding interior support at $L^* = 0$ requires verifying non-constancy of $F^*$ on each bounded component directly (for example via zeros of $\prod (Q_j \circ T)$ inside that component).

*Numerical corroboration (`COMPUTED`):* Augmenting the circle basis with `24` symmetric disjoint off-circle uniform disks (inside the lens, crescents, and exterior; Fuglede PSD verified with $\lambda_{\min}(Q) = 2.4571 \times 10^{-2} > 0$) changed the global 2D dual optimum by only `+3.944e-9` (5 polynomials) and `+3.585e-9` (Flammang's 24 polynomials) — discretization noise well below `10^{-6}`.

### 4.2 Theorem 4.2: Quantitative Asymptotic Univariate Obstruction (`PAPER PROOF (UNREFEREED)` + `COMPUTED`)

**Theorem 4.2 (Quantitative Asymptotic Obstruction for High-Degree Univariate Cuts).** *Let $\mu^*$ be a compactly supported probability measure on $\mathbb{C}$ with finite logarithmic energy $I(\mu^*) \ge 0$ satisfying the linear ball-growth bound $|\mu^*|(B(z, r)) \le C r$ uniformly for $0 < r \le 1/2$ (in particular, any bounded-density measure on $\mathbb{T} \cup (1-\mathbb{T})$). Then for EVERY squarefree primitive polynomial $Q(w) \in \mathbb{Z}[w]$ of degree $d \ge 1$ with leading coefficient $a \ge 1$ and $Q(1/4) \neq 0$,*
$$\frac{1}{d}\int \log|Q(T(z))|\,d\mu^*(z) \;\ge\; I(\mu^*) + \frac{\log a}{2 d^2} - \frac{\log(2d) + 2C}{2d} \;\ge\; -\frac{\log(2d) + 2C}{2d}.$$
*In particular, along any sequence of distinct irreducible $Q_n \in \mathbb{Z}[w]$ with $\deg Q_n \to \infty$,*
$$\liminf_{n \to \infty} \frac{1}{\deg Q_n}\int \log|Q_n(T(z))|\,d\mu^*(z) \;\ge\; I(\mu^*) \;\ge\; 0.$$

*Proof (`PAPER PROOF (UNREFEREED)`).* Write $R(z) := Q(z(1-z)) = (-1)^d a \prod_{j=1}^{2d}(z - \beta_j) \in \mathbb{Z}[z]$. Because $Q$ is squarefree and $Q(1/4) \neq 0$, the $2d$ roots $\beta_1, \dots, \beta_{2d} \in \mathbb{C}$ are pairwise distinct, so the discriminant $\operatorname{Disc}(R) \in \mathbb{Z} \setminus \{0\}$ satisfies $1 \le |\operatorname{Disc}(R)| = a^{4d - 2} \prod_{i \neq j} |\beta_i - \beta_j|$. Taking logarithms and dividing by $(2d)^2$ gives
$$\frac{1}{(2d)^2}\sum_{i \neq j} \log|\beta_i - \beta_j| \;\ge\; -\left(1 - \frac{1}{2d}\right)\frac{\log a}{d}.$$
Let $\mu_R := (2d)^{-1}\sum_{j=1}^{2d} \delta_{\beta_j}$ and let $\sigma_{R,\varepsilon}$ be obtained by replacing each atom $\delta_{\beta_j}$ with the uniform probability circle of radius $\varepsilon := 1/(2d)$. By circle-averaging of $\log|x - y|$, $I(\sigma_{R,\varepsilon}) \ge (2d)^{-2}\sum_{i \neq j}\log|\beta_i - \beta_j| + (2d)^{-1}\log\varepsilon$ and $|I(\sigma_{R,\varepsilon}, \mu^*) - \int U_{\mu^*}\,d\mu_R| \le C\varepsilon = C/(2d)$. Since $\sigma_{R,\varepsilon} - \mu^*$ is a compactly supported zero-mass signed measure of finite energy, Fuglede's theorem yields $I(\sigma_{R,\varepsilon} - \mu^*) \le 0$, i.e., $2 I(\sigma_{R,\varepsilon}, \mu^*) \ge I(\mu^*) + I(\sigma_{R,\varepsilon})$. By Fubini's theorem,
$$\frac{1}{d}\int \log|Q(T(z))|\,d\mu^*(z) = \frac{\log a}{d} + 2\int U_{\mu^*}\,d\mu_R \ge \frac{\log a}{d} + I(\mu^*) + I(\sigma_{R,\varepsilon}) - \frac{C}{d} \ge I(\mu^*) + \frac{\log a}{2 d^2} - \frac{\log(2d) + 2C}{2d}.$$
Since $a \ge 1$ and $I(\mu^*) \ge 0$, the stated bounds follow immediately. $\square$

*Scope caveat on Theorem 4.2 and empirical search probes (`COMPUTED`):* Theorem 4.2 is strictly an **asymptotic** lower bound with an uncomputed ball-growth constant $C$ for $\mu^*$. At small and moderate degrees ($d \le 40$), the right-hand side $-(\log(2d) + 2C)/(2d)$ is approximately $-0.055 - C/40$ and does **not** exclude low-degree violating polynomials — indeed, the active degree-8 factor $Q_5$ itself has integral approximately `-0.08627` when removed from the pool. Separately from Theorem 4.2, targeted numerical searches against the five-polynomial primal equilibrium measure $\mu^*$ (which satisfies $I(\mu^*) \approx 0$ at optimality, matching $E = L I(\nu) \approx 0$ in `lower_record_K1600.cert`) tested finite named polynomial pools and heuristic probes: all `20` remaining Flammang polynomials, all `38` `[Pin26]` polynomials, all `44` PR `#330` polynomials, `53,120` coprime $U \pm W$ combinations up to degree `18`, 80-digit residue-class CVP probes across degrees `3..40` (validated by positive-control rediscovery of $Q_5$ at `-0.08627` when removed), and `23` non-discriminant quadratic resultant kernels. None of these finite probes produced a violating cut (minimum non-active univariate integral $= +0.06983$; minimum quadratic resultant kernel $= +0.08997$).

*Relation to potential-theoretic obstruction literature (`CITED`) and `OPEN` heuristic status:* These results sit alongside the classical potential-theoretic literature on auxiliary-function bounds: Smyth's measure and linear-programming trace methods [3, 19], Aguirre and Peral's trace-problem study with an appendix by J.-P. Serre (`2008`) [17], A. Smith's (`2021`, `arXiv:2111.12660`) construction of algebraic integers with conjugates approaching prescribed equilibrium distributions [18], and the linear-programming duality theorem of Burgos Gil, Menares, Qu, and Sombra (`2026`, `arXiv:2601.18978`, `[BMQS]`) [7], which proves that the classical lower- and upper-bound methods are dual in the sense of linear programming, establishes **strong duality** closing the gap around the essential minimum from both ends, shows realization by generic sequences of algebraic integers, and proves computability whenever the associated Green function is computable. Theorem 4.2 is fully compatible with `[BMQS]`: it bounds only the *per-degree* negative excursion of any single separable factor $Q \in \mathbb{Z}[w]$ against a fixed bounded-density measure $\mu^*$ with $I(\mu^*) \ge 0$ by $O((\log d)/d)$ as $d \to \infty$. As an explicit `OPEN` heuristic note, Theorem 4.2 does **not** rule out (i) undiscovered violating polynomials at low or intermediate degrees (for example degrees `41` through `1000`, where $-(\log(2d) + 2C)/(2d)$ is not small), (ii) cumulative gains from many small polynomial cuts in the growing-basis `[BMQS]` limit, or (iii) the possibility that $C_{82a} \le 1/4$ itself. Whether $C_{82a}$ exceeds `1/4 = 0.25` remains strictly `OPEN`.

---

## 5. Pre-Registered Prediction Accounting

Before running any optimization or polynomial search, five falsifiable predictions (`P1`–`P5`) were sealed by SHA-256 (`6d87cd828602d2e7b3acc3a7bab0bc38ad52a674fff6a3b2918cbc97567c4411`):

- **P1 (Off-circle 2D measures cannot beat $\mathbb{T} \cup (1-\mathbb{T})$):** Supported conditionally by Proposition 4.1 (`PAPER PROOF (UNREFEREED)`, conditional on primal existence, strong duality with $\nu^* = \mu^*$, complementary slackness, and $L^* > 0$) and numerically corroborated (`COMPUTED`, off-circle delta $\le 4 \times 10^{-9}$).
- **P2 (Continuous 5-poly ceiling in `[0.2498304, 0.24986]` and below `0.25`):** Confirmed (`COMPUTED`: `~0.24983269` via $N = 1800, 2000$ 2-point Gauss-Legendre primal QP).
- **P3 (Expanded polynomial pool beats PR `#440` by $\ge 10^{-4}$ and crosses `0.25`):** Partially falsified (`COMPUTED`). We improved PR `#440` (`0.2498304 -> 0.24983225`, `+1.85e-6`), while the predicted `+1.0e-4` jump and `0.25` crossing did not occur because our targeted finite polynomial pools and residue-class CVP probes through degree `40` found `0` violating polynomials outside $\{Q_1, \dots, Q_5\}$.
- **P4 (Independent PR-#330-free upper bound beats merged `[Pin26]` `0.2534449` with honest comparison against PR `#330`):** Confirmed (`COMPUTED (256-bit FLINT/Arb)`: `0.2533827595... < 253383/1000000 < 0.2534449`; open PR `#330` at `0.2519694759*` remains tighter).
- **P5 (Full 256-bit FLINT/Arb global certification + standalone Lean `4.34.1` B3+/B4+ guard core + zero-write zero-`assert` verifier):** Confirmed (`PROVED` + `COMPUTED (256-bit FLINT/Arb)`).

---

## 6. Standalone Lean `4.34.1` Guard Core and Offline Verification Architecture

### 6.1 Lean `4.34.1` Module Summary (`PROVED`)

`lean/ZhangZagier82aCertified.lean` imports zero Mathlib declarations, compiles cleanly under `lean -DwarningAsError=true`, and replays via `lean/CheckReplay.lean` at `trustLevel = 0` (`184` kernel constants, `16` target theorems, `119` local definitions, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `0` custom axioms). The table below gives the exact literal statement proved for every target theorem, explicitly distinguishing structural certificate checks, scaled-complex symmetries, and elementary arithmetic guard lemmas:

| Target Theorem (`ZhangZagier82a.*`) | Exact Kernel Axioms | Category & Literal Statement Proved |
|---|---|---|
| `T_sym_one_minus` | `[Quot.sound, propext]` | Scaled-complex symmetry: `Tmap (invOneMinus z) = Tmap z` for all `z : ScaledC` |
| `T_sym_conj` | `[propext]` | Scaled-complex symmetry: `Tmap (conjC z) = conjC (Tmap z)` |
| `norm_swap_one_minus` | `[Quot.sound, propext]` | Scaled-complex symmetry: `invOneMinus` swaps `normSqNum` and `oneMinusNormSqNum` |
| `norm_conj_invariant` | `[propext]` | Scaled-complex symmetry: `conjC` preserves `normSqNum` and `oneMinusNormSqNum` |
| `fundamental_domain_valid` | `[Quot.sound, propext]` | Scaled-complex reduction: `2 * (toFundamentalDomain z).x >= s` and `y >= 0` |
| `lucas_norm_identity` | `[Quot.sound, propext]` | Auxiliary ring identity (not invoked by main bound chain): `z * w = 1 -> (z+w)*(z*zm+w*wm) = (z*(z*zm)+w*(w*wm)) + (zm+wm)` |
| `nonzero_int_resultant_ge_one` | `[Quot.sound, propext]` | Arithmetic guard lemma (no resultant definition): $r \neq 0 \Rightarrow 1 \le |r|$ (`r.natAbs`) |
| `strict_budget_implies_pos_tail_slope` | `[Quot.sound, propext]` | Arithmetic guard lemma (no complex tail): `B_num < D -> 0 < 2 * (D - B_num)` |
| `qLt_trans` | `[propext]` | Arithmetic guard lemma: exact rational strict-order transitivity |
| `superharmonic_global_bound` | `[propext]` | Arithmetic guard lemma (rational bookkeeping, no harmonic analysis): `t < fc` and `t < ft` and `(fc <= fz or ft <= fz) -> t < fz` |
| `lower_record_structural_valid` | `[propext]` | Lower cert full-coefficient check: primitivity (`gcd = 1`), positive lead, distinctness, `B < D` |
| `lower_record_budget_exact` | `[]` | Lower cert exact integer budget `5102044669424564` and slack `4897955330575436` |
| `lower_record_beats_flammang_and_pr440` | `[]` | Exact rational comparisons: `24874/100000 < 999329/4000000`, `19518/78125 < 999329/4000000`, `< 1/4` |
| `upper_record_structural_valid` | `[]` | Upper cert **hand-transcribed** `deg`/`mult`/`lc` metadata check (`lc = 1`, positive `mult`, `deg A < D`; tied to full JSON coefficients by Python Stage 2) |
| `upper_record_degrees_exact` | `[]` | Upper cert exact `D = 99999964` and `deg A * 2^20 = 97104926568715` |
| `upper_record_beats_pin26_and_brackets` | `[]` | Exact rational comparisons: `999329/4000000 < 253383/1000000 < 2534449/10000000` |

All `16` canonical `DECL_TYPE` SHA-256 digests and all `119` canonical `LOCAL_DECL` helper SHA-256 digests (plus bundle SHA-256 `be591109ccdac83617752f0d5b6e3be10ed0cb8939135a7cc6831b4564441df6`) are pinned and re-hashed independently in Python by `scripts/verify_bundle.py`. All `8/8` planted Lean controls in `lean/ZhangZagier82aCertified_planted_fail.lean` (false `> 1/4` claim, `B = 1`, non-primitive `2*Q_2`, negative lead `-Q_2`, duplicate polynomial, non-monic upper denominator `lc = 2`, `deg A >= D`, and false claim of beating open PR `#330`) are genuinely refuted by Lean kernel `decide`.

### 6.2 Multi-Stage Offline Verifier (`scripts/verify_bundle.py`)

`scripts/verify_bundle.py` contains `0` Python AST `assert` statements, runs safely under `python -B -O -I`, writes `0` bytes inside the unpacked bundle directory, imports `flint` lazily only in Stage 5 (so `--exact-stdlib --skip-lean` runs with zero third-party packages), and supports `--exact-stdlib`, `--skip-lean`, `--only-lean`, and fail-closed `--lean <path>` / `LEAN_BIN`. In default mode it executes:
- **Stage 0:** Zero-assert AST check, exact `12`-file / `3`-dir manifest, `SHA256SUMS.txt` (`11/11`), and pinned SHA-256 of all `4` `data/` files.
- **Stage 1:** Pure-Python stdlib lower-certificate parsing, C82F1 <-> JSON exact equality, structural/budget/record inequalities, exact same-circle rational energy sum, and receipt outward-rounding validation.
- **Stage 2:** Pure-Python stdlib upper-certificate full-coefficient monicity, `deg A < D`, exact `190`-pair coprimality $\gcd(S_i, R_j) = 1$, and Lean-to-data coefficient/parameter parity (`check_lean_data_parity`).
- **Stage 3:** Strict numeric, citation, and hygiene parity across `data/`, `lean/`, `MANUSCRIPT.md`, and `README.md`.
- **Stage 4:** `10/10` isolated `python -O -I` planted Python stdlib negative controls rejected (`exit = 1`).
- **Stage 5:** Full 256-bit FLINT/Arb global certification of `data/lower_record_K1600.cert` and `data/upper_certificate.json`, strict outward-rounding parity with `data/arb_certification_receipt.json`, plus `2` Arb planted numerical counterexample controls (`12/12` planted Python total).
- **Stage 6:** Standalone Lean `4.34.1` temp-dir compile (`-DwarningAsError=true`), `CheckReplay.lean` `trustLevel = 0` replay (`16/16` targets + `119/119` helpers pinned), and `8/8` planted Lean refutations.

---

## 7. References (Shoulders of Giants)

- [1] S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. 8 (1995), no. 1, 187–221. (`[Zha95]`)
- [2] D. Zagier, *Algebraic numbers close to both 0 and 1*, Math. Comp. 61 (1993), no. 203, 485–491. (`[Zag93]`)
- [3] C. J. Smyth, *On the measure of totally real algebraic integers*, J. Austral. Math. Soc. Ser. A 30 (1980/81), no. 2, 137–149. (`[S80]`)
- [4] Ch. Doche, *On the spectrum of the Zhang–Zagier height*, Math. Comp. 70 (2001), no. 233, 419–430. (`[Doc01a]`)
- [5] Ch. Doche, *Zhang–Zagier heights of perturbed polynomials*, J. Théor. Nombres Bordeaux 13 (2001), no. 1, 103–110. (`[Doc01b]`)
- [6] V. Flammang, *On the Zhang–Zagier measure*, Int. J. Number Theory 14 (2018), no. 10, 2663–2671. (`[F18]`)
- [7] J. I. Burgos Gil, R. Menares, B. Qu, and M. Sombra, *Closing the gap around the essential minimum of height functions with linear programming*, arXiv:2601.18978 (v1 January 2026; v2 March 2026). (`[BMQS]`)
- [8] G. P. Dresden, *Sums of heights of algebraic numbers*, Math. Comp. 72 (2003), no. 243, 1487–1499. (`[D03]`)
- [9] M. Grinsztajn, *Code and certification data for an improved C82 Zhang–Zagier bound*, GitHub repository `maaxgrin/zhang-zagier-c82-bound` (2026). (`[Gri26]`)
- [10] Épi (BakeLab), *Zhang–Zagier C82 record*, Épi results repository `BakeLab/Epi-results` (September 2026). (`[Epi26]`)
- [11] R. Pinho, *Certificate and checkers for $C_{82} < 0.2534449$*, GitHub repository `rpinho/c82-height-certificate` (October 2026). (`[Pin26]`)
- [12] C. Toledo, *Independent replay of the [Pin26] certificate and the [Epi26] construction*, `cert-machine` commit `d9a3942` (2026). (`[T2026c]`)
- [13] Giraudin, *Lower bound 0.2497815 on the essential minimum of the Zhang–Zagier height* (Theorem 1.1, `hexagonmath.org/pdf/2611.00063v1`, 2026).
- [14] T. S. Tomar, *Zhang–Zagier essential minimum* (`0.24982933`, preprint and CC-BY-4.0 certificate `zz_certificate_D2401.json`, 2026).
- [15] `willk30`, *82a: improved lower bound 19518/78125 = 0.2498304\* (signed trigonometric measure + dual Arb/MPFR certs)*, open pull request `#440` on `teorth/optimizationproblems` (November 2026).
- [16] R. Pinho (with V. Patankar, open PR `#280`), *C82: candidate upper bound 0.2519694759\* from a degree-104 certificate*, open pull request `#330` on `teorth/optimizationproblems` (November 2026); together with T. Tao, `teorth/optimizationproblems` (`constants/82a.md`), and F. Johansson & FLINT/Arb contributors (`python-flint 0.9.0`).
- [17] J. Aguirre and J. C. Peral (with an appendix by J.-P. Serre), *The trace problem for totally positive algebraic integers*, in *Number Theory and Polynomials* (J. McKee and C. Smyth, eds.), London Math. Soc. Lecture Note Ser., vol. 352, Cambridge Univ. Press (2008), 1–19.
- [18] A. Smith, *Algebraic integers with conjugates in a prescribed distribution*, arXiv:2111.12660 (2021).
- [19] C. J. Smyth, *The mean values of totally real algebraic integers*, Math. Comp. 42 (1984), no. 166, 663–681.
