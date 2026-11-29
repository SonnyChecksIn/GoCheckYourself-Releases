# Unconditional Off-Circle Support Reduction, Certified Five-Polynomial Ceiling Below 1/4, and Sublevel Capacity Threshold for the Zhang-Zagier Height Essential Minimum

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p79-zhang-zagier-limit-v1`
- **Companion Deposit:** Continues `gcy-p77-zhang-zagier-82a-v1` (DOI `10.5281/zenodo.24638084`) [14]
- **Verification Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report URL:** `https://gocheckyourself.org/reports/gcy-p79-zhang-zagier-limit-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **AMS / MSC Classification:** Primary `11R06`; Secondary `11G50`, `31A15`, `65G20`, `03B35`

---

## 1. Scope, Lead Results, Integrity Anchor, and Formal-to-Informal Bridge

### 1.1 Problem Definition, Lead Results, and Evidence Taxonomy

For an algebraic number $\alpha \in \overline{\mathbb{Q}} \setminus \{0, 1\}$ with primitive irreducible minimal polynomial $P(X) = a \prod_{i=1}^d (X - \alpha_i) \in \mathbb{Z}[X]$ ($a > 0$), the absolute logarithmic Weil height is $h(\alpha) := \frac{1}{d}(\log a + \sum_{i=1}^d \log\max(1, |\alpha_i|))$, the Zhang-Zagier height [1, 2] is $h_Z(\alpha) := h(\alpha) + h(1 - \alpha)$, and its essential minimum (constant `82a` in `teorth/optimizationproblems` [15]) is
$$C_{82a} := \liminf_{\alpha \in \overline{\mathbb{Q}} \setminus \{0, 1\}} h_Z(\alpha) = \sup\left\{ H \in \mathbb{R} : \{\alpha \in \overline{\mathbb{Q}} : h_Z(\alpha) \le H\} \text{ is finite} \right\},$$
with infinite-place weight $g(z) := \log^+|z| + \log^+|1 - z|$ and symmetric coordinate $w = T(z) := z(1 - z)$.

Published and live lower bounds on $C_{82a}$ progress from Zhang's positivity theorem [1] and Zagier's $\frac{1}{2}\log\frac{1+\sqrt{5}}{2} = 0.2406059\ldots$ [2] through Doche's $0.24824$ [4], Flammang's $0.24874$ [5], open PR `#440` (`19518/78125 = 0.2498304*` [15]), and the companion deposit `gcy-p77-zhang-zagier-82a-v1` (DOI `10.5281/zenodo.24638084` [14]), which certifies $C_{82a} \ge \frac{999{,}329}{4{,}000{,}000} = 0.24983225$ using five polynomials $Q_1, \dots, Q_5 \in \mathbb{Z}[w]$ and a degree-$1600$ signed trigonometric measure on $\mathbb{T} \cup (1 - \mathbb{T})$. On the upper side, `gcy-p77-zhang-zagier-82a-v1` [14] certifies an independent PR-#330-free bound $C_{82a} \le \frac{253{,}383}{1{,}000{,}000} = 0.253383$ (improving the merged table entry `0.2534449`), which is **not claimed to be the best known**: live open PR `#330` on `teorth/optimizationproblems` (`0.2519694759*`, as of 20 Nov 2026 [15]) remains strictly tighter on the upper side. Whether $C_{82a} > 1/4$ remains strictly **`OPEN`**.

This companion specialist paper establishes two **lead results** directly addressing the central theoretical and computational questions left open by `gcy-p77-zhang-zagier-82a-v1` [14], followed by two clearly marked **supporting sections**:

1. **Lead Result 1 — Unconditional 2D Off-Circle Support Reduction and Growing-Basis Equivalence (Section 2; `PAPER PROOF (UNREFEREED)` + `COMPUTED (256-bit FLINT/Arb)` + `PROVED` Lean arithmetic/algebraic guard core):** Closes all four conditional hypotheses of Proposition 4.1 of `gcy-p77` [14] unconditionally for every finite list $Q_1, \dots, Q_m \in \mathbb{Z}[w]$ ($m \ge 0$): global primal existence inside an explicit disk $K_{R_*}$, exact finite-dimensional Slater strong duality with dual reference measure equal to $\mu^*$, an unconditional basis-independent strict degree budget $B^* \le 1 - \frac{I(\nu_0)}{2\log 2} \le 0.883478590017 < 0.8835 < 1$ (with Arb-certified $I(\nu_0) = \frac{3\sqrt{3}}{8\pi} L(2, \chi_{-3}) \in [0.16153297360953, 0.16153297360987]$), forcing algebraic-integer dominance $l^* = 0$ and strict positivity $L^* > 0$, uniqueness of $\mu^*$, and exact support containment $\operatorname{supp}(\mu^*) \subseteq \mathbb{T} \cup (1 - \mathbb{T})$. Passing to all of $\mathbb{Z}[w]$ yields $V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) = V_{\mathbb{C}}(\mathbb{Z}[w]) = V_{\mathrm{LP}}(\mathbb{Z}[z]) = C_{82a}$ via `[BMQS]` [8].
2. **Lead Result 2 — 256-Bit FLINT/Arb Certified Continuous Five-Polynomial Ceiling Below `1/4` and Sharpened Effective $w$-Plane Obstruction (Section 3; `COMPUTED (256-bit FLINT/Arb)` + `PAPER PROOF (UNREFEREED)` + `PROVED` Lean full-bin structural and ordering core):** Constructs an explicit `150`-bin `6`-arc rational primal probability measure $\tilde{\mu}_5$ (`data/primal_5poly_arc_cert.json`) certifying $999{,}329/4{,}000{,}000 = 0.24983225 < V_5 \le 0.249834913651 < 249{,}835/1{,}000{,}000 < 1/4$ (and an explicit `96`-bin measure $\tilde{\mu}_0$ in `data/primal_0poly_cert.json` certifying pure-energy $V_0 \le 0.199852567249 < 0.20$), establishing unconditionally that no infinite-resolution ($K = \infty$) refinement of the five-polynomial relaxation can reach `0.249835` or `1/4`: breaking `0.249835` requires discovering at least one sixth violating polynomial $Q \in \mathbb{Z}[w] \setminus \{Q_1, \dots, Q_5\}$ with $\int \log|Q \circ T|\,d\mu_5^* < 0$. In parallel, pushing the measure to the $w$-plane with a uniform-disk mollifier removes the $Q(1/4) \neq 0$ hypothesis of Theorem 4.2 of `gcy-p77` [14], improves the linear $-2C$ penalty to logarithmic $\log(\frac{4}{3} C_{\tilde{\tau}} d) + \frac{5}{4}$, and yields a globally Arb-certified mass constant $C_{\tilde{\tau}} \le 1.6255113059 < 1.6256$ valid for all $d \ge 4$.
3. **Supporting Section 4 — Exact Closed-Form Lune Capacities, Certified Capacity-1 Threshold $H_{\mathrm{cap}}$, and Smith vs. `[BMQS]` Comparison:** Establishes $\operatorname{cap}(w(E_H)) = \operatorname{cap}(E_H)^2$, exact closed-form Möbius lune capacities $\operatorname{cap}(E_0) = \frac{3\sqrt{3}}{8}$, $\operatorname{cap}(\mathbb{T}\cup(1-\mathbb{T})) = \frac{3\sqrt{3}}{4}$, and $\operatorname{cap}(E_H) = e^{H/2}$ for $H \ge \log 2$, together with a 256-bit Arb-certified enclosure $H_{\mathrm{cap}} \in [0.3263959853, 0.3263959937]$ (`8.08` decimal digits, strictly above `1/4` and PR `#330`), separating the Fekete–Szegő max-conjugate ("house") threshold $H_{\mathrm{cap}}$ [9, 10] from the average-height essential minimum $C_{82a}$ targeted by Smith [7] and `[BMQS]` [8].
4. **Supporting Section 5 — Structured Negative Cut Search Through Degree `160`:** Using an explicit `150`-bin `6`-arc rational primal measure $\tilde{\mu}_5$ (`data/primal_5poly_arc_cert.json`) certifying $V_5 \le 0.249834913651 < 249{,}835/1{,}000{,}000 < 1/4$, our structured negative cut search across `44,829` candidates through degree `160` (`43,483` explicitly itemized in `data/prong_d_cut_hunt_results.json` plus `235` cyclotomic irreducibles for $n \le 300$ and `1,111` deep-well factored candidates) validated its sensitivity via positive-control recovery of $Q_5$ at `-0.08588049` and found `0` new violating polynomials below `-10^{-7}`.

Every statement in this deposit carries an explicit evidence tag matching its verification layer:

- **`PROVED`:** Established unconditionally inside standalone zero-Mathlib Lean `4.34.1` (`lean/ZhangZagierLimitCertified.lean`, `117` kernel constants, `15` pinned target theorems, `73` pinned local helper definitions, `trustLevel = 0`, `0` uses of `Classical.choice`, `0` uses of `sorry`, `0` uses of `native_decide`, `0` custom axioms).
- **`COMPUTED (256-bit FLINT/Arb)`:** Established by rigorous outward-rounded 256-bit ball arithmetic (`python-flint 0.9.0`, Stage 5 of `scripts/verify_bundle.py`) with strict outward rounding (lower endpoints floored downward; upper endpoints ceiled upward). Exact structural invariants, exact $I(\nu_0)$ and $B_{\max}$ bounds, all `212` Lightning interior-pole checks, Lean-to-JSON integer parity, and `10/10` planted controls also run in zero-install pure Python 3 standard library (`--exact-stdlib`).
- **`COMPUTED`:** Established by high-precision numerical optimization or structured search reported with explicit method and domain (such as the $N = 900, 1600$ primal QP hierarchy in `data/prong_b_anatomy.json`, the Lightning landmark scan table, and the Prong D cut-search ledger in `data/prong_d_cut_hunt_results.json`).
- **`PAPER PROOF (UNREFEREED)`:** A self-contained written analytic proof in Sections 2, 3, or 4 that is **not yet mechanized inside Lean** and has **not yet undergone external journal peer review**.
- **`CONDITIONAL`:** A deduction combining machine-checked or Arb-certified artifacts with written analytic proofs (`PAPER PROOF (UNREFEREED)`) and explicitly cited published theorems (`CITED`).
- **`CITED`:** A prior theorem, published bound, preprint, or live open pull request attributed strictly to its authors and public records.
- **`OPEN`:** A mathematical question or formalization boundary strictly outside what is established here.

### 1.2 Root Cryptographic Integrity Anchor

The published archive SHA-256 digest of `gcy-p79-zhang-zagier-limit-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`13` sealed payload files plus `SHA256SUMS.txt` itself, `14` total files across `3` directories `data/`, `lean/`, `scripts/`). Running `python -B -O -I scripts/verify_bundle.py` from an unpacked read-only copy verifies the exact manifest, `SHA256SUMS.txt`, all `6` pinned `data/` SHA-256 digests, pure-Python stdlib structural, Dirichlet $L$-series, and interior-pole checks, verbatim Lean-to-JSON integer parity, prose and citation parity, `16/16` isolated planted Python controls (`10/10` in `--exact-stdlib` mode plus `6` Arb controls), all `7` live 256-bit FLINT/Arb certifications, and standalone Lean `4.34.1` B3+/B4+ kernel replay plus `10/10` planted Lean refutations while writing `0` bytes inside the unpacked directory.

### 1.3 Formal-to-Informal Bridge and Trust Boundary Table

The table below separates (i) what `lean/ZhangZagierLimitCertified.lean` proves unconditionally inside the Lean `4.34.1` kernel (`trustLevel = 0`, `0 Classical.choice`), (ii) what `scripts/verify_bundle.py` verifies in zero-install pure-Python stdlib and live 256-bit FLINT/Arb ball arithmetic, and (iii) the unformalized written analytic proofs (`PAPER PROOF (UNREFEREED)`) and cited theorems (`CITED`) connecting those certificates to $C_{82a}$ and $H_{\mathrm{cap}}$.

| Verification Layer | Artifact | Scope Verified | Evidence Tag | Unformalized Bridge / External Dependency |
|---|---|---|---|---|
| **1. Lean 4.34.1 Structural & Arithmetic Guard Core** | `lean/ZhangZagierLimitCertified.lean` + `lean/CheckReplay.lean` + `lean/ZhangZagierLimitCertified_planted_fail.lean` | `117` kernel constants, `15/15` pinned target theorems (`6 []`, `4 [propext]`, `5 [Quot.sound, propext]`, `0 Classical.choice`), `73/73` pinned local helper definitions, `10/10` planted Lean controls refuted: (a) scaled-complex symmetries `T_sym_one_minus`, `T_sym_conj`, `norm_swap_one_minus`; (b) elementary **arithmetic guard lemmas** `qLt_trans`, `crescent_residue_obstruction`, `outer_arc_residue_pos`, `kkt_strict_budget_forces_l_zero`, `harmonic_cap_bracket_bookkeeping`; (c) full-bin structural checks `primal_5poly_structural_valid` (`150` bins, mass `10^9`, disjoint, no $\pi/3$ straddle, gaps around $0$ and $\pi/3$, primitivity of $Q_1 \dots Q_5$) and `primal_0poly_structural_valid` (`96` bins, mass `10^9`); (d) exact rational ordering checks on **input rational literals** (`jensen_strict_budget_bound`, `primal_V0_V5_below_quarter`, `effective_obstruction_constant_bounds`, `lune_capacity_exact_squares`, `hcap_bracket_exact_comparisons`). | **`PROVED`** | Does **not** formalize measure theory, complex analysis, `log`, Arb ball arithmetic, Schur curvature bounds, or Taylor models inside Lean. **Critical transparency note:** Rational literals inside Lean (`1615329736/10^10`, `1386294362/10^9`, `199853/10^6`, `249835/10^6`, `797729/10^6`, `1625512/10^6`, `550248/10^6`, `hCapLoNum = 3263959853`, `hCapHiNum = 3263959937`, `6931471805/10^10`) are **input literals** whose analytic validity is certified by Python/Arb (and cross-checked verbatim by Python Stage 2 and Stage 5), **not** proved analytically inside Lean. |
| **2. Pure-Python Stdlib Exact Structural, Series & Pole Replay** | `scripts/verify_bundle.py --exact-stdlib --skip-lean` | Zero third-party packages: verifies `0` AST `assert`s, `14`-file manifest, `SHA256SUMS.txt` (`13/13`), `6/6` `data/` SHA-256 pins; exact structural checks on `primal_5poly_arc_cert.json` (`150` bins) and `primal_0poly_cert.json` (`96` bins); 160-bit pure-stdlib outward certification of $I(\nu_0) = \frac{3\sqrt{3}}{8\pi} L(2, \chi_{-3}) > 1615329736/10^{10}$ and $B_{\max} < 8835/10000$; exact pure-stdlib interior-pole check $g(c_k) < H$ for all `212/212` Lightning poles (`54+54+52+52`); exact outward-rounding consistency of `data/arb_certification_receipt.json`; 100% verbatim Lean-to-JSON parity (`150 + 96` bins, `5` polynomials, `H_cap` bracket, and Lean literal bounds); prose/citation/hygiene parity; and `10/10` isolated planted Python stdlib controls. | **`COMPUTED` (Exact Stdlib)** | Does **not** re-evaluate the 2D double-integral primal energies $I(\tilde{\mu}_0), I(\tilde{\mu}_5)$, polynomial integrals $\int \log|Q_j \circ T|\,d\tilde{\mu}_5$, or 5th-order `acb_series` boundary enclosures without FLINT/Arb (those run in Layer 3). |
| **3. Live 256-Bit FLINT/Arb Global Certification** | `scripts/verify_bundle.py` (Stage 5) + `data/arb_certification_receipt.json` | Live 256-bit outward-rounded ball certification of all `7` Prong A/B/C tasks: (1) Prong A $I(\nu_0)$ Simpson+Peano vs. $L(2, \chi_{-3})$ overlap, $B_{\max} < 0.8835$, exact lune capacities; (2) Prong B $V_0 \le 0.199852567249 < 0.20$ (`I > 0`); (3) Prong B $V_5 \le 0.249834913651 < 249835/1000000 < 1/4$ (`I > 0`, all 5 $\int \log|Q_j \circ T| > 0$) + effective $w$-plane constant $C_{\tilde{\tau}} \le 1.6255113059 < 1.6256$ + global Schur self-separation check on all `5,653` far outer pairs; (4–7) Prong C 5th-order `acb_series` Taylor-model Lightning Laplace boundary certifications for $H_{\mathrm{lo}}$, $H_{\mathrm{hi}}$, $H = 1/4$, and $H = \text{PR \#330}$; strict outward parity against `data/arb_certification_receipt.json`; plus `6` Arb planted numerical controls (`16/16` planted Python total). | **`COMPUTED (256-bit FLINT/Arb)`** | Relies on FLINT/Arb (`python-flint 0.9.0`) ball arithmetic soundness and the written analytic theorems in Sections 2–4. |
| **4. Written Analytic Proofs & Literature Bridge** | Sections 2, 3.3, 4.1, 4.3 of `MANUSCRIPT.md` | Self-contained written proofs of Theorem A1 (Steps 1–8), Theorem A2 (Evans–Vasilesco + circle smearing + weighted-Gram Minkowski lemma), Corollary A3, Theorem B2 (uniform-disk $w$-plane obstruction), Theorem C1 (Möbius lune uniformization), and $\operatorname{cap}(\overline{\Omega_-}) \le 1$. | **`PAPER PROOF (UNREFEREED)`** + **`CONDITIONAL`** on **`CITED`** [1–15] | Not yet mechanized inside Lean; not yet externally journal-refereed. |

### 1.4 Explicitly `OPEN` Walls (Non-Goals)

To maintain strict scientific hygiene, the following boundaries are stated up front:

1. **The `1/4 = 0.25` Barrier for $C_{82a}$ Remains Strictly `OPEN`:** This deposit does **not** improve the certified lower bound `999,329 / 4,000,000 = 0.24983225` of `gcy-p77` [14], and whether $C_{82a} > 1/4$ (or even whether $C_{82a} > V_5$) remains strictly `OPEN`. Theorem B1 proves that crossing `0.249835` unconditionally requires at least one sixth violating polynomial $Q \in \mathbb{Z}[w] \setminus \{Q_1, \dots, Q_5\}$ with $\int \log|Q \circ T|\,d\mu_5^* < 0$, and Section 5's finite structured search through degree `160` found `0` new violators (it is **not** an exhaustive search of all polynomials in $\mathbb{Z}[w]$).
2. **Upper-Bound Standing Remains Strictly `OPEN`:** As in `gcy-p77` [14], the independent PR-#330-free upper bound $C_{82a} \le 0.253383$ is **not claimed to be the best known**: live open PR `#330` (`0.2519694759*`, as of 20 Nov 2026 [15]) remains strictly tighter on the upper side. Improving below PR `#330` remains `OPEN`.
3. **Full Analytic Lean Formalization and External Peer Review (`OPEN`):** Mechanizing logarithmic potential theory, Slater duality, Fuglede's theorem, the Evans–Vasilesco continuity principle, FLINT/Arb enclosures, and Lightning Laplace Taylor models inside Lean, together with external specialist journal peer review, remains `OPEN`.

---

## 2. Unconditional 2D Off-Circle Support Reduction and Growing-Basis Equivalence (Prong A)

In `gcy-p77-zhang-zagier-82a-v1` [14, Section 4.1], Proposition 4.1 was left explicitly conditional on four hypotheses: (a) existence of a primal minimizer on $\mathbb{C}$, (b) strong duality with optimal dual reference measure equal to $\mu^*$, (c) exact complementary slackness $\operatorname{supp}(\mu^*) \subseteq \operatorname{argmin} F^*$, and (d) $L^* > 0$. We close all four gaps unconditionally for every finite basis $Q_1, \dots, Q_m \in \mathbb{Z}[w]$ ($m \ge 0$) and deduce the growing-basis equivalence to `[BMQS]` [8].

### 2.1 Setup, Energy Notation, and Reference Measure $\nu_0$

For any Borel probability measure $\mu \in \mathcal{P}(\mathbb{C})$ with $\int \log^+|z|\,d\mu(z) < \infty$, define its logarithmic potential and logarithmic energy by
$$U_\mu(z) := \int_{\mathbb{C}} \log|z - y|\,d\mu(y), \qquad I(\mu) := \iint_{\mathbb{C}^2} \log|z - y|\,d\mu(z)\,d\mu(y) \in [-\infty, +\infty).$$
Fix an arbitrary finite list (possibly empty, $m \ge 0$) of primitive nonconstant polynomials $Q_1, \dots, Q_m \in \mathbb{Z}[w]$ with degrees $d_j := \deg Q_j \ge 1$ and positive leading coefficients $a_j \ge 1$, and set
$$R_j(z) := Q_j(T(z)) = Q_j(z(1 - z)) \in \mathbb{Z}[z], \qquad \deg R_j = 2 d_j, \qquad \operatorname{lc}(R_j) = (-1)^{d_j} a_j.$$
For any closed subset $K \subseteq \mathbb{C}$, consider the primal variational problem
$$V_K(Q_1, \dots, Q_m) := \inf \left\{ 2 l + \int_K g(z)\,d\mu(z) \;\middle|\; \begin{aligned} &\mu \in \mathcal{P}(K),\; l \ge 0,\; \int g\,d\mu < \infty, \\ &I(\mu) + 2 l \ge 0, \\ &\int_K \log|R_j(z)|\,d\mu(z) + 2 d_j l \ge 0 \;\;(j = 1, \dots, m) \end{aligned} \right\},$$
and the dual auxiliary-function supremum
$$D_K(Q_1, \dots, Q_m) := \sup \left\{ \inf_{z \in K} \left( g(z) - \sum_{j=1}^m c_j \log|R_j(z)| - 2 L U_\nu(z) + L I(\nu) \right) \;\middle|\; \begin{aligned} &\nu \in \mathcal{P}(K),\; I(\nu) > -\infty, \\ &L \ge 0,\; c_j \ge 0, \\ &L + \sum_{j=1}^m c_j d_j \le 1 \end{aligned} \right\}.$$
By Fuglede's energy non-positivity theorem for compactly supported zero-mass signed measures of finite energy, $I(\mu) - 2\int U_\nu\,d\mu + I(\nu) = I(\mu - \nu) \le 0$ (`CITED`: Fuglede [11]; Ransford [12, Ch. 3]; Saff and Totik [13, Ch. I]), weak duality $D_K \le V_K$ holds on every compact $K \subseteq \mathbb{C}$, and extends to all of $\mathbb{C}$ by truncation (detailed in Lemma A0 and Step 5 below).

Let $\omega_{\mathbb{T}}$ and $\omega_{1 - \mathbb{T}}$ denote normalized arc-length probability measures on $\mathbb{T} = \{|z| = 1\}$ and $1 - \mathbb{T} = \{|1 - z| = 1\}$, respectively, and set
$$\nu_0 := \frac{1}{2}(\omega_{\mathbb{T}} + \omega_{1 - \mathbb{T}}) \in \mathcal{P}(\mathbb{T} \cup (1 - \mathbb{T})).$$

**Lemma A0 (Exact Potential and Certified Energy of $\nu_0$ — `PAPER PROOF (UNREFEREED)` + `COMPUTED (256-bit FLINT/Arb)`).**
For every $z \in \mathbb{C}$,
$$2 U_{\nu_0}(z) = U_{\omega_{\mathbb{T}}}(z) + U_{\omega_{1 - \mathbb{T}}}(z) = \log^+|z| + \log^+|1 - z| = g(z).$$
Consequently,
$$H_{00} := \int g\,d\nu_0 = 2 I(\nu_0) = \frac{1}{\pi}\int_{\pi/3}^{\pi} \log(2\sin(t/2))\,dt = \frac{\operatorname{Cl}_2(\pi/3)}{\pi} = \frac{3\sqrt{3}}{4\pi} L(2, \chi_{-3}),$$
where $\chi_{-3}$ is the primitive quadratic Dirichlet character modulo $3$. Two independent 256-bit FLINT/Arb evaluations (Composite Simpson on $[\pi/3, \pi]$ with Peano 4th-derivative remainder vs. alternating Dirichlet $L$-series tail bound in `scripts/verify_bundle.py`, with pure-stdlib 160-bit confirmation of the $L$-series bound) overlap and certify:
$$I(\nu_0) = \frac{3\sqrt{3}}{8\pi} L(2, \chi_{-3}) \in [0.16153297360953,\; 0.16153297360987] > 0,$$
$$H_{00} = 2 I(\nu_0) \in [0.32306594721907,\; 0.32306594721973].$$
Moreover, for every primal-feasible pair $(\mu, l)$ on $\mathbb{C}$ (even when $m = 0$),
$$2 l + \int_{\mathbb{C}} g\,d\mu = 2 l + 2 \int_{\mathbb{C}} U_{\nu_0}\,d\mu = (I(\mu) + 2 l) + I(\nu_0) - I(\mu - \nu_0) \ge I(\nu_0) > 0.$$

*Proof.* By Jensen's formula, $U_{\omega_{\mathbb{T}}}(z) = \log^+|z|$ identically on $\mathbb{C}$, and applying $z \mapsto 1 - z$ gives $U_{\omega_{1-\mathbb{T}}}(z) = \log^+|1 - z|$. Averaging gives $2 U_{\nu_0} \equiv g$, whence $I(\nu_0) = \int U_{\nu_0}\,d\nu_0 = \frac{1}{2}\int g\,d\nu_0 = \frac{1}{2} H_{00}$. By $z \mapsto 1 - z$ and $z \mapsto \bar{z}$ invariance, $\int g\,d\nu_0 = \frac{1}{\pi}\int_0^\pi \log^+|1 - e^{it}|\,dt = \frac{1}{\pi}\int_{\pi/3}^\pi \log(2\sin(t/2))\,dt = \frac{2}{\pi}\int_{\pi/6}^{\pi/2}\log(2\sin u)\,du$. Integrating the Fourier expansion $-\log(2\sin u) = \sum_{n=1}^\infty \frac{\cos(2nu)}{n}$ term by term yields $\frac{1}{\pi}\sum_{n=1}^\infty \frac{\sin(n\pi/3)}{n^2} = \frac{\operatorname{Cl}_2(\pi/3)}{\pi} = \frac{3\sqrt{3}}{4\pi} L(2, \chi_{-3})$ (splitting odd and even indices gives $\frac{\sqrt{3}}{2}(\frac{5}{4} + \frac{1}{4}) L(2, \chi_{-3}) = \frac{3\sqrt{3}}{4} L(2, \chi_{-3})$).

For any primal-feasible $(\mu, l)$ on $\mathbb{C}$, we have $\int \log^+|z|\,d\mu < \infty$ and $I(\mu) \ge -2 l > -\infty$. Since $\log|z - y| \le \log^+|z| + \log^+|y| + \log 2 \in L^1(\mu \otimes \mu)$ and $I(\mu) > -\infty$, we have $\log|z - y| \in L^1(\mu \otimes \mu)$. Restricting $\mu$ to disks $K_M = \{|z| \le M\}$ and renormalizing to $\mu_M := \mu(K_M)^{-1} \mu|_{K_M}$ gives compactly supported finite-energy probability measures obeying $I(\mu_M) - 2\int U_{\nu_0}\,d\mu_M + I(\nu_0) = I(\mu_M - \nu_0) \le 0$ by Fuglede's theorem [11, 12]. Passing to $M \to \infty$ via dominated convergence (using $0 \le 2 U_{\nu_0} = g \in L^1(\mu)$ and $\log|z - y| \in L^1(\mu \otimes \mu)$) yields $I(\mu) - 2\int U_{\nu_0}\,d\mu + I(\nu_0) \le 0$. Combining with $I(\mu) + 2 l \ge 0$ gives $2 l + \int_{\mathbb{C}} g\,d\mu \ge I(\nu_0) > 0$. $\square$

*Mahler-measure feasibility of $\nu_0$:* For every nonzero $R \in \mathbb{Z}[z]$, $\int \log|R|\,d\omega_{\mathbb{T}} = \log M(R) \ge 0$, and because $R_j(1 - z) = R_j(z)$, $\int \log|R_j|\,d\omega_{1 - \mathbb{T}} = \log M(R_j) \ge 0$. Hence $(\nu_0, 0)$ is primal-feasible on every closed $K \supseteq \mathbb{T} \cup (1 - \mathbb{T})$, giving the uniform ceiling $V_K(Q_1, \dots, Q_m) \le H_{00}$.

---

### 2.2 Theorem A1: Unconditional Existence, Strong Duality, Strict Budget, $l^* = 0$, $L^* > 0$, Uniqueness, and Support Reduction

**Theorem A1 (`PAPER PROOF (UNREFEREED)` + `COMPUTED (256-bit FLINT/Arb)` + `PROVED` Lean arithmetic/algebraic guard lemmas).**
For every finite list of primitive nonconstant polynomials $Q_1, \dots, Q_m \in \mathbb{Z}[w]$ ($m \ge 0$):
1. *(Global primal existence and strong duality)* $V_{\mathbb{C}}(Q_1, \dots, Q_m) = D_{\mathbb{C}}(Q_1, \dots, Q_m) \in [I(\nu_0), H_{00}]$, and there exists a primal minimizer $(\mu^*, l^*)$ on $\mathbb{C}$ together with optimal dual multipliers $L^* \ge 0$, $c_1^*, \dots, c_m^* \ge 0$ satisfying $B^* := L^* + \sum_{j=1}^m c_j^* d_j \le 1$, such that the optimal dual potential
   $$F^*(z) := g(z) - \sum_{j=1}^m c_j^* \log|R_j(z)| - 2 L^* U_{\mu^*}(z) + L^* I(\mu^*)$$
   satisfies $F^*(z) \ge V_{\mathbb{C}}$ for every $z \in \mathbb{C}$ and $F^*(z) = V_{\mathbb{C}}$ for every $z \in \operatorname{supp}(\mu^*)$.
2. *(Unconditional strict degree budget and algebraic-integer dominance)*
   $$B^* = L^* + \sum_{j=1}^m c_j^* d_j \le 1 - \frac{I(\nu_0)}{2\log 2} \le 0.883478590017 < 0.8835 < 1,$$
   and consequently **$l^* = 0$ unconditionally**.
3. *(Unconditional exclusion of $L^* = 0$)* **$L^* > 0$ unconditionally**, and therefore **$I(\mu^*) = 0$** by complementary slackness.
4. *(Unconditional 2D off-circle support reduction and uniqueness)* **$\operatorname{supp}(\mu^*) \subseteq \mathbb{T} \cup (1 - \mathbb{T})$**, so
   $$V_{\mathbb{T}\cup(1-\mathbb{T})}(Q_1, \dots, Q_m) = V_{\mathbb{C}}(Q_1, \dots, Q_m) = D_{\mathbb{C}}(Q_1, \dots, Q_m) = D_{\mathbb{T}\cup(1-\mathbb{T})}(Q_1, \dots, Q_m).$$
   Moreover, the optimal primal measure $\mu^*$ is **unique** and invariant under both involutions $z \mapsto 1 - z$ and $z \mapsto \bar{z}$.

#### Complete Self-Contained Proof of Theorem A1

We establish Steps 1–8 in order.

**Step 1 (Primal existence on compact disks $K_R = \{|z| \le R\}$, $R > 2$).**
Because $(\nu_0, 0)$ is primal-feasible on $K_R$ with objective $H_{00}$, any minimizing sequence $(\mu_n, l_n)$ on $K_R$ may be restricted to the weak-* compact product $\mathcal{P}(K_R) \times [0, H_{00}/2]$. Since $\log|z - y|$ is upper semicontinuous and bounded above on $K_R \times K_R$ by $\log(2R)$, both $\mu \mapsto I(\mu)$ and $\mu \mapsto \int_{K_R} \log|R_j|\,d\mu$ are weak-* upper semicontinuous on $\mathcal{P}(K_R)$ (as monotone decreasing limits of continuous truncations $\max(\log|\cdot|, -M)$ as $M \to \infty$), while $\mu \mapsto \int_{K_R} g\,d\mu$ is weak-* continuous. Therefore the feasible set is nonempty and weak-* closed, so a primal minimizer $(\mu_R^*, l_R^*)$ exists on $K_R$ with value $V_R \in [I(\nu_0), H_{00}]$.

**Step 2 (Exact finite-dimensional Slater duality on $K_R$).**
Define the subset $\mathcal{C}_R \subset \mathbb{R}^{m+2}$ of all tuples $(u_0, u_1, \dots, u_m, v)$ for which there exists $(\mu, l) \in \mathcal{P}(K_R) \times [0, \infty)$ satisfying
$$u_0 \le I(\mu) + 2 l, \qquad u_j \le \int_{K_R} \log|R_j|\,d\mu + 2 d_j l \;\;(j = 1, \dots, m), \qquad v \ge 2 l + \int_{K_R} g\,d\mu.$$
Convexity of $\mathcal{C}_R$ follows directly from concavity of $\mu \mapsto I(\mu)$ on $\mathcal{P}(K_R)$ — namely $I((1-t)\mu_1 + t\mu_2) - (1-t)I(\mu_1) - t I(\mu_2) = -t(1-t) I(\mu_1 - \mu_2) \ge 0$ by Fuglede's theorem [11, 12] — together with linearity of every remaining term. Moreover, $(\nu_0, 1) \in \mathcal{P}(K_R) \times [0, \infty)$ is a **strict Slater point**:
$$I(\nu_0) + 2 > 2 > 0, \qquad \int \log|R_j|\,d\nu_0 + 2 d_j = \log M(R_j) + 2 d_j \ge 2 > 0 \quad (j = 1, \dots, m).$$
By definition of $V_R$, the point $(0, \dots, 0, V_R)$ lies on the boundary $\partial \mathcal{C}_R$ (no point $(0, \dots, 0, V_R - \varepsilon)$ with $\varepsilon > 0$ belongs to $\mathcal{C}_R$). By the finite-dimensional supporting hyperplane theorem in $\mathbb{R}^{m+2}$, there exists a nonzero vector $(\alpha_0, \alpha_1, \dots, \alpha_m, \beta) \in \mathbb{R}^{m+2} \setminus \{0\}$ such that
$$\beta v - \alpha_0 u_0 - \sum_{j=1}^m \alpha_j u_j \ge \beta V_R \qquad \forall (u_0, \dots, u_m, v) \in \mathcal{C}_R.$$
Sending $v \to +\infty$ yields $\beta \ge 0$, and sending $u_j \to -\infty$ yields $\alpha_j \ge 0$ for $j = 0, \dots, m$. If $\beta = 0$, evaluating at the strict Slater point $(\nu_0, 1)$ (where all $u_j \ge 2 > 0$) would force $\alpha_0 = \dots = \alpha_m = 0$, contradicting $(\alpha, \beta) \neq 0$. Thus $\beta > 0$. Dividing by $\beta$ and setting $L_R^* := \alpha_0 / \beta \ge 0$, $c_{R,j}^* := \alpha_j / \beta \ge 0$ gives, for every $(\mu, l) \in \mathcal{P}(K_R) \times [0, \infty)$,
$$2 l + \int_{K_R} g\,d\mu - L_R^*(I(\mu) + 2 l) - \sum_{j=1}^m c_{R,j}^*\left(\int_{K_R} \log|R_j|\,d\mu + 2 d_j l\right) \ge V_R.$$
Sending $l \to +\infty$ forces the degree budget $B_R^* := L_R^* + \sum_{j=1}^m c_{R,j}^* d_j \le 1$. Evaluating at $(\mu_R^*, l_R^*)$ gives equality and exact scalar complementary slackness:
$$l_R^*(1 - B_R^*) = 0, \qquad L_R^*(I(\mu_R^*) + 2 l_R^*) = 0, \qquad c_{R,j}^*\left(\int_{K_R}\log|R_j|\,d\mu_R^* + 2 d_j l_R^*\right) = 0.$$
Therefore $\mu_R^*$ minimizes the convex functional
$$\mathcal{L}_R(\mu) := \int_{K_R} \left(g(z) - \sum_{j=1}^m c_{R,j}^*\log|R_j(z)|\right)d\mu(z) - L_R^* I(\mu)$$
over $\mathcal{P}(K_R)$, with exact minimum value
$$\mathcal{L}_R(\mu_R^*) = \int_{K_R} g\,d\mu_R^* + 2 l_R^*\left(L_R^* + \sum_{j=1}^m c_{R,j}^* d_j\right) = \int_{K_R} g\,d\mu_R^* + 2 l_R^* B_R^* = \int_{K_R} g\,d\mu_R^* + 2 l_R^* = V_R.$$

**Step 3 (Directional variation and upgrade from quasi-everywhere to every $z \in \operatorname{int}(K_R)$).**
Define on all of $\mathbb{C}$:
$$F_R^*(z) := g(z) - \sum_{j=1}^m c_{R,j}^* \log|R_j(z)| - 2 L_R^* U_{\mu_R^*}(z) + L_R^* I(\mu_R^*).$$
Note that $\int_{K_R} F_R^*\,d\mu_R^* = \mathcal{L}_R(\mu_R^*) = V_R$, and $I(\mu_R^*) \ge -2 l_R^* > -\infty$. For any $\sigma \in \mathcal{P}(K_R)$ with $I(\sigma) > -\infty$ and $\int_{K_R} \log|R_j|\,d\sigma > -\infty$, consider $\mu_\varepsilon := (1 - \varepsilon)\mu_R^* + \varepsilon \sigma$ ($\varepsilon \in (0, 1)$). Expanding $\mathcal{L}_R(\mu_\varepsilon) \ge \mathcal{L}_R(\mu_R^*) = V_R$ and dividing by $\varepsilon > 0$ gives
$$\int_{K_R} F_R^*(z)\,d\sigma(z) - V_R - \varepsilon L_R^* I(\sigma - \mu_R^*) \ge 0.$$
Since $I(\sigma - \mu_R^*)$ is finite, sending $\varepsilon \downarrow 0$ yields $\int_{K_R} F_R^*\,d\sigma \ge V_R$. Let $Z := \bigcup_{j=1}^m R_j^{-1}(0)$. If the Borel set $E := \{z \in K_R \setminus Z : F_R^*(z) < V_R\}$ had positive logarithmic capacity, it would contain a compact subset $K' \subset E$ of positive capacity supporting an equilibrium measure $\sigma \in \mathcal{P}(K')$ with $I(\sigma) > -\infty$ and $\int \log|R_j|\,d\sigma > -\infty$, giving $\int F_R^*\,d\sigma < V_R$, a contradiction. Thus $E$ is polar (hence has planar Lebesgue measure $0$), and $Z$ is finite, so $F_R^*(z) \ge V_R$ holds Lebesgue-a.e. on $K_R$.

To upgrade Lebesgue-a.e. to every point $z_0 \in \operatorname{int}(K_R)$, write $F_R^*(z) = g(z) + u_R(z)$, where
$$u_R(z) := -\sum_{j=1}^m c_{R,j}^* \log|R_j(z)| - 2 L_R^* U_{\mu_R^*}(z) + L_R^* I(\mu_R^*)$$
is superharmonic on all of $\mathbb{C}$. For any $z_0 \in \operatorname{int}(K_R)$ and every sufficiently small $r > 0$ with $B(z_0, r) \subset \operatorname{int}(K_R)$, superharmonicity gives
$$u_R(z_0) \ge \frac{1}{\pi r^2} \int_{B(z_0, r)} u_R(z)\,dA(z) = \frac{1}{\pi r^2} \int_{B(z_0, r)} (F_R^*(z) - g(z))\,dA(z) \ge V_R - \frac{1}{\pi r^2}\int_{B(z_0, r)} g(z)\,dA(z).$$
Letting $r \downarrow 0$ and using continuity of $g$ on $\mathbb{C}$ yields
$$F_R^*(z_0) = g(z_0) + u_R(z_0) \ge V_R \qquad \text{for every } z_0 \in \operatorname{int}(K_R).$$

**Step 4 (Exact Jensen circle test at $|z| = 2$, yielding unconditional strict budget $B_R^* < 0.8835 < 1$ and $l_R^* = 0$).**
Since $R > 2$, the circle $\Gamma_2 := \{|z| = 2\}$ lies strictly inside $\operatorname{int}(K_R)$. Let $\sigma_2$ denote normalized arc-length measure on $\Gamma_2$, and integrate $F_R^*(z) \ge V_R$ against $\sigma_2$:
1. On $|z| = 2$, $|1 - z| \ge |z| - 1 = 1$, so $\log^+|1 - z| = \log|1 - z|$. By Jensen's formula, $\int_{\Gamma_2} g\,d\sigma_2 = \log 2 + \int_{|z|=2}\log|1 - z|\,d\sigma_2 = 2\log 2$.
2. Writing $R_j(z) = (-1)^{d_j} a_j \prod_{k=1}^{2 d_j}(z - \beta_{j,k})$, Jensen's formula gives $\int_{\Gamma_2}\log|R_j|\,d\sigma_2 = \log a_j + \sum_{k=1}^{2 d_j}\log\max(2, |\beta_{j,k}|) \ge 2 d_j \log 2$.
3. Because $\log(2 + R) - \log|z - y| \ge 0$ on $\Gamma_2 \times K_R$, Tonelli's theorem and Jensen's formula yield $\int_{\Gamma_2} U_{\mu_R^*}(z)\,d\sigma_2(z) = \int_{K_R} \log\max(2, |y|)\,d\mu_R^*(y) \ge \log 2$.
4. From Step 2, $L_R^* I(\mu_R^*) = -2 L_R^* l_R^* \le 0$.

Combining (1)–(4) with Lemma A0 ($I(\nu_0) \le V_R$) yields
$$I(\nu_0) \le V_R \le \int_{\Gamma_2} F_R^*\,d\sigma_2 \le 2(1 - B_R^*)\log 2,$$
and rearranging gives the uniform, basis-independent, radius-independent strict degree budget
$$B_R^* \le 1 - \frac{I(\nu_0)}{2\log 2} =: B_{\max}.$$
In 256-bit FLINT/Arb (and cross-checked in 160-bit pure stdlib; arithmetic implication checked on input rational bounds in Lean `ZhangZagierLimit.jensen_strict_budget_bound`),
$$\delta_0 := \frac{I(\nu_0)}{2\log 2} \ge 0.116521409983 > \frac{1165}{10000}, \qquad B_{\max} \le 0.883478590017 < \frac{8835}{10000} < 1.$$
By complementary slackness $l_R^*(1 - B_R^*) = 0$ (arithmetic guard lemma `ZhangZagierLimit.kkt_strict_budget_forces_l_zero`), **$l_R^* = 0$ unconditionally** for every $R > 2$, and therefore $L_R^* I(\mu_R^*) = 0$.

**Step 5 (Explicit global bootstrap from $K_{R_*}$ to all of $\mathbb{C}$).**
Set $M_{\max} := \max(1, \max_{j,k} |\beta_{j,k}|)$, $A_{\max} := \max(0, \max_j \frac{\log a_j}{d_j})$, and choose
$$R_* := \max\left(4,\; 2 M_{\max},\; \exp\left(\frac{H_{00} + 3\log 2 + A_{\max}}{2\delta_0}\right)\right) + 1.$$
Take $(\mu^*, 0) := (\mu_{R_*}^*, 0)$ and $(L^*, c^*) := (L_{R_*}^*, c_{R_*}^*)$ on $K_{R_*}$. For every $z \in \mathbb{C}$ with $|z| \ge R_*$:
- $|z| \ge 5$, so $|z - 1| \ge |z| - 1 \ge \frac{1}{2}|z| > 1$, giving $g(z) = \log|z| + \log|z - 1| \ge 2\log|z| - \log 2$;
- for every root $\beta_{j,k}$ of $R_j$, $|z - \beta_{j,k}| \le |z| + M_{\max} \le \frac{3}{2}|z| < 2|z|$, giving $\log|R_j(z)| \le d_j A_{\max} + 2 d_j (\log|z| + \log 2)$;
- for every $y \in \operatorname{supp}(\mu^*) \subseteq K_{R_*}$, $|z - y| \le |z| + R_* \le 2|z|$, giving $U_{\mu^*}(z) \le \log|z| + \log 2$;
- $L^* I(\mu^*) = 0$.

Using $1 - B^* \ge \delta_0 > 0$, $B^* < 1$, and $A_{\max} \ge 0$, we obtain for every $|z| \ge R_*$:
$$F_{R_*}^*(z) \ge 2(1 - B^*)\log|z| - \log 2 - 2 B^*\log 2 - B^* A_{\max} \ge 2\delta_0 \log R_* - 3\log 2 - A_{\max} > H_{00} \ge V_{R_*}.$$
Combined with Step 3 ($F_{R_*}^* \ge V_{R_*}$ on $\{|z| < R_*\}$), we have $F_{R_*}^*(z) \ge V_{R_*}$ for every $z \in \mathbb{C}$, with strict inequality on $\{|z| \ge R_*\}$.

Now let $(\mu, l)$ be any primal-feasible pair on $\mathbb{C}$ (possibly unbounded support) with $\int g\,d\mu < \infty$. Integrating $F_{R_*}^* \ge V_{R_*}$ against $\mu$ gives
$$V_{R_*} \le \int_{\mathbb{C}} g\,d\mu - \sum_{j=1}^m c_j^* \int_{\mathbb{C}} \log|R_j|\,d\mu - 2 L^* \int_{\mathbb{C}} U_{\mu^*}\,d\mu + L^* I(\mu^*).$$
If $L^* > 0$ and $\int U_{\mu^*}\,d\mu = -\infty$, the right-hand side is $+\infty$ and $V_{R_*} \le \int g\,d\mu + 2 l$ holds trivially; if $\int U_{\mu^*}\,d\mu > -\infty$, then $\log|z - y| \in L^1(\mu \otimes \mu^*)$ (since $\log|z - y| \le \log^+|z| + \log^+|y| + \log 2 \in L^1(\mu \otimes \mu^*)$), so truncating $\mu$ to $K_M$, applying Fuglede's inequality $I(\mu_M - \mu^*) \le 0$, and sending $M \to \infty$ via dominated convergence yields $-2\int U_{\mu^*}\,d\mu + I(\mu^*) \le -I(\mu)$. Using $I(\mu) + 2 l \ge 0$, $\int \log|R_j|\,d\mu + 2 d_j l \ge 0$, and $B^* < 1$ gives $V_{R_*} \le \int_{\mathbb{C}} g\,d\mu + 2 B^* l \le \int_{\mathbb{C}} g\,d\mu + 2 l$. Hence $V_{\mathbb{C}} = V_{R_*} = D_{\mathbb{C}}$, $(\mu^*, 0)$ is a global primal minimizer on $\mathbb{C}$, and $\operatorname{supp}(\mu^*) \subset \{|z| < R_*\}$.

**Step 6 (Exact complementary slackness at every $z \in \operatorname{supp}(\mu^*)$).**
Since $F^* = g + u^*$ is lower semicontinuous on $\mathbb{C}$, $F^*(z) \ge V_{\mathbb{C}}$ everywhere on $\mathbb{C}$, and $\int (F^* - V_{\mathbb{C}})\,d\mu^* = 0$, the open set $\{z \in \mathbb{C} : F^*(z) > V_{\mathbb{C}}\}$ has $\mu^*$-measure zero and is therefore disjoint from $\operatorname{supp}(\mu^*)$. Hence $F^*(z) = V_{\mathbb{C}}$ for every $z \in \operatorname{supp}(\mu^*)$.

**Step 7 (Unconditional exclusion of $L^* = 0$).**
Suppose for contradiction that $L^* = 0$. Then $B^* = \sum_{j=1}^m c_j^* d_j \le 1 - \delta_0 < 1$, and $F^*(z) = g(z) - \sum_{j=1}^m c_j^* \log|R_j(z)|$ satisfies $F^*(z) \ge V_{\mathbb{C}} > 0$ on $\mathbb{C}$ and $F^*(z) = V_{\mathbb{C}}$ on $\operatorname{supp}(\mu^*)$. Because $I(\mu^*) \ge 0 > -\infty$, $\operatorname{supp}(\mu^*)$ cannot be finite (any finite support has an atom, forcing $I(\mu^*) = -\infty$). We prove that $\operatorname{argmin}_{\mathbb{C}} F^*$ is finite, giving a contradiction.

Decompose $\mathbb{C} \setminus (\mathbb{T} \cup (1 - \mathbb{T}))$ into its four open connected components:
1. *Lens $U_{\mathrm{lens}} = \{|z| < 1,\; |1 - z| < 1\}$:* Here $g \equiv 0$, so $F^*$ is superharmonic on $U_{\mathrm{lens}}$. If $F^*(z_0) = V_{\mathbb{C}}$ for some $z_0 \in U_{\mathrm{lens}}$, the superharmonic minimum principle forces $F^* \equiv V_{\mathbb{C}}$ on $U_{\mathrm{lens}}$. Then no active $R_j$ ($c_j^* > 0$) vanishes in $U_{\mathrm{lens}}$, and the meromorphic derivative $-2\partial_z F^* = \sum_{j=1}^m c_j^* R_j'(z)/R_j(z)$ vanishes on $U_{\mathrm{lens}}$, hence identically on $\mathbb{C}$. Expanding as $z \to \infty$ gives $2\sum c_j^* d_j = 0$, forcing $c_j^* = 0$ for all $j$ and $F^* \equiv g$, which vanishes identically on $U_{\mathrm{lens}}$ ($0 < I(\nu_0) \le V_{\mathbb{C}}$), a contradiction.
2. *Left and right crescents $U_L = \{|z| < 1,\; |1 - z| > 1\}$ and $U_R = \{|z| > 1,\; |1 - z| < 1\}$:* By $z \mapsto 1 - z$ symmetry, consider $U_L$, where $g(z) = \log|1 - z|$. Attainment of $V_{\mathbb{C}}$ in $U_L$ forces $F^* \equiv V_{\mathbb{C}}$ on $U_L$, so $h_L(z) := 2\partial_z F^*(z) = \frac{1}{z - 1} - \sum_{j=1}^m c_j^* \frac{R_j'(z)}{R_j(z)}$ vanishes identically on $\mathbb{C}$. Letting $k_j := \operatorname{ord}_{z=0} R_j = \operatorname{ord}_{z=1} R_j$ (equal since $R_j(1 - z) = R_j(z)$), we have $\operatorname{Res}_{z=0} h_L = -\sum c_j^* k_j$ while $\operatorname{Res}_{z=1} h_L = 1 - \sum c_j^* k_j$; their difference is $1 \neq 0$, so both cannot vanish simultaneously (arithmetic guard lemma `ZhangZagierLimit.crescent_residue_obstruction`).
3. *Exterior $U_{\mathrm{ext}} = \{|z| > 1,\; |1 - z| > 1\}$:* Here $g(z) = \log|z| + \log|1 - z|$, so $F^*$ is superharmonic on $U_{\mathrm{ext}}$, and by Step 5 $F^*(z) \to +\infty$ as $|z| \to \infty$; hence $F^*$ cannot be constant on $U_{\mathrm{ext}}$ and cannot attain $V_{\mathbb{C}}$ in $U_{\mathrm{ext}}$.

Thus $\operatorname{argmin}_{\mathbb{C}} F^* \subseteq \mathbb{T} \cup (1 - \mathbb{T})$. By $z \mapsto 1 - z$ and $z \mapsto \bar{z}$ symmetry, it suffices to analyze $F^*(e^{it})$ on the two open arcs $(0, \pi/3)$ and $(\pi/3, \pi)$ of $\mathbb{T}$. Define the rational functions $P_j(z) := R_j(z) R_j(1/z)$, so $|R_j(e^{it})|^2 = P_j(e^{it})$ on $\mathbb{T}$. Near any zero of an active $R_j$ on $\mathbb{T}$, $F^*(e^{it}) \to +\infty$, excluding a neighborhood from $\{F^* = V_{\mathbb{C}}\}$. At any endpoint $t_0 \in \{0, \pi/3, \pi\}$ where no active $R_j$ vanishes, the one-sided analytic formula below extends real-analytically across $t_0$. Thus non-constancy on $(0, \pi/3)$ and on $(\pi/3, \pi)$ implies that $\{t \in [0, \pi] : F^*(e^{it}) = V_{\mathbb{C}}\}$ has no accumulation points in $[0, \pi]$ and is therefore finite:
- *Inner arc $t \in (0, \pi/3)$:* Here $g(e^{it}) = 0$, so $2 F^*(e^{it}) = -\sum c_j^* \log P_j(e^{it})$. Constancy on $(0, \pi/3)$ would force $\Phi_{\mathrm{in}}(z) := \sum c_j^* P_j'(z)/P_j(z) \equiv 0$ on $\mathbb{C}$. Since $\deg R_j = 2 d_j$ and $k_j := \operatorname{ord}_{z=0} R_j = \operatorname{ord}_{w=0} Q_j \le d_j$, expanding at $z = \infty$ gives $P_j'(z)/P_j(z) = (2 d_j - k_j)/z + O(z^{-2})$. Hence the $1/z$ coefficient of $\Phi_{\mathrm{in}}$ is $\sum c_j^*(2 d_j - k_j) \ge \sum c_j^* d_j = B^*$, forcing $B^* = 0$, $c_j^* = 0$ for all $j$, and $F^* \equiv g$, which vanishes identically on the inner arc $(0, \pi/3)$ ($0 < V_{\mathbb{C}}$), a contradiction.
- *Outer arc $t \in (\pi/3, \pi)$:* Here $|1 - e^{it}|^2 = -(1 - e^{it})^2 / e^{it}$, so $2 F^*(e^{it}) = \log(-(1 - z)^2/z) - \sum c_j^* \log P_j(z)$ at $z = e^{it}$. Constancy on $(\pi/3, \pi)$ would force
  $$\Phi_{\mathrm{out}}(z) := \frac{2}{z - 1} - \frac{1}{z} - \sum_{j=1}^m c_j^* \frac{P_j'(z)}{P_j(z)} \equiv 0.$$
  Because $z \mapsto 1/z$ fixes $z = 1$ biholomorphically, $\operatorname{ord}_{z=1} P_j = 2 \operatorname{ord}_{z=1} R_j = 2 k_j \le 2 d_j$, so
  $$\operatorname{Res}_{z=1} \Phi_{\mathrm{out}} = 2 - 2\sum_{j=1}^m c_j^* k_j \ge 2\left(1 - \sum_{j=1}^m c_j^* d_j\right) = 2(1 - B^*) \ge 2\delta_0 > 0$$
  (arithmetic guard lemma `ZhangZagierLimit.outer_arc_residue_pos`), contradicting $\Phi_{\mathrm{out}} \equiv 0$.

Therefore $\operatorname{argmin}_{\mathbb{C}} F^*$ is finite, contradicting $I(\mu^*) \ge 0$. Hence **$L^* > 0$ unconditionally**, and complementary slackness $L^* I(\mu^*) = 0$ forces **$I(\mu^*) = 0$**.

**Step 8 (Unconditional support reduction $\operatorname{supp}(\mu^*) \subseteq \mathbb{T} \cup (1 - \mathbb{T})$ and uniqueness).**
On each connected open component $U$ of $\mathbb{C} \setminus (\mathbb{T} \cup (1 - \mathbb{T}))$, $g$ is harmonic, so the distributional Laplacian satisfies
$$-\Delta F^* = 2\pi \sum_{j=1}^m c_j^* \sum_{\beta \in R_j^{-1}(0)} \delta_\beta + 4\pi L^* \mu^* \ge 4\pi L^* \mu^* \ge 0.$$
Thus $F^*$ is superharmonic on $U$. If there existed $z_0 \in \operatorname{supp}(\mu^*) \cap U$, Step 6 would give $F^*(z_0) = V_{\mathbb{C}} = \min_{\mathbb{C}} F^*$, forcing $F^* \equiv V_{\mathbb{C}}$ on $U$ by the superharmonic minimum principle. Taking $-\Delta$ would give $0 = -\Delta F^* \ge 4\pi L^* \mu^*$ on $U$, forcing $\mu^*(U) = 0$ since $L^* > 0$, contradicting $z_0 \in \operatorname{supp}(\mu^*) \cap U$. Thus $\operatorname{supp}(\mu^*) \subseteq \mathbb{T} \cup (1 - \mathbb{T})$.

For uniqueness: let $(\mu_1^*, 0)$ be the minimizer constructed above (with $\operatorname{supp}(\mu_1^*) \subseteq \mathbb{T} \cup (1 - \mathbb{T})$ and optimal dual potential $F^*$ satisfying $F^*(z) > V_{\mathbb{C}}$ on $\{|z| \ge R_*\}$ by Step 5), and let $(\mu_2^*, l_2^*)$ be any primal minimizer on $\mathbb{C}$. Because $\mu_2^*$ is primal-feasible, $\log|z - y| \in L^1(\mu_2^* \otimes \mu_2^*)$ (Lemma A0) and $\log^+|z - y| \in L^1(\mu_2^* \otimes \mu_1^*)$; applying Fuglede's inequality $I(\mu_{2,M}^* - \mu_1^*) \le 0$ to the truncations $\mu_{2,M}^* := \mu_2^*(K_M)^{-1}\mu_2^*|_{K_M}$ and letting $M \to \infty$ via monotone convergence on $(\log|z - y|)_-$ yields $\log|z - y| \in L^1(\mu_2^* \otimes \mu_1^*)$ and $2\int_{\mathbb{C}} U_{\mu_1^*}\,d\mu_2^* \ge I(\mu_2^*) + I(\mu_1^*) > -\infty$. Integrating $F^* \ge V_{\mathbb{C}}$ against $\mu_2^*$ therefore gives
$$V_{\mathbb{C}} \le \int_{\mathbb{C}} F^*\,d\mu_2^* \le \mathcal{L}(\mu_2^*) \le \int_{\mathbb{C}} g\,d\mu_2^* + 2 B^* l_2^* \le \int_{\mathbb{C}} g\,d\mu_2^* + 2 l_2^* = V_{\mathbb{C}},$$
where $\mathcal{L}(\mu) := \int_{\mathbb{C}}(g - \sum_{j=1}^m c_j^*\log|R_j|)\,d\mu - L^* I(\mu)$ and $\mathcal{L}(\mu_2^*) - \int_{\mathbb{C}} F^*\,d\mu_2^* = L^*(2\int_{\mathbb{C}} U_{\mu_1^*}\,d\mu_2^* - I(\mu_1^*) - I(\mu_2^*)) = -L^* I(\mu_2^* - \mu_1^*) \ge 0$. Every inequality in this chain is an equality: $B^* < 1$ forces $l_2^* = 0$; $\int_{\mathbb{C}}(F^* - V_{\mathbb{C}})\,d\mu_2^* = 0$ forces $\operatorname{supp}(\mu_2^*) \subseteq \{F^* = V_{\mathbb{C}}\} \subset \{|z| < R_*\}$ (compact by Step 5); and $L^* > 0$ forces $I(\mu_2^* - \mu_1^*) = 0$. Since both $\mu_1^*$ and $\mu_2^*$ are compactly supported finite-energy probability measures, Fuglede's uniqueness theorem for compactly supported zero-mass signed measures [11, 12] yields $\mu_2^* = \mu_1^*$ (and hence $\operatorname{supp}(\mu_2^*) = \operatorname{supp}(\mu_1^*) \subseteq \mathbb{T} \cup (1 - \mathbb{T})$). Invariance of the problem under $z \mapsto 1 - z$ and $z \mapsto \bar{z}$ (scaled-complex symmetries `ZhangZagierLimit.T_sym_one_minus`, `T_sym_conj`, `norm_swap_one_minus`) then forces $\mu^*$ to be invariant under both involutions. $\square$

---

### 2.3 Theorem A2 and Corollary A3: Growing-Basis Equivalence and Separation Criterion

Let $\{Q_1, Q_2, \dots\}$ enumerate all primitive nonconstant polynomials in $\mathbb{Z}[w]$, and define
$$V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) := \sup_{m \ge 0} V_{\mathbb{T}\cup(1-\mathbb{T})}(Q_1, \dots, Q_m), \qquad V_{\mathrm{LP}}(\mathbb{Z}[z]) := \sup_{\substack{\{P_j\} \subset \mathbb{Z}[z]\setminus\{0\} \\ c_j \ge 0,\; \sum c_j \deg P_j \le 2}} \inf_{z \in \mathbb{C}}\left(g(z) - \sum_j c_j \log|P_j(z)|\right).$$
(Note that $\deg(Q_j \circ T) = 2 d_j$, so $\sum c_j d_j \le 1$ is identical to $\sum c_j \deg R_j \le 2$.)

**Theorem A2 (`PAPER PROOF (UNREFEREED)` + `CITED` [8, 11, 12]).**
1. *(Limit measure on $\mathbb{T} \cup (1 - \mathbb{T})$)* The monotone limit $V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) = \lim_{m \to \infty} V_m$ is attained by a limit probability measure $\mu_\infty^* \in \mathcal{P}(\mathbb{T} \cup (1 - \mathbb{T}))$ (with $l_\infty^* = 0$, invariant under $z \mapsto 1 - z$ and $z \mapsto \bar{z}$) satisfying $I(\mu_\infty^*) \ge 0$ and $\int \log|Q \circ T|\,d\mu_\infty^* \ge 0$ for every $Q \in \mathbb{Z}[w] \setminus \{0\}$.
2. *(Exact growing-basis equivalence)* Combining Theorem A1, the Evans–Vasilesco continuity principle [12, Theorem 3.1.3], and `[BMQS]` [8, `CITED`],
   $$V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) = V_{\mathbb{C}}(\mathbb{Z}[w]) = V_{\mathrm{LP}}(\mathbb{Z}[z]) = C_{82a}.$$
3. *(Minkowski weighted-$L^2$ Gram determinant lemma for conjugate-symmetric measures)* Let $K \subset \mathbb{C}$ be compact and conjugate-symmetric, let $\mu \in \mathcal{P}(K)$ be **conjugate-symmetric** ($\bar{\mu} = \mu$), and let $l \ge 0$. If $\int_K \log|P(z)|\,d\mu(z) + (\deg P) l \ge 0$ for every $P \in \mathbb{Z}[z] \setminus \{0\}$, then automatically $I(\mu) + 2 l \ge 0$. (Conjugate symmetry is essential: for the non-symmetric circle measure $\mu = \omega_{B(10i, 1/2)}$ with $l = 0$, $I(\mu) = -\log 2 < 0$, yet $\tilde{\mu} = \frac{1}{2}(\mu + \bar{\mu})$ satisfies $U_{\tilde{\mu}}(z) > \frac{1}{2}\log 5 > 0$ everywhere on $\mathbb{C}$, so $\int \log|P|\,d\mu = \int \log|P|\,d\tilde{\mu} > 0$ for every $P \in \mathbb{Z}[z] \setminus \{0\}$.)

*Proof.*
1. By Theorem A1, each finite-basis minimizer $\mu_m^*$ lies in the weak-* compact space $\mathcal{P}(\mathbb{T} \cup (1 - \mathbb{T}))$ with $l_m^* = 0$, $I(\mu_m^*) = 0$, symmetry under $z \mapsto 1 - z$ and $z \mapsto \bar{z}$, and $\int \log|Q_j \circ T|\,d\mu_m^* \ge 0$ for all $j \le m$. Passing to a weak-* convergent subsequence $\mu_{m_k}^* \rightharpoonup \mu_\infty^* \in \mathcal{P}(\mathbb{T} \cup (1 - \mathbb{T}))$, weak-* upper semicontinuity of $I(\cdot)$ and $\int \log|Q_j \circ T|\,d(\cdot)$ yields $I(\mu_\infty^*) \ge 0$ and $\int \log|Q_j \circ T|\,d\mu_\infty^* \ge 0$ for all $j \ge 1$, while continuity of $g$ yields $\int g\,d\mu_\infty^* = \lim V_{m_k} = V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w])$.
2. We establish the closed chain $V_{\mathrm{LP}}(\mathbb{Z}[z]) \le V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) = V_{\mathbb{C}}(\mathbb{Z}[w]) \le C_{82a} = V_{\mathrm{LP}}(\mathbb{Z}[z])$:
   - *$V_{\mathrm{LP}}(\mathbb{Z}[z]) \le V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w])$:* Given any finite dual-LP configuration $P_1, \dots, P_r \in \mathbb{Z}[z] \setminus \{0\}$, $c_j \ge 0$, $\sum c_j \deg P_j \le 2$, with $m_0 := \inf_{z \in \mathbb{C}}(g(z) - \sum c_j \log|P_j(z)|)$, averaging $g(z) - \sum c_j \log|P_j(z)| \ge m_0$ with its $z \mapsto 1 - z$ image gives $g(z) - \sum \frac{c_j}{2}\log|P_j(z) P_j(1 - z)| \ge m_0$. By induction on even degree, every $z \mapsto 1 - z$ invariant polynomial $P_j(z) P_j(1 - z) \in \mathbb{Z}[z]$ lies in $\mathbb{Z}[w]$; factoring out its positive integer content $a_{j,0} \ge 1$ (which only increases $g - \sum \frac{c_j}{2}\log|Q_j \circ T| \ge m_0$) and dropping constants yields primitive nonconstant $Q_j \in \mathbb{Z}[w]$ with $\sum \frac{c_j}{2}\deg Q_j \le 1$ and $L = 0$, feasible for $D_{\mathbb{C}}(Q_1, \dots, Q_r) = V_{\mathbb{T}\cup(1-\mathbb{T})}(Q_1, \dots, Q_r)$ by Theorem A1.
   - *$V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) = V_{\mathbb{C}}(\mathbb{Z}[w])$:* Immediate from Theorem A1(4) for every finite $m$.
   - *$V_{\mathbb{C}}(\mathbb{Z}[w]) \le C_{82a}$:* Fix any finite $m \ge 0$, with optimal $(\mu_m^*, L_m^*, c_m^*)$ from Theorem A1 ($L_m^* > 0$, $B_m^* < 1$, $\operatorname{supp}(\mu_m^*) \subseteq \mathbb{T} \cup (1 - \mathbb{T})$). Since $F_m^*(z) = V_m < +\infty$ at every $z \in \operatorname{supp}(\mu_m^*)$, $\operatorname{supp}(\mu_m^*)$ is disjoint from all zeros of active $R_j$. Therefore $2 L_m^* U_{\mu_m^*}(z) = g(z) - \sum c_j^* \log|R_j(z)| + L_m^* I(\mu_m^*) - V_m$ is continuous when restricted to $\operatorname{supp}(\mu_m^*)$. By the **Evans–Vasilesco continuity principle** (`CITED`: Ransford [12, Theorem 3.1.3]), $U_{\mu_m^*}$ is continuous on all of $\mathbb{C}$ (and uniformly continuous globally because $U_{\mu_m^*}(z) - \log|z| \to 0$ as $|z| \to \infty$), with modulus of continuity $\omega(\delta) := \sup_{|z - z'| \le \delta} |U_{\mu_m^*}(z) - U_{\mu_m^*}(z')| \to 0$ as $\delta \downarrow 0$. For any algebraic number $\alpha \in \overline{\mathbb{Q}}$ of degree $d \ge 2$ outside the finite zero set $\mathcal{E}_m := \{\prod_{j=1}^m R_j(\alpha) = 0\}$ with Galois orbit measure $\mu_\alpha$ and $l := (\log a)/d$, let $\sigma_{\alpha, \delta_d}$ smear each conjugate $\alpha_i$ uniformly on the circle of radius $\delta_d := 1/d$. Then $|\int U_{\mu_m^*}\,d\sigma_{\alpha, \delta_d} - \int U_{\mu_m^*}\,d\mu_\alpha| \le \omega(1/d)$, $I(\sigma_{\alpha, \delta_d}) \ge -2(1 - 1/d) l - (\log d)/d$, and Fuglede's theorem $I(\sigma_{\alpha, \delta_d} - \mu_m^*) \le 0$ yields $2\int U_{\mu_m^*}\,d\mu_\alpha - I(\mu_m^*) \ge -2(1 - 1/d)l - (\log d)/d - 2\omega(1/d)$. Integrating $F_m^* \ge V_m$ against $\mu_\alpha$ gives
     $$h_Z(\alpha) \ge V_m + 2(1 - B_m^*) l + \frac{2 L_m^* l}{d} - L_m^*\left(\frac{\log d}{d} + 2\omega(1/d)\right) \ge V_m - L_m^*\left(\frac{\log d}{d} + 2\omega(1/d)\right).$$
     Since the error tends to $0$ as $d \to \infty$, for every $H < V_m$ all $\alpha \in \overline{\mathbb{Q}} \setminus \mathcal{E}_m$ with $h_Z(\alpha) \le H$ have bounded degree $d \le d_0(H)$ and hence are finite in number by Northcott's theorem (rationals $d = 1$ with $h_Z(\alpha) \le H$ are also finite). Thus $V_m \le C_{82a}$ for every $m$, so $V_{\mathbb{C}}(\mathbb{Z}[w]) \le C_{82a}$.
   - *$C_{82a} = V_{\mathrm{LP}}(\mathbb{Z}[z])$:* Established by `[BMQS]` [8, `CITED`].
3. Fix any $\varepsilon > 0$ and let $\mu_\varepsilon := \mu * \rho_\varepsilon$, where $\rho_\varepsilon$ is uniform area measure on $B(0, \varepsilon)$. Since $\mu$ and $\rho_\varepsilon$ are conjugate-symmetric, so is $\mu_\varepsilon$. Direct radial integration gives $U_{\delta_y * \rho_\varepsilon}(z) = \log|z - y|$ for $|z - y| \ge \varepsilon$ and $\log\varepsilon + (|z - y|^2 - \varepsilon^2)/(2\varepsilon^2)$ for $|z - y| < \varepsilon$; hence $U_{\mu_\varepsilon}$ is globally $\frac{1}{\varepsilon}$-Lipschitz on $\mathbb{C}$ with finite energy $I(\mu_\varepsilon)$, increases monotonically in $\varepsilon$, and satisfies $U_{\delta_y * \rho_\varepsilon}(z) \downarrow \log|z - y|$ pointwise as $\varepsilon \downarrow 0$. Moreover, for fixed $y$, $z \mapsto U_{\delta_y * \rho_\varepsilon}(z)$ is subharmonic, so its disk average over $B(z, \varepsilon)$ is at least its center value; integrating against $d\mu(y)\,d\mu(z)$ yields $I(\mu_\varepsilon) \ge I(\mu, \mu_\varepsilon)$.

   For each $N \ge 1$, form the real symmetric positive semidefinite weighted Gram matrix $(H_N)_{j,k} := \int_K z^j \bar{z}^k e^{-2(N+1) U_{\mu_\varepsilon}(z)}\,d\mu(z)$ on $\mathbb{R}^{N+1}$ (real because $\bar{\mu} = \mu$ and $U_{\mu_\varepsilon}(\bar{z}) = U_{\mu_\varepsilon}(z)$). If $\det H_N = 0$, applying Minkowski's convex body theorem to $a^T(H_N + \eta I)a \le c_N (\det(H_N + \eta I))^{1/(N+1)}$ and sending $\eta \downarrow 0$ produces nonzero $P \in \mathbb{Z}[z]$ of degree $\le N$ with arbitrarily small $\int_K |P|^2 e^{-2(N+1)U_{\mu_\varepsilon}}\,d\mu$, contradicting $\int \log|P|\,d\mu \ge -N l$ via Jensen's inequality. Thus $\det H_N > 0$. By Heine's Gram-Vandermonde identity,
   $$\det H_N = \frac{1}{\Gamma(N+2)} \int_{K^{N+1}} \left(\prod_{0 \le r < s \le N} |z_r - z_s|^2\right) \left(\prod_{r=0}^N e^{-2(N+1) U_{\mu_\varepsilon}(z_r)}\right) d\mu(z_0)\cdots d\mu(z_N).$$
   For any pairwise distinct $(z_0, \dots, z_N) \in K^{N+1}$, let $\delta := 1/(N+1)$ and $\nu_N := \frac{1}{N+1}\sum_{r=0}^N (\delta_{z_r} * \omega_{\{|u|=\delta\}})$. Subharmonicity gives $I(\nu_N) \ge \frac{\log\delta}{N+1} + \frac{1}{(N+1)^2}\sum_{r \neq s}\log|z_r - z_s|$, while $\frac{1}{\varepsilon}$-Lipschitzness of $U_{\mu_\varepsilon}$ gives $|\int U_{\mu_\varepsilon}\,d\nu_N - \frac{1}{N+1}\sum_{r=0}^N U_{\mu_\varepsilon}(z_r)| \le \frac{\delta}{\varepsilon}$. Applying Fuglede's inequality $I(\nu_N - \mu_\varepsilon) \le 0$ yields
   $$\frac{1}{(N+1)^2}\sum_{r \neq s}\log|z_r - z_s| - \frac{2}{N+1}\sum_{r=0}^N U_{\mu_\varepsilon}(z_r) \le -I(\mu_\varepsilon) + \frac{\log(N+1)}{N+1} + \frac{2}{\varepsilon(N+1)}.$$
   Exponentiating, integrating against $d\mu^{\otimes (N+1)}$, and dropping $1/\Gamma(N+2) \le 1$ gives
   $$(\det H_N)^{1/(N+1)} \le \exp\left(-(N+1) I(\mu_\varepsilon) + \log(N+1) + \frac{2}{\varepsilon}\right).$$
   Applying Minkowski's convex body theorem to the symmetric ellipsoid $\{a \in \mathbb{R}^{N+1} : a^T H_N a \le R^2\}$ with $c_N = \frac{4}{\pi}\Gamma(\frac{N+3}{2})^{2/(N+1)} = O(N)$ produces a nonzero polynomial $P_N \in \mathbb{Z}[z]$ of degree $d_N \le N$ satisfying $\int_K |P_N(z)|^2 e^{-2(N+1)U_{\mu_\varepsilon}(z)}\,d\mu(z) \le c_N (\det H_N)^{1/(N+1)}$. Applying Jensen's inequality ($\int \log f\,d\mu \le \log\int f\,d\mu$), dividing by $2(N+1)$, and using $\frac{1}{N+1}\int \log|P_N|\,d\mu \ge -\frac{d_N}{N+1} l \ge -l$ gives
   $$-l - I(\mu, \mu_\varepsilon) \le \frac{\log c_N}{2(N+1)} - \frac{1}{2} I(\mu_\varepsilon) + \frac{\log(N+1)}{2(N+1)} + \frac{1}{\varepsilon(N+1)}.$$
   Sending $N \to \infty$ gives $2 I(\mu, \mu_\varepsilon) - I(\mu_\varepsilon) + 2 l \ge 0$. Since $I(\mu_\varepsilon) \ge I(\mu, \mu_\varepsilon)$, this yields $I(\mu, \mu_\varepsilon) + 2 l \ge 0$ for every $\varepsilon > 0$. Finally, letting $\varepsilon \downarrow 0$ via the monotone convergence theorem (as $U_{\delta_y * \rho_\varepsilon}(z) \downarrow \log|z - y|$ bounded above by $\log(\operatorname{diam} K + 2)$) yields $I(\mu) + 2 l = \lim_{\varepsilon \downarrow 0} I(\mu, \mu_\varepsilon) + 2 l \ge 0$. $\square$

**Corollary A3 (Sharp Necessary and Sufficient Separation Criterion for $V_5$ vs. $C_{82a}$ — `PAPER PROOF (UNREFEREED)` + `CONDITIONAL` on `[BMQS]` [8]).**
For the unique five-polynomial equilibrium measure $\mu_5^* \in \mathcal{P}(\mathbb{T} \cup (1 - \mathbb{T}))$:
$$C_{82a} > V_5 \iff \exists \text{ primitive irreducible } Q \in \mathbb{Z}[w] \setminus \{Q_1, \dots, Q_5\} \text{ with } \int \log|Q(T(z))|\,d\mu_5^*(z) < 0.$$

*Proof.* ($\Leftarrow$) If such a $Q$ exists, $\mu_5^*$ is infeasible for the six-polynomial problem $\{Q_1, \dots, Q_5, Q\}$; by uniqueness of $\mu_5^*$ (Theorem A1(4)), every six-polynomial feasible measure has strictly larger $\int g\,d\mu$, so $C_{82a} \ge V_6 > V_5$. ($\Rightarrow$) Conversely, if $\int \log|Q \circ T|\,d\mu_5^* \ge 0$ for every primitive irreducible $Q \in \mathbb{Z}[w] \setminus \{Q_1, \dots, Q_5\}$ (together with $\int \log|Q_j \circ T|\,d\mu_5^* \ge 0$ for $j = 1, \dots, 5$), then factoring any primitive nonconstant $Q \in \mathbb{Z}[w]$ into primitive irreducibles via Gauss's lemma and using additivity of $\log$ gives $\int \log|Q \circ T|\,d\mu_5^* \ge 0$ for every primitive $Q \in \mathbb{Z}[w]$. Since $I(\mu_5^*) = 0$ and $l^* = 0$, $\mu_5^*$ is feasible for every finite basis $\{Q_1, \dots, Q_m\}$, hence $V_m \le \int g\,d\mu_5^* = V_5$ for all $m$, so $C_{82a} = V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) \le V_5$ by Theorem A2(2). $\square$

---

## 3. Certified Continuous Five-Polynomial Ceiling Below `1/4` and Effective $w$-Plane Obstruction (Prong B)

### 3.1 Five Active Polynomials and Equilibrium Hierarchy $V_0 \dots V_5$

The five active polynomials from `gcy-p77` [14] (`data/prong_b_anatomy.json`, `COMPUTED`) are:
- $Q_1(w) = w$ ($\deg 1$, $w$-root $0$, angle $t = 0$ on $\mathbb{T}$);
- $Q_2(w) = w - 1$ ($\deg 1$, $w$-root $1$, angle $t = \pi/3$ on $\mathbb{T}$);
- $Q_3(w) = w^3 + w^2 - 2w + 1$ ($\deg 3$, $w$-roots $-2.14790$ and $0.57395 \pm 0.36899 i$; minimum distance to $\mathbb{T} \cup (1 - \mathbb{T})$ is `0.014907`);
- $Q_4(w) = w^4 - 2w^3 + 4w^2 - 3w + 1$ ($\deg 4$, cyclotomic symmetrization $\Phi_{10}(z)\Phi_{10}(1 - z)$, vanishing directly on $\mathbb{T}$ at $t = \pi/5 = 0.62832$ and $t = 3\pi/5 = 1.88496$);
- $Q_5(w) = w^8 - 3w^7 + 8w^6 - 16w^5 + 26w^4 - 27w^3 + 17w^2 - 6w + 1$ ($\deg 8$, nearest $z$-roots sit `0.00064722` away from $\mathbb{T}$ near $t \approx 0.535$ and $t \approx 1.630$, opening two razor-thin micro-gaps).

Solving the continuous-kernel primal QP on $[0, \pi]$ at $N = 900$ and $N = 1600$ bins (`data/prong_b_anatomy.json`, `COMPUTED`) displays the progression from pure energy ($m = 0$) through all five polynomials ($m = 5$):

| Basis | Primal QP $V_m$ | Dual $L^*$ | Budget $B^*$ | Key Active $c_j^*$ | Support Arcs | $\max \rho_t$ | $\max \rho_w$ |
|---|---:|---:|---:|---|---:|---:|---:|
| $m = 0$ (pure energy, $N = 900$) | `0.1996048751` | `0.618527` | `0.618527` | none | `1` (`[0, pi]`) | `0.5164` | `0.2573` |
| $m = 1$ ($Q_1$, $N = 900$) | `0.2159182794` | `0.457496` | `0.587350` | $c_1 = 0.129854$ | `1` (`[0.2548, pi]`) | `0.6968` | `0.2467` |
| $m = 2$ ($Q_1, Q_2$, $N = 900$) | `0.2492850056` | `0.125876` | `0.512996` | $c_1 = 0.217428, c_2 = 0.169692$ | `2` | `1.6778` | `0.6266` |
| $m = 3$ ($Q_1 \dots Q_3$, $N = 900$) | `0.2492850056` | `0.125876` | `0.512996` | $c_3 \approx 1.8 \times 10^{-12}$ | `2` | `1.6778` | `0.6266` |
| $m = 4$ ($Q_1 \dots Q_4$, $N = 900$) | `0.2497995522` | `0.095949` | `0.510756` | $c_4 = 0.004557$ | `4` (splits at $\pi/5, 3\pi/5$) | `2.0169` | `0.7323` |
| $m = 5$ ($Q_1 \dots Q_5$, $N = 900$) | `0.2498328979` | `0.086780` | `0.510211` | $c_4 = 0.004671, c_5 = 0.000788$ | `6` | `2.0670` | `0.7943` |
| $m = 5$ ($Q_1 \dots Q_5$, $N = 1600$) | `0.2498326827` | `0.086727` | `0.510207` | $c_1 = 0.223914, c_2 = 0.174548, c_3 = 4.8 \times 10^{-8}, c_4 = 0.004667, c_5 = 0.000794$ | **`6`** | **`2.0674`** | **`0.7946`** |

Note that $Q_3$ is nearly dormant in the continuous $K = \infty$ relaxation ($c_3 \approx 4.8 \times 10^{-8}$ at $N = 1600$), whereas $Q_4$ splits the two arcs of $\mu_2^*$ into four and $Q_5$ splits two of those into six. The `6`-arc anatomy of $\mu_5^*$ at $N = 1600$ (`data/prong_b_anatomy.json`, `COMPUTED`) is:

| Arc | $[t_{\mathrm{start}}, t_{\mathrm{end}}]$ (rad) | $[t_{\mathrm{start}}/\pi, t_{\mathrm{end}}/\pi]$ | Mass | $\max \rho_t$ | Gap Opened By |
|---:|---|---|---:|---:|---|
| `1` | `[0.447677, 0.532107]` | `[0.14250, 0.16938]` | `0.10628` | `1.7110` | Left: $Q_1$ ($t = 0$); Right: $Q_5$ ($t \approx 0.535$) |
| `2` | `[0.537998, 0.612611]` | `[0.17125, 0.19500]` | `0.13967` | `2.0395` | Left: $Q_5$; Right: $Q_4$ ($t = \pi/5 = 0.62832$) |
| `3` | `[0.644026, 0.797179]` | `[0.20500, 0.25375]` | `0.26424` | `2.0674` | Left: $Q_4$; Right: $Q_2$ ($t = \pi/3 = 1.04720$) |
| `4` | `[1.425498, 1.623811]` | `[0.45375, 0.51688]` | `0.11118` | `0.6704` | Left: $Q_2$; Right: $Q_5$ ($t \approx 1.630$) |
| `5` | `[1.635592, 1.824087]` | `[0.52063, 0.58063]` | `0.09943` | `0.6287` | Left: $Q_5$; Right: $Q_4$ ($t = 3\pi/5 = 1.88496$) |
| `6` | `[1.951714, 3.141593]` | `[0.62125, 1.00000]` | `0.27920` | `0.3908` | Left: $Q_4$; Right: smooth symmetry point $t = \pi$ ($\rho(\pi) = 0.1544$) |

The equilibrium support stays strictly separated from all singular points ($\operatorname{dist}(\operatorname{supp}\mu_5^*, \{0, 1\}) = 0.4449$ and $\operatorname{dist}(\operatorname{supp}\mu_5^*, \{e^{\pm i\pi/3}\}) = 0.2503$) with globally bounded density ($\max \rho_t \approx 2.0674$, $\max \rho_w \approx 0.7946$).

---

### 3.2 Theorem B1: 256-Bit FLINT/Arb Certified Continuous Primal Ceilings $V_0 < 0.20$ and $V_5 < 1/4$

By definition of the primal infimum (and weak duality $D_{\mathbb{C}} \le V_{\mathbb{C}}$), any explicit probability measure $\tilde{\mu} \in \mathcal{P}(\mathbb{T} \cup (1 - \mathbb{T}))$ whose exact logarithmic energy satisfies $I(\tilde{\mu}) \ge 0$ and whose polynomial integrals satisfy $\int \log|Q_j \circ T|\,d\tilde{\mu} \ge 0$ ($j = 1, \dots, m$) furnishes a rigorous **upper bound** $V_m \le \int g\,d\tilde{\mu}$ on the continuous $K = \infty$ relaxation value $V_m$.

We bundle two explicit rational piecewise-uniform probability measures on $[0, \pi]$ (symmetrized identically onto all four branches $e^{\pm it}$, $1 - e^{\pm it}$ of $\mathbb{T} \cup (1 - \mathbb{T})$):
1. **`data/primal_0poly_cert.json` ($\tilde{\mu}_0$):** `96` disjoint bins, `pi_den = 9600`, `weight_den = 10^9`;
2. **`data/primal_5poly_arc_cert.json` ($\tilde{\mu}_5$):** `150` disjoint bins on the `6` support arcs, `pi_den = 10000`, `weight_den = 10^9`.

Both certificates are verified structurally in Lean `4.34.1` (`ZhangZagierLimit.primal_5poly_structural_valid`, `primal_0poly_structural_valid`, and rational literal ordering `primal_V0_V5_below_quarter`) and certified analytically in 256-bit outward-rounded FLINT/Arb (`scripts/verify_bundle.py`, Stage 5) using:
- Hermite–Hadamard concavity of $t \mapsto \log(2\sin(t/2))$ on $[\pi/3, \pi]$ (so midpoint sums strictly upper-bound $\int g\,d\tilde{\mu}$);
- adaptive 2nd-order midpoint Taylor enclosures for $\int \log|Q_j \circ T|\,d\tilde{\mu}_5$;
- exact antiderivatives for diagonal log-kernels, 2nd-order midpoint Taylor enclosures for $\log\operatorname{sinc}$ and off-diagonal pairwise energies, and a 4x4 corner Taylor enclosure at $(t, u) = (\pi/3, \pi/3)$ for $\tilde{\mu}_0$.

**Theorem B1 (256-Bit FLINT/Arb Certified Continuous Primal Ceilings — `COMPUTED (256-bit FLINT/Arb)` + `PROVED` Lean full-bin structural and literal-ordering theorems).**
1. *(Pure-energy ceiling below $0.20$)* For the explicit `96`-bin measure $\tilde{\mu}_0$ (`data/primal_0poly_cert.json`):
   $$I(\tilde{\mu}_0) \ge +0.000290827480 > 0, \qquad V_0 \le \int g\,d\tilde{\mu}_0 \le 0.199852567249 < \frac{2000}{10000} = 0.20.$$
2. *(Continuous five-polynomial ceiling strictly below $1/4$)* For the explicit `150`-bin `6`-arc measure $\tilde{\mu}_5$ (`data/primal_5poly_arc_cert.json`):
   $$I(\tilde{\mu}_5) \ge +0.000001179433 > 0,$$
   $$\int \log|Q_1 \circ T|\,d\tilde{\mu}_5 \ge +1.463126 \times 10^{-6}, \qquad \int \log|Q_2 \circ T|\,d\tilde{\mu}_5 \ge +1.454425 \times 10^{-6},$$
   $$\int \log|Q_3 \circ T|\,d\tilde{\mu}_5 \ge +1.248877 \times 10^{-6}, \qquad \int \log|Q_4 \circ T|\,d\tilde{\mu}_5 \ge +1.310536 \times 10^{-6},$$
   $$\int \log|Q_5 \circ T|\,d\tilde{\mu}_5 \ge +1.172195 \times 10^{-6},$$
   and combining with the certified five-polynomial dual auxiliary function $F_{\mathrm{p77}}$ of `gcy-p77` [14] — whose signed unit-mass trigonometric reference measure $\nu_{\mathrm{p77}}$ is supported on $\mathbb{T} \cup (1 - \mathbb{T})$ with degree budget $B_{\mathrm{p77}} \approx 0.510204 < 1$, so $F_{\mathrm{p77}}$ is superharmonic on $\mathbb{C} \setminus (\mathbb{T} \cup (1 - \mathbb{T}))$ and satisfies $\inf_{z \in \mathbb{C}} F_{\mathrm{p77}}(z) = \inf_{z \in \mathbb{T} \cup (1 - \mathbb{T})} F_{\mathrm{p77}}(z) \ge 0.24983225070409895 > \frac{999{,}329}{4{,}000{,}000}$ (`global_circle_min_lower` in [14]), whence integrating $F_{\mathrm{p77}}$ against the unique five-polynomial equilibrium measure $\mu_5^* \in \mathcal{P}(\mathbb{T} \cup (1 - \mathbb{T}))$ from Theorem A1 and applying Fuglede's theorem $I(\mu_5^* - \nu_{\mathrm{p77}}) \le 0$ [11, 12] yields the **strict** lower bound $\frac{999{,}329}{4{,}000{,}000} = 0.24983225 < 0.24983225070409895 \le V_5$ directly on $V_5$ (not only on $C_{82a}$) — we obtain:
   $$\frac{999{,}329}{4{,}000{,}000} = 0.24983225 < V_5 \le \int g\,d\tilde{\mu}_5 \le 0.249834913651 < \frac{249{,}835}{1{,}000{,}000} < \frac{1}{4}.$$

Consequently, **no finite-grid refinement ($K \to \infty$) or improved trigonometric optimization within $\{Q_1, \dots, Q_5\}$ can reach `0.249835` or `1/4`**: surpassing `0.249835` unconditionally requires discovering at least one sixth violating polynomial $Q \in \mathbb{Z}[w] \setminus \{Q_1, \dots, Q_5\}$ with $\int \log|Q \circ T|\,d\mu_5^* < 0$.

---

### 3.3 Theorem B2: Sharpened Effective $w$-Plane Disk-Mollified Obstruction

Theorem 4.2 of `gcy-p77` [14] operated in the $z$-plane via a circle-mollified discriminant estimate, incurring a linear $-2C/d$ penalty, an uncomputed mass constant $C$, and the side hypothesis $Q(1/4) \neq 0$. Pushing the measure directly to the $w$-plane via $\tau := T_\# \mu$ and mollifying by a **uniform disk** $\rho_\varepsilon$ of radius $\varepsilon$ simultaneously removes $Q(1/4) \neq 0$, improves the linear $-2C$ constant to logarithmic $\log(\frac{4}{3} C_\tau d) + \frac{5}{4}$, and yields fully Arb-certified explicit bounds on $\tilde{\mu}_5$.

**Theorem B2 (Sharpened Effective $w$-Plane Disk-Mollified Obstruction — `PAPER PROOF (UNREFEREED)` + `COMPUTED (256-bit FLINT/Arb)`).**
Let $\mu \in \mathcal{P}(\mathbb{T} \cup (1 - \mathbb{T}))$ be invariant under $z \mapsto 1 - z$, and let $\tau := T_\# \mu \in \mathcal{P}(\mathbb{C})$ be its pushforward under $T(z) = z(1 - z)$. Suppose $\tau$ satisfies the uniform disk-mass bound
$$\tau(B(w, r)) \le C_\tau \, r \qquad \text{for all } w \in \mathbb{C} \text{ and all } 0 < r \le \varepsilon_0.$$
Then for every primitive squarefree polynomial $Q(w) = a \prod_{i=1}^d (w - \gamma_i) \in \mathbb{Z}[w]$ of degree $d \ge 1$ with leading coefficient $a \ge 1$ and $\varepsilon^* := \frac{3}{4 C_\tau d} \le \varepsilon_0$:
$$\frac{1}{d}\int_{\mathbb{C}} \log|Q(T(z))|\,d\mu(z) = \frac{1}{d}\int_{\mathbb{C}} \log|Q(w)|\,d\tau(w) \ge I(\mu) + \frac{\log a}{d^2} - \frac{\log\left(\frac{4}{3} C_\tau d\right) + \frac{5}{4}}{2 d}.$$

*Proof.* Because $\mu$ is invariant under $z \mapsto 1 - z$ and $|T(z) - T(y)| = |z - y| \cdot |(1 - z) - y|$, we have $I(\tau) = 2 I(\mu)$. Let $\gamma_1, \dots, \gamma_d \in \mathbb{C}$ be the distinct roots of $Q$. Since $Q \in \mathbb{Z}[w]$ is squarefree, its discriminant $\Delta(Q) = a^{2d - 2}\prod_{i < j}(\gamma_i - \gamma_j)^2$ is a nonzero integer (for $d = 1$, $\sum_{i \neq j} = 0$ and $2d - 2 = 0$), so $|\Delta(Q)| \ge 1$ yields $\sum_{i \neq j} \log|\gamma_i - \gamma_j| \ge -(2d - 2)\log a$.

Fix $\varepsilon \in (0, \varepsilon_0]$, let $\rho_\varepsilon := \frac{1}{\pi\varepsilon^2}\mathbf{1}_{B(0, \varepsilon)}\,dA$, and set $\nu_\varepsilon := \frac{1}{d}\sum_{i=1}^d (\delta_{\gamma_i} * \rho_\varepsilon)$. Direct polar integration gives the exact disk potential $U_{\delta_\gamma * \rho_\varepsilon}(w) = \log|w - \gamma|$ for $|w - \gamma| \ge \varepsilon$ and $\log\varepsilon + \frac{|w - \gamma|^2 - \varepsilon^2}{2\varepsilon^2}$ for $|w - \gamma| < \varepsilon$, and exact disk self-energy $I(\rho_\varepsilon) = \log\varepsilon - \frac{1}{4}$. For $i \neq j$, double subharmonic averaging gives $I(\delta_{\gamma_i} * \rho_\varepsilon, \delta_{\gamma_j} * \rho_\varepsilon) \ge \log|\gamma_i - \gamma_j|$. Hence
$$I(\nu_\varepsilon) \ge \frac{1}{d^2}\left[ d\left(\log\varepsilon - \frac{1}{4}\right) + \sum_{i \neq j}\log|\gamma_i - \gamma_j| \right] \ge \frac{\log\varepsilon - \frac{1}{4}}{d} - \frac{2d - 2}{d^2}\log a.$$
Set $\psi_\varepsilon(r) := U_{\delta_\gamma * \rho_\varepsilon}(w) - \log|w - \gamma|$ for $r = |w - \gamma|$, so $\psi_\varepsilon(r) = 0$ for $r \ge \varepsilon$, $\psi_\varepsilon(r) = \log(\varepsilon/r) - \frac{1}{2}(1 - r^2/\varepsilon^2)$ for $0 < r < \varepsilon$, and $-\psi_\varepsilon'(r) = \frac{1}{r} - \frac{r}{\varepsilon^2} \ge 0$. Since $\tau(\{\gamma\}) = 0$ (from $\tau(B(\gamma, r)) \le C_\tau r \to 0$), Tonelli's theorem on $\psi_\varepsilon(|w - \gamma|) = \int_{|w - \gamma|}^\varepsilon (-\psi_\varepsilon'(r))\,dr$ gives
$$\int_{\mathbb{C}} \psi_\varepsilon(|w - \gamma|)\,d\tau(w) = \int_0^\varepsilon (-\psi_\varepsilon'(r))\,\tau(B(\gamma, r))\,dr \le C_\tau \int_0^\varepsilon \left(1 - \frac{r^2}{\varepsilon^2}\right)dr = \frac{2}{3} C_\tau \varepsilon.$$
Averaging over $i = 1, \dots, d$ yields $\int U_{\nu_\varepsilon}\,d\tau \le \frac{1}{d}\int \log|Q|\,d\tau - \frac{\log a}{d} + \frac{2}{3} C_\tau \varepsilon$. Applying Fuglede's energy inequality $I(\tau - \nu_\varepsilon) = I(\tau) - 2\int U_{\nu_\varepsilon}\,d\tau + I(\nu_\varepsilon) \le 0$ [11, 12] gives
$$\frac{2}{d}\int \log|Q(w)|\,d\tau(w) \ge 2 I(\mu) + \frac{2\log a}{d^2} + \frac{\log\varepsilon - \frac{1}{4}}{d} - \frac{4}{3} C_\tau \varepsilon.$$
Setting $\varepsilon = \varepsilon^* = \frac{3}{4 C_\tau d} \le \varepsilon_0$ and dividing by $2$ yields the stated bound. $\square$

#### 256-Bit FLINT/Arb Certified Constants and Global Schur Verification on $\tilde{\mu}_5$

Under $T(e^{\pm it})$, the support of $\tilde{\tau} := T_\# \tilde{\mu}_5$ (`data/primal_5poly_arc_cert.json`) decomposes into three smooth connected planar curve components: two conjugate inner arcs $W_+^{\mathrm{in}}, W_-^{\mathrm{in}}$ ($t \in [t_1, t_3]$) and one smooth outer limaçon arc $W_{\mathrm{out}} = \{w(t) : t \in [t_4, 2\pi - t_4]\}$ passing smoothly through $t = \pi$ ($w = -2$). Since $|w'(t)| = \sqrt{5 - 4\cos t}$, the pushforward combines $e^{it}$ and $1 - e^{it}$ with combined weight $\frac{1}{2} p(t)$, giving 1D arclength density $\rho_w(t) = \frac{p(t)}{2\sqrt{5 - 4\cos t}}$ and curvature $\kappa(t) = \frac{9 - 6\cos t}{(5 - 4\cos t)^{3/2}}$ (strictly decreasing on $[0, \pi]$ since $\frac{d}{dc}\frac{9 - 6c}{(5 - 4c)^{3/2}} = \frac{24 - 12c}{(5 - 4c)^{5/2}} > 0$).

In Stage 5 of `scripts/verify_bundle.py`, 256-bit FLINT/Arb certifies every geometric condition required for Schur's chord-arc bound at $\varepsilon_0 = 15/100 = 0.15$ (`data/arb_certification_receipt.json`, `COMPUTED (256-bit FLINT/Arb)`):
- $t_{\min} \ge 0.4461061568$, maximum angular density $M_t \le 2.0676874385$, maximum $w$-arclength density $M_w \le 0.7977286494$;
- pairwise separation among $\{W_+^{\mathrm{in}}, W_-^{\mathrm{in}}, W_{\mathrm{out}}\}$: $\ge 0.5502481013 > 2\varepsilon_0 = 0.30$ (so every disk $B(w_0, r)$ with $r \le \varepsilon_0$ intersects at most one of the three components);
- maximum curvature $\kappa_{\max} \le 2.1854813159$ ($\pi/\kappa_{\max} \ge 1.4374831899$), Schur chord-arc factor $\frac{2\arcsin(\kappa_{\max}\varepsilon_0)}{\kappa_{\max}\varepsilon_0} \le 2.0376744739$;
- **global Schur self-separation verification:** inner arc total length $\le 0.4260802895 < \pi/\kappa_{\max}$, and across all `5,653` pairs of outer bins on $W_{\mathrm{out}}$ whose arclength separation along $W_{\mathrm{out}}$ is not strictly below $\pi/\kappa_{\max}$, their Euclidean $w$-plane distance is certified $\ge 1.0042715985 > 2\varepsilon_0 = 0.30$ (so Schur's local chord-arc inequality applies globally on all three components);
- **certified $w$-plane mass constant:** $C_{\tilde{\tau}} \le 1.6255113059 < 1.6256 < 4$ (valid for all $d \ge 4$, where $\varepsilon^* = \frac{3}{4 C_{\tilde{\tau}} d} < 0.15$; rational literal comparisons checked in Lean `ZhangZagierLimit.effective_obstruction_constant_bounds`).

| Degree $d$ | Optimal Radius $\varepsilon^*$ (upper) | Certified Lower Bound on $\frac{1}{d}\int \log|Q \circ T|\,d\tilde{\mu}_5$ | Certified Lower Bound on Total $\int \log|Q \circ T|\,d\tilde{\mu}_5$ |
|---:|---:|---:|---:|
| `8` ($Q_5$ scale) | `0.0576741606` | `-0.2564329475` | `-2.0514635797` |
| `20` | `0.0230696643` | `-0.1254797397` | `-2.5095947924` |
| `40` | `0.0115348322` | `-0.0714036199` | `-2.8561447940` |
| `80` | `0.0057674161` | `-0.0400333901` | `-3.2026712070` |
| `120` | `0.0038449441` | `-0.0283779716` | `-3.4053565837` |
| `160` | `0.0028837081` | `-0.0221821903` | `-3.5491504426` |
| `1000` | `0.0004613933` | `-0.0044644505` | `-4.4644504502` |

*Scope note:* Theorem B2 does **not** exclude the existence of a sixth violating polynomial at any degree $d$: at $d = 8$, $Q_5$ achieves integral `-0.08588049` (well inside the `-2.05` envelope). Rather, it gives an explicit certified ceiling $O((\log d)/d)$ on the per-degree negative excursion of any single squarefree factor against $\tilde{\mu}_5$.

---

## 4. Supporting Results: Sublevel Capacity-1 Threshold $H_{\mathrm{cap}}$ and Smith vs. `[BMQS]` Comparison (Prong C)

### 4.1 Theorem C1: Exact Polynomial-Preimage Relation and Closed-Form Möbius Lune Capacities

For $H \ge 0$, define the Zhang-Zagier sublevel compact set $E_H := \{z \in \mathbb{C} : g(z) \le H\}$ and its $w$-plane image $w(E_H) := T(E_H)$.

**Theorem C1 (Exact Capacity Identities and Closed-Form Möbius Lune Capacities — `PAPER PROOF (UNREFEREED)` + `COMPUTED (256-bit FLINT/Arb)` + `PROVED` Lean exact squares).**
1. *(Exact square law)* For every $H \ge 0$, $E_H = T^{-1}(w(E_H))$ (since $g(1 - z) = g(z)$ and $T(z_1) = T(z_2) \iff z_2 \in \{z_1, 1 - z_1\}$), and because $T(z) = -z^2 + z$ has degree $2$ and $|\operatorname{lc}(T)| = 1$, the polynomial-preimage theorem (`CITED`: Ransford [12, Theorem 5.2.5]) yields identically
   $$\operatorname{cap}(w(E_H)) = \operatorname{cap}(E_H)^2 \qquad \forall H \ge 0.$$
2. *(Exact closed form at $H = 0$, the lens $E_0 = \{|z| \le 1,\; |1 - z| \le 1\}$)*
   $$\operatorname{cap}(E_0) = \frac{3\sqrt{3}}{8} = 0.64951905283832\ldots, \qquad \operatorname{cap}(w(E_0)) = \frac{27}{64} = 0.421875.$$
3. *(Exact closed form for the circle union $\mathbb{T} \cup (1 - \mathbb{T})$)*
   $$\operatorname{cap}(\mathbb{T} \cup (1 - \mathbb{T})) = \frac{3\sqrt{3}}{4} = 1.29903810567665\ldots, \qquad \operatorname{cap}(w(\mathbb{T} \cup (1 - \mathbb{T}))) = \frac{27}{16} = 1.6875.$$
4. *(Exact closed form for $H \ge \log 2$)* For every $H \ge \log 2$, $E_H = \{z \in \mathbb{C} : |z(1 - z)| \le e^H\} = T^{-1}(\overline{D}(0, e^H))$, so $\operatorname{cap}(E_H) = e^{H/2}$ and $\operatorname{cap}(w(E_H)) = e^H$.

*Proof of (2) and (3).* Both $E_0$ and the exterior of $\mathbb{T} \cup (1 - \mathbb{T})$ are circular lunes with vertices $z_\pm = \frac{1}{2} \pm i\frac{\sqrt{3}}{2}$ ($|z_+ - z_-| = \sqrt{3}$). The Möbius map $\zeta(z) = \frac{z - z_+}{z - z_-} = 1 - \frac{i\sqrt{3}}{z} + O(z^{-2})$ sends $\mathbb{C}_\infty \setminus E_0$ (exterior angle $\theta_{\mathrm{ext}} = \frac{4\pi}{3}$) onto a sector of opening $\frac{4\pi}{3}$ centered at $\zeta(\infty) = 1$. Raising to the power $p = \frac{\pi}{\theta_{\mathrm{ext}}} = \frac{3}{4}$ maps the sector onto the right half-plane $\operatorname{Re} \eta > 0$ with $\eta(z) = 1 - \frac{3 i\sqrt{3}}{4 z} + O(z^{-2})$, and $\phi(z) = \frac{\eta(z) - 1}{\eta(z) + 1}$ maps $\mathbb{C}_\infty \setminus E_0$ conformally onto $\{|\phi| < 1\}$ with $|\phi(z)| = \frac{3\sqrt{3}}{8|z|} + O(|z|^{-2})$, giving $\operatorname{cap}(E_0) = \frac{3\sqrt{3}}{8}$ and $\operatorname{cap}(w(E_0)) = \frac{27}{64}$. For the outer boundary of $\mathbb{T} \cup (1 - \mathbb{T})$, the exterior angle at $z_\pm$ is $\theta_{\mathrm{ext}} = \frac{2\pi}{3}$, so $p = \frac{3}{2}$ yields $\operatorname{cap}(\mathbb{T} \cup (1 - \mathbb{T})) = \frac{3\sqrt{3}}{4}$ and $\operatorname{cap}(w(\mathbb{T} \cup (1 - \mathbb{T}))) = \frac{27}{16}$ (exact squares and ordering checked in Lean `ZhangZagierLimit.lune_capacity_exact_squares`, corroborated numerically at `1.29903812` and `1.68750003` in `data/prong_b_anatomy.json`). $\square$

---

### 4.2 Theorem C2: 256-Bit FLINT/Arb Certified Enclosure of $H_{\mathrm{cap}}$ to Over Eight Decimal Digits

For $0 < H < \log 2$, the boundary $\partial E_H$ consists of four smooth algebraic arcs (symmetric under $z \mapsto 1 - z$ and $z \mapsto \bar{z}$): circular arcs $|z| = e^H$ and $|1 - z| = e^H$ joined at four corner vertices to Cassini-oval arcs $|z(1 - z)| = e^H$. By the maximum principle for the exterior Green's function $G_{E_H}(z) = \log|z| - \log\operatorname{cap}(E_H) + o(1)$, any function $u(z)$ harmonic on $\mathbb{C} \setminus \operatorname{int}(E_H)$ with $u(z) = \log|z| + o(1)$ as $|z| \to \infty$ satisfies
$$\min_{z \in \partial E_H} u(z) \le \log\operatorname{cap}(E_H) \le \max_{z \in \partial E_H} u(z).$$
Using four frozen Lightning Laplace rational-pole + Laurent certificates (`data/prong_c_lightning_certificates.json`, `18` Laurent terms plus `52`–`54` exact rational interior poles clustered exponentially near the corners), certifying every pole strictly inside $\operatorname{int}(E_H)$ ($g(c_k) < H$, verified in both pure-stdlib Stage 1 and 256-bit Arb Stage 5), and enclosing $u(z)$ over the entire boundary $\partial E_H \cap \{\operatorname{Re} z \ge 1/2, \operatorname{Im} z \ge 0\}$ via 5th-order branch-cut-free `flint.acb_series` Taylor models (`scripts/verify_bundle.py`, Stage 5), we obtain:

**Theorem C2 (256-Bit FLINT/Arb Certified Capacity-1 Threshold — `COMPUTED (256-bit FLINT/Arb)` + `PROVED` Lean literal-ordering theorems).**
The unique threshold $H_{\mathrm{cap}}$ where $\operatorname{cap}(E_{H_{\mathrm{cap}}}) = \operatorname{cap}(w(E_{H_{\mathrm{cap}}})) = 1$ satisfies
$$\frac{3{,}263{,}959{,}853}{10^{10}} = 0.3263959853 < H_{\mathrm{cap}} < 0.3263959937 = \frac{3{,}263{,}959{,}937}{10^{10}},$$
with exact bracket width $84/10^{10} = 8.4 \times 10^{-9} < 10^{-8}$ (`8.08` certified decimal digits; point estimate `0.326395989520`; ordering above `1/4` and PR `#330` checked on the certified rational endpoints in Lean `ZhangZagierLimit.hcap_bracket_exact_comparisons`):
- At $H_{\mathrm{lo}} = 3{,}263{,}959{,}853 / 10^{10}$: $\log\operatorname{cap}(E_{H_{\mathrm{lo}}}) \le -1.542 \times 10^{-11} < 0 \implies \operatorname{cap}(E_{H_{\mathrm{lo}}}) < 1$ (`477 + 530` Arb Taylor panels, `54` interior poles).
- At $H_{\mathrm{hi}} = 3{,}263{,}959{,}937 / 10^{10}$: $\log\operatorname{cap}(E_{H_{\mathrm{hi}}}) \ge +1.605 \times 10^{-11} > 0 \implies \operatorname{cap}(E_{H_{\mathrm{hi}}}) > 1$ (`465 + 515` Arb Taylor panels, `54` interior poles).
- At $H = 1/4$: $\operatorname{cap}(E_{1/4}) \in [0.913564978364,\; 0.913565868288] < 1$ and $\operatorname{cap}(w(E_{1/4})) \in [0.834600969693,\; 0.834602595701] < 1$ (`173 + 246` panels, `52` interior poles).
- At $H = 251{,}969{,}476 / 10^9$ (strictly above PR `#330`'s `0.2519694759*` as of 20 Nov 2026 [15]): $\operatorname{cap}(E_H) \in [0.915758972215,\; 0.915759876327] < 1$ and $\operatorname{cap}(w(E_H)) \in [0.838614495193,\; 0.838616151090] < 1$ (`179 + 242` panels, `52` interior poles).

| Landmark $H$ | $\operatorname{cap}(E_H)$ | $\operatorname{cap}(w(E_H)) = \operatorname{cap}(E_H)^2$ | Evidence Tag |
|---|---|---|---|
| `0` (Lens $E_0$) | `0.649519052838` ($3\sqrt{3}/8$) | `0.421875` ($27/64$) | `PAPER PROOF (UNREFEREED)` + `COMPUTED (256-bit FLINT/Arb)` |
| `0.10` | `0.752130510` | `0.565700304` | `COMPUTED` (`hw = 3.2e-9`) |
| `0.20` | `0.858509814` | `0.737039101` | `COMPUTED` (`hw = 2.5e-9`) |
| `0.24983269` ($V_5$) | `0.913379127` | `0.834261429` | `COMPUTED` (`hw = 2.1e-9`) |
| **`0.25` (`1/4` barrier)** | **`[0.913564978364, 0.913565868288]`** | **`[0.834600969693, 0.834602595701]`** | **`COMPUTED (256-bit FLINT/Arb)`** |
| **`0.251969476` (PR `#330`)** | **`[0.915758972215, 0.915759876327]`** | **`[0.838614495193, 0.838616151090]`** | **`COMPUTED (256-bit FLINT/Arb)`** |
| `0.30` | `0.969837047` | `0.940583899` | `COMPUTED` (`hw = 1.8e-9`) |
| **`[0.3263959853, 0.3263959937]` ($H_{\mathrm{cap}}$)** | **`1` (exact crossing)** | **`1` (exact crossing)** | **`COMPUTED (256-bit FLINT/Arb)` (`8.08` digits)** |
| `0.40` | `1.085512362` | `1.178337088` | `COMPUTED` (`hw = 1.2e-9`) |
| `0.50` | `1.203594394` | `1.448639466` | `COMPUTED` (`hw = 6.8e-10`) |
| `0.60` | `1.319675637` | `1.741543786` | `COMPUTED` (`hw = 2.6e-10`) |
| $\log 2 \approx 0.693147$ | $\sqrt{2} \approx 1.414214$ | `2` (exact) | `PAPER PROOF (UNREFEREED)` |

---

### 4.3 Comparison Against Smith [7], Aguirre–Peral–Serre [6], and `[BMQS]` [8]

1. **$H_{\mathrm{cap}}$ is the max-conjugate ("house") essential minimum for algebraic integers (`PAPER PROOF (UNREFEREED)` + `CITED` [9, 10]):** For every $H < H_{\mathrm{cap}}$, $\operatorname{cap}(E_H) < 1$, so by Fekete's theorem [9] only finitely many algebraic integers $\alpha \in \overline{\mathbb{Z}}$ have all conjugates inside $E_H$. For every $H > H_{\mathrm{cap}}$, $\operatorname{cap}(E_H) > 1$ and $E_H$ is conjugate-symmetric, so by the Fekete–Szegő theorem [10] every open neighborhood of $E_H$ contains infinitely many complete Galois orbits of algebraic integers. Hence
   $$H_{\mathrm{cap}} = \liminf_{\alpha \in \overline{\mathbb{Z}}} \max_{\sigma} g(\sigma(\alpha)) \in [0.3263959853,\; 0.3263959937].$$
   Because $H_{\mathrm{cap}} > 0.326395 > 0.2519694759^* > 0.25$ (PR `#330` as of 20 Nov 2026 [15]), sublevel capacity sits strictly above both `1/4` and PR `#330`: algebraic integers with average Zhang-Zagier height near `0.252` necessarily place some conjugates outside $E_{1/4}$ (and outside $E_{H_{\mathrm{cap}}}$), compensated by a majority of conjugates inside or near the lens $E_0$ where $g(z) = 0$.
2. **Smith [7] and `[BMQS]` [8] target average height, not sublevel capacity (`CITED` [3, 6, 7, 8]):** In the Schur–Siegel–Smyth trace problem [3], Smith [7] constructs algebraic-integer orbits approximating probability measures $\mu$ obeying the Serre–Fekete integral conditions $\int \log|P|\,d\mu \ge 0$ for all $P \in \mathbb{Z}[x] \setminus \{0\}$ (compare Serre's appendix in [6]). For the Zhang-Zagier height on $\mathbb{C}$, `[BMQS]` [8] proves strong LP duality $C_{82a} = V_{\mathrm{LP}}(\mathbb{Z}[z])$. Combined with Theorems A2, B1, and C2, we obtain the exact hierarchy:
   $$I(\nu_0) < V_0 \le 0.199853 < 0.24983225 < V_5 \le C_{82a} = V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) \le 0.25196948^* < H_{\mathrm{cap}}, \qquad V_5 \le 0.24983492.$$
   *(Here $I(\nu_0) \approx 0.161533$, $H_{\mathrm{cap}} \approx 0.326396$, and $0.2519694759^*$ is open PR `#330` as of 20 Nov 2026 [15]; the two separate upper bounds $V_5 \le 0.24983492$ and $V_5 \le C_{82a}$ do not order $0.24983492$ against $C_{82a}$.)*
3. **Support capacity vs. the negative-potential well $\Omega_-$ (`PAPER PROOF (UNREFEREED)` + `COMPUTED`):** While the `6`-arc support $S_5 = \operatorname{supp}(\mu_5^*)$ has $\operatorname{cap}(S_5) \approx 1.28971 > 1$ and $\operatorname{cap}(w(S_5)) \approx 1.66335 > 1$ (`data/prong_b_anatomy.json`), the negative-potential well $\Omega_- := \{w \in \mathbb{C} : U_{\tau_5^*}(w) < 0\}$ obeys $\operatorname{cap}(\Omega_{-\delta}) \le e^{-2\delta} < 1$ for every $\delta > 0$ (integrating $U_{\tau_5^*} \le -\delta$ against the equilibrium measure $\omega_{\Omega_{-\delta}}$ and applying Fuglede's theorem $I(\tau_5^* - \omega_{\Omega_{-\delta}}) \le 0$ with $I(\tau_5^*) = 2 I(\mu_5^*) = 0$). Moreover, because $U_{\mu_5^*}$ is continuous on all of $\mathbb{C}$ by the Evans–Vasilesco continuity principle (as in Theorem A2(2)), the pushforward potential $U_{\tau_5^*}(w) = U_{\mu_5^*}(z_+) + U_{\mu_5^*}(z_-)$ (for $T(z_\pm) = w$) is continuous on $\mathbb{C}$, so $U_{\tau_5^*} \le 0$ on the compact closure $\overline{\Omega_-}$; applying the same Fuglede argument at $\delta = 0$ to $\omega_{\overline{\Omega_-}}$ yields $I(\omega_{\overline{\Omega_-}}) \le 2\int U_{\tau_5^*}\,d\omega_{\overline{\Omega_-}} \le 0$, hence $\operatorname{cap}(\overline{\Omega_-}) \le 1$ directly. On the 2D scan in `data/prong_b_anatomy.json`, $\Omega_-$ lies inside $\operatorname{Re}(w) \in [0.02, 0.98]$, $|\operatorname{Im}(w)| \le 0.72$, with minimum scanned value $U_{\tau_5^*}(0.60 + 0.34 i) \approx -0.4869$. By Fekete's theorem [9], only finitely many algebraic integers have all $w$-conjugates inside $\Omega_{-\delta}$ for any fixed $\delta > 0$.

---

## 5. Supporting Results: Structured Negative Cut Search Through Degree `160` (Prong D)

Guided by the `6`-arc equilibrium measure $\mu_5^*$ ($N = 1600$) and the negative-potential well $\Omega_-$, we ran a structured five-family cut search (`data/prong_d_cut_hunt_results.json`, `COMPUTED`) testing primitive irreducible polynomials $Q \in \mathbb{Z}[w] \setminus \{Q_1, \dots, Q_5\}$ for $\int \log|Q \circ T|\,d\mu_5^* < -10^{-7}$. This is a targeted finite search, **not** an exhaustive search of all integer polynomials up to degree `160`.

### 5.1 Positive Control Validation

Removing $Q_5$ ($\deg 8$) from the active basis and running the weighted FLINT LLL pipeline against $\mu_4^*$ recovered $Q_5$ verbatim (`positive_control_hit_Q5 = true`, verified integral `-0.08588049` in `data/prong_d_cut_hunt_results.json`), confirming end-to-end sensitivity of the Gram weighting, high-precision LLL reduction, and exact FLINT `fmpz_poly` factorization.

### 5.2 Complete Negative-Search Ledger and Cumulative 65-Polynomial QP Check (`COMPUTED`)

| Campaign | Method & Domain | Candidates / Factored | Violators ($< -10^{-7}$) | Smallest Non-Active Integral |
|---|---|---:|---:|---|
| **D0** | Cyclotomic symmetrizations $\Phi_n(z)\Phi_n(1 - z)$ via $T$-projection, $n = 1 \dots 300$ | `235` new irreds (`D0_cyclotomic_n_max = 300`) | **`0`** | `+0.34005` (`cyclo_n4`) |
| **D1a** | High-precision FLINT $U_{\tau_5^*}$-weighted $L^2$-Gram LLL ($\alpha \in \{0.92, 1.00, 1.08\}$), $d = 41 \dots 80$ | `4,320` factored (`D1a_d41_80_factored`) | **`0`** | `+0.06980322` ($\deg 16$, per-deg `+0.004363`) |
| **D1b** | 512-bit FLINT $U_{\tau_5^*}$-weighted LLL, $d = 82 \dots 160$ | `396` factored (`D1b_d82_160_factored`) | **`0`** | `> +2.0` (deg $\ge 82$) |
| **D2a + D2b** | Interior negative-well $\Omega_-$ ($d = 2 \dots 100$) and deep well $\{U_{\tau_5^*} < -0.15\}$ targeted LLL | `1,867` (`D2a_omega_d2_100_factored`) + `1,111` (deep well) | **`0`** | `+0.19469848` ($\deg 2$, $w^2 - w + 1$) |
| **D3** | Expanded residue-class affine-sublattice CVP ($|Q(0)|, |Q(1)|, a_d \le 4$ for $d = 3 \dots 44$ + monic $d = 41 \dots 80$) | `25,284` tested (`D3_residue_cvp_tested`) | **`0`** | `+0.06980322` ($\deg 16$, per-deg `+0.004363`) |
| **D4** | Coprime active-product perturbations $A \pm B$ built from $\{Q_1, \dots, Q_5\}$ | `11,616` tested (`D4_active_perturbations_tested`) | **`0`** | `+0.22514745` ($\deg 6$) |
| **Cumulative QP** | Simultaneous `65`-poly QP ($N = 900$: $Q_1 \dots Q_5$ + top `60` smallest non-active irreds) | `65` constraints | **`0` newly active** | Base `0.24983289790` $\to$ Cum `0.24983289789` ($\Delta = -1.28 \times 10^{-11}$, solver tolerance) |

The five smallest non-active irreducible factors recorded in `data/prong_d_cut_hunt_results.json` (`unique_new_irreds_screened_below_035 = 80`) are: (1) $\deg 16$, `lc = 1`, `c0 = 1`, integral `+0.06980322` (per-degree `+0.00436270`; low-order ascending coefficients `[1, -11, 59, -199, 464, -780, 963, -878, 592, -298, 119, -47, ...]`); (2) $\deg 3$, $w^3 - 4w^2 + 3w - 1$, integral `+0.12691801`; (3) $\deg 11$, `lc = 1`, `c0 = 1`, integral `+0.14275052`; (4) $\deg 6$, $2w^6 - 3w^5 + 7w^4 - 12w^3 + 11w^2 - 5w + 1$, integral `+0.16858483`; and (5) $\deg 8$, $w^8 - 2w^7 + 4w^6 - 7w^5 + 13w^4 - 16w^3 + 12w^2 - 5w + 1$, integral `+0.17500503`. Across all `44,829` structured candidates (`43,483` explicitly itemized in JSON plus `235` cyclotomics and `1,111` deep-well candidates), **zero** new violators were found; $C_{82a} > 1/4$ remains strictly **`OPEN`**.

*Reproducibility notes for `data/prong_d_cut_hunt_results.json`:* (a) For compact storage in `top_25_smallest_nonactive`, the `8` entries of degree $\ge 12$ store only their lowest `12` ascending coefficients (indices `0` through `11`), while the `17` entries of degree $\le 11$ store all $d + 1$ coefficients verbatim; (b) the `235` cyclotomic irreducibles (`D0`, $n \le 300$) and `1,111` deep-well candidates (`D2b`) are tallied in prose alongside the `43,483` counts itemized in the JSON `counts` block (`4,320 + 396 + 1,867 + 25,284 + 11,616 = 43,483`, grand total `44,829`); and (c) in the `65`-polynomial simultaneous QP check, the shift $\Delta = -1.28 \times 10^{-11}$ is strictly numerical QP solver tolerance (adding linear constraints cannot lower the exact minimum; the shift reflects finite stopping precision and is consistent with `0` newly active cuts).

---

## 6. Pre-Registered Prediction Accounting

Before running any new computation, five falsifiable predictions (`P1`–`P5`) were sealed by SHA-256 (`f64aa1be06a5c45c11143b2874605061c403488ce92e7c8a8fffdc07f997f69c`):

- **P1 (Unconditional closure of all four gaps of `gcy-p77` Proposition 4.1 + growing-basis equivalence):** Confirmed (Theorems A1 and A2; $B_{\max} \le 0.883478590017 < 0.8835 < 1$). *Minor pre-registration typo noted transparently:* the pre-registered note wrote $\frac{3\sqrt{3}}{4\pi} L(2, \chi_{-3})$ for $I(\nu_0)$, which is $H_{00} = 2 I(\nu_0)$; the exact formula is $I(\nu_0) = \frac{3\sqrt{3}}{8\pi} L(2, \chi_{-3}) \approx 0.1615329736$, matching the pre-registered numerical lower bound `0.16153297`.
- **P2 (Finite-arc support of $\mu_5^*$, Arb-certified $0.2498322507 < V_5 < 0.249835 < 1/4$, and $w$-plane obstruction with $C_{\tilde{\tau}} \in [0.5, 4.0]$):** Confirmed (`6` arcs; $V_5 \le 0.249834913651 < 249{,}835/1{,}000{,}000 < 1/4$; $C_{\tilde{\tau}} \le 1.6255113059 \in [0.5, 4.0]$).
- **P3 (Exact lune capacities, $H_{\mathrm{cap}} \in [0.29, 0.42]$ to $\ge 8$ Arb digits, $V_0 \in [0.20, 0.249]$, $\operatorname{cap}(S_5) > 1$, $\operatorname{cap}(\overline{\Omega_-}) \le 1$):** **Mostly confirmed with one transparent quantitative miss on $V_0$:** $H_{\mathrm{cap}} \in [0.3263959853, 0.3263959937]$ (`8.08` digits, strictly above `1/4` and PR `#330`), exact lune capacities confirmed, $\operatorname{cap}(S_5) \approx 1.2897 > 1$, and $\operatorname{cap}(\overline{\Omega_-}) \le 1$. **Quantitative miss:** pure-energy $V_0 \approx 0.199605$ (Arb-certified $\le 0.199852567249 < 0.20$) lies `0.000395` below our pre-registered lower bracket `0.20`.
- **P4a (Null-cut prediction across D0–D4):** Confirmed (`0` new violators across `44,829` structured candidates through degree `160`, with positive-control recovery of $Q_5$ at `-0.08588049`).
- **P5 (Zero-assert, zero-write offline verifier + standalone Lean `4.34.1` B3+/B4+ core + $\ge 10$ planted controls):** Confirmed (`15/15` pinned Lean targets, `73/73` pinned local definitions, `10/10` planted Lean refutations, `16/16` planted Python rejections).

---

## 7. Standalone Lean `4.34.1` Core and Multi-Stage Offline Verification Architecture

### 7.1 Lean `4.34.1` Module Summary (`PROVED`)

`lean/ZhangZagierLimitCertified.lean` imports zero Mathlib declarations, compiles cleanly under `lean -DwarningAsError=true`, and replays via `lean/CheckReplay.lean` at `trustLevel = 0` (`117` kernel constants, `15` target theorems, `73` local helper definitions, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `0` custom axioms). Every target theorem's exact literal statement and kernel axiom set is tabulated below:

| Target Theorem (`ZhangZagierLimit.*`) | Exact Kernel Axioms | Category & Exact Literal Statement Proved |
|---|---|---|
| `T_sym_one_minus` | `[Quot.sound, propext]` | Scaled-complex symmetry: `Tmap (invOneMinus z) = Tmap z` for all `z : ScaledC` |
| `T_sym_conj` | `[propext]` | Scaled-complex symmetry: `Tmap (conjC z) = conjC (Tmap z)` |
| `norm_swap_one_minus` | `[Quot.sound, propext]` | Scaled-complex symmetry: `invOneMinus` swaps `normSqNum` and `oneMinusNormSqNum` |
| `qLt_trans` | `[propext]` | Arithmetic guard lemma: exact rational strict-order transitivity over positive denominators |
| `crescent_residue_obstruction` | `[Quot.sound, propext]` | Arithmetic guard lemma (no residue definition): `0 < D -> not (S = 0 and D - S = 0)` |
| `outer_arc_residue_pos` | `[Quot.sound, propext]` | Arithmetic guard lemma (no complex residue): `B < D -> 0 < 2 * (D - B)` |
| `kkt_strict_budget_forces_l_zero` | `[Quot.sound, propext]` | Arithmetic guard lemma: `B < D -> l * (D - B) = 0 -> l = 0` |
| `jensen_strict_budget_bound` | `[]` | Rational literal comparison (inputs certified by Arb): `1165/10000 < (1615329736*10^9)/(10^10*1386294362)` and `8835/10000 < 1` |
| `primal_5poly_structural_valid` | `[propext]` | Full-bin structural check on `primal5Bins`: `length = 150`, sorted disjoint in `[0, pi]`, mass `10^9`, no $\pi/3$ straddle, gaps `[0, 1420]` and `[2544, 4530]`, primitivity and positive lead of $Q_1 \dots Q_5$ |
| `primal_0poly_structural_valid` | `[]` | Full-bin structural check on `primal0Bins`: `length = 96`, sorted disjoint in `[0, pi]`, mass `10^9`, no $\pi/3$ straddle |
| `primal_V0_V5_below_quarter` | `[]` | Rational literal hierarchy (inputs certified by Arb): `1615329736/10^10 < 199853/10^6 < 2000/10^4 < 999329/4000000 < 249835/10^6 < 1/4` |
| `effective_obstruction_constant_bounds` | `[]` | Rational literal bounds (inputs certified by Arb): `797729/10^6 < 7978/10^4`, `1625512/10^6 < 16256/10^4 < 4`, `30/100 < 550248/10^6` |
| `lune_capacity_exact_squares` | `[]` | Exact integer square identities: `3*3*3 = 27`, `8*8 = 64`, `4*4 = 16`, `27/64 < 1 < 27/16`, `4*27*16 = 27*64` |
| `harmonic_cap_bracket_bookkeeping` | `[propext]` | Arithmetic guard lemma (rational transitivity wrapper, no harmonic analysis): `r < lo` and `lo < cap -> r < cap` |
| `hcap_bracket_exact_comparisons` | `[]` | Rational literal ordering (inputs certified by Arb): `999329/4000000 < 249835/10^6 < 1/4 < 251969476/10^9 < 3263959853/10^10 < 3263959937/10^10 < 6931471805/10^10` and width `< 10^{-8}` |

All `15` canonical `DECL_TYPE` SHA-256 digests (`targets_bundle = 17efdd881b356a90520d7acbd1349fe6959e02ba572d2a7ea79b430ccd5ca0b1`) and all `73` individual `LOCAL_DECL` helper SHA-256 digests (`locals_bundle = 6c054d04ed9147e9e26cb5939de3b283ec97a0173204c1afdebb69a9a4c67e3f`) are pinned and verified independently by `scripts/verify_bundle.py`. All `10/10` planted Lean controls in `lean/ZhangZagierLimitCertified_planted_fail.lean` (`fail_hcap_below_quarter`, `fail_hcap_below_pr330`, `fail_V5_above_quarter`, `fail_V0_above_quarter`, `fail_primal5_wrong_mass`, `fail_overlapping_bins`, `fail_bin_straddles_pi3`, `fail_non_primitive_poly`, `fail_cap_w_E0_ge_one`, `fail_budget_bound_gt_one`) are individually refuted by Lean kernel `decide`.

### 7.2 Multi-Stage Offline Verifier (`scripts/verify_bundle.py`)

`scripts/verify_bundle.py` contains `0` Python AST `assert` statements, runs safely under `python -B -O -I`, writes `0` bytes inside the unpacked bundle directory, imports `flint` lazily only in Stage 5 (so `--exact-stdlib --skip-lean` requires zero third-party packages), and supports `--exact-stdlib`, `--skip-lean`, `--only-lean`, and strictly fail-closed `--lean <path>` / `LEAN_BIN`:
- **Stage 0:** Zero-assert AST audit, exact `14`-file / `3`-dir manifest, `SHA256SUMS.txt` (`13/13`), and pinned SHA-256 of all `6` `data/` JSON files.
- **Stage 1:** Pure-Python stdlib structural certification of `primal_5poly_arc_cert.json` (`150` bins) and `primal_0poly_cert.json` (`96` bins), 160-bit pure-stdlib Dirichlet $L(2, \chi_{-3})$ certification of $I(\nu_0) > 1615329736/10^{10}$ and $B_{\max} < 8835/10000$, pure-stdlib interior-pole certification $g(c_k) < H$ for all `212/212` Lightning poles, and strict outward consistency of `data/arb_certification_receipt.json` and `data/prong_d_cut_hunt_results.json`.
- **Stage 2:** Exact 100% verbatim Lean-to-JSON parity (`150 + 96` bins, `5` active polynomials, `hCapLoNum`/`hCapHiNum`/`hCapDen`, and Lean rational literal constants vs. receipt).
- **Stage 3:** Strict numeric, 1-to-1 citation, and hygiene parity across `MANUSCRIPT.md` and `README.md`.
- **Stage 4:** `10/10` isolated planted Python stdlib negative controls rejected (`exit = 1`).
- **Stage 5:** Full live 256-bit FLINT/Arb replay of all `7` Prong A/B/C certifications (including the global Schur check across `5,653` far outer pairs), strict outward comparison against every field of `data/arb_certification_receipt.json`, plus `6` Arb planted numerical negative controls (`16/16` planted Python total).
- **Stage 6:** Standalone Lean `4.34.1` temp-dir compile (`-DwarningAsError=true`), `lean --version` check, `CheckReplay.lean` `trustLevel = 0` replay (`117` constants, `15/15` targets + `73/73` helpers pinned, `0 Classical.choice`), and `10/10` planted Lean refutations.

---

## 8. References (Shoulders of Giants)

- [1] S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. 8 (1995), no. 1, 187–221. (`[Zha95]`)
- [2] D. Zagier, *Algebraic numbers close to both 0 and 1*, Math. Comp. 61 (1993), no. 203, 485–491. (`[Zag93]`)
- [3] C. J. Smyth, *The mean values of totally real algebraic integers*, Math. Comp. 42 (1984), no. 166, 663–681. (`[S84]`)
- [4] Ch. Doche, *On the spectrum of the Zhang–Zagier height*, Math. Comp. 70 (2001), no. 233, 419–430. (`[Doc01a]`)
- [5] V. Flammang, *On the Zhang–Zagier measure*, Int. J. Number Theory 14 (2018), no. 10, 2663–2671. (`[F18]`)
- [6] J. Aguirre and J. C. Peral (with an appendix by J.-P. Serre), *The trace problem for totally positive algebraic integers*, in *Number Theory and Polynomials* (J. McKee and C. Smyth, eds.), London Math. Soc. Lecture Note Ser., vol. 352, Cambridge Univ. Press (2008), 1–19. (`[AP08]`)
- [7] A. Smith, *Algebraic integers with conjugates in a prescribed distribution*, Ann. of Math. (2) 200 (2024), no. 1, 71–122 (arXiv:2111.12660). (`[Smi24]`)
- [8] J. I. Burgos Gil, R. Menares, B. Qu, and M. Sombra, *Closing the gap around the essential minimum of height functions with linear programming*, arXiv:2601.18978 (v1 January 2026; v2 March 2026). (`[BMQS]`)
- [9] M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit ganzzahligen Koeffizienten*, Math. Z. 17 (1923), 228–249. (`[Fek23]`)
- [10] M. Fekete and G. Szegő, *On algebraic equations with integral coefficients whose roots belong to a given point set*, Math. Z. 63 (1955), 158–172. (`[FS55]`)
- [11] B. Fuglede, *On the theory of potentials in locally compact spaces*, Acta Math. 103 (1960), no. 3–4, 139–215. (`[Fug60]`)
- [12] T. Ransford, *Potential Theory in the Complex Plane*, London Math. Soc. Student Texts, vol. 28, Cambridge Univ. Press (1995). (`[Ran95]`)
- [13] E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Grundlehren der mathematischen Wissenschaften, vol. 316, Springer, Berlin (1997). (`[ST97]`)
- [14] Sonny, *Certified Lower and Upper Bounds and Potential-Theoretic Obstructions for the Essential Minimum of the Zhang-Zagier Height*, Zenodo deposit `gcy-p77-zhang-zagier-82a-v1`, DOI `10.5281/zenodo.24638084` (2026). (`[p77]`)
- [15] R. Pinho (with V. Patankar, open PR `#280`), *C82: candidate upper bound 0.2519694759\* (as of 20 Nov 2026) from a degree-104 certificate*, open pull request `#330` on `teorth/optimizationproblems` (November 2026); together with `willk30` (open PR `#440`), R. Pinho (`[Pin26]`), T. Tao (`teorth/optimizationproblems`, `constants/82a.md`), and F. Johansson & FLINT/Arb contributors (`python-flint 0.9.0`). (`[PR330]`)
