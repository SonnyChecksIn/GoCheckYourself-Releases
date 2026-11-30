# Globally Smooth C-Infinity Bootstrap Upper Bound (<= 3.77075571912726269050) for Erdős Problem #77 via Dual Pure-Stdlib / 256-Bit Arb Certification and Lean 4.34.1 Kernel Replay

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p88-erdos77-ramsey-v1` (The GCY Standard, `gcy-standard/2026`, Gates G1–G11)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `05C55`, `05D10` (Primary); `65G20`, `68V15` (Secondary)

---

## Abstract

For Erdős Problem #77 — determining the exponential growth constant $c_{\mathrm{Ramsey}} := \limsup_{k \to \infty} R(k, k)^{1/k}$ of diagonal two-color Ramsey numbers [1], [2], [3], [11] — we certify the upper bound
$$\limsup_{k \to \infty} R(k, k)^{1/k} \le \mathbf{3.770755719127262690495232969344} \qquad \bigl(\text{20-digit outward ceiling } 3.77075571912726269050;\; \text{COMPUTED (cert)} + \text{PAPER PROOF} + \text{CITED [7]}\bigr),$$
the smallest certified upper bound among the cited works `[1]–[14]` as of `2026-11-30`. Starting non-circularly from the published uniform off-diagonal rate theorem (`F_{0.03}`, `e^{F_{0.03}(1)} <= 3.799202739615937197...`, commonly quoted as `3.7992027396`) of Gupta, Ndiaye, Norin, and Wei (`arXiv:2407.19026v2` Theorem 1 and Theorem 14 [7]), we iterate five bootstrap stages within a compact rational-parameterized $C^\infty$ exponential-polynomial family $F_s(\lambda) = \lambda\ln(1/\lambda) + \sum_{m=1}^{5} p_m\lambda^m + \sum_{j=1}^{7} c_j(1 - e^{-2^{j-1}\lambda})$ on $(0, 1]$. Replacing the restrictive Erdős–Szekeres tail $Y = 1 - X$ on $(0, 10^{-4}]$ by a two-sided region-admissible tail $Y(\lambda) = \gamma_Y\lambda$ lifts the slope ceiling $s_0 \ge -0.3008$ to $s_0 = -0.358235$, allowing the 5-stage chain to descend monotonically (`3.781161` $\to$ `3.772312` $\to$ `3.771178` $\to$ `3.770807` $\to$ `3.770756`) until stage-to-stage gain falls below `1e-4` (`5.1165e-5`).

All claims are separated into five explicit evidence tiers. A standalone zero-Mathlib Lean `4.34.1` core (`lean/Erdos77RamseyCertified.lean`, `138` constants, `12` pinned target theorems, `53` pinned transitive helper definitions, `trustLevel = 0`, `classicalChoice = 0`, `leanchecker rc = 0`, `12/12` planted false Lean controls refuted) formally proves (`PROVED (theorem)`) the concave endpoint cell reduction, convex tangent lower bounds, two-sided region orientation rule, domain positivity guard, tail denominator sign-flip guard, alternating-series monotonicity, Stage 5 analytic tail concavity down to $0^+$, concrete literature counterexample witness arithmetic, exact-integer Stage 5 series evaluation (`stage5_expF1_ub12 <= 3770755719128`, corresponding to `3.770755719128` at $10^{-12}$ scale), exact-integer stage improvement ordering, and gap-free cover soundness. Interpreting those exact-integer `invE_*`/`stage5_*` series bounds as real $\exp(F_5(1))$ rests on `PAPER PROOF (UNREFEREED)` and independent dual interval sweeps (`COMPUTED (cert)`), while linking $\exp(F_5(1))$ to $\limsup_{k\to\infty} R(k, k)^{1/k}$ rests on `CITED` Theorems 1 and 14 (`arXiv:2407.19026v2` [7]) combined with those `COMPUTED (cert)` sweeps and `PAPER PROOF` Sections 2–3. Independent dual interval sweeps (`COMPUTED (cert)`) in zero-dependency pure Python 3 stdlib (`160`-bit fixed-point `QBall` with proved Taylor/Lagrange remainder bounds, `0` AST `assert`s, `zero_write = True`) and `256`-bit `flint.arb` [13] agree within `<= 9.5e-31` across all five stages and reject `17/17` isolated planted Python negative controls, while analytic tail/concavity reductions appear as `PAPER PROOF (UNREFEREED)` in Section 3. Independently, Section 4 presents factual audits of the `3.6960839126` (`arXiv:2603.15617v2` Appendix A.3 [8]) and `3.791993699438612` (`maaxgrin/ramsey-3792-bound` [9]) certificates, refuting those published proof certificates without taking a position on whether tighter upper bounds exist (`OPEN`). The exact value of $c_{\mathrm{Ramsey}}$, lower bounds above $\sqrt{2}$ [3], Lean-kernel execution of the full interval sweeps, and external peer review remain strictly **`OPEN`**.

---

## 1. Claim Taxonomy, Cryptographic Anchor & Formal-to-Informal Bridge

### 1.1 Background and Headline Ledger

Ramsey [1] established the finiteness of two-color Ramsey numbers $R(k, \ell)$, and Erdős and Szekeres [2] proved $R(k, \ell) \le \binom{k+\ell-2}{k-1}$, giving $R(k, k) \le 4^{k}$. Following polynomial improvements by Thomason, Conlon, and Sah [4], Campos, Griffiths, Morris, and Sahasrabudhe [5] achieved an exponential reduction below $4^k$ (`arXiv:2303.09521`, Ann. of Math. 2026; shortened in Balister et al. [10]). Gupta, Ndiaye, Norin, and Wei (`arXiv:2407.19026v1` [6], `arXiv:2407.19026v2` [7]) simplified the inductive formulation and optimized the off-diagonal exponent $R(k, \ell) \le \exp(F(\ell/k)k + o(k))$ for $1 \le \ell \le k$, establishing $c_{\mathrm{Ramsey}} \le e^{F_{0.03}(1)} \le 3.799202739615937197\ldots$ (`3.7992027396`) via Theorem 1 and Theorem 14 [7].

| Claim / Witness | Exact Quantitative Result | Evidence Tier | Verification Artifact |
|---|---|---|---|
| **Lean `4.34.1` Formal Algebraic & Exact-Integer Core** | `138` constants, `12/12` target theorems, `53/53` helper pins, `trustLevel = 0`, `classicalChoice = 0`, `leanchecker rc = 0`, exact-integer series evaluation `stage5_expF1_ub12 <= 3770755719128` (`3.770755719128` at $10^{-12}$ scale; real $\exp(F_5(1))$ interpretation via `PAPER PROOF` + `COMPUTED`), `12/12` planted Lean false controls refuted | **`PROVED (theorem)`** | `lean/Erdos77RamseyCertified.lean`, `lean/CheckReplay.lean`, `lean/b3_expr_pins.json` |
| **Stage 1 Smooth $C^\infty$ Upper Bound (from GNNW v2 Thm 1 `F_{0.03}` alone)** | `<= 3.781161076010358014426361974755` (`14,739` cells; gain `-1.804166e-2` vs `3.7992027396`) | **`COMPUTED (cert)`** | `data/smooth_stage1_cert.json`, `scripts/verify_bundle.py` |
| **Stages 2–4 Smooth $C^\infty$ Bootstrap Chain** | Stage 2: `<= 3.772312343994618977789442031189` (`13,436` cells); Stage 3: `<= 3.771177991331212303779890403193` (`14,097` cells); Stage 4: `<= 3.770806884287599424219898818225` (`13,699` cells) | **`COMPUTED (cert)`** | `data/smooth_stage2_cert.json`..`smooth_stage4_cert.json`, `scripts/verify_bundle.py` |
| **Stage 5 Converged Smooth Upper Bound (smallest among `[1]–[14]` as of `2026-11-30`)** | `<= 3.770755719127262690495232969344` (`13,188` cells; `20d` ceiling `3.77075571912726269050`; Stage 4$\to$5 drop `5.116516e-5 < 1e-4`; margin `-0.028447` vs GNNW v2 `3.7992027396`; `QBall` vs `256`-bit `Arb` diff `<= 9.5e-31`) | **`COMPUTED (cert)`** | `data/smooth_stage5_cert.json`, `scripts/verify_bundle.py` (`--exact-stdlib` & `--with-arb`) |
| **Analytic `(0, 10^{-4}]` Tail, Concavity & Two-Sided Region Proofs** | Complete split polynomial/exponential Taylor remainders, `(0, 1]` concavity closure down to `0+`, two-sided `Y_{F_reg}` tail containment | **`PAPER PROOF (UNREFEREED)`** | Sections 2–3 below (linking to `arXiv:2407.19026v2` Thm 1 & Thm 14 [7]) |
| **Published Literature Certificate Audits (`3.696` & Grinsztajn `3.7919937`)** | Refutes published proof certificates of [8] (`(0.25, 0.9988)` outside `R(F_{0.03})` & random coloring) and [9] (`arXiv:2407.19026v1` Lemma 14 — replaced by Lemma 15 in v2 — across `x < 1/2` & `x -> 1`, plus two-sided failure; membership/non-membership in $\mathcal{R}$ via random coloring [3] & Prop. 2.1, concrete witness arithmetic in `theorem8`, sweeps in `verify_bundle.py`) | **`CITED` + `COMPUTED (cert)`** (`theorem8` witness arithmetic: **`PROVED (theorem)`**) | `data/literature_counterexamples.json`, `theorem8`, `scripts/verify_bundle.py` |
| **Literature Benchmarks & Historical Baselines** | Ramsey [1], Erdős–Szekeres [2], Erdős $\sqrt{2}$ lower bound [3], Thomason/Conlon/Sah [4], CGMS [5], GNNW v1/v2 [6], [7], Balister et al. [10], Bloom [11] | **`CITED`** | Section 6 References `[1]–[14]` |
| **Exact Constant $c_{\mathrm{Ramsey}}$, Lower Bound, Lean Sweep Unrolling & Peer Review** | Exact diagonal growth limit, closing gap above $\sqrt{2}$, full-sweep Lean kernel formalization, external peer review | **`OPEN`** | Explicit Non-Goals (`§1.3`) |

### 1.2 Root Cryptographic Integrity Anchor and Strict Five-Tier Discipline

The published archive SHA-256 digest of `gcy-p88-erdos77-ramsey-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. A user verifies the downloaded `.zip` archive directly against that published root SHA-256 digest; inside the unpacked archive, `SHA256SUMS.txt` seals every archive member except itself 1-to-1 across `data/`, `lean/`, and `scripts/`, `MANIFEST.json` records exact byte lengths and SHA-256 digests for all payload files, and `scripts/verify_bundle.py` (`0` Python AST `assert` statements, `zero_write = True`) executes:
- **Stage 0 (Archive Integrity):** Verifies every unpacked member against `SHA256SUMS.txt` and `MANIFEST.json` (which are in turn anchored by the published archive SHA-256 digest) and verifies a before/after filesystem snapshot for zero writes inside the unpacked bundle.
- **Stage 1 (AST, Hygiene & Cross-Document Parity):** Confirms zero `assert` nodes, zero third-party imports under `--exact-stdlib`, LF-only UTF-8 formatting, zero disallowed paths/emails/AI-process/hype markers, live certificate-derived headline-bound and coefficient parity across `README.md`, `MANUSCRIPT.md`, `EXPLAINER_EVERYONE.md`, `EXPLAINER_KIDS.md`, and `PROVENANCE.md`, presence of all 12 Lean theorem names, `[1]`–`[14]` bibliography alignment, and `external_timestamp_authority: false` in `data/study_predictions_archive.json`.
- **Stage 2 (Dual Smooth Bootstrap & Literature Verification):** Verifies all 5 smooth stages (`smooth_stage1_cert.json`..`smooth_stage5_cert.json`) and `literature_counterexamples.json` in `160`-bit pure Python 3 stdlib `QBall` (and optionally in `256`-bit `flint.arb` via `--with-arb`, checking agreement `<= 1e-28`).
- **Stage 3 (`17/17` Planted Python Negative Controls):** Confirms isolated rejection of `17` tampered inputs, including resealed `README.md` 1-digit headline spoof and resealed Stage 5 data tamper.
- **Stage 4 (Lean `4.34.1` `B3+/B4+` Replay):** Fail-closed `--lean` and `LEAN_BIN` resolution with `PATH` prepending and runtime `lean --version` verification, `-DwarningAsError=true` temp compilation, `CheckReplay.lean` kernel replay (`trustLevel = 0`, `classicalChoice = 0`, `12` target `DECL_TYPE` and `53` helper `LOCAL_DECL` SHA-256 pins verified against `lean/b3_expr_pins.json`), `leanchecker` check (`rc = 0`), and individual compilation rejection of `12/12` planted false Lean controls.

Evidence tags throughout strictly separate:
1. **`PROVED (theorem)`**: Mechanized zero-Mathlib Lean `4.34.1` kernel proofs (`Erdos77RamseyCertified.lean`).
2. **`COMPUTED (cert)`**: Outward-rounded `160`-bit `QBall` and `256`-bit `flint.arb` interval verifications and literature refutation sweeps (`scripts/verify_bundle.py`).
3. **`PAPER PROOF (UNREFEREED)`**: Self-contained written mathematical arguments in Sections 2 and 3.
4. **`CITED`**: Results from `[1]–[14]`.
5. **`OPEN`**: Unresolved questions and non-goals explicitly outside machine certification.

### 1.3 Formal-to-Informal Bridge & Explicit Non-Goals (`OPEN`)

| Lean Declaration (`lean/Erdos77RamseyCertified.lean`) | Axioms | Machine Scope (`PROVED (theorem)`) | What Remains Outside Lean (`COMPUTED (cert)` / `PAPER PROOF` / `OPEN`) |
|---|---|---|---|
| `theorem1_concave_endpoint_min` | `[propext, Quot.sound]` | For any secant-concave triple $(F_a, F_\lambda, F_b)$ with $a \le \lambda \le b$ ($a < b$) and any integer slope $c_0$, $(b - a)(F_\lambda + c_0\lambda) \ge (b - a)\min(F_a + c_0 a, F_b + c_0 b)$. | Analytic proof that $F_s''(\lambda) < 0$ on $(0, 1]$ (`PAPER PROOF` §3 + `QBall`/`Arb` `160`/`256`-bit sweeps). |
| `theorem2_convex_tangent_lower_bound` | `[propext, Quot.sound]` | Soundness of `convex_inf_lb_qb`: tangent lower bounds $G_\mu \ge G_m + D(\mu - m)$ over $\mu \in [0, S]$ yield $G_\mu \ge G_m - |D|\max(m, S - m)$ (interior $m$) and $G_\mu \ge G_S - \max(D, 0)S$ ($m = S$). | Real convexity $G'' = -F_{\mathrm{reg}}'' > 0$ and `QBall`/`Arb` evaluation across `69,159` total cells (`COMPUTED (cert)`). |
| `theorem3_two_sided_region_symmetry_reduction` | `[propext, Quot.sound]` | Requiring both orientations ($k \ge \ell$ and $\ell > k$) forces uniform $\ge \varepsilon\max(k, \ell)$ decay; a one-sided disjunction $(a \ge 0 \lor b \ge 0)$ fails whenever $\min(a, b) < 0$. | Graph-symmetry reduction $R(k, \ell) = R(\ell, k)$ and GNNW v2 Observation 10 (`CITED` [7], `PAPER PROOF` §2.2). |
| `theorem4_es_positivity_and_domain_guard` | **`[]` (empty)** | Exhibits `(500, -500)` satisfying $x + y \le 1000$ with $\neg(0 < y)$ (Audit Gap 3), and proves strict domain guard $0 < x, y < S \land x + y \le S \implies 0 < y < S$. | Interval enforcement of `0 < x, y < 1` in `verify_pair_in_region_qb` (`COMPUTED (cert)`). |
| `theorem5_tail_denominator_sign_flip_guard` | **`[]` (empty)** | Proves $0 \le u \le u_0 < D \implies 0 < D - u_0 \le D - u$ and concrete sign-flip `10000 - 5 * 2014 < 0` for `spoof_tail` (`\ell_0 = 0.05, P_1 = -2.86`, Audit Gap 1). | Transcendental evaluation of $E_1 = e^{-s_0 + B_{\mathrm{sum}}\lambda_0}$ across Stages 1–5 (`COMPUTED (cert)`). |
| `theorem6_alt_series_monotonicity` | `[propext, Quot.sound]` | For any non-increasing non-negative sequence $(a_k)$, odd/even partial sums `altSum` strictly bracket the limit ($S_{2m+1} \le S_{2m}, S_{2m+3}$ and $S_{2m+2} \le S_{2m}$). | Connecting concrete `invE_series_aux` alternating terms to the real constant $e^{-1}$. |
| `theorem6_poly_remainder_envelope` | `[propext, Quot.sound]` | Integer inequality $2(1 - u) \le 2(1 - u) + u^2$ for all $u \in \mathbb{Z}$. | Real Taylor/Lagrange remainder bounds for $e^{-u}$ and $\ln(1 + u)$ in `QBall` (`PAPER PROOF` §3). |
| `theorem7_analytic_tail_concavity_and_positivity` | **`[]` (empty)** | From exact Stage 5 integer-scaled coefficients (`s5_p1..s5_p5`, `s5_c1..s5_c7`): exact `s_0 = -0.3582351581`, analytic `(0, 10^{-4}]` concavity `< -10000`, `1 - c_M \lambda_0 > 0`, `1 - \lambda_0 E_1 > 0`, tail $F, F' > 0$, $K_{\mathrm{tail}} > 0$. | Derivation that these algebraic inequalities imply `F_5'' < 0` and `(X, Y) \in \mathcal{R}(F_4)` on all real $\lambda \in (0, 10^{-4}]$ (`PAPER PROOF` §3). |
| `theorem8_horizon3696_and_v1_lemma14_counterexamples` | `[propext, Quot.sound]` | Concrete integer witness inequalities for `(0.25, 0.9988)` (`3.696`), `v1` Lemma 14 Claim 1 defect `alpha * (S - 2x) > 0`, and `x = 1 - 10^{-5}` (`v1` Lemma 14 Claim 2). | Random-coloring membership/non-membership in $\mathcal{R}$ (`CITED` [3] + `PAPER PROOF` §2.2) and adaptive two-sided `R(F_{0.03})` branch-and-bound sweeps in `verify_bundle.py` (`COMPUTED (cert)`). |
| `theorem9_stage5_exact_bound_from_coefficients` | **`[]` (empty)** | Independently evaluates integer functions `invE_lb18`/`invE_ub18` (`21`/`22` alternating terms), `stage5_F1_iv18` (between `13272754373 * 10^8` and `13272754374 * 10^8`), and `stage5_expF1_ub12 <= 3770755719128` (`3.770755719128` < `3.770756` at $10^{-12}$ integer scale) inside the Lean kernel. | Interpreting `invE_*`/`stage5_*` integer bounds as real `exp(F_5(1))` (`PAPER PROOF` / `COMPUTED (cert)`), `30`-digit certification `3.770755719127262690495232969344` in `QBall`/`Arb` (`COMPUTED (cert)`), and linking `exp(F_5(1))` to $\limsup R(k,k)^{1/k}$ (`CITED` [7] + `COMPUTED` + `PAPER PROOF`). |
| `theorem10_strict_record_improvement_chain` | **`[]` (empty)** | Exact integer ordering at $10^{12}$ scale from Stage 5 (`stage5_expF1_ub12 <= 3770755719128`, corresponding to `3.770755719128`) strictly below Stages 4–1, prior polynomial stages, Grinsztajn (`3.7919937`), and GNNW v2 Theorem 1 (`3.7992027397`). | Full `69,159`-cell interval verification and Theorem 14 link mapping these scaled integers to real Ramsey upper bounds (`COMPUTED (cert)` + `PAPER PROOF` + `CITED` [7]). |
| `theorem11_gap_free_node_mesh_soundness` | `[propext, Quot.sound]` | Any $x \in (0, \mathrm{endPt}]$ verified against `(0, \lambda_0]` tail plus `isGapFreeCells \lambda_0 \mathrm{endPt} cells = true` lies in `(0, \lambda_0]` or a verified cell $[a, b]$. | Mapping discrete integer order to real intervals $[\lambda_i, \lambda_{i+1}]$ in `smooth_stage1..5_cert.json`. |

**Explicit Non-Goals (`OPEN`):**
- Lean `4.34.1` does NOT import Mathlib or formalize real Lebesgue/graph-theoretic Ramsey theory (`arXiv:2407.19026v2` Theorem 1 and Theorem 14 [7] are **`CITED`** mathematical foundations).
- Full `69,159`-cell interval sweeps across Stages 1–5 are verified by dual independent interval arithmetic (`160`-bit pure Python `QBall` and `256`-bit `flint.arb`, **`COMPUTED (cert)`**), not replayed cell-by-cell inside the Lean kernel.
- Numerical optimization scripts used to discover the 10-decimal coefficients (`p_m, c_j, c_M, gamma_Y`) and node meshes play zero logical role in certification; validity depends solely on the shipped certificates passing all interval, analytic, and Lean checks.
- Determining the exact Ramsey limit $c_{\mathrm{Ramsey}}$, improving lower bounds above $\sqrt{2}$, and independent third-party specialist peer review remain strictly **`OPEN`**.

---

## 2. Globally Smooth $C^\infty$ Family & 5-Stage Non-Circular Bootstrap

### 2.1 Literally Valid Smooth $C^\infty$ Hypothesis Compliance (`CITED` [7] + `PAPER PROOF`)

Let $\lambda \in (0, 1]$. For completeness, Theorem 14 of Gupta, Ndiaye, Norin, and Wei (`arXiv:2407.19026v2` [7]) states that if $F \colon (0, 1] \to \mathbb{R}_+$ is smooth ($C^\infty$) and $M, X, Y \colon (0, 1] \to (0, 1)$ with $M$ continuous satisfy, for every $\lambda \in (0, 1]$,
1. $F(\lambda) > 0$ and $F'(\lambda) > 0$;
2. $X(\lambda) = \bigl(1 - e^{-F'(\lambda)}\bigr)^{\frac{1}{1 - M(\lambda)}}(1 - M(\lambda))$ and $\bigl(X(\lambda), Y(\lambda)\bigr) \in \mathcal{R}$; and
3. $\psi(\lambda) := F(\lambda) + \frac{1}{2}\bigl(\ln X(\lambda) + \lambda\ln M(\lambda) + \lambda\ln Y(\lambda)\bigr) > 0$,

then $R(k, \ell) \le e^{F(\ell/k)k + o(k)}$ uniformly for all $1 \le \ell \le k$. Explicitly, `arXiv:2407.19026v2` [7] specifies immediately after Theorem 1 that *"The term $o(k)$ in Theorem 1 and in similar statements in this paper is uniform for $1 \le \ell \le k$"* (i.e., there exists $\eta(k)$ with $\eta(k)/k \to 0$ independent of $\ell$), and its Proof of Theorem 14 (eq. (27)) establishes $R(k, \ell) \le e^{(F(\ell/k) + \varepsilon)k}$ *"for all $k$ sufficiently large as a function of $\varepsilon, F, M, X$ and $Y$ and $\ell \le k$"* (threshold independent of $\ell$), grounding Proposition 2.1's inductive uniformity assumption across all five bootstrap stages. In particular, $c_{\mathrm{Ramsey}} = \limsup_{k \to \infty} R(k, k)^{1/k} \le e^{F(1)}$. Note that Theorem 14's hypotheses require $F \colon (0, 1] \to \mathbb{R}_+$ to be smooth and $M \colon (0, 1] \to (0, 1)$ to be continuous, while imposing no continuity assumption on $Y \colon (0, 1] \to (0, 1)$ [7]; here $M$ is continuous on $(0, 1]$ (linear on each $[\lambda_i, \lambda_{i+1}]$ matching $c_M\lambda_0$ at $\lambda_0$), and piecewise-constant $Y$ on $[\lambda_0, 1]$ joined to $Y(\lambda) = \gamma_Y\lambda$ on $(0, \lambda_0]$ maps $(0, 1] \to (0, 1)$.

Every stage $s \in \{1, 2, 3, 4, 5\}$ uses exact 10-decimal rational coefficients $p_1, \dots, p_5 \in \mathbb{Q}$ and $c_1, \dots, c_7 \in \mathbb{Q}$ with exponential rates $\alpha_j := 2^{j-1} \in \{1, 2, 4, 8, 16, 32, 64\}$ inside:
$$F_s(\lambda) = \lambda\ln\frac{1}{\lambda} + g_s(\lambda), \qquad g_s(\lambda) := \sum_{m=1}^{5} p_m \lambda^m + \sum_{j=1}^{7} c_j\bigl(1 - e^{-2^{j-1}\lambda}\bigr), \qquad \lambda \in (0, 1].$$
Because $\lambda\ln(1/\lambda)$ and every exponential-polynomial term are smooth ($C^\infty$) and real-analytic on $(0, 1]$, $F_s \in C^\infty((0, 1])$ unconditionally (satisfying Theorem 14 literally without spline corners or higher-derivative jumps). Because $\alpha_j = 2^{j-1}$, all seven exponentials $e^{-2^{j-1}\lambda}$ are computed from a single `exp(-lambda)` plus six exact squarings.

### 2.2 Non-Circular Region Chain & Two-Sided Admissibility (`PAPER PROOF` + `COMPUTED (cert)`)

Suppose stage $s - 1$ has established $R(k, \ell) \le e^{F_{\mathrm{reg}}(\ell/k)k + \eta(k)}$ with $\eta(k)/k \to 0$ uniformly over all $1 \le \ell \le k$, where $F_{\mathrm{reg}} = F_{0.03}$ (`arXiv:2407.19026v2` Theorem 1 [7]) for Stage 1 and $F_{\mathrm{reg}} = F_{s-1}$ for Stages $s = 2, 3, 4, 5$. Define the two-sided inner admissible region $\mathcal{R}(F_{\mathrm{reg}}) \subset (0, 1)^2$ to consist of all $(x, y) \in (0, 1)^2$ satisfying **either**:
- **(ES branch):** $x + y \le 1$ (classical Erdős–Szekeres bound $R(k, \ell) \le \binom{k+\ell}{\ell} \le x^{-k}y^{-\ell}$ for $x + y \le 1$), **or**
- **(Symmetric two-sided envelope branch):** there exists $\varepsilon_0 > 0$ such that
  $$\inf_{\mu \in (0, 1]} \bigl(-\ln x - \mu\ln y - F_{\mathrm{reg}}(\mu)\bigr) \ge \varepsilon_0 \qquad \text{AND} \qquad \inf_{\mu \in (0, 1]} \bigl(-\ln y - \mu\ln x - F_{\mathrm{reg}}(\mu)\bigr) \ge \varepsilon_0.$$

> **Proposition 2.1 (Two-Sided Region Containment, `PAPER PROOF (UNREFEREED)`).**
> Under uniform asymptotic rate $R(k, \ell) \le e^{F_{\mathrm{reg}}(\ell/k)k + \eta(k)}$ ($1 \le \ell \le k$, $\eta(k)/k \to 0$), any pair $(x, y) \in \mathcal{R}(F_{\mathrm{reg}})$ belongs to GNNW v2 $\mathcal{R}_0 \subseteq \mathcal{R}$ (`arXiv:2407.19026v2` Section 2 [7]).

*Proof.* On the ES branch, binomial maximization yields $R(k, \ell) \le x^{-k}y^{-\ell}$ directly for all $k, \ell \ge 1$. On the two-sided envelope branch, let $\varepsilon_0 > 0$ be the lower bound above and choose $K_1$ so $|\eta(n)| \le \varepsilon_0 n$ for all $n \ge K_1$. For any integers $k, \ell \ge 1$ with $k + \ell \ge 2 K_1$, at least one of $k, \ell$ is $\ge K_1$:
- If $k \ge \ell$ (so $k \ge K_1$), setting $\mu = \ell/k \in (0, 1]$ gives $R(k, \ell) \le e^{F_{\mathrm{reg}}(\mu)k + \eta(k)} \le e^{(-\ln x - \mu\ln y - \varepsilon_0)k + \varepsilon_0 k} = x^{-k}y^{-\ell}$.
- If $\ell > k$ (so $\ell \ge K_1$), graph symmetry $R(k, \ell) = R(\ell, k)$ with $\mu = k/\ell \in (0, 1)$ gives $R(k, \ell) \le e^{F_{\mathrm{reg}}(\mu)\ell + \eta(\ell)} \le e^{(-\ln y - \mu\ln x - \varepsilon_0)\ell + \varepsilon_0\ell} = x^{-k}y^{-\ell}$.
Thus $R(k, \ell) \le x^{-k}y^{-\ell}$ holds for all $k + \ell \ge 2 K_1$, placing $(x, y) \in \mathcal{R}_0 \subseteq \mathcal{R}$ identically (`theorem3`). $\square$

### 2.3 Stage-by-Stage Progression (`COMPUTED (cert)`) & Stage 5 Explicit Parameters

For `F_{0.03}` (`p_G(lam) = -0.25*lam + 0.03*lam^2 + 0.08*lam^3`), `QBall` encloses $e^{F_{0.03}(1)} \in [3.79920273961593719717, 3.79920273961593719718]$. Each subsequent stage is non-circularly verified solely on the preceding stage's uniform bound (`smooth_stage1_cert.json`..`smooth_stage5_cert.json`), monotonically tightening `e^{F_s(1)}` until the Stage $4 \to 5$ step drops below `1e-4`:

| Stage | Input Region | Cells | $\max_{(0,1]} F_s''$ (`QBall` hi) | Min Tail $K_{\mathrm{tail}}$ | Stage-to-Stage Drop | Certified $e^{F_s(1)}$ Upper Bound (`QBall` 30d ceil) | `\|Arb - QBall\|` (256b vs 160b) |
|---|---|---|---|---|---|---|---|
| **Stage 1** | GNNW v2 Thm 1 `F_{0.03}` [7] | `14,739` | `-0.364543682158` | `0.123364171024196306` | `1.804166e-2` | `3.781161076010358014426361974755` | `7.356e-31` |
| **Stage 2** | Certified Stage 1 ($F_1$) | `13,436` | `-0.369017833995` | `0.061074007216655068` | `8.848732e-3` | `3.772312343994618977789442031189` | `1.476e-31` |
| **Stage 3** | Certified Stage 2 ($F_2$) | `14,097` | `-0.372097923869` | `0.131521014057265676` | `1.134353e-3` | `3.771177991331212303779890403193` | `5.197e-31` |
| **Stage 4** | Certified Stage 3 ($F_3$) | `13,699` | `-0.371250670003` | `0.081298059527162471` | `3.711070e-4` | `3.770806884287599424219898818225` | `9.495e-31` |
| **Stage 5** | Certified Stage 4 ($F_4$) | `13,188` | `-0.371478828941` | `0.082942950461649754` | **`5.116516e-5`** | **`3.770755719127262690495232969344`** | `2.264e-31` |

*Exact Stage 5 Rational Parameters (`data/smooth_stage5_cert.json`, $\lambda_0 = 0.0001$, $c_M = 1.5139534884$, $\gamma_Y = 4.1194917246$, $M(\lambda_0) = c_M\lambda_0 = 0.00015139534884$, $\alpha_j = 2^{j-1}$):*
- Polynomial `p = (p_1..p_5)`: `11.9128110243`, `6.4763347075`, `-15.1068444237`, `9.0126284009`, `-1.9151929654`.
- Exponential `c_exp = (c_1..c_7)`: `4.3976962984`, `-24.8599037446`, `11.7260669759`, `-2.1771879871`, `0.3965686890`, `-0.0808730776`, `0.0126115697`.

*Prior Unrolled Polynomial Reference (`COMPUTED`, `data/study_predictions_archive.json`):* Prior fixed degree-12 polynomial perturbations $p(\lambda)e^{-\lambda}$ reached `3.788508263759093155` (Stage 1), `3.779277162782840647` (Stage 2), and `3.779126123854700817` (Stage 3), constrained by high-degree oscillation stiffness and the $Y = 1 - X$ tail ceiling. Smooth Stage 5 improves on that prior Stage 3 value by `-0.00837040472743813` and on GNNW v2 Theorem 1 (`3.7992027396`) by `-0.02844702047273731` (`-0.02844702048867451` against `3.799202739615937197...`).

---

## 3. Analytic Tail, Full Concavity & Cell Proofs (`PAPER PROOF (UNREFEREED)`)

### 3.1 Split Remainder Envelopes and Global Concavity on All of $(0, 1]$

Write $g_s(\lambda) = g_{\mathrm{poly}}(\lambda) + g_{\mathrm{exp}}(\lambda)$ with $g_{\mathrm{poly}}(\lambda) = \sum_{m=1}^{d} p_m\lambda^m$ and $g_{\mathrm{exp}}(\lambda) = \sum_{j=1}^{r} c_j(1 - e^{-\alpha_j\lambda})$ ($d = 5$, $r = 7$, $\alpha_j = 2^{j-1} > 0$). Let
$$g_s'(0) = p_1 + \sum_{j=1}^{r} c_j\alpha_j, \qquad s_0 := g_s'(0) - 1, \qquad g_s''(0) = 2 p_2 - \sum_{j=1}^{r} c_j\alpha_j^2.$$
For any cutoff $\lambda_0 \in (0, 1)$, splitting the degree $\ge 3$ polynomial terms cleanly from the exponential Taylor remainders avoids combinatorial $\binom{m}{3}$ inflation and matches `scripts/verify_bundle.py` verbatim:
$$R_g(\lambda_0) := \sum_{m=3}^{d} |p_m|\lambda_0^{m-3} + \frac{1}{6}\sum_{j=1}^{r} |c_j|\alpha_j^3, \qquad R_{g'}(\lambda_0) := \sum_{m=3}^{d} m|p_m|\lambda_0^{m-3} + \frac{1}{2}\sum_{j=1}^{r} |c_j|\alpha_j^3,$$
$$R_{g''}(\lambda_0) := \sum_{m=3}^{d} m(m-1)|p_m|\lambda_0^{m-3} + \sum_{j=1}^{r} |c_j|\alpha_j^3.$$

> **Lemma 3.1 (Split Remainder Bounds & Full `(0, \lambda_0]` Concavity Down to `0+`).**
> For every $\lambda \in (0, \lambda_0]$:
> 1. $\bigl|g_s(\lambda) - g_s'(0)\lambda - \frac{g_s''(0)}{2}\lambda^2\bigr| \le R_g(\lambda_0)\lambda^3$, hence $g_s(\lambda) \ge (1 + s_0)\lambda - A_{\mathrm{sum}}(\lambda_0)\lambda^2$ and $g_s(\lambda) \le g_s'(0)\lambda + \bigl(\frac{g_s''(0)}{2} + R_g(\lambda_0)\lambda_0\bigr)\lambda^2$, where $A_{\mathrm{sum}}(\lambda_0) := \frac{|g_s''(0)|}{2} + R_g(\lambda_0)\lambda_0$.
> 2. $\bigl|g_s'(\lambda) - g_s'(0)\bigr| \le B_{\mathrm{sum}}(\lambda_0)\lambda$, where $B_{\mathrm{sum}}(\lambda_0) := |g_s''(0)| + R_{g'}(\lambda_0)\lambda_0$.
> 3. $F_s''(\lambda) = -\frac{1}{\lambda} + g_s''(\lambda) \le -\frac{1}{\lambda_0} + g_s''(0) + R_{g''}(\lambda_0)\lambda_0$.

*Proof.* On $(0, \lambda_0]$, every polynomial remainder term $m \ge 3$ satisfies $|\sum_{m=3}^{d} p_m\lambda^m| \le \lambda^3 \sum_{m=3}^d |p_m|\lambda_0^{m-3}$, $|\sum_{m=3}^d m p_m\lambda^{m-1}| \le \lambda^2 \sum_{m=3}^d m|p_m|\lambda_0^{m-3}$, and $|\sum_{m=3}^d m(m-1) p_m\lambda^{m-2}| \le \lambda \sum_{m=3}^d m(m-1)|p_m|\lambda_0^{m-3}$. For each exponential term with $u = \alpha_j\lambda > 0$, Taylor's theorem with Lagrange remainder on $e^{-u}$ at $0$ gives $|1 - e^{-u} - u + \frac{1}{2}u^2| \le \frac{1}{6}u^3$, $|e^{-u} - 1 + u| \le \frac{1}{2}u^2$, and $|1 - e^{-u}| \le u$. Summing yields (1)–(3), and since $-1/\lambda \le -1/\lambda_0$ on $(0, \lambda_0]$, (3) encloses all of $(0, \lambda_0]$ down to $0^+$ with zero `(0, 1e-300)` gap. $\square$

On the complementary compact subintervals $[a_\iota, b_\iota] \subset [\lambda_0, 1]$ (`810` intervals in `QBall`, `2,060` in `Arb`), `verify_bundle.py` computes a centered Taylor-2 midpoint enclosure around $m_\iota = (a_\iota + b_\iota)/2$ with radius $r_\iota = \max(b_\iota - m_\iota, m_\iota - a_\iota)$: exact Taylor expansion of $g_{\mathrm{poly}}''(\lambda)$ at $m_\iota$, plus centered Taylor expansion of $g_{\mathrm{exp}}''(\lambda) = -\sum c_j\alpha_j^2 e^{-\alpha_j\lambda}$ using $\sup_{\lambda \in [a_\iota, b_\iota]} e^{-\alpha_j\lambda} = e^{-\alpha_j a_\iota}$ for the second-order remainder $\frac{1}{2}r_\iota^2 \sum |c_j|\alpha_j^4 e^{-\alpha_j a_\iota}$, combined with $-1/\lambda \le -1/b_\iota$. Every interval satisfies $F_s''(\lambda) < 0$ across all five stages (`<= -0.3645`, and on `(0, 10^{-4}]`, `<= -10009`). Strict concavity $F_{\mathrm{reg}}'' < 0$ on $(0, 1]$ holds identically for $F_{0.03}$ as well via `(0, 1/800]` plus uniform subintervals on `[1/800, 1]`.

### 3.2 Two-Sided Analytic Tail Verification with Denominator Guards ($\lambda \in (0, \lambda_0]$)

Fix $\lambda_0 = 10^{-4}$ and $\mu_0 = 1/500$. On $(0, \lambda_0]$, choose continuous $M(\lambda) = c_M\lambda$ (matching the left endpoint $M_0 = c_M\lambda_0$ of the initial $[\lambda_0, \lambda_1]$ cell!) and $Y(\lambda) = \gamma_Y\lambda$ with $c_M, \gamma_Y > 0$, $c_M\lambda_0 < 1$, $\gamma_Y\lambda_0 < 1$. From Lemma 3.1:
$$F_s(\lambda) \ge \lambda\left(\ln\frac{1}{\lambda_0} + 1 + s_0 - A_{\mathrm{sum}}(\lambda_0)\lambda_0\right) =: \lambda\,\mathrm{tf} > 0, \qquad F_s'(\lambda) \ge \ln\frac{1}{\lambda_0} + s_0 - B_{\mathrm{sum}}(\lambda_0)\lambda_0 =: \mathrm{tfp} > 0.$$
Writing $\delta'(\lambda) := g_s'(\lambda) - g_s'(0)$ with $|\delta'(\lambda)| \le B_{\mathrm{sum}}(\lambda_0)\lambda_0$, we have $e^{-F_s'(\lambda)} = \lambda\,e^{-s_0 - \delta'(\lambda)} \in [E_3\lambda,\; E_1\lambda]$, where $E_1 := e^{-s_0 + B_{\mathrm{sum}}\lambda_0}$ and $E_3 := e^{-s_0 - B_{\mathrm{sum}}\lambda_0}$. Enforce explicitly the three **denominator positivity guards** (`theorem5` / Audit Gap 1):
$$1 - \lambda_0 E_1 > 0, \qquad 1 - c_M\lambda_0 > 0, \qquad 1 - \frac{\lambda_0(E_2 + c_2)}{2} > 0,$$
where $E_2 := \frac{E_1}{(1 - \lambda_0 E_1)(1 - c_M\lambda_0)}$ and $c_2 := \frac{c_M}{1 - c_M\lambda_0}$. Since $u \le -\ln(1 - u) \le \frac{u}{1 - u}$ for all $u \in (0, 1)$, setting $w(\lambda) := -\ln X(\lambda) = \frac{-\ln(1 - e^{-F_s'(\lambda)})}{1 - c_M\lambda} - \ln(1 - c_M\lambda)$ gives:
$$(E_3 + c_M)\lambda =: w_{\min}\lambda \le w(\lambda) \le (E_2 + c_2)\lambda \qquad \forall \lambda \in (0, \lambda_0].$$

> **Theorem 3.2 (Two-Sided Analytic Tail Containment & Margin, `PAPER PROOF (UNREFEREED)`).**
> Assume $F_{\mathrm{reg}}$ is strictly concave on $(0, 1]$ with $F_{\mathrm{reg}}(0^+) = 0$ and $F_{\mathrm{reg}}'(1) > 0$, let $\mu_0 = 1/500 > \lambda_0$, and define $A_{\mathrm{reg}}(\mu_0) \ge \sup_{\mu \in (0, \mu_0]} \frac{F_{\mathrm{reg}}(\mu) - \mu\ln(1/\mu)}{\mu}$ cleanly as:
> - For $F_{0.03}$ ($p_{\mathrm{G},1} = -0.25 < 0$): $A_{\mathrm{reg}}(\mu_0) := 1 + \frac{\mu_0}{2} + p_{\mathrm{G},1}e^{-\mu_0} + \sum_{m \ge 2}|p_{\mathrm{G},m}|\mu_0^{m-1}$.
> - For $F_{s-1}$ ($s \ge 2$): $A_{\mathrm{reg}}(\mu_0) := g_{s-1}'(0) + \max\!\left(0,\; \left(\frac{g_{s-1}''(0)}{2} + R_{g,s-1}(\mu_0)\mu_0\right)\mu_0\right)$ *(taking $\max(0, \dots)$ handles $g_{s-1}''(0) < 0$, where $\sup_{\mu \in (0,\mu_0]} \mu(\dots)$ occurs as $\mu \to 0^+$)*.
>
> If all four scalar checks hold:
> 1. $\mathrm{sideA}_{\mathrm{small}} := w_{\min} - \gamma_Y e^{A_{\mathrm{reg}}(\mu_0) - 1} > 0$,
> 2. $\mathrm{sideA}_{\mathrm{big}} := \ln\!\left(\frac{1}{\gamma_Y\lambda_0}\right) - \frac{F_{\mathrm{reg}}(\mu_0)}{\mu_0} > 0$,
> 3. $\mathrm{sideB} := \ln\!\left(\frac{1}{\gamma_Y\lambda_0}\right) - F_{\mathrm{reg}}(1) > 0$, and
> 4. $K_{\mathrm{tail}} := 1 + s_0 - A_{\mathrm{sum}}(\lambda_0)\lambda_0 - \frac{E_2 + c_2}{2} + \frac{\ln c_M + \ln\gamma_Y}{2} > 0$,
>
> then for EVERY fixed $\lambda \in (0, \lambda_0]$: $(X(\lambda), Y(\lambda)) \in \mathcal{R}(F_{\mathrm{reg}})$ via Proposition 2.1 and $\psi(\lambda)/\lambda \ge K_{\mathrm{tail}} > 0$.

*Proof.* Fix any $\lambda \in (0, \lambda_0]$. Because $X(\lambda) \in (0, 1)$ and $Y(\lambda) = \gamma_Y\lambda \in (0, 1)$, we check both two-sided inequalities with a uniform-in-$\mu$ slack $\varepsilon_0(\lambda) > 0$:
- **Side A ($\mu \in (0, \mu_0]$):** $F_{\mathrm{reg}}(\mu) \le \mu\ln(1/\mu) + \mu A_{\mathrm{reg}}$ gives $-\ln X - \mu\ln Y - F_{\mathrm{reg}}(\mu) \ge w_{\min}\lambda + \mu\ln(\mu / (\gamma_Y\lambda e^{A_{\mathrm{reg}}}))$. Minimizing over $\mu > 0$ attains its exact minimum at $\mu^* = \gamma_Y\lambda e^{A_{\mathrm{reg}} - 1}$, equal to $\lambda\,\mathrm{sideA}_{\mathrm{small}} > 0$.
- **Side A ($\mu \in [\mu_0, 1]$):** Strict concavity of $F_{\mathrm{reg}}$ with $F_{\mathrm{reg}}(0^+) = 0$ makes $\mu \mapsto F_{\mathrm{reg}}(\mu)/\mu$ strictly decreasing on $(0, 1]$, so $F_{\mathrm{reg}}(\mu) \le \mu\,F_{\mathrm{reg}}(\mu_0)/\mu_0$. With $-\ln X > 0$, $-\ln(\gamma_Y\lambda) \ge \ln(1/(\gamma_Y\lambda_0))$, and $\mathrm{sideA}_{\mathrm{big}} > 0$, $-\ln X - \mu\ln Y - F_{\mathrm{reg}}(\mu) > \mu\,\mathrm{sideA}_{\mathrm{big}} \ge \mu_0\,\mathrm{sideA}_{\mathrm{big}} > 0$.
- **Side B ($\mu \in (0, 1]$):** Concavity and $F_{\mathrm{reg}}'(1) > 0$ imply $F_{\mathrm{reg}}'(\mu) > 0$ on $(0, 1]$, hence $F_{\mathrm{reg}}(\mu) \le F_{\mathrm{reg}}(1)$. With $-\mu\ln X > 0$, $-\ln Y - \mu\ln X - F_{\mathrm{reg}}(\mu) > \ln(1/(\gamma_Y\lambda_0)) - F_{\mathrm{reg}}(1) = \mathrm{sideB} > 0$.
Taking $\varepsilon_0(\lambda) := \min(\lambda\,\mathrm{sideA}_{\mathrm{small}},\, \mu_0\,\mathrm{sideA}_{\mathrm{big}},\, \mathrm{sideB}) > 0$, Proposition 2.1 places $(X(\lambda), Y(\lambda)) \in \mathcal{R}(F_{\mathrm{reg}})$. Finally, substituting $F_s(\lambda)/\lambda \ge \ln(1/\lambda) + 1 + s_0 - A_{\mathrm{sum}}\lambda_0$, $\frac{\ln X(\lambda)}{2\lambda} \ge -\frac{E_2 + c_2}{2}$, and $\frac{1}{2}\ln(M(\lambda)Y(\lambda)) = -\ln(1/\lambda) + \frac{\ln c_M + \ln\gamma_Y}{2}$ cancels $\ln(1/\lambda)$ **identically**, leaving $\psi(\lambda)/\lambda \ge K_{\mathrm{tail}} > 0$. $\square$

*Measured Tail Margins (`QBall` 160-bit lower/upper bounds across Stages 1–5):*

| Stage | $s_0$ | $A_{\mathrm{reg}}(\mu_0)$ ub | $\mathrm{sideA}_{\mathrm{small}}$ lb | $\mathrm{sideA}_{\mathrm{big}}$ lb | $\mathrm{sideB}$ lb | $1 - \lambda_0 E_1$ lb | $1 - c_M\lambda_0$ lb | $1 - \frac{\lambda_0(E_2+c_2)}{2}$ lb | $F_s''$ tail ub | $K_{\mathrm{tail}}$ lb |
|---|---|---|---|---|---|---|---|---|---|---|
| **Stage 1** | `-0.295751` | `0.751560` | `0.037049` | `0.952541` | `6.583916` | `0.999865` | `0.999846` | `0.999856` | `-10011.13` | `0.123364` |
| **Stage 2** | `-0.354449` | `0.704250` | `0.042629` | `0.943235` | `6.521024` | `0.999857` | `0.999848` | `0.999852` | `-10009.01` | `0.061074` |
| **Stage 3** | `-0.325960` | `0.645552` | `0.041515` | `0.951847` | `6.475356` | `0.999861` | `0.999847` | `0.999854` | `-10013.76` | `0.131521` |
| **Stage 4** | `-0.350818` | `0.674040` | `0.042319` | `0.947044` | `6.494757` | `0.999857` | `0.999848` | `0.999853` | `-10010.70` | `0.081298` |
| **Stage 5** | `-0.358235` | `0.649183` | `0.042579` | `0.941423` | `6.467321` | `0.999856` | `0.999848` | `0.999852` | `-10009.67` | `0.082942` |

### 3.3 Cell Monotonicity, Concave Endpoint Minimum & Audit Gap Closures (`PAPER PROOF`)

On each cell $[\lambda_i, \lambda_{i+1}] \subset [\lambda_0, 1]$ (`13,188`..`14,739` intervals), $M(\lambda)$ is defined linearly between node values $M_i, M_{i+1} \in [M_{\mathrm{lo}}, M_{\mathrm{hi}}] \subset (0, 1)$ (hence $M$ is continuous on all of $(0, 1]$). Writing $L_X(s, M) := \frac{\ln(1 - e^{-s})}{1 - M} + \ln(1 - M)$, note $\partial L_X / \partial s > 0$ for $s > 0, M < 1$, and $\partial L_X / \partial M = \frac{\ln(1 - e^{-s})}{(1 - M)^2} - \frac{1}{1 - M} < 0$. Since $F_s'' < 0$ on $[\lambda_i, \lambda_{i+1}]$, $F_s'(\lambda_{i+1}) \le F_s'(\lambda) \le F_s'(\lambda_i)$, giving
$$L_X\bigl(F_s'(\lambda_{i+1}), M_{\mathrm{hi}}\bigr) \le \ln X(\lambda) \le L_X\bigl(F_s'(\lambda_i), M_{\mathrm{lo}}\bigr) =: \ln X_{\max}.$$
When $y_i \in (0, 1)$ certifies $(X_{\max}, y_i) \in \mathcal{R}(F_{\mathrm{reg}})$ with positive margin (`theorem2` + `theorem4`), GNNW v2 Observation 10(2) [7] implies $(X(\lambda), y_i) \in \mathcal{R}(F_{\mathrm{reg}})$ for all $\lambda \in [\lambda_i, \lambda_{i+1}]$. Setting $Y(\lambda) \equiv y_i$ on $(\lambda_i, \lambda_{i+1}]$, we have $\ln(M_{\mathrm{lo}} y_i) < 0$ and concavity of $\phi(\lambda) := F_s(\lambda) + \frac{\lambda}{2}\ln(M_{\mathrm{lo}} y_i)$, whose minimum over $[\lambda_i, \lambda_{i+1}]$ occurs at an endpoint (`theorem1`), so
$$\psi(\lambda) \ge \min\bigl(\phi(\lambda_i),\, \phi(\lambda_{i+1})\bigr) + \frac{1}{2} L_X\bigl(F_s'(\lambda_{i+1}), M_{\mathrm{hi}}\bigr) > 0.$$
Notice also the concrete bug fixes embedded in `scripts/verify_bundle.py`:
1. **Gap 1 (Tail denominator guards):** Explicit checks prevent $1 - \lambda_0 E_1 < 0$ sign inversions (`spoof_tail` caught in `NC06`, `NC17`, and Lean `theorem5`).
2. **Gap 2 (Full `(0, 1]` concavity):** Lemma 3.1 closes `(0, \lambda_0]` analytically down to $0^+$ (`NC12` and Lean `theorem7`).
3. **Gap 3 (Strict `0 < x, y < 1` guard):** `verify_pair_in_region_qb` rejects `y <= 0` before ES checks (`NC07` and Lean `theorem4`).
4. **Gap 4 (Outward-rounded arithmetic):** Eliminates `decimal` transcendental rounding assumptions via dual `160`-bit integer fixed-point `QBall` (`_build_exact_tables` with proved truncation bounds) and `256`-bit `flint.arb` [13].

---

## 4. Factual Audit of Published `3.696` and `3.7919937` Certificates (`CITED` + `COMPUTED (cert)`; `theorem8` arithmetic `PROVED`)

We audit two externally circulated upper-bound certificates respectfully and strictly at the mathematical level. **Scope note:** Refuting a published proof certificate does NOT refute whether tighter bounds (such as `3.770756`, `3.696`, or lower) actually hold mathematically (`OPEN`); it demonstrates only that the cited proof constructions fail Theorem 14's hypotheses.

1. **HorizonMath `3.6960839126` (`arXiv:2603.15617v2` Appendix A.3 [8]) — Certificate Invalid:**
   - Appendix A.3 [8] checks region admissibility using a one-sided disjunction (*"$(x, y) \in \mathcal{R}_0$ or $(y, x) \in \mathcal{R}_0$"*), which covers only one ordering of $(k, \ell)$, not both (`theorem3`). Paired with $Y = 0.9988\min(1, c_{\mathrm{hyp}}/X)$, it accepts $(X, Y) = (0.25, 0.9988)$.
   - Under `R(F_{0.03})` (two-sided), `verify_bundle.py` (`NC08`) certifies $(0.25, 0.9988)$ lies outside `R(F_{0.03})` with margin `<= -0.23334538`. Furthermore, Erdős's unconditional random-coloring lower bound $R(k, \ell) > \min\bigl(p^{-(k-1)/2}, (1-p)^{-(\ell-1)/2}\bigr)$ ($k, \ell \ge 3$) with $\nu = 0.01, p = 0.033$ gives $-\nu\ln(0.25) - \ln(0.9988) < \frac{1}{2}\min(-\nu\ln p, -\ln(1-p))$ by gap `>= 0.00171472` (`theorem8` concrete integer inequality, `QBall`, and `256`-bit `Arb`; random-coloring bound `CITED` [3], Prop. 2.1 `PAPER PROOF`), placing $(0.25, 0.9988) \notin \mathcal{R}$. Re-evaluating the `3.696` quintic over all $M \in (0, 1)$ under sound two-sided `R(F_{0.03})` via adaptive outward-rounded branch-and-bound (`_check_poly_fails_two_sided_f03_qb`) computes $\sup_M \psi(\lambda)/\lambda < 0$ at $\lambda = 0.525$ (`<= -9.2e-7`), $0.6$ (`<= -9.498e-5`), $0.8$ (`<= -3.55365e-3`, `NC14`), and $1.0$ (`<= -5.11579e-3`).
2. **Grinsztajn `3.791993699438612` (`maaxgrin/ramsey-3792-bound` [9]) — Certificate Invalid:**
   - The manuscript and verifier [9] invoke Theorem 13 and Lemma 14 of `arXiv:2407.19026v1` [6] with $\alpha = 0.137/e$. Note that `arXiv:2407.19026v2` [7] replaces v1 Lemma 14 with Lemma 15; in v1 [6], Lemma 14 swaps $k$ and $\ell$ using $\ell \le k$, failing for $k < \ell$:
     - *Claim 1 (stated in v1 Lemma 14 for all $0 < x < 1/2$, $y = e^\alpha(1-x)$):* At ratio $m = x/(1-x) \in (0, 1)$ (`x = 0.25, m = 1/3`), $-\ln y - m\ln x - F_{v1}(m) = -\alpha(1 - m) \le -0.03359965 < 0$ (`NC09` & `theorem8`).
     - *Claim 2 (stated in v1 Lemma 14 for all $0 < x \le 1$, and applied in the v1 Proof of Theorem 1 eq. (24)/(25) for $X(\lambda) > 1/2$, with $y = 1 - x e^{-\alpha}$):* At $x = 0.99999$, Claim 2 lies outside `R(F_{0.03})` (`margin <= -0.03947725`, `NC10`) and fails the unconditional random-coloring lower bound at $\nu = 0.00002291, p = 0.000195$ (`theorem8` witness arithmetic + `CITED` [3] + `PAPER PROOF` §2.2).
   - Re-evaluating Grinsztajn's degree-14 polynomial under sound two-sided `R(F_{0.03})` computes $\sup_M \psi(\lambda)/\lambda < 0$ across small $\lambda \in \{0.001, 0.005, 0.01, 0.02, 0.03\}$ (`<= -2.31875e-3` at `0.001`, `<= -3.7181e-4` at `0.01` `NC13`, `<= -1.944e-5` at `0.03`).

---

## 5. Archival Pre-Registered Study Log, Controls & Offline Verification

### 5.1 Pre-Registered Study Log (`data/study_predictions_archive.json`)

Five study hypotheses (`P1`–`P5`) were logged locally in the workspace (`2026-11-30T12:59:25Z` UTC, SHA-256 `78e823a9e8aab72d67e3dbacee8021f13aa4caa6ef3fd29da776c5a2c525616d`; `external_timestamp_authority: false`) prior to optimization. `P1`, `P2`, `P4`, and `P5` were confirmed cleanly, and `P3` achieved `<= 9.5e-31 << 1e-12` dual agreement (while all 5 stages + 14 controls in initial workspace runs took `94.4s` above the `< 90s` pure-stdlib target; `77.85s` for the 5 stages alone).

### 5.2 Planted Negative Controls (`17/17` Python + `12/12` Lean) & What Stays `OPEN`

`scripts/verify_bundle.py` (pure Python 3 stdlib default + optional `--with-arb`) rejects all `17/17` isolated Python negative controls (`NC01`–`NC17`): Stage 1 `p[0]` perturbation, Stage 2 checked on Thm 1 alone, Stage 2 `c_exp[0]` perturbation, non-concave unconstrained polynomial fixture, ES-only region, `spoof_tail`, negative-$y$ domain spoof, HorizonMath `3.696` pair, v1 Lemma 14 Claims 1 and 2, tail `gamma_Y` inflation, analytic `(0, \lambda_0]` concavity break, Grinsztajn and HorizonMath two-sided polynomial checks, resealed `README.md` 1-digit headline spoof (`NC15`), resealed Stage 5 data tamper (`NC16`), and direct `1 - \lambda_0 E_1 \le 0` sign-flip (`NC17`). Lean `4.34.1` independently refutes all `12/12` planted false theorems (`Erdos77RamseyCertified_planted_fail.lean`) while compiling `Erdos77RamseyCertified.lean` cleanly with `-DwarningAsError=true`, `trustLevel = 0`, `classicalChoice = 0`, `leanchecker rc = 0`, and `12 + 53 = 65` SHA-256 kernel pins.

**Strictly `OPEN`:** Exact determination of $\limsup_{k\to\infty} R(k, k)^{1/k}$, closing the gap between $\sqrt{2}$ and `3.77075571912726269050`, kernelizing the full `69,159`-cell interval sweeps inside Lean, and independent peer review remain strictly **`OPEN`**.

---

## 6. References

[1] F. P. Ramsey (1930), *On a problem of formal logic*, Proc. London Math. Soc. 30, 264–286.
[2] P. Erdős and G. Szekeres (1935), *A combinatorial problem in geometry*, Compos. Math. 2, 463–470.
[3] P. Erdős (1947), *Some remarks on the theory of graphs*, Bull. Amer. Math. Soc. 53(4), 292–294.
[4] A. Thomason (1988), *An upper bound for some Ramsey numbers*, J. Graph Theory 12, 509–517; D. Conlon (2009), *Ann. of Math.* 170, 941–960; A. Sah (2023), *Diagonal Ramsey via effective quasirandomness*, Duke Math. J. 172, 545–567.
[5] M. Campos, S. Griffiths, R. Morris, and J. Sahasrabudhe (2026), *An exponential improvement for diagonal Ramsey*, Ann. of Math. (2) 203(3), 869–932 (`arXiv:2303.09521`).
[6] P. Gupta, N. Ndiaye, S. Norin, and L. Wei (2024), *Optimizing the CGMS upper bound on Ramsey numbers*, `arXiv:2407.19026v1` (26 Jul 2024).
[7] P. Gupta, N. Ndiaye, S. Norin, and L. Wei (2026), *Optimizing the CGMS upper bound on Ramsey numbers*, `arXiv:2407.19026v2` (29 Aug 2026); and N. Ndiaye (2025), *Guarantee of cliques and uncertainty of trees: Ramsey theory and leaf powers*, Ph.D. thesis, McGill University.
[8] E. Y. Wang, S. R. Motwani, J. V. Roggeveen, E. Hodges, D. Jayalath, K. Ramakrishnan, J. Foerster, C. Zhang, F. Cipcigan, P. Torr, and A. Abate (2026), *Measuring AI Progress Toward Mathematical Discovery with Automatic Verification*, `arXiv:2603.15617v2` (10 Sep 2026, Appendix A.3).
[9] M. Grinsztajn (2026), *Upper bound certificate (`3.791993699438612`) for diagonal Ramsey numbers*, GitHub repository `https://github.com/maaxgrin/ramsey-3792-bound` (June 2026).
[10] P. Balister, B. Bollobás, M. Campos, S. Griffiths, E. Hurley, R. Morris, J. Sahasrabudhe, and M. Tiba (2026), *Upper bounds for multicolour Ramsey numbers*, J. Amer. Math. Soc. 39(3), 765–780 (`arXiv:2403.02803`).
[11] T. F. Bloom and Erdős Problems contributors (2026), *Erdős Problem #77 (`R(k, k)` exponential growth constant)*, `https://www.erdosproblems.com/77`.
[12] L. de Moura, S. Ullrich, and the Lean 4 Team (2026), *The Lean 4 Theorem Prover (`v4.34.1`)*, `https://lean-lang.org/`.
[13] F. Johansson and the FLINT / Arb Team (2026), *FLINT / Arb arbitrary-precision ball arithmetic (`python-flint`, `flint.arb`)*, `https://flintlib.org/`.
[14] Sonny (2026), *The GCY Standard (`gcy-standard/2026`, Gates G1–G11)* and this companion verification deposit `gcy-p88-erdos77-ramsey-v1`, `https://gocheckyourself.org/standard/` and `https://gocheckyourself.org/reports/gcy-p88-erdos77-ramsey-v1/`.
