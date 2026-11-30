# Unconditional 1230461/9531180832 Lower Bound for Monochromatic 4-AP Density (Erdős Problem #1186): Lemma B Certificates, Aut(A) = Z_2 Symmetry Compression, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p70-erdos1186-delta4-v1` (Version `1.0.1`, `2026-11-29`, The GCY Standard `gcy-standard/2026`; continues Concept DOI `10.5281/zenodo.24632700`, superseding Version `1.0.0` DOI `10.5281/zenodo.24632701`)
- **AMS / MSC Classification:** `05D10` (Ramsey theory), `11B25` (Arithmetic progressions), `90C22` (Semidefinite programming)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

---

## Version 1.0.1 Erratum and Changelog

Version `1.0.1` (`2026-11-29`) supersedes Version `1.0.0` (`10.5281/zenodo.24632701`) under Concept DOI `10.5281/zenodo.24632700` as a **prose, literature-normalization, benchmark-framing, and citation erratum only**.

- **Certified Mathematics & Certificates 100% Unchanged:** The headline lower bound $\delta_4 \ge 1{,}230{,}461/9{,}531{,}180{,}832$ (`> 0.000129098`), all conditional `m = 41`, Proposition A, cyclic, and `k = 3` results, all three data JSON files (`data/cert_vdw35_k29.json`, `data/cert_m41_k10.json`, `data/prs_l128_z2_blocks.json`), all three standalone zero-Mathlib Lean `4.34.1` files (`lean/Erdos1186Certified.lean`, `lean/CheckReplay.lean`, `lean/Erdos1186Certified_planted_fail.lean`), `scripts/verify_bundle.py`, and `LICENSE-CC-BY-4.0.txt` are **100% byte-identical** to Version `1.0.0`.
- **Corrections in Version 1.0.1:**
  1. **Literature normalization fix (Section 1.1):** Corrected the Version `1.0.0` prose gloss and citation table where Lu and Peng's fraction-of-4-APs normalization had been applied to Butler, Costello, and Graham (2010) [6]. Butler, Costello, and Graham [6] measure monochromatic 4-APs **per $n^2$** directly (Fact 1: at least $n^2/W(2,4)^3 = n^2/42{,}875$; 36-block coloring: $< 0.0172202\, n^2$, with no factor of `6` and no `0.1033214`). Lu and Peng (2012, `arXiv:1107.2888`, eq. 1) [8] define $m_k$ as a **fraction of all $k$-APs** (since $\mathrm{AP}_4([n]) \sim n^2/6$, $\delta_4 = m_4/6$): in that fraction normalization they write the double count as $m_4([n]) \ge 6/W(2,4)^3 + o(1)$ (citing BCG) and their integer construction as $m_4([n]) \le 1/12$ (`33.33%` fewer monochromatic 4-APs than the random `1/8` fraction), which convert per $n^2$ to $\delta_4 \ge 1/42{,}875$ and $\delta_4 \le 1/72$. Version `1.0.0` mistakenly applied the `/6` fraction conversion to BCG's already per-$n^2$ figures (producing the nonexistent `c_4 <= 0.1033214` and attributing `6/W(2,4)^3` to BCG). Our bound $1{,}230{,}461/9{,}531{,}180{,}832$ was already computed and proved in the exact per-$n^2$ normalization (`erdosproblems.com/1186` [10], `formal-conjectures` [11], and BCG [6]).
  2. **Sharper elementary double-count benchmark (Abstract, Section 1.1, Section 3.1):** While `1/W(2,4)^3 = 1/42,875` (`5.535x`) is BCG Fact 1's crude double-counting bound, an elementary direct double count with $W(2,4) = 35$ (`PROVED` [elementary]) already yields $\delta_4 \ge 1/(68 \cdot 187) = 1/12{,}716 \approx 7.8641 \times 10^{-5}$ (`~1.642x` below our certified bound; exact rational ratio `COMPUTED`). Both benchmarks are now stated explicitly.
  3. **Finite-field vs. integer distinction (`erdosproblems.com/1186`):** Clarified that Wolf (2010) [7] treats the $\mathbb{Z}_p / \mathbb{F}_p$ analogue $\tilde{\delta}_4$ (`cf.`, distinct from integer $\{1,\dots,n\}$), that `erdosproblems.com/1186` [10] currently lists only $\mathbb{F}_p$-analogue results by Wolf and Lu–Peng (no integer $k = 4$ bounds), and that Lu and Peng (2012) [8] treat both $\mathbb{Z}_n / \mathbb{F}_p$ and the integer $\{1,\dots,n\}$ upper bound `1/72`.
  4. **Standard naming:** Updated standard naming to **The GCY Standard** (`gcy-standard/2026`, Gates `G1–G11`).

---

## Abstract

Erdős Problem `#1186` (originally posed by R. Graham at the 1999 Budapest Erdős conference and catalogued on `erdosproblems.com/1186`) asks for the asymptotic minimum density $\delta_k = \liminf_{n \to \infty} m_k(n)/n^2$ of monochromatic $k$-term arithmetic progressions over all $2$-colorings of $\{1, \dots, n\}$. For $k = 3$, Parrilo, Robertson, and Saracino (2006, 2008) established $\delta_3 \le 117/2192$ and proved SDP lower bounds converging toward that value (with unrefereed $k = 3$ proof and formalization claims posted in 2026 by Toledo and Snively). For $k = 4$, the exact value of $\delta_4$ remains strictly **`OPEN`**, bracketed in the refereed integer literature between Butler, Costello, and Graham's (2010) Fact 1 double-counting bound $1/W(2,4)^3 = 1/35^3 = 1/42{,}875 \approx 2.33236 \times 10^{-5}$ per $n^2$ (Chvátal 1970, $W(2,4) = 35$; a tighter elementary double count using $W(2,4) = 35$ directly already gives $\delta_4 \ge 1/12{,}716 \approx 7.8641 \times 10^{-5}$, `PROVED` [elementary]) and Lu and Peng's (2012) integer upper bound $\delta_4 \le 1/72 \approx 0.0138889$ per $n^2$ (improving on Butler, Costello, and Graham 2010, $< 0.0172202$ per $n^2$; cf. Wolf 2010 and Lu and Peng 2012 for the $\mathbb{Z}_p / \mathbb{F}_p$ analogue $\tilde{\delta}_4$ catalogued on `erdosproblems.com/1186`, and Yang and Mao 2026 for general constellations).

This deposit contributes two strictly separated, offline-reproducible mathematical results:

1. **Part A (`k = 4`, Lemma B Lower Bounds, Degree-$\le 3$ Obstacle, and Cyclic Constructions):**
   - **Unconditional Lower Bound (`PROVED`, computer-assisted):** Applying a window-charging inequality (Lemma B) at window length $m = W(2,4) = 35$ with $K = 29$ step-size bins and uniform weights ($W = 1$, $t = 1$, `data/cert_vdw35_k29.json`, SHA-256 `c7b79ffab676a7cd48449a5b7bee49c3d4f419b2ed4eb0202d668f12735efa0d`) proves unconditionally that
     $$\delta_4 \ge \frac{1{,}230{,}461}{9{,}531{,}180{,}832} \approx 0.0001290984844$$
     (strictly downward-truncated **`0.000129098`**), exceeding $5.535 \times$ (`COMPUTED`) BCG Fact 1's crude double-counting bound $1/35^3 = 1/42{,}875$ and improving by $\approx 1.642 \times$ (`COMPUTED`) on the sharper elementary length-35 double count $1/12{,}716 \approx 7.8641 \times 10^{-5}$ (`PROVED` [elementary]). Both the exhaustive verification $W(2,4) = 35$ (`20,351` tree nodes, zero symmetry reduction, plus the explicit avoiding witness of length `34`) and the full finite coverage grid check (`max_val = 999,984`) replay from scratch in exact integer arithmetic in under `2` seconds.
   - **Conditional Higher-Order Extension (`CONDITIONAL` on 10 externally `COMPUTED` window minima):** At window length $m = 41$ with $K = 10$ bins and non-uniform step weights (`data/cert_m41_k10.json`, SHA-256 `f904a0eb37d9d04ca29228c1a899fe70ea60cdec8797997277cd1757dbdae2a9`), subject to the explicit hypothesis `WindowMin` that the ten weighted $41$-window minima equal $t = [338, 190, 276, 343, 281, 308, 269, 343, 284, 201]$ (computed externally by two independent searches totaling roughly $8.7 \times 10^8$ branch-and-bound nodes and NOT re-searched inside this archive's fast verifier or Lean), live exact grid verification yields the closed-bin bound **`0.000468160`** (`1016692855689445753219210937159050827666892426568058882679 / 2171675659611198651032413343414518794193540332466014731005600`) and the sharp half-open bin bound **`0.000471206`** (`140296379650638688888970611546638597018435363503239 / 297738416922746097608877443514438170686820184969288000`, `> 20.20×` the classical $1/35^3$ bound).
   - **Degree-$\le 3$ Pointwise Minorant Obstacle (Proposition A, `PROVED`):** Every degree-$\le 3$ Walsh polynomial $g$ on $\{-1,+1\}^4$ satisfying $g(y) \le M \cdot \mathbf{1}_{\mathrm{mono}}(y)$ pointwise has constant term $g_0 \le 0$, explaining why the quadratic Parrilo–Robertson–Saracino SDP does not transfer directly to $k = 4$.
   - **Cyclic-Lift Constructions (`PROVED`/`COMPUTED`):** Explicit period-33 (`31/2178 < 0.0142333`, below Butler–Costello–Graham `0.0172202` yet strictly above Lu and Peng's `1/72`) and period-11 (`1/66` vs. random same-proportion density `1921/87846`, demonstrating that 1-point color proportions do not determine $\delta_4$) constructions are verified in both Lean and Python.

2. **Part B (`k = 3`, Distinct from `k = 4`: Parrilo–Robertson–Saracino `Aut(A) = Z_2` Centrosymmetric Compression):**
   - For every even $L = 2m$, reversal $i \mapsto 2m - 1 - i$ preserves the Parrilo–Robertson–Saracino matrix $A_L = B_L + B_L^T$ (`PROVED` for all $m$), whereas cyclic shift fails (`248` changed entries at $L = 64$, `504` at $L = 128$); exact color refinement proves $|\operatorname{Aut}(A_L)| = 2$ at $L = 64, 128$ (`COMPUTED`). Reversal-invariant SDP witnesses split without loss into two $m \times m$ blocks $M_\pm = P \pm QJ$ (`PROVED`). On the published $L = 128$ diagonal (`data/prs_l128_z2_blocks.json`, SHA-256 `8e9f46170c8ded63b2bccf2bd0e178b1d89f52151c45f31dec9d939106df434f`), exact rational Gram reconstruction (`0/8192` mismatches, `128/128` strictly positive rational weights) and live fraction-free Bareiss elimination (`64 + 64` strictly positive pivots, `87,360` exact zero-remainder divisions) certify the published bound $\delta_3 \ge 1675/32768$ (`PROVED`/`COMPUTED`).

All finite computations replay offline in pure Python 3 standard library (`scripts/verify_bundle.py`, zero third-party packages, zero Python AST `assert` statements, zero writes inside the unpacked folder, `9/9` isolated `python -O -I` planted negative controls rejected). A standalone zero-Mathlib Lean `4.34.1` core (`lean/Erdos1186Certified.lean` + `lean/CheckReplay.lean`) compiles with `-DwarningAsError=true` (`0` errors, `0` warnings) and passes `trustLevel = 0` kernel replay (`469` local constants, `12/12` target theorem types and `107/107` transitive local helpers pinned by canonical `Expr` SHA-256 digests, `0 Classical.choice`, `6/6` standalone planted Lean controls refuted by kernel `decide`).

**Explicit Scope Boundary (`OPEN`):** Determining the sharp asymptotic value of $\delta_4$, resolving $k \ge 5$, removing the `WindowMin` hypothesis on `cert41` via an offline kernelized search, kernelizing `W(2,4) = 35`, `cert35.gridOK`, and the $L = 128$ matrix rows inside Lean `4.34.1`, and obtaining external specialist peer review all remain strictly **`OPEN`**.

---

## 1. Problem Statement, Claim Taxonomy, Integrity Anchor, and Formal-to-Informal Bridge

### 1.1 Erdős Problem `#1186` and Historical Context (`CITED`)

For integers $k \ge 3$ and $n \ge 1$, let $c : \{1, \dots, n\} \to \{0, 1\}$ be a $2$-coloring, and let `monoCount k n c` denote the number of pairs $(a, d) \in \{1, \dots, n\}^2$ with $a + (k - 1)d \le n$ such that $c(a + i d) = c(a)$ for all $0 \le i < k$. Following the pinned upstream formalization in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1186.lean`, PR `#7467`, merge commit `4beab72acb45f5a27897f164f5c6b226fbe86e8d`, pinned commit `c83a94d785d0fb3b9b9a2a94e8ffff8cce76a346`, author `veljjanoski` [11]), define

$$\operatorname{minMonoCount}_k(n) = \min_{c : \{1,\dots,n\} \to \{0,1\}} \operatorname{monoCount}_k(n, c), \qquad \delta_k = \liminf_{n \to \infty} \frac{\operatorname{minMonoCount}_k(n)}{n^2}.$$

Note on literature normalization (`v1.0.1` erratum correction): Butler, Costello, and Graham (2010) [6] measure monochromatic $4$-APs **per $n^2$** directly: in Fact 1, $\{1, \dots, n\}$ contains $\sim n^2/(2(W - 1))$ arithmetic progressions of length $W = W(2, k)$, each containing a monochromatic $k$-AP while each monochromatic $k$-AP lies in at most $\binom{W}{2}$ of them, giving at least $n^2/W(2, k)^3$ monochromatic $k$-APs ($\delta_4 \ge 1/35^3 = 1/42{,}875$ directly per $n^2$); their $36$-block construction yields $< 0.0172202\, n^2$ monochromatic $4$-APs directly per $n^2$ (no factor of `6`, and no `0.1033214`). By contrast, Lu and Peng (2012, `arXiv:1107.2888`, eq. 1) [8] normalize $m_k(G) := \min_c m_k(G, c)/\mathrm{AP}_k(G)$ as a **fraction of all $k$-APs** (since $\mathrm{AP}_4([n]) \sim n^2/6$, one has $\delta_4 = m_4/6$): in that notation they write the van der Waerden double count as $m_4([n]) \ge 6/W(2,4)^3 + o(1)$ (citing BCG) and cite BCG's construction as having `17.35%` fewer monochromatic $4$-APs than random, while constructing a cyclic $2$-coloring with `33.33%` fewer monochromatic $4$-APs than the random `1/8` fraction, i.e., $m_4([n]) \le 1/12$, which converts per $n^2$ to $\delta_4 = m_4/6 \le 1/72$. (Version `1.0.0` mistakenly applied Lu and Peng's `/6` conversion to BCG's already per-$n^2$ figures, producing the nonexistent `c_4 <= 0.1033214` and attributing `6/W(2,4)^3` to BCG; our bound $\delta_4 \ge 1{,}230{,}461/9{,}531{,}180{,}832$ was already computed and proved in the exact per-$n^2$ normalization matching `erdosproblems.com/1186` [10], `formal-conjectures` [11], and BCG [6].)

Elementary double-count benchmark (`PROVED` [elementary]; exact ratios `COMPUTED`): While BCG Fact 1's crude bound gives $1/W(2,4)^3 = 1/42{,}875 \approx 2.33236 \times 10^{-5}$, counting directly with $W(2,4) = 35$ yields $\sim n^2/(2 \cdot 34) = n^2/68$ length-$35$ APs in $\{1, \dots, n\}$, each containing at least one monochromatic $4$-AP, while every $4$-AP lies in at most $\sum_{j=1}^{11}(35 - 3j) = 187$ length-$35$ APs. This tighter elementary double count proves $\delta_4 \ge 1/(68 \cdot 187) = 1/12{,}716 \approx 7.8641 \times 10^{-5}$, so our certified $1{,}230{,}461/9{,}531{,}180{,}832$ improves on BCG Fact 1 by $5.535\times$ and on the sharper elementary double count $1/12{,}716$ by $\approx 1.642\times$ ($230{,}096{,}207 / 140{,}164{,}424 \approx 1.6416$).

We stand on the shoulders of giants. Every prior theorem, construction, and formalization below belongs strictly to its cited authors.

| Source | Constant or Structural Result | Status / Scope |
|---|---|---|
| van der Waerden (1927) [1] | Existence of $W(2, k) < \infty$, implying $\delta_k > 0$ for all $k \ge 3$ | `CITED` (refereed) |
| Chvátal (1970) [2] | Exact van der Waerden number $W(2, 4) = 35$ (OEIS `A005346`), yielding BCG Fact 1 crude $1/W(2,4)^3 = 1/42{,}875$ and elementary double count $1/12{,}716$ | `CITED` (refereed) |
| Gatermann & Parrilo (2004) [3] | Symmetry-group block diagonalization of semidefinite programs and sums of squares | `CITED` (refereed) |
| Parrilo, Robertson & Saracino (2006, 2008) [4] | For $k = 3$: $\delta_3 \le 117/2192$ and SDP lower-bound hierarchy (including $L = 128$ witness giving $\delta_3 \ge 1675/32768$) | `CITED` (refereed) |
| Cameron, Cilleruelo & Serra (2007) [5] | Exact monochromatic $3$-AP count in $\mathbb{Z}_n$ determined solely by color-class cardinalities (special to $k = 3$) | `CITED` (refereed) |
| Butler, Costello & Graham (2010) [6] | For $k = 4$ (directly per $n^2$): $36$-block construction giving $< 0.0172202\, n^2$ monochromatic $4$-APs ($\delta_4 < 0.0172202$), and Fact 1 double-counting lower bound $\delta_4 \ge 1/W(2,4)^3 = 1/42{,}875$ | `CITED` (refereed) |
| Wolf (2010) [7] | Finite-field / cyclic $\mathbb{Z}_p$ ($\mathbb{F}_p$) analogue $\tilde{\delta}_4$ (`cf.`, distinct from integer $\{1,\dots,n\}$ $\delta_4$; upper bound below random $1/8$ via quadratic/cyclic patterns) | `CITED` (refereed, $\mathbb{F}_p$ analogue) |
| Lu & Peng (2012) [8] | For $k = 4$: normalizes $m_4$ as fraction of all $4$-APs ($\delta_4 = m_4/6$ on $\{1,\dots,n\}$), writing $m_4([n]) \ge 6/W(2,4)^3 + o(1)$ and constructing $m_4([n]) \le 1/12$ (`33.33%` below random `1/8`), i.e., integer $\delta_4 \le 1/72 \approx 0.0138889$ per $n^2$ (plus $\mathbb{Z}_n / \mathbb{F}_p$ bounds, `cf.` `erdosproblems.com/1186`) | `CITED` (refereed) |
| Yang & Mao (2026) [9] | Resolution of the Butler–Costello–Graham constellation conjecture (`arXiv:2604.02115`) | `CITED` (arXiv preprint) |
| Graham (1999) / Bloom (`erdosproblems.com/1186`) [10] | Problem `#1186` statement and open status for $k \ge 4$ (page currently lists $\mathbb{F}_p$-analogue $\tilde{\delta}_4$ bounds by Wolf and Lu–Peng; no integer $k = 4$ bounds are tabulated there) | `CITED` / `OPEN` |
| `veljjanoski` (`formal-conjectures`, 2026) [11] | Upstream Lean statement `FormalConjectures/ErdosProblems/1186.lean` (PR `#7467`) | `CITED` |
| Toledo (2026) [12]; Snively (2026) [13] | Unrefereed $k = 3$ proof and Lean formalization claiming $\delta_3 = 117/2192$ (commit `7349c51d21a9942c5bc57f948704ae652cecf003`) | `CITED` (unrefereed, $k = 3$ only) |
| **Present deposit (`gcy-p70-erdos1186-delta4-v1`, `v1.0.1`)** | **Unconditional $\delta_4 \ge 1{,}230{,}461/9{,}531{,}180{,}832$ (`0.000129098`, `PROVED`)**; conditional $m = 41$ extension (`0.000468160` closed / `0.000471206` sharp, `CONDITIONAL` on `WindowMin`); Prop A degree-$\le 3$ obstacle (`PROVED`); cyclic `31/2178` & `1/66` (`PROVED`/`COMPUTED`); $k = 3$ `Aut(A) = Z_2` compression & $L = 128$ PRS re-verification (`PROVED`/`COMPUTED`) | **`PROVED` / `CONDITIONAL` / `COMPUTED`** (outside review `OPEN`) |

### 1.2 Claim Taxonomy and Cryptographic Integrity Anchor

Every substantive claim in this deposit carries an explicit evidence label:

- **`PROVED`:** Established by a complete mathematical argument (written proof plus live exact integer/rational replay, or kernel-checked zero-Mathlib Lean `4.34.1` theorem) with zero unverified hypotheses.
- **`COMPUTED`:** Verified by exact arbitrary-precision integer and `fractions.Fraction` arithmetic in pure Python 3 standard library (`scripts/verify_bundle.py`).
- **`CONDITIONAL`:** Holds subject to an explicitly stated external hypothesis (`cert41Data.WindowMin` for the ten $m = 41$ window minima).
- **`CITED`:** Prior theorem, construction, or numerical bound attributed to its published or public source.
- **`OPEN`:** Explicitly outside the scope of this deposit or not yet independently completed.

**Root Cryptographic Integrity Anchor:** The published SHA-256 digest of the release zip archive (`gcy-p70-erdos1186-delta4-v101.zip`, or `gcy-p70-erdos1186-delta4-v101-rc2.zip`, which share identical bytes) is the **root cryptographic integrity anchor** for this bundle. Because modifying an extracted directory locally could simultaneously alter `SHA256SUMS.txt` and `scripts/verify_bundle.py`, any independent verifier should confirm the zip archive's SHA-256 against the published Zenodo record before unpacking. Inside the unpacked folder, `scripts/verify_bundle.py` enforces exact file/directory inventory (`11` files, `3` dirs), `SHA256SUMS.txt` parity (`10/10` sealed payload files), pinned SHA-256 digests for all three JSON data artifacts, manuscript/README/Bridge/Lean-header parity, and canonical Lean `Expr` target and helper hashes.

### 1.3 Formal-to-Informal Bridge & Non-Goals Table

This deposit separates strictly what is kernel-checked inside standalone zero-Mathlib Lean `4.34.1` (`lean/Erdos1186Certified.lean`), what is computed in exact arbitrary-precision Python stdlib (`scripts/verify_bundle.py`), what rests on the written limit proof in Section 2.4, what is `CONDITIONAL` on external computation (`cert41Data.WindowMin`), and what remains strictly **`OPEN`**.

The Lean core compiles cleanly with `-DwarningAsError=true` (`0` errors, `0` warnings) and passes `lean/CheckReplay.lean` at `trustLevel = 0`: `469` local constants, `12/12` target theorem types and `107/107` transitive local helper definitions pinned by canonical `(levelParams, Expr)` SHA-256 digests independently re-hashed in Python, `0 Classical.choice` (`2` targets strictly axiom-free `[]`, `1` target `[propext]`, `9` targets `[propext, Quot.sound]`), `0 sorry`, `0 admit`, `0 native_decide`, and `6/6` standalone planted Lean negative controls in `lean/Erdos1186Certified_planted_fail.lean` individually refuted by kernel `decide`.

| Lean Declaration (`Erdos1186Certified.*`) | Kernel Axioms | Mathematical Content Checked in Lean `4.34.1` (`PROVED`) | Bridge to Full Theorem / Remaining Non-Lean Scope |
|---|---|---|---|
| `lemmaB_window_injection_and_landing` | `[propext, Quot.sound]` | For all $m \ge 4, K \ge 1, n, k < K, s > 0, i + 3s \le m - 1$: the map $(a, d) \mapsto (a + id, sd)$ lands monochromatic window 4-APs inside `isMono4APBool` $\land$ `InPoly` and is injective | Core combinatorial charging map of Lemma B; no gap |
| `lemmaB_finite_counting_ineq` | `[propext, Quot.sound]` | From `WindowMin` and `CovBound`, proves $\bigl(\sum_{k<K} R_k t_k N_k\bigr) \cdot A \le B \cdot \operatorname{monoCount}_4(n, c)$ for all $n \ge 1$ and all $2$-colorings $c$ | Complete exact finite-$n$ Lemma B charging inequality with zero error term; `WindowMin` and `CovBound` supplied separately |
| `window_count_closed_form_and_error_bound` | `[propext, Quot.sound]` | Exact discrete window count $N_k = \sum_{d=L+1}^U (n - (m-1)d)$ and cleared-denominator lower bound $2 K Q^2 N_k \ge K n^2 Z_{\mathrm{num},k} - Q^2((2K+1)n + K(m-1))$ | Exact discrete-to-continuous window estimate for all $n, k$; no gap |
| `finite_n_density_lower_bound` | `[propext, Quot.sound]` | Combines `lemmaB_finite_counting_ineq` and `window_count_closed_form_and_error_bound` into $A(K n^2 V_{\mathrm{num}} - T_{\mathrm{sum}} E_n) \le 2 K Q^2 B \cdot \operatorname{monoCount}_4(n, c)$ for all $n \ge 1, c$ | Dividing by $2 K Q^2 B n^2$ and passing to $\liminf_{n \to \infty}$ (since $G/n \to 0$) is proved explicitly in Section 2.4 |
| `covBound_of_grid` | `[propext, Quot.sound]` | For every `LemmaBData` with $K > 0, m \ge 4$: the finite boolean grid check `D.gridOK = true` implies `D.CovBound` for all $b, e, n$ ($e, n > 0$) | Exact discrete reduction of the continuous coverage bound; evaluating `cert35Data.gridOK` and `cert41*.gridOK` runs in exact Python stdlib (Stages 1–2) |
| `vdw_search_sound_and_len34_witness` | `[propext, Quot.sound]` | Soundness of `vdwSearch`, exact color-swap invariance $\operatorname{monoCount}_4(n, \neg c) = \operatorname{monoCount}_4(n, c)$, and kernel verification of length-34 avoiding witness `vdwWitness34` ($W(2,4) > 34$) | Proves `vdwSearch` soundness; executing the `20,351`-node exhaustive $W(2,4) = 35$ search runs in exact Python stdlib in `~0.07s` (Stage 1) |
| `exact_rational_delta4_bounds_and_order` | `[]` | Exact rational `lemmaBValueMatches` for `cert35`, `cert41Closed`, `cert41Sharp`; strict chain $1/42875 < \text{cert35} < \text{cert41Closed} < \text{cert41Sharp} < 1/72 < 31/2178 < 1/66 < 1/48$; strict outward-rounding brackets; violation of `cert41Planted` at `(500,1,1000)` | Axiom-free exact arithmetic certification of all $k = 4$ rational bounds and planted counterexample; no gap |
| `degree_le3_minorant_obstacle` | `[propext, Quot.sound]` | Exact 4-AP Walsh identity on all 16 points of $\{\pm 1\}^4$, zero monochromatic weight on all 8 odd-parity points, and $g_0 \le 0$ for every degree-$\le 3$ pointwise minorant $g \le M \mathbf{1}_{\mathrm{mono}}$ | Complete proof of Proposition A; no gap |
| `cyclic_coloring_33_and_11_exact_densities` | `[]` | Exact modular 4-AP sums (`93` for period-33 giving `31/2178 < 0.0142333`, strictly above `1/72`; `11` for period-11 giving `1/66 < 1921/87846`) | Axiom-free verification of modular densities; asymptotic finite-$n$ limit (and `n=3300` count `153,351`) verified in Section 3.4 & Python Stage 2 |
| `prs_reversal_invariance_all_even` | `[propext, Quot.sound]` | For every even $L = 2m$, reversal $i \mapsto 2m - 1 - i$ preserves $B_{2m}$ and $A_{2m}$ entrywise; cyclic shift fails on $A_{128}$ at $(0, 1) \mapsto (1, 2)$ | Proves $\mathbb{Z}_2 \subseteq \operatorname{Aut}(A_{2m})$ for all even sizes; full $|\operatorname{Aut}(A_L)| = 2$ color-refinement check runs in Python Stage 3 for $L = 64, 128$ |
| `centrosymmetric_block_psd_and_convex_avg` | `[propext, Quot.sound]` | Exact identity $2 v^T M v = v_+^T M_+ v_+ + v_-^T M_- v_-$ for centrosymmetric $M$, block-PSD soundness (`psd_of_blocks`), convex-averaging invariance ($M + M^{\mathrm{rev}}$), and Gram PSD soundness (`v^T (F \operatorname{diag}(w) F^T) v \ge 0$) | Complete algebraic foundation of $\mathbb{Z}_2$ SDP compression; concrete $L = 128$ Gram/Bareiss verification runs in Python Stage 3 |
| `prs_l128_palindrome_and_bound_cert` | `[propext]` | Exact kernel check of the published $L = 128$ diagonal (`length = 128`, exact palindrome, strictly positive, $\sum u = 5456$, $\sum d = 1364$, exact PRS bound `1675/32768`) plus `2 × 2` counterexample `diag(1, -5)` | Certifies $L = 128$ diagonal arithmetic and necessity of centrosymmetry; full `64 × 64` block Gram + Bareiss check runs in Python Stage 3 |

**Archival Mathlib Companion Notes (Not Compiled Locally):** Prior internal Mathlib-based Lean modules (which are NOT bundled or compiled inside this zero-Mathlib archive) verified `cert35` against `FormalConjectures/ErdosProblems/1186.lean` under Lean `v4.27.0` + Mathlib (archival SHA-256 references: `LemmaB.lean` `510da8e9e8fc58e52459a16f715c676a251500399eb4c49fc8a556a45b682fd8`, `Grid.lean` `8d2cd3f113c16c78d11eb427e78b7b0e83a9604d86274957e5082e4be36d6e8f`, `Vdw35.lean` `389e7199220d978a6cb581c047251bd6f8f45a553430c025d8830d6221849956`, `Final.lean` `16e13519822d04416fb60274903373b0862e39a2b25c84d2a1b4351aa5813485`) and verified the $L = 128$ `SGCentro`/`SGBridge` blocks under Lean `v4.34.1` + Mathlib (`SGCentro.lean` `2aefa8a6c0b6819f6a00e1cf1ef1d0a8a3e4d032d8d9101a084965732229d2c5`, `SGBridge.lean` `7f59ec2d3507f4f1be7b46a33575b4d38cf4e41986891ef1168df758f8c4d94b`). This self-contained deposit makes **zero** claim that those Mathlib files are compiled locally; every Lean guarantee claimed by this archive comes strictly from the standalone zero-Mathlib `lean/Erdos1186Certified.lean` compiled and replayed live by `scripts/verify_bundle.py`.

**Explicit Non-Goals (Strictly `OPEN`):**
1. **Sharp asymptotic value of $\delta_4$ (`OPEN`):** The unconditional lower bound `0.000129098` (and conditional `0.000471206`) remains well below Lu and Peng's `1/72 ≈ 0.0138889`; the 1-D window-transfer LP formulation ceiling at $K = 10$ declines from `~2.15e-3` ($m = 38$) to `~2.07e-3` ($m = 41$) to `~1.44e-3` ($m = 80$), so 1-D window transfer alone cannot close the gap to `1/72`.
2. **Higher progression lengths $k \ge 5$ (`OPEN`):** This deposit covers $k = 4$ (Part A) and the $k = 3$ PRS symmetry mechanism (Part B) only.
3. **Removing the `WindowMin` hypothesis on `cert41` (`OPEN`):** The ten $m = 41$ window minima $t[0..9]$ were computed externally (`~8.7e8` branch-and-bound nodes plus Numba bitmask re-check) and are NOT re-searched inside this archive; `cert41` bounds are strictly `CONDITIONAL`.
4. **Full Lean kernelization of finite enumerations (`OPEN`):** Exhaustive $W(2,4) = 35$ (`20,351` nodes), `cert35`/`cert41` coverage grids, and the `64 × 64` $L = 128$ block factorizations are verified live in exact arbitrary-precision Python stdlib (`scripts/verify_bundle.py`), not inside Lean kernel `decide`.
5. **External specialist refereeing (`OPEN`):** Independent outside peer review has not yet been conducted.

---

## 2. Lemma B: Window-Transfer Lower Bound and Finite-Grid Reduction (`PROVED`)

**Theorem 1 (Unconditional $k = 4$ Lower Bound, `PROVED`, computer-assisted).** *In the `formal-conjectures` normalization for Erdős Problem `#1186` ($k = 4$),*

$$\delta_4 = \liminf_{n \to \infty} \frac{\operatorname{minMonoCount}_4(n)}{n^2} \ge \frac{1{,}230{,}461}{9{,}531{,}180{,}832} > 0.000129098.$$

### 2.1 Window Parameters, Charging Inequality, and Injection

Fix integers $m \ge 4$ and $K \ge 1$, set $S = \lfloor (m - 1)/3 \rfloor$ and $Q = K(m - 1)$, and partition step sizes $d$ into $K$ half-open bins using endpoints $e_k = k/Q$ ($0 \le k \le K$) so that bin $k$ contains all $d \in \mathbb{N}$ satisfying $\lfloor k n / Q \rfloor < d \le \lfloor (k + 1) n / Q \rfloor$. Let $W_k(s) \in \mathbb{N}$ ($1 \le s \le S$), $R_k \in \mathbb{N}$, $t_k \in \mathbb{N}$, and $A, B \in \mathbb{N}_{>0}$ be integer certificate parameters (`LemmaBData`).

For each bin $k < K$, a *window* in $\{1, \dots, n\}$ is a pair $(a, d)$ with $\lfloor k n / Q \rfloor < d \le \lfloor (k + 1) n / Q \rfloor$, $a \ge 1$, and $a + (m - 1)d \le n$. Every window induces a $2$-coloring $x(j) = c(a + j d)$ of $\{0, \dots, m - 1\}$. Suppose the **window-minimum hypothesis `(T)`** (`WindowMin`) holds: for every bin $k < K$ and every $2$-coloring $x$ of $\{0, \dots, m - 1\}$,

$$\sum_{s = 1}^{S} W_k(s) \cdot \operatorname{stepMono}_m(s, x) \ge t_k,$$

where $\operatorname{stepMono}_m(s, x)$ counts indices $0 \le i < m - 3s$ with $x(i) = x(i + s) = x(i + 2s) = x(i + 3s)$.

For fixed $(k, s, i)$ with $0 \le i < m - 3s$, the map $(a, d) \mapsto (b, e) = (a + i d,\, s d)$ sends every window $(a, d)$ whose $(s, i)$-subprogression is monochromatic into a monochromatic 4-AP $(b, e)$ of $\{1, \dots, n\}$ lying inside the homogeneous half-open polygon `InPoly(b, e, n, k, s, i)`:

$$s k n < e Q \le s(k + 1)n, \qquad i e \le s b, \qquad s b + (m - 1 - i) e \le s n,$$

and is injective because $s > 0$ determines $d = e/s$ and hence $a = b - i d$ uniquely (Lean theorem `lemmaB_window_injection_and_landing`).

Define the integer-scaled coverage at any $(b, e, n)$ by

$$\operatorname{cov}(b, e, n) = \sum_{k = 0}^{K - 1} \sum_{s = 1}^{S} \sum_{i = 0}^{m - 3s - 1} R_k W_k(s) \cdot \mathbf{1}_{\operatorname{InPoly}(b, e, n, k, s, i)}.$$

Suppose the **coverage bound `(C)`** (`CovBound`) holds: $\operatorname{cov}(b, e, n) \cdot A \le B$ for all $b \ge 0$ and $e, n > 0$. Summing `(T)` over all $N_k = \operatorname{winCount}(D, n, k)$ windows in bin $k$, weighting by $R_k$, reversing summation order, and applying injectivity and `(C)` produces the exact zero-error finite-$n$ charging inequality (Lean theorem `lemmaB_finite_counting_ineq`):

$$\left(\sum_{k = 0}^{K - 1} R_k t_k N_k\right) \cdot A \le B \cdot \operatorname{monoCount}_4(n, c) \qquad \forall n \ge 1,\; \forall c : \{1, \dots, n\} \to \{0, 1\}.$$

### 2.2 Exact Discrete Window Count and Cleared-Denominator Error Bound

Let $L_k = \lfloor k n / Q \rfloor$ and $U_k = \lfloor (k + 1) n / Q \rfloor$. Since $(m - 1) d \le n$ whenever $d \le U_k \le n/(m - 1)$, each $d \in (L_k, U_k]$ admits exactly $n - (m - 1)d$ starting positions $a \ge 1$, giving $N_k = \sum_{d = L_k + 1}^{U_k} (n - (m - 1)d)$ and

$$2 N_k = 2(U_k - L_k)n - (m - 1)\bigl(U_k(U_k + 1) - L_k(L_k + 1)\bigr).$$

Write $x = (k + 1)n$, $y = k n$, $a = x - U_k Q \in [0, Q]$, and $b = y - L_k Q \in [0, Q]$. An exact algebraic identity (`count_alg_cleared`) compares $Q^2 \cdot 2 N_k$ with the continuous integral $n^2 Z_{\mathrm{num},k}$, where $Z_{\mathrm{num},k} = 2Q - (m - 1)(2k + 1)$ (so the continuous bin area is $Z_k = Z_{\mathrm{num},k} / (2 Q^2)$):

$$2 K Q^2 N_k \ge K n^2 Z_{\mathrm{num},k} - Q^2\bigl((2K + 1)n + K(m - 1)\bigr)$$

for every $n \ge 1$ and $0 \le k < K$ (Lean theorem `window_count_closed_form_and_error_bound`).

### 2.3 Combined Finite-$n$ Inequality and Asymptotic $\liminf$ Step

Set $V_{\mathrm{num}} = \sum_{k=0}^{K-1} R_k t_k Z_{\mathrm{num},k}$ (so $V = V_{\mathrm{num}} / (2 Q^2)$) and $T_{\mathrm{sum}} = \sum_{k=0}^{K-1} R_k t_k$. Multiplying the bin estimate by $R_k t_k \ge 0$, summing over $k < K$, and combining with `lemmaB_finite_counting_ineq` yields, for EVERY $n \ge 1$ and EVERY $2$-coloring $c$ (Lean theorem `finite_n_density_lower_bound`):

$$A\Bigl(K n^2 V_{\mathrm{num}} - T_{\mathrm{sum}} Q^2\bigl((2K + 1)n + K(m - 1)\bigr)\Bigr) \le 2 K Q^2 B \cdot \operatorname{monoCount}_4(n, c).$$

Dividing both sides by the strictly positive quantity $2 K Q^2 B n^2$ (since $K, Q, B, n > 0$) gives, for every $n \ge 1$ and every $2$-coloring $c$,

$$\frac{\operatorname{monoCount}_4(n, c)}{n^2} \ge \frac{A V_{\mathrm{num}}}{2 Q^2 B} - \frac{G}{n}, \qquad G = \frac{A T_{\mathrm{sum}} ((2K + 1) + K(m - 1))}{2 K B} \ge 0.$$

Taking the minimum over all $2$-colorings $c$ of $\{1, \dots, n\}$ preserves the lower bound: $\operatorname{minMonoCount}_4(n)/n^2 \ge B_0 - G/n$, where $B_0 = A V_{\mathrm{num}} / (2 Q^2 B)$. For any $\varepsilon > 0$, choosing $N_0 = \lceil G/\varepsilon \rceil + 1$ guarantees $\operatorname{minMonoCount}_4(n)/n^2 \ge B_0 - \varepsilon$ for all $n \ge N_0$; therefore $\liminf_{n \to \infty} \operatorname{minMonoCount}_4(n)/n^2 \ge B_0$.

### 2.4 Finite-Grid Reduction of the Coverage Condition (`covBound_of_grid`)

To reduce `CovBound` over all $(b, e, n) \in \mathbb{N} \times \mathbb{N}_{>0}^2$ to a finite integer table, observe that for fixed $(b, e, n)$:
1. Let $(s_0, k_0)$ maximize $H = (s_0 + 1) k_0$ subject to $0 \le s_0 < S$, $0 \le k_0 \le K$, and $H n \le e Q$. Define the boolean flag $\mathrm{left} = (e Q = H n)$. Because every active polygon $(k, s, i)$ satisfies $s k n < e Q \le s(k + 1)n$, the unique active bin index for step $s$ is forced to be $k = \operatorname{binAt}(\mathrm{left}, s, H)$, equal to $\lfloor (H - 1)/s \rfloor$ if $\mathrm{left} = \mathrm{true}$ and $\lfloor H/s \rfloor$ if $\mathrm{left} = \mathrm{false}$.
2. Let $(\sigma', j)$ maximize the rational slope $j/(\sigma' + 1)$ subject to $0 \le \sigma' < S$, $0 \le j < m - 3(\sigma' + 1)$, and $j e \le (\sigma' + 1)b$. Every active index $i$ for step $s$ satisfies $i \le \min(\lfloor s j / \sigma \rfloor, m - 1 - 3s)$ and (when $H > 0$) $(m - 1 - i) H \sigma + s j H \le Q s \sigma$, bounding the number of active $i$'s by `D.bnd s σ j H`.

Therefore `D.cov b e n ≤ D.val left σ j H`, and checking `D.val left σ j H * A ≤ B` over the finite set of tuples `(s0, k0, σ', j, left)` (`D.gridOK = true`) implies `D.CovBound` for ALL $(b, e, n)$ with $e, n > 0$ (Lean theorem `covBound_of_grid`).

---

## 3. Part A Results: Unconditional `cert35`, Conditional `cert41`, Proposition A, and Cyclic Bounds

### 3.1 Unconditional Certificate `cert35` (`m = 35, K = 29`) (`PROVED` & `COMPUTED`)

Setting $m = 35$, $K = 29$, $S = 11$, $Q = 986$, $W_k(s) = 1$, $t_k = 1$, $A = 1$, $B = 999{,}984$, and the 29 nonnegative integer bin weights `R[0..28]` in `data/cert_vdw35_k29.json` (SHA-256 `c7b79ffab676a7cd48449a5b7bee49c3d4f419b2ed4eb0202d668f12735efa0d`):

- **Window-minimum hypothesis `(T)` (`PROVED` / `COMPUTED`):** Since $W_k(s) = 1$ and $t_k = 1$, `(T)` is precisely Chvátal's theorem $W(2, 4) \le 35$ (every $2$-coloring of $\{0, \dots, 34\}$ contains a monochromatic 4-AP). Lean theorem `vdw_search_sound_and_len34_witness` proves the soundness of `vdwSearch` and verifies the explicit length-34 avoiding witness `0010001110100100011101001000111011` ($W(2,4) > 34$); Stage 1 of `scripts/verify_bundle.py` executes the full exhaustive search over all $2$-colorings of length $35$ with zero symmetry assumptions (`20,351` recursive nodes, `0` avoiding colorings, runtime `< 0.1s`).
- **Coverage bound `(C)` (`COMPUTED` + Lean `covBound_of_grid`):** Stage 1 of `scripts/verify_bundle.py` evaluates `cert35Data.gridOK` exhaustively over all `(s0, k0, σ', j, left)` grid states in exact integer arithmetic, attaining exact maximum `999,984 = B`.
- **Exact rational value (`PROVED`, Lean `axioms = []`):** `exact_rational_delta4_bounds_and_order` verifies

$$\frac{A V_{\mathrm{num}}}{2 Q^2 B} = \frac{1{,}230{,}461}{9{,}531{,}180{,}832} \approx 0.0001290984844 > 0.000129098 > 5.535 \times \frac{1}{42{,}875}.$$

Compared against BCG Fact 1's crude bound $1/W(2,4)^3 = 1/42{,}875 \approx 2.33236 \times 10^{-5}$, this represents a $5.535\times$ improvement (`COMPUTED`); compared against the sharper elementary double count using $W(2,4) = 35$ directly ($1/(68 \cdot 187) = 1/12{,}716 \approx 7.8641 \times 10^{-5}$, `PROVED` [elementary]), it represents a $\approx 1.642\times$ improvement (`COMPUTED`, $230{,}096{,}207 / 140{,}164{,}424 \approx 1.6416$).

In addition, Stage 1 of `scripts/verify_bundle.py` independently verifies the live finite-$n$ charging chain $\mathrm{LOW} \le \mathrm{MID} \le \mathrm{HIGH} = B \cdot \operatorname{monoCount}_4(n, c)$ on six concrete test colorings at $n = 1500$.

### 3.2 Conditional Extension `cert41` (`m = 41, K = 10`) (`CONDITIONAL` & `COMPUTED`)

At $m = 41$, $K = 10$, $S = 13$, $Q = 400$, `data/cert_m41_k10.json` (SHA-256 `f904a0eb37d9d04ca29228c1a899fe70ea60cdec8797997277cd1757dbdae2a9`) supplies a $10 \times 13$ matrix of nonnegative integer step weights $W_k(s)$, ten rational bin weights $\rho_k$ cleared over common denominator `cert_den = 45202131107729249813240970569679301864286064408686760` to integers $R_k$, and ten claimed window minima:

$$t = [338,\; 190,\; 276,\; 343,\; 281,\; 308,\; 269,\; 343,\; 284,\; 201].$$

**Explicit Conditional Scope (`CONDITIONAL`):** Those ten $m = 41$ window minima were computed externally by two independent exact solvers (branch-and-bound Checker A traversing roughly $8.7 \times 10^8$ nodes and a right-to-left bitmask Checker B, plus independent MILP corroboration `190` on bin `1`) and are **NOT** re-searched inside `scripts/verify_bundle.py` or Lean. All `cert41` bounds below therefore hold strictly **`CONDITIONAL`** on `cert41ClosedData.WindowMin`.

Subject to `WindowMin`, Stage 2 of `scripts/verify_bundle.py` verifies live in exact integer arithmetic both coverage grids:
1. **Closed-bin padded coverage constant** $K_{\mathrm{cov}}^{\mathrm{closed}} = 136{,}924{,}421 / 137{,}688{,}259 \approx 0.99445241$ (strictly above the exact closed vertex/band maximum $223{,}662{,}645{,}409 / 224{,}910{,}580{,}746 \approx 0.99445142$), yielding
   $$\delta_4 \ge \frac{1016692855689445753219210937159050827666892426568058882679}{2171675659611198651032413343414518794193540332466014731005600} > 0.000468160 \quad (\text{CONDITIONAL}).$$
2. **Sharp half-open coverage constant** $K_{\mathrm{cov}}^{\circ} = 780{,}990 / 790{,}457 \approx 0.98802338$ (exact maximum achieved on the half-open `gridOK` check), yielding
   $$\delta_4 \ge \frac{140296379650638688888970611546638597018435363503239}{297738416922746097608877443514438170686820184969288000} > 0.000471206 \quad (\text{CONDITIONAL}, > 20.20 \times \tfrac{1}{42875},\; \approx 5.99 \times \tfrac{1}{12716}).$$
3. **Planted coverage counterexample (`PROVED`, Lean `axioms = []`):** Reducing the coverage threshold slightly to `planted_A = 5`, `planted_B = 223080508879367513633451424553192799387100023588239034` (`Kcov ≈ 0.987035`) fails concretely at `(b, e, n) = (500, 1, 1000)`, confirmed in both Lean (`exact_rational_delta4_bounds_and_order` and `pc2_planted_coverage_at_500_1_1000`) and Python Stage 2.

A companion 1-D window-transfer LP ceiling check (`CITED` / archival analysis) shows the LP ceiling at $K = 10$ declines monotonically with window length (`~2.15e-3` at $m = 38$, `~2.07e-3` at $m = 41$, `~1.44e-3` at $m = 80$), demonstrating that 1-D window transfer has a structural ceiling well below `1/72`.

### 3.3 Proposition A: Degree-$\le 3$ Pointwise Minorant Obstacle (`PROVED`)

On $\{-1, +1\}^4$, the monochromatic 4-AP indicator satisfies the exact Walsh–Fourier identity

$$8 \cdot \mathbf{1}_{\mathrm{mono}}(y_1, y_2, y_3, y_4) = 1 + \sum_{1 \le u < v \le 4} y_u y_v + y_1 y_2 y_3 y_4.$$

Let $\nu$ be the uniform distribution on the `8` odd-parity sign patterns $\{y \in \{-1, +1\}^4 : y_1 y_2 y_3 y_4 = -1\}$. On the support of $\nu$, $\mathbf{1}_{\mathrm{mono}}(y) = 0$ identically, whereas every non-constant Walsh character of degree $1$, $2$, or $3$ sums to $0$ over those `8` patterns. Hence for ANY degree-$\le 3$ polynomial $g(y)$ and integer scale $M$ satisfying $g(y) \le M \cdot \mathbf{1}_{\mathrm{mono}}(y)$ pointwise on $\{-1, +1\}^4$, summing over the `8` odd-parity points gives $8 g_0 \le 0$, so $g_0 \le 0$ (Lean theorem `degree_le3_minorant_obstacle`, corroborated exhaustively in Python Stage 2). Unlike $k = 3$ (where $4 \cdot \mathbf{1}_{\mathrm{mono}}(y_1, y_2, y_3) = 1 + y_1 y_2 + y_1 y_3 + y_2 y_3$ is purely quadratic), any nontrivial $k = 4$ SDP minorant must control genuine degree-$4$ correlations.

### 3.4 Cyclic-Lift Upper Bounds (`PROVED` & `COMPUTED`)

Lifting a periodic $2$-coloring of period $N$ to $\{1, \dots, n\}$ yields asymptotic monochromatic 4-AP density $D = S_4 / (6 N^2)$, where $S_4$ counts modular solutions $(x, r) \in \mathbb{Z}_N^2$ with $c(x) = c(x + r) = c(x + 2r) = c(x + 3r)$ (including $r = 0$). Lean theorem `cyclic_coloring_33_and_11_exact_densities` (`axioms = []`) and Python Stage 2 verify two explicit patterns:

| Pattern | Period $N$ | Modular Sum $S_4$ | Exact Density $\delta_4 \le D$ | Outward-Rounded / Reference Comparison |
|---|---:|---:|---|---|
| `000100101110001001011100010110111` | `33` | `93` | `31/2178` (`≈ 0.01423324`) | Upward-rounded `0.0142333`; beats random `1/48` and BCG (2010) `0.0172202`, **strictly above Lu & Peng (2012) `1/72`**; exact count at $n = 3300$ is `153,351` |
| `01110100100` (`5` ones, `0` nontrivial 4-APs in $\mathbb{Z}_{11}$) | `11` | `11` | `1/66` (`≈ 0.01515152`) | Strictly below random density at identical 1-point proportion `5/11`: `(5^4 + 6^4)/(6·11^4) = 1921/87846 ≈ 0.0218678`, proving 1-point proportions do not determine $\delta_4$ |

The exact strict ordering chain verified axiom-free in Lean (`exact_rational_delta4_bounds_and_order`) is:

$$\frac{1}{42{,}875} < \frac{1{,}230{,}461}{9{,}531{,}180{,}832} < \mathrm{cert41}_{\mathrm{closed}} < \mathrm{cert41}_{\mathrm{sharp}} < \frac{1}{72} < \frac{31}{2178} < \frac{1}{66} < \frac{1}{48}.$$

---

## 4. Part B (`k = 3`, Distinct from `k = 4`): Parrilo–Robertson–Saracino `Aut(A) = Z_2` Compression (`PROVED` & `COMPUTED`)

This section concerns the **$k = 3$** SDP relaxation of Parrilo, Robertson, and Saracino (2006, 2008) [4] and is strictly separate from the $k = 4$ Lemma B bounds in Sections 2–3.

### 4.1 Reversal Symmetry, Exact Automorphism Group, and Centrosymmetric Block Split

For even $L = 2m$, define the $L \times L$ matrix $B_L$ (0-indexed) by $(B_L)_{i, j} = 1$ iff $j + 2 \le 2(i + 1) \le j + L + 1$ and $0$ otherwise, and set $A_L = B_L + B_L^T$. A nonnegative diagonal vector $d \in \mathbb{R}_{\ge 0}^L$ with $A_L + \operatorname{diag}(d) \succeq 0$ certifies

$$\delta_3 \ge \frac{1}{2}\left(\frac{3}{8} - \left(\frac{1}{4L} + \frac{1}{4} + \frac{\sum_{i=0}^{L-1} d_i}{4 L^2}\right)\right).$$

1. **Exact reversal invariance (`PROVED` for all even $L = 2m$):** Lean theorem `prs_reversal_invariance_all_even` proves that $R(i) = 2m - 1 - i$ preserves both $B_{2m}$ and $A_{2m}$ entrywise for every $m \ge 1$, whereas cyclic shift $i \mapsto (i + 1) \bmod L$ fails at $(0, 1) \mapsto (1, 2)$ for $L = 128$ (`248` changed entries at $L = 64$, `504` at $L = 128$ in Python Stage 3).
2. **Exact automorphism group $|\operatorname{Aut}(A_L)| = 2$ (`COMPUTED` at $L = 64, 128$):** Stage 3 of `scripts/verify_bundle.py` runs exact Weisfeiler–Lehman color refinement on the weighted graph $A_L$, splitting $V = \{0, \dots, L - 1\}$ into $L/2$ mirror orbits $\{i, L - 1 - i\}$ of size `2`; individualizing index `0` splits every remaining orbit to singletons, proving $|\operatorname{Aut}(A_{64})| = |\operatorname{Aut}(A_{128})| = 2$ with zero search ambiguity.
3. **Centrosymmetric block decomposition, convex averaging, and Gram PSD soundness (`PROVED`):** For any reversal-invariant $2m \times 2m$ integer matrix $M$ ($M_{2m-1-i, 2m-1-j} = M_{i,j}$), setting $M_+ = P + QJ$ and $M_- = P - QJ$ (entries $M_{i,j} \pm M_{i, 2m-1-j}$ for $0 \le i, j < m$) satisfies the exact identity (Lean theorem `centrosymmetric_block_psd_and_convex_avg`)

$$2\, v^T M v = v_+^T M_+ v_+ + v_-^T M_- v_-, \qquad (v_\pm)_i = v_i \pm v_{2m - 1 - i}.$$

Hence $M_+ \succeq 0$ and $M_- \succeq 0$ imply $M \succeq 0$ (reducing an $L \times L$ PSD check to two $(L/2) \times (L/2)$ blocks, consistent with Gatermann and Parrilo 2004 [3]). Reversal-invariance cannot be dropped: `diag(1, -5)` (`m = 1`) has $M_+ = M_- = [1] \succeq 0$ while $e_1^T M e_1 = -5 < 0$ (verified in Lean theorem `prs_l128_palindrome_and_bound_cert`). Moreover, averaging any valid PSD witness $d$ with its reversal $\bar{d} = (d + Rd)/2$ preserves feasibility and the exact objective $\sum \bar{d}_i = \sum d_i$ (zero-loss exact symmetrization). However, checking $\bar{d}$ certifies $\bar{d}$ and does **not** certify an invalid asymmetric $d$: Python Stage 3 verifies the explicit direction-trap control moving `d[9]` onto `d[118]`, where the symmetrized average passes while the asymmetric $128 \times 128$ matrix fails direct Bareiss PSD with a negative pivot.

### 4.2 Exact Verification of the Published `L = 128` Witness (`PROVED` & `COMPUTED`)

File `data/prs_l128_z2_blocks.json` (SHA-256 `8e9f46170c8ded63b2bccf2bd0e178b1d89f52151c45f31dec9d939106df434f`) stores the published $L = 128$ palindromic diagonal ($d_i = u_i / 4$, $\sum u_i = 5456$, $\sum d_i = 1364$, exact PRS bound `1675/32768`, verified in Lean theorem `prs_l128_palindrome_and_bound_cert`) together with exact rational Gram factorizations $4 M_\pm = F_\pm \operatorname{diag}(w_\pm) F_\pm^T$ of both `64 × 64` blocks. Stage 3 of `scripts/verify_bundle.py` independently verifies:

| Check on Published `L = 128` Witness (`data/prs_l128_z2_blocks.json`) | Exact Verified Outcome (`COMPUTED`) |
|---|---|
| Diagonal palindrome, positivity, sum, and exact PRS bound | `128/128` entries `> 0`, exact palindrome, $\sum u = 5456$, $\sum d = 1364$, bound `1675/32768` |
| Exact rational Gram reconstruction $4 M_\pm = F_\pm \operatorname{diag}(w_\pm) F_\pm^T$ | `0/4096` mismatches on $M_+$, `0/4096` mismatches on $M_-$; `64/64` + `64/64` weights strictly `> 0` |
| Independent live fraction-free Bareiss strict-PD elimination on integer $4 M_\pm$ | `64/64` positive pivots on $4M_+$ (`max_bits = 326`, `43,680` exact divs); `64/64` positive pivots on $4M_-$ (`max_bits = 316`, `43,680` exact divs) |
| Exact automorphism group & cyclic-shift controls | `|Aut(A_64)| = 2`, `|Aut(A_128)| = 2`; cyclic shift alters `248` (`L=64`) and `504` (`L=128`) entries |
| Direction-trap asymmetric control (`d[9] -> d[118]`) | Averaged $\bar{d}$ remains PD while asymmetric `128 × 128` fails direct Bareiss PSD (`negative pivot`) |

---

## 5. Adversarial Controls, Tamper Detection, and Offline Replay (`COMPUTED`)

To verify fail-closed behavior across every computational and formal layer, `scripts/verify_bundle.py` embeds `9` isolated `python -O -I` planted negative controls (`NC1`–`NC9`) and `lean/Erdos1186Certified_planted_fail.lean` embeds `6` standalone planted Lean `4.34.1` negative controls (`PC1`–`PC6`):

| Control ID | Layer | Planted Mathematical / Structural Mutation | Expected & Verified Failure Mechanism |
|---|---|---|---|
| `NC1` | Python Stage 1 | Claim $W(2, 4) \le 34$ (check length `34` exhaustive search) | Rejected when avoiding witness of length `34` is found (exit `1`) |
| `NC2` | Python Stage 1 | Tighten `cert35` coverage bound $B \mapsto B - 1 = 999{,}983$ | Rejected by exhaustive `cert35` grid check (`999,984 > 999,983`, exit `1`) |
| `NC3` | Python Stage 2 | Enforce `cert41Planted` (`A = 5`, `B = 223080...9034`) at `(500, 1, 1000)` | Rejected by direct coverage evaluation (`cov * A > B`, exit `1`) |
| `NC4` | Python Stage 1 | Inflate claimed unconditional bound numerator `+1` (`1230462/9531180832`) | Rejected by exact rational bound equality check (exit `1`) |
| `NC5` | Python Stage 3 | Mutate entry `(0, 0)` of integer block $4 M_+$ to `-1000` | Rejected by live exact Bareiss elimination (`negative pivot`, exit `1`) |
| `NC6` | Python Stage 3 | Apply asymmetric direction-trap shift `d[9] -> d[118]` on full `128 × 128` matrix | Rejected by direct `128 × 128` Bareiss PSD check (`negative pivot`, exit `1`) |
| `NC7` | Python Stage 0 | Simulate single-byte mutation of `data/cert_vdw35_k29.json` | Rejected by `SHA256SUMS.txt` digest mismatch (exit `1`) |
| `NC8` | Python Stage 4 | Mutate claimed bound `1230461/9531180832` to `1230462/9531180832` in `MANUSCRIPT.md` | Rejected by Stage 4 manuscript/H1 parity check (exit `1`) |
| `NC9` | Python Stage 4 | Inject false `"zero Quot.sound"` claim into `lean/Erdos1186Certified.lean` header | Rejected by Stage 4 Lean-header axiom parity check (exit `1`) |
| `PC1`–`PC6` | Lean Stage 6 | Six false Lean claims: inflated `cert35` numerator `+1`; planted `cert41` at `(500,1,1000)`; false `hasNoMono4AP vdwWitness34 = false`; period-33 beating `1/72`; cyclic invariance of `prsA 128`; indefinite `diag(1,-5)` PSD at `e_1` | All `6/6` individually refuted by kernel `decide` (`Tactic decide proved that the proposition ... is false`, exit `1`) |

**Offline Verification Commands** (run from inside the unpacked `gcy-p70-erdos1186-delta4-v101/` folder; writes `0` bytes inside the unpacked tree):

```bash
# Full exact-stdlib + Lean 4.34.1 verification (default)
python -O -I scripts/verify_bundle.py

# Pure-Python exact-stdlib verification only (no Lean installation required)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Standalone Lean 4.34.1 verification only (plus integrity and Bridge parity)
python -O -I scripts/verify_bundle.py --only-lean

# Explicit Lean 4.34.1 binary path (works with stripped PATH; fails closed if invalid)
python -O -I scripts/verify_bundle.py --lean /path/to/lean
```

---

## 6. References

1. B. L. van der Waerden (1927), *"Beweis einer Baudetschen Vermutung"*, *Nieuw Archief voor Wiskunde*, Series 2, Vol. 15, pp. 212–216.
2. V. Chvátal (1970), *"Some unknown van der Waerden numbers"*, in *Combinatorial Structures and their Applications*, Gordon and Breach, New York, pp. 31–33 (establishes $W(2, 4) = 35$; OEIS `A005346`).
3. K. Gatermann and P. A. Parrilo (2004), *"Symmetry groups, semidefinite programs, and sums of squares"*, *Journal of Pure and Applied Algebra* 192(1–3), pp. 95–128 (`https://arxiv.org/abs/math/0211450`).
4. P. A. Parrilo, A. Robertson, and D. Saracino (2006, 2008), *"On the asymptotic minimum number of monochromatic 3-term arithmetic progressions"*, *Journal of Combinatorial Theory, Series A* 115(1), 2008, pp. 185–192, `https://doi.org/10.1016/j.jcta.2007.03.006` (preprint `https://arxiv.org/abs/math/0609532`, 2006).
5. P. Cameron, J. Cilleruelo, and O. Serra (2007), *"On monochromatic solutions of equations in groups"*, *Revista Matemática Iberoamericana* 23(1), pp. 385–395.
6. S. Butler, K. P. Costello, and R. Graham (2010), *"Finding patterns avoiding many monochromatic constellations"*, *Experimental Mathematics* 19(4), pp. 399–411, `https://doi.org/10.1080/10586458.2010.10390631`.
7. J. Wolf (2010), *"The minimum number of monochromatic 4-term progressions in $\mathbb{Z}_p$"*, *Journal of Combinatorics* 1(1), pp. 53–68.
8. L. Lu and X. Peng (2012), *"Monochromatic 4-term arithmetic progressions in 2-colorings of $\mathbb{Z}_n$"*, *Journal of Combinatorial Theory, Series A* 119(5), pp. 1048–1065, `https://doi.org/10.1016/j.jcta.2011.12.004` (`https://arxiv.org/abs/1107.2888`).
9. G. Yang and Y. Mao (2026), *"Complete Resolution of the Butler–Costello–Graham Conjecture on Monochromatic Constellations"*, `https://arxiv.org/abs/2604.02115`.
10. T. Bloom, *Erdős Problems — Problem `#1186`*, `https://www.erdosproblems.com/1186` (originally posed by R. Graham at the 1999 Budapest Erdős conference).
11. `veljjanoski` / `google-deepmind/formal-conjectures` (2026), `FormalConjectures/ErdosProblems/1186.lean`, PR `#7467` (merge commit `4beab72acb45f5a27897f164f5c6b226fbe86e8d`, pinned commit `c83a94d785d0fb3b9b9a2a94e8ffff8cce76a346`), `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1186.lean`.
12. C. Toledo (2026), unrefereed proof claim for $k = 3$ ($\delta_3 = 117/2192$), `https://carlostoledo.co`.
13. C. Snively (`dreadpiratechan`, Quana Labs, 2026), unrefereed Lean formalization of the $k = 3$ $\delta_3 = 117/2192$ proof, `https://github.com/dreadpiratechan/erdos-1186` (commit `7349c51d21a9942c5bc57f948704ae652cecf003`).
