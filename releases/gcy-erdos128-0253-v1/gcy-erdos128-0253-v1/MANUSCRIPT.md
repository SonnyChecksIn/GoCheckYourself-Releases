# Unconditional 253/10000 Sparse Halves in Triangle-Free Graphs (Erdős Problem #128): Exact Level-8 Flag-Algebra Certificate, Finite-Sampling Implication, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-erdos128-0253-v1` (Version `1.0.0`, `2026-11-27`, `GCY Standard`)
- **AMS / MSC Classification:** `05C35` (Extremal problems in graph theory), `05C69` (Vertex subsets with special properties), `05C30` (Enumeration in graph theory)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

---

## Abstract

Erdős and Rousseau (Erdős Problem `#128`) asked whether every triangle-free simple graph $G$ on $n$ vertices contains a subset of $\lfloor n/2 \rfloor$ vertices spanning at most $n^2/50 = 0.0200\,n^2$ edges, a constant tight on balanced blow-ups of the $5$-cycle $C_5$ and the Petersen graph. The best refereed general constant is Razborov's $\beta \le 27/1024 \approx 0.026367$ (*Sbornik: Mathematics* 213, 2022), obtained via flag algebras with edge-neighbourhood halves and a $C_4$-density bound tight at the Clebsch graph; an unrefereed claim by Sarid (August 2026) reaches $\beta \le 131/5000 = 0.0262$ conditionally on the Balogh–Clemen–Lidický max-cut theorem.

This deposit presents an **unconditional** computer-assisted proof that every finite triangle-free simple graph on $n$ vertices has $\lfloor n/2 \rfloor$ vertices spanning at most

$$\frac{253}{10000}\,n^2 = 0.0253\,n^2$$

edges ($\kappa^* = 2\beta^* = 253/5000$), resting on no external max-cut hypothesis or graphon-attainment assumption. The argument augments Razborov's edge-neighbourhood halves with a family of non-adjacent pair-neighbourhood halves governed by a single global binary colouring (`C` when $|N(u) \cup N(w)| \ge n/2$, `N` otherwise) per unordered non-adjacent vertex pair, with all `C`-side and `N`-side contributions aggregated per pair before taking $\max(C_p, N_p)$. A level-8 exact rational flag-algebra certificate (`data/cert_full_0253.json`, `3,111,369` bytes, SHA-256 `d832965c232e40e2001afddd3d4a7fd6641cae86c4c65becd6bd71e76d3045a8`) combines `48` uncoloured square blocks covering every triangle-free root type at orders $k \in \{0, 2, 4, 6\}$, `15` nonnegative linear multiplier groups (`3,421` multipliers), and `13` positive semidefinite localisers (`61` rational PSD matrices in total, `1,885` strictly positive sum-of-squares weights). Direct exact integer and rational evaluation over all `410` triangle-free graphs on $8$ vertices yields `0` nonnegative host totals, with exact worst-host maximum

$$-\frac{15162574515000158283235844852570943}{700000000000000000000000000000000000000000} \approx -2.166082073571451 \times 10^{-8}$$

attained at census host index `61`. A self-contained finite-sampling blow-up contradiction with explicit collision bound $56M/(nt)$ and rational pipage plus odd-order downward rounding carry the finite inequality to every finite triangle-free graph.

All certificate computations replay from scratch using pure Python 3 standard library arithmetic (`scripts/verify_bundle.py`, zero third-party packages, zero AST `assert` statements, zero writes inside the unpacked directory, `10/10` isolated planted Python negative controls rejected), corroborated by an independent second pure-Python evaluator (`scripts/independent_eval.py`). A standalone zero-Mathlib Lean `4.34.1` core (`lean/Erdos128Certified.lean` + `lean/CheckReplay.lean`) compiles with `-DwarningAsError=true` and passes `trustLevel = 0` kernel replay (`172` constants, `12/12` target theorem types and `41/41` transitive local helper definitions cryptographically pinned by canonical `Expr` SHA-256 digests, `0 Classical.choice`, `6/6` planted Lean controls refuted by kernel `decide`), kernel-checking `12` supporting arithmetic, cardinality, half-algebra, coherent-bucket, finite-sampling-step, pipage-rounding, and denominator lemmas; the `410`-host certificate check is exact Python stdlib, and the graph-theoretic steps are written proofs in Sections 2–4.

**Explicit Scope Boundary (`OPEN`):** The sharp Erdős–Rousseau conjecture $\beta \le 1/50 = 0.0200$ remains strictly **`OPEN`**. On the Clebsch graph, the non-adjacent pair-half construction has an intrinsic ceiling of $6/256 = 3/128 = 0.0234375 \approx 0.0234$, so this family of halves cannot by itself reach $1/50$. Full kernelization of all `410` eight-vertex rooted density contractions inside Lean and outside specialist peer review also remain **`OPEN`**.

---

## 1. Problem Statement, Claim Taxonomy, Integrity Anchor, and Formal-to-Informal Bridge

### 1.1 Erdős Problem `#128` and Historical Context (`CITED`)

Erdős and Rousseau posed the following extremal problem (catalogued as Erdős Problem `#128` on `erdosproblems.com/128`, with a US\$250 prize offered by Erdős): if every induced subgraph on $\lfloor n/2 \rfloor$ vertices of an $n$-vertex simple graph $G$ contains more than $n^2/50$ edges, must $G$ contain a triangle? Equivalently, define a constant $\beta > 0$ to be *valid* if every finite triangle-free simple graph $G$ on $n$ vertices has a subset $S \subseteq V(G)$ with $|S| = \lfloor n/2 \rfloor$ spanning at most $\beta n^2$ edges. The conjecture asserts that $\beta = 1/50 = 0.0200$ is valid. Balanced blow-ups of the $5$-cycle $C_5$ and of the Petersen graph show that $1/50$ would be sharp.

We stand on the shoulders of giants. Every prior constant and structural result below belongs strictly to its cited authors. Where two sources report different readings of an older paper, both readings are recorded without adjudicating between them.

| Source | Constant or Structural Result | Status / Scope |
|---|---|---|
| Erdős & Rousseau (`erdosproblems.com/128`) | Conjecture $\beta \le 1/50 = 0.0200$; sharp for $C_5$ and Petersen blow-ups | `CONJECTURED` / `OPEN` |
| Erdős, Faudree, Rousseau & Schelp (1994) [1] | Problem page cites $1/16$ and a local-density form; Razborov (2022, p. 2) calls $1/16$ the trivial random-half bound and credits [1] with $\beta \le 1/30$ | `CITED` (refereed) |
| Krivelevich (1995) [2] | Problem page cites $1/25$ for $3n/5$-vertex sets; Razborov (2022, p. 2) credits [2] with $\beta \le 1/36$ for halves and traces neighbourhood-union halves here | `CITED` (refereed) |
| Keevash & Sudakov (2006) [3] | Conjecture holds when $e(G) \le n^2/12$ or $e(G) \ge n^2/5$ | `CITED` (refereed) |
| Norin & Yepremyan (2015) [4] | Conjecture holds for $\delta(G) \ge 5n/14$, average degree $\ge (2/5 - \varepsilon)n$, and graphs near Petersen | `CITED` (refereed) |
| Bedenknecht, Mota, Reiher & Schacht (2016) [5] | Conjecture holds for $\delta(G) > 10n/29$ and graphs homomorphic to Andrásfai graphs (summary read only) | `CITED` (arXiv preprint) |
| Balogh, Clemen & Lidický (2021, 2023) [6, 7] | Max-cut distance to bipartiteness at most $n^2/23.5$ (EUROCOMB 2021 extended abstract [6]); balanced partition $e(A) + e(B) \le n^2/16$ sharp [7] (not a single-half bound) | `CITED` |
| Razborov (2022) [9] | **$\beta \le 27/1024 \approx 0.026367$** via flag algebras [8] with edge halves and a $C_4$ bound tight at Clebsch; also proves $1/50$ for girth $\ge 5$, $\alpha(G) \ge 2n/5$, and strongly regular graphs | `CITED` (best refereed bound) |
| Sarid (August 2026) [10] | **$\beta \le 131/5000 = 0.0262$** (argument reaches $\approx 0.026176$); unrefereed, split at edge density $7/22$, conditional on the Balogh–Clemen–Lidický max-cut theorem [6] | `CITED` (unrefereed, `CONDITIONAL`) |
| Cormundus (2026) [11]; chy4pro (2026) [12] | Exact sparse-half constants for triangle-free strongly regular graphs (Clebsch $1/64$, Hoffman–Singleton $1/100$, Gewirtz $3/224$, Higman–Sims $7/400$); no general constant | `CITED` (unrefereed) |
| **Present deposit (`gcy-erdos128-0253-v1`)** | **$\beta \le 253/10000 = 0.0253$** unconditional (no max-cut assumption), exact level-8 certificate on `410` hosts + finite-sampling written proof + standalone zero-Mathlib Lean 4.34.1 core | **`PROVED`** (computer-assisted; outside review `OPEN`) |

A literature check across `erdosproblems.com/128`, its revision history and forum thread, arXiv searches, and the Semantic Scholar citation list of Razborov (2022) located no general sparse-half constant at or below `0.0253`; in addition, Buczek, Grzesik, and Kuc (`arXiv:2611.07082`, November 2026) [17] continue to cite Razborov's `27/1024` as the best published sparse-half bound for triangle-free graphs. That check did not cover Google Scholar, MathSciNet, or zbMATH, and makes no assertion regarding unpublished claims outside those sources.

### 1.2 Claim Taxonomy and Cryptographic Integrity Anchor

Every substantive claim in this deposit is tagged with one of six evidence labels:

- **`PROVED`:** Established by a complete mathematical argument (written finite-sampling proof plus exact-rational certificate replay, or kernel-checked zero-Mathlib Lean `4.34.1` theorem).
- **`COMPUTED`:** Verified by exact arbitrary-precision integer and rational computation in pure Python 3 standard library (`scripts/verify_bundle.py`).
- **`CONDITIONAL`:** Holds subject to an explicitly named external hypothesis (used here solely when accurately describing Sarid's conditional claim [10]).
- **`CITED`:** Prior theorem, conjecture, or numerical record attributed to its published or public source.
- **`CONJECTURED`:** Unproved mathematical conjecture (Erdős–Rousseau `1/50` bound).
- **`OPEN`:** Explicitly outside the scope of this proof or not yet independently completed.

**Root Cryptographic Integrity Anchor:** The published SHA-256 digest of the release zip archive (`gcy-erdos128-0253-v1.zip`) is the **root cryptographic integrity anchor** for this bundle. Because an adversary who alters a local extracted copy could simultaneously alter `SHA256SUMS.txt` and `scripts/verify_bundle.py`, any independent verifier should confirm the zip archive's SHA-256 against the published deposit record before unpacking. Inside the unpacked directory, `scripts/verify_bundle.py` enforces exact file/directory inventory, `SHA256SUMS.txt` parity, pinned certificate SHA-256 (`d832965c232e40e2001afddd3d4a7fd6641cae86c4c65becd6bd71e76d3045a8`), manuscript/README parity, and canonical Lean `Expr` type and helper hashes to detect accidental drift or incomplete replays.

### 1.3 Formal-to-Informal Bridge & Non-Goals Table

This deposit maintains strict separation between what is kernel-checked inside standalone zero-Mathlib Lean `4.34.1` (`lean/Erdos128Certified.lean`), what is computed in exact integer/rational Python stdlib (`scripts/verify_bundle.py`), what rests on the written mathematical proof in Sections 2–4, and what remains strictly **`OPEN`**.

The Lean core compiles cleanly with `-DwarningAsError=true` (`0` errors, `0` warnings) and passes `lean/CheckReplay.lean` at `trustLevel = 0`: `172` local constants, `12/12` target theorem types and `41/41` transitive local helper definitions pinned by canonical SHA-256 digests independently re-hashed in Python, `0 Classical.choice`, `0 sorry`, `0 admit`, `0 native_decide`, and `6/6` standalone planted Lean negative controls in `lean/Erdos128Certified_planted_fail.lean` individually refuted by kernel `decide`.

| Lean Declaration (`Erdos128Certified.*`) | Kernel Axioms | Mathematical Content Checked in Lean `4.34.1` (`PROVED`) | Bridge to Full Theorem / Remaining Non-Lean Scope |
|---|---|---|---|
| `threshold_chain_and_gaps` | `[]` | Exact cleared-integer inequalities $1/50 < 6/256 < 253/10000 < 131/5000 < 27/1024$, exact gap numerators ($683/640000$, $9/10000$, $53/10000$, $149/80000$), and $\kappa^* = 2\beta^*$ | Exact literature comparison and normalization; no gap |
| `cardinality_threshold_equiv_floor_half` | `[propext, Quot.sound]` | $\forall m, n \in \mathbb{N},\; (2m + 1 \ge n \iff m \ge \lfloor n/2 \rfloor) \land 2\lfloor n/2 \rfloor \le n \le 2\lfloor n/2 \rfloor + 1$ | Exact equivalence between Formal Conjectures cardinality predicate and $\lfloor n/2 \rfloor$; no gap |
| `vertex_and_edge_padding_halves_valid` | `[propext, Quot.sound]` | For any $2d_u, 2d_w < n$: $r = n - d_u - d_w > 0$, padding weight in $(0, 1]$, exact total weight $n/2$, cleared coefficients $(4, 1)$ for $4N$ and $4$ for $4D$ | Algebraic validity of `V_pad`, `E_mu1`, `E_mu2`; graph-theoretic non-adjacency inside $N(v)$ is written in Section 2 |
| `cside_pair_halves_validity_and_cleared_algebra` | `[propext, Quot.sound]` | On $C$-side ($2s \ge n$, $2d_u, 2d_w < n$): positive denominators $b, a, a+b, s > 0$, weights in $(0, 1]$, exact total weight $n/2$, cleared forms for `C_shr_u`, `C_shr_w`, `C_shr_sym`, `C_hom` | Algebraic validity of all four $C$-side halves; triangle-free edge structure inside $S = A \cup B' \cup C$ is written in Section 2 |
| `nside_pair_half_validity_and_boundary_tie` | `[propext, Quot.sound]` | On $N$-side ($2s \le n$, $r = n - s$): $2r \ge n > 0$, weight in $[0, 1]$, exact total weight $n/2$, and exact tie collapse at $2s = n$ matching `C_hom` | Algebraic validity of `N_pad` and boundary coherence at $s = 1/2$; graph-integral identification in Section 2 |
| `sum_of_squares_psd_nonneg` | `[propext, Quot.sound]` | For any finite list of pairs $(d_r, v_r)$ with $d_r \ge 0$ and any vector $p$, $\sum_r d_r (v_r \cdot p)^2 \ge 0$ | Proves every nonnegative-weight SOS factorization is PSD; the `61` concrete certificate matrices (`1,885` weights $d_r > 0$) are verified in exact Python stdlib (Stage 1) |
| `coherent_pair_bucket_max_dominance` | `[propext, Quot.sound]` | For any base term and any list of `PairBucket` entries with fixed per-pair C/N choice, $\mathrm{base} + \sum \mathrm{selected} \le \mathrm{base} + \sum \max(C_p, N_p)$ | Justifies pair-bucket aggregation before taking $\max$; host-level bucket totals are evaluated in exact Python stdlib (Stage 2) |
| `weighted_host_average_strictly_negative` | `[propext, Quot.sound]` | If every host has weight $w_i \ge 0$, total weight $W > 0$, and host total $t_i \le -\varepsilon$ ($\varepsilon > 0$), then $\sum w_i t_i \le -\varepsilon W < 0$ | Carries strict negativity of all `410` hosts to any host-density average; the `410` individual host totals are computed in exact Python stdlib (Stage 2) |
| `finite_blowup_collision_contradiction` | `[propext, Quot.sound]` | From $E_{\mathrm{wr}} \ge 0$, $E_{\mathrm{inj}} \le -\varepsilon < 0$, $nt(E_{\mathrm{wr}} - E_{\mathrm{inj}}) \le 56M$, and $nt\varepsilon > 56M$, derives `False` | Finite sampling contradiction with no graphons; construction of $M$ and collision probability $\le 28/(nt)$ are proved in Section 3 |
| `pipage_concavity_and_odd_downward_rounding` | `[propext, Quot.sound]` | All-quantified concavity $\min(\Delta(z_{\min}), \Delta(z_{\max})) \le 0$ for $\Delta(z) = Lz - wz^2$ ($w \ge 0$, $z_{\min} \le 0 \le z_{\max}$), odd-order monotone drop, and exhaustive $C_5$ rounding witness | Proves fractional-to-integral rounding step; iterative termination on finite $n$ is proved in Section 3 |
| `sampling_denominators_and_census_cert` | `[]` | Exact root-type block sums (`1+2+7+38=48`, `48+13=61`), exact sampling denominators across all `20` certificate arities, strict negativity of `-15162574515000158283235844852570943`, and decimal bracket `(-2.17e-8, -2.16e-8)` | Certifies exact counting denominators and worst-host sign/bracket; graph census and density contractions run in exact Python stdlib (Stages 1–2) |
| `large_degree_independent_half_and_dichotomy` | `[propext, Quot.sound]` | $\forall n, \Delta \in \mathbb{N},\; (\Delta \ge \lfloor n/2 \rfloor \land 0 \le (253/10000)n^2) \lor (2\Delta < n)$ | Reduces the theorem to triangle-free graphs with every vertex degree strictly below $n/2$; neighbourhood independence is immediate from triangle-freeness |

**Explicit Non-Goals (Strictly `OPEN`):**
1. **The sharp `1/50` conjecture (`OPEN`):** This deposit proves $\beta \le 253/10000 = 0.0253$, which is `53/10000` above `1/50 = 0.0200`. It does not settle Erdős Problem `#128` at `1/50`.
2. **Clebsch pair-half ceiling (`~0.0234`):** On the Clebsch graph, the non-adjacent pair-half construction yields edge density $6/256 = 3/128 = 0.0234375 \approx 0.0234$, below Razborov's edge-half Clebsch density $27/1024 \approx 0.026367$ yet strictly above $1/50 = 0.0200$. At host level $8$, our SDP search produced valid certificates at `0.0259`, `0.0255`, and `0.0253`, and none at `0.02525` or below.
3. **Full Lean kernelization of the `410`-host density contractions (`OPEN`):** While the `12` core algebraic, aggregation, finite-sampling, pipage-rounding, and threshold theorems above are kernel-checked in standalone zero-Mathlib Lean `4.34.1`, the complete `410`-host, `57`-flag-family, `61`-matrix certificate check is executed in exact arbitrary-precision Python stdlib (`scripts/verify_bundle.py`). Full kernelization of all `410` rooted flag-density evaluations inside Lean remains `OPEN`.
4. **External specialist refereeing (`OPEN`):** Although the finite certificate has been independently recomputed by separately implemented exact programs and the written implication independently re-derived internally, neither has yet undergone external journal peer review.

---

## 2. Main Theorem, Fractional Halves, and Polynomial Constraints (`PROVED`)

**Theorem 1 (Unconditional Sparse-Half Bound, `PROVED`, computer-assisted).** *Every finite triangle-free simple graph $G$ on $n \ge 0$ vertices contains an induced subgraph on $\lfloor n/2 \rfloor$ vertices spanning at most $(253/10000)\,n^2 = 0.0253\,n^2$ edges.*

### 2.1 Reduction to Strictly Sub-Half Degrees

For $n = 0$ or $n = 1$, the empty vertex set satisfies $\lfloor n/2 \rfloor = 0$ and spans $0 \le (253/10000)n^2$ edges directly. Fix $n \ge 1$ and equip $V(G)$ with the uniform probability measure assigning mass $1/n$ to each vertex. Let $W(i, j) \in \{0, 1\}$ be the adjacency indicator of $G$. A *fractional half* is a function $f : V(G) \to [0, 1]$ with $(1/n)\sum_{i \in V} f(i) = 1/2$. Define the ordered quadratic edge functional

$$J(f) = \frac{1}{n^2} \sum_{i, j \in V(G)} W(i, j)\, f(i) f(j)$$

and let $B(G) = \min_f \frac{1}{2} J(f)$, where the minimum exists because the set of fractional halves is nonempty and compact. Thus $\min_f J(f) = 2 B(G)$.

Assume for contradiction that $B(G) > 253/10000$, and set $\kappa^* = 253/5000$. Then every fractional half $f$ satisfies $J(f) > \kappa^*$. Because $G$ is triangle-free, every vertex neighbourhood $N(v)$ is an independent set. If some vertex $v$ had degree measure $d_v = |N(v)|/n \ge 1/2$, any fractional subset of $N(v)$ of measure $1/2$ would satisfy $J(f) = 0 \le \kappa^*$ (Lean theorem `large_degree_independent_half_and_dichotomy`). Hence under the contradiction assumption every vertex satisfies $d_v < 1/2$, which ensures strictly positive denominators for every vertex, edge, and pair construction below.

### 2.2 Vertex, Edge, and Non-Adjacent Pair Fractional Halves

For vertex subsets $X, Y \subseteq V(G)$, write $e(X, Y) = (1/n^2)\sum_{x \in X}\sum_{y \in Y} W(x, y)$ for the ordered edge measure from $X$ to $Y$; note $e(X, Y) = e(Y, X)$, and $e(X, X) = 0$ whenever $X$ is independent.

1. **Vertex padding (`V_pad`, root $k = 1$, role degree $d = 4$, unbranched):** For a vertex $u$, set $U = N(u)$ (measure $d_u < 1/2$) and $R_u = V \setminus U$ (measure $r_u = 1 - d_u > 1/2$). Since $U$ is independent, $f = \mathbf{1}_U + \frac{1/2 - d_u}{r_u}\mathbf{1}_{R_u}$ is a valid fractional half with weights in $[0, 1]$ and mass $1/2$. Clearing $D = r_u^2 > 0$ gives
   $$N = 2\left(\frac{1}{2} - d_u\right) r_u\, e(U, R_u) + \left(\frac{1}{2} - d_u\right)^2 e(R_u, R_u), \qquad D = r_u^2.$$
   Together with the degree regularity constraint `V_deg` ($N = 1/2 - d_u \ge 0$, $D = 0$), these form the vertex constraints (algebra verified in Lean theorem `vertex_and_edge_padding_halves_valid`).

2. **Ordered edge padding (`E_mu1`, `E_mu2`, root $k = 2$ adjacent, $d = 4$, unbranched):** For an ordered edge $(u, w)$ (Krivelevich [2], Razborov [9]), triangle-freeness implies $N(u)$ and $N(w)$ are disjoint independent sets. Put $R = V \setminus (N(u) \cup N(w))$ with measure $r = 1 - d_u - d_w > 0$ (since $d_u, d_w < 1/2$). Placing weight $1$ on $N(u)$, weight $0$ on $N(w)$, and weight $(1/2 - d_u)/r \in (0, 1]$ on $R$ yields a valid fractional half; clearing $D = r^2$ gives
   $$N = 2\left(\frac{1}{2} - d_u\right) r\, e(N(u), R) + \left(\frac{1}{2} - d_u\right)^2 e(R, R), \qquad D = r^2.$$
   Interchanging $u$ and $w$ gives `E_mu2` (algebra verified in Lean theorem `vertex_and_edge_padding_halves_valid`).

3. **Non-adjacent pair halves with global `C`/`N` case split (root $k = 2$ non-adjacent):** For any non-adjacent pair $(u, w)$ (including $u = w$ under with-replacement sampling in Section 3), define the disjoint neighbourhood partition
   $$A = N(u) \setminus N(w), \quad B' = N(w) \setminus N(u), \quad C = N(u) \cap N(w), \quad S = A \cup B' \cup C = N(u) \cup N(w), \quad R = V \setminus S,$$
   with measures $a, b, c, s, r$ satisfying $a + b + c = s$, $d_u = a + c < 1/2$, $d_w = b + c < 1/2$, and $s + r = 1$. Triangle-freeness eliminates all edges inside $N(u) = A \cup C$ and inside $N(w) = B' \cup C$; therefore inside $S$, edges can occur only between $A$ and $B'$, and $C$ has no neighbours in $S$.

   Assign each unordered non-adjacent pair $\{u, w\}$ a single fixed colour in the base graph $G$: colour **`C`** if $s \ge 1/2$ and colour **`N`** if $s < 1/2$. The colour is determined solely by the full base graph $G$ and is never recomputed inside an $8$-vertex host.

   - **On the `C` side ($s \ge 1/2$):** Four fractional halves are valid (all denominators strictly positive, all weights in $[0, 1]$, verified in Lean theorem `cside_pair_halves_validity_and_cleared_algebra`):

     | Constraint Name | Role Arity $d$ | Fractional Half $f$ | Cleared Denominator $D$ | Cleared Numerator $N = D \cdot J(f)$ |
     |---|---:|---|---|---|
     | `C_shr_u` | 3 | $\mathbf{1}_{N(u)} + \frac{1/2 - d_u}{b}\mathbf{1}_{B'}$ | $b$ | $(1 - 2d_u)\,e(N(u), B')$ |
     | `C_shr_w` | 3 | $\mathbf{1}_{N(w)} + \frac{1/2 - d_w}{a}\mathbf{1}_{A}$ | $a$ | $(1 - 2d_w)\,e(N(w), A)$ |
     | `C_shr_sym` | 4 | $\mathbf{1}_{C} + \frac{1/2 - c}{a + b}\mathbf{1}_{A \cup B'}$ | $(a + b)^2$ | $2(1/2 - c)^2\,e(A, B')$ |
     | `C_hom` | 2 | $\frac{1}{2s}\mathbf{1}_{S}$ | $4s^2$ | $e(S, S)$ |

     In addition, the `C`-side carries the regularity constraint `C_reg` ($N = s - 1/2 \ge 0$, $D = 0$) and the branch square `C_sq` ($N = 1$, $D = 0$). Notice that for `C_shr_u`, because $N(u)$ and $B'$ are both independent sets, $J(f) = 2 \frac{1/2 - d_u}{b} e(N(u), B') = \frac{(1 - 2d_u)e(N(u), B')}{b}$, cancelling a factor of $b$ directly. On the Clebsch graph ($n = 16$, $5$-regular, non-adjacent pairs sharing $2$ common neighbours, so $a = b = 3/16$, $c = 2/16$, $s = 8/16 = 1/2$), the half `C_hom` spans $6/256 = 3/128 = 0.0234375 \approx 0.0234$, strictly below Razborov's edge-half bound $27/1024 \approx 0.026367$ yet above $1/50 = 0.0200$.

   - **On the `N` side ($s < 1/2$, so $r = 1 - s > 1/2$):** The padded union $f = \mathbf{1}_S + \frac{1/2 - s}{r}\mathbf{1}_R$ is valid with weights in $[0, 1]$ (verified in Lean theorem `nside_pair_half_validity_and_boundary_tie`), yielding `N_pad` ($d = 4$):
     $$N = r^2 e(S, S) + 2\left(\frac{1}{2} - s\right) r\, e(S, R) + \left(\frac{1}{2} - s\right)^2 e(R, R), \qquad D = r^2,$$
     together with `N_reg` ($N = 1/2 - s \ge 0$, $D = 0$) and `N_sq` ($N = 1$, $D = 0$). At the boundary $s = 1/2$, both `C` and `N` constructions are simultaneously valid and `N_pad` collapses identically to $r^2 e(S, S) = s^2 e(S, S)$, matching `C_hom`; assigning the tie $s = 1/2$ to `C` loses no case.

In every half constraint, $N = D \cdot J(f)$ with $D \ge 0$, so $J(f) > \kappa^*$ implies $N - \kappa^* D \ge 0$. Expressing $4N$ and $4D$ in terms of Boolean category indicators and half features $h_X = 1 - 2X \in \{-1, +1\}$ yields integer-coefficient multilinear polynomials averaged over all $\operatorname{fact}(d)$ role permutations. As an independent finite corroboration, Stage 2 of `scripts/verify_bundle.py` evaluates all `13` polynomial specifications directly against explicit fractional halves on uniform $C_5$, uniform $C_7$, uniform $C_8$ (containing $s = 1/2$ boundary pairs), and a non-uniformly weighted $C_7$, confirming `819/819` exact rational identities including `216` boundary cases at $s = 1/2$.

---

## 3. Coherent Pair Aggregation, Finite Blow-Up Sampling, and Pipage Rounding (`PROVED`)

This section makes the passage from the finite level-8 certificate to every finite triangle-free graph completely explicit using finite sampling alone, requiring no graphon space or infimum attainment.

### 3.1 Positivity of Certificate Terms and Coherent Pair Buckets

A level-8 certificate consists of:
1. **`48` uncoloured square blocks:** For each order $k \in \{0, 2, 4, 6\}$ and each of the `1, 2, 7, 38` non-isomorphic triangle-free root types $\sigma$ on $k$ vertices, a flag family $\mathcal{F}_\sigma$ of rooted triangle-free graphs on $m = (8 + k)/2$ vertices and an exact rational matrix $Q_\sigma = \sum_r d_r v_r v_r^T$ with $d_r > 0$. By `Erdos128Certified.sum_of_squares_psd_nonneg`, every such matrix satisfies $p^T Q_\sigma p = \sum_r d_r (v_r \cdot p)^2 \ge 0$ for all conditional flag-density vectors $p$.
2. **`15` linear multiplier groups (`3,421` multipliers):** Each multiplies a valid half/regularity constraint $(N - \kappa^* D)$ on $k$ roots and $d$ polynomial roles by a nonnegative rational weight $\lambda_i \ge 0$ on a rooted flag of $a = m'$ extra vertices ($k + d + a \le 8$).
3. **`13` localiser blocks (`11` constraint-weighted squares plus `C_sq` and `N_sq`):** Each multiplies a valid constraint $(N - \kappa^* D)$ by a positive semidefinite quadratic form $p^T Q p \ge 0$ on two disjoint extra flag sets of size $a$ ($k + d + 2a \le 8$).

For any unordered non-adjacent pair $p = \{u, w\}$ in a decorated $8$-vertex host $H$, sum all `C`-side multiplier and localiser contributions over both ordered rootings $(u, w)$ and $(w, u)$ into $C_p(H)$, and all `N`-side contributions into $N_p(H)$. Because the base graph assigns a single coherent colour (`C` or `N`) to $p$ shared across every term rooted at $p$, the actual contribution selected at $p$ is either $C_p(H)$ or $N_p(H)$, which is bounded above by $\max(C_p(H), N_p(H))$ regardless of sign (Lean theorem `coherent_pair_bucket_max_dominance`). Summing the uncoloured base contributions and $\sum_p \max(C_p(H), N_p(H))$ over all unordered non-adjacent pairs defines the uncoloured host total $T(H)$.

### 3.2 Exact Sampling Denominators and Graph/Flag Completeness

In any triangle-free decorated graph with at least $8$ vertices, sampling an ordered injective $8$-tuple uniformly at random induces one of the `410` isomorphism classes of $8$-vertex triangle-free graphs, and uniformly sampling any smaller root-and-extra pattern from that $8$-tuple has the same marginal distribution as direct injective sampling from the host graph. The exact counting denominators at level $N = 8$ are

$$\text{square: }(8)_k \binom{8-k}{a}\binom{8-k-a}{a}, \qquad \text{multiplier: } 4\,\operatorname{fact}(d)\,(8)_k \binom{8-k}{d}\binom{8-k-d}{a},$$

$$\text{localiser: } 4\,\operatorname{fact}(d)\,(8)_k \binom{8-k}{d}\binom{8-k-d}{a}\binom{8-k-d-a}{a},$$

where the factor $4\,\operatorname{fact}(d)$ accounts for the integer scaling of $4N, 4D$ and the sum over all $\operatorname{fact}(d)$ role permutations (all `20` occurring arity denominators are certified positive and exact in Lean theorem `sampling_denominators_and_census_cert`).

Completeness of the `410`-host enumeration follows by induction on vertex order $m = 0, \dots, 8$: deleting vertex $m$ from any $(m+1)$-vertex triangle-free graph leaves an $m$-vertex triangle-free graph (isomorphic to a retained representative) together with an independent neighbourhood for the deleted vertex. Extending every retained representative by every independent subset and discarding a candidate only after finding an explicit adjacency-preserving bijection preserves at least one representative of every isomorphism class, reproducing the exact OEIS `A006785` counts `1, 1, 2, 3, 7, 14, 38, 107, 410`. Similarly, expanding each supplied flag family by all permutations of its extra vertices partitions the exhaustively generated labelled extension universe (`57` families, `229,766` labelled graphs) without omission or duplication.

### 3.3 Explicit Finite Blow-Up Contradiction (No Graphons Needed)

Let $-\varepsilon = \max_{H} T(H)$ over the `410` hosts. Stage 2 confirms $\varepsilon = 15162574515000158283235844852570943 / (7 \times 10^{41}) > 0$. By `Erdos128Certified.weighted_host_average_strictly_negative`, for every decorated triangle-free graph on at least $8$ vertices, the injective $8$-tuple expectation of the selected certificate expression satisfies $E_{\mathrm{inj}} \le -\varepsilon < 0$.

Apply this bound to the balanced $t$-fold blow-up $G(t)$ of $G$ (on $nt \ge 8$ vertices), where each unordered clone pair inherits its `C`/`N` colour from the neighbourhood union of its base vertices. In particular, any degenerate root pair mapping to the same base vertex $v$ (either the same clone repeated or two distinct clones of $v$) has common neighbourhood union $N(v)$ of measure $s = d_v < 1/2$ under the sub-half degree contradiction and therefore receives colour `N`, so `N_pad`, `N_reg`, and `N_sq` are the valid constraints at every degenerate root pair. Note that $G(t)$ is triangle-free and clones of the same base vertex are non-adjacent; thus every $8$-tuple of clones (including non-injective $8$-tuples with repeated clones) induces a well-defined triangle-free evaluation, so the decorated certificate expression $X$ is well-defined on all $(nt)^8$ with-replacement $8$-tuples. Compare:
- **With-replacement sampling** of $8$ clone positions: base vertices are drawn independently and uniformly from $V(G)$, so each term's expectation equals the product of its conditional flag densities and polynomial integrals on $G$, which is nonnegative by Section 2.2 and SOS PSD; hence $E_{\mathrm{wr}} = \mathbb{E}[X] \ge 0$.
- **Injective sampling** of $8$ distinct clone positions: conditioning on no repeated clone gives $E_{\mathrm{inj}} = \mathbb{E}[X \mid \text{inj}] \le -\varepsilon$.

For each polynomial specification, let $L_N, L_D$ be the sums of absolute values of the integer coefficients in $4N, 4D$. Since every Boolean indicator, half feature $1 - 2X$, and edge indicator has absolute value at most $1$, the finite rational constant

$$M = \sum_{\text{blocks}} \sum_{i,j} |Q_{ij}| + \sum_{\text{mult}} \left(\sum_i \lambda_i\right)\frac{L_N + \kappa^* L_D}{4} + \sum_{\text{loc}} \left(\sum_{i,j} |Q_{ij}|\right)\frac{L_N + \kappa^* L_D}{4}$$

bounds $|X| \le M$ pointwise on every with-replacement $8$-tuple (injective or non-injective). The probability $p_{\mathrm{coll}}$ that an $8$-tuple drawn with replacement from $nt$ clones has a collision is at most $\binom{8}{2}/(nt) = 28/(nt)$. Conditioning on the collision event yields $E_{\mathrm{wr}} - E_{\mathrm{inj}} = p_{\mathrm{coll}}\bigl(\mathbb{E}[X \mid \text{coll}] - E_{\mathrm{inj}}\bigr)$ and hence $|E_{\mathrm{wr}} - E_{\mathrm{inj}}| \le 2 M p_{\mathrm{coll}} \le 56 M / (nt)$. Choosing any positive integer $t > 56 M / (n\varepsilon)$ with $nt \ge 8$ gives $nt(E_{\mathrm{wr}} - E_{\mathrm{inj}}) \le 56 M < nt\varepsilon$, contradicting `Erdos128Certified.finite_blowup_collision_contradiction`. Therefore $B(G) \le 253/10000$ for every finite triangle-free graph $G$ (including $n < 8$).

### 3.4 Rational Pipage Rounding and Odd-Order Downward Drop

Let $x \in [0, 1]^n$ minimize the fractional edge sum $\Phi(x) = \sum_{ij \in E(G)} x_i x_j$ subject to $\sum_i x_i = n/2$, so $\Phi(x) \le (253/10000)n^2$. Whenever two distinct coordinates $x_i, x_j$ lie strictly in $(0, 1)$, vary them as $(x_i + z, x_j - z)$ on the compact interval $[z_{\min}, z_{\max}]$ keeping both in $[0, 1]$ ($z_{\min} < 0 < z_{\max}$). The objective increment is $\Delta(z) = L z - w_{ij} z^2$ where $w_{ij} = W(i, j) \in \{0, 1\}$, which is concave. By `Erdos128Certified.pipage_concavity_and_odd_downward_rounding`, at least one endpoint satisfies $\Delta(z) \le 0$ and moves at least one coordinate to $\{0, 1\}$ without increasing $\Phi$.

Repeating until fewer than two fractional coordinates remain leaves:
- if $n$ is even, zero fractional coordinates (since $\sum x_i = n/2 \in \mathbb{Z}$), giving an exact subset of $n/2 = \lfloor n/2 \rfloor$ vertices spanning at most $(253/10000)n^2$ edges;
- if $n$ is odd, exactly one fractional coordinate equal to $1/2$. Setting that coordinate to $0$ removes $\frac{1}{2}\sum_{j \sim k} x_j \ge 0$ from $\Phi$, never increasing the edge count, and produces an exact subset of $(n - 1)/2 = \lfloor n/2 \rfloor$ vertices spanning at most $(253/10000)n^2$ edges.

Upward rounding on odd $n$ is genuinely invalid: on $C_5$, the fractional half $(1, 0, 1, 0, 1/2)$ has mass $5/2$ and spans $1/2 \le 253/400$ edges; downward rounding yields a $2$-vertex independent set ($0 \le 253/400$ edges), whereas every $3$-vertex subset of $C_5$ spans at least $1 > 253/400$ edge (verified exhaustively in both Lean and Python Stage 2).

---

## 4. Exact Level-8 Certificate Verification Results (`COMPUTED`)

All exact certificate checks execute offline from `data/cert_full_0253.json` (SHA-256 `d832965c232e40e2001afddd3d4a7fd6641cae86c4c65becd6bd71e76d3045a8`, `3,111,369` bytes) using pure Python 3 arbitrary-precision integers and `fractions.Fraction` (`scripts/verify_bundle.py`). Every rational weight $d_r$, vector entry $v_{r,i}$, and multiplier $\lambda_i$ in `data/cert_full_0253.json` has a denominator dividing $10^{12}$, so multiplying $d_r$ and $v_r$ by $10^{12}$ yields exact integer matrices $10^{36} Q = \sum_r D_r V_r V_r^T$ with strictly positive integers $D_r > 0$.

| Quantity | Exact Verified Outcome (`COMPUTED`) |
|---|---|
| Target sparse-half constant $\beta^*$ | `253/10000` (`0.0253`) |
| Ordered-edge threshold $\kappa^* = 2\beta^*$ | `253/5000` (`0.0506`) |
| Certificate file SHA-256 (`data/cert_full_0253.json`) | `d832965c232e40e2001afddd3d4a7fd6641cae86c4c65becd6bd71e76d3045a8` |
| Triangle-free census counts (orders $0$ through $8$) | `1, 1, 2, 3, 7, 14, 38, 107, 410` (OEIS `A006785`) |
| Uncoloured square blocks (root orders $k = 0, 2, 4, 6$) | `48` (`1 + 2 + 7 + 38`, exact bijective root coverage) |
| Linear multiplier groups / nonnegative multipliers | `15` groups / `3,421` multipliers (all $> 0$, denominators $\mid 10^{12}$) |
| Localiser blocks (including `C_sq`, `N_sq`) | `13` |
| Total PSD matrices verified by exact integer SOS ($D_r > 0$) | `61/61` (`1,885/1,885` strictly positive rational weights $d_r > 0$) |
| Live exact Bareiss elimination (default mode, $\dim \le 81$) | `59/61` matrices (`1,598` positive pivots, `0` zero, `0` negative, `508,698` exact divisions) |
| Full exact Bareiss elimination (`--bareiss-all-61` / archival audit) | `61/61` matrices (`1,885` positive pivots, `0` zero, `0` negative, `1,654,689` exact divisions) |
| Exhaustively partitioned rooted flag families / labelled graphs | `57` families / `229,766` labelled triangle-free extensions |
| Complete direct eight-vertex hosts evaluated | `410/410` strictly negative (`0` nonnegative host totals) |
| Exact maximum host total (census host index `61`) | `-15162574515000158283235844852570943 / 700000000000000000000000000000000000000000` ($\approx -2.166082073571451 \times 10^{-8}$) |
| Weighted-half polynomial identity checks (`C5`, `C7`, `C8`, weighted `C7`) | `819/819` exact matches (`216` boundary checks at $s = 1/2$, `0` failures) |
| Standalone zero-Mathlib Lean `4.34.1` replay (`trustLevel = 0`) | `172` constants, `12/12` pinned theorem types, `41/41` pinned helpers, `0 Classical.choice` |

Notice the tight numerical margin: the worst host total is approximately $-2.166 \times 10^{-8}$, which is why exact arbitrary-precision integer and rational arithmetic (with zero floating-point rounding anywhere in the verification path) is essential.

---

## 5. Adversarial Controls, Tamper Detection, and Offline Replay (`COMPUTED`)

To confirm that every verification stage fails closed on mathematical or structural faults rather than passing tautologically, `scripts/verify_bundle.py` embeds `10` isolated `python -O -I` planted negative controls (`NC1`–`NC10`) and `lean/Erdos128Certified_planted_fail.lean` embeds `6` standalone planted Lean `4.34.1` negative controls (`PL1`–`PL6`):

| Control ID | Layer | Planted Mathematical / Structural Mutation | Expected & Verified Failure Mechanism |
|---|---|---|---|
| `NC1` | Python Stage 1 | Mutate reconstructed `block-0` Gram entry $Q_{0,0}$ to $-1$ | Rejected by exact `bareiss_psd` (`PSD negative pivot`, exit `1`) |
| `NC2` | Python Stage 1 | Flip one SOS weight in `block-0` to $d_0 = -1/500000000000$ | Rejected by `assemble_sos_matrix` (`non-positive SOS weight`, exit `1`) |
| `NC3` | Python Stage 2 | Drop required $k = 2$ non-edge block (`block-1`) | Fresh host `1` evaluation turns strictly positive (`1693247774555213137968964302507832991/560000000000000000000000000000000000000000 > 0`, exit `1`) |
| `NC4` | Python Stage 2 | Lower claimed threshold to $\beta = 252/10000$ ($\kappa = 252/5000$) | Direct evaluation of worst host `61` turns strictly positive (exit `1`) |
| `NC5` | Python Stage 1 | Corrupt pair branch label on `C_shr_u` from `C` to `N` | Rejected by half-spec branch validation (exit `1`) |
| `NC6` | Python Stage 2 | Apply upward rounding ($\lceil 5/2 \rceil = 3$) on $C_5$ | Rejected on both cardinality (`3 ≠ 2`) and edge bound (`1 > 253/400`, exit `1`) |
| `NC7` | Python Stage 0 | Simulate single-byte mutation of `data/cert_full_0253.json` | Rejected by `SHA256SUMS.txt` digest mismatch (exit `1`) |
| `NC8` | Python Stage 3 | Mutate claimed constant `253/10000` to `252/10000` in `MANUSCRIPT.md` | Rejected by Stage 3 manuscript parity check (exit `1`) |
| `NC9` | Python Stage 3 | Inject false `"zero Quot.sound"` claim into `lean/Erdos128Certified.lean` header | Rejected by Stage 3 Lean header axiom parity check (exit `1`) |
| `NC10` | Python Stage 3 | Mutate stated Clebsch gap fraction `149/80000` to `148/80000` in the `threshold_chain_and_gaps` table row of `MANUSCRIPT.md` | Rejected by Stage 3 exact-rational row parity check (exit `1`) |
| `PL1`–`PL6` | Lean Stage 5 | Six false Lean claims: `253/10000 <= 1/50`; wrong pipage quadratic sign; $C_5$ upward rounding; incoherent pair-bucket merge; negative `sosEval` weight; nonnegative worst-host numerator | All `6/6` individually refuted by kernel `decide` (`Tactic decide proved that the proposition ... is false`, exit `1`) |

**Offline Verification Commands** (from inside the unpacked `gcy-erdos128-0253-v1/` directory; writes `0` bytes inside the unpacked tree):

```bash
# Full exact-stdlib + Lean 4.34.1 verification (default)
python -O -I scripts/verify_bundle.py

# Explicit pure-Python exact-stdlib mode without Lean
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Explicit Lean 4.34.1 binary path (works with stripped PATH; fails closed if invalid)
python -O -I scripts/verify_bundle.py --lean /path/to/lean

# Optional: also run Bareiss strict-PD elimination on block-4 (110x110) and block-3 (177x177)
python -O -I scripts/verify_bundle.py --bareiss-all-61
```

---

## 6. Credits and References (Shoulders of Giants)

Being cited below acknowledges prior mathematical work and does not imply endorsement or review of this deposit by any cited author.

- [1] P. Erdős, R. J. Faudree, C. C. Rousseau, and R. H. Schelp, *A local density condition for triangles*, Discrete Mathematics **127** (1994), 153–161.
- [2] M. Krivelevich, *On the edge distribution of triangle-free graphs*, Journal of Combinatorial Theory, Series B **63** (1995), 245–260.
- [3] P. Keevash and B. Sudakov, *Sparse halves in triangle-free graphs*, Journal of Combinatorial Theory, Series B **96** (2006), 614–620.
- [4] S. Norin and L. Yepremyan, *Sparse halves in dense triangle-free graphs*, Journal of Combinatorial Theory, Series B **115** (2015), 1–25 (`arXiv:1311.5818`).
- [5] W. Bedenknecht, G. O. Mota, C. Reiher, and M. Schacht, *On the local density problem for graphs of given odd-girth*, preprint (2016), `arXiv:1609.05712`.
- [6] J. Balogh, F. C. Clemen, and B. Lidický, *Max cuts in triangle-free graphs*, EUROCOMB 2021 extended abstract (2021), `arXiv:2103.14179`.
- [7] J. Balogh, F. C. Clemen, and B. Lidický, *10 problems for partitions of triangle-free graphs*, European Journal of Combinatorics (2023), DOI `10.1016/j.ejc.2023.103841` (`arXiv:2203.15764`).
- [8] A. A. Razborov, *Flag algebras*, Journal of Symbolic Logic **72** (2007), 1239–1282.
- [9] A. A. Razborov, *More about sparse halves in triangle-free graphs*, Sbornik: Mathematics **213** (2022), 109–128, DOI `10.1070/SM9615` (`arXiv:2104.09406`).
- [10] A. Sarid, *Sparse halves in triangle-free graphs: a bound of 131/5000*, unrefereed preprint and repository `https://github.com/aimir/erdos-128-sparse-halves` (commit `ba85f319ebb33ec2194ef4c2929a12916329e1e7`, 3 August 2026 UTC, including `lean/Erdos128/ModuloBCL.lean`; proof-claim entry at `https://www.erdosproblems.com/forum/thread/128/proof-claims`, August 2026), conditional on [6].
- [11] Cormundus, *Erdős 128 strongly regular graph census*, `https://github.com/cormundus/erdos-128-census` (commit `9840a63fe987`, 26 July 2026 UTC).
- [12] chy4pro, *Independent re-derivation of strongly regular graph sparse halves*, `https://github.com/chy4pro/erdos-128-sparse-halves` (commit `34cf5d8978ab`, 25 September 2026 UTC).
- [13] B. Borchers, *CSDP, a C library for semidefinite programming*, Optimization Methods and Software **11** (1999), 613–623 (numerical solver used to locate an initial floating-point certificate; not needed to verify this exact rational bundle).
- [14] T. Bloom, *Erdős Problems: Problem #128*, `https://www.erdosproblems.com/128`.
- [15] The Formal Conjectures Authors, *Formal Conjectures: Erdős Problem #128*, Lean 4 statement of the sharp `1/50` conjecture (2026).
- [16] OEIS Foundation Inc., *Sequence A006785: Number of triangle-free graphs on $n$ unlabelled nodes* (`1, 1, 2, 3, 7, 14, 38, 107, 410, ...`).
- [17] I. Buczek, A. Grzesik, and P. Kuc, *Seeking the dense half in $K_4$-free graphs*, preprint (November 2026), `https://arxiv.org/abs/2611.07082` (cites Razborov's `27/1024` as the best published sparse-half bound for triangle-free graphs).
