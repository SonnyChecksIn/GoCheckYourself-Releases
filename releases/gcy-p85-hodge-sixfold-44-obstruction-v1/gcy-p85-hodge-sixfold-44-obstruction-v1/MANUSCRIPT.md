# Certified Unrestricted-Integer Length Lower Bounds Within Linear-Plus-Standard Relations for Fermat Sixfold Hodge Characters xi_44, xi_51, xi_52, and xi_68

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p85-hodge-sixfold-44-obstruction-v1`
- **Companion Deposits:** Continues `gcy-p83-hodge-fermat-110-conic-bundle-v1` (`10.5281/zenodo.24655137`, Concept DOI `10.5281/zenodo.24655136`), `gcy-p82-hodge-fermat-70-140-uniruled-v1` (`10.5281/zenodo.24653022`, Concept DOI `10.5281/zenodo.24653021`), `gcy-p80-hodge-even-fermat-v1` (`10.5281/zenodo.24641541`, Concept DOI `10.5281/zenodo.24641540`), and `gcy-p74-hodge-fermat-delsarte-cm-v1` (`10.5281/zenodo.24633821`, Concept DOI `10.5281/zenodo.24633820`) [16]
- **Verification Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report URL:** `https://gocheckyourself.org/reports/gcy-p85-hodge-sixfold-44-obstruction-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **AMS / MSC Classification:** Primary `14C30`; Secondary `14J70`, `11G15`, `90C10`, `03B35`

---

## Abstract

Miranda, Movasati, Rufino, and Villaflor (`arXiv:2609.27301v2`, 26 September 2026) [15] establish the Hodge Conjecture for Fermat varieties of degree $d < 65$ outside $d \in \{44, 51, 52\}$ (Theorem 4.4) and **suggest, based on Table 3 (Remark 4.15)**, that the Hodge Conjecture for Fermat sixfolds $X_d^6 \subset \mathbb{P}^7$ holds if and only if the four exceptional characters $\xi_{44}, \xi_{51}, \xi_{52}, \xi_{68}$ are algebraic, identifying $X_{44}^6$ as the smallest degree and smallest dimension Fermat hypersurface whose Hodge Conjecture status remains `OPEN` (conditional on Su-Jeong Kang 2016 [10] closing all Fermat fourfolds). By **Proposition 4.3** of [15], any Hodge character $\alpha \in B_d$ admitting a decomposition of geometric length $\mathscr{L}(\alpha) \le 6$ yields algebraicity on all higher-dimensional Fermat varieties of degree $d$. Using a bounded-box MILP formulation (`x in {-1, 0, 1}^k`, `Ax <= v` via `SciPy` `milp` / `HiGHS` in **Section 4.4** of [15]), Miranda, Movasati, Rufino, and Villaflor found upper representatives of length `7, 10, 7, 10` at base level $d = q$ (`7, 7, 7, 8` at low multiples), while noting in **Remark 4.12** that *"to obtain lower bounds for the lengths is a quite hard problem."*

Working directly in the signed $D_d$-quotient $\mathbb{Z}^K \cong R_d / D_d$ ($K = \lfloor (d - 1)/2 \rfloor$) over the **full generated relation lattice** $L_d := (D_d + \widetilde{S}_d) / D_d$ with **completely unrestricted integer coefficients** $z \in \mathbb{Z}^r$:

1. **Exact Farkas Lower-Bound Certificates Answering Remark 4.12 Within $D_d + \widetilde{S}_d$ (`PROVED`):** Standalone zero-Mathlib Lean `4.34.1` (`trustLevel = 0`, `0 Classical.choice`, `1241` kernel constants, `55` pinned targets, `256` pinned local helpers) certifies exact unrestricted-integer global minima $\ell_{2, d}(\xi_q) \ge 7$ across all `15` base and low-lift target levels: **`7`** on all `5` levels of `q = 44` (`d = 44, 88, 132, 176, 220`); **`10, 7, 10, 7`** on `q = 51` (`d = 51, 102, 153, 204`); **`7, 7, 7`** on `q = 52` (`d = 52, 104, 156`); and **`10, 10, 8`** on `q = 68` (`d = 68, 136, 204`, strictly improving a heuristic CVP estimate of `9` at `d = 204` down to `8`). Each target theorem establishes the unrestricted-integer lower bound over the true generator matrix $G_d$, an explicit achieved minimum witness, $2\xi_d \in L_d$, and exact basis equivalence with an LLL-reduced [17] basis matrix $H_d$.
2. **Higher-Multiple Upper Witnesses Through $d = 1320$ (`COMPUTED`), Solver-Reported Non-Lean Lower Bounds (`SOLVER-REPORTED`), and Exhaustive Short-Tuple Span (`COMPUTED`):** Across `29` non-Lean higher-`k` and deep-`44` levels (`30` stored rows up to $d = 1320$, sharing `(68, 204)` with the `15` Lean-certified targets to cover `44` distinct `(q, d)` levels total), exact pure-Python HNF replay confirms the `best_rep_tuple` upper witnesses (`rep - xi_d in L_d`, lengths `{7, 8, 10}`) and $2\xi_d \in L_d$ (`COMPUTED`), while the accompanying `>= 7, 8, 10` lower bounds are **solver-reported (`SOLVER-REPORTED`, not replayed)** from `SciPy 1.18.1` (`scipy.optimize.milp` / `HiGHS 1.12.0`). On `18` exhaustively enumerated pairs (`44/44..264`, `51/51..255`, `52/52..208`, `68/68..204`), enumerating `100%` of length-`4` and length-`6` Hodge tuples $T_{\le 6}(d)$ establishes $\operatorname{rank}_{\mathbb{Z}}(T_{\le 6}(d) + L_d) = \operatorname{rank}_{\mathbb{Z}}(L_d)$ and $\xi_q^{(d)} \notin \operatorname{span}_{\mathbb{Z}}(T_{\le 6}(d) \cup L_d)$ with minimal mod-`2` dual cocycles (`COMPUTED`).
3. **All-Quantified Modular, Parity, and $M_{11}(k)$ Tower Laws (`PROVED`):** Standalone Lean `4.34.1` theorems prove for **all** integer coefficient vectors that $\ell_{2, q}(\xi_q) \ge 7$ (`q = 44, 52`), $\ell_{2, 51}(\xi_{51}) \ge 10$, and $\ell_{2, 68}(\xi_{68}) \ge 8$ within $D_q + \widetilde{S}_q$, and prove for **all** $k \ge 1$ that the `5`-coordinate binary invariant $M_{11}(k)$ evaluates to $1 \pmod 2$ on $\xi_{44}^{(44k)}$ while annihilating $D_{44k}$, $s_2$, $s_{11}$ ($11 \nmid k$), and every top-level $s_p$ at level $44k$ whenever $p \mid k$ ($p \ge 2$) and $11 \nmid p$ modulo `2` (`COMPUTED` on the full generated lattice $L_{44k}$ for `k = 1..14`, failing on $s_{11}$ at `k = 11` as predicted where `SciPy/HiGHS` MILP reports `7`, `SOLVER-REPORTED`, with no Farkas tree shipped at `d = 484`).
4. **Honest Archival Predictions Log (`P1c` `FALSIFIED`) and Strictly `OPEN` Geometric Boundaries:** An offline study predictions log (`data/study_predictions_archive.json`, marked `external_timestamp_authority: false`) records prediction `P1c` (expecting unrestricted integers to reduce `q = 68, d = 68` from `10` to `8` or `9`) as explicitly **`FALSIFIED`** by the certified `18`-leaf optimum **`10`**. Crucially, **every length lower bound in this deposit is strictly relative to $D_d + \widetilde{S}_d$ (and $\operatorname{span}_{\mathbb{Z}}(T_{\le 6}(d) \cup L_d)$ on the `18` pairs)**; unknown geometric cycles outside $D_d + \widetilde{S}_d$ remain open, so $X_{44}^6, X_{51}^6, X_{52}^6, X_{68}^6$ and the general Clay Hodge Conjecture [1], [2] remain strictly **`OPEN`**.

---

## 1. Scope, Evidence Taxonomy, Root Integrity Anchor, and Formal-to-Informal Bridge

### 1.1 Evidence Taxonomy

Every claim in this deposit is tagged strictly by the verification boundary supporting it:

- **`PROVED`:** Established unconditionally inside standalone zero-Mathlib Lean `4.34.1` (`lean/HodgeSixfold44Certified.lean`, replayed via `lean/CheckReplay.lean` using `Lean.Kernel.Environment.replay` at **`trustLevel = 0`**, `1241` kernel constants, `55` pinned `DECL_TYPE` target theorems [`53` with axiom footprint `(propext, Quot.sound)` and `2` empty axiom set `()`], `256` pinned transitive `LOCAL_DECL` helper definitions, `0 Classical.choice`, `0 sorry`, `0 admit`, `0 native_decide`, `-DwarningAsError=true`, and `11 / 11` planted Lean negative controls individually refuted by kernel `decide`).
- **`COMPUTED`:** Recomputed deterministically from scratch by the zero-assert pure-Python 3 standard library verifier `scripts/verify_bundle.py` (`0` third-party packages, `0` AST `assert` statements, safe under `python -B -O -I`, `zero_write = True`, `15 / 15` isolated planted Python negative controls rejected) over exact integer/HNF/nullspace arithmetic archived in `data/` (`5` SHA-256-pinned JSON files).
- **`SOLVER-REPORTED (not replayed)`:** Numerical primal-dual MILP bounds produced by an external floating-point solver (`scipy.optimize.milp` in `SciPy 1.18.1` calling `HiGHS 1.12.0`, git hash `4f96ee8`) on the **`29` non-Lean higher-`k` and deep-`44` levels** (`d = 208..1320`, excluding the Lean-certified `(68, 204)` overlap). While `scripts/verify_bundle.py` recomputes every `best_rep_tuple` upper witness (`rep - xi_d in L_d`) and `2*xi_d in L_d` from scratch in exact integer HNF (`COMPUTED`), the `29` non-Lean lower bounds (`>= 7, 8, 10`) are neither re-executed by HiGHS nor backed by integer Farkas certificates inside the verifier.
- **`CITED`:** Prior mathematical theorems, definitions, heuristic suggestions, and references attributed strictly to their original authors (`[1]`–`[17]`).
- **`CONDITIONAL`:** Geometric or dimension-reduction implications obtained by combining our `PROVED` / `COMPUTED` invariants inside $D_d + \widetilde{S}_d$ with explicitly `CITED` results (`[3]`, `[5]`–`[10]`, `[15]`, `[16]`).
- **`KILLED`:** Either a refuted study prediction (`P1c` `FALSIFIED` at `q = 68, d = 68`) or a length-$\le 6$ closure route within the tested $D_d + \widetilde{S}_d$ (and $T_{\le 6}(d)$) subspaces.
- **`OPEN`:** Any mathematical question lying outside the $D_d + \widetilde{S}_d$ relation span or untested degrees, including whether genuine non-standard geometric cycles exist on $X_{44}^6, X_{51}^6, X_{52}^6, X_{68}^6$ and the general Hodge Conjecture [1], [2].

### 1.2 Root Cryptographic Integrity Anchor

The published archive SHA-256 digest of `gcy-p85-hodge-sixfold-44-obstruction-v1.zip` is the **root cryptographic integrity anchor** for this deposit. All sealed archive members (`29 / 29` payload entries including `MANIFEST.json`, plus `SHA256SUMS.txt` itself = `30` files total across `3` directories `data/`, `lean/`, `scripts/`) are verified 1-to-1 offline by `scripts/verify_bundle.py` with `0` bytes modified or written inside the unpacked directory.

### 1.3 Formal-to-Informal Bridge and Non-Goals

Lean `4.34.1` (`lean/HodgeSixfold44Certified.lean`) formalizes the exact finite-dimensional $\mathbb{Z}$-lattice arithmetic, integer Farkas branch-and-bound soundness (`farkas_tree_sound`, `checkSpTree_sound`, `sp_gens_farkas_lower_bound`), sparse basis-equivalence soundness (`basis_equiv_sound`, `checkSCTree_sound`, `checkSparseGens_basis_sound`), all-$\mathbb{Z}$ base modular/parity lower bounds, and the all-$k$ $M_{11}(k)$ generator-family identities. It does **not** formalize complex algebraic geometry (Lefschetz `(1,1)`, Shioda–Katsura cohomology decomposition, Kubert–Aoki `2`-torsion, or Kang's fourfold theorem), nor does any Lean theorem here quantify over unknown algebraic cycles outside $D_d + \widetilde{S}_d$. LLL reduction [17] is used solely as a heuristic preprocessor to generate compact basis matrices `H_lll`; every theorem and Python verification proves $H_d \mathbb{Z}^r = G_d \mathbb{Z}^m$ unconditionally via exact integer matrices $U$ and $C$.

| Layer / Result | `PROVED` (Lean `4.34.1`, `trustLevel = 0`) | `COMPUTED` (Pure-Python 3 Stdlib Replay) vs `SOLVER-REPORTED` | Mathematical Meaning, Scope & Non-Goals |
|---|---|---|---|
| **Phase 0 MMRV Calibration** (`Section 2`) | `10` calibration LLL [17] theorems `calib_q12_d12_verified` .. `calib_q57_d114_verified`; `shioda_in_B_base_all_verified` (`[]`). | **`COMPUTED`:** `-sum tau_d` recurrence (`16/16` $q \le 69$ in $\mathcal{Q}$), `d = 6` generator matrix, `23/23` Table 1/3 matches, `17/17` reps, `4/4` composites `{24, 36, 40, 60}`, `10/10` HNF basis checks. | Matches `arXiv:2609.27301v2` [15] (**Definition 4.8**, eq. `(24)`, **Proposition 4.2**, **Section 4.4**) with the outer minus sign (`Section 2.1`) and reproduces `23/23` reference bounds before testing unrestricted $\mathbb{Z}$. |
| **15 Base & Low-Lift Target Bounds** (`Section 3.1`) | `15` theorems `target_q44_d44_certified` .. `target_q68_d204_certified`, backed by `basis_equiv_sound`, `farkas_tree_sound`, `checkSpTree_sound`, `checkSCTree_sound`, `sp_gens_farkas_lower_bound`, `sp_witness_upper_bound_splitT`, `sp_two_xi_in_span_splitT`, and `xi44_lift_consistency_verified` (`[]`). | **`COMPUTED`:** From-scratch rebuild of generator matrix $G_d$, `U * G_d == H_lll`, `C * H_lll == G_d`, witness check `opt_ell >= 7`, `2*xi_d in L_d`, and exact integer Farkas B&B verification on all `15` targets. | **Strictly scoped (`W-1`):** proves exact unrestricted-$\mathbb{Z}$ $\ell_{2, d}(\xi_q) \in \{7, 8, 10\}$ **within $D_d + \widetilde{S}_d$** (`15` levels). Does **not** prove geometric impossibility outside $D_d + \widetilde{S}_d$. |
| **29 Non-Lean Higher-`k` & Deep-44 Levels (`44` Total)** (`Section 3.2`) | None; lower bound **`SOLVER-REPORTED`** (only `(68, 204)` overlaps the `15` Lean target theorems; `M_{11}` covers only mod-`2` parity separation on listed families, not length `>= 7`). | **`COMPUTED`:** HNF($G_d$), `best_rep_tuple` in $B_d$, `best_rep - xi_d in L_d`, and `2*xi_d in L_d` across all `30` stored rows up to `d = 1320`. **`SOLVER-REPORTED`:** `>= 7, 8, 10` lower bounds from `SciPy 1.18.1` / `HiGHS 1.12.0` (`4f96ee8`, not replayed; no Farkas trees shipped). | Records upper-bound witnesses up to `d = 1320` (`COMPUTED`) paired with `SciPy/HiGHS` global optimal dual reports (`SOLVER-REPORTED`, with raw floating-point bounds `Section 3.2`). |
| **Base Modular / Parity Lower Bounds** (`Section 4.1`) | `base_chi4_t1_lb7_sound`, `base_chi3_parity_lb10_sound`, `base_chi4_lb8_sound` + concrete instances `base_algebraic_q44_lb7`, `base_algebraic_q52_lb7`, `base_algebraic_q51_lb10`, `base_algebraic_q68_lb8`. | **`COMPUTED`:** Verified on exact rebuilt $G_q$ and $\xi_q$ vectors at base degrees `44, 51, 52, 68`. | Proves base-degree lower bounds for **all** integer coefficient vectors in $L_q$ (giving exact `7, 10, 7`, and `>= 8` where exact B&B closes `10` on `q = 68`). |
| **All-$k$ $M_{11}(k)$ Tower Law** (`Section 4.2`) | `m11_xi44_lift_odd_all_k`, `m11_annihilates_D_all_k`, `m11_annihilates_s2_all_k`, `m11_annihilates_s11_all_k` ($11 \nmid k$), `m11_annihilates_sp_all_k` (every $p \mid k$, $p \ge 2$, $11 \nmid p$). | **`COMPUTED`:** Exhaustive check of `M_{11}(k)` against the **full** generated lattice $L_{44k}$ (including proper-divisor lifts) for `k = 1..14` (`1..10, 12..14` vanish mod `2`; `k = 11` fails on $s_{11}$ as predicted). | **Strictly scoped (`W-2`):** Lean proves annihilation on $D_{44k}$, $s_2$, $s_{11}$ ($11 \nmid k$), and every top-level $s_p$ at level $44k$ with $p \mid k$, $11 \nmid p$; proper-divisor lifts in $L_{44k}$ are `COMPUTED` for `k = 1..14`. |
| **Exhaustive $T_{\le 6}(d)$ Span Extension** (`Section 4.3`) | Kernel-free arithmetic foundation via `L_d`; $T_{\le 6}(d)$ enumeration runs in Python. | **`COMPUTED`:** Exhaustive `100%` enumeration of $T_4(d) \cup T_6(d)$ on `18` pairs, exact integer nullspace rank invariance `rank_L == rank_T6_plus_L`, dual mod-`M` and minimal mod-`2` cocycles. | Closes any cycle construction using `D_d + tilde{S}_d` plus arbitrary short Hodge tuples of length `<= 6` on the `18` checked `(q, d)` pairs (`44/44..264`, `51/51..255`, `52/52..208`, `68/68..204`). |

### 1.4 Explicitly `OPEN` Non-Goals and Walls

1. **Geometric Hodge Status of $X_{44}^6, X_{51}^6, X_{52}^6, X_{68}^6$ Remains `OPEN` (`W-1`):** Proving $\ell_{2, d}(\xi_q) \ge 7$ inside $D_d + \widetilde{S}_d$ (and $\operatorname{span}_{\mathbb{Z}}(T_{\le 6}(d) \cup L_d)$ on `18` tested pairs) does **not** establish an unconditional geometric length lower bound outside $D_d + \widetilde{S}_d$ or imply failure of the Hodge Conjecture on $X_q^6$. Any genuine algebraic cycle not contained in $D_d + \widetilde{S}_d$ (for example, non-standard geometric cycles or an arbitrary lift multiple) remains open.
2. **Full Generated Lattice $L_{44k}$ for General All-$k$ Proper-Divisor Lifts (`W-2`):** While `m11_annihilates_*` covers $D_{44k}$, $s_2$, $s_{11}$ ($11 \nmid k$), and every top-level $s_p$ ($p \mid k, 11 \nmid p$), proving unconditionally in Lean that every lifted proper-divisor generator $s_{p, i}^{(44k/d_0)}$ vanishes under $M_{11}(k)$ for every $11 \nmid k$ (beyond our `COMPUTED` verification for `k = 1..14`) remains **`OPEN`**.
3. **Farkas Trees Above `d = 204` (`29` Non-Lean Levels):** Replacing the `29` `SOLVER-REPORTED` `SciPy/HiGHS` lower bounds (up to `d = 1320`, including `d = 484`) with exact integer Farkas trees or Lean kernel theorems remains **`OPEN`**.
4. **General Clay Millennium Hodge Conjecture (`OPEN`):** Smooth projective complex varieties in arbitrary dimension remain open [1], [2].

---

## 2. Mathematical Formulation and Phase 0 Calibration Against `arXiv:2609.27301v2` (`COMPUTED` + `PROVED`)

Let $d \ge 4$ and let $X_d^n = \{ \sum_{j=0}^{n+1} x_j^d = 0 \} \subset \mathbb{P}^{n+1}$. Following Shioda [5], [6] and Miranda–Movasati–Rufino–Villaflor [15], the abelian character group of primitive cohomology corresponds to tuples in $(\mathbb{Z}/d\mathbb{Z})_0^{n+2} := \{ a = (a_0, \dots, a_{n+1}) : 1 \le a_j \le d - 1,\; \sum a_j \equiv 0 \pmod d \}$, with Shioda's Hodge condition $B_d$ requiring $\sum_{j=0}^{n+1} \{ t a_j / d \} = n/2 + 1$ for every $t \in (\mathbb{Z}/d\mathbb{Z})^\times$ (`checkInBHalfSp`). Under linear equivalence $D_d$ ($a + (d - a) \sim 0$) and odd pairing, the signed quotient $R_d / D_d$ identifies with $\mathbb{Z}^K$ ($K = \lfloor (d - 1)/2 \rfloor$) indexed by $1 \le a \le K$.

In full generality, we work with the lifted standard character lattice $\widetilde{S}_d$ generated by:
- $s_{p, i}$ for every prime $p \mid d$ ($p \neq 2$), representing standard $p$-relations $\{i, i + d/p, \dots, i + (p-1)d/p, d - (pi \bmod d)\}$; and
- $s_{2, i}$ whenever $2 \mid d$, represented via all $4$-term relations $\{i, d/2 + i, d - (2i \bmod d), d/2\}$ (note in $R_d / D_d$ the self-conjugate coordinate $d/2$ vanishes modulo $D_d$, while all four indices preserve exact Shioda balance in $B_d$ — verified as Negative Control #4 when truncated to `3` coordinates).

### 2.1 Calibration Results and Inductive Recurrence Sign (`Definition 4.8` & eq. `(24)` of `arXiv:2609.27301v2`)

Independent reconstruction in `data/phase0_calibration.json` (`calibration_pass = True`, `d6_matrix_match = True`) verified all reference structures of [15] prior to Phase 1 search:

1. **`Definition 4.8` / eq. `(24)` Sign Analysis (`arXiv:2609.27301v2`, 26 Sep 2026):** In Section 4.2 of [15], **Definition 4.8** (used immediately for **Proposition 4.2**, $\xi_q \in B_q/D_q$) defines $\xi_{q, 1} := \prod_{p \in P,\, p \mid q} (1, \mu_p, \dots, \mu_p^{\varphi(p)/2 - 1})_p$ and, for $d \mid q$ with $1 < d < q$, writes:
   $$\varphi(d)\xi_{q, d} = \sum_{\substack{e \mid d \\ e < d}} \tau_d(\xi_{q, e}^{(q)}) \in R_{q/d}/D_{q/d},$$
   with **eq. (24)** defining $\tau_d((a)_q) := \frac{\varphi(q)}{\varphi(q')} g_{q, d} \cdot (a')_{q/d}$ and $g_{q, d} := \prod_{p \text{ prime},\, p \mid d',\, p \nmid q/d} (1, -p^{-1})_{q/d} \in \mathbb{Z}[G_{q/d}]$ ($q' = q/\gcd(q, a)$, $d' = d/\gcd(q, a)$, $a' = a/\gcd(q, a)$). Earlier in Section 4.1 (`Remark 4.1`), [15] defines tuple concatenation `(a, b) := (a) + (b)` with `+1` coefficients (`(1, 1, 2) = 2(1) + (2)` and `(1, -1) = (1) + (-1)`), under which `(1, -p^{-1})_{q/d}` equals `1 + (-p^{-1})` in $\mathbb{Z}[G_{q/d}]$. Evaluating all four `(outer, inner) in {+1, -1}^2` sign combinations of Definition 4.8 + eq. `(24)` on $q \in \{12, 15, 20, 44\}$ confirms that **only `(-1, +1)`** ($\varphi(d)\xi_{q, d} = -\sum_{e \mid d,\, e < d} \tau_d(\xi_{q, e}^{(q)})$ with $g_{q,d} = \prod (1 + (-p^{-1}))$) satisfies $\xi_q \in B_q / D_q$ (`Proposition 4.2`) and matches [15]'s Table 2 representatives (e.g. `(1, 8, 9)_{12}`), whereas `(+1, +1)` gives e.g. `[1, 1, 1, 3, 0]` on $q = 12$ (`in_B = False`, not congruent to `(1, 8, 9)_{12}`; checked in Negative Control #3). Whether Definition 4.8 omits the outer minus sign typographically or the authors' internal code applies an implicit opposite sign inside $\tau_d$ cannot be established from the `.tex` text alone; under `-sum tau_d`, all **`16 / 16`** elements $q \le 69$ in $\mathcal{Q} = \{12, 15, 20, 21, 28, 33, 35, 39, 44, 51, 52, 55, 57, 65, 68, 69\}$ satisfy $\xi_q \in B_q / D_q$, $2\xi_q \in L_q$ (Theorem 4.3 of [15]; Kubert [7]; Aoki [8]), and $\xi_q \notin L_q$.
2. **`d = 6` Generator Matrix and Composite Controls (`4 / 4`):** Exact row match against the $d = 6$ matrix in **Section 4.4** of [15] (`s04.tex`, `D_6 + S_6`) and exact verification of composite controls $d \in \{24, 36, 40, 60\}$ (`all_ell2_le_4 = True` via divisors $q \in \{12, 15, 20\}$).
3. **Table 1 / Table 3 Reproduction (`23 / 23`) and Lean LLL Controls (`10 / 10`):** Every tested entry in Table 1 (`14` entries) and Table 3 (`9` entries) of [15] (produced in Section 4.4 of [15] using `SciPy` `milp` / `HiGHS` with bounded variables `x in {-1, 0, 1}^k`) matches verbatim in optimal length and modulo $D_d + \widetilde{S}_d$, alongside all `17 / 17` published representatives of Tables 2 and 4. Ten MMRV length-$\le 6$ controls (`12/12: 3`, `15/15: 4`, `20/20: 3`, `21/21: 4`, `28/28: 4`, `33/66: 4`, `35/70: 6`, `39/78: 3`, `55/110: 5`, `57/114: 6`) are additionally sealed by explicit integer LLL [17] witnesses (`U/C` bases + `2\xi_d \in L_d`) in Lean `4.34.1` (`calib_q*_verified`).

---

## 3. Unrestricted-Integer Length Lower Bounds Within $D_d + \widetilde{S}_d$ (`PROVED` + `COMPUTED` + `SOLVER-REPORTED`)

Because $2\xi_q \in D_q + S_q$ (Kubert [7]; Aoki [8]; Theorem 4.3 of [15]), any fractional ($\mathbb{Q}$-coefficient) LP relaxation sees $\xi_q = \frac{1}{2}(2\xi_q) \in \operatorname{span}_{\mathbb{Q}}(L_d)$ and returns dual lower bound **`0`**. Similarly, every even integer multiple $2m\,\xi_q$ collapses to length `0` inside $D_d + \widetilde{S}_d$, while every odd multiple $(2m + 1)\xi_q \equiv \xi_q \pmod{L_d}$ retains the exact same minimum length $\ell_{2, d}(\xi_q)$ as $\xi_q$. Certifying $\ell_{2, d}(\xi_q) \ge 7$ over $z \in \mathbb{Z}^r$ therefore strictly requires **integer** duality: exact modular/parity obstructions and finite integer Farkas branch-and-bound trees.

Given an LLL-reduced [17] basis matrix $H$ with certified unimodular basis equivalence $H = U G$ and $G = C H$ for $L_d$ (`basis_equiv_sound`, `checkSCTree_sound`, `checkSparseGens_basis_sound`), each Farkas tree node branches on an integer basis variable $z_{\mathrm{idx}} \le \lfloor v \rfloor$ versus $z_{\mathrm{idx}} \ge \lfloor v \rfloor + 1$, and every leaf supplies exact integer multipliers $(D > 0, \pi \in [-D, D]^K, \alpha \ge 0, \beta \ge 0)$ satisfying
$$\pi^\top H = \alpha^\top - \beta^\top, \qquad \pi^\top \xi_d - \alpha^\top u_{\mathrm{ub}} + \beta^\top \ell_{\mathrm{lb}} > \mathrm{cutoff} \cdot D,$$
proving $\min_{z \in \mathbb{Z}^r} \|\xi_d - z^\top H\|_1 \ge \mathrm{cutoff} + 1$ (`farkas_tree_sound`, `checkSpTree_sound`, `sp_gens_farkas_lower_bound`).

### 3.1 Fifteen Target Levels Certified in Lean `4.34.1` (`PROVED`)

Every row in the table below corresponds to an exact Lean `4.34.1` theorem `target_q{q}_d{d}_certified` (`trustLevel = 0`, `0 Classical.choice`) proving simultaneously: (i) the unrestricted-integer lower bound over $G_d$, (ii) an achieved minimum tuple of length `opt_ell`, (iii) $2\xi_d \in L_d$, and (iv) exact $\mathbb{Z}$-span equivalence between $G_d$ and $H_d$.

| `q` | `k` | `d` | `K` | `r = rank(L_d)` | `# gens` | CVP `ell_1` | Exact Opt $\ell_{2, d}(\xi_q)$ in $D_d + \widetilde{S}_d$ (`PROVED`) | Farkas Leaves (`max D`) | Certified Minimal Tuple in $B_d$ | Lean Theorem |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 44 | 1 | 44 | 21 | 11 | 22 | 7 | **7** | 4 (`2`) | `(11, 12, 15, 19, 23, 35, 39)` | `target_q44_d44_certified` |
| 44 | 2 | 88 | 43 | 23 | 48 | 7 | **7** | 6 (`2`) | `(6, 22, 30, 46, 56, 70, 78)` | `target_q44_d88_certified` |
| 44 | 3 | 132 | 65 | 45 | 116 | 7 | **7** | 13 (`2`) | `(19, 33, 36, 59, 103, 105, 107)` | `target_q44_d132_certified` |
| 44 | 4 | 176 | 87 | 47 | 100 | 7 | **7** | 6 (`2`) | `(12, 44, 60, 92, 112, 140, 156)` | `target_q44_d176_certified` |
| 44 | 5 | 220 | 109 | 69 | 168 | 7 | **7** | 4 (`6`) | `(25, 45, 105, 125, 145, 160, 165)` | `target_q44_d220_certified` |
| 51 | 1 | 51 | 25 | 9 | 18 | 10 | **10** | 4 (`1`) | `(5, 8, 11, 14, 17, 30, 32, 41, 47, 50)` | `target_q51_d51_certified` |
| 51 | 2 | 102 | 50 | 34 | 86 | 7 | **7** | 30 (`3`) | `(6, 7, 55, 67, 68, 75, 79)` | `target_q51_d102_certified` |
| 51 | 3 | 153 | 76 | 28 | 58 | 10 | **10** | 6 (`1`) | `(6, 24, 42, 51, 69, 87, 99, 114, 123, 150)` | `target_q51_d153_certified` |
| 51 | 4 | 204 | 101 | 69 | 176 | 7 | **7** | 34 (`6`) | `(46, 54, 68, 70, 94, 190, 192)` | `target_q51_d204_certified` |
| 52 | 1 | 52 | 25 | 13 | 26 | 7 | **7** | 4 (`2`) | `(3, 15, 19, 27, 28, 43, 47)` | `target_q52_d52_certified` |
| 52 | 2 | 104 | 51 | 27 | 56 | 7 | **7** | 4 (`2`) | `(2, 34, 42, 56, 58, 82, 90)` | `target_q52_d104_certified` |
| 52 | 3 | 156 | 77 | 53 | 136 | 7 | **7** | 11 (`2`) | `(33, 48, 55, 57, 105, 107, 141)` | `target_q52_d156_certified` |
| 68 | 1 | 68 | 33 | 17 | 34 | 10 | **10** | 18 (`2`) | `(1, 20, 21, 25, 29, 36, 37, 53, 57, 61)` | `target_q68_d68_certified` |
| 68 | 2 | 136 | 67 | 35 | 72 | 10 | **10** | 19 (`2`) | `(6, 14, 38, 46, 70, 72, 80, 110, 118, 126)` | `target_q68_d136_certified` |
| 68 | 3 | 204 | 101 | 69 | 176 | 9 | **8** | 2 (`1`) | `(11, 23, 31, 95, 139, 143, 175, 199)` | `target_q68_d204_certified` |

Note on `(q = 68, d = 204)`: CVP returned length `9`, whereas exact unrestricted-integer MILP and the `2`-leaf Farkas certificate prove exact global optimum **`8`** (`min_tuple = (11, 23, 31, 95, 139, 143, 175, 199)`), matching Table 3 of [15].

### 3.2 Higher-`k` and Deep `q = 44` Levels Up to `d = 1320` (`COMPUTED` Upper Witnesses; `SOLVER-REPORTED` Lower Bounds)

Across `29` additional non-Lean levels (`30` stored rows in `data/phase1_higher_k_and_span_results.json` and `data/phase1_deep_and_min_cocycles.json`, sharing `(68, 204)` with `target_certs` to cover **`44` distinct `(q, d)` levels** overall), evidence is strictly split by what `scripts/verify_bundle.py` replays:

- **Upper Witness & Parity (`COMPUTED`):** On all `30` rows (`29` non-Lean + `(68, 204)`), `scripts/verify_bundle.py` recomputes $G_d$, $\operatorname{HNF}(L_d)$, $\mathrm{rep} \in B_d$, $\mathrm{rep} - \xi_d \in L_d$, and $2\xi_d \in L_d$ from scratch in exact integer arithmetic, establishing an upper bound $\ell_{2, d}(\xi_q) \le \ell(\mathrm{best\_rep\_tuple})$ (`7`, `8`, or `10`).
- **Solver-Reported Lower Bound (`SOLVER-REPORTED, not replayed`):** During Phase 1 discovery, lower bounds on these `29` non-Lean rows were obtained from `scipy.optimize.milp` (`SciPy 1.18.1`, `NumPy 2.5.4`) calling **`HiGHS 1.12.0`** (`git hash: 4f96ee8`) on the IEEE `float64` matrix `[I_K, -I_K, H^T]` (`H` FLINT LLL-reduced [17] for numerical conditioning) with `options = {"time_limit": 60.0, "mip_rel_gap": 0.0, "threads": 2}` and default HiGHS feasibility tolerances (`primal_feasibility_tolerance = 1e-7`, `dual_feasibility_tolerance = 1e-7`, and HiGHS `1.12.0` default MIP gap/integrality tolerances). All `29` rows exited with `milp_status = 0` (`milp_global_optimal = True`), returning raw floating-point `milp_dual_bound_raw` values subject to `~1e-12`–`4e-12` floating-point rounding (including `6.999999999996143` at `d = 616`, `6.999999999999909` at `d = 264`, `6.999999999999978` at `q = 51, d = 408`, and `7.000000000000017` at `d = 1056`, discretized in the Phase 1 JSON via `ceil(dual - 1e-6)`). `scripts/verify_bundle.py` **does not** re-run HiGHS and **no integer Farkas trees** are shipped for these `29` levels; they are strictly `SOLVER-REPORTED (not replayed)`:

| `q` | `k` | `d` | `K` | `r = rank(L_d)` | Witness Len (`COMPUTED`) | Raw `HiGHS` Dual (`SOLVER-REPORTED`) | Sample Minimal Tuple in $B_d$ (`COMPUTED`) |
|---:|---:|---:|---:|---:|---:|---:|---|
| 44 | 6 | 264 | 131 | 91 | 7 | `6.999999999999909` (`7`) | `(6, 26, 74, 168, 198, 202, 250)` |
| 44 | 7 | 308 | 153 | 93 | 7 | `6.999999999999989` (`7`) | `(28, 35, 91, 147, 231, 259, 287)` |
| 44 | 8 | 352 | 175 | 95 | 7 | `7.0` (`7`) | `(88, 96, 120, 152, 184, 280, 312)` |
| 44 | 9 | 396 | 197 | 137 | 7 | `7.0` (`7`) | `(57, 99, 135, 216, 243, 315, 321)` |
| 44 | 10 | 440 | 219 | 139 | 7 | `6.9999999999999885` (`7`) | `(90, 170, 200, 210, 250, 290, 330)` |
| 44 | 11 | 484 | 241 | 131 | 7 | `7.0` (`7`, no Farkas tree) | `(33, 77, 121, 253, 341, 429, 440)` |
| 44 | 12 | 528 | 263 | 183 | 7 | `7.0` (`7`) | `(108, 116, 192, 252, 292, 396, 492)` |
| 44 | 13 | 572 | 285 | 165 | 7 | `7.0` (`7`) | `(65, 117, 273, 325, 377, 416, 429)` |
| 44 | 14 | 616 | 307 | 187 | 7 | `6.999999999996143` (`7`) | `(154, 210, 266, 322, 336, 378, 490)` |
| 44 | 15 | 660 | 329 | 249 | 7 | `7.0` (`7`) | `(15, 180, 195, 255, 495, 555, 615)` |
| 44 | 16 | 704 | 351 | 191 | 7 | `6.999999999999999` (`7`) | `(80, 144, 336, 400, 464, 512, 528)` |
| 44 | 17 | 748 | 373 | 213 | 7 | `7.0` (`7`) | `(17, 204, 221, 289, 561, 629, 697)` |
| 44 | 18 | 792 | 395 | 275 | 7 | `6.999999999999981` (`7`) | `(162, 174, 288, 378, 438, 594, 738)` |
| 44 | 20 | 880 | 439 | 279 | 7 | `6.9999999999999725` (`7`) | `(60, 140, 220, 460, 700, 720, 780)` |
| 44 | 22 | 968 | 483 | 263 | 7 | `7.0` (`7`) | `(22, 198, 374, 550, 638, 726, 880)` |
| 44 | 24 | 1056 | 527 | 367 | 7 | `7.000000000000017` (`7`) | `(96, 264, 360, 456, 568, 920, 1032)` |
| 44 | 30 | 1320 | 659 | 499 | 7 | `6.9999999999999964` (`7`) | `(270, 290, 630, 730, 750, 960, 990)` |
| 51 | 5 | 255 | 127 | 63 | 10 | `10.0` (`10`) | `(5, 20, 50, 95, 105, 170, 185, 200, 215, 230)` |
| 51 | 6 | 306 | 152 | 104 | 7 | `7.0` (`7`) | `(75, 93, 147, 162, 171, 204, 219)` |
| 51 | 7 | 357 | 178 | 82 | 10 | `10.0` (`10`) | `(14, 56, 119, 140, 161, 203, 245, 266, 287, 294)` |
| 51 | 8 | 408 | 203 | 139 | 7 | `6.999999999999978` (`7`) | `(36, 116, 120, 136, 260, 356, 404)` |
| 52 | 4 | 208 | 103 | 55 | 7 | `7.0` (`7`) | `(12, 32, 44, 76, 172, 188, 204)` |
| 52 | 5 | 260 | 129 | 81 | 7 | `7.0` (`7`) | `(5, 25, 85, 165, 180, 205, 245)` |
| 52 | 6 | 312 | 155 | 107 | 7 | `6.999999999999987` (`7`) | `(54, 74, 98, 178, 198, 202, 288)` |
| 52 | 7 | 364 | 181 | 109 | 7 | `6.99999999999999` (`7`) | `(21, 77, 133, 217, 224, 245, 357)` |
| 52 | 8 | 416 | 207 | 111 | 7 | `7.0` (`7`) | `(40, 72, 200, 232, 256, 296, 360)` |
| 68 | 4 | 272 | 135 | 71 | 10 | `10.0` (`10`) | `(4, 80, 84, 100, 116, 144, 148, 212, 228, 244)` |
| 68 | 5 | 340 | 169 | 105 | 10 | `10.0` (`10`) | `(35, 55, 75, 120, 155, 160, 215, 235, 315, 335)` |
| 68 | 6 | 408 | 203 | 139 | 8 | `8.0` (`8`) | `(50, 98, 178, 202, 242, 274, 290, 298)` |

*(Note: `(68, 204)` also appears in `phase1_higher_k_and_span_results.json` with witness length `8` and HiGHS dual `7.9999999999999964`, and is unconditionally Lean-certified at optimum `8` in Table 3.1 above.)* Across all `44` tested `(q, d)` levels (`15` Lean-certified + `29` solver-reported), witness lengths follow a clean pattern: `7` on all `22` multiples of `44` through `d = 1320`, `10` (odd $k$) / `7` (even $k$) on `51`, `7` on all `8` tested levels of `52`, and `10` ($3 \nmid k$) / `8` ($3 \mid k$) on `68`.

---

## 4. All-Quantified Modular Laws and Exhaustive Length-`<= 6` Span Closure (`PROVED` + `COMPUTED`)

### 4.1 All-$\mathbb{Z}$ Base Modular and Shioda Parity Obstructions (`PROVED`)

Four standalone Lean `4.34.1` theorems prove base-degree unrestricted-integer lower bounds for **every** coefficient vector `coeffs : List Int` over $G_q$:

1. **`q = 44` and `q = 52` (`base_chi4_t1_lb7_sound` -> `base_algebraic_q44_lb7`, `base_algebraic_q52_lb7`):** Here $\chi_4$ vanishes modulo `12` on every generator of $L_q$ (`halfQ = q/2 == 2 (mod 4)`) while $\chi_4(\xi_q) \equiv 6 \pmod{12}$, forcing $\|w\|_1 \ge 6$. When $\|w\|_1 = 6$, `chi4_tight_mod4` forces $\sum a w_a \equiv 2 \pmod 4$, contradicting Shioda's $t = 1$ congruence $\sum (a + q/2) w_a \equiv 0 \pmod 4$. Hence $\ell_{2, q}(\xi_q) \ge 7$ inside $D_q + \widetilde{S}_q$.
2. **`q = 51` (`base_chi3_parity_lb10_sound` -> `base_algebraic_q51_lb10`):** $\chi_3 \equiv 0 \pmod{18}$ on $L_{51}$ versus $9 \pmod{18}$ on $\xi_{51}$ enforces $\|w\|_1 \ge 9$, while $\sum w_a \equiv 0 \pmod 2$ (`sumInts_l1Norm_parity`) forces $\|w\|_1$ even, hence $\ell_{2, 51}(\xi_{51}) \ge 10$ inside $D_{51} + \widetilde{S}_{51}$.
3. **`q = 68` (`base_chi4_lb8_sound` -> `base_algebraic_q68_lb8`):** $\chi_4 \equiv 0 \pmod{16}$ on $L_{68}$ versus $8 \pmod{16}$ on $\xi_{68}$ proves $\ell_{2, 68}(\xi_{68}) \ge 8$ over all $z \in \mathbb{Z}^*$, while B&B tree `target_q68_d68_certified` sharpens this exact base optimum to `10`.

### 4.2 Exact Scope of the All-$k$ $M_{11}(k)$ Theorem for $\xi_{44}$ (`PROVED` + `COMPUTED`)

For $w \in \mathbb{Z}^K$ in the signed half-range $\{1, \dots, K\}$ with $K = 22k - 1$, define the `5`-coordinate binary functional summing the half-range multiples of $4k$:
$$M_{11}(k)(w) := \sum_{j = 1}^{5} w_{4kj} = w_{4k} + w_{8k} + w_{12k} + w_{16k} + w_{20k}.$$
Here the subscript **`11`** identifies the order-`11` subgroup $\{4kj \pmod{44k} : j = 1, \dots, 10\}$ inside $\mathbb{Z}/44k\mathbb{Z}$ (the nonzero multiples of $44k / 11 = 4k$); under the $D_{44k}$ quotient identification $(a) + (44k - a) \sim 0$, the `10` conjugate pairs $\{4kj, 44k - 4kj\} = \{4kj, 4k(11 - j)\}$ map to exact `5`-term signed coordinates $\{4k, 8k, 12k, 16k, 20k\} \subseteq \{1, \dots, 22k - 1\}$ (encoded by `m11Bit k a = 1` iff $44k \nmid a$ and $4k \mid a$). Standalone Lean `4.34.1` proves unconditionally for all $k \ge 1$:

- **`m11_xi44_lift_odd_all_k`:** For every $k \ge 1$, $M_{11}(k)(\xi_{44}^{(44k)}) \equiv 1 \pmod 2$ (because the base character `xi44_base_sp` has a single nonzero entry divisible by `4`, at 1-based coordinate `20`, whose simple lift to $44k$ shifts strictly to $20k \equiv 0 \pmod{4k}$).
- **`m11_annihilates_D_all_k`:** For all $k \ge 1$ and $0 < a < 44k$, `m11Bit k a + m11Bit k (44k - a) == 0 (mod 2)`.
- **`m11_annihilates_s2_all_k`:** For all $k \ge 1$ and $2$-standard generators $s_{2, i}$, $M_{11}(k)(s_{2, i}) \equiv 0 \pmod 2$.
- **`m11_annihilates_s11_all_k`:** For all $k \ge 1$ with **`11 \nmid k`** and all $11$-standard generators $s_{11, i}$, $M_{11}(k)(s_{11, i}) \equiv 0 \pmod 2$.
- **`m11_annihilates_sp_all_k`:** For **every $p \mid k$ with $p \ge 2$ and `11 \nmid p`**, $M_{11}(k)(s_{p, i}) \equiv 0 \pmod 2$ for every top-level $p$-standard generator $s_{p, i}$ at level $44k$ (in `HodgeSixfold44Certified.lean`, `m11_annihilates_sp_all_k` parameterizes the factorization as `k = q * p`, where the dummy cofactor `q >= 1` gives stride `44 * q`, unrelated to degree $q \in \mathcal{Q}$).

**Exact Scope Boundary (`W-2`):** The all-$k$ Lean theorems cover $D_{44k}$, $s_2$, $s_{11}$ ($11 \nmid k$), and every top-level $s_p$ at level $44k$ with $p \mid k$ and $11 \nmid p$ directly; they do **not** separately formalize proper-divisor lifted generators $s_{p, i}^{(44k/d_0)}$ with $d_0 < 44k$. On the **full** generated lattice $L_{44k}$ (including all proper-divisor lifts), $M_{11}(k)$ annihilation is **`COMPUTED`** in Stage 3 for `k = 1..14`: annihilation holds identically across `100%` of $L_{44k}$ for $k \in \{1..10, 12..14\}$ and fails at $k = 11$ ($d = 484$) strictly on $s_{11}$ as predicted (at `d = 484`, no Farkas tree is shipped; length-`7` witness & $2\xi_{484} \in L_{484}$ are `COMPUTED`, and `SciPy 1.18.1` / `HiGHS 1.12.0` MILP reports `7` as `SOLVER-REPORTED`).

### 4.3 Exhaustive Length-`<= 6` Span Extension and Minimal Mod-2 Cocycles (`18 / 18` — `COMPUTED`)

To test whether joining **all** short Hodge characters $T_{\le 6}(d) := T_4(d) \cup T_6(d)$ (every balanced length-`4` and length-`6` character in $B_d$) to $L_d$ can produce new integer dependencies reaching $\xi_q^{(d)}$, `scripts/verify_bundle.py` (Stage 3) exhaustively enumerates `100%` of $T_{\le 6}(d)$ across `18` `(q, d)` pairs, proves exact $\mathbb{Q}$-nullspace containment (`rank_Q(T_{<=6}(d) + L_d) == rank_Q(L_d)`), and verifies exact dual mod-`M` and minimal mod-`2` cocycles annihilating `100%` of $L_d$ and `100%` of $T_{\le 6}(d)$ while taking odd value on $\xi_q^{(d)}$:

| `q` | `k` | `d` | `# T_4` | `# T_6` | `rank(L_d)` | `rank(T_{<=6} + L_d)` | $\xi \in \operatorname{span}_{\mathbb{Z}}$? | Minimal Mod-2 Cocycle Support (`nnz`) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| 44 | 1 | 44 | 20 | 130 | 11 | 11 | No | `{11}` (`1`) |
| 44 | 2 | 88 | 41 | 501 | 23 | 23 | No | `{5, 22, 33, 39}` (`4`) |
| 44 | 3 | 132 | 103 | 2345 | 45 | 45 | No | `{11, 33, 55}` (`3`) |
| 44 | 4 | 176 | 85 | 1968 | 47 | 47 | No | `{16, 32, 48, 64, 80}` (`5`) |
| 44 | 5 | 220 | 121 | 3573 | 69 | 69 | No | `{55}` (`1`) |
| 44 | 6 | 264 | 209 | 7213 | 91 | 91 | No | `{24, 48, 72, 96, 120}` (`5`) |
| 51 | 1 | 51 | 8 | 8 | 9 | 9 | No | `{17}` (`1`) |
| 51 | 2 | 102 | 65 | 1217 | 34 | 34 | No | `{34}` (`1`) |
| 51 | 3 | 153 | 25 | 24 | 28 | 28 | No | `{51, 68}` (`2`) |
| 51 | 4 | 204 | 136 | 3899 | 69 | 69 | No | `{51, 68}` (`2`) |
| 51 | 5 | 255 | 46 | 67 | 63 | 63 | No | `{51, 85, 102}` (`3`) |
| 52 | 1 | 52 | 24 | 180 | 13 | 13 | No | `{9, 17}` (`2`) |
| 52 | 2 | 104 | 49 | 697 | 27 | 27 | No | `{5, 10, 21, 42}` (`4`) |
| 52 | 3 | 156 | 132 | 3375 | 53 | 53 | No | `{25, 27, 35, 43, 51, 53}` (`6`) |
| 52 | 4 | 208 | 101 | 2744 | 55 | 55 | No | `{5, 10, 20, 21, 42, 84}` (`6`) |
| 68 | 1 | 68 | 32 | 304 | 17 | 17 | No | `{11, 23}` (`2`) |
| 68 | 2 | 136 | 65 | 1185 | 35 | 35 | No | `{1, 2, 33, 66}` (`4`) |
| 68 | 3 | 204 | 136 | 3899 | 69 | 69 | No | `{9, 37, 43, 59, 65, 93}` (`6`) |

---

## 5. Archival Study Predictions Log and Honest Falsification of `P1c`

Before running Phase 1 search computations, study hypotheses `P1`–`P4` were logged locally (`data/study_predictions_archive.json`, **`external_timestamp_authority: false`**, workspace UTC timestamp `2026-11-29T16:45:29Z`). No third-party external timestamping authority was used, and all confirmed outcomes alongside the falsification of **`P1c`** are archived in sanitized form below:

| ID | Study Hypothesis (`external_timestamp_authority: false`) | Verified Outcome | Status |
|---|---|---|---|
| **P1a** | `q = 44, d = 44` and `q = 52, d = 52` keep exact $\ell_{2, q}(\xi_q) = 7$ in $D_q + \widetilde{S}_q$. | Exact optimum `7` certified in `target_q44_d44_certified` and `target_q52_d52_certified`; all-$\mathbb{Z}$ algebraic proof in `base_algebraic_q44_lb7` / `q52_lb7`. | **CONFIRMED** |
| **P1b** | `q = 51, d = 51` keeps exact $\ell_{2, 51}(\xi_{51}) = 10$ via $\chi_3 \bmod 18$ and parity. | Exact optimum `10` certified in `target_q51_d51_certified` and `base_algebraic_q51_lb10`. | **CONFIRMED** |
| **P1c** | Unrestricted $\mathbb{Z}$ strictly tightens `q = 68, d = 68` from `10` down to `8` or `9` (above the `>= 8` $\chi_4 \bmod 16$ floor). | **`target_q68_d68_certified` proves the exact unrestricted-$\mathbb{Z}$ global minimum is `10`** (`18` Farkas leaves); `base_algebraic_q68_lb8` holds at `>= 8` while `10` is optimal. | **`FALSIFIED`** (`KILLED`) |
| **P2a** | Branch `44-Close` ($\le 6$) vs Branch `44-LowerBound` (exact $\ge 7$ across `44..220`). | `44-LowerBound`: exact `7` Lean-certified on `44..220`; on the `17` additional `d = 44k` levels up to `d = 1320`, length-`7` upper witnesses and $2\xi_d \in L_d$ are `COMPUTED` and `SciPy/HiGHS` MILP reports `7` (`SOLVER-REPORTED`). | **CONFIRMED (`44-LowerBound`)** |
| **P2b** | Lifts of `51, 52, 68` retain $\ge 7$ (`68 -> 136` keeps $\ge 8$). | Exact optima `10, 7, 10, 7` (`51` up to `204`), `7, 7, 7` (`52` up to `156`), and `10, 10, 8` (`68` up to `204`) all Lean-certified. | **CONFIRMED** |
| **P3** | Fractional $\mathbb{Q}$-LP gives `0` since $2\xi_q \in D_q + \widetilde{S}_q$; integer duals required. | Exact `2*xi_d in L_d` proved in Lean for all `15` targets + `10` calibs; integer Farkas B&B closes all `15`. | **CONFIRMED** |
| **P4** | Standalone Lean `4.34.1` `B3+` (`trustLevel = 0`) + zero-assert pure-stdlib Python verifier + planted controls. | `1241` Lean constants, `55` targets + `256` local helpers pinned, `11/11` Lean fails refuted, `15/15` Python fails rejected. | **CONFIRMED** |

---

## 6. Related Work and Open Geometric Boundaries (`CITED` + `OPEN`)

The modern program on Fermat varieties builds on Hodge (1950) [1], Lefschetz (1924) [3], Deligne (1971, 1974, 1982, 2000) [2], [4], Shioda–Katsura (1979) [5], Shioda (1979, 1981, 1982) [6], Kubert (1979) [7], Aoki (1983, 1987, 1991) [8], Ran (1980/1981) [9], Kang (2016) [10], and da Silva Jr (2021) [11], alongside recent advances on Weil-type cycles by Markman (2025) [12] and Floccari–Fu (2026) [13], odd-degree Fermat fourfold bounds by Jumagulov (`arXiv:2608.18134`, 2026) [14], LLL lattice basis reduction by Lenstra, Lenstra Jr., and Lovász (1982) [17], and the character-length framework of Miranda, Movasati, Rufino, and Villaflor (`arXiv:2609.27301v2`, 2026) [15]. Notice that Miranda, Movasati, Rufino, and Villaflor treat Kang (2016) [10] as closing all Fermat fourfolds (`Theorem 4.4`, `Remark 4.15`), positioning $X_{44}^6$ as the smallest open Fermat variety in both degree and dimension, whereas our companion Fermat fourfold series `gcy-p74` (`10.5281/zenodo.24633821`), `gcy-p80` (`10.5281/zenodo.24641541`), `gcy-p82` (`10.5281/zenodo.24653022`), and `gcy-p83` (`10.5281/zenodo.24655137`) [16] studies explicit Kang-free closures (`73 / 74` even fourfolds in `[4, 150]`).

Within the `arXiv:2609.27301v2` sixfold program [15], our exact unrestricted-integer Lean/Farkas certificates (`15` levels) and `COMPUTED` upper witnesses + `SOLVER-REPORTED` bounds (`29` additional levels to `d = 1320`), together with exhaustive $T_{\le 6}(d)$ closure (`18` pairs), answer Remark 4.12 for $\xi_{44}, \xi_{51}, \xi_{52}, \xi_{68}$ strictly **within $D_d + \widetilde{S}_d$**. Because unknown genuine geometric cycles outside $D_d + \widetilde{S}_d$ (such as complete intersections or non-standard abelian/Weil cycles [12], [13]) are not constrained by $L_d$, the geometric Hodge Conjecture on $X_{44}^6, X_{51}^6, X_{52}^6, X_{68}^6$ remains strictly **`OPEN`**.

---

## 7. Verification Architecture, Lean `4.34.1` `B3+/B4+` Replay, and Planted Controls

### 7.1 Standalone Zero-Mathlib Lean `4.34.1` Core (`lean/HodgeSixfold44Certified.lean`)

`lean/HodgeSixfold44Certified.lean` (`lean/lean-toolchain`: `leanprover/lean4:v4.34.1`) imports zero external libraries, compiles cleanly under `-DwarningAsError=true`, and replays via `lean/CheckReplay.lean` using `Lean.Kernel.Environment.replay` at **`trustLevel = 0`**:

- **Kernel Totals & Axiom Footprint:** `1241` kernel constants, **`55 / 55`** pinned `DECL_TYPE` target theorems (`53` using `[propext, Quot.sound]` and `2` empty axiom set `[]`: `shioda_in_B_base_all_verified` and `xi44_lift_consistency_verified`), **`256 / 256`** pinned transitive `LOCAL_DECL` helper definitions (plus `local_decl_bundle_sha256 = fc0790c8f81c61d0c24192248bf18657e1d79691c2ceb7301ff2ded038e9861f` in `lean/b3_expr_pins.json`), **`0 Classical.choice`**, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `0 opaque`, `0 unsafe`.
- **`11 / 11` Planted Lean Negative Controls (`lean/HodgeSixfold44Certified_planted_fail*.lean`):** Eleven false theorems (mutated split witness, cutoff `6` at `44/44`, truncated `rem_q44_d220`, cutoff `9` at `51/51`, false `checkBaseChi4Mod16` at `q = 52`, false `2*xi` on `q = 68`, bogus leaf at `44/88`, perturbed `xi_44` failing `checkInBHalfSp`, false `11 mod 11 =/= 0`, false `checkBaseChi3Par` at `51/102`, false sparse row chunk) are each compiled individually under `-DwarningAsError=true` and strictly rejected (`non-zero exit`) with kernel diagnostic `Tactic \`decide\` proved that the proposition ... is false`.

### 7.2 Zero-Assert Pure-Python 3 Stdlib Verifier (`scripts/verify_bundle.py`)

`scripts/verify_bundle.py` uses **100% pure Python 3 standard library** (`0` third-party imports in all modes, `0` Python AST `assert` statements, safe under `python -B -I` and `python -B -O -I`, `zero_write = True`) and executes Stages `0` through `6`:

- **Stage 0:** AST `0`-assert & stdlib-only check across `scripts/*.py`, exact `30`-file / `3`-directory manifest, `29 / 29` `SHA256SUMS.txt` hashes, `28 / 28` `MANIFEST.json` parity, `5 / 5` data JSON pins, and `study_predictions_archive.json` checks (`external_timestamp_authority = False`, `P1c` `FALSIFIED`, zero unshipped local hash field).
- **Stage 1:** From-scratch `-sum tau_d` recurrence (`16 / 16` $q \le 69$), `2*xi_q in L_q` / `xi_q not in L_q` via exact HNF, `d = 6` generator matrix, `23 / 23` Table 1/3 matches, `17 / 17` reps, `4 / 4` composites, and `10 / 10` Lean calibration LLL [17] bases.
- **Stage 2:** From-scratch $\widetilde{S}_d$ rebuild, `U*G_d == H_lll`, `C*H_lll == G_d`, witness and `2*xi_d` checks, and complete Farkas tree replay across all `15` targets (`PROVED`), plus exact HNF replay of `rep - xi_d in L_d` and `2*xi_d in L_d` across all `30` higher-`k`/deep-`44` rows (`44` distinct `(q, d)` levels up to `d = 1320`; upper witnesses `COMPUTED`, `29` non-Lean lower bounds `SOLVER-REPORTED`).
- **Stage 3:** Exhaustive `100%` enumeration of $T_{\le 6}(d)$ across `18` pairs, exact integer nullspace rank invariance, dual mod-`M` and minimal mod-`2` cocycle annihilation, base $\chi_4/\chi_3$ congruences, and `M_{11}(k)` check on `L_{44k}` for `k = 1..14`.
- **Stage 4:** Verbatim `51`-anchor Lean-to-JSON vector parity, `b3_expr_pins.json` & `lean-toolchain` parity, exact title & root anchor parity, 1-to-1 `[1]`–`[17]` citation parity, W-1/W-2/B1–B4 regression checks, and strict prose hygiene across all `5` packaged `.md` files.
- **Stage 5:** `15 / 15` isolated `python -B -O -I` child planted negative controls (tampering integrity, `external_timestamp_authority`, `+1` recurrence sign, `3`-entry $s_2$, `H_lll`, `C_gens_in_H`, length-`6` false witness at `d = 220`, leaf `D = 0`, perturbed `pi`, false cutoff `10` at `51/51`, out-of-branch `alpha`, invalid cocycle on `L_44`, `k = 11` $M_{11}$ failure check, perturbed $\xi_{68}$ outside $B_{68}/D_{68}$, and AST `assert` detection), all rejecting cleanly with `rc = 1`.
- **Stage 6 (skipped under `--skip-lean`):** Strictly fail-closed `--lean` / `LEAN_BIN` resolution with `PATH` prepending, explicit `lean --version` query, temp-dir `-DwarningAsError=true` compilation (`0` writes in bundle), `CheckReplay.lean` replay (`1241` constants, `55 / 55` targets, `256 / 256` local helpers, `trustLevel = 0`), and `11 / 11` planted Lean kernel `decide` refutations.

---

## 8. References (Shoulders of Giants, `CITED`)

- [1] W. V. D. Hodge, *The topological invariants of algebraic varieties*, Proc. Internat. Congr. Math. (Cambridge, MA, 1950), Vol. 1, Amer. Math. Soc. (1952), 182–192.
- [2] P. Deligne, *The Hodge Conjecture*, Clay Mathematics Institute Millennium Problem Description (2000).
- [3] S. Lefschetz, *L'Analysis Situs et la Géométrie Algébrique*, Gauthier-Villars, Paris (1924).
- [4] P. Deligne, *Théorie de Hodge. II–III*, Publ. Math. IHÉS 40 (1971), 5–57, and 44 (1974), 5–77; together with *Hodge cycles on abelian varieties* (notes by J. S. Milne), Lecture Notes in Math. 900, Springer (1982), 9–100.
- [5] T. Shioda and T. Katsura, *On Fermat varieties*, Tohoku Math. J. (2) 31 (1979), 97–115.
- [6] T. Shioda, *The Hodge conjecture for Fermat varieties*, Math. Ann. 245 (1979), 175–184; *On the Picard number of a Fermat surface*, J. Fac. Sci. Univ. Tokyo Sect. I A 28 (1981), 725–734; and *Geometry of Fermat varieties*, Progress in Math. 26 (1982), 45–56.
- [7] D. S. Kubert, *The universal ordinary distribution*, Bull. Soc. Math. France 107 (1979), 179–202.
- [8] N. Aoki, *On some arithmetic problems related to the Hodge cycles on the Fermat varieties*, Math. Ann. 266 (1983), 23–54; *Some new algebraic cycles on Fermat varieties*, J. Math. Soc. Japan 39 (1987), 385–396; and *Simple factors of the Jacobian of a Fermat curve and the Picard number of a product of Fermat curves*, Amer. J. Math. 113 (1991), 779–833.
- [9] Z. Ran, *Cycles on Fermat hypersurfaces*, Compositio Math. 42 (1980/1981), 121–142.
- [10] S.-J. Kang, *Refined motivic dimension of some Fermat varieties*, Bull. Aust. Math. Soc. 93(2) (2016), 223–230.
- [11] G. da Silva Jr, *Notes on the Hodge conjecture for Fermat varieties*, Experimental Results 2 (2021), e22.
- [12] E. Markman, *Cycles on abelian 2n-folds of Weil type from secant sheaves on abelian n-folds*, arXiv:2502.03415 (2025); and *Secant sheaves and Weil classes on abelian varieties*, ICM 2026 contribution, arXiv:2509.23403 (2025).
- [13] S. Floccari and L. Fu, *The Hodge conjecture for Weil fourfolds with discriminant 1 via singular OG6-varieties*, J. Math. Pures Appl. 210 (2026), 103876, doi:10.1016/j.matpur.2026.103876 (arXiv:2504.13607).
- [14] R. Jumagulov, *The Hodge conjecture for Fermat fourfolds of odd degree at most 199*, arXiv:2608.18134 (2026).
- [15] M. Miranda, H. Movasati, L. Rufino, and R. Villaflor, *Lengths of Hodge characters in Fermat varieties*, arXiv:2609.27301v2 (26 September 2026).
- [16] Sonny, *Exact Unimodular Reductions, Parametric Obstructions, Delsarte Domination, and Abelian CM Degeneracy for the Hodge Conjecture on Fermat and Related Varieties* (`gcy-p74-hodge-fermat-delsarte-cm-v1`, Version DOI `10.5281/zenodo.24633821`, Concept DOI `10.5281/zenodo.24633820`, 2026); *Even-Degree Fermat Fourfold Closures, All-r Parametric Two-Pair Reductions, and Exhaustive Shioda-Katsura CM Routing Obstructions for the Hodge Conjecture* (`gcy-p80-hodge-even-fermat-v1`, Version DOI `10.5281/zenodo.24641541`, Concept DOI `10.5281/zenodo.24641540`, 2026); *Twisted-Cubic Uniruledness Closure of Fermat Fourfolds X_70^4 and X_140^4 (72/74 Without Kang 2016) and Four-Mechanism Obstructions on X_110^4 and X_114^4* (`gcy-p82-hodge-fermat-70-140-uniruled-v1`, Version DOI `10.5281/zenodo.24653022`, Concept DOI `10.5281/zenodo.24653021`, 2026); and *Non-Abelian Conic-Bundle Closure of Fermat Fourfold X_110^4 (73/74 Without Kang 2016) and All-Subgroup Automorphism Obstruction on X_114^4* (`gcy-p83-hodge-fermat-110-conic-bundle-v1`, Version DOI `10.5281/zenodo.24655137`, Concept DOI `10.5281/zenodo.24655136`, 2026); together with the Lean 4 team (`leanprover/lean4` `v4.34.1`).
- [17] A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational coefficients*, Math. Ann. 261 (1982), 515–534.
