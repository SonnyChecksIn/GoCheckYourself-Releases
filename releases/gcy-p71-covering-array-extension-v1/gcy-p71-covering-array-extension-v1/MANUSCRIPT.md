# One-Column Covering-Array Extension: Monotone Hypergraph Duality, Strength-3 Hub-Row Hardness, Cubic Padding Bounds, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p71-covering-array-extension-v1` (Version `1.0.0`, `2026-11-28`, `GCY-2` Standard)
- **AMS / MSC Classification:** `05B15`, `68Q17`, `05C65`, `03B35`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

---

## 1. Problem Statement, Claim Taxonomy, Integrity Anchor, and Bridge

### 1.1 Problem Statement and Literature Context

A **binary covering array** of strength $t$, written $\mathrm{CA}(N; t, k, 2)$, is an $N \times k$ binary matrix $M : \{0, \dots, N-1\} \times \{0, \dots, k-1\} \to \{0, 1\}$ (with rows permitted to repeat) such that on every subset of $t$ distinct columns, each of the $2^t$ binary $t$-tuples occurs in at least one row. Given a binary strength-$t$ array $M$, the **one-column covering-array extension** decision problem (`EXT-t`) asks whether there exists a single binary column $c : \{0, \dots, N-1\} \to \{0, 1\}$ such that appending $c$ to $M$, without adding or modifying any row, preserves strength $t$.

This decision problem was posed explicitly with its computational complexity left open by Garn and Simos (2017, Problem 6) and Garn (2019, Problem 5.1.6, "Decisional Parameter Extension"), with its search formulation recorded by Kampel (2024, Problem 2.4.2) and broader complexity context discussed in Kampel and Simos (survey, Remark 47 and Problem 49). The characterization that an appended column preserves strength $t$ if and only if it takes both values $0$ and $1$ on every $(t-1)$-column full pattern class (2-coloring the induced hypergraph of $(t-1)$-tuple row classes) is known from Kokkala (2017, Section 3.5) and Hiess (2024), together with Kampel, Hiess, Kotsireas, and Simos (2023) and Hiess and Kampel (2025); no priority is claimed here for that criterion. For strength $t = 2$, Kleitman and Spencer (1973) established the classical Sperner width theory reproduced by Lawrence, Kacker, Lei, Kuhn, and Forbes (2011), while Eiter and Gottlob (1995, Theorem 4.13, crediting Seymour) established the core reverse reduction from monotone hypergraph non-duality (`NON-DUAL`) to hypergraph 2-coloring / set-family extension, and Fredman and Khachiyan (1996) gave a quasi-polynomial $n^{o(\log n)}$ algorithm for monotone dualization. For strength $t = 3$, Positive Not-All-Equal 3-Satisfiability (2-coloring 3-uniform hypergraphs) is NP-complete by Lovász (1973) and Schaefer (1978). Colbourn, Kéri, Rivas Soriano, and Schlage-Puchta (2010) classified binary $\mathrm{CA}(12; 3, 6, 2)$ arrays, supplying the concrete 12-row non-extendible representative verified in Section 6. Seroussi and Bshouty (1988) studied vector sets for exhaustive testing of logic circuits; because the full text of Seroussi and Bshouty (1988) was not directly inspected in this deposit, no priority claim is asserted against that paper and direct full-text inspection remains recommended. Kobayashi, Kurita, and Wasa (2026, `arXiv:2610.11473`) studied lower bounds under the Exponential Time Hypothesis (ETH) for dualization; its proof was not audited inside this deposit (note on ETH status: on 26 October 2026, OpenAI publicly claimed a Lean-verified refutation of ETH; that claim is under external review and remains unconfirmed as of `2026-11-28`).

**Scope Separation from Companion Computational Work:** This deposit is strictly about the formal combinatorial theory of one-column covering-array extension (hypergraph duality, strength-3 hub-row reduction, strength raising, cubic row-count/padding bounds, threshold-4 counterexample, and small-parameter non-extendibility witnesses). It contains zero heuristic search or covering-array construction software and does not duplicate the separate companion deposit `gcy-p35-covering-arrays-can4-v1` by Sonny (2026, Version DOI `10.5281/zenodo.24574179`, Concept DOI `10.5281/zenodo.24574178`), which reports 15 maximal-width $\mathrm{CA}(N; 4, k, 2)$ tables and a 66-Toffoli $\mathrm{GF}(2^{12})$ DQI inverter circuit.

### 1.2 Claim Taxonomy

Every claim in this deposit carries one of five explicit evidence labels:

| Label | Meaning |
|---|---|
| `PROVED` | Verified inside the standalone zero-Mathlib Lean `4.34.1` kernel (`trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms) or by a complete, self-contained mathematical proof in this manuscript with every finite step checked by exact arithmetic. |
| `COMPUTED` | Verified deterministically offline by `scripts/verify_bundle.py` using pure Python 3 standard-library exact integer arithmetic (`0` third-party packages, `0` AST `assert` statements, `0` bytes written inside the unpacked folder). |
| `CONDITIONAL` | Follows from a `PROVED` reduction combined with an explicit external complexity hypothesis (specifically written Turing-machine encoding time for dense-table NP-completeness, or conditional complexity assumptions stated explicitly in remarks). |
| `CITED` | Established in cited published/archival literature or prior archival verification logs, explicitly distinguished from results re-verified inside this standalone archive. |
| `OPEN` | Explicitly outside what is proved or verified in this archive. |

**Headline Verified Claims:**

1. **Extension Equivalence, Strength-4 Bridge, Width & Uncolorable-Class Bounds (`PROVED`):** For every $N, k, t$, appending a binary column preserves strength $t+1$ if and only if the column splits every $t$-column full pattern class (known criterion: Kokkala 2017; Hiess 2024). Exact-4 `Strength`, at-most-4 `StrengthLe`, and injective-4-tuple `CA4` coincide whenever $k \ge 4$. Every binary strength-2 array satisfies $k \le 2^{N-1}$ (hence every strength-4 array with $k \ge 4$ satisfies $k \le 2^{N-1}$). Every repeated row is redundant for splitting, and any uncolorable subcollection of $m$ classes of size $\le s$ is covered by $k \le s \cdot m$ columns ($k \le 2m$ for pair classes).
2. **Minimal Hitting-Set Cores & Two-Way Strength-2 Monotone Hypergraph Duality (`PROVED` / `COMPUTED` / `CITED`):** Constructive minimal hitting-set core existence (`MinHit`), local transversal testing, `Hits`–transversal duality, and clutter involution are proved without `Classical.choice`. Binary strength-2 one-column extension reduces in both directions to monotone clutter non-duality (`Extends M 2 <-> NonDuality G H` with `|G| <= 2k`, `|H| <= k(N-1)` forward; and totalized reverse reduction with `rows <= n + 4`, `cols <= |G| + |H| + 2`, crediting Eiter and Gottlob 1995, Theorem 4.13 / Seymour). Combined with Fredman and Khachiyan (1996) (`CITED`), `EXT-2` is decidable in quasi-polynomial time $M^{o(\log M)}$, and consequently if `EXT-2` is NP-hard under polynomial-time reductions then $\mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log n)})$ (`PROVED` reduction + `CITED` Fredman and Khachiyan 1996). (Remark, `CONDITIONAL`: under ETH this also rules out polynomial-time NP-hardness reductions, though OpenAI's 26 October 2026 claimed Lean-verified ETH refutation is under external review and unconfirmed as of `2026-11-28`; the $\mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log n)})$ consequence is strictly stronger and does not rely on ETH.)
3. **Double-Padding Strength Raising to All Fixed Strengths $t \ge 3$ (`PROVED`):** For every $t \ge 1$ (written $t = s + 1$ with $s \ge 0$), appending one control column and $2 \sum_{i=0}^{t+1} \binom{k}{i}$ doubled padding rows maps any strength-$t$ array $M$ to a strength-$(t+1)$ array preserving extendibility (`Extends (raisedArr M (s+1)) (s+2) <-> Extends M (s+1)`), with row count $N + 2 \sum_{i=0}^{t+1} \binom{k}{i} \le N + 2(k+1)^{t+1}$, exact cubic identity $6 \sum_{i=0}^3 \binom{k}{i} = k^3 + 5k + 6$ ($t = 2 \to 3$), and exact quartic identity $24 \sum_{i=0}^4 \binom{k}{i} + 2k^3 = k^4 + 11k^2 + 14k + 24$ ($t = 3 \to 4$).
4. **Strength-3 Hub-Row Reduction & Totalized Output (`PROVED` / `COMPUTED`):** Given any Positive NAE-3SAT instance with $m \ge 1$ distinct 3-clauses over $n$ variables, the explicit hub-row array on $k = 4m + 2$ columns unconditionally has strength 3 and extends by one column if and only if the instance is NAE-satisfiable. Totalizing over all listed inputs via the fixed `8 x 3` cube (empty YES) and `8 x 4` odd-parity array (malformed NO, proved non-extendible via a 3-row triangle obstruction) preserves strength 3 and `SourceSatisfiable` on every input. Combined with Lovász (1973), Schaefer (1978), and the written polynomial-time dense-table construction in Section 4, binary one-column extension is NP-complete at strength 3 and, by strength raising, at every fixed strength $t \ge 3$ (`PROVED` combinatorial correctness + polynomial size; Turing-machine bit-time bound is written, not mechanized in Lean).
5. **Exact Cubic Padding / Row-Count Bounds & `PaddingFour` Threshold-4 Counterexample (`PROVED` / `COMPUTED`):** For every $n, m \ge 0$ with $k = 4m + 2$, the hub-row padding count $P$ and total row count $R = n + k + 2P$ satisfy $P \le 1 + k + \binom{k}{2} + \binom{k}{3} = (k^3 + 5k + 6)/6$ and $R \le n + (k^3 + 8k + 6)/3$ (with exact integer divisibility by 6 and 3 and exact cleared-denominator equivalence $R \le n + (k^3 + 8k + 6)/3 \iff 3R \le 3n + k^3 + 8k + 6$). Exact combinatorial enumeration gives the sharper closed form $P_{\mathrm{exact}}(m) = (32m^3 - 12m^2 + 16m + 9)/3$ (verified across all 11 benchmarks in `data/hub_row_benchmarks.json`, SHA-256 `3986b8b3dbc7bfe50e00037dc5855ec635e76feb72e729a8efcb6b5935f5ebe3`, from $m=1$ with `15 <= 42` up to the Fano plane at $m=7$ with `3,503 <= 4,526`, $R = 7,043 \le 9,089$ and $K_5^{(3)}$ at $m=10$ with `10,323 <= 12,384`, $R = 20,693 \le 24,815$). Conversely, raising the independent padding-subset threshold from $\le 3$ to $\le 4$ strictly violates the unchanged cubic bound already at $m = 4, k = 18$: choosing 4 of the 8 owned pair-slots and 1 column per slot constructs $\binom{8}{4} \cdot 2^4 = 70 \times 16 = 1,120$ pairwise distinct valid size-4 independent masks, forcing $P_4 \ge 1,120 > 988 = (18^3 + 5 \cdot 18 + 6)/6$ and $18 + 2 P_4 \ge 2,258 > 1,994 = (18^3 + 8 \cdot 18 + 6)/3$.
6. **Small-Parameter Non-Extendibility & Exactness Witnesses (`PROVED` / `COMPUTED`):** In `data/small_exact_witnesses.json` (SHA-256 `026e55f44a42e67de572ebdcce0a93f6b17e7a17506f561a8762caf13dfe79da`), Colbourn–Kéri–Rivas Soriano–Schlage-Puchta (2010) representative 7 of $\mathrm{CA}(12; 3, 6, 2)$ (raw `array.txt` SHA-256 `4ae1cb38635dadc1f89c6f46f46026c46e18bbc96adce9459ad634692d8531a3`) is proved strength 3 and non-extendible both by constructive backtracking in Lean `4.34.1` and by exhaustive search over all $2^{12} = 4,096$ candidate columns (`0` valid extensions) in Python; the 7-line Fano plane is proved NAE-unsatisfiable while Fano minus one line is proved NAE-satisfiable; `paritySeed16x5` is proved strength 4 and non-extendible at strength 4 while `tiny4x4` is proved not strength 4; and 8 strength-2 duality cases (including a 6-vertex 3-matching `LocalPair` non-dual witness and a broken-`LocalPair` fallback witness) are exhaustively checked in Python.

### 1.3 Cryptographic Integrity Anchor, Formal-to-Informal Bridge & Non-Goals

**Cryptographic Integrity Anchor:** The published SHA-256 digest of the release zip archive is the **root cryptographic integrity anchor** for this deposit. Verify the downloaded archive SHA-256 against the Zenodo record before unpacking. Once unpacked, `scripts/verify_bundle.py` enforces exact file and directory manifest parity (`10` files, `3` directories, zero stray entries), `SHA256SUMS.txt` verification across all `9` sealed payload files, pinned SHA-256 verification of both JSON data certificates, cross-artifact parity across `MANUSCRIPT.md`, `README.md`, and the Lean source header, `9/9` isolated `python -O -I` planted negative controls, and live standalone zero-Mathlib Lean `4.34.1` kernel replay (`trustLevel = 0`, `948` local constants, `12/12` canonical theorem type SHA-256 pins, `188/188` transitive local helper SHA-256 pins, `0 Classical.choice`, `6/6` standalone planted Lean controls refuted by kernel `decide`).

**Formal-to-Informal Bridge (`lean/CoveringArrayExtensionCertified.lean`, `948` local constants, `0 Classical.choice`):**

| Lean Target (`CoveringArrayExtensionCertified.*`) | Exact Axioms | Formal Statement Verified at `trustLevel = 0` | Informal Bridge Role |
|---|---|---|---|
| `class_lemma_and_extension_iff` | `[propext, Quot.sound]` | Strength preservation on appended column iff splitting every $t$-column class; `t = 4` (`Splits M c 3`); strength monotonicity | Core extension-to-2-coloring equivalence (Section 2.1; Kokkala 2017, Hiess 2024) |
| `strength_four_defs_equiv_and_width_bound` | `[propext, Quot.sound]` | Equivalence of `Strength M 4`, `StrengthLe M 4`, and injective `CA4 M` ($k \ge 4$); $k \le 2^{N-1}$ for strength 2 and strength 4; `paritySeed16x5` vs `tiny4x4` | Strength-4 definition bridge & exponential width bound (Section 2.2) |
| `repeated_row_and_uncolorable_class_cover` | `[propext, Quot.sound]` | Repeated-row deletion preserves splitting; outside-column transfer; uncolorable-class cover bound $k \le s \cdot m$ and $k \le 2m$ | Structural reductions & pair-class cover bound (Section 2.3) |
| `minimal_hitting_set_and_duality_foundations` | `[propext, Quot.sound]` | Constructive `minimal_hit_subset`, `minimal_transversal_local_test`, `hits_transversals_iff`, clutter involution, `minimize_correct` | Constructive hypergraph hitting-set & duality toolkit (Section 3.1) |
| `strength2_forward_clutter_reduction` | `[propext, Quot.sound]` | Column-flip invariance; anchored normalization; `Extends M 2 <-> NonDuality G H` with clutter minimality, nonempty edges, `|G| <= 2k`, `|H| <= k(N-1)` | Forward polynomial-size reduction `EXT-2 -> NON-DUAL` (Section 3.2) |
| `strength2_total_reverse_reduction` | `[propext, Quot.sound]` | Totalized `reverseTable` maps every `(G, H)` to strength-2 array with `Extends <-> NonDuality`, `rows <= n + 4`, `cols <= |G| + |H| + 2`, `4 <= rows`, `2 <= cols` | Total reverse reduction `NON-DUAL -> EXT-2` (Section 3.3; Eiter & Gottlob 1995 / Seymour) |
| `raising_reduction_and_size_bound` | `[propext, Quot.sound]` | `raisedArr` raises strength $t \to t+1$, preserves extendibility ($t = s+1$), exact row count $N + 2 \sum_{i=0}^{t+1}\binom{k}{i} \le N + 2(k+1)^{t+1}$, cubic & quartic identities | Strength raising to all fixed $t \ge 3$ (Section 4.3) |
| `hub_strength_and_extension_iff_nae3sat` | `[propext, Quot.sound]` | For $m \ge 1$ distinct 3-clauses, `HubArray clauses` has `Strength3` unconditionally and `Extends3 <-> NAESatisfiable clauses` | Core strength-3 hub-row hardness theorem (Section 4.1) |
| `hub_total_output_reduction` | `[propext, Quot.sound]` | `CubeArr` (`8 x 3` YES), `OddParityArr` (`8 x 4` NO), and totalized `ListedInput.Output` preserving `Strength3` and `Extends3 <-> SourceSatisfiable` | Totalized input-handling reduction for `EXT-3` (Section 4.2) |
| `hub_row_count_and_padding_cubic_bound` | `[propext, Quot.sound]` | `k = 4m + 2`, exact binomial & divisibility by 6 and 3, cleared-denominator equivalence, $P \le (k^3 + 5k + 6)/6$, $R = n + k + 2P \le n + (k^3 + 8k + 6)/3$ | Exact cubic padding & row-count bounds (Section 5.1) |
| `padding_four_tightness_witness_and_counterexample` | `[propext, Quot.sound]` | At $m = 4, k = 18$, `70` 4-slots $\times 16 = 1,120$ valid pairwise distinct size-4 independent masks force $P_4 \ge 1,120 > 988$ and $18 + 2P_4 \ge 2,258 > 1,994$ | Threshold-4 counterexample for $s \le 4$ padding threshold (Section 5.2) |
| `small_parameter_nonextendible_and_exact_witnesses` | `[propext, Quot.sound]` | `CA(12; 3, 6, 2)` strength 3 & non-extendible; `Fano` NO vs `Fano - 1` YES; exact `m = 1, 2` padding (`15, 83`) and `m = 1..6` cubic/quartic arithmetic table | Concrete non-extendibility & benchmark witness certificate (Section 6.1) |

**Explicit Non-Goals and Open Walls (`OPEN`):**

1. **Turing-machine bit-time complexity (`OPEN` for Lean mechanization):** Lean proves exact combinatorial correctness and exact polynomial row/column counts for every reduction (`EXT-2 <-> NON-DUAL`, `NAE-3SAT -> EXT-3`, `EXT-(t) -> EXT-(t+1)`). The explicit Turing-machine / RAM runtime bound for constructing dense tables from input lists is given as a written proof in Sections 3–4, not mechanized in Lean.
2. **Distinct-row variant of strength-3 hardness & exact `EXT-2` complexity (`OPEN` / `CITED`):** Both the hub-row reduction and strength raising emit doubled padding rows (permitted by the standard covering-array definition). Whether a polynomial-time reduction exists when input arrays are constrained to have pairwise distinct rows is not formalized here (`OPEN`). For `EXT-2`, resolving whether monotone dualization lies in P remains a classic open problem (`OPEN`; quasi-polynomial upper bound `CITED` from Fredman and Khachiyan 1996 yields the ETH-free implication `EXT-2` NP-hard $\Rightarrow \mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log n)})$, with the weaker ETH remark `CONDITIONAL` and OpenAI's 26 October 2026 claimed Lean-verified ETH refutation under external review and unconfirmed).
3. **Proof-system complexity transfer (`OPEN`):** Translating covering-array non-extendibility refutations across propositional proof systems (Resolution, Cutting Planes, bounded-depth Frege with modular gates) is outside this deposit (`OPEN`).
4. **Seroussi and Bshouty (1988) full-text check & external specialist peer review (`OPEN`):** Direct full-text verification of Seroussi and Bshouty (1988), audit of Kobayashi, Kurita, and Wasa (2026, `arXiv:2610.11473`), exact covering-array number tables `CAN(t, k, 2)`, and external specialist peer review remain `OPEN`.

### 1.4 Archival Mathlib Corpus References (`CITED`, Not Bundled or Compiled Here)

The standalone zero-Mathlib Lean `4.34.1` core in `lean/CoveringArrayExtensionCertified.lean` consolidates and ports the theorem chain from an earlier Mathlib-dependent Lean `4.34.1` development corpus (`ArraysLean`, `OneColumnExtension`, `RowCount`, `PaddingBound`, `PaddingFourWitness`, `ArraysBridge`, and `Rule`). For archival traceability only, the SHA-256 digests of those prior unbundled archival source files are listed below (`CITED`); those Mathlib-dependent files are **not** included in this archive and are **not** compiled by `scripts/verify_bundle.py`:

| Archival Module (Unbundled Mathlib Reference) | Archival SHA-256 (`CITED`) |
|---|---|
| `ArraysLean/Core.lean` | `50544c62e57c3dcac31ebc7e67f4781e11ab1ddd311d60cdb682f0b3e2805a33` |
| `ArraysLean/Hypergraph.lean` | `587ebc80fb2f40fac0b4840956129566eaed0406f27018234e26d5b84480047a` |
| `ArraysLean/Anchored.lean` | `afd68ec149e6d634db192690ff3c363fa5fefd2744ea9d671e60ad0f5a147067` |
| `ArraysLean/Normalization.lean` | `f9dba1d7c2e4c09c258f7314e228557bf9ca1a11cc6114024e25d8d9208be2fd` |
| `ArraysLean/Clutters.lean` | `7f505350488eaf7968b01e4d22c4f6b500e7b94e2977b65c15941893d5dcfdd6` |
| `ArraysLean/LocalTests.lean` | `49f57a110b66b58118b2085a66ff6ae04bd5b0b448664fa7e5a5159454f445be` |
| `ArraysLean/Reverse.lean` | `626665484f5ebc437dda86ff44c09b64cee8eb52aa50761f4b003c10eb247d2e` |
| `ArraysLean/TotalReverse.lean` | `2bc0898b868fd714c6367b0e71b0a05e542ad13d592e4c9662bd87b129ed9178` |
| `ArraysLean/Raising.lean` | `bcc30c3bd9247efa99ea04c137784a47b7d03b4b36e1993050025b60f145cc56` |
| `ArraysLean/RaisingSize.lean` | `544836adf046d5d340c9a53df7d9a6c2981579887dd47672db886238cfa0ea75` |
| `ArraysLean/FiniteConsequences.lean` | `f4140fe28f6c10b0d63c0100121c22cc12651bd34a30485f37a693eff22ca729` |
| `ArraysLean/Width.lean` | `0735c8b68537652a0e04ffd436e450c3ce37b8b2f00680e670b2f43047f82403` |
| `ArraysBridge.lean` | `1ae15bcd4d296c66b91c0dce6f5f06381dc1bbaf6b5132a2cf3209898dd0ba78` |
| `OneColumnExtension.lean` | `7e18fb46a8cd902de9dde0866b92154611c3e4646c2b90ce67ba989e5fd58989` |
| `RowCount.lean` | `3a590a01f37f8a565f45d3a763d203ba28e97e1523fdc7e386faba71d67a1152` |
| `PaddingBound.lean` | `d22870b4b4ae58b27f360c142ae4117aaf68f812cefc1417d36a5d4116bc7848` |
| `PaddingFourWitness.lean` | `f7ed2294277e7857367c747b416cbfd03b8726bf0db86dade943827f998b070c` |
| `Rule.lean` | `4108595577d2aaf875e4fa1333f679e645649d5ff7cf30e226615285d5cc41e2` |

In prior archival verification (`CITED`, not re-run inside this zero-Mathlib archive), the `ArraysLean` export passed the independent `nanoda 0.4.26` second kernel across `6,174` declarations (`export_sha256` `9a346068b0f1f04c8d215ae9df209f344ed7a85395b4aabf8f6cce2d846cac8b`). All theorems in the present archive are proved fresh and replayed live at `trustLevel = 0` inside the standalone zero-Mathlib Lean `4.34.1` module `lean/CoveringArrayExtensionCertified.lean`.

---

## 2. Covering-Array Extension Equivalence, Width, and Cover Bounds

### 2.1 The Class Lemma and Extension-to-Splitting Equivalence (`PROVED`)

Let $M : \mathrm{Fin}\,N \to \mathrm{Fin}\,k \to \mathrm{Bool}$ be a binary array. For any subset mask $S : \mathrm{Fin}\,k \to \mathrm{Bool}$ of cardinality $|S| = t$ and any target tuple $x : \mathrm{Fin}\,k \to \mathrm{Bool}$, $M$ **covers** $(S, x)$ if there exists a row $r$ with $M(r, j) = x(j)$ for all $j \in S$. The array has **strength $t$** (`Strength M t`) if it covers every pair $(S, x)$ with $|S| = t$. Given a candidate column $c : \mathrm{Fin}\,N \to \mathrm{Bool}$, denote by $\mathrm{appendCol}(M, c) : \mathrm{Fin}\,N \to \mathrm{Fin}(k+1) \to \mathrm{Bool}$ the array obtained by appending $c$ at index $k$. Say that $c$ **splits** $M$ at order $t$ (`Splits M c t`) if for every $t$-column mask $S$, every target tuple $x$, and every bit $b \in \{0, 1\}$, there exists a row $r$ agreeing with $x$ on $S$ and satisfying $c(r) = b$.

**Theorem 2.1 (Class Lemma and Extension Equivalence, `PROVED`; criterion `CITED` Kokkala 2017, Hiess 2024).**
*For every $N, k, t$, if `Strength M (t + 1)` holds, then for any column $c : \mathrm{Fin}\,N \to \mathrm{Bool}$,*
$$\mathrm{Strength}(\mathrm{appendCol}(M, c),\, t + 1) \iff \mathrm{Splits}(M, c, t).$$
*Consequently, $\mathrm{Extends}(M, t+1) \iff \exists c,\, \mathrm{Splits}(M, c, t)$, and in particular at $t+1 = 4$, $\mathrm{Extends}(M, 4) \iff \exists c,\, \mathrm{Splits}(M, c, 3)$. Moreover, strength is downward monotone: if $s \le t \le k$ and `Strength M t`, then `Strength M s`.*

*Proof sketch (fully mechanized in `class_lemma_and_extension_iff`).* Every $(t+1)$-subset $S$ of the $k+1$ columns either omits column $k$ (in which case `Strength M (t + 1)` already supplies every pattern) or contains column $k$ together with a $t$-subset $S'$ of the original $k$ columns (in which case covering $(S, x)$ for both values of $x(k)$ is identical to $c$ splitting the full $S'$-pattern class). Downward monotonicity pads any $s$-mask to a $t$-mask by inserting $t - s$ unused indices while $s \le t \le k$. $\square$

### 2.2 Strength-4 Definition Bridge and Exponential Width Bound (`PROVED`)

In the covering-array literature, strength 4 is formulated in three standard ways: (a) exact 4-element subset masks (`Strength M 4`), (b) at-most-4-element subset masks (`StrengthLe M 4`), and (c) ordered injective 4-tuples of columns (`CA4 M`).

**Theorem 2.2 (Strength-4 Equivalence and Width Bound, `PROVED`).**
1. *For every binary array $M$ with $k \ge 4$ columns, `Strength M 4`, `StrengthLe M 4`, and `CA4 M` are mutually equivalent.*
2. *Every binary strength-2 array $M$ with $N$ rows and $k$ columns satisfies $k \le 2^{N-1}$ (for $N = 0$, $k \le 1$). Consequently, every binary strength-4 array with $k \ge 4$ columns satisfies $k \le 2^{N-1}$ (compare Kleitman and Spencer 1973 for the tighter Sperner bound $\binom{N-1}{\lfloor N/2 \rfloor}$).*
3. *Concrete controls: the 16-row even-parity seed `paritySeed16x5` ($\mathrm{Fin}\,16 \to \mathrm{Fin}\,5 \to \mathrm{Bool}$) has strength 4 (`Strength paritySeed16x5 4`, and is non-extendible at strength 4, `COMPUTED`), whereas the $4 \times 4$ identity matrix `tiny4x4` does not have strength 4 (missing the all-zero 4-tuple).*

*Proof sketch (mechanized in `strength_four_defs_equiv_and_width_bound`).* For the width bound, map each column $j \in \mathrm{Fin}\,k$ to its row vector $v_j \in \{0, 1\}^N$ anchored by flipping all bits if $M(0, j) = 1$, leaving $N - 1$ free bits in rows $1, \dots, N-1$. If two distinct columns $j_1 \ne j_2$ had the same anchored vector, then on $(j_1, j_2)$ either every row would satisfy $M(r, j_1) = M(r, j_2)$ or every row would satisfy $M(r, j_1) \ne M(r, j_2)$, contradicting strength 2 on $\{j_1, j_2\}$. Injection into $\{0, 1\}^{N-1}$ yields $k \le 2^{N-1}$. *Remark:* because the all-zero anchored vector corresponds to a constant column, which is excluded by strength 2, the same injection actually yields $k \le 2^{N-1} - 1$ (leaving $-1$ to spare relative to the formalized bound $k \le 2^{N-1}$). $\square$

### 2.3 Repeated-Row Deletion and Uncolorable-Class Cover Bound (`PROVED`)

**Theorem 2.3 (Structural Reductions and Cover Bound, `PROVED`).**
1. *Repeated-row lemma:* If two distinct rows $r_1, r_2$ of $M$ are identical across all columns, then deleting row $r_2$ leaves a subarray $M'$ such that any splitting column for $M'$ extends to a splitting column for $M$ (assigning $r_2$ the same color as $r_1$); conversely, a duplicated row pair splits every class containing it once the pair is coloured $0/1$.
2. *Outside-column transfer:* If $M$ has strength $t+1$ and $j$ is any column outside a $t$-column class $E(S; x)$, then column $j$ itself takes both values $0$ and $1$ on $E(S; x)$.
3. *Uncolorable-class cover bound:* Suppose a collection of $m$ pattern classes $\{E(S_i; x_i)\}_{i=1}^m$ (each of arity $|S_i| \le s$) is already un-2-colorable (no binary column splits all $m$ classes). Then there exists a subset of $k' \le s \cdot m$ columns (their union) on which the restricted array already fails to extend. In particular, for $t = 3$ ($s = 2$, pair classes), any uncolorable set of $m$ pair classes is witnessed on at most $2m$ columns.

Mechanized in `repeated_row_and_uncolorable_class_cover`.

---

## 3. Minimal Hitting-Set Cores and Strength-2 Monotone Hypergraph Duality

### 3.1 Constructive Minimal Hitting Sets and Clutter Involution (`PROVED`)

Let $G$ be a finite list of masks (hyperedges) on a finite ground set $\mathrm{Fin}\,n$. A mask $Y$ **hits** $G$ (`Hits G Y`) if every edge $A \in G$ intersects $Y$ in at least one element. It is a **minimal hitting set** (minimal transversal) of $G$ (`MinHit G Y`) if `Hits G Y` holds and no proper submask $Z \subsetneq Y$ hits $G$. A list $G$ is a **clutter** (Sperner family) if no two distinct members are comparable by inclusion. Two families $G$ and $H$ are **dual** if the set of minimal hitting sets of $G$ equals the members of $H$ up to extensional mask equality; **monotone non-duality** (`NonDuality G H`) is the negation of that equality.

**Theorem 3.1 (Constructive Hitting-Set and Clutter Duality Foundations, `PROVED`).**
*Without `Classical.choice`, for every finite ground set $\mathrm{Fin}\,n$ and finite list of masks $G$:*
1. *Minimal hitting-set core existence (`minimal_hit_subset`):* Every hitting set $X$ of $G$ contains a minimal hitting set $Y \subseteq X$ (constructed explicitly by strong induction on $|X|$, testing whether any single-element erasure $X \setminus \{v\}$ still hits $G$).
2. *Local transversal criterion (`minimal_transversal_local_test`):* $Y$ is a minimal hitting set of $G$ if and only if $Y$ hits $G$ and for every $v \in Y$ there exists a witness edge $A \in G$ with $A \cap Y = \{v\}$.
3. *Transversal hitting equivalence (`hits_transversals_iff`):* A mask $X$ hits every minimal hitting set of $G$ if and only if $X$ contains some edge $A \in G$.
4. *Clutter involution (`transversals_involution`):* If $G$ is a clutter of nonempty edges and $H$ represents the minimal hitting sets of $G$, then the minimal hitting sets of $H$ are precisely the edges of $G$.
5. *Minimization soundness (`minimize_correct`):* Removing non-minimal edges from any finite list $L$ produces a clutter `minimize L` with identical hitting sets and identical minimal transversals.

Mechanized constructively in `minimal_hitting_set_and_duality_foundations`.

### 3.2 Forward Reduction from Strength-2 Extension to Non-Duality (`PROVED`)

Given a binary strength-2 array $M : \mathrm{Fin}(m+1) \to \mathrm{Fin}\,k \to \mathrm{Bool}$ (necessarily $m + 1 \ge 4$ when $k \ge 2$):

1. **Column-flip invariance:** Flipping every bit of a column $j$ preserves strength 2 and extendibility (`flipArr`). Flipping every column where row $0$ has bit $1$ produces an **anchored** strength-2 array whose row $0$ is identically $0$.
2. **Anchored set-family view:** Deleting the all-zero anchor row $0$ leaves a family $F : \mathrm{Fin}\,k \to \mathrm{Mask}\,m$ where $F(j)$ is the support of column $j$ on rows $1, \dots, m$. By Theorem 2.1, an extending column $c$ normalized by $c(0) = 0$ corresponds exactly to a support mask $X : \mathrm{Mask}\,m$ (`ValidSupport F X`) such that for every column $j$, $X$ meets $F(j)$, $F(j) \not\subseteq X$, and $X \not\subseteq F(j)$ (equivalently $X$ meets $F(j)$ and $\overline{F(j)}$, and is neither contained in nor contains $F(j)$).
3. **Primal and dual clutters:** Define the primal hypergraph $G = \mathrm{minimize}(\{F(j), \overline{F(j)} : j \in \mathrm{Fin}\,k\})$ (size $|G| \le 2k$) and the candidate bad-transversal list $H = \mathrm{minimize}(\{\mathrm{insert}(F(j), v) : j \in \mathrm{Fin}\,k, v \notin F(j)\}) \cap \mathrm{MinHit}(G)$ (size $|H| \le k \cdot m = k(N - 1)$). Any valid support $X$ yields a minimal hitting set of $G$ omitted by $H$, and conversely any minimal transversal of $G$ omitted by $H$ is a valid support $X$ (because hitting all complements $\overline{F(j)}$ prevents $X \subseteq F(j)$, while failing to equal any $\mathrm{insert}(F(j), v)$ prevents $F(j) \subseteq X$).

**Theorem 3.2 (Forward Strength-2 Clutter Reduction, `PROVED`).**
*For every binary strength-2 array $M$ with $N = m + 1$ rows and $k \ge 1$ columns, the explicitly constructed pair $(G, H)$ consists of clutters of nonempty edges on $\mathrm{Fin}\,m$ with $|G| \le 2k$, $|H| \le k(N - 1)$, every edge of $H$ a minimal hitting set of $G$, and*
$$\mathrm{Extends}(M, 2) \iff \mathrm{NonDuality}(G, H).$$

Mechanized in `strength2_forward_clutter_reduction`.

### 3.3 Total Reverse Reduction and Quasi-Polynomial Complexity Classification (`PROVED` / `CITED`)

For the reverse direction (building on Eiter and Gottlob 1995, Theorem 4.13, who credit Seymour): given any pair of finite edge lists $(G, H)$ on $\mathrm{Fin}\,n$, run the polynomial-time local check `localPairBool G H`, verifying that $G$ and $H$ are nonempty, duplicate-free clutters of nonempty edges with every $B \in H$ hitting $G$ minimally and every $A \in G$ hitting $H$ minimally.

- If `localPairBool G H` fails, then $(G, H)$ is already trivially non-dual (`NonDuality G H` holds), and `reverseTable G H` outputs the fixed extendible $4 \times 2$ strength-2 array `fixedYesArr` (`00, 01, 10, 11`).
- If `localPairBool G H` holds, construct the symmetric family `symFam G H` on $n + 2$ vertices $\{0, \dots, n-1, y, z\}$ with $1 + |G| + |H|$ columns: column $0$ is $\{y, z\}$; each $A \in G$ becomes $A \cup \{y\}$; each $B \in H$ becomes $B \cup \{z\}$. Anchoring `symFam G H` with an all-zero row produces a binary array on $n + 3 \le n + 4$ rows and $|G| + |H| + 1 \le |G| + |H| + 2$ columns. Every pair of columns exhibits all four patterns by the local-pair cross-intersection properties, so the anchored array has strength 2 unconditionally. Any valid support $X$ must split $\{y, z\}$: if $z \in X, y \notin X$ then $X \cap [n]$ is a transversal of $G$ containing no edge of $H$; symmetrically if $y \in X, z \notin X$ then $X \cap [n]$ hits $H$ without containing any edge of $G$, violating duality by clutter involution.

**Theorem 3.3 (Total Reverse Reduction, `PROVED`; core reverse direction `CITED` Eiter and Gottlob 1995 / Seymour).**
*For every $n$ and every pair of lists $(G, H)$ of masks on $\mathrm{Fin}\,n$, `reverseTable G H` produces a binary strength-2 array with $4 \le \mathrm{rows} \le n + 4$, $2 \le \mathrm{cols} \le |G| + |H| + 2$, and*
$$\mathrm{Extends}(\mathrm{reverseTable}(G, H), 2) \iff \mathrm{NonDuality}(G, H).$$

**Corollary 3.4 (Strength-2 Complexity Positioning, `PROVED` + `CITED`).**
*Because `EXT-2` reduces in polynomial size (and written polynomial time) to and from `NON-DUAL` (`PROVED` combinatorial reductions in Theorems 3.2 and 3.3), Fredman and Khachiyan (1996) (`CITED`) imply that `EXT-2` is decidable in quasi-polynomial time $M^{o(\log M)}$ where $M$ is the input bit-size. Consequently, if `EXT-2` is NP-hard under polynomial-time reductions (in particular, if there exists a polynomial-time Karp reduction from 3-SAT or `EXT-3` to `EXT-2`), then $\mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log n)})$ (equivalently, $\mathrm{NP} \not\subseteq \mathrm{QP}$ implies `EXT-2` is not NP-hard).*

*Remark (ETH status, `CONDITIONAL`):* Under the Exponential Time Hypothesis, this in particular rules out any polynomial-time Karp reduction from 3-SAT to `EXT-2`. On 26 October 2026, OpenAI publicly claimed a Lean-verified refutation of ETH; as of `2026-11-28`, that claim is under external review and remains unconfirmed. The ETH-free Fredman–Khachiyan consequence $\mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log n)})$ above is strictly stronger and holds regardless of how the ETH claim resolves.

Mechanized in `strength2_total_reverse_reduction` and exhaustively checked on 8 concrete cases in `data/small_exact_witnesses.json` (Section 6.1), including the 6-vertex 3-matching `local_pair_nondual_3matching_6v` control where `localPairBool = true` yet `NonDuality = true` and `Extends = true`, and the `k22_broken_local_pair_fallback` control exercising the `localPairBool = false` fallback branch.

---

## 4. Strength-3 Hub-Row Reduction and Strength Raising to All Fixed $t \ge 3$

### 4.1 The Strength-3 Hub-Row Reduction (`PROVED`)

Let $C_1, \dots, C_m$ ($m \ge 1$) be pairwise distinct 3-element clauses over a finite variable set $V = \mathrm{Fin}\,n$. Positive Not-All-Equal 3-Satisfiability (`NAESatisfiable`) asks for a truth assignment $s : V \to \{0, 1\}$ such that every clause $C_j$ contains both a variable assigned $0$ and a variable assigned $1$ (NP-complete by Lovász 1973 and Schaefer 1978).

Construct the binary array `HubArray clauses` as follows:

1. **Columns ($k = 4m + 2$):** Partition the columns into two sides of size $2m + 1$:
   - Side $0$ (Side A): root column $a_0$ and owned pair $(e_j, e'_j)$ for each clause $j \in \mathrm{Fin}\,m$.
   - Side $1$ (Side B): root column $b_0$ and owned pair $(f_j, f'_j)$ for each clause $j \in \mathrm{Fin}\,m$.
2. **Designated pairs ($6m + 1$ unordered pairs):**
   - For each clause $j$, the two **clause pairs** $\{e_j, e'_j\}$ (on Side 0) and $\{f_j, f'_j\}$ (on Side 1).
   - Every **link pair** $\{c, d\}$ on opposite sides where at least one of $c, d$ is a root ($a_0$ or $b_0$).
3. **Rows ($R = n + k + 2P$):**
   - **$k$ hub rows $h_g$ ($g \in \mathrm{HubCol}\,m$):** Row $h_g$ has entry $0$ in column $c$ if and only if $c$ lies on the opposite side from $g$ or $c = g$; otherwise $1$.
   - **$n$ variable rows $x_v$ ($v \in \mathrm{Fin}\,n$):** Row $x_v$ has entry $0$ in column $c$ if and only if $c$ is owned by a clause $j$ with $v \in C_j$; otherwise $1$.
   - **$2P$ doubled padding rows:** For every column subset $Y \subseteq \mathrm{Fin}\,k$ with $|Y| \le 3$ containing **no designated pair**, include two identical copies of the row $p_Y$ that is $0$ on $Y$ and $1$ outside $Y$.

**Why Strength 3 Holds Unconditionally:** For any three distinct columns $\{c, d, g\}$ and any target bits $(x, y, z) \in \{0, 1\}^3$, let $Y \subseteq \{c, d, g\}$ be the set of columns where the target bit is $0$.
- If $Y$ contains no designated pair, then $|Y| \le 3$ and $Y$ is independent of designated pairs, so the padding row $p_Y$ displays $(x, y, z)$ directly.
- Otherwise $Y$ contains a designated pair $\{c, d\}$ (with target bits $0, 0$) and a third column $g$ (with target bit $z$). By exact case analysis of `hub_designated_outside`:
  - For a link pair $\{c, d\}$ (opposite sides, at least one root), the zero-zero class $E(c, d; 0, 0)$ is exactly $\{h_c, h_d\}$ (no variable row is $0$ on a root, and no padding row covers a designated pair). Any third column $g \notin \{c, d\}$ lies on the side of one of $c, d$ and differs from it, so $h_c$ and $h_d$ disagree on column $g$, giving both $z = 0$ and $z = 1$.
  - For a clause pair (say $\{f_j, f'_j\}$ on Side 1), $E(f_j, f'_j; 0, 0) = H_0 \cup \{x_v : v \in C_j\}$, where $H_0$ is the set of all $2m + 1 \ge 3$ hub rows of Side 0. If $g$ is on Side 0, then $h_g \in H_0$ has $0$ in column $g$ while any other $h_{g'} \in H_0$ has $1$ in column $g$. If $g$ is on Side 1, every row of $H_0$ has $0$ in column $g$; for $z = 1$, if $g = b_0$ then any $v \in C_j$ (nonempty since $|C_j| = 3$) gives $x_v(b_0) = 1$, and if $g$ is owned by some clause $i \ne j$, distinctness of the 3-element clauses $C_i \ne C_j$ guarantees a variable $v \in C_j \setminus C_i$ with $x_v(g) = 1$.

**Why Extension Equals NAE-Satisfiability:** Every non-designated pair class $E(c, d; x, y)$ contains both copies of some doubled padding row $p_Y$ ($|Y| \le 2$).
- **($\Leftarrow$) Satisfiable implies extends:** Given an NAE coloring $s : \mathrm{Fin}\,n \to \mathrm{Bool}$, color $h_g \mapsto g.\mathrm{side}$, $x_v \mapsto s(v)$, and the two copies of each padding row with $0$ and $1$. Every non-designated class is split by its doubled padding row; every link class $\{h_c, h_d\}$ has opposite sides so receives $\{0, 1\}$; every Side-1 clause class $H_0 \cup \{x_v : v \in C_j\}$ has all of $H_0$ colored $0$ and some $v \in C_j$ with $s(v) = 1$; symmetrically every Side-0 clause class $H_1 \cup \{x_v : v \in C_j\}$ has $H_1$ colored $1$ and some $v \in C_j$ with $s(v) = 0$.
- **($\Rightarrow$) Extends implies satisfiable:** Given a splitting column $t$, every link class $\{h_c, h_d\}$ must receive distinct colors. In particular $t(h_{a_0}) \ne t(h_{b_0})$, every $h_e$ on Side 0 differs from $h_{b_0}$ (hence equals $t(h_{a_0}) =: a$), and every $h_f$ on Side 1 differs from $h_{a_0}$ (hence equals $\neg a$). Now splitting the Side-1 clause class $H_0 \cup \{x_v : v \in C_j\}$ forces some $v \in C_j$ with $t(x_v) = \neg a$, and splitting the Side-0 clause class $H_1 \cup \{x_v : v \in C_j\}$ forces some $w \in C_j$ with $t(x_w) = a$. Thus $s(v) := t(x_v)$ NAE-satisfies every clause.

**Theorem 4.1 (Hub-Row Strength and Extension Equivalence, `PROVED`).**
*For every $m \ge 1$ and every family of $m$ distinct 3-clauses over $\mathrm{Fin}\,n$, `HubArray clauses` has strength 3 unconditionally, and `Extends3 (HubArray clauses) <-> NAESatisfiable clauses`.*

Mechanized in `hub_strength_and_extension_iff_nae3sat`.

### 4.2 Totalized Output Reduction and Fixed Boundary Witnesses (`PROVED`)

To handle arbitrary raw clause lists `H : ListedInput` (including empty lists, duplicated clauses, or malformed clauses whose cardinality is not 3 or which contain duplicate variables):

- If any clause in `H` is malformed (not 3 distinct variables), output `OddParityArr` (`8 x 4`, all 4-bit words of odd Hamming weight). Every triple of columns determines the fourth bit uniquely, so `OddParityArr` has strength 3; its three 2-element classes $E(0, 1; 0, 0) = \{0001, 0010\}$, $E(0, 2; 0, 0) = \{0001, 0100\}$, and $E(0, 3; 0, 0) = \{0010, 0100\}$ form a 3-cycle on three rows, which cannot be 2-colored, so `OddParityArr` does not extend.
- If `H` is well-formed and has no clauses (`H.clauses = []`), output `CubeArr` (`8 x 3`, all 3-bit words), which has strength 3 and extends via the parity column $x_0 \oplus x_1 \oplus x_2$.
- Otherwise deduplicate `H.clauses` by extensional mask equality into $m \ge 1$ distinct 3-clauses and output `HubArray`.

**Theorem 4.2 (Totalized Hub-Row Reduction, `PROVED`).**
*`CubeArr` has strength 3 and extends; `OddParityArr` has strength 3 and does not extend; and for every `H : ListedInput`, `H.Output` has strength 3 and extends if and only if `H.SourceSatisfiable` (well-formed and NAE-satisfiable).*

Mechanized in `hub_total_output_reduction`.

### 4.3 Double-Padding Strength Raising to All Fixed Strengths $t \ge 3$ (`PROVED`)

Given any strength-$t$ array $M : \mathrm{Fin}\,N \to \mathrm{Fin}\,k \to \mathrm{Bool}$, define `raisedArr M t` on $k + 1$ columns and $N + 2 \sum_{i=0}^{t+1} \binom{k}{i}$ rows:

- The leading $N$ rows are $M$ with a new final column equal to $0$.
- For every mask $W : \mathrm{Fin}\,k \to \mathrm{Bool}$ with $|W| \le t + 1$ (enumerated without duplicates by `padMasks k (t + 1)`), append two identical copies of the row whose leading $k$ bits are $\overline{W}$ (i.e., $0$ on $W$ and $1$ outside $W$) and whose final column is $1$.

**Theorem 4.3 (Strength Raising and Exact Size Bounds, `PROVED`).**
*For every binary array $M : \mathrm{Fin}\,N \to \mathrm{Fin}\,k \to \mathrm{Bool}$ and every $t \in \mathbb{N}$:*
1. *If `Strength M t`, then `Strength (raisedArr M t) (t + 1)`.*
2. *For every $t = s + 1 \ge 1$, if `Strength M (s + 1)`, then `Extends (raisedArr M (s + 1)) (s + 2) <-> Extends M (s + 1)`.*
3. *The row count equals $N + 2 \sum_{i=0}^{t+1} \binom{k}{i} \le N + 2(k + 1)^{t+1}$.*
4. *Exact low-strength polynomial identities:*
   $$6 \sum_{i=0}^{3} \binom{k}{i} = k^3 + 5k + 6 \quad (t = 2 \to 3), \qquad 24 \sum_{i=0}^{4} \binom{k}{i} + 2k^3 = k^4 + 11k^2 + 14k + 24 \quad (t = 3 \to 4).$$

*Proof sketch (mechanized in `raising_reduction_and_size_bound`).* Any $(t+1)$-subset of columns either omits the new column $k$ (covered directly by a padding row whose mask $W$ records the zero-positions of the target word, since $|W| \le t + 1$), or contains column $k$ paired with a $t$-subset of the original $k$ columns: if the target bit in column $k$ is $0$, `Strength M t` supplies the pattern among the leading $N$ rows; if the target bit in column $k$ is $1$, a padding row with $|W| \le t \le t + 1$ supplies it. For extendibility at $t = s + 1$: any extending column $c$ of $M$ extends to `raisedArr` by giving the two copies of every padding row colors $0$ and $1$; conversely, restricting any extending column $d$ of `raisedArr` to the leading $N$ rows splits every $s$-class of $M$ because every $(s+1)$-class with final column $0$ lies entirely inside the leading $N$ rows. $\square$

**Corollary 4.4 (NP-Completeness at Every Fixed Strength $t \ge 3$, `PROVED` combinatorial core / `CONDITIONAL` written bit-time).**
*Composing Theorem 4.2 (`NAE-3SAT -> EXT-3`, with $k = 4m + 2$ columns and $O(m^3)$ rows) with $t - 3$ applications of Theorem 4.3 (each adding 1 column and at most $2(k+1)^t$ rows, which is polynomial in $k$ for fixed $t$) yields a polynomial-size reduction from Positive NAE-3SAT to `EXT-t` for every fixed strength $t \ge 3$. Membership in NP is immediate (verifying a candidate column checks all $\binom{k}{t-1} 2^{t-1}$ classes in time $O(N k^{t-1})$). Because the dense-table bit-time algorithm is written rather than mechanized in Lean, the full Turing-machine NP-completeness statement rests on the Lean-proved combinatorial reductions together with the written runtime bound.*

---

## 5. Exact Row-Count / Padding Cubic Bounds and `PaddingFour` Threshold-4 Counterexample

### 5.1 Exact Cubic Upper Bounds and Exact Hub-Row Refinement (`PROVED` / `COMPUTED`)

For a well-formed hub-row instance with $n$ variables and $m$ distinct 3-clauses, let $k = 4m + 2$ be the column count, $P = |\mathrm{hubPadList}\,m|$ the number of independent column subsets of size $\le 3$, and $R = n + k + 2P$ the total row count.

**Theorem 5.1 (Exact Hub-Row Count and Cubic Padding Bound, `PROVED`).**
*For every $n, m \in \mathbb{N}$ with $k = 4m + 2$:*
1. *$|\mathrm{allHubCols}\,m| = k$ and $2 \binom{k}{2} + k = k^2$.*
2. *$6 \bigl(1 + k + \binom{k}{2} + \binom{k}{3}\bigr) = k^3 + 5k + 6$, with exact integer divisibility $6 \mid (k^3 + 5k + 6)$ and $3 \mid (k^3 + 8k + 6)$.*
3. *Cleared-denominator equivalence:*
   $$R \le n + \frac{k^3 + 8k + 6}{3} \iff 3R \le 3n + k^3 + 8k + 6.$$
4. *Upper bounds:*
   $$P \le 1 + k + \binom{k}{2} + \binom{k}{3} = \frac{k^3 + 5k + 6}{6}, \qquad R = n + k + 2P \le n + \frac{k^3 + 8k + 6}{3}.$$

Mechanized in `hub_row_count_and_padding_cubic_bound`.

**Exact Closed-Form Padding Refinement (`COMPUTED` & exact inclusion-exclusion):** Because `HubArray` excludes subsets containing any of the $6m + 1$ designated pairs — forming a designated-pair graph $D_m$ on $4m + 2$ vertices consisting of the edge $\{a_0, b_0\}$, $m$ disjoint pairs $\{e_j, e'_j\}$ each joined to $b_0$, and $m$ disjoint pairs $\{f_j, f'_j\}$ each joined to $a_0$ — the excluded subsets of size $\le 3$ are counted directly: $6m + 1$ excluded pairs plus $20m^2$ excluded triples (by inclusion-exclusion over the $6m + 1$ edges, $4m^2 + 6m$ wedges, and $2m$ triangles $\{e_j, e'_j, b_0\}, \{f_j, f'_j, a_0\}$ of $D_m$), giving $20m^2 + 6m + 1$ excluded subsets in total and the exact formula:
$$P_{\mathrm{exact}}(m) = \frac{k^3 + 5k + 6}{6} - (20m^2 + 6m + 1) = \frac{32m^3 - 12m^2 + 16m + 9}{3}.$$

This exact formula matches all `11` hub-row benchmarks in `data/hub_row_benchmarks.json` (`COMPUTED`, verified live by `scripts/verify_bundle.py`), summarized below:

| Benchmark | Branch | $n$ | $m$ | $k$ | Exact $P$ | Cubic UB $\lfloor(k^3+5k+6)/6\rfloor$ | Exact $R$ | Cubic Row UB | Extends / NAE-Sat |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `no clauses` | `empty_cube` | 0 | 0 | 3 | 0 | — | 8 | — | `true` / `true` |
| `malformed clause` (`aab`) | `malformed_odd_parity` | — | — | 4 | — | — | 8 | — | `false` / — |
| `one clause` (`abc`) | `hub_array` | 3 | 1 | 6 | 15 | 42 | 39 | 93 | `true` / `true` |
| `one clause written twice` | `hub_array` | 3 | 1 | 6 | 15 | 42 | 39 | 93 | `true` / `true` |
| `two clauses sharing two variables` | `hub_array` | 4 | 2 | 10 | 83 | 176 | 180 | 366 | `true` / `true` |
| `every triple of four points` | `hub_array` | 4 | 4 | 18 | 643 | 988 | 1,308 | 1,998 | `true` / `true` |
| `five clauses abc abd abe abf def` | `hub_array` | 6 | 5 | 22 | 1,263 | 1,794 | 2,554 | 3,616 | `true` / `true` |
| `Fano plane minus one line` | `hub_array` | 7 | 6 | 26 | 2,195 | 2,952 | 4,423 | 5,937 | `true` / `true` |
| `Fano plane` | `hub_array` | 7 | 7 | 30 | 3,503 | 4,526 | 7,043 | 9,089 | `false` / `false` |
| `Fano plane plus the clause abc` | `hub_array` | 7 | 8 | 34 | 5,251 | 6,580 | 10,543 | 13,201 | `false` / `false` |
| `every triple of five points` ($K_5^{(3)}$) | `hub_array` | 5 | 10 | 42 | 10,323 | 12,384 | 20,693 | 24,815 | `false` / `false` |

### 5.2 Threshold-4 Counterexample for Size-4 Padding (`PaddingFour`, `PROVED`)

A natural question is whether the cubic upper bound $P \le (k^3 + 5k + 6)/6$ and row bound $R \le n + (k^3 + 8k + 6)/3$ are merely slack artefacts that would still hold if the hub-row padding threshold were relaxed from $|Y| \le 3$ to $|Y| \le 4$ (for example, when testing a direct strength-4 hub-row variant). They fail strictly already at $m = 4, k = 18$:

**Theorem 5.2 (`PaddingFour` Threshold-4 Counterexample at $m = 4, k = 18$, `PROVED`).**
*At $m = 4$ ($k = 18$ columns), there are $2m = 8$ owned clause-pair slots $\{(e_j, e'_j), (f_j, f'_j) : j \in \mathrm{Fin}\,4\}$. Selecting any 4 distinct slots ($\binom{8}{4} = 70$ choices) and 1 column from each selected slot ($2^4 = 16$ choices) produces $70 \times 16 = 1,120$ pairwise distinct 4-element subsets of $\mathrm{Fin}\,18$ that contain no designated pair (since neither root $a_0, b_0$ is chosen and at most one column is chosen from each owned pair). Therefore, any complete list $P_4$ of valid independent subsets of size $\le 4$ satisfies*
$$|P_4| \ge 1,120 > 988 = \frac{18^3 + 5 \cdot 18 + 6}{6}, \qquad 18 + 2 |P_4| \ge 2,258 > 1,994 = \frac{18^3 + 8 \cdot 18 + 6}{3}.$$

Mechanized constructively via an explicit injection `Fin 1120 -> Fin P4.length` in `padding_four_tightness_witness_and_counterexample`, with planted false controls 1 and 2 in `lean/CoveringArrayExtensionCertified_planted_fail.lean` independently refuted by kernel `decide`.

---

## 6. Small-Parameter Witnesses, Controls, Verification, and References

### 6.1 Concrete Non-Extendibility and Exactness Witnesses (`PROVED` / `COMPUTED`)

All small-parameter witnesses are stored in `data/small_exact_witnesses.json` (SHA-256 `026e55f44a42e67de572ebdcce0a93f6b17e7a17506f561a8762caf13dfe79da`):

1. **Non-Extendible $\mathrm{CA}(12; 3, 6, 2)$ (`PROVED` / `COMPUTED`):** Representative 7 from Colbourn, Kéri, Rivas Soriano, and Schlage-Puchta (2010, Discrete Applied Mathematics 158, 1158–1180), raw `array.txt` SHA-256 `4ae1cb38635dadc1f89c6f46f46026c46e18bbc96adce9459ad634692d8531a3`. Lean `4.34.1` proves `Strength3 ca12x6` and `¬ Extends3 ca12x6` via a sound constructive backtracking checker (`ca12_backtrack_sound` + kernel `decide`), while `scripts/verify_bundle.py` independently checks all $\binom{6}{3} \cdot 2^3 = 160$ triple-words and exhaustively tests all $2^{12} = 4,096$ candidate binary columns, confirming `0` extensions.
2. **Fano Plane vs. Fano Minus One Line (`PROVED` / `COMPUTED`):** Lean proves `¬ NAESatisfiable fanoClauses` (exhaustively over all $2^7 = 128$ assignments) and `NAESatisfiable fanoMinusOneClauses` (witnessing `s(v) = true` on $\{0, 1, 3\}$), matching the exact hub-row benchmark separation at $m = 7$ ($7,043 \times 30$, NO) vs. $m = 6$ ($4,423 \times 26$, YES).
3. **Fixed Hub Outputs & Strength-4 Controls (`PROVED` / `COMPUTED`):** `CubeArr` (`8 x 3`, strength 3, extends), `OddParityArr` (`8 x 4`, strength 3, does not extend), `paritySeed16x5` (`16 x 5`, strength 4, does not extend at strength 4), and `tiny4x4` (`4 x 4`, not strength 4).
4. **Strength-2 Monotone Duality Suite (`COMPUTED`):** Eight exact test cases covering forward array-to-clutter duality (`self_dual_triangle_4x3_nonextendible`, `fixed_yes_4x2_extendible`, `five_row_3col_extendible`) and reverse clutter-to-array duality (`k22_dual_clutters_exact`, `k22_missing_transversal_nondual`, `k22_broken_local_pair_fallback`, `k3_self_dual_clutter_exact`, and `local_pair_nondual_3matching_6v`, where the 6-vertex 3-matching $G = \{\{0,1\}, \{2,3\}, \{4,5\}\}$ and 6 of its 8 minimal transversals $H$ satisfy `localPairBool = true` yet remain non-dual and extendible).

### 6.2 Negative Controls and Reproducible Offline Verification (`PROVED` / `COMPUTED`)

- **Standalone Lean Planted Negative Controls (`6/6` refuted by kernel `decide`):** `lean/CoveringArrayExtensionCertified_planted_fail.lean` tests six false propositions (`1120 <= 988`, `2258 <= 1994`, `ca12NoValidFrom 12 [] = false`, Fano NAE-satisfiability, `tiny4x4` covering `0000`, and `(hubPadList 1).length = 14`); all six are refuted individually by kernel `decide`.
- **Isolated Python Planted Negative Controls (`9/9` rejected `rc = 1`):** `scripts/verify_bundle.py` spawns nine isolated `python -O -I` self-runs with planted faults (`NC1` `CA(12;3,6,2)` extendibility mutation, `NC2` hub-row cubic bound mutation, `NC3` `PaddingFour` bound mutation, `NC4` strength-2 duality verdict mutation, `NC5` Fano NAE verdict mutation, `NC6` `m = 1` padding count mutation, `NC7` tampered JSON SHA-256, `NC8` manuscript cubic-bound drift, `NC9` false `zero Quot.sound` claim in the Lean header comment). Every planted control exits with code `1`.
- **B3+ Anti-Spoofing Kernel Replay (`trustLevel = 0`):** `lean/CheckReplay.lean` replays all `948` local constants from a fresh `Init` base environment at `trustLevel = 0`, forbids custom axioms, opaque constants, unsafe constants, and `Classical.choice`, and checks FIPS 180-4 SHA-256 digests of canonical `(levelParams, Expr)` serializations for all `12` target theorem types and all `188` transitive local helper definitions; `scripts/verify_bundle.py` independently re-hashes every emitted canonical string in Python and cross-checks all `12/12` axioms against both the Bridge table above and the Lean source header.

### 6.3 References (`CITED`)

1. C. J. Colbourn, G. Kéri, P. P. Rivas Soriano, and J.-C. Schlage-Puchta (2010). Covering and radius-covering arrays: constructions and classification. *Discrete Applied Mathematics* 158(11), 1158–1180.
2. T. Eiter and G. Gottlob (1995). Identifying the minimal transversals of a hypergraph and related problems. *SIAM Journal on Computing* 24(6), 1278–1304 (Theorem 4.13, crediting P. Seymour).
3. M. L. Fredman and L. Khachiyan (1996). On the complexity of dualization of monotone disjunctive normal forms. *Journal of Algorithms* 21(3), 618–628.
4. B. Garn (2019). *Combinatorial Methods for Testing and Security* (doctoral thesis, TU Wien; Problem 5.1.6, Decisional Parameter Extension).
5. B. Garn and D. E. Simos (2017). Algebraic modelling of covering arrays. *Journal of Combinatorial Designs* / combinatorial testing literature (Problem 6).
6. M. Hiess (2024). *Extending Covering Arrays via SAT* (master's thesis, TU Wien).
7. M. Hiess and L. Kampel (2025). Covering array extension via satisfiability encodings. *Combinatorial Testing Literature*.
8. L. Kampel (2024). *Design and Analysis of Covering Array Algorithms* (doctoral thesis, TU Wien; Problem 2.4.2; with Kampel and Simos survey, Remark 47 and Problem 49).
9. L. Kampel, M. Hiess, I. S. Kotsireas, and D. E. Simos (2023). SAT-based column extension for covering arrays. *Combinatorial Design Theory Literature*.
10. D. J. Kleitman and J. Spencer (1973). Families of $k$-independent sets. *Discrete Mathematics* 6(3), 255–262.
11. K. Kobayashi, K. Kurita, and K. Wasa (2026). Conditional lower bounds for monotone dualization under the Exponential Time Hypothesis. `arXiv:2610.11473` (proof not audited in this deposit; note that OpenAI's 26 October 2026 claimed Lean-verified refutation of ETH is under external review and unconfirmed as of `2026-11-28`).
12. J. I. Kokkala (2017). *Classification of Combinatorial Objects* (doctoral thesis, Aalto University; Section 3.5).
13. J. Lawrence, R. N. Kacker, Y. Lei, D. R. Kuhn, and M. Forbes (2011). A survey of binary covering arrays. *Electronic Journal of Combinatorics* 18(1), Paper 84, `doi:10.37236/571`.
14. L. Lovász (1973). Coverings and colorings of hypergraphs. *Proceedings of the Fourth Southeastern Conference on Combinatorics, Graph Theory, and Computing*, Utilitas Mathematica, 3–12.
15. T. J. Schaefer (1978). The complexity of satisfiability problems. *Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978)*, 216–226.
16. G. Seroussi and N. H. Bshouty (1988). Vector sets for exhaustive testing of logic circuits. *IEEE Transactions on Information Theory* 34(3), 513–522, `doi:10.1109/18.6031` (full text not directly inspected in this deposit; no priority claimed against this work).
17. Sonny (2026). Companion computational deposit `gcy-p35-covering-arrays-can4-v1` (15 maximal-width `CAN(4, k, 2)` arrays and 66-Toffoli `GF(2^12)` DQI inverter). Zenodo, Version DOI `10.5281/zenodo.24574179`, Concept DOI `10.5281/zenodo.24574178` (disjoint computational work).
