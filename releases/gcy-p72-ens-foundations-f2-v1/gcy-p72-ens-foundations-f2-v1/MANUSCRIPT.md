# Algebraic Proof Complexity Foundations over F_2: Degree-Five Floor, Two-Bit Preservation, Column Theorem, Completion Floor, Product Survival, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p72-ens-foundations-f2-v1` (Version `1.0.0`, `2026-11-28`, `GCY-2` Standard)
- **AMS / MSC Classification:** `03F20`, `68Q15`, `13P10`, `03B35`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

---

## 1. Problem Statement, Claim Taxonomy, Integrity Anchor, and Bridge

### 1.1 Problem Statement and Literature Context

In propositional proof complexity, Cook (1971) formulated $\mathrm{P}$ versus $\mathrm{NP}$, and Cook and Reckhow (1979) tied super-polynomial lower bounds across all propositional proof systems to $\mathrm{NP} \neq \mathrm{coNP}$. Among algebraic proof systems, Hilbert's Nullstellensatz (`NS`) and Polynomial Calculus (`PC`), introduced and analyzed by Beame, Impagliazzo, Krajíček, Pitassi, and Pudlák (1994, 1996), Razborov (1998), Buss (1998), Beame and Riis (1998), Impagliazzo, Pudlák, and Sgall (1999), and Alekhnovich and Razborov (2001, 2003), refute an unsatisfiable system of Boolean polynomial equations $F \subseteq \mathbb{F}_2[x_0, \dots, x_{n-1}]/(x_i^2 - x_i)$ by expressing $1$ as a low-degree polynomial combination of the base generators, with degree lower bounds proved via **designs** (linear functionals $\ell$ with $\ell(1) = 1$ vanishing on all degree-bounded multiples of $F$).

To capture bounded-depth Frege proofs with modular counting gates ($\mathrm{AC}^0[p]$-Frege), Buss, Impagliazzo, Krajíček, Pudlák, Razborov, and Sgall (1996, 1997) introduced **Extended Nullstellensatz** (`ENS`), which adjoins fresh selector variables grouped into leveled extension blocks encoding disjunctions of bounded-degree polynomial arguments. Krajíček (2019, 2023, 2024) formalized the clean complete leveled package formulation (`Definition 2.1`, restriction monotonicity, and `Problem 3.5` / `4.4`, citing $d_{\mathrm{NS}}(\neg\mathrm{PHP}_n) \ge \lfloor n/2 \rfloor + 1$ in `Lemma 4.1` following Razborov 1998 and Impagliazzo, Pudlák, and Sgall 1999), and Krajíček (2026, `arXiv:2609.35927`) further studied reductions of $\mathrm{AC}^0[p]$-Frege lower bounds via pseudo-solutions of polynomial systems over finite fields. In a parallel Lean 4 formalization effort over $\mathbb{F}_2$, Braun (2026, `arXiv:2609.23015`) proved an exponential lower bound for the bit pigeonhole principle in resolution over parities ($\mathrm{Res}(\oplus)$). For pebbling formulas, de Rezende, Meir, Nordström, and Robere (2020, `arXiv:2001.02481`) proved that Nullstellensatz degree equals reversible pebbling space.

This deposit develops and machine-checks a unified, self-contained, zero-Mathlib Lean `4.34.1` and pure-Python stdlib foundation for **Extended Nullstellensatz over $\mathbb{F}_2$** covering five structural theorems and two supporting algebraic modules:

1. **Theorem A (Degree-Five Floor):** For every base system $F$ over $\mathbb{F}_2$ and every complete leveled extension package $E$, $C_D(F, E) = R_D(F)$ for all $D \le 4$, so extended refutation degree is at least $\min(d_{\mathrm{NS}}(F), 5)$, with exact sharpness witnessed at $D = 5$ on the height-4 Horn pyramid $H_4$.
2. **Theorem C2 (Two-Bit Preservation):** If every block of a leveled package $E$ depends on at most two ring variables across all its arguments, then $C_D(F, E) = R_D(F)$ at **every** budget $D \ge 0$, with exact sharpness witnessed at three variables by `TwoBit.Three` ($q \in C_5 \setminus R_5$).
3. **Theorem P and Corollary P2 (Product Survival and Inert Packages):** Pseudo-completions of disjoint packages compose multiplicatively on package unions (`Product Survival`), and any degree-1 completable package is inert inside arbitrary unions at every degree $D$ (`Corollary P2`).
4. **Theorem I / $I_D$ (Column Theorem at Every Budget $D$):** Any single package passing the pseudo-completion / rank test (`Lemma I.2_D`) against a fixed degree-$D$ base design $\ell$ preserves the obstruction alongside any number of passing packages (`Theorem I_D`), while `Proposition I.5` derives forced refusal from any sum certificate.
5. **Theorem G (Completion Floor, Mixed Substitution, and $\neg\mathrm{PHP}_n$ Lemmas G5–G6):** Any degree-$e$ completion $\sigma$ of $E$ maps $C_D(F, E)$ into $R_{D + (e-1)(D - c_F)}(F)$ (`Theorem G`), giving the explicit degree floor $D \ge \lceil (d_{\mathrm{NS}}(F) - c_F)/e \rceil + c_F$ (`Corollary G1`), functional $\neg\mathrm{PHP}_n$ threshold $n \ge 18$ ($e = 2$) and $n \ge 26$ ($e = 3$), restriction monotonicity and $m \le n$ gateway (`Lemma G5`), and the exact hole-symmetric design parity obstruction (`Proposition G6`: exists if and only if $D = 0$ or $(D = 1 \wedge n \equiv 1 \pmod 2)$).
6. **Supporting Modules (`TableDesigns` and `Pvnp` Pair Survival):** Standalone gadget sections, four stifling laws, channel soundness, and section retraction (`TableDesigns`), together with the exact cleared-denominator orthogonal-pair fiber identity $N \cdot p^{R+1} = p^{n+m}(p^R + p - 1)$, giving pair survival $\le 5/8$ over $\mathbb{F}_2$ at rank $R \ge 2$ and $\le (2p - 1)/p^2$ over $\mathbb{F}_p$ at rank $R \ge 1$ (`Pvnp`).
7. **Kernel-Checked and Pure-Python Exact Finite Witness Certificates (`SmallData`, $H_4$, $H_5$):** Sound kernel-checked finite witnesses for product survival (`SmallData`, $n_{\mathrm{old}} = 6, D = 3, |\ell_0| = 22$), the height-4 Horn pyramid degree-5 drop ($H_4$, $n_{\mathrm{old}} = 15, D = 5, |\ell_0| = 1,171$ proving $1 \notin R_5$, 502-row sum certificate across 4 packages, refusals `cert2`/`cert3`/`cert4` of sizes 11/10/17, forced refusal of $P_4$, and pure-Python exact $\mathbb{F}_2$ RREF confirming $1 \in R_6(H_4)$ over `35,424` rows of rank `9,907` so $d_{\mathrm{NS}}(H_4) = 6$), and the height-5 Horn pyramid completion-floor witness ($H_5$, $n_{\mathrm{old}} = 21$, Lean-certified 279-row extended refutation at $D = 7$, degree-2 completion $\sigma$ demonstrating Theorem G via $1 \in R_{13}$, direct 262-row base refutation $1 \in R_8$, and pure-Python exact `97,675`-state reversible-pebbling base design killing all `688,325` admitted $D = 7$ base rows so $1 \notin R_7(H_5)$ and $d_{\mathrm{NS}}(H_5) = 8$, certifying a genuine $8 \to 7$ extended degree drop).

**Scope Separation from Live Companion Deposit:** This deposit is strictly disjoint from the published live companion deposit `gcy-ens-count3-v1` by Sonny (2026, Zenodo DOI `10.5281/zenodo.24592841`), which investigates higher-arity base-dual density bounds, matching-complex loose-triangle Euler laws on $\mathrm{Count}_3(H)$, all-rank symplectic non-factorable annihilators, and Reed–Muller Seam-1B boundaries. Zero theorems, data files, or Lean modules are duplicated from `10.5281/zenodo.24592841`.

### 1.2 Claim Taxonomy

Every claim in this deposit carries one of five explicit evidence labels:

| Label | Meaning |
|---|---|
| `PROVED` | Verified inside the standalone zero-Mathlib Lean `4.34.1` kernel (`trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms) or by a complete, self-contained mathematical proof in this manuscript with every finite step checked by exact arithmetic. |
| `COMPUTED` | Verified deterministically offline by `scripts/verify_bundle.py` using pure Python 3 standard-library exact $\mathbb{F}_2$ and integer arithmetic (`0` third-party packages, `0` AST `assert` statements, `0` bytes written inside the unpacked folder). |
| `CONDITIONAL` | Follows from a `PROVED` theorem combined with an explicit external hypothesis or cited lower bound (such as Razborov 1998 / Impagliazzo–Pudlák–Sgall 1999 / Krajíček 2023, 2024 for $d_{\mathrm{NS}}(\neg\mathrm{PHP}_n) \ge \lfloor n/2 \rfloor + 1$). |
| `CITED` | Established in cited published/archival literature or prior archival verification logs, explicitly distinguished from results re-verified inside this standalone archive. |
| `OPEN` | Explicitly outside what is proved or verified in this archive. |

### 1.3 Cryptographic Integrity Anchor, Formal-to-Informal Bridge & Non-Goals

**Cryptographic Integrity Anchor:** The published SHA-256 digest of the release zip archive is the **root cryptographic integrity anchor** for this deposit. Verify the downloaded archive SHA-256 against the Zenodo record before unpacking. Once unpacked, `scripts/verify_bundle.py` enforces exact file and directory manifest parity (`10` files, `3` directories, zero stray entries), `SHA256SUMS.txt` verification across all `9` sealed payload files, pinned SHA-256 verification of both JSON data certificates (`data/ens_witness_certificates.json` SHA-256 `a4594b4eab1d33da385778686fa1948841f6aca738854048c6029a923c0bca70`, `data/f2_exact_benchmarks.json` SHA-256 `432e7c68a492412f53666037c305e616439239c30e7c749f0abfecd13d1d67c7`), cross-artifact parity across `MANUSCRIPT.md`, `README.md`, and the Lean source header, `9/9` isolated `python -O -I` planted negative controls, and live standalone zero-Mathlib Lean `4.34.1` kernel replay (`trustLevel = 0`, `1465` local constants, `12/12` canonical theorem type SHA-256 pins, `241/241` transitive local helper SHA-256 pins, `0 Classical.choice`, `6/6` standalone planted Lean controls refuted by kernel `decide`).

**Formal-to-Informal Bridge (`lean/EnsFoundationsF2Certified.lean`, `1465` local constants, `0 Classical.choice`):**

| Lean Target (`EnsFoundationsF2Certified.*`) | Exact Axioms | Formal Statement Verified at `trustLevel = 0` | Informal Bridge Role |
|---|---|---|---|
| `boolean_ring_and_row_calculus_foundations` | `[propext, Quot.sound]` | Boolean idempotence $p^2 = p$, $(1+p)p = 0$, constructive cube uniqueness, `mul_mem_W` ($W_D \to W_{D+k}$), and `W_union_decomp` | Core $\mathbb{F}_2[x]/(x_i^2 - x_i)$ ring & charged row calculus (Section 2.1) |
| `theorem_a_degree_five_floor` | `[propext, Quot.sound]` | For every base $F$ and complete leveled package $E$, $C_D(F, E) \leftrightarrow R_D(F)$ for $D \le 4$; $\mathrm{HasExtRefutation}(D \le 4) \implies R_D(1)$ | Theorem A: Degree-Five Floor $d_{\mathrm{ENS}}(F, E) \ge \min(d_{\mathrm{NS}}(F), 5)$ (Section 2.2) |
| `theorem_c2_two_bit_preservation` | `[propext, Quot.sound]` | Constructive Two-Point Lemma (`lemma3_twoPoint`), `theoremC2` ($C_D \leftrightarrow R_D$ at all $D$ for $\le 2$-variable blocks), 3-variable affine impossibility, and `TwoBit.Three` witness ($q \in C_5 \setminus R_5$) | Theorem C2: Two-Bit Preservation & 3-variable sharpness (Section 3) |
| `theorem_p_product_survival_and_cor_p2_inert` | `[propext, Quot.sound]` | Binary and finite-list product survival (`IsPseudoCompletion.union`, `unionList`), `BaseCompletion` inertness (`corollaryP2_inert`), and `BaseCompletion.isPseudoCompletion` | Theorem P (Product Survival) & Corollary P2 (Inert Packages) (Section 4.1) |
| `theorem_i_column_theorem_all_degrees` | `[propext, Quot.sound]` | `lemmaI2_general` (all budgets $D$), `lemmaI2_D` (truncation at $D$), `theoremI_D` (multi-package Column Theorem), and `forced_refusal_step` (Prop I.5) | Theorem I / $I_D$ (Column Theorem at Every Budget $D$) (Section 4.2) |
| `theorem_g_completion_floor_and_mixed_substitution` | `[propext, Quot.sound]` | `mixedSubstitution` (Lemma G3), `completionFloor` ($C_D \subseteq R_{D + (e-1)(D - c_F)}$), `completionFloor_degree`, unconditional Theorem A floor, telescoping (Lemma G2), and `completionColumn` (Cor G4) | Theorem G (Completion Floor) & Lemmas G2–G4 (Section 5.1) |
| `php_restriction_monotonicity_gateway_and_parity_obstruction` | `[propext, Quot.sound]` | `completionFloor_php`, thresholds `n >= 18` ($e=2$) & `n >= 26` ($e=3$), `php_gateway` ($m \le n$, Lemma G5), and `parityObstruction` ($D = 0 \vee (D = 1 \wedge n \equiv 1 \pmod 2)$, Prop G6) | Functional $\neg\mathrm{PHP}_n$: Cor G1-PHP, Lemma G5, Prop G6 (Section 5.2) |
| `table_designs_sections_stifling_and_retraction` | `[Quot.sound]` | Sections for `tdIdx`, `tdMaj`, `tdIp`; all four stifling laws (`selector`, `data_left`, `data_right`, `majority_first`); channel soundness & section retraction | `TableDesigns` gadget sections, stifling & retraction (Section 6.1) |
| `pair_survival_exact_counting_bounds` | `[propext, Quot.sound]` | Exact cleared-denominator identity $N \cdot p^{R+1} = p^{n+m}(p^R + p - 1)$, $8N \le 5 \cdot 2^{n+m}$ ($p = 2, R \ge 2$), $p^2 N \le (2p - 1) p^{n+m}$ ($p \ge 2, R \ge 1$), and concrete matrix counts (`40`, `45`, `33`) | `Pvnp` exact pair-survival counting bounds (Section 6.2) |
| `small_column_theorem_product_survival_witness` | `[propext, Quot.sound]` | Kernel-checked `SmallData` ($n_{\mathrm{old}} = 6, D = 3$): base design `smEllSet`, pseudo-completions `smPhi1` & `smPhi2`, and $\neg\mathrm{HasExtRefutation}(P_1 \cup P_2)$ | Finite Product Survival / Column Theorem witness (Section 7.1) |
| `horn_pyramid_h4_degree_five_drop_and_refusals` | `[propext, Quot.sound]` | Kernel-checked $H_4$ ($n_{\mathrm{old}} = 15, D = 5$): base design (`1,171` support) $\implies 1 \notin R_5$, 502-row extended refutation in $P_1 \cup P_2 \cup P_3 \cup P_4$, refusals of $P_2, P_3, P_4$, and forced refusal of $P_4$ | Height-4 Horn pyramid $D = 5$ sharpness & refusal witness (Section 7.2) |
| `horn_pyramid_h5_completion_floor_certificate` | `[propext, Quot.sound]` | Kernel-checked $H_5$ ($n_{\mathrm{old}} = 21$): 279-row extended refutation at $D = 7$ via $P_{25}$, degree-2 completion $\sigma$, Theorem G demonstration $1 \in R_{13}$ (weaker than direct $R_8$), and direct 262-row base refutation $1 \in R_8$ | Height-5 Horn pyramid completion-floor witness (`1 \notin R_7` certified `COMPUTED` in `scripts/verify_bundle.py`, matching `CITED` reversible pebbling; Section 7.3) |

**Explicit Non-Goals and Open Walls (`OPEN`):**

1. **$\mathrm{P} \neq \mathrm{NP}$, $\mathrm{NP} \neq \mathrm{coNP}$, Frege, Extended Frege, and $\mathrm{AC}^0[2]$-Frege (`OPEN`):** Nothing in this archive establishes $\mathrm{P} \neq \mathrm{NP}$, $\mathrm{NP} \neq \mathrm{coNP}$, or unconditional super-polynomial lower bounds for $\mathrm{AC}^0[2]$-Frege, Frege, or Extended Frege.
2. **Unbounded-Extension ENS Lower Bounds Beyond Scoped Hypotheses (`OPEN`):** Theorem A caps unconditional degree preservation at $D \le 4$ (and fails at $D = 5$, proved here on $H_4$); Theorem C2 covers blocks using $\le 2$ ring variables (and fails at 3 variables, proved here via `TwoBit.Three`); Theorem G bounds degree per fixed completion degree $e$; and Theorem I / $I_D$ requires a package to pass the pseudo-completion / rank test against a fixed base design $\ell$. Establishing an unbounded-extension lower bound for arbitrary complete leveled packages on $\neg\mathrm{PHP}_n$ (or constructing an all-package witness family, i.e., **Witness Family Lemma W**) remains strictly **`OPEN`**.
3. **Relative Column Theorem $I'$ at $D \ge 6$ and Seven Ceiling Conjecture (`OPEN`):** Relative Column Theorem $I'$ for $D \ge 6$, the Seven Ceiling Conjecture ($C_5(F, E_1 \cup \dots \cup E_k) \subseteq R_7(F)$), and the general weak-shift conjecture remain **`OPEN`**.
4. **External Lower-Bound Inputs & Specialist Peer Review (`CITED` / `OPEN`):** The classical base Nullstellensatz lower bound $d_{\mathrm{NS}}(\neg\mathrm{PHP}_n) \ge \lfloor n/2 \rfloor + 1$ is `CITED` from Razborov (1998), Impagliazzo–Pudlák–Sgall (1999), and Krajíček (2023, 2024, Lemma 4.1) and entered as an explicit hypothesis in `completionFloor_php` (never assumed as an unproved axiom). Independent specialist peer review remains **`OPEN`**.

### 1.4 Archival Mathlib Corpus References (`CITED`, Not Bundled or Compiled Here)

The standalone zero-Mathlib Lean `4.34.1` core in `lean/EnsFoundationsF2Certified.lean` consolidates and re-proves from scratch the flagship algebraic theorem chain from Sonny's larger Mathlib-dependent Lean `4.34.1` corpus staged in the companion Tier-2 library `gcy-lean-proof-complexity-v1` (archive SHA-256 `cdf58be5321c6f9324cddbe16b8b0db66119819f4bf8fa2d78c181e9102b1cf8`, `128` `.lean` files, `1,578` unique namespace-normalized structural theorems `UniqS`, `0 sorry`, `0` custom axioms). For archival traceability only, selected canonical Mathlib source file SHA-256 digests from that unbundled archival corpus are listed below (`CITED`); those Mathlib-dependent files are **not** included in this archive and are **not** compiled by `scripts/verify_bundle.py`:

| Archival Module (Unbundled Mathlib Reference) | Archival SHA-256 (`CITED`) |
|---|---|
| `TheoremA/Main.lean` | `3948c9c926bb2158e1ea5fb781a536c613d84cfa248cfd6f6e1498a49b6f3bde` |
| `TheoremA/OneBlock.lean` | `e7df9b4308671b50a64be383e0263983732bd55fa279de0f223012764bfd600f` |
| `TwoBit/TwoVar.lean` | `345c34ae5202cc0b8fe031c348f7a19614cb1b87c4fdb5a9e91d3707e3655c4c` |
| `TwoBit/General.lean` | `49fbb829ce5cd863145d981320b5c8221a3004c8c893018b3528f5d7216066e2` |
| `TheoremP/TheoremP.lean` | `6e4b2f7a8dc11491d9df9774429292fedbf59304ec71768195bd36bbcb4a1e00` |
| `TheoremP/CorollaryP2.lean` | `9a571fe5d156b9892681a33893e3090b1feadc1001299dc57e782ef737ee51f9` |
| `TheoremI/TheoremI.lean` | `2d94e006264f3433aa15032f499328aa84e8aba42c8090a20795d97f39a85ca0` |
| `TheoremI/TheoremID.lean` | `ae659b95aadfe08a85ba7b8c984cf6314a71376fcc0638b96af8c01afe944935` |
| `TheoremI/TheoremIDPyr.lean` | `5fa74ecc0e8c94343c0f72f28a99c5baafa31c5022d3fd080172970ee45eb670` |
| `TheoremG/CompletionFloor.lean` | `d11b13af267db4b4a0731617f38b18f003760d977035e2edd075e7aaaa387477` |
| `TheoremG/PHP.lean` | `ee2b25bd44bc5f1dbf00f3b98fee1a67662f4eee2b631f6cf0d0e2b513c9e25b` |
| `TheoremG/Restriction.lean` | `ccff35fafac3171a4a96bbdb2a3fc1aba4a7170a0fc876e5d76e5a74a769790f` |
| `TheoremG/H5Instance.lean` | `7a4ee28545b47b78c470479d436d59c1b16ec5a57a251685ffec9f67896d86b1` |
| `Components/TableDesigns.lean` | `bab5bbc2c83f85e21d880a5f77f3bf4ba92c8ea309e5678a504ebc13fdf81b25` |
| `Pvnp/PairSurvival.lean` | `979761297a59cf99b03fb3b19f67b8e0130b43bf7314a0b92cbf47c86411552a` |

In prior archival verification (`CITED`, not re-run inside this zero-Mathlib archive), the archival Mathlib `Pvnp` export passed the independent `nanoda 0.4.26` second kernel across `26,311` declarations (`export_sha256` `967a62d7ed3fdcbe459ef28f015dde8074a713ab437732bb7209947dd0e090fd`). Every theorem claimed as `PROVED` in the present archive is proved fresh and replayed live at `trustLevel = 0` inside the standalone zero-Mathlib Lean `4.34.1` module `lean/EnsFoundationsF2Certified.lean`.

---

## 2. Boolean Polynomial Ring, Row Calculus, and Theorem A (Degree-Five Floor)

### 2.1 Bitmask Boolean Polynomial Ring and Charged Row Calculus (`PROVED`)

We model the multilinear Boolean quotient ring $B = \mathbb{F}_2[x_0, x_1, \dots]/(x_i^2 - x_i)$ constructively in `lean/EnsFoundationsF2Certified.lean` by representing each monomial $\prod_{i \in S} x_i$ as its natural-number bitmask $m = \sum_{i \in S} 2^i$ and each polynomial `BPoly` as a strictly increasing `List Nat` of present monomial masks. Addition is symmetric difference (`addTerms`, accelerated by linear-time `mergeXor` in kernel checkers), multiplication unions bitmasks (`a ||| b`) and cancels duplicates mod $2$, and the degree of a monomial is its popcount `monoDeg m`.

**Theorem 2.1 (Ring Laws, Cube Uniqueness, and Row Calculus, `PROVED`).**
1. *Boolean ring laws:* Every `p : BPoly` satisfies `p + p = 0`, `p * p = p`, and `(1 + p) * p = 0`.
2. *Constructive multilinear cube uniqueness (`0 Classical.choice`):* If `evalAt x p = false` for every Boolean assignment `x : Nat -> Bool`, then `p = 0` (proved constructively by evaluating at the indicator assignment of the smallest monomial in `p.terms`).
3. *Charged row span `W D G U`:* Given a list of charged generators $G = \{(f_j, c_j)\}$ and variable mask $U$, $W_D(G, U)$ is the $\mathbb{F}_2$-span of all rows $x_m \cdot f_j$ with $m \subseteq U$ and $|m| + c_j \le D$. For base system $F$ on variable mask `old`, $R_D(F) := W_D(F, \mathrm{old})$.
4. *Row Calculus Lemma 1(b) (`mul_mem_W`):* If $a$ has degree $\le k$ and variables in $U$, and $p \in W_D(G, U)$, then $a \cdot p \in W_{D + k}(G, U)$.
5. *Row Calculus Lemma 2 (`W_union_decomp`):* For disjoint packages $E_1, E_2$ over `old`, every $p \in W_D(F, E_1 \cup E_2)$ decomposes as $\sum (x_{s_2} \cdot w) + \sum (x_{s_1} \cdot v)$ with $s_2 \subseteq \mathrm{sel}(E_2)$, $|s_2| \le D$, $w \in W_{D - |s_2|}(F, E_1)$ and $s_1 \subseteq \mathrm{sel}(E_1)$, $|s_1| \le D$, $v \in W_{D - |s_1|}(F, E_2)$.

Mechanized in `boolean_ring_and_row_calculus_foundations`.

### 2.2 Complete Leveled Packages and Theorem A (`PROVED`)

Following Krajíček (2023, 2024, Definition 2.1), a **block** $B = (\mathrm{args}, \mathrm{sel})$ specifies $M$ argument polynomials $g_0, \dots, g_{M-1}$ and an $h \times M$ matrix of pairwise distinct fresh selector variables (`h >= 1`, `argDeg := max_j deg(g_j)`). Its **selector factor** and **companion generators** are
$$F_B := \prod_{u=0}^{h-1} \Bigl(1 + \sum_{j=0}^{M-1} r_{u,j} \, g_j\Bigr), \qquad \mathrm{companions}(B) := \bigl\{\bigl(g_i \cdot F_B,\; \deg(g_i) + h(\mathrm{argDeg}(B) + 1)\bigr)\bigr\}_{i=0}^{M-1}.$$
A **leveled package** `Leveled old Bs` orders its blocks $B_1, \dots, B_L$ so that every block's arguments lie in the variables already introduced (`old` plus earlier selectors) and its selectors are fresh and pairwise distinct. The **extended consequence space** on old variables at budget $D$ is
$$C_D(F, E) := \{\, p \in W_D(F \cup E.\mathrm{gens},\, \mathrm{old} \cup E.\mathrm{sel}) \mid \mathrm{VarsIn}(p, \mathrm{old}) \,\}.$$
An **extended refutation** at budget $D$ (`HasExtRefutation`) is $1 \in C_D(F, E)$.

**Theorem 2.2 (Theorem A — Degree-Five Floor, `PROVED`).**
*For every base system $F$ with variables in `old`, every complete leveled package $E$ (`Leveled old E.blocks`), every budget $D \le 4$, and every polynomial $p$ on `old`,*
$$C_D(F, E)(p) \iff R_D(F)(p).$$
*In particular, if $E$ yields an extended refutation of $F$ at budget $D \le 4$, then $F$ already has an ordinary Nullstellensatz refutation $1 \in R_D(F)$; equivalently, $d_{\mathrm{ENS}}(F, E) \ge \min(d_{\mathrm{NS}}(F), 5)$.*

*Proof sketch (mechanized in `theorem_a_degree_five_floor`).* By induction on the leveled block list from the top block downward, it suffices to peel one top block $B$ over ambient space $U$ and base generators $G$ at $D \le 4$. Because $h \ge 1$, any companion row of $B$ with `argDeg >= 1` has charge $\ge \deg(g_i) + 2$; if $h \ge 2$ or `argDeg >= 2`, the minimum charge forces either $h = 1, \mathrm{argDeg} \le 1$ (so every companion has charge $\ge 2$) or constant arguments `argDeg = 0` (which peel trivially by setting selectors to $1$ on a nonzero argument). In the remaining critical regime $h = 1, \mathrm{argDeg} \le 1, D \le 4$, every admitted companion multiplier has degree $\le 1$ in the fresh selectors $S = B.\mathrm{selectors}$, so the companion sum takes the parameterized form `parSum g r a b` with $a_i$ of degree $\le D - \deg(g_i) - 2$ and scalar selector couplings $b_{i,k} \in \mathbb{F}_2$. Extracting single-selector coefficients (`coef S (1 <<< r_k)`) and pair-selector coefficients (`coef S ((1 <<< r_k) ||| (1 <<< r_l))`) via the bit-substitution inclusion-exclusion identities (`coef_single_eq_substBit`, `coef_pair_eq_substBit`) yields $A_k = u + (u + v_k)(1 + g_k) \in W_{D-1}(G, U)$ and $B_{k,l} = g_l v_k + g_k v_l \in W_{D-2}(G, U)$. Summing $(1 + g_k) B_{k,i}$ weighted by $b_{i,k}$ and applying the Boolean ring identity `bpoly_ring_gu_id` gives $g_k u \in W_{D-1}(G, U)$, whence the ring identity `bpoly_ring_final_id` collapses $u \in W_D(G, U)$. Evaluating at $S = 0$ puts $p = P|_{S=0} + u \in W_D(G, U)$. $\square$

Exact $\mathbb{F}_2$ RREF checks (`data/f2_exact_benchmarks.json`) confirm $\dim R_D = \dim C_D$ across `D = 1..4` (`4=4`, `18=18`, `41=41`, `57=57`) on the 6-variable small base with a 3-variable accuracy-1 block, while Section 7.2 proves that the bound `D <= 4` is strictly sharp at `D = 5` on $H_4$.

---

## 3. Theorem C2 (Two-Bit Preservation) and Three-Variable Sharpness

### 3.1 Constructive Two-Point Lemma and Theorem C2 (`PROVED`)

A block $B$ is a **two-variable block** (`TwoVarBlock B`) if there exist two variable indices $a, b$ such that every argument $g \in B.\mathrm{args}$ depends only on $\{x_a, x_b\}$.

**Lemma 3.1 (Constructive Two-Point Lemma, `PROVED`).**
*For every $m \ge 0$ and every family of Boolean functions $G : \mathrm{Fin}\,m \to (\mathrm{Bool} \times \mathrm{Bool}) \to \mathrm{Bool}$, there exist affine linear functions $c_j : \mathrm{Bool} \times \mathrm{Bool} \to \mathrm{Bool}$ (degree $\le 1$) such that for every $\beta \in \{0, 1\}^2$,*
$$\bigoplus_{j=0}^{m-1} c_j(\beta) \, G_j(\beta) = \bigvee_{j=0}^{m-1} G_j(\beta).$$

*Proof sketch (mechanized constructively in `twoPoint_core` and `lemma3_twoPoint`).* On the 4-point Boolean square $\{0, 1\}^2$, the 3-dimensional affine space $\mathrm{span}_{\mathbb{F}_2}\{1, x, y\}$ takes arbitrary prescribed values on any **three** points. Hence for any Boolean function $g : \{0, 1\}^2 \to \{0, 1\}$ and any point $p \in \{0, 1\}^2$ with $g(p) = 1$, either $g \equiv 1$ on all four points, or $|\mathrm{supp}(g)| \le 3$ and there exists an affine linear function $a_p$ satisfying $a_p(\beta) \, g(\beta) = \mathbf{1}_{\beta = p}$ for all $\beta \in \{0, 1\}^2$ (`twoPoint_core`). If some $G_{j_0} \equiv 1$ on all four points, setting $c_{j_0} = 1$ and $c_j = 0$ ($j \neq j_0$) suffices. Otherwise every $G_j$ has support size $\le 3$; for each point $p \in \bigcup_j \mathrm{supp}(G_j)$, constructively choose the index $j(p)$ with $G_{j(p)}(p) = 1$ and its affine point-indicator $a_p$, and set $c_j := \bigoplus_{p : j(p) = j} a_p$. Because $\mathrm{span}_{\mathbb{F}_2}\{1, x, y\}$ is closed under XOR, every $c_j$ is affine of degree $\le 1$ and $\bigoplus_j c_j G_j = \bigoplus_{p \in \bigcup_i \mathrm{supp}(G_i)} \mathbf{1}_p = \bigvee_j G_j$ without `Classical.choice`. $\square$

**Theorem 3.2 (Theorem C2 — Two-Bit Preservation at All Budgets $D$, `PROVED`).**
*For every base system $F$ on `old`, every complete leveled package $E$ in which every block is a `TwoVarBlock`, every budget $D \ge 0$, and every polynomial $p$ on `old`,*
$$C_D(F, E)(p) \iff R_D(F)(p).$$

*Proof sketch (mechanized in `theorem_c2_two_bit_preservation`).* By induction along the leveled block chain, Lemma 3.1 lifts bottom-up to a global degree-1 affine completion $\sigma : \mathrm{sel}(E) \to B_{\le 1}(\mathrm{old})$ killing every companion $g_i \cdot F_B$ identically (`twoVar_completion`). Because $\sigma$ maps every selector to an old polynomial of degree $\le 1$, substituting $\sigma$ preserves `W` degree budgets (`affineCompletion_C_eq_R`), collapsing $C_D(F, E)$ back into $R_D(F)$ at every budget $D$. $\square$

Exact $\mathbb{F}_2$ RREF checks (`data/f2_exact_benchmarks.json`) verify a 2-level two-bit extension of $\neg\mathrm{PHP}_2$ (`n_old = 6`, 6 fresh selectors across 2 levels) preserving exact dimensions `3=3` (`D=1`), `21=21` (`D=2`), and `42=42` (`D=3`).

### 3.2 Exact Sharpness at Three Variables (`PROVED` / `COMPUTED`)

Theorem C2 fails sharply as soon as a single block depends on **three** variables:

1. **Affine impossibility (`threeVar_no_affine_fun`, `PROVED`):** Exhaustive kernel verification proves that no triple of affine linear forms $(a, b, c)$ in $(x, y, z)$ satisfies $x(1 + s) = y(1 + s) = z(1 + s) = 0$ for $s = a x + b y + c z$ on $\{0, 1\}^3$, whereas the degree-2 completion $a = 1$, $b = 1 + x$, $c = (1 + x)(1 + y)$ satisfies all three identically (`threeVar_deg2_completion`, `PROVED`).
2. **Concrete `TwoBit.Three` separation at $D = 5$ (`PROVED` / `COMPUTED`):** On `n_old = 4` variables (`tbThreeOld = 15`), take the single base generator $F = \{(1 + x_0 x_1 x_3,\, \text{charge } 3)\}$ and one 3-variable accuracy-1 block $B = ([x_0, x_1, x_2], [[4, 5, 6]])$. Exact $\mathbb{F}_2$ RREF (`data/f2_exact_benchmarks.json`) gives $\dim R_4 = 5 = \dim C_4$ (consistent with Theorem A) and $\dim R_5 = 11 < 12 = \dim C_5$ (`gap = 1`). In Lean `4.34.1`, `tbThree_q_in_C5` checks a 13-row degree-5 certificate producing
   $$q = x_1 + x_2 + x_0 x_2 + x_1 x_2 + x_0 x_1 x_2 + x_0 x_1 x_3 \in C_5(F, B),$$
   while `tbThree_q_not_in_R5` proves $q \notin R_5(F)$ because every admitted base row $x_m(1 + x_0 x_1 x_3)$ at budget $5$ has $|m| \le 2$, so neither $m$ nor $m \cup \{0, 1, 3\}$ can equal $\{0, 1, 2\}$ (monomial `7`), which appears in $q$.

---

## 4. Product Survival (Theorem P), Inert Packages (Corollary P2), and Column Theorem (Theorem I / $I_D$)

### 4.1 Pseudo-Completions, Product Survival, and Inert Packages (`PROVED`)

Fix a base functional $\ell : \mathrm{LinFun}$ (`LinFun` maps each monomial mask to a bit and extends linearly by XOR). A **base design** at budget $D$ (`IsBaseDesign old ℓ D F`) satisfies $\ell(1) = 1$ and $\ell(p) = 0$ for all $p \in R_D(F)$; an **extended design** (`IsDesign old ℓ D F E`) satisfies $\ell(1) = 1$ and vanishes on $W_D(F, E)$.

Given a package $E$, a **pseudo-completion** (`IsPseudoCompletion old ℓ D F E φ`) assigns to each selector monomial $s$ an old polynomial $\varphi(s)$ with $\varphi(0) = 1$, $\mathrm{VarsIn}(\varphi(s), \mathrm{old})$, and $\deg(\varphi(s)) \le |s|$, such that the linear map
$$\Psi_{\mathrm{old},\varphi}(p) := \sum_{m \in p} \varphi(m \setminus \mathrm{old}) \cdot x_{m \cap \mathrm{old}}$$
satisfies $\ell(\Psi_{\mathrm{old},\varphi}(p)) = 0$ for every $p \in W_D(F, E)$. Say $E$ **passes** $\ell$ at budget $D$ (`Passes old ℓ D F E`) if such a $\varphi$ exists. Notice that $\ell_\varphi(p) := \ell(\Psi_{\mathrm{old},\varphi}(p))$ is immediately an extended design for $E$, blocking extended refutations (`not_hasExtRefutation_of_isDesign`).

**Theorem 4.1 (Theorem P — Product Survival, and Corollary P2 — Inert Packages, `PROVED`).**
1. *Binary Product Survival (`IsPseudoCompletion.union`):* If $E_1, E_2$ have pairwise disjoint selector masks disjoint from `old` and $\varphi_1, \varphi_2$ are pseudo-completions for $(E_1, \ell)$ and $(E_2, \ell)$ at budget $D$, then the product map
   $$(\varphi_1 \otimes \varphi_2)(s) := \varphi_1(s \cap E_1.\mathrm{sel}) \cdot \varphi_2(s \cap E_2.\mathrm{sel})$$
   is a valid pseudo-completion for $(E_1 \cup E_2, \ell)$ at budget $D$.
2. *Finite-List Product Survival (`IsPseudoCompletion.unionList`):* Inductively, for any finite list of pairwise disjoint fresh packages $E_1, \dots, E_k$ all passing $\ell$ at budget $D$, their union $E_1 \cup \dots \cup E_k$ passes $\ell$ at budget $D$ and therefore cannot refute $F$ at budget $D$.
3. *Corollary P2 (Inert Packages, `corollaryP2_inert`):* If $E_1$ admits a degree-1 base completion (`BaseCompletion old E_1 σ`, i.e., $\sigma(r) \in B_{\le 1}(\mathrm{old})$ killing $E_1.\mathrm{gens}$), then for **every** base system $F$, **every** disjoint package $E_2$, and **every** budget $D$,
   $$C_D(F, E_1 \cup E_2) = C_D(F, E_2),$$
   and $\sigma$ automatically induces an all-design pseudo-completion `s ↦ substMono σ s` passing every base design $\ell$ (`BaseCompletion.isPseudoCompletion`).

Mechanized in `theorem_p_product_survival_and_cor_p2_inert`.

### 4.2 Theorem I / $I_D$ (Column Theorem at Every Budget $D$) and Proposition I.5 (`PROVED`)

The **Column Theorem** translates the existential condition `Passes old ℓ D F E` into a clean algebraic inclusion / linear-functional criterion at every budget $D$, and shows that passing packages compose without loss.

**Theorem 4.2 (Theorem I / $I_D$ — Column Theorem at Every Budget $D$, `PROVED`).**
1. *Lemma $I.2$ (all degrees, `lemmaI2_general`) and truncation (`lemmaI2_D`):* Suppose $\ell$ is a base design for $F$ at budget $D$. If $\varphi$ satisfies $\varphi(0) = 1$, $\mathrm{VarsIn}(\varphi(s), \mathrm{old})$, $\deg(\varphi(s)) \le |s|$, and $\ell(\Psi_{\mathrm{old},\varphi}(x_m g)) = 0$ for every companion $g \in E.\mathrm{gens}$ and every $m \subseteq \mathrm{old} \cup E.\mathrm{sel}$ with $|m| + g.\mathrm{charge} \le D$, then $\varphi$ is a pseudo-completion of $E$ at budget $D$ (`isPseudoCompletion_of_companions`), and the truncated map $\varphi_D(s) := \text{if } |s| \le D \text{ then } \varphi(s) \text{ else } 0$ remains a pseudo-completion (`lemmaI2_D`).
2. *Multi-package Column Theorem (`theoremI_D`):* If $E_1, \dots, E_k$ are pairwise disjoint fresh packages over `old` and every $E_i$ satisfies `Passes old ℓ D F E_i` against the same degree-$D$ base design $\ell$, then $\bigcup_{i=1}^k E_i$ admits no extended refutation of $F$ at budget $D$.
3. *Proposition I.5 (Forced Refusal Step, `forced_refusal_step`):* Suppose a finite list of packages $E_1, \dots, E_k$ and one additional package $E^*$ satisfy a sum certificate $\sum_{i=1}^k p_i + p^* = 1$ with $p_i \in C_D(F, E_i)$ and $p^* \in C_D(F, E^*)$. Then for **every** linear functional $\ell$ with $\ell(1) = 1$, if every $E_1, \dots, E_k$ passes $\ell$ at budget $D$, then $E^*$ **must** fail (`¬ Passes old ℓ D F E^*`).

Mechanized in `theorem_i_column_theorem_all_degrees` and instantiated on both `SmallData` (Section 7.1) and $H_4$ (Section 7.2).

---

## 5. Theorem G (Completion Floor), Mixed Substitution, and Functional $\neg\mathrm{PHP}_n$

### 5.1 Mixed Substitution (Lemma G3), Completion Floor (Theorem G), and Telescoping (`PROVED`)

A **degree-$e$ completion** of $E$ (`IsCompletion old e E σ`) assigns to each selector $r \in E.\mathrm{sel}$ an old polynomial $\sigma(r)$ with $\mathrm{VarsIn}(\sigma(r), \mathrm{old})$ and $\deg(\sigma(r)) \le e$ that kills every companion generator $g \in E.\mathrm{gens}$ under `selSubst E.sel σ`.

**Lemma 5.1 (Lemma G3 — Mixed Substitution, `PROVED`).**
*Let $\tau : \mathrm{Nat} \to B(\mathrm{old})$ satisfy $\deg(\tau(v)) \le e$ for $v \in S$ and $\deg(\tau(v)) \le 1$ for $v \notin S$ (with $e \ge 1$). Suppose every generator $f \in G$ either maps to $0$ under $\tau$ or satisfies $c \le f.\mathrm{charge}$ and $\tau(f.\mathrm{poly}) = f'.\mathrm{poly}$ for some $f' \in G'$ with $f'.\mathrm{charge} \le f.\mathrm{charge}$. Then for every $p \in W_D(G, U)$,*
$$\tau(p) \in W_{D + (e - 1)(D - c)}(G', U').$$

**Theorem 5.2 (Theorem G — Completion Floor and Corollaries, `PROVED`).**
*Assume $F$ has variables in `old`, every nonzero $f \in F$ has charge $\ge c_F$, and $E$ is fresh (`disjMask old E.sel = true`) with a degree-$e$ completion $\sigma$ ($e \ge 1$). Then:*
1. *Space inclusion (`completionFloor`):* For every budget $D$ and every $p \in C_D(F, E)$, $p \in R_{D + (e - 1)(D - c_F)}(F)$.
2. *Degree floor (`completionFloor_degree`):* If $d_{\mathrm{NS}}(F) \ge d$ and $c_F \le d$, then any extended refutation of $F$ via $E$ at budget $D$ satisfies
   $$\Bigl\lfloor \frac{d - c_F + (e - 1)}{e} \Bigr\rfloor + c_F \le D \qquad \text{(equivalently } \lceil (d - c_F)/e \rceil + c_F \le D\text{)}.$$
3. *Unconditional combination with Theorem A (`completionFloor_degree_with_theoremA`):* If $E$ is also complete leveled and $d_{\mathrm{NS}}(F) \ge 5$, then $D \ge \max\bigl(5,\, \lceil (d - c_F)/e \rceil + c_F\bigr)$.
4. *Telescoping and Completion Column (Lemma G2 & Corollary G4):* Composing a sequence of degree-$e_i$ completions yields a combined completion of degree $\prod_i e_i$ (`telescoping_completion`), and any degree-$e$ completion shifts any base design of degree $D + (e-1)(D - c_F)$ into a refutation barrier against $C_D(F, E)$ (`completionColumn`).

Mechanized in `theorem_g_completion_floor_and_mixed_substitution`.

### 5.2 Functional $\neg\mathrm{PHP}_n$: Corollary G1-PHP, Lemma G5, and Proposition G6 (`PROVED` / `COMPUTED` / `CONDITIONAL`)

For $n \ge 1$, the functional pigeonhole system $\neg\mathrm{PHP}_n$ (`phpN var n`) has $(n+1)n$ variables $x_{i,j}$ ($0 \le i \le n$, $0 \le j < n$) and generators:
- pigeon axioms $1 + \sum_{j=0}^{n-1} x_{i,j}$ (charge $1$) for each $i \in \{0, \dots, n\}$,
- hole-injectivity axioms $x_{i,j} x_{i',j}$ (charge $2$) for $i < i'$, and
- functionality axioms $x_{i,j} x_{i,j'}$ (charge $2$) for $j < j'$.

**Theorem 5.3 (Functional $\neg\mathrm{PHP}_n$ Floor, Restriction Monotonicity Gateway, and Parity Obstruction, `PROVED`).**
1. *Corollary G1-PHP (`completionFloor_php`, `PROVED` / `CONDITIONAL` on base lower bound):* Assuming the classical base lower bound $d_{\mathrm{NS}}(\neg\mathrm{PHP}_n) \ge \lfloor n/2 \rfloor + 1$ (`CITED` Razborov 1998; Impagliazzo–Pudlák–Sgall 1999; Krajíček 2023, 2024, Lemma 4.1), any fresh degree-$e$ completable package $E$ refuting $\neg\mathrm{PHP}_n$ at budget $D$ satisfies
   $$D \ge \Bigl\lfloor \frac{\lfloor n/2 \rfloor + e - 1}{e} \Bigr\rfloor + 1.$$
   This floor strictly surpasses the Theorem A barrier $D = 5$ (reaching $D \ge 6$) if and only if $n \ge 18$ for $e = 2$ and $n \ge 26$ for $e = 3$ (`floor_e2_passes_five`, `floor_e3_passes_five`, `PROVED`).
2. *Lemma G5 (Restriction Monotonicity and $m \le n$ Gateway, `PROVED`):* The partial-matching restriction `rhoLast var n` setting $x_{n+1,n} \mapsto 1$, $x_{n+1,j} \mapsto 0$ ($j < n$), $x_{i,n} \mapsto 0$ ($i \le n$), and fixing all variables of $\neg\mathrm{PHP}_n$ and all fresh selectors maps any extended refutation of $\neg\mathrm{PHP}_{n+1}$ at budget $D$ with package $E$ to an extended refutation of $\neg\mathrm{PHP}_n$ at the same budget $D$ with `E.mapArgs (rhoLast var n)` (`restrictionMonotonicity_step`). Inductively, if no fresh package refutes $\neg\mathrm{PHP}_m$ at budget $D$, then no fresh package refutes $\neg\mathrm{PHP}_n$ at budget $D$ for any $n \ge m$ (`php_gateway`).
3. *Proposition G6 (Parity Obstruction for Hole-Symmetric Designs, `PROVED`):* Say a linear functional $\ell$ is **hole-symmetric** (`IsHoleSymmetric var n ℓ`) if $\ell(x_{i,j}) = \ell(x_{i,0})$ for all $j < n$ and $\ell(x_{0,0} x_{1,j}) = \ell(x_{0,0} x_{1,1})$ for all $1 \le j < n$. Then a hole-symmetric degree-$D$ base design for $\neg\mathrm{PHP}_n$ exists **if and only if**
   $$D = 0 \quad \text{or} \quad (D = 1 \wedge n \equiv 1 \pmod 2).$$
   In particular, no hole-symmetric base design exists for $\neg\mathrm{PHP}_n$ at any $D \ge 2$: every base design at $D \ge 2$ must break hole symmetry (already on degree-1 terms when $n$ is even, and on degree-2 products when $n$ is odd).

Mechanized in `php_restriction_monotonicity_gateway_and_parity_obstruction`. Pure-Python exact $\mathbb{F}_2$ RREF (`data/f2_exact_benchmarks.json`) independently verifies exact Nullstellensatz degrees and row-space dimensions for $\neg\mathrm{PHP}_2$ (`6` vars, $d_{\mathrm{NS}} = 2$, dims `3, 21, 42`), $\neg\mathrm{PHP}_3$ (`12` vars, $d_{\mathrm{NS}} = 3$, dims `4, 64, 298, 794`), and $\neg\mathrm{PHP}_4$ (`20` vars, $d_{\mathrm{NS}} = 4$, dims `5, 145, 1295, 6195`), together with all 12 `(n, D)` pairs (`n = 2..5, D = 1..3`) of Proposition G6.

---

## 6. `TableDesigns` Gadget Sections and `Pvnp` Exact Pair-Survival Counting Bounds

### 6.1 `TableDesigns`: Sections, Stifling, Channel Soundness, and Retraction (`PROVED`)

Define the three standard Boolean communication/design gadgets:
- index gadget `tdIdx s a b := if s then b else a`,
- majority gadget `tdMaj a b c := (a && b) || (a && c) || (b && c)`, and
- 2-bit inner-product gadget `tdIp a b c d := xor (a && c) (b && d)`.

**Theorem 6.1 (`TableDesigns` Sections, Stifling, and Retraction, `PROVED`).**
1. *Explicit Boolean sections:* `tdIdx false x false = x`, `tdMaj false true x = x`, and `tdIp x false true false = x` for every $x \in \mathrm{Bool}$.
2. *Four stifling laws:* `tdIdx s false false = false`, `tdIdx s true true = true`; `tdIdx true a false = false`, `tdIdx true a true = true`; `tdIdx false false b = false`, `tdIdx false true b = true`; `tdMaj a false false = false`, `tdMaj a true true = true`.
3. *Channel soundness and section retraction:* For any relation $F : (I \to \mathrm{Bool}) \to \mathrm{Prop}$, gadget $g : B \to \mathrm{Bool}$, and section $s : \mathrm{Bool} \to B$ satisfying $\forall x,\, g(s(x)) = x$, the lifted channel `tdChannel F g (fun i => s (a i))` holds if and only if $F(a)$ holds.

Mechanized in `table_designs_sections_stifling_and_retraction`.

### 6.2 `Pvnp` Exact Orthogonal Pair-Survival Counting Bounds (`PROVED` / `COMPUTED`)

Let $f : \mathbb{F}_p^n \to \mathbb{F}_p^m$ ($p \ge 2, m \ge 1$) be a linear map of rank $R$ with kernel size $K$ satisfying $K \cdot p^R = p^n$. For $u \in \ker(f)$, all $p^m$ vectors $v \in \mathbb{F}_p^m$ satisfy $\langle f(u), v \rangle = 0$; for $u \notin \ker(f)$, $f(u) \neq 0$, so exactly $p^{m-1}$ vectors $v$ are orthogonal to $f(u)$. The exact orthogonal pair count is therefore $N = K \cdot p^m + (p^n - K) \cdot p^{m-1}$.

**Theorem 6.2 (Exact Pair-Survival Fiber Identity and Bounds over $\mathbb{F}_2$ and $\mathbb{F}_p$, `PROVED`).**
1. *Exact cleared-denominator fiber identity (`pair_count_exact_identity`):* Whenever $p \ge 2$, $m \ge 1$, and $K \cdot p^R = p^n$,
   $$N \cdot p^{R + 1} = p^{n + m} \cdot (p^R + p - 1), \qquad \text{i.e.,} \qquad \frac{N}{p^{n+m}} = \frac{1}{p} + \frac{1 - 1/p}{p^R}.$$
2. *$\mathbb{F}_2$ rank-2 ceiling (`f2_pair_survival_bound`):* For $p = 2, m \ge 1, R \ge 2$, $8 N \le 5 \cdot 2^{n+m}$ (orthogonal pair survival $\le 5/8$).
3. *General $\mathbb{F}_p$ rank-1 ceiling (`prime_pair_survival_bound`):* For $p \ge 2, m \ge 1, R \ge 1$, $p^2 N \le (2p - 1) p^{n+m}$ (orthogonal pair survival $\le (2p - 1)/p^2$).
4. *Concrete kernel-checked matrix witnesses (`concrete_pair_survival_witnesses`):* Explicit matrix enumerations verify `40 / 64 = 5/8` ($\mathbb{F}_2$, $3 \times 3$, rank $2$), `45 / 81 = 5/9` ($\mathbb{F}_3$, $2 \times 2$, rank $1$), and `33 / 81 = 11/27` ($\mathbb{F}_3$, $2 \times 2$, rank $2$).

Mechanized in `pair_survival_exact_counting_bounds` and verified across 7 additional concrete finite-field matrices (`p = 2, 3, 5, 7`) in `data/f2_exact_benchmarks.json`.

---

## 7. Kernel-Checked Witness Certificates, Negative Controls, and References

All three finite algebraic witness systems in `data/ens_witness_certificates.json` (SHA-256 `a4594b4eab1d33da385778686fa1948841f6aca738854048c6029a923c0bca70`) are verified **both** independently in pure Python stdlib (`scripts/verify_bundle.py`) **and** inside the standalone zero-Mathlib Lean `4.34.1` kernel via sound structurally recursive checkers (`checkBaseDesignSet`, `checkPseudoSet`, `checkRefusalSet`, `checkPartOk`, `checkIsCompletion`):

### 7.1 Witness 1 (`SmallData`): Product Survival & Column Theorem (`PROVED` / `COMPUTED`)

On `n_old = 6` variables (`smOld = 63`), `smBase` consists of 7 Horn-style generators (`3` charge-1 facts, `3` charge-3 implications, `1` charge-1 sink), with `D = 3`, two disjoint 1-block packages `smP1` (selectors `6, 7`) and `smP2` (selectors `8, 9`), and an explicit base design `smEllSet` supported on `22` monomials. Lean target `small_column_theorem_product_survival_witness` certifies:
- `IsBaseDesign smOld smEllSet.toLinFun 3 smBase`,
- `IsPseudoCompletion` for both `smP1` (`smPhi1`) and `smP2` (`smPhi2`), and
- by Theorem P (`IsPseudoCompletion.union`), $\neg\mathrm{HasExtRefutation}(\mathrm{smOld}, 3, \mathrm{smBase}, P_1 \cup P_2)$.

Pure-Python exact $\mathbb{F}_2$ RREF independently confirms $\dim R_3 = 41 = \dim C_3(P_1 \cup P_2)$ and $1 \notin C_3(P_1 \cup P_2)$.

### 7.2 Witness 2 ($H_4$): Height-4 Horn Pyramid Degree-5 Sharpness & Refusals (`PROVED` / `COMPUTED`)

On `n_old = 15` variables (`h4Old = 32767`), the height-4 Horn pyramid `h4Base` (`16` generators: `5` charge-1 bottom facts, `10` charge-3 triangle Horn implications, `1` charge-1 top sink) has exact base Nullstellensatz degree $d_{\mathrm{NS}}(H_4) = 6$. Together with four pairwise disjoint packages `h4P1`, `h4P2`, `h4P3`, `h4P4` (17 fresh selectors `15..31`, `n_total = 32`), Lean target `horn_pyramid_h4_degree_five_drop_and_refusals` certifies (`PROVED`):
- **Base design at $D = 5$:** `h4EllSet` (`1,171` support masks, matching the exact reversible-pebbling connected component $\mathrm{Comp}_5(\emptyset)$) satisfies `IsBaseDesign h4Old h4EllSet.toLinFun 5 h4Base`, proving $1 \notin R_5(H_4)$ ($d_{\mathrm{NS}}(H_4) \ge 6$, confirming Theorem A's floor is sharp at $D = 5$).
- **Extended refutation at $D = 5$:** A 502-row sum certificate (`129 + 69 + 194 + 110` rows across `h4P1`, `h4P2`, `h4P3`, `h4P4`) yields $p_1 + p_2 + p_3 + p_4 = 1$ with $p_i \in C_5(H_4, P_i)$, proving `HasExtRefutation h4Old 5 h4Base (P1 u P2 u P3 u P4)`.
- **Explicit refusal certificates:** Compact companion-row certificates (`cert2`: `11` rows, `cert3`: `10` rows, `cert4`: `17` rows) prove $\neg\mathrm{Passes}(H_4, \ell_0, 5, P_j)$ for $j \in \{2, 3, 4\}$.
- **Forced refusal (Prop I.5):** For **every** linear functional $\ell$ with $\ell(1) = 1$, if $P_1, P_2, P_3$ all pass $\ell$ at $D = 5$, then $P_4$ necessarily fails (`¬ Passes h4Old ℓ 5 h4Base h4P4`).

To close the upper bound $d_{\mathrm{NS}}(H_4) \le 6$ in-archive, `scripts/verify_bundle.py` independently runs exact $\mathbb{F}_2$ RREF over all `35,424` admitted base rows of $H_4$ at budget $D = 6$, confirming exact rank `9,907` and $1 \in R_6(H_4)$ (`COMPUTED`), establishing $d_{\mathrm{NS}}(H_4) = 6$ exactly.

### 7.3 Witness 3 ($H_5$): Height-5 Horn Pyramid Completion-Floor Witness & Exact Degree-8 Lower Bound (`PROVED` / `COMPUTED`)

On `n_old = 21` variables (`h5Old = 2097151`), the height-5 Horn pyramid `h5Base` (`22` generators: `6` charge-1 bottom facts, `15` charge-3 triangle Horn implications, `1` charge-1 top sink `20`, with `n_total = 24` and 3 fresh selectors `21, 22, 23` in package `h5P25`) has exact base Nullstellensatz degree $d_{\mathrm{NS}}(H_5) = 8$.

- **Lean `4.34.1` kernel certificates (`PROVED`, upper bounds and Theorem G demonstration):** Target `horn_pyramid_h5_completion_floor_certificate` certifies:
  - a `279`-row extended refutation at budget $D = 7$ (`HasExtRefutation h5Old 7 h5Base h5P25`),
  - an explicit degree-$e = 2$ completion `h5Sigma` (`IsCompletion h5Old 2 h5P25 (sigmaOf h5Sigma)`),
  - the Theorem G deduced base refutation $1 \in R_{13}(H_5)$ (since $D^* = 7 + (2 - 1)(7 - 1) = 13$; note that $1 \in R_{13}$ is weaker than the direct $1 \in R_8$ refutation and serves as a concrete kernel demonstration of Theorem G on a real instance), and
  - a direct `262`-row base Nullstellensatz refutation $1 \in R_8(H_5)$ (establishing $d_{\mathrm{NS}}(H_5) \le 8$).
- **Pure-Python exact $D = 7$ base design (`COMPUTED`, certifying $1 \notin R_7(H_5)$ and $d_{\mathrm{NS}}(H_5) = 8$):** Following the reversible-pebbling correspondence of de Rezende, Meir, Nordström, and Robere (2020, `CITED`), the indicator functional $\ell_0 = \mathbf{1}_{\mathrm{Comp}_7(\emptyset)}$ of the reversible-pebbling connected component of $\emptyset$ at pebble space $s = 7$ is a degree-7 base design whenever $\mathrm{Comp}_7(\emptyset)$ avoids the sink `20` (each source or Horn move $m \leftrightarrow m \cup \{v\}$ pairs the two terms of every admitted generator row within space $7$). Inside `scripts/verify_bundle.py`, exact BFS over `h5Base` computes $\mathrm{Comp}_7(\emptyset)$ (`97,675` states, $0 \in \mathrm{Comp}_7(\emptyset)$, sink `20` absent from all `97,675` states) and exhaustively verifies $\ell_0(x_\mu \cdot g) = 0$ across **all `688,325` admitted base rows** of $H_5$ at budget $D = 7$ (`COMPUTED`), directly certifying $1 \notin R_7(H_5)$ ($d_{\mathrm{NS}}(H_5) \ge 8$) inside the archive. Combined with the Lean-proved `262`-row $1 \in R_8(H_5)$, this certifies $d_{\mathrm{NS}}(H_5) = 8$ exactly and establishes a genuine in-archive certified $8 \to 7$ extended degree drop via the degree-2 completable package $P_{25}$.

### 7.4 Summary of Exact Verification & Negative Controls (`PROVED` / `COMPUTED`)

| Verification Layer | Exact Checks Executed | Result |
|---|---|---|
| Standalone Lean `4.34.1` compile (`-DwarningAsError=true`) | `lean/EnsFoundationsF2Certified.lean` (`1465` local constants) | `0` errors, `0` warnings, `0 sorry`, `0` custom axioms |
| Kernel Replay & B3+ Canonical `Expr` Pinning (`trustLevel = 0`) | `lean/CheckReplay.lean --emit-canonical` + Python SHA-256 re-hash | `12/12` targets, `241/241` transitive helpers, `0 Classical.choice` (`11` `[propext, Quot.sound]`, `0` `[]`, `0` `[propext]`, `1` `[Quot.sound]`) |
| Standalone Planted Lean Negative Controls | `lean/EnsFoundationsF2Certified_planted_fail.lean` (`6` false theorems) | `6/6` individually refuted by kernel `decide` |
| Pure-Python Stdlib Exact Verifier (`python -O -I`) | Stages 0–3: manifest, `SHA256SUMS.txt`, `SmallData`, $H_4$ (`1 ∉ R_5` + `35,424`-row rank-`9,907` `1 ∈ R_6`), $H_5$ (`ext7`, $\sigma$, `ns8` + `97,675`-state / `688,325`-row `1 ∉ R_7` base design), `PHP_2..4`, `G6`, min completion degrees, 7 RREF preservation checks, `TwoBit.Three`, `TableDesigns`, 7 pair-survival matrices, full parity | `0` AST `assert`s, `0` third-party imports, `0` bytes written inside unpacked folder |
| Isolated Planted Python Negative Controls (`python -O -I`) | `9` distinct injected faults (`NC1`–`NC9`) | `9/9` rejected with exit code `1` |

### 7.5 References

- [1] S. A. Cook (1971), "The complexity of theorem-proving procedures", *Proceedings of the 3rd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 151–158.
- [2] S. A. Cook and R. A. Reckhow (1979), "The relative efficiency of propositional proof systems", *Journal of Symbolic Logic* 44(1):36–50.
- [3] P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and P. Pudlák (1994, 1996), "Lower bounds on Hilbert's Nullstellensatz and propositional proofs", *Proceedings of the 35th IEEE Symposium on Foundations of Computer Science (FOCS)* (1994); *Proceedings of the London Mathematical Society* (3) 73(1):1–26 (1996).
- [4] S. R. Buss, R. Impagliazzo, J. Krajíček, P. Pudlák, A. A. Razborov, and J. Sgall (1996, 1997), "Proof complexity in algebraic systems and bounded depth Frege systems with modular counting", *Computational Complexity* 6(3):256–298.
- [5] A. A. Razborov (1998), "Lower bounds for the polynomial calculus", *Computational Complexity* 7(4):291–324.
- [6] S. R. Buss (1998), "Lower bounds on Nullstellensatz proofs via designs", in *Proof Complexity and Feasible Arithmetics*, DIMACS Series in Discrete Mathematics and Theoretical Computer Science, Vol. 39, AMS, pp. 59–71.
- [7] P. Beame and S. Riis (1998), "More on the relative strength of counting principles", in *Proof Complexity and Feasible Arithmetics*, DIMACS Series, Vol. 39, AMS, pp. 13–35.
- [8] R. Impagliazzo, P. Pudlák, and J. Sgall (1999), "Lower bounds for the polynomial calculus and the Gröbner basis algorithm", *Computational Complexity* 8(2):127–144.
- [9] M. Alekhnovich and A. A. Razborov (2001, 2003), "Lower bounds for polynomial calculus: non-binomial case", *Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science (FOCS)* (2001), pp. 190–199; *Proceedings of the Steklov Institute of Mathematics* 242:18–35 (2003).
- [10] J. Krajíček (2019), *Proof Complexity*, Encyclopedia of Mathematics and Its Applications, Vol. 170, Cambridge University Press.
- [11] S. F. de Rezende, O. Meir, J. Nordström, and R. Robere (2020), "Nullstellensatz size-degree trade-offs from reversible pebbling", *Proceedings of the 35th Computational Complexity Conference (CCC)*, `arXiv:2001.02481`.
- [12] J. Krajíček (2023, 2024), "Extended Nullstellensatz proof systems", ECCC TR23-007 / `arXiv:2301.10617`; *Proceedings of the American Mathematical Society* 152(11) (2024).
- [13] K. Braun (2026), "An exponential lower bound for the bit pigeonhole principle in resolution over parities", `arXiv:2609.23015` (exponential $\mathrm{Res}(\oplus)$ bit-PHP lower bound with core proof formalized in Lean 4).
- [14] J. Krajíček (2026), "Pseudo-solutions of polynomial systems and the lower bound problem for $\mathrm{AC}^0[p]$-Frege systems", `arXiv:2609.35927`.
- [15] Sonny (2026), *Higher-Arity Base-Dual Density Bounds, Matching-Complex Loose-Triangle Euler Laws, All-Rank Symplectic Non-Factorable Annihilators, and Reed-Muller Seam-1B Boundaries in Algebraic Proof Complexity over $\mathbb{F}_2$*, `gcy-ens-count3-v1`, Zenodo DOI `10.5281/zenodo.24592841` (disjoint live companion deposit).
