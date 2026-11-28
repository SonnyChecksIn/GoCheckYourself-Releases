# Exact Unimodular Reductions, Parametric Obstructions, Delsarte Domination, and Abelian CM Degeneracy for the Hodge Conjecture on Fermat and Related Varieties

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p74-hodge-fermat-delsarte-cm-v1`
- **Verification Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report URL:** `https://gocheckyourself.org/reports/gcy-p74-hodge-fermat-delsarte-cm-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **AMS / MSC Classification:** Primary `14C30`; Secondary `14J70`, `14K22`, `11G15`, `03B35`

---

## 1. Scope, Claim Taxonomy, Root Integrity Anchor, and Formal-to-Informal Bridge

### 1.1 Evidence Taxonomy

Every mathematical and computational statement in this deposit carries an explicit evidence tag matching the underlying verification artifact:

- **`PROVED`:** Established unconditionally inside standalone zero-Mathlib Lean `4.34.1` (`trustLevel = 0`, `0` uses of `Classical.choice`, `0` uses of `sorry`, `0` uses of `native_decide`, `0` custom axioms) and independently replayed in exact integer arithmetic by `scripts/verify_bundle.py`.
- **`PAPER PROOF (UNREFEREED)`:** A written mathematical argument in this manuscript connecting a Lean-proved arithmetic core or cited theorem to a broader algebraic statement (for example, the canonical $m/2$ quotient isomorphism corollary in Section 2.1, or the general-prime kernel-to-pair-orbit/Stickelberger step and shorter-tuple padding in Section 3.1) that is **not yet mechanized inside Lean** and has **not yet undergone external journal peer review**.
- **`COMPUTED`:** Established by exhaustive exact integer or rational computation (zero floating-point approximations) and archived in canonical JSON certificates under `data/`, independently verified by pure-Python standard-library replay.
- **`CONDITIONAL`:** A geometric Hodge Conjecture statement obtained by combining an unconditional Lean-proved combinatorial or linear-algebraic certificate in this deposit with one or more explicitly named published (`CITED`) algebraic-geometry theorems.
- **`CITED`:** A prior theorem, classification, or reference attributed strictly to its published authors.
- **`CONJECTURED`:** An unproved statement in the literature (specifically the general Hodge Conjecture [1]).
- **`OPEN`:** A mathematical target or formalization boundary explicitly outside what is established here.
- **`KILLED`:** A candidate attack route or cycle family proved to yield zero obstruction-breaking classes against the target obstruction functional.

### 1.2 Root Cryptographic Integrity Anchor

The published archive SHA-256 digest of `gcy-p74-hodge-fermat-delsarte-cm-v1.zip` is the **root cryptographic integrity anchor** for this deposit. Every payload file inside the archive is hashed 1-to-1 in `SHA256SUMS.txt` (`14` sealed payload files plus `SHA256SUMS.txt` itself, `15` total files in `3` directories `data/`, `lean/`, `scripts/`). Running `python -O -I scripts/verify_bundle.py` from an unpacked read-only copy checks the exact file/directory manifest, all `14` `SHA256SUMS.txt` digests, all `4` pinned JSON data certificate hashes, all exact algebraic replays, `13` isolated planted Python controls, and all `4` standalone Lean `4.34.1` modules (`945` constants, `126` pinned target theorem types, `360` pinned transitive local helpers, `13` planted Lean controls) while writing `0` bytes inside the unpacked directory.

### 1.3 Formal-to-Informal Bridge and Prior-Art Positioning

The four standalone Lean `4.34.1` modules in `lean/` import zero Mathlib declarations (`trustLevel = 0`, `Kernel.Environment.replay` via `lean/CheckReplay.lean`, `0 Classical.choice` across all `945` kernel constants). The table below explicitly separates (i) what the Lean kernel proves unconditionally, (ii) any unformalized `PAPER PROOF (UNREFEREED)` link, and (iii) the published (`CITED`) geometric base theorems required to translate each algebraic certificate into a statement about algebraic cycles and the rational Hodge Conjecture.

**Prior-Art Scope Note (`CITED`):** By Shioda (1979) [3], Ran (1980/1981) [5], Aoki (1983, 1987) [6, 7], and Miranda-Movasati-Rufino-Villaflor (`arXiv:2609.27301`, Section 4 and Corollary 4.2) [16], all `17` Fermat composite degrees in `[65, 150]` certified below (`66, 70, 72, 75, 78, 80, 84, 90, 96, 100, 108, 110, 114, 120, 135, 144, 150`) and all `10` certified smooth ordinary $\mathbb{P}^{n+1}$ Delsarte/Klein families (`72..150`) are **already covered by published prior art** (via $5$-smooth degrees, the MMRV infinite families $2^a 3^b 7^c$, $2^a 5^b 7^c$, $3^a 5^b 11^c$, $2 \cdot 3^a 5^b 11^c$, Aoki radical reduction to $< 65 \setminus \{44, 51, 52\}$, and Shioda domination [4]). The Lean/Python certificates in Sections 2 and 4 are therefore presented strictly as **explicit, independently machine-checked zero-Mathlib unimodular (`Z_idx = 1`) re-derivations**, highlighting the sharper structural finding that `7` of those Fermat degrees (`66, 72, 78, 84, 96, 108, 144`) and `3` of those smooth Delsarte families (`72, 96, 108`) close using **Pure Lefschetz `(1,1)` length-4 cycles alone** with zero reliance on Su-Jeong Kang (2016) [15]. In `[65, 150]`, `56 / 86` degrees are prior-art-covered (including `7` additional degrees `99, 105, 112, 117, 126, 140, 147` not re-certified here) and **`30 / 86`** remain genuinely `OPEN`. The primary new computational and structural contributions of this deposit are the exhaustive `25`-pair non-Fermat abelian CM classification (`6 <= 2g <= 24`, `1,021` primitive orbits, `72` strictly non-Weil orbits), the `58`-degree Fermat Jacobian $J(C_m)$ census (`3 <= m <= 60`), the complete `k = 1..6` lift obstruction wall (`18 / 18` resisted) and length-8 codimension-2 reduction on `{44, 51, 52}`, and the machine-checked all-odd-$p$ obstruction cores.

| Lean Module (`lean/*.lean`) | Consts | Pinned Targets (`B3`) | Pinned Helpers (`B3+`) | Exact Target Axiom Breakdown | What Lean Proves Unconditionally (`PROVED`) | Unformalized Bridge (`PAPER PROOF (UNREFEREED)`) & Cited Base Theorems (`CONDITIONAL` on `CITED`) |
|---|---:|---:|---:|---|---|---|
| `HodgeFermatPhase01` | `234` | `23` | `119` | `0 []`, `14 [propext]`, `9 [propext, Quot.sound]` | All-$m \ge 3$ $t = 1$ row parity identities (`shioda_t1_parity_identity`, `shioda_even/odd_*`, `shioda_half_annihilates`); lift/weight & $p = 2, 3$ distribution laws; `11` complete unimodular $\mathbb{Z}$-reduction certs (`Z_idx = 1`) for `35 -> 70` and `10` prior-art-covered composites in `[65, 100]` (`66, 70, 72, 75, 78, 80, 84, 90, 96, 100`); minimal missing witnesses for `{44, 51, 52}`. | **Paper proof (unrefereed):** canonical isomorphism $\mathfrak{B}_m^{\mathrm{even}}/\mathfrak{D}_m \cong \ker_{\mathbb{Z}}(M_m^{\mathrm{half}})$ corollary (cross-checked on `31` ambient quotients). **Cited bases (`CONDITIONAL`):** Lefschetz `(1,1)` [2] + Shioda [3] + Aoki [6] ALONE for `66, 72, 78, 84, 96` (no Kang 2016); plus Su-Jeong Kang (2016) [15] for `70, 75, 80, 90, 100` and `35 -> 70`. |
| `HodgeAllFermatLane` | `208` | `35` | `40` | `5 []`, `9 [propext]`, `21 [propext, Quot.sound]` | All-odd-$p$ $\chi_4$ ($4p$) and $\chi_3$ ($3p$) distribution annihilation & evaluation on $\delta_{qp, p, 1}$; mod-4 length-6 parity wall; 6-tuple odd-$p$ impossibility lemmas (`parametric_len6_impossibility_4p`, `_3p`, `_4p_k3`); factor-of-2 arithmetic cancellation lemmas (`pair_orbit_divisibility_all_cases`, `case_B_stickelberger_divisibility`); `5` Delsarte domination certs (`65, 80`, weighted `44, 51, 52`); `4` Fermat CM Jacobian certs (`5, 7, 12, 21`). | **Paper proof (unrefereed):** deriving the kernel relation (`hrel`/`hstick`) for arbitrary $v \in \ker_{\mathbb{Z}}(M_{qp}^{\mathrm{half}})$ and general prime $p$ via Yamamoto [19], and padding shorter tuples of length $< 6$ to length $6$ (computed sharp for $5 \le p \le 101$, `48/48`). **Cited bases (`CONDITIONAL`):** Shioda [3, 4], Pohlmann [9], Ribet [10], Hazama [12], Abdulali [14]. |
| `HodgeTurn2ACM` | `177` | `41` | `74` | `2 []`, `3 [propext]`, `36 [propext, Quot.sound]` | General finite-sum & Pohlmann-Ribet linear algebra ($U M = d I \Rightarrow \ker_{\mathbb{Z}}(M) = 0$; augmented Mumford-Tate rank $= g + 1$; degeneracy soundness; even $L_1 = 2p$ for $\{\pm 1\}$ kernel vectors; quadratic Weil kernel law); 5-smooth Fermat Jacobian barrier theorem; exhaustive $g = 4$ abelian non-degeneracy; $(\mathbb{Z}/2)^4$ Boolean-cube anti-period theorem; `20` exact CM matrix certs (`7` non-deg, `9` non-Fermat deg incl. `4A`/`4B` $A_4$ and strictly non-Weil $\mathbb{Z}/4 \times \mathbb{Z}/4$, `4` Fermat milestones `27, 28, 32, 35`). | **Cited bases (`CONDITIONAL`):** Pohlmann [9] + Ribet [10] + Hazama [12, 13] + Abdulali [14] translating trivial Pohlmann-Ribet kernel (stable non-degeneracy) into the Hodge Conjecture for all powers $A^r$; Koblitz-Rohrlich [20] + Aoki [8] for prime-degree Fermat Jacobian degeneracy at $p \ge 7$. |
| `HodgeTurn2BDelsarte` | `326` | `27` | `127` | `5 []`, `17 [propext]`, `5 [propext, Quot.sound]` | All-odd-$p$ `k = 4` obstruction laws (`psi4K4Int` annihilation on all $2$-dists, even mod-8 congruence, 3-term dyadic law `dyadic3`, proper-divisor pullback vanishing); `7` unimodular Fermat re-derivation certs in `[101, 150]` (`108, 110, 114, 120, 135, 144, 150`); `10` smooth ordinary $\mathbb{P}^{n+1}$ Delsarte/Klein Kreuzer-Skarke smoothness ($d \ge 3$, distinct roots, in-degree $\le 1$) + domination certs (`72..150`); `k = 4` HNF-basis dual certs (`M = 176, 208`); length-8 `4+4` quadranomial and $J(C_m)^4$ codimension-2 reductions (`44, 52`). | **Cited bases (`CONDITIONAL`):** Lefschetz `(1,1)` [2] + Shioda [3, 4] + Aoki [6] ALONE for `108, 144` and smooth Delsarte families `72, 96, 108` (no Kang 2016); plus Su-Jeong Kang (2016) [15] for `110, 114, 120, 135, 150` and Delsarte/Klein families `80 [x3], 90, 110, 120, 150`. |
| **Total (4 Modules)** | **`945`** | **`126`** | **`360`** | **`12 []`, `43 [propext]`, `71 [propext, Quot.sound]` (`0 Classical.choice`)** | Complete algebraic, combinatorial, matrix-rank, Kreuzer-Skarke smoothness, and obstruction core replayed in one `trustLevel = 0` kernel run (`13/13` planted Lean controls refuted). | Geometric Hodge Conjecture statements remain explicitly `CONDITIONAL` on the cited published base theorems above; unformalized general-prime/isomorphism links are explicitly marked `PAPER PROOF (UNREFEREED)`. |

### 1.4 Explicitly `OPEN` Walls and `KILLED` Approaches (Non-Goals)

To maintain strict scientific hygiene, the following boundaries are stated up front:

1. **General Hodge Conjecture (`OPEN`):** Nothing in this deposit resolves the general Clay Hodge Conjecture [1] for arbitrary smooth projective varieties over $\mathbb{C}$.
2. **Open Composite Degrees `{44, 51, 52}` (`OPEN`; `k = 1..6` Lifts and Low-Dim Transfers `KILLED`):** All `18 / 18` pure length-$\le 6$ lifts for $k \in \{1, 2, 3, 4, 5, 6\}$ preserve `uncov_Q = 1` with `0` breaking tuples (`KILLED`). Even $(4,2)/(2,2,2)$ splits, proper-divisor pullbacks, Aoki $p$-distribution progressions in length $8$, and low-dimensional ($\dim \le 6$) Weil fourfold transfers inside $J(C_m)^4$ are all `KILLED`. Closing `{44, 51, 52}` remains `OPEN` and is reduced for `{44, 52}` to algebraizing one explicit codimension-2 Hodge class on $X_m^2 \times X_m^2$ (or on a `31`-dim / `38`-dim product inside $J(C_m)^4$).
3. **Remaining Open Degrees in `[65, 150]` and Smooth Delsarte Blocks (`OPEN`):** Under the full Shioda-Ran-Aoki-MMRV [3, 5, 6, 7, 16] prior-art classifier, **`30 / 86`** Fermat degrees in `[65, 150]` (`65, 68, 69, 76, 77, 85, 87, 88, 91, 92, 93, 95, 102, 104, 111, 115, 116, 119, 123, 124, 129, 130, 132, 133, 136, 138, 141, 143, 145, 148`) and **`4 / 16`** smooth ordinary $\mathbb{P}^{n+1}$ Delsarte/Klein blocks (`65, 129, 132, 143`) remain genuinely `OPEN`.
4. **Strictly Non-Weil CM Eightfolds and Higher-Dimensional Weil Varieties (`OPEN`):** Constructing algebraic cycles for the certified codimension-2 strictly non-Weil Hodge classes on simple CM eightfolds ($\mathbb{Z}/4 \times \mathbb{Z}/4$ conductor `80`, $\mathbb{Z}/2 \times \mathbb{Z}/8$ conductor `51`), and for higher-dimensional Weil classes or powers beyond Markman [17] (abelian sixfolds of discriminant $-1$ and all abelian fourfolds of Weil type via Schoen degeneration) and Floccari-Fu [18] (discriminant-$1$ Weil fourfolds and their powers), remains `OPEN`.
5. **Formalization of Unformalized Links, Geometric Base Theorems, and External Review (`OPEN`):** Formalizing inside Lean the `PAPER PROOF (UNREFEREED)` links (canonical $m/2$ quotient isomorphism and general-prime kernel-to-`hrel` derivation), the cited geometric base theorems (Lefschetz `(1,1)`, Shioda inductive cohomology and Delsarte domination, Su-Jeong Kang 2016 fourfold algebraicity, Pohlmann-Hazama-Abdulali CM cohomology), and independent specialist journal peer review remain `OPEN`.

---

## 2. Exact Aoki Formal Module Parity and Machine-Checked Unimodular Fermat Reductions in `[65, 150]`

### 2.1 Zero `m/2` Parity Obstruction (`PROVED` + `PAPER PROOF (UNREFEREED)` + `COMPUTED`)

Let $X_m^n : x_0^m + x_1^m + \dots + x_{n+1}^m = 0 \subset \mathbb{P}^{n+1}$ be the smooth Fermat hypersurface of degree $m \ge 3$ and even dimension $n = 2r$. Following Shioda [3] and Aoki [6], primitive cohomology decomposes into 1-dimensional $\mu_m^{n+2}$-eigenspaces $V(\alpha)$ indexed by tuples $\alpha = (a_0, \dots, a_{n+1}) \in (\mathbb{Z}/m\mathbb{Z} \setminus \{0\})^{n+2}$ with $\sum a_i \equiv 0 \pmod{m}$. The Hodge condition $\alpha \in \mathfrak{B}_m^{n}$ requires $\langle t \alpha \rangle := \sum_i \langle t a_i \rangle_m = (n+2)m/2$ for every $t \in (\mathbb{Z}/m\mathbb{Z})^\times$, where $\langle x \rangle_m \in \{1, \dots, m-1\}$ denotes the least positive residue modulo $m$.

Form the folded Shioda matrix $M_m^{\mathrm{half}}$ of size $(\phi(m)/2) \times K$, where $K = \lfloor (m-1)/2 \rfloor$, rows are indexed by $t \in (\mathbb{Z}/m\mathbb{Z})^\times \cap [1, \lfloor m/2 \rfloor]$, columns by $a \in \{1, \dots, K\}$, and entries are
$$ (M_m^{\mathrm{half}})_{t, a} = 2 \langle t a \rangle_m - m. $$

**Theorem 2.1 (Row-1 Parity Identities [`PROVED` in `HodgeFermatPhase01`] and Canonical Quotient Isomorphism [`PAPER PROOF (UNREFEREED)`]):**
1. (`PROVED`, `shioda_t1_parity_identity`, `shioda_even_m_parity_forces_sum_zero`, `shioda_odd_m_parity_forces_even_length`, `shioda_half_annihilates`): For every integer $m \ge 3$ and every signed coordinate vector $w \in \mathbb{Z}^K$, the $t = 1$ row of $M_m^{\mathrm{half}} w = 0$ forces the exact identity
   $$ 2 \sum_{a=1}^K a w_a = m \sum_{a=1}^K w_a. $$
   Consequently, if $m$ is odd, $\sum_{a=1}^K w_a$ is automatically even and $\sum_{a=1}^K a w_a \equiv 0 \pmod{m}$; if $m = 2q$ is even, setting $\varepsilon := (\sum_{a=1}^K w_a) \bmod 2 \in \{0, 1\}$ gives $\sum_{a=1}^K w_a + \varepsilon \equiv 0 \pmod{2}$ and $\sum_{a=1}^K a w_a + q \varepsilon \equiv 0 \pmod{2q}$, while $2 \langle t q \rangle_{2q} - 2q = 0$ for every odd unit $t$.
2. (`PAPER PROOF (UNREFEREED)`): As an immediate corollary of part (1), sending $w \mapsto w + \varepsilon(w) e_{m/2} \bmod \mathfrak{D}_m$ (with $\varepsilon \equiv 0$ for odd $m$) yields the canonical torsion-free isomorphism
   $$ \mathfrak{B}_m^{\mathrm{even}} / \mathfrak{D}_m \cong \ker_{\mathbb{Z}}(M_m^{\mathrm{half}}) $$
   with **zero `m/2` parity obstruction**, where $\mathfrak{D}_m = \langle e_a + e_{m-a}, \, 2 e_{m/2} \rangle$ is the decomposable submodule. Independent exact computation in the full ambient $(m-1)$-coordinate lattice $\mathbb{Z}^{m-1} / \mathfrak{D}_m$ across `31` test degrees $4 \le m \le 84$ confirms `0` discrepancies and `0` torsion invariants (`COMPUTED`).

### 2.2 Mandatory Exact $\mathbb{Z}$-Saturation (`Z_idx = 1`) and Full Prior-Art Classifier (`CITED`)

In Shioda's inductive structure [3, 6], an integer-linear relation $N \alpha = \sum c_i \gamma_i \pmod{\mathfrak{D}_m}$ in the formal character module with $N > 1$ (`Z_idx > 1`) is **not** a rational scalar multiple of a single cohomology class (which would be harmless for the rational Hodge Conjecture), but rather represents the **$N$-fold character sum** $\alpha \oplus \dots \oplus \alpha$ on a higher-dimensional Fermat variety $X_m^{N(n+2)-2}$ obtained via Shioda's join map. Knowing algebraicity of $V(N\alpha)$ does not deduce algebraicity of $V(\alpha)$ itself. Every reduction certified in this deposit therefore enforces **exact unimodular integer saturation (`Z_idx = 1`)** through five machine-checked equations over $\mathbb{Z}$ (`checkFullUnimodularCert`):
1. $\operatorname{rank}(M_m^{\mathrm{half}}) + d = K = \lfloor (m-1)/2 \rfloor$;
2. An explicit $r \times r$ minor $S$ of $M_m^{\mathrm{half}}$ with $S \cdot S_{\mathrm{inv}} = s \cdot I_r$ ($s > 0$), certifying $\operatorname{rank}_{\mathbb{Q}}(M_m^{\mathrm{half}}) \ge r$;
3. $M_m^{\mathrm{half}} K_{\mathrm{sat}}^T = 0$ for an explicit $d \times K$ integer matrix $K_{\mathrm{sat}}$;
4. An explicit $K \times d$ integer right-inverse $R_{\mathrm{sat}}$ satisfying $K_{\mathrm{sat}} R_{\mathrm{sat}} = I_d$, proving $K_{\mathrm{sat}}$ is a **saturated** $\mathbb{Z}$-basis of $\ker_{\mathbb{Z}}(M_m^{\mathrm{half}})$;
5. Explicit indecomposable Hodge tuples $\gamma_1, \dots, \gamma_s$ at level $M = k m$ (each of even length $\le \mathrm{maxLen} \in \{4, 6\}$) and an integer matrix $C \in \mathbb{Z}^{d \times s}$ satisfying $C \cdot G(\gamma) = L_k(K_{\mathrm{sat}})$ identically over $\mathbb{Z}$.

**Full Prior-Art Classification of `[65, 150]` (`CITED`):** Combining Shioda (1979) [3], Ran (1980/1981) [5], Aoki (1983, 1987) [6, 7], and Miranda-Movasati-Rufino-Villaflor (`arXiv:2609.27301`, Section 4 and Corollary 4.2) [16] — namely primes $p$, prime powers $p^e$, twice odd prime powers $2 p^e$, $5$-smooth degrees $2^a 3^b 5^c$, the MMRV families $2^a 3^b 7^c$, $2^a 5^b 7^c$, $3^a 5^b 11^c$, $2 \cdot 3^a 5^b 11^c$, Aoki's radical reduction over $\mathcal{P} = \{4\} \cup \{\text{odd primes}\}$ (dropping a single factor $2$) to MMRV-settled degrees $< 65 \setminus \{44, 51, 52\}$, and the odd-$k$ clause on $105 = 3 \cdot 5 \cdot 7$ via pairwise settled $15, 21, 35$ — partitions all `86` integers in `[65, 150]` cleanly into:
- **`56 / 86` prior-art-covered degrees (`CITED`):**
  - `32` classical primes, prime powers $p^e$, and twice odd prime powers $2 p^e$: `67, 71, 73, 74, 79, 81, 82, 83, 86, 89, 94, 97, 98, 101, 103, 106, 107, 109, 113, 118, 121, 122, 125, 127, 128, 131, 134, 137, 139, 142, 146, 149`.
  - `11` classical $5$-smooth degrees $2^a 3^b 5^c$ [3, 6] (**all `11 / 11` independently re-certified in Lean here**): `72, 75, 80, 90, 96, 100, 108, 120, 135, 144, 150`.
  - `13` MMRV [16] / Aoki radical-reduction degrees: **`6` independently re-certified in Lean here** (`66` in $2 \cdot 3^a 5^b 11^c$, `70` in $2^a 5^b 7^c$, `78 -> 39`, `84` in $2^a 3^b 7^c$, `110` in $2 \cdot 3^a 5^b 11^c$, `114 -> 57`) plus **`7` settled by prior art and not re-certified here** (`99` in $3^a 5^b 11^c$, `105` via odd-$k$ reduction on $15, 21, 35$, `112, 126, 147` in $2^a 3^b 7^c$, `117 -> 39`, and `140` in $2^a 5^b 7^c$).
- **`30 / 86` genuinely `OPEN` composite degrees:**
  - In `[65, 100]` (`12` degrees): `65, 68, 69, 76, 77, 85, 87, 88, 91, 92, 93, 95`.
  - In `[101, 150]` (`18` degrees): `102, 104, 111, 115, 116, 119, 123, 124, 129, 130, 132, 133, 136, 138, 141, 143, 145, 148`.

**Related Computational Literature (`CITED`):** For Fermat fourfolds $X_m^4$ specifically (dimension $n = 4$ only, as opposed to all dimensions $n$), Genival da Silva Jr. [22] (`arXiv:2101.04739`) treated degrees $m \le 100$ coprime to $6$ as well as all dimensions for $X_{21}^n$ and $X_{27}^n$, and Rifat Jumagulov [23] (`arXiv:2608.18134`) established the Hodge Conjecture for Fermat fourfolds $X_m^4$ of every odd degree $m \le 199$ independently of Su-Jeong Kang (2016) [15].

### 2.3 Complete Table of All `17` Machine-Checked Unimodular Re-Derivations in `[65, 150]` (Plus `m = 35 -> 70`)

All `18` unimodular certificates below are archived in `data/fermat_unimodular_certs.json`, replayed in pure Python stdlib by Stage 1 of `scripts/verify_bundle.py`, and kernel-checked in `lean/HodgeFermatPhase01.lean` (`[65, 100]` + `35 -> 70`) and `lean/HodgeTurn2BDelsarte.lean` (`[101, 150]`). All `17` degrees in `[65, 150]` are prior-art-covered re-derivations; the sharper structural refinement proved by these explicit integer matrices is that `7` of them (`66, 72, 78, 84, 96, 108, 144`) close via **Pure Lefschetz `(1,1)` length-4 cycles alone** with zero reliance on Su-Jeong Kang (2016) [15].

| Tier / Cited Base | $m$ | Factorization | Prior-Art Source (`CITED`) | $\dim H_m$ | $\mathrm{rk}(\text{len } 4)$ | $Z_{\mathrm{idx}}(\text{dist}_{\mathrm{all}})$ | Cert $\mathrm{maxLen}$ | Gens | $\max |C|$ | Minor Scale | Lean Kernel Theorem (`PROVED`) |
|---|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **Pure Lefschetz `(1,1)`** *(no Kang 2016)* | **`66`** | $2 \cdot 3 \cdot 11$ | MMRV $2 \cdot 3^a 5^b 11^c$ | `22` | `22` (`Z=1`) | `2` | **`4`** | `22` | `1` | `264` | `HodgeFermatPhase01.hodge_cert_m66_len4_verified` |
| **Pure Lefschetz `(1,1)`** *(no Kang 2016)* | **`72`** | $2^3 \cdot 3^2$ | 5-smooth [3, 6] | `23` | `23` (`Z=1`) | `2` | **`4`** | `23` | `1` | `864` | `HodgeFermatPhase01.hodge_cert_m72_len4_verified` |
| **Pure Lefschetz `(1,1)`** *(no Kang 2016)* | **`78`** | $2 \cdot 3 \cdot 13$ | Aoki red. `78 -> 39` | `26` | `26` (`Z=1`) | `2` | **`4`** | `26` | `2` | `624` | `HodgeFermatPhase01.hodge_cert_m78_len4_verified` |
| **Pure Lefschetz `(1,1)`** *(no Kang 2016)* | **`84`** | $2^2 \cdot 3 \cdot 7$ | MMRV $2^a 3^b 7^c$ | `29` | `29` (`Z=1`) | `8` | **`4`** | `29` | `1` | `336` | `HodgeFermatPhase01.hodge_cert_m84_len4_verified` |
| **Pure Lefschetz `(1,1)`** *(no Kang 2016)* | **`96`** | $2^5 \cdot 3$ | 5-smooth [3, 6] | `31` | `31` (`Z=1`) | `2` | **`4`** | `31` | `1` | `1152` | `HodgeFermatPhase01.hodge_cert_m96_len4_verified` |
| **Pure Lefschetz `(1,1)`** *(no Kang 2016)* | **`108`** | $2^2 \cdot 3^3$ | 5-smooth [3, 6] | `35` | `35` (`Z=1`) | `2` | **`4`** | `35` | `1` | `8208` | `HodgeTurn2BDelsarte.hodge_cert_m108_len4_verified` |
| **Pure Lefschetz `(1,1)`** *(no Kang 2016)* | **`144`** | $2^4 \cdot 3^2$ | 5-smooth [3, 6] | `47` | `47` (`Z=1`) | `2` | **`4`** | `47` | `1` | `22464` | `HodgeTurn2BDelsarte.hodge_cert_m144_len4_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`70`** | $2 \cdot 5 \cdot 7$ | MMRV $2^a 5^b 7^c$ | `22` | `17` | `2` | **`6`** | `22` | `1` | `140` | `HodgeFermatPhase01.hodge_cert_m70_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`75`** | $3 \cdot 5^2$ | 5-smooth [3, 6] | `17` | `13` | `2` | **`6`** | `17` | `2` | `1650` | `HodgeFermatPhase01.hodge_cert_m75_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`80`** | $2^4 \cdot 5$ | 5-smooth [3, 6] | `23` | `20` | `2` | **`6`** | `23` | `1` | `800` | `HodgeFermatPhase01.hodge_cert_m80_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`90`** | $2 \cdot 3^2 \cdot 5$ | 5-smooth [3, 6] | `32` | `30` | `2` | **`6`** | `32` | `2` | `1080` | `HodgeFermatPhase01.hodge_cert_m90_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`100`** | $2^2 \cdot 5^2$ | 5-smooth [3, 6] | `29` | `25` | `2` | **`6`** | `29` | `1` | `11000` | `HodgeFermatPhase01.hodge_cert_m100_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`110`** | $2 \cdot 5 \cdot 11$ | MMRV $2 \cdot 3^a 5^b 11^c$ | `34` | `27` | `2` | **`6`** | `34` | `2` | `2200` | `HodgeTurn2BDelsarte.hodge_cert_m110_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`114`** | $2 \cdot 3 \cdot 19$ | Aoki red. `114 -> 57` | `38` | `37` | `2` | **`6`** | `38` | `1` | `4104` | `HodgeTurn2BDelsarte.hodge_cert_m114_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`120`** | $2^3 \cdot 3 \cdot 5$ | 5-smooth [3, 6] | `43` | `42` | `8` | **`6`** | `43` | `2` | `960` | `HodgeTurn2BDelsarte.hodge_cert_m120_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`135`** | $3^3 \cdot 5$ | 5-smooth [3, 6] | `31` | `23` | `2` | **`6`** | `31` | `1` | `20509470` | `HodgeTurn2BDelsarte.hodge_cert_m135_len6_verified` |
| **Kang (2016) Fourfold** *(len 6)* | **`150`** | $2 \cdot 3 \cdot 5^2$ | 5-smooth [3, 6] | `54` | `50` | `2` | **`6`** | `54` | `2` | `9900` | `HodgeTurn2BDelsarte.hodge_cert_m150_len6_verified` |
| *Calib Lift (`< 65`)* | *`35 -> 70`* | $5 \cdot 7$ | MMRV $k = 2$ lift [16] | `5` | `0` | `1` | **`6`** | `16` | `1` | `70` | `HodgeFermatPhase01.hodge_cert_m35_lift2_verified` |

Observe that on **all `17 / 17`** machine-checked composite degrees in `[65, 150]`, Aoki's distribution relations alone fail integrality (`Z_idx(dist_all) >= 2`, reaching `8` on `m = 84` and `m = 120`), showing that non-distribution short Hodge tuples are required for direct unimodular saturation at level $m$ even on 5-smooth degrees.

---

## 3. All-Primes Parametric Obstructions on `m = 4p` and `m = 3p`, Lift-Invariance, and Fixed-Multiplier Impossibility

While exact computation across all $3 \le m \le 260$ confirms `rank(D_all(m)) == dim ker_Q(M_m^half)` with `0` rational non-distribution defects (consistent with Yamamoto [19] and Aoki [6]), every prime-distribution relation $\delta_{m, p, b}$ has tuple length $p \pm 1 > 6$ whenever $p \ge 7$.

### 3.1 Integral Divisibility and Level-`m` Impossibility (`PROVED` arithmetic core + `PAPER PROOF (UNREFEREED)` + `COMPUTED`)

Let $q \in \{3, 4\}$ with quadratic character $\chi_q$, $q_0 = 2$ (if $q = 4$) or $3$ (if $q = 3$), and $p \ge 5$ any prime. Define $\psi_{qp}(v) := \sum_{a=1}^K \chi_q(a) v_a$.

**Theorem 3.1 (Parametric $4p$/$3p$ Obstruction; exact label split below):**
1. **Distribution Annihilation and Evaluation (`PROVED` in `HodgeAllFermatLane` + `CITED` Yamamoto [19]):** $\psi_{qp}$ annihilates every $q_0$-distribution at level $qp$ (`chi4_annihilates_2dist_all_p`, `chi3_annihilates_3dist_all_p`) and evaluates to $\psi_{qp}(\delta_{qp, p, 1}) = p - \chi_q(p) > 0$ (`chi4_eval_p_dist_all_p`, `chi3_eval_p_dist_all_p`). Combining this with $\operatorname{rank}_{\mathbb{Q}}(M_{qp}^{\mathrm{half}}) = \phi(qp)/2$ (`CITED` [19]) gives $\ker_{\mathbb{Q}}(M_{qp}^{\mathrm{half}}) = D_{q_0}(qp)_{\mathbb{Q}} \oplus \mathbb{Q} \delta_{qp, p, 1}$ (`PAPER PROOF (UNREFEREED)`).
2. **Integral Divisibility Law (`PROVED` cancellation core + `PAPER PROOF (UNREFEREED)` kernel relation + `COMPUTED` for $5 \le p \le 101$):**
   $$ g_q(p) := \frac{p - \chi_q(p)}{2} \;\Big|\; \psi_{qp}(v) \qquad \forall\, v \in \ker_{\mathbb{Z}}(M_{qp}^{\mathrm{half}}). $$
   Lean (`pair_orbit_divisibility_all_cases`, `case_B_stickelberger_divisibility`) proves unconditionally the exact factor-of-2 arithmetic cancellation step from the assumed pair-orbit / Stickelberger relation (`hrel` / `hstick`). Deriving `hrel` / `hstick` for every $v \in \ker_{\mathbb{Z}}(M_{qp}^{\mathrm{half}})$ and general prime $p$ is a `PAPER PROOF (UNREFEREED)` (writing $v = c\,\delta_{qp,p,1} + d$ and pairing on disjoint odd / non-multiple-of-3 orbits to force $2c \in \mathbb{Z}$). Exact integer kernel computation confirms sharpness ($\gcd \psi_{qp} = g_q(p)$) across all `24` primes $5 \le p \le 101$ for both $q = 4$ and $q = 3$ (`48 / 48` exact, `0` mismatches; `COMPUTED`).
3. **Mod-4 Parity Wall and Level-`m` Length-$\le 6$ Impossibility (`PROVED` 6-tuple odd-$p$ cores + `PAPER PROOF (UNREFEREED)` shorter-tuple padding & kernel link):**
   - `mod4_parity_wall_len6` (`PROVED`): Any six integers $a_1, \dots, a_6$ with $\sum_{i=1}^6 a_i \equiv 0 \pmod{4}$ satisfy $\sum_{i=1}^6 \chi_4(a_i) \notin \{6, -6\}$.
   - `parametric_len6_impossibility_4p` ($p \ge 11$ odd) and `parametric_len6_impossibility_3p` ($p \ge 17$ odd) (`PROVED` for 6-tuples satisfying the divisibility hypothesis): No 6-tuple obeying the divisibility law breaks $\psi_{qp}$. Combining this with part (2) and padding tuples of length $2$ or $4$ by zero-weight decomposable pairs (`PAPER PROOF (UNREFEREED)`) rules out every length-$\le 6$ Hodge tuple at level $4p$ ($p \ge 11$) and $3p$ ($p \ge 17$), forcing $L_{\min}(X_{qp}) \ge (p - \chi_q(p))/2 \to \infty$.

### 3.2 Lifted Invariance and No-Fixed-Multiplier Impossibility (`PROVED` arithmetic cores + `PAPER PROOF (UNREFEREED)` + `COMPUTED`)

For any fixed multiplier $k \ge 1$ with $\gcd(k, p) = 1$, there is an explicit rational functional $\Psi_{qp, k}$ vanishing on every non-$p$ distribution at level $M = k q p$ while evaluating to $\chi_q(k_{\mathrm{coprime}})(p - \chi_q(p)) \neq 0$ on $L_k(\delta_{qp, p, 1})$. Because its denominator $C(q, k)$ and maximum weight $W(q, k) = \max_a |\Psi_{qp, k}(a)|$ depend only on $(q, k)$ while $\gcd(\Psi_{qp, k}) = (p - \chi_q(p))/C(q, k)$ grows linearly in $p$, no fixed finite multiplier $k$ closes $m = 4p$ or $m = 3p$ for all primes $p$ using length-$\le 6$ tuples (`PAPER PROOF (UNREFEREED)` + `PROVED` Lean cores below):
- **`k = 3` (`PROVED`, `HodgeAllFermatLane.psi4K3_annihilates_2dist_all_p`, `psi4K3_annihilates_3dist_all_p`, `parametric_len6_impossibility_4p_k3`):** For all odd $p \ge 17$, $\psi_{4, 3}$ kills all $2$- and $3$-distributions at $M = 12p$ and blocks 6-tuples obeying the divisibility law.
- **`k = 4` (`PROVED`, `HodgeTurn2BDelsarte.psi4K4Int_annihilates_2dist_all_p`, `psi4K4Int_even_mod8_congruence`, `dyadic3_annihilates_2dist_all_p`):** For all odd $p$, $4 \Psi_{4p, 4}$ annihilates every $2$-distribution at $M = 16p$, every even residue satisfies $4 \Psi_{4p, 4}(a) \equiv a \pmod{8}$, and the 3-term dyadic functional $w_p + w_{2p} + w_{4p}$ annihilates every $2$-distribution at $M = 16p$.
- **Proper-divisor pullback vanishing (`PROVED`, `HodgeTurn2BDelsarte.proper_divisor_pullback_annihilates_psi4`):** For every proper divisor $d \mid 4p$ ($d < 4p$), $\psi_{4p} \circ L_{4p/d} \equiv 0$ identically.

---

## 4. Smooth Ordinary $\mathbb{P}^{n+1}$ and Weighted Delsarte/Klein Domination

By Shioda's domination theorem (1986, `CITED` [4]), if a smooth Delsarte/Klein hypersurface $Y_A : \sum_{i=0}^{n+1} \prod_{j=0}^{n+1} y_j^{A_{ij}} = 0 \subset \mathbb{P}^{n+1}$ (or quasi-smooth weighted hypersurface in $\mathbb{P}(w)$) has non-singular non-negative exponent matrix $A$ admitting $B \in M_{n+2}(\mathbb{Z}_{\ge 0})$ with $A B = m I_{n+2} + r \mathbf{1}\mathbf{1}^T$ ($m > 0, r \ge 0$) and homogeneous row sums $\sum_k B_{jk} = s w_j$, then the dominant monomial map $\phi : X_m^n \dashrightarrow Y_A$ transfers the rational Hodge Conjecture from $X_m^n$ to $Y_A$.

**Kreuzer-Skarke Smoothness Predicate (`PROVED`, `checkSmoothOrdinaryDelsarte`):** For an ordinary projective hypersurface $Y_A \subset \mathbb{P}^{N-1}$ of uniform degree $d \ge 3$, `checkSmoothOrdinaryDelsarte` verifies four exact conditions: (1) uniform row sum $d \ge 3$, (2) every row is either a pure power $y_j^d$ or a pointing monomial $y_j^{d-1} y_k$ ($k \neq j$), (3) every variable $j$ appears as a unique high-exponent root ($\ge d - 1$, out-degree $\le 1$), and (4) **every variable $j$ has non-self pointing in-degree $\le 1$** (`(col.filter (· == 1)).length <= 1`), so that $F$ is a Thom-Sebastiani sum of disjoint Fermat, chain, and Klein-loop atoms. Condition (4) explicitly rejects branching singular hypersurfaces such as $y_0^3 + y_0 y_1^2 + y_0 y_2^2 = 0$ (singular at $(0 : 1 : i)$; verified as planted negative control #13 in both Lean and Python).

Enumerating all irreducible smooth non-Fermat $\mathbb{P}^{n+1}$ blocks with minimal domination degree $m_{\min} \in [65, 150]$ produces **`16`** families (`data/delsarte_domination_certs.json`). Ten (`10 / 16`) have end-to-end machine-checked smoothness + domination + Fermat re-derivation certificates inside standalone Lean `4.34.1` (`HodgeTurn2BDelsarte.lean`):

| $m_{\min}$ | Smooth $\mathbb{P}^{n+1}$ Family | Deg $d$ | Vars $L$ | Min dim $n$ | Concrete Fourfold ($n=4$) Equation in $\mathbb{P}^5$ | $(s, r)$ | Geometric Base Dependencies (`CONDITIONAL`) & Lean Theorem (`PROVED`) |
|---:|---|---:|---:|---:|---|---:|---|
| **`72`** | Delsarte 2-Chain | `9` | `2` | $n \ge 2$ | $y_0^9 + y_0 y_1^8 + y_2^9 + y_3^9 + y_4^9 + y_5^9 = 0$ | `(14, 9)` | **Lefschetz `(1,1)` + Shioda [3, 4] + Aoki [6] ONLY** (`cert_smooth_delsarte_m72_chain2_d9`) |
| **`80`** | Klein 4-Loop | `4` | `4` | $n \ge 2$ | $y_0^3 y_1 + y_1^3 y_2 + y_2^3 y_3 + y_3^3 y_0 + y_4^4 + y_5^4 = 0$ | `(74, 36)` | Shioda [3, 4] + Aoki [6] + Kang (2016) [15] (`cert_smooth_delsarte_m80_loop4_d4`) |
| **`80`** | Delsarte 3-Chain | `5` | `3` | $n \ge 2$ | $y_0^5 + y_0 y_1^4 + y_1 y_2^4 + y_3^5 + y_4^5 + y_5^5 = 0$ | `(46, 25)` | Shioda [3, 4] + Aoki [6] + Kang (2016) [15] (`cert_smooth_delsarte_m80_chain3_d5`) |
| **`80`** | Klein 2-Loop | `10` | `2` | $n \ge 2$ | $y_0^9 y_1 + y_1^9 y_0 + y_2^{10} + y_3^{10} + y_4^{10} + y_5^{10} = 0$ | `(14, 10)` | Shioda [3, 4] + Aoki [6] + Kang (2016) [15] (`cert_smooth_delsarte_m80_loop2_d10`) |
| **`90`** | Delsarte 2-Chain | `10` | `2` | $n \ge 2$ | $y_0^{10} + y_0 y_1^9 + y_2^{10} + y_3^{10} + y_4^{10} + y_5^{10} = 0$ | `(15, 10)` | Shioda [3, 4] + Aoki [6] + Kang (2016) [15] (`cert_smooth_delsarte_m90_chain2_d10`) |
| **`96`** | Delsarte 6-Chain | `3` | `6` | $n \ge 4$ | $y_0^3 + y_0 y_1^2 + y_1 y_2^2 + y_2 y_3^2 + y_3 y_4^2 + y_4 y_5^2 = 0$ | `(176, 72)` | **Lefschetz `(1,1)` + Shioda [3, 4] + Aoki [6] ONLY** (`cert_smooth_delsarte_m96_chain6_d3`) |
| **`108`** | Delsarte 4-Chain | `4` | `4` | $n \ge 2$ | $y_0^4 + y_0 y_1^3 + y_1 y_2^3 + y_2 y_3^3 + y_4^4 + y_5^4 = 0$ | `(99, 48)` | **Lefschetz `(1,1)` + Shioda [3, 4] + Aoki [6] ONLY** (`cert_smooth_delsarte_m108_chain4_d4`) |
| **`110`** | Delsarte 2-Chain | `11` | `2` | $n \ge 2$ | $y_0^{11} + y_0 y_1^{10} + y_2^{11} + y_3^{11} + y_4^{11} + y_5^{11} = 0$ | `(16, 11)` | Shioda [3, 4] + Aoki [6] + Kang (2016) [15] (`cert_smooth_delsarte_m110_chain2_d11`) |
| **`120`** | Klein 2-Loop | `12` | `2` | $n \ge 2$ | $y_0^{11} y_1 + y_1^{11} y_0 + y_2^{12} + y_3^{12} + y_4^{12} + y_5^{12} = 0$ | `(16, 12)` | Shioda [3, 4] + Aoki [6] + Kang (2016) [15] (`cert_smooth_delsarte_m120_loop2_d12`) |
| **`150`** | Delsarte 3-Chain | `6` | `3` | $n \ge 2$ | $y_0^6 + y_0 y_1^5 + y_1 y_2^5 + y_3^6 + y_4^6 + y_5^6 = 0$ | `(61, 36)` | Shioda [3, 4] + Aoki [6] + Kang (2016) [15] (`cert_smooth_delsarte_m150_chain3_d6`) |

Of the remaining `6 / 16` blocks, `2` (`99` Klein 2-loop $d=11$; `126` Klein 3-loop $d=6$) are already covered by prior-art Fermat degrees ($99 \in 3^a 5^b 11^c$, $126 \in 2^a 3^b 7^c$ [16]) plus Shioda domination [4] (not re-certified in Lean here), while exactly **`4 / 16`** (`65` Klein 3-loop $d=5$, `129` Klein 7-loop $d=3$, `132` Delsarte 2-chain $d=12$, `143` Klein 2-loop $d=13$) remain genuinely `OPEN`. The exact domination matrix for Klein-65 (`cert_delsarte_klein65`, passing the strengthened Kreuzer-Skarke smoothness check) and weighted Delsarte fourfolds at `m = 44, 51, 52` (`cert_delsarte_weighted44`, `cert_delsarte_weighted51`, `cert_delsarte_weighted52`) are also Lean-verified in `HodgeAllFermatLane.lean`. See also Mario Pastrana and Roberto Villaflor [21] (`arXiv:2611.29763`) for finiteness of exceptional Hodge characters on Klein hypersurfaces.

---

## 5. Complete `k = 1..6` Obstruction Wall and Length-8 Codimension-2 Reduction for `{44, 51, 52}`

### 5.1 Complete `k = 1..6` Lift Wall (`18 / 18` Resisted; `KILLED` for Length-$\le 6$ Lifts)

Across all `18 / 18` base and lifted levels ($k \in \{1, 2, 3, 4, 5, 6\}$) for the three named open degrees `{44, 51, 52}` of Miranda-Movasati-Rufino-Villaflor [16] (`arXiv:2609.27301`; note also MMRV Remark 4.15, which adds $\xi_{68}$ alongside `{44, 51, 52}` for sixfolds), pure length-$\le 6$ Hodge tuples retain exact **`uncov_Q = 1`** with **`0` tuples breaking $\Psi_{qp, k}$** (`data/exceptions_44_51_52_obstructions.json`):

**Length Convention Note:** MMRV [16] Table 4 reports $\ell_2(\xi_{44}) \le 7$ and $\ell_2(\xi_{52}) \le 7$ using Aoki's folded non-half length $\ell_2$ (counting only entries $a_i \neq m/2$). Because a Hodge tuple in $H^6(X_m^6)$ has even total length $n + 2 = 8$, our minimal missing tuples below include the single half-residue $m/2$ (`22` for $m = 44$, `26` for $m = 52$), giving total even length `8` (`7` non-half entries plus $m/2$), fully consistent with MMRV's $\ell_2 = 7$:

- **`m = 44` ($2^2 \cdot 11$, $\dim H_{44} = 11$):** Minimal missing tuple `[7, 11, 16, 19, 22, 27, 31, 43]` (total even length `8`; `7` non-half entries). Lifts $k = 1..6$ (`M = 44, 88, 132, 176, 220, 264`) achieve $\mathrm{rk}_{\le 6} = 10, 21, 44, 43, 67, 88$ (out of $\dim H_M = 11, 23, 45, 47, 69, 91$), all with `uncov_Q = 1` and `0` breaking tuples. At `M = 176` (`k = 4`, `2,053` tuples), **both** the 3-term dyadic functional $w_{11} + w_{22} + w_{44}$ AND $4 \Psi_{44, 4}$ annihilate 100% of the `43`-row HNF basis while evaluating to `+1` and `-24` on $L_4([7, 11, 16, 19, 22, 27, 31, 43])$ (`PROVED`, `HodgeTurn2BDelsarte.cert_k4_obstruction_m44_M176`).
- **`m = 52` ($2^2 \cdot 13$, $\dim H_{52} = 13$):** Minimal missing tuple `[7, 15, 23, 26, 27, 31, 36, 43]` (total even length `8`; `7` non-half entries). Lifts $k = 1..6$ (`M = 52, 104, 156, 208, 260, 312`) achieve $\mathrm{rk}_{\le 6} = 12, 25, 52, 51, 77, 104$ (out of $\dim H_M = 13, 27, 53, 55, 81, 107$), all with `uncov_Q = 1`. At `M = 208` (`k = 4`, `2,845` tuples), **both** the 6-term dyadic dual $w_{11} + w_{15} + w_{22} + w_{30} + w_{44} + w_{60}$ AND $4 \Psi_{52, 4}$ annihilate 100% of the `51`-row HNF basis while evaluating to `+1` and `-24` on $L_4([7, 15, 23, 26, 27, 31, 36, 43])$ (`PROVED`, `HodgeTurn2BDelsarte.cert_k4_obstruction_m52_M208`).
- **`m = 51` ($3 \cdot 17$, $\dim H_{51} = 9$):** Minimal missing tuple `[5, 11, 17, 18, 20, 26, 32, 35, 44, 47]` (total even length `10`). Lifts $k = 1..6$ (`M = 51, 102, 153, 204, 255, 306`) achieve $\mathrm{rk}_{\le 6} = 8, 33, 25, 67, 59, 101$ (out of $\dim H_M = 9, 34, 27, 69, 63, 104$), all with `uncov_Q = 1`.

### 5.2 Exhaustive Length-8 Audit and Codimension-2 Reduction (`PROVED` + `COMPUTED` + `KILLED` + `OPEN`)

Exhaustive 4+4 meet-in-the-middle enumeration of all indecomposable length-8 Hodge tuples on $X_{44}^6$ (`560` tuples, `106` orbits) and $X_{52}^6$ (`834` tuples, `132` orbits), calibrated against `{49, 56, 63}`, yields exact structural separation:

| Degree $m$ | Len-8 Tuples / Orbits | Breaking Orbits | Even `(4,2)` Splits | Quad `4+4` (`X_m^2 x X_m^2`) | `C_m^6` Div-Pair to `C_m^4` | Aoki $p$-Dist Progression | Min CM Dim in $J(C_m)^4$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **`44`** | `560 / 106` | **`6`** (`|\psi_4|=6`, `Z_idx8 = 1`) | **`0`** (`KILLED`) | **`6 / 6`** | **`6 / 6`** (`755` classes) | **`0`** (`KILLED`) | **`31`** (`1 + 10 + 10 + 10`) |
| **`52`** | `834 / 132` | **`7`** (`|\psi_4|=6`, `Z_idx8 = 1`) | **`0`** (`KILLED`) | **`7 / 7`** | **`7 / 7`** (`691` classes) | **`0`** (`KILLED`) | **`38`** (`2 + 12 + 12 + 12`) |
| *Calib `49`* | `3 / 1` | `1` | `0` | `0` | `0` | `1 / 1` ($p = 7$) | — |
| *Calib `56`* | `1,604 / 311` | `2` | `0` | `1` ($\psi_4 = 0$) | `2` | `1 / 2` ($p = 7$) | — |
| *Calib `63`* | `244 / 45` | `1` | `0` | `0` | `0` | `1 / 1` ($p = 7$) | — |

Six candidate mechanisms are explicitly `KILLED` for `{44, 52}`: Shioda even $(4,2)/(2,2,2)$ splits (`0` hits), proper-divisor Fermat/Delsarte pullbacks (`PROVED` vanishing), size-2 monomial $\mathbb{P}^3 \to X_m^6$ partitions (decomposable), Aoki $p$-distribution progressions (`0` hits vs `100%` hit on $p = 7$ calibrations `49, 56, 63`), pure length-$\le 6$ lifts $k \in \{1..6\}$ (`18/18` resisted), and low-dimensional ($\dim \le 6$) Weil fourfold transfers inside $J(C_m)^4$ (`0 / 755` on `44`, `0 / 691` on `52`).

Positively (`PROVED`, `HodgeTurn2BDelsarte.cert_length8_quadranomial_and_cm4_reductions`), closing $X_{44}^n$ (resp. $X_{52}^n$) in all dimensions reduces (`Z_idx8 = 1`) to algebraizing a single explicit codimension-2 Hodge class:
- On $X_{44}^2 \times X_{44}^2$: $V([1, 8, 37, 42]) \otimes V([5, 9, 33, 41])$ (joining to `[1, 5, 8, 9, 33, 37, 41, 42]`), equivalently the non-divisorial codimension-2 class `[[1, 6, 37], [8, 38, 42], [5, 9, 30], [14, 33, 41]]` on $E_{-11} \times B_1 \times B_2 \times B_3 \subset J(C_{44})^4$ (dimension `31`, $\dim \operatorname{Hg} = 10$, defect `21`, `OPEN`).
- On $X_{52}^2 \times X_{52}^2$: $V([1, 9, 45, 49]) \otimes V([5, 12, 37, 50])$ (joining to `[1, 5, 9, 12, 37, 45, 49, 50]`), equivalently `[[1, 6, 45], [14, 44, 46], [5, 49, 50], [2, 9, 41]]` on $S_{26} \times B_1 \times B_2 \times B_3 \subset J(C_{52})^4$ (dimension `38`, $\dim \operatorname{Hg} = 10$, defect `28`, `OPEN`).

---

## 6. Exhaustive Non-Fermat Abelian CM Classification (`6 <= 2g <= 24`), Non-Abelian CM Fourfolds, and Fermat Curve Jacobians (`3 <= m <= 60`)

### 6.1 Exact Pohlmann-Ribet Criterion and Structural Theorems (`PROVED` + `CITED`)

For an abelian variety $A$ of dimension $g$ with complex multiplication by a CM field $K$ (or CM algebra) of degree $2g$ and CM type $\Phi$, the Hodge group dimension $\dim \operatorname{Hg}(A)$ equals $\operatorname{rank}_{\mathbb{Q}}(R_\Phi)$ of the exact $\{\pm 1\}$-valued Pohlmann-Ribet matrix $R_\Phi$ (`CITED` Pohlmann 1968 [9], Ribet 1983 [10]). Whenever the degeneracy defect $\delta(A) := g_{\mathrm{non\text{-}isog}}(A) - \dim \operatorname{Hg}(A) = 0$, $A$ is **stably non-degenerate** and the Hodge Conjecture holds for **all powers $A^r$** (`CITED` Hazama 1989 [12], Abdulali 1994 [14]).

In `lean/HodgeTurn2ACM.lean` we formalize the complete algebraic core without `Classical.choice`:
- `pohlmann_ribet_kernel_trivial_of_scaled_left_inv` and `pohlmann_ribet_MT_rank_g_plus_1_of_Hg_rank_g` ($U R = d I_g$ with $d \neq 0 \implies \ker_{\mathbb{Z}}(R) = \{0\}$ and augmented Mumford-Tate rank $= g + 1$);
- `pohlmann_ribet_degeneracy_witness_sound` and `pohlmann_ribet_even_l1_of_pm1_kernel` (nonzero kernel vector rules out every scaled left-inverse; every $\{\pm 1\}$ kernel vector has even $L_1 = 2p$);
- **`abelian_g4_all_primitive_stably_nondegenerate` (`PROVED`):** All `4` abelian CM Galois pairs of degree $2g = 8$ ($g = 4$) have `0` degenerate primitive CM types; every simple abelian-CM fourfold is stably non-degenerate (`CONDITIONAL` HC for all powers $A^r$ via [12, 14]);
- **`elem_abelian_Z2_pow4_all_balanced_imprimitive` (`PROVED`):** Every balanced subset $S \subset \mathbb{F}_2^3$ ($|S| = 4$) admits a nonzero translation $u$ with $S + u = S$ or $S + u = S^c$, forcing every character-annihilated CM type of $(\mathbb{Z}/2)^4$ ($2g = 16$, $g = 8$) to be imprimitive (recovering Dodson [11] and Hazama [13] constructively in Lean);
- **`fermat_5smooth_gt12_hits_minimal_barrier` (`PROVED`):** Every 5-smooth integer $m = 2^a 3^b 5^c \ge 3$ not divisible by any minimal barrier in `{9, 15, 16, 20, 24, 25}` lies in `{3, 4, 5, 6, 8, 10, 12}`.

### 6.2 Exhaustive Classification of All `25` Non-Fermat Abelian CM Galois Pairs (`6 <= 2g <= 24`, `COMPUTED` + `PROVED`)

Every isomorphism class of finite abelian CM Galois pairs $(G, c)$ across $2g \in \{6, 8, 10, 12, 14, 16, 18, 20, 22, 24\}$ (`25` pairs, `1,021` primitive $G$-orbits) is explicitly realized as a **non-cyclotomic** subfield $K = \mathbb{Q}(\zeta_N)^H$ ($[K:\mathbb{Q}] = 2g < \phi(N)$, $|H| = \phi(N)/(2g) \ge 2$, $-1 \notin H$) verified live by Stage 4 of `scripts/verify_bundle.py`:

| $2g$ | Group $G$ | $c$ ($c \in 2G$?) | Non-Cyclotomic Realization $K = \mathbb{Q}(\zeta_N)^H$ | Prim Orbits | Non-Deg | Pure Weil | Mixed | Strictly Non-Weil | Max $\delta$ | Status (`PROVED` / `COMPUTED`) |
|---:|---|---|---|---:|---:|---:|---:|---:|---:|---|
| `6` | $\mathbb{Z}/6$ | `[3]` (no) | $N=21, \phi=12, H=\langle 13 \rangle$ | `1` | `1` | `0` | `0` | `0` | `0` | Uncond. Non-Deg |
| `8` | $\mathbb{Z}/8$ | `[4]` (yes) | $N=32, \phi=16, H=\langle 15 \rangle$ | `2` | `2` | `0` | `0` | `0` | `0` | Uncond. Non-Deg (Lean) |
| `8` | $\mathbb{Z}/2 \times \mathbb{Z}/4$ | `[1,0]` (no) | $N=40, \phi=16, H=\langle 11 \rangle$ | `1` | `1` | `0` | `0` | `0` | `0` | Uncond. Non-Deg (Lean) |
| `8` | $\mathbb{Z}/2 \times \mathbb{Z}/4$ | `[0,2]` (yes) | $N=40, \phi=16, H=\langle 31 \rangle$ | `1` | `1` | `0` | `0` | `0` | `0` | Uncond. Non-Deg (Lean) |
| `8` | $(\mathbb{Z}/2)^3$ | `[0,0,1]` (no) | $N=40, \phi=16, H=\langle 9 \rangle$ | `1` | `1` | `0` | `0` | `0` | `0` | Uncond. Non-Deg (Lean) |
| `10` | $\mathbb{Z}/10$ | `[5]` (no) | $N=33, \phi=20, H=\langle 10 \rangle$ | `3` | `3` | `0` | `0` | `0` | `0` | Uncond. Non-Deg |
| `12` | $\mathbb{Z}/12$ | `[6]` (yes) | $N=35, \phi=24, H=\langle 6 \rangle$ | `5` | `5` | `0` | `0` | `0` | `0` | Uncond. Non-Deg (Lean) |
| `12` | $\mathbb{Z}/2 \times \mathbb{Z}/6$ | `[0,3]` (no) | $N=35, \phi=24, H=\langle 29 \rangle$ | `4` | `2` | `2` | `0` | `0` | `1` | Pure Weil Sixfolds (Lean) |
| `14` | $\mathbb{Z}/14$ | `[7]` (no) | $N=43, \phi=42, H=\langle 6 \rangle$ | `9` | `9` | `0` | `0` | `0` | `0` | Uncond. Non-Deg |
| `16` | $\mathbb{Z}/16$ | `[8]` (yes) | $N=64, \phi=32, H=\langle 31 \rangle$ | `16` | `16` | `0` | `0` | `0` | `0` | Uncond. Non-Deg (Lean) |
| `16` | $\mathbb{Z}/2 \times \mathbb{Z}/8$ | `[1,0]` (no) | $N=51, \phi=32, H=\langle 16 \rangle$ | `14` | `8` | `5` | `0` | **`1`** | `2` | Weil + Strictly Non-Weil Codim-2 (Lean) |
| `16` | $\mathbb{Z}/2 \times \mathbb{Z}/8$ | `[0,4]` (yes) | $N=96, \phi=32, H=\langle 47 \rangle$ | `14` | `14` | `0` | `0` | `0` | `0` | Uncond. Non-Deg |
| `16` | $\mathbb{Z}/4 \times \mathbb{Z}/4$ | `[0,2]` (yes) | $N=80, \phi=32, H=\langle 31 \rangle$ | `14` | `10` | `0` | `0` | **`4`** | `2` | Strictly Non-Weil Codim-2, No Imag. Quad (Lean) |
| `16` | $(\mathbb{Z}/2)^2 \times \mathbb{Z}/4$ | `[0,1,0]` (no) | $N=80, \phi=32, H=\langle 49 \rangle$ | `12` | `8` | `4` | `0` | `0` | `2` | Pure Weil Codim-2 (Lean) |
| `16` | $(\mathbb{Z}/2)^2 \times \mathbb{Z}/4$ | `[0,0,2]` (yes) | $N=120, \phi=32, H=\langle 71 \rangle$ | `12` | `12` | `0` | `0` | `0` | `0` | Uncond. Non-Deg |
| `16` | $(\mathbb{Z}/2)^4$ | `[0,0,0,1]` (no) | $N=120, \phi=32, H=\langle 49 \rangle$ | `8` | `8` | `0` | `0` | `0` | `0` | Uncond. Non-Deg (Lean Theorem) |
| `18` | $\mathbb{Z}/18$ | `[9]` (no) | $N=57, \phi=36, H=\langle 37 \rangle$ | `28` | `25` | `0` | `0` | **`3`** | `2` | Cyclic Strictly Non-Weil Ninefolds (Lean) |
| `18` | $\mathbb{Z}/3 \times \mathbb{Z}/6$ | `[0,3]` (no) | $N=63, \phi=36, H=\langle 55 \rangle$ | `27` | `19` | `0` | `0` | **`8`** | `2` | Strictly Non-Weil Ninefolds (Lean) |
| `20` | $\mathbb{Z}/20$ | `[10]` (yes) | $N=55, \phi=40, H=\langle 21 \rangle$ | `51` | `51` | `0` | `0` | `0` | `0` | Uncond. Non-Deg |
| `20` | $\mathbb{Z}/2 \times \mathbb{Z}/10$ | `[0,5]` (no) | $N=55, \phi=40, H=\langle 34 \rangle$ | `48` | `26` | `22` | `0` | `0` | `1` | Pure Weil Tenfolds |
| `22` | $\mathbb{Z}/22$ | `[11]` (no) | $N=69, \phi=44, H=\langle 22 \rangle$ | `93` | `93` | `0` | `0` | `0` | `0` | Uncond. Non-Deg |
| `24` | $\mathbb{Z}/24$ | `[12]` (yes) | $N=73, \phi=72, H=\langle 8 \rangle$ | `170` | `170` | `0` | `0` | `0` | `0` | Uncond. Non-Deg |
| `24` | $\mathbb{Z}/2 \times \mathbb{Z}/12$ | `[1,0]` (no) | $N=104, \phi=48, H=\langle 27 \rangle$ | `165` | `97` | `34` | `22` | **`12`** | `5` | All 3 Degenerate Regimes |
| `24` | $\mathbb{Z}/2 \times \mathbb{Z}/12$ | `[0,6]` (yes) | $N=65, \phi=48, H=\langle 51 \rangle$ | `165` | `135` | `0` | `0` | **`30`** | `4` | Strictly Non-Weil Codim-2, No Imag. Quad (Lean) |
| `24` | $(\mathbb{Z}/2)^2 \times \mathbb{Z}/6$ | `[0,0,3]` (no) | $N=104, \phi=48, H=\langle 25 \rangle$ | `157` | `75` | `60` | `8` | **`14`** | `4` | All 3 Degenerate Regimes |
| **Total** | **`25` Pairs (`15` Non-Deg / `10` Deg)** | — | **`25 / 25` Non-Cyclotomic** | **`1,021`** | **`792`** | **`127`** | **`30`** | **`72`** | `5` | **`0` Power-Only Degeneracies** |

### 6.3 Concrete Degenerate CM Fourfolds (`4A` and `4B`) and Fermat Curve Jacobians (`3 <= m <= 60`)

- **Degenerate Non-Fermat CM Fourfolds (`g = 4, dim Hg = 3, defect = 1`, codimension-2 Weil class):**
  - **(4A) Non-simple abelian CM fourfold:** $E \times B_3$, where $B_3$ is the CM threefold attached to the non-cyclotomic sextic CM field $K = \mathbb{Q}(\zeta_{19})^{\langle 7 \rangle}$ (conductor `19`, $G = \mathbb{Z}/6$) and $E$ is an elliptic curve with CM by its imaginary quadratic subfield $\mathbb{Q}(\sqrt{-19})$, yielding split Weil signature $(1, 0) + (1, 2) = (2, 2)$ and codim-2 Weil kernel `[1, -1, 1, -1]` (`PROVED`, `cert_nonfermat_fourfold_4A_abelian_weil`).
  - **(4B) Simple non-abelian CM fourfolds:** Galois closure $\operatorname{Gal}(L/\mathbb{Q}) = \mathbb{Z}/2 \times A_4$ (order `24`, $H = \{1\} \times \mathbb{Z}/3$, trivial right-stabilizer, codim-2 Weil kernel `[1, 1, 1, 1]`, `PROVED`, `cert_nonfermat_fourfold_4B_simple_nonabelian_A4_weil`) and $\mathbb{Z}/2 \times S_4$ (order `48`, $H = \{1\} \times S_3$, concrete totally real quartic $F^+ = \mathbb{Q}[x]/(x^4 - 4x^2 + x + 1)$ of non-square discriminant `1957` and irreducible cubic resolvent $y^3 - 4y^2 - 4y + 15$, yielding $K = \mathbb{Q}(\sqrt{-d}) \cdot F^+$ for any squarefree $d > 0$; `COMPUTED` non-Lean pure-Python matrix replay). Note that by Markman [17] (`arXiv:2502.03415`), Weil classes on abelian fourfolds of Weil type are algebraic across discriminants (via sixfolds of discriminant $-1$ and Schoen degeneration), while Floccari-Fu [18] (`arXiv:2504.13607`) treats discriminant-$1$ Weil fourfolds and all of their powers.
- **Complete Fermat Curve Jacobian Census (`3 <= m <= 60`, `58` Degrees, `COMPUTED` + `PROVED`):**
  - Exact isogeny sum $\sum_i e_i \dim(B_i) = (m-1)(m-2)/2$ and $\dim \operatorname{Hg}(J(C_m)) = \phi(m)/2$ hold across all `58 / 58` degrees.
  - The exact stably non-degenerate set for all $m \ge 3$ is `{3, 4, 5, 6, 8, 10, 12}` (combining our Lean barrier theorem `fermat_5smooth_gt12_hits_minimal_barrier`, the `6` minimal 5-smooth degenerate barriers `{9, 15, 16, 20, 24, 25}`, and prime degeneracy for $p \ge 7$ [8, 20]).
  - Exactly **`94`** primitive individually degenerate simple CM factors appear for $m \le 60$ (`0` in $\dim \le 5$; `63` pure Weil, `24` mixed, `7` strictly non-Weil; `16` carry codimension-2 classes starting at $m = 35$, $B_{[1, 7, 27]}$, $\dim = 12$). The `7` strictly non-Weil Fermat Jacobian factors occur at `m = 27` (`[1, 8, 18]`, $\dim = 9$, $\mathbb{Z}/18$, codim `3`, Lean certified), `m = 35` (`[1, 2, 32]`, $\dim = 12$), `m = 49` (`[1, 2, 46]` and `[1, 4, 44]`, $\dim = 21$), `m = 54` (`[1, 17, 36]`, $\dim = 9$), and `m = 55` (`[1, 4, 50]` and `[1, 5, 49]`, $\dim = 20$).

---

## 7. Verification Architecture, Adversarial Controls, and References

### 7.1 Zero-Dependency Verifier and B3+/B4+ Lean Kernel Replay

`scripts/verify_bundle.py` uses Python 3 standard library exclusively (`0` third-party imports, `0` AST `assert` statements, safe under `python -O -I`, writes `0` bytes inside the unpacked directory) and executes Stages `0` through `7`:
- **Stages `0`–`5`:** Exact manifest/checksum validation, pure-Python stdlib replay of all `18` unimodular Fermat certificates, the rebuilt `[65, 150]` prior-art partition (`56` prior-art + `30` `OPEN`), and `48` all-primes `4p`/`3p` divisibility checks; all `10` machine-checked smooth $\mathbb{P}^{n+1}$ Delsarte/Klein + Klein-65 + `3` weighted Delsarte domination certificates under the strengthened Kreuzer-Skarke smoothness check (`d >= 3`, distinct roots, in-degree $\le 1$); the `18`-pair `{44, 51, 52}` `k = 1..6` lift wall + `2` `k = 4` HNF-basis dual certificates + `2` length-8 codim-2 reductions; all `25` non-Fermat abelian CM Galois pairs (`25/25` Kronecker-Weber realizations) + `24` Lean-matched CM matrix replays (`20` ACM + `4` AllFermatLane) + `1` non-Lean $\mathbb{Z}/2 \times S_4$ fourfold replay + `58`-degree $J(C_m)$ census; and exact parity against `MANUSCRIPT.md` and `README.md`.
- **Stage `6`:** Spawns `13` isolated `python -O -I` planted negative controls mutating real manifest, checksum, certificate, Kreuzer-Skarke smoothness (`[[3,0,0],[1,2,0],[1,0,2]]`), obstruction, CM matrix, and prose parity paths; all `13 / 13` exit `1`.
- **Stage `7`:** Compiles all `4` standalone zero-Mathlib Lean `4.34.1` modules inside a temporary directory with `-DwarningAsError=true` (`0` errors, `0` warnings), runs `lean/CheckReplay.lean` at `trustLevel = 0` over all `4` modules (`945` constants, `126` target theorem types, `360` transitive local helpers, `0 Classical.choice`, `0 sorry`, `0 native_decide`, exact axiom tally `12 [], 43 [propext], 71 [propext, Quot.sound]`, all `486` canonical `(levelParams, Expr)` SHA-256 digests independently re-hashed in Python), and compiles `lean/HodgeCorpus_planted_fail.lean` confirming all `13 / 13` planted Lean false controls across all `4` modules (including `pf13_t2b_singular_branching_delsarte` for $y_0^3 + y_0 y_1^2 + y_0 y_2^2$) are individually refuted by kernel `decide`. Explicit `--lean` and `LEAN_BIN` paths prepend the binary's directory to `PATH` and fail closed on invalid or mismatched binaries (`B4+`).

### 7.2 References (`CITED`)

- [1] P. Deligne, *The Hodge Conjecture*, Clay Mathematics Institute Millennium Problem Description (2000).
- [2] S. Lefschetz, *L'Analysis Situs et la Géométrie Algébrique*, Gauthier-Villars, Paris (1924).
- [3] T. Shioda, *The Hodge conjecture for Fermat varieties*, Math. Ann. 245 (1979), 175-184.
- [4] T. Shioda, *An explicit algorithm for computing the Picard number of certain algebraic surfaces*, Amer. J. Math. 108 (1986), 415-432.
- [5] Z. Ran, *Cycles on Fermat hypersurfaces*, Compositio Math. 42 (1980/1981), 121-142.
- [6] N. Aoki, *On some arithmetic problems related to the Hodge cycles on the Fermat varieties*, Math. Ann. 266 (1983), 23-54.
- [7] N. Aoki, *Some new algebraic cycles on Fermat varieties*, J. Math. Soc. Japan 39 (1987), 385-396.
- [8] N. Aoki, *Simple factors of the Jacobian of a Fermat curve and the Picard number of a product of Fermat curves*, Amer. J. Math. 113 (1991), 779-833.
- [9] H. Pohlmann, *Algebraic cycles on abelian varieties of complex multiplication type*, Ann. of Math. 88 (1968), 161-180.
- [10] K. A. Ribet, *Hodge classes on certain types of abelian varieties*, Amer. J. Math. 105 (1983), 523-538.
- [11] B. Dodson, *The structure of Galois groups of CM-fields*, Trans. Amer. Math. Soc. 283 (1984), 1-32.
- [12] F. Hazama, *Algebraic cycles on certain abelian varieties and powers of special surfaces*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 36 (1989), 487-520.
- [13] F. Hazama, *Hodge cycles on abelian varieties of S-type*, Nagoya Math. J. 117 (1990), 139-153.
- [14] S. Abdulali, *Algebraic cycles in families of abelian varieties*, Canad. J. Math. 46 (1994), 1121-1134.
- [15] S.-J. Kang, *Refined motivic dimension of some Fermat varieties*, Bull. Aust. Math. Soc. 93(2) (2016), 223-230.
- [16] M. Miranda, H. Movasati, L. Rufino, and R. Villaflor, *Lengths of Hodge characters in Fermat varieties*, arXiv:2609.27301 (September 2026).
- [17] E. Markman, *Cycles on abelian 2n-folds of Weil type from secant sheaves on abelian n-folds*, arXiv:2502.03415 (2025).
- [18] S. Floccari and L. Fu, *The Hodge conjecture for Weil fourfolds with discriminant 1 via singular OG6-varieties*, J. Math. Pures Appl. 210 (2026), 103876 (arXiv:2504.13607).
- [19] K. Yamamoto, *The gap group of multiplicative relationships of Gaussian sums*, Symposia Mathematica XV (1975), 427-440.
- [20] N. Koblitz and D. Rohrlich, *Simple factors in the Jacobian of a Fermat curve*, Canad. J. Math. 30 (1978), 1183-1205.
- [21] M. Pastrana and R. Villaflor, *Hodge cycles of Klein hypersurfaces*, arXiv:2611.29763 (November 2026).
- [22] G. da Silva Jr., *Notes on the Hodge Conjecture for Fermat Varieties*, Experimental Results 2 (2021), e22 (arXiv:2101.04739).
- [23] R. Jumagulov, *The Hodge conjecture for Fermat fourfolds of odd degree at most 199*, arXiv:2608.18134 (2026).
