# Algebraic Proof Complexity Foundations over F_2: Degree-Five Floor, Two-Bit Preservation, Column Theorem, Completion Floor, Product Survival, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p72-ens-foundations-f2-v1` (Version `1.0.0`, `2026-11-28`, `GCY-2` Standard)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

## Main Result & Scope Summary

- **Algebraic Proof Complexity Foundations over F_2 (`PROVED`):** Formalizes and proves offline in standalone zero-Mathlib Lean `4.34.1` (`lean/EnsFoundationsF2Certified.lean`) the core structural theorems of Extended Nullstellensatz (`ENS`) over $\mathbb{F}_2$: Boolean polynomial ring laws, constructive cube uniqueness, and charged row calculus (`boolean_ring_and_row_calculus_foundations`), **Theorem A — Degree-Five Floor** ($C_D(F, E) = R_D(F)$ for all $D \le 4$ and complete leveled packages $E$, `theorem_a_degree_five_floor`), **Theorem C2 — Two-Bit Preservation** ($C_D(F, E) = R_D(F)$ at every budget $D$ for $\le 2$-variable blocks, together with the constructive Two-Point Lemma, 3-variable affine impossibility, and `TwoBit.Three` sharpness witness $q \in C_5 \setminus R_5$, `theorem_c2_two_bit_preservation`), **Theorem P & Corollary P2 — Product Survival and Inert Packages** (`theorem_p_product_survival_and_cor_p2_inert`), **Theorem I / $I_D$ — Column Theorem at Every Budget $D$** with Lemma $I.2_D$ and Proposition I.5 forced refusal (`theorem_i_column_theorem_all_degrees`), and **Theorem G — Completion Floor** ($C_D(F, E) \subseteq R_{D + (e-1)(D - c_F)}(F)$) with mixed substitution (Lemma G3), telescoping (Lemma G2), functional $\neg\mathrm{PHP}_n$ thresholds (`n >= 18` for $e = 2$, `n >= 26` for $e = 3$), Lemma G5 restriction monotonicity & $m \le n$ gateway, and Proposition G6 hole-symmetric design parity obstruction ($D = 0 \vee (D = 1 \wedge n \equiv 1 \pmod 2)$).
- **Supporting Modules (`TableDesigns` & `Pvnp` Pair Survival, `PROVED` / `COMPUTED`):** Proves gadget sections, all four stifling laws, channel soundness, and section retraction (`table_designs_sections_stifling_and_retraction`), together with the exact cleared-denominator orthogonal-pair fiber identity $N \cdot p^{R+1} = p^{n+m}(p^R + p - 1)$, giving pair survival $\le 5/8$ over $\mathbb{F}_2$ ($R \ge 2$) and $\le (2p - 1)/p^2$ over $\mathbb{F}_p$ ($R \ge 1$), plus concrete matrix enumerations (`40/64`, `45/81`, `33/81`, `pair_survival_exact_counting_bounds`).
- **Kernel-Checked & Pure-Python Exact Finite Witness Certificates (`PROVED` / `COMPUTED`):** `data/ens_witness_certificates.json` (SHA-256 `a4594b4eab1d33da385778686fa1948841f6aca738854048c6029a923c0bca70`) and `data/f2_exact_benchmarks.json` (SHA-256 `432e7c68a492412f53666037c305e616439239c30e7c749f0abfecd13d1d67c7`) certify `SmallData` (`n_old = 6, D = 3, |ell0| = 22, dim R_3 = 41 = dim C_3`), the height-4 Horn pyramid $H_4$ (`n_old = 15, D = 5, |ell0| = 1,171` proving `1 ∉ R_5`, `502`-row extended refutation across `4` packages, refusals `cert2/3/4` of `11/10/17` rows, forced refusal of $P_4$, and pure-Python exact $\mathbb{F}_2$ RREF certifying `1 ∈ R_6(H_4)` over `35,424` rows of rank `9,907` so $d_{\mathrm{NS}}(H_4) = 6$), the height-5 Horn pyramid $H_5$ (`n_old = 21`, Lean-proved `279`-row extended refutation at $D = 7$, degree-2 completion $\sigma$ demonstrating Theorem G via $D^* = 13$, direct `262`-row base refutation `1 ∈ R_8`, and pure-Python exact `97,675`-state reversible-pebbling base design killing all `688,325` admitted $D = 7$ base rows to certify `1 ∉ R_7(H_5)` and exact $d_{\mathrm{NS}}(H_5) = 8$), `TwoBit.Three` (`D = 4`: `5 = 5`, `D = 5`: `11 < 12`, gap `1`, `13`-row certificate), exact $\neg\mathrm{PHP}_2$..$\neg\mathrm{PHP}_4$ NS degrees (`2, 3, 4`), and `7` finite-field pair-survival benchmarks.
- **Standalone Zero-Mathlib Lean `4.34.1` Core (`PROVED`):** `lean/EnsFoundationsF2Certified.lean` compiles with `-DwarningAsError=true` (`0` errors, `0` warnings) and passes `lean/CheckReplay.lean` at `trustLevel = 0` (`1465` local constants, `12/12` pinned canonical `Expr` theorem types, `241/241` pinned transitive local helper definitions, `0 Classical.choice`, `11` targets `[propext, Quot.sound]`, `0` targets `[]`, `0` targets `[propext]`, `1` targets `[Quot.sound]`, `6/6` standalone planted Lean controls refuted by kernel `decide`).
- **Literature & Companion Context (`CITED` / `CONDITIONAL`):** Credits Cook (1971), Cook and Reckhow (1979), Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (1994, 1996), Buss–Impagliazzo–Krajíček–Pudlák–Razborov–Sgall (1996, 1997), Razborov (1998), Buss (1998), Beame and Riis (1998), Impagliazzo–Pudlák–Sgall (1999), Alekhnovich and Razborov (2001, 2003), Krajíček (2019, 2023, 2024, 2026), de Rezende–Meir–Nordström–Robere (2020), and Braun (2026, `Res(⊕)` bit-PHP Lean 4 formalization). Disjoint from live companion deposit `gcy-ens-count3-v1` (Sonny 2026, Zenodo DOI `10.5281/zenodo.24592841`). Archival Mathlib SHA-256 references (`gcy-lean-proof-complexity-v1`, `1,578` `UniqS` theorems, `nanoda 0.4.26` `Pvnp` record) are `CITED` only and not bundled or recompiled here.
- **Explicit Open Walls (`OPEN`):** $\mathrm{P} \neq \mathrm{NP}$, $\mathrm{NP} \neq \mathrm{coNP}$, unconditional $\mathrm{AC}^0[2]$-Frege / Frege / Extended Frege lower bounds, general unbounded-extension ENS lower bounds beyond fixed completion degree $e$ or the scoped theorems above, Witness Family Lemma W, Relative Column Theorem $I'$ at $D \ge 6$, the Seven Ceiling Conjecture, and outside specialist peer review remain strictly **`OPEN`**.

## Cryptographic Integrity Anchor

The published SHA-256 digest of the release zip archive is the **root cryptographic integrity anchor** for this deposit. Verify the downloaded archive SHA-256 against the published Zenodo record before unpacking; once unpacked, `scripts/verify_bundle.py` enforces exact disk manifest parity, `SHA256SUMS.txt` verification across all `9` sealed payload files, pinned SHA-256 verification of both JSON data certificates, manuscript/README/Bridge/Lean-header parity, `9/9` isolated planted Python controls, and canonical Lean type and helper digest pinning.

## Bundle Contents (`10` Files)

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full mathematical manuscript (Sections 1–7), Claim Taxonomy, Integrity Anchor, Formal-to-Informal Bridge & Non-Goals, archival Mathlib SHA-256 references, proofs, witness certificates, controls, and 15 references |
| `README.md` | Overview, scope boundary, integrity anchor notice, and offline verification commands |
| `LICENSE-CC-BY-4.0.txt` | Creative Commons Attribution 4.0 International license text |
| `data/ens_witness_certificates.json` | Exact finite witness certificates for `SmallData`, height-4 Horn pyramid $H_4$, and height-5 Horn pyramid $H_5$ |
| `data/f2_exact_benchmarks.json` | Exact $\neg\mathrm{PHP}_2$..$\neg\mathrm{PHP}_4$ NS degrees, Prop G6 symmetry table, min completion degrees, 7 RREF preservation checks, `TwoBit.Three` sharpness witness, and 7 pair-survival matrices |
| `lean/EnsFoundationsF2Certified.lean` | Standalone zero-Mathlib Lean `4.34.1` core (`1465` constants, `12` target theorems, `0 Classical.choice`) |
| `lean/EnsFoundationsF2Certified_planted_fail.lean` | `6` standalone planted Lean negative controls refuted by kernel `decide` |
| `lean/CheckReplay.lean` | Zero-Mathlib `trustLevel = 0` kernel-replay and canonical `Expr` SHA-256 type-and-helper pin verifier (`12` targets, `241` helpers) |
| `scripts/verify_bundle.py` | Pure Python 3 stdlib zero-assert, zero-write offline verifier (Stages 0–5) |
| `SHA256SUMS.txt` | Exact SHA-256 digests of the `9` sealed payload files |

## Offline Verification Commands

Requires Python 3 (standard library only — zero third-party packages) and optionally standalone zero-Mathlib Lean `4.34.1`. Every command writes `0` bytes inside the unpacked `gcy-p72-ens-foundations-f2-v1/` folder.

```bash
# Full exact-stdlib + Lean 4.34.1 verification (default)
python -O -I scripts/verify_bundle.py

# Pure-Python exact-stdlib verification only (no Lean installation required)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Standalone Lean 4.34.1 verification only (with integrity and Bridge parity)
python -O -I scripts/verify_bundle.py --only-lean

# Explicit Lean 4.34.1 binary path (works with stripped PATH; fails closed on invalid binary)
python -O -I scripts/verify_bundle.py --lean /path/to/lean
```
