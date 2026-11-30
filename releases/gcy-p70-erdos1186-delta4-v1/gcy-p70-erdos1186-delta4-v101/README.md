# Unconditional 1230461/9531180832 Lower Bound for Monochromatic 4-AP Density (Erdős Problem #1186): Lemma B Certificates, Aut(A) = Z_2 Symmetry Compression, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p70-erdos1186-delta4-v1` (Version `1.0.1`, `2026-11-29`, The GCY Standard `gcy-standard/2026`; continues Concept DOI `10.5281/zenodo.24632700`, superseding Version `1.0.0` DOI `10.5281/zenodo.24632701`)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

## Version 1.0.1 Erratum and Changelog

Version `1.0.1` (`2026-11-29`) continues Concept DOI `10.5281/zenodo.24632700` (superseding Version `1.0.0` `10.5281/zenodo.24632701`) as a **text, literature-normalization, benchmark-framing, and citation erratum only**:

- **100% Mathematical & Artifact Invariance:** The certified lower bound `delta_4 >= 1230461/9531180832` (`> 0.000129098`), all conditional `m = 41`, Proposition A, cyclic, and `k = 3` results, all three certificate data JSON files (`data/*.json`), all three standalone zero-Mathlib Lean `4.34.1` files (`lean/*.lean`), `scripts/verify_bundle.py`, and `LICENSE-CC-BY-4.0.txt` are **100% unchanged and byte-identical** to Version `1.0.0`.
- **Erratum Fixes:** (1) Corrected the `v1.0.0` prose gloss and table entry where Lu and Peng's fraction-of-4-APs normalization (`delta_4 = m_4/6`) had been applied to Butler, Costello, and Graham (2010): BCG already count monochromatic 4-APs per `n^2` directly (Fact 1 `1/W(2,4)^3 = 1/42875`; 36-block coloring `< 0.0172202 n^2`, with no factor of `6` and no `0.1033214`), whereas Lu and Peng (2012, `arXiv:1107.2888`) normalize `m_4` as a fraction of all 4-APs (`AP_4([n]) ~ n^2/6`), writing `m_4([n]) >= 6/W(2,4)^3 + o(1)` (citing BCG) and constructing `m_4([n]) <= 1/12` (`33.33%` below random `1/8`), which converts per `n^2` to `delta_4 = m_4/6 <= 1/72`; our `1230461/9531180832` bound was already proved and computed in that exact per-`n^2` normalization; (2) added transparent comparison against the sharper elementary double count using `W(2,4) = 35` directly (`~n^2/68` length-35 APs, at most `sum_{j=1}^{11}(35-3j) = 187` per 4-AP, giving `1/12716 ≈ 7.8641e-5` [`PROVED`, elementary], so our bound improves on it by `~1.642x` [`COMPUTED`], vs `5.535x` over BCG Fact 1's crude `1/42875`); (3) clarified Wolf (2010) as treating the `Z_p` / `F_p` analogue (`cf.`, distinct from integer `{1..n}` as listed on `erdosproblems.com/1186`) and Lu–Peng (2012) as treating both `Z_n` / `F_p` and the integer `1/72` upper bound; (4) updated standard naming to **The GCY Standard** (`gcy-standard/2026`).

## Main Result & Scope Summary

- **Unconditional `k = 4` Lower Bound (`PROVED`, computer-assisted):** In the `formal-conjectures` / `erdosproblems.com/1186` per-`n^2` normalization for Erdős Problem `#1186`, Lemma B at window length `m = W(2, 4) = 35`, `K = 29` bins (`W = 1, t = 1`, `data/cert_vdw35_k29.json`, SHA-256 `c7b79ffab676a7cd48449a5b7bee49c3d4f419b2ed4eb0202d668f12735efa0d`) proves unconditionally that
  `delta_4 >= 1230461/9531180832` (strictly downward-truncated `0.000129098`, exceeding `5.535x` BCG Fact 1's crude double-counting bound `1/35^3 = 1/42875` [`COMPUTED`] and improving by `~1.642x` [`COMPUTED`] over the sharper elementary length-35 double count `1/12716 ≈ 7.8641e-5` [`PROVED`, elementary]). Both the exhaustive `W(2, 4) = 35` search (`20,351` nodes, zero symmetry reduction, plus length-34 witness) and the complete `cert35` coverage grid (`max_val = 999,984`) replay live in exact Python stdlib.
- **Literature Context (`CITED`):** Builds on van der Waerden (1927), Chvátal (1970, `W(2, 4) = 35`), Gatermann and Parrilo (2004), Parrilo, Robertson, and Saracino (2006, 2008, `k = 3` SDP hierarchy and `L = 128` bound `1675/32768`), Cameron, Cilleruelo, and Serra (2007), Butler, Costello, and Graham (2010, directly per `n^2`: `k = 4` upper bound `< 0.0172202` and Fact 1 crude lower bound `1/W(2,4)^3 = 1/42875`), Lu and Peng (2012, fraction-of-4-APs `m_4([n]) <= 1/12`, i.e., integer `delta_4 = m_4/6 <= 1/72` per `n^2`, plus `Z_n` / `F_p` bounds), Yang and Mao (2026), `veljjanoski` (`google-deepmind/formal-conjectures` PR `#7467`), and unrefereed `k = 3` works by Toledo (2026) and Snively (2026), alongside `cf.` Wolf (2010) for the `Z_p` / `F_p` analogue (with `erdosproblems.com/1186` currently listing only `F_p`-analogue bounds).
- **Conditional `k = 4` Extension (`CONDITIONAL` on external `WindowMin`):** At `m = 41, K = 10` (`data/cert_m41_k10.json`, SHA-256 `f904a0eb37d9d04ca29228c1a899fe70ea60cdec8797997277cd1757dbdae2a9`), subject to the explicit hypothesis `WindowMin` that the ten weighted `41`-window minima equal `t = [338, 190, 276, 343, 281, 308, 269, 343, 284, 201]` (computed externally by two independent solvers over `~8.7e8` branch-and-bound nodes and NOT re-searched inside this archive), live exact grid verification yields `0.000468160` (closed bins) and `0.000471206` (sharp half-open bins, `> 20.20x` BCG Fact 1 `1/42875`, `~5.99x` the sharper elementary `1/12716` count).
- **Degree-`<= 3` Minorant Obstacle & Cyclic Bounds (`PROVED` / `COMPUTED`):** Proposition A proves that every degree-`<= 3` pointwise minorant of the 4-AP indicator on `{-1,+1}^4` has constant term `<= 0`. Explicit cyclic constructions give `delta_4 <= 31/2178` (upward-rounded `0.0142333`, below Butler–Costello–Graham `0.0172202` and strictly above Lu & Peng `1/72`) and period-11 `1/66 < 1921/87846` (same 1-point proportion `5/11`).
- **Part B (`k = 3`, Distinct from `k = 4`: `Aut(A) = Z_2` Compression & `L = 128` PSD Check, `PROVED` / `COMPUTED`):** Proves reversal invariance of `B_{2m}` and `A_{2m}` for all even `L = 2m`, proves `|Aut(A_L)| = 2` at `L = 64, 128` (cyclic shift fails on `248` and `504` entries), proves centrosymmetric `P +/- QJ` block PSD soundness and convex averaging, and verifies the published Parrilo–Robertson–Saracino (2006, 2008) `L = 128` witness (`1675/32768`, `data/prs_l128_z2_blocks.json`, SHA-256 `8e9f46170c8ded63b2bccf2bd0e178b1d89f52151c45f31dec9d939106df434f`) via both exact `64 x 64` rational Gram reconstruction (`0/8192` mismatches, `128/128` positive weights) and live fraction-free Bareiss strict-PD elimination (`64 + 64` positive pivots, `87,360` exact divisions).
- **Standalone Zero-Mathlib Lean `4.34.1` Core (`PROVED`):** `lean/Erdos1186Certified.lean` compiles with `-DwarningAsError=true` (`0` errors, `0` warnings) and passes `lean/CheckReplay.lean` at `trustLevel = 0` (`469` local constants, `12/12` pinned canonical `Expr` theorem types, `107/107` pinned transitive local helper definitions, `0 Classical.choice`, `2` targets `[]`, `1` target `[propext]`, `9` targets `[propext, Quot.sound]`, `6/6` standalone planted Lean controls refuted by kernel `decide`).
- **Explicit Open Walls (`OPEN`):**
  - The sharp asymptotic value of `delta_4` (`1/72` vs. current lower bounds) and higher `k >= 5` remain strictly **`OPEN`**.
  - Removing the external `WindowMin` hypothesis on `cert41`, kernelizing `W(2,4)=35`, `cert35.gridOK`, and `L=128` matrix rows inside Lean, and outside specialist peer review remain **`OPEN`**.

## Cryptographic Integrity Anchor

The published SHA-256 digest of the release zip archive is the **root cryptographic integrity anchor** for this deposit. Verify the downloaded archive SHA-256 against the published Zenodo record before unpacking; once unpacked, `scripts/verify_bundle.py` enforces exact disk manifest parity, `SHA256SUMS.txt` verification across all `10` sealed payload files, pinned SHA-256 verification of all three data JSON files, manuscript/README/Bridge/Lean-header parity, and canonical Lean type and helper digest pinning.

## Bundle Contents (`11` Files)

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full mathematical manuscript (Sections 1–6), Claim Taxonomy, Integrity Anchor, Formal-to-Informal Bridge & Non-Goals, written proof of Lemma B, Proposition A, cyclic constructions, `k = 3` `Aut(A) = Z_2` compression, controls, and 13 references |
| `README.md` | Overview, scope boundary, integrity anchor notice, and offline verification commands |
| `LICENSE-CC-BY-4.0.txt` | Creative Commons Attribution 4.0 International license text |
| `data/cert_vdw35_k29.json` | Unconditional `k = 4` Lemma B certificate (`m = 35, K = 29`, exact bound `1230461/9531180832`) |
| `data/cert_m41_k10.json` | Conditional `k = 4` Lemma B certificate (`m = 41, K = 10`, closed `0.000468160` / sharp `0.000471206`) plus cyclic patterns |
| `data/prs_l128_z2_blocks.json` | Published `k = 3` `L = 128` Parrilo–Robertson–Saracino witness diagonal and exact `64 x 64` rational Gram blocks (`1675/32768`) |
| `lean/Erdos1186Certified.lean` | Standalone zero-Mathlib Lean `4.34.1` core (`469` constants, `12` target theorems, `0 Classical.choice`) |
| `lean/Erdos1186Certified_planted_fail.lean` | `6` standalone planted Lean negative controls refuted by kernel `decide` |
| `lean/CheckReplay.lean` | Zero-Mathlib `trustLevel = 0` kernel-replay and canonical `Expr` SHA-256 type-and-helper pin verifier (`12` targets, `107` helpers) |
| `scripts/verify_bundle.py` | Pure Python 3 stdlib zero-assert, zero-write offline verifier (Stages 0–6) |
| `SHA256SUMS.txt` | Exact SHA-256 digests of the `10` sealed payload files |

## Offline Verification Commands

Requires Python 3 (standard library only — zero third-party packages) and optionally standalone zero-Mathlib Lean `4.34.1`. Every command writes `0` bytes inside the unpacked `gcy-p70-erdos1186-delta4-v101/` folder. Because `scripts/verify_bundle.py` is preserved **100% byte-identical** to Version `1.0.0`, its startup line prints `Verifying bundle: gcy-p70-erdos1186-delta4-v1` even when run inside `gcy-p70-erdos1186-delta4-v101/`; this is expected.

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
