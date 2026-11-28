# One-Column Covering-Array Extension: Monotone Hypergraph Duality, Strength-3 Hub-Row Hardness, Cubic Padding Bounds, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p71-covering-array-extension-v1` (Version `1.0.0`, `2026-11-28`, `GCY-2` Standard)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

## Main Result & Scope Summary

- **Covering-Array Extension Theory (`PROVED`):** Formalizes and proves offline in standalone zero-Mathlib Lean `4.34.1` (`lean/CoveringArrayExtensionCertified.lean`) the core combinatorial theory of one-column binary covering-array extension: the extension-to-splitting equivalence (`class_lemma_and_extension_iff`; criterion `CITED` Kokkala 2017, Hiess 2024), strength-4 definition equivalence (`Strength`, `StrengthLe`, `CA4`) and exponential width bound `k <= 2^(N-1)`, repeated-row deletion and uncolorable-class cover bound `k <= s * m` (`k <= 2m` for pair classes), constructive minimal hitting-set core existence and clutter involution, two-way strength-2 reduction to monotone hypergraph non-duality (`Extends M 2 <-> NonDuality G H` with `|G| <= 2k`, `|H| <= k(N-1)` forward and `rows <= n + 4`, `cols <= |G| + |H| + 2` totalized reverse, crediting Eiter and Gottlob 1995, Theorem 4.13 / Seymour), double-padding strength raising `t -> t + 1` with exact size bounds, and the totalized strength-3 hub-row reduction from Positive NAE-3SAT (Lovász 1973; Schaefer 1978).
- **Exact Cubic Padding Bounds & `PaddingFour` Threshold-4 Counterexample (`PROVED` / `COMPUTED`):** Proves `k = 4m + 2`, `R = n + k + 2P`, `P <= (k^3 + 5k + 6)/6`, `R <= n + (k^3 + 8k + 6)/3` (with exact divisibility by `6` and `3` and exact cleared-denominator equivalence), and verifies the exact hub-row padding refinement `P_exact(m) = (32m^3 - 12m^2 + 16m + 9)/3` across all `11` benchmarks in `data/hub_row_benchmarks.json` (SHA-256 `3986b8b3dbc7bfe50e00037dc5855ec635e76feb72e729a8efcb6b5935f5ebe3`), from `m = 1` (`15 <= 42`, `R = 39 <= 93`) through the Fano plane (`m = 7`, `3,503 <= 4,526`, `R = 7,043 <= 9,089`) and `K_5^(3)` (`m = 10`, `10,323 <= 12,384`, `R = 20,693 <= 24,815`). Conversely, proves that relaxing the independent padding threshold to size `<= 4` strictly breaks the cubic bound already at `m = 4, k = 18`: `C(8,4) * 2^4 = 70 * 16 = 1,120 > 988` and `18 + 2 * 1,120 = 2,258 > 1,994`.
- **Small-Parameter Non-Extendibility & Duality Witnesses (`PROVED` / `COMPUTED`):** `data/small_exact_witnesses.json` (SHA-256 `026e55f44a42e67de572ebdcce0a93f6b17e7a17506f561a8762caf13dfe79da`) certifies Colbourn, Kéri, Rivas Soriano, and Schlage-Puchta (2010) representative 7 of `CA(12; 3, 6, 2)` (raw `array.txt` SHA-256 `4ae1cb38635dadc1f89c6f46f46026c46e18bbc96adce9459ad634692d8531a3`) as strength 3 and non-extendible (both by constructive backtracking in Lean and exhaustive `4,096`-column check in Python), Fano NO vs. Fano-minus-one-line YES, fixed hub outputs (`8 x 3` cube YES, `8 x 4` odd-parity NO), strength-4 controls (`16 x 5` even-parity vs. `4 x 4` identity), and `8` strength-2 monotone duality witnesses including a 6-vertex 3-matching `LocalPair` non-dual witness and a broken-`LocalPair` fallback witness.
- **Standalone Zero-Mathlib Lean `4.34.1` Core (`PROVED`):** `lean/CoveringArrayExtensionCertified.lean` compiles with `-DwarningAsError=true` (`0` errors, `0` warnings) and passes `lean/CheckReplay.lean` at `trustLevel = 0` (`948` local constants, `12/12` pinned canonical `Expr` theorem types, `188/188` pinned transitive local helper definitions, `0 Classical.choice`, `12` targets `[propext, Quot.sound]`, `6/6` standalone planted Lean controls refuted by kernel `decide`).
- **Literature & Companion Context (`CITED` / `CONDITIONAL`):** Credits Kleitman and Spencer (1973), Lovász (1973), Schaefer (1978), Seroussi and Bshouty (1988, full text not directly inspected; no priority claimed), Eiter and Gottlob (1995, Theorem 4.13 / Seymour), Fredman and Khachiyan (1996, giving quasi-polynomial `EXT-2` and the ETH-free consequence that if `EXT-2` is NP-hard under polynomial-time reductions then `NP <= DTIME(n^{O(log n)})`; `CONDITIONAL` ETH remark notes OpenAI's 26 October 2026 claimed Lean-verified ETH refutation is under external review and unconfirmed), Colbourn et al. (2010), Lawrence et al. (2011), Kokkala (2017), Garn and Simos (2017), Garn (2019), Kampel et al. (2023), Kampel (2024), Hiess (2024), Hiess and Kampel (2025), and Kobayashi, Kurita, and Wasa (2026, `arXiv:2610.11473`, proof not audited; same unconfirmed 26 October 2026 ETH refutation note). Disjoint from companion computational deposit `gcy-p35-covering-arrays-can4-v1` (Sonny 2026, Version DOI `10.5281/zenodo.24574179`, Concept DOI `10.5281/zenodo.24574178`); contains zero covering-array generator or search source code.
- **Explicit Open Walls (`OPEN`):** Mechanizing Turing-machine bit-time bounds for dense-table reductions in Lean, the distinct-row variant of strength-3 NP-completeness, whether monotone dualization / `EXT-2` lies in P, proof-system cost transfer, direct full-text inspection of Seroussi and Bshouty (1988), exact `CAN(t, k, 2)` tables, and outside specialist peer review remain strictly **`OPEN`**.

## Cryptographic Integrity Anchor

The published SHA-256 digest of the release zip archive is the **root cryptographic integrity anchor** for this deposit. Verify the downloaded archive SHA-256 against the published Zenodo record before unpacking; once unpacked, `scripts/verify_bundle.py` enforces exact disk manifest parity, `SHA256SUMS.txt` verification across all `9` sealed payload files, pinned SHA-256 verification of both JSON data certificates, manuscript/README/Bridge/Lean-header parity, `9/9` isolated planted Python controls, and canonical Lean type and helper digest pinning.

## Bundle Contents (`10` Files)

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full mathematical manuscript (Sections 1–6), Claim Taxonomy, Integrity Anchor, Formal-to-Informal Bridge & Non-Goals, archival Mathlib SHA-256 references, proofs, threshold-4 counterexample analysis, controls, and 17 references |
| `README.md` | Overview, scope boundary, integrity anchor notice, and offline verification commands |
| `LICENSE-CC-BY-4.0.txt` | Creative Commons Attribution 4.0 International license text |
| `data/hub_row_benchmarks.json` | `11` exact hub-row reduction benchmarks (`m = 0..10`), `m = 1..6` cubic/quartic arithmetic table, and `PaddingFour` threshold-4 counterexample (`m = 4, k = 18`) |
| `data/small_exact_witnesses.json` | `CA(12; 3, 6, 2)` rep 7 non-extendible array, fixed hub outputs, strength-4 parity controls, and `8` strength-2 monotone duality witnesses |
| `lean/CoveringArrayExtensionCertified.lean` | Standalone zero-Mathlib Lean `4.34.1` core (`948` constants, `12` target theorems, `0 Classical.choice`) |
| `lean/CoveringArrayExtensionCertified_planted_fail.lean` | `6` standalone planted Lean negative controls refuted by kernel `decide` |
| `lean/CheckReplay.lean` | Zero-Mathlib `trustLevel = 0` kernel-replay and canonical `Expr` SHA-256 type-and-helper pin verifier (`12` targets, `188` helpers) |
| `scripts/verify_bundle.py` | Pure Python 3 stdlib zero-assert, zero-write offline verifier (Stages 0–5) |
| `SHA256SUMS.txt` | Exact SHA-256 digests of the `9` sealed payload files |

## Offline Verification Commands

Requires Python 3 (standard library only — zero third-party packages) and optionally standalone zero-Mathlib Lean `4.34.1`. Every command writes `0` bytes inside the unpacked `gcy-p71-covering-array-extension-v1/` folder.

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
