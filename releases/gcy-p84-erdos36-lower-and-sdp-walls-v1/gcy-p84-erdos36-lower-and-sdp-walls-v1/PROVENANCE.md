# Provenance Ledger and Attribution (Shoulders of Giants)

- **Deposit ID:** `gcy-p84-erdos36-lower-and-sdp-walls-v1` (GCY-2 Standard)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **Predecessor Lineage:** Continues `gcy-p41-erdos36-v2` (Version DOI `10.5281/zenodo.24592093`, Concept DOI `10.5281/zenodo.24565494`) and `gcy-p41` v1 (`10.5281/zenodo.24565495`, 2026)

---

## 1. Archival Study Forecast Lineage & Baseline Definitions

This release consolidates four offline mathematical investigations executed on `2026-11-29` (UTC). Before running solvers in each track, quantitative hypotheses and pass/kill thresholds were recorded locally in offline workspace forecast logs **without external third-party timestamping** (and therefore are not claimed as externally verified pre-registrations). Raw workspace log files are omitted per GCY-2 manifest policy (`G1-NO-STRAY-FILES`); instead, sanitized verbatim summaries of every hypothesis and criterion are archived directly inside `data/study_forecasts_archive.json` (`25,570` bytes, `SHA-256 = 1e79f7c6aab05d73ee9187e62f0d5202c76a1a6d08739fb6ae0add17df9ad441`) for inspection alongside `MANUSCRIPT.md` Section 4.2:

1. **Odd-Partitioning Phase-Transition Track (`2026-11-29T02:20:29Z` UTC, baseline tag `E36-JF2B`):**
   Recorded the `n = 12 -> 16 -> 20` collapse of 1D/2D odd-functional space partitioning (`data/phase3a_odd_functional_partition_diag.json`) and supplied prior unpublished `17`-leaf Round-2 lower baseline `E36-JF2B = 0.38063161889244537717`.
2. **Purely-Even Ceiling & State-Dependent / F4 Audit Track (`2026-11-29T05:26:11Z` UTC, prior `Step(37,632)` baseline tag `E36-IMMORTALITY`):**
   Recorded forecasts for Clarabel discrete `EvenDisc(n)` vs. cut-polytope floors (`data/phase1a_exact_clarabel_shor_ladder.json`), the 91-atom purely-even minimax ceiling (`data/cert_deepest_even_minimax_ceiling.json`), Self-Weighted $L^2/L^1$ Rayleigh separation, the $O(1/n)$ Poincaré F4 barrier (`data/phase2b_poincare_f4_audit.json`), and supplied prior unpublished `Step(37,632)` upper baseline `E36-IMMORTALITY = 0.380855635430006937243452690493`.
3. **Global Sandwich & Cubic-Bernstein Track (`2026-11-29T08:20:24Z` UTC):**
   Recorded the tightened 17-leaf `n = 240` continuum lower bound (`data/cert_global_e36_sandwich_n240.json`), 3D and 4D champion-pinned purely-even ceilings (`data/cert_even_3d_champion_n192.json`, `data/cert_even_4d_champion_n192.json`), the zero-split discontinuous PL `DG-1(18,816)` cubic-Bernstein witness (`data/cert_upper_dg1_18816_D1e20.json`), and the `Step(75,264)` exact witness (`data/cert_upper_step_75264_D1e22.json`), building on prior unpublished `Step(18,816)` upper baseline `E36-EXACT = 0.38085563543000711671`. Confirmed forecasts, missed forecasts, and uncrossed ceilings (`0.3806434808813632` lower wall and external open `PR #429` `N = 75,264` at `0.3808556354299993`) are reported transparently in `MANUSCRIPT.md` Section 4.2.
4. **Shift-Mollified Fourier Degree-4 Obstruction Track (`2026-11-29T12:35:39Z` UTC):**
   Recorded the Frequency-Escape Affine Cancellation Obstruction (`data/cert_frequency_escape_obstruction.json`, cross-referenced by SHA-256 inside `data/phase1d_smoothing_truncation_tradeoff.json`) and quantitative smoothing-truncation barrier (`M <= 32`).

Every exact integer/`Fraction` certificate in `data/*.json` is independently replayed from raw payloads using zero-float integer Cholesky–Gershgorin, exact rational `Fraction` arithmetic, and 6-prime deterministic NTT + CRT in `scripts/verify_bundle.py`, paired with the standalone zero-Mathlib Lean `4.34.1` `B3+/B4+` kernel suite `lean/Erdos36LowerAndWallsCertified.lean`.

---

## 2. Cryptographic Inventory of Staged Data Files (`12` JSON Files)

| Archive Path | Bytes | SHA-256 |
|---|---:|---|
| `data/cert_deepest_even_minimax_ceiling.json` | `73,807` | `e2cc74e9e847157a435cf7ea04889a245e425eddd5952b542739e26062e0629d` |
| `data/cert_even_3d_champion_n192.json` | `96,217` | `1a266c9d188613a5d409ce56e5062384584a3578b84cf2ee1762d1097f02651c` |
| `data/cert_even_4d_champion_n192.json` | `94,542` | `c73d2608c944a18fd8d7755001c0c466fcab47280e053af36b2beaf1c3cadc19` |
| `data/cert_frequency_escape_obstruction.json` | `27,224` | `5db851e0137f19c80f48ab7189bf7100110b389c1a3d23bd236908451785adff` |
| `data/cert_global_e36_sandwich_n240.json` | `319,004` | `583ee03f0a2cd86f5203484b713eb1b8ffbf40d737861278e9b7530ce7a7f288` |
| `data/cert_upper_dg1_18816_D1e20.json` | `636,032` | `77c1108e8dabefd992d42d83c8a0c0ae95ad9bbf9325cbff834aa247aecd28a3` |
| `data/cert_upper_step_75264_D1e22.json` | `1,442,879` | `142218e60933ca4f047318e46aa2ac1f545000bdab7cdfc1b2bb4a0406ec38e2` |
| `data/phase1a_exact_clarabel_shor_ladder.json` | `3,970` | `b94b3a813d50e46099eeb6bfa6f8fea8ab9f38b2e32972a6ade8dea0dbd5eab7` |
| `data/phase1d_smoothing_truncation_tradeoff.json` | `6,613` | `38edccbb1fd33e1f0788c1c7a8af69f91d9cd2223c9a90ff8db0d9111d734afd` |
| `data/phase2b_poincare_f4_audit.json` | `4,558` | `c5565df9729fc305e4d969958579d029c4df88314c8cf55825987e34a1f5e924` |
| `data/phase3a_odd_functional_partition_diag.json` | `37,866` | `c18e8a579ee68eddc8f22ffc76fbc045e17a7fbf332815b2968a79edb5ccb10d` |
| `data/study_forecasts_archive.json` | `25,570` | `1e79f7c6aab05d73ee9187e62f0d5202c76a1a6d08739fb6ae0add17df9ad441` |

---

## 3. Attribution (Shoulders of Giants)

This work relies directly on the combinatorial, analytical, optimization, and formal-verification foundations built by:

- **P. Erdős (1955)** and **P. Scherk (1955)** — original formulation and initial lower bound for the Minimum Overlap Problem.
- **T. S. Motzkin, K. E. Ralston, and J. L. Selfridge (1956)**, **L. Moser (1959)** (`sqrt(4 - sqrt(15)) ~ 0.356393` lower bound), and **P. Swinnerton-Dyer (1959)** (unpublished step-function density equivalence reported in Haugland 1996) — early lower/upper overlap bounds and discrete-to-continuum density framework.
- **J. K. Haugland (1996, 2016)** (`arXiv:1609.08000` `15`-step upper bound `0.380926`) and **E. P. White (2022)** (`arXiv:2201.05704` lower bound `0.379005`) — continuum overlap formulation, discrete-to-continuum equivalence, and prior published bounds.
- **N. Z. Shor (1987)**, **M. Putinar (1993)**, **J. B. Lasserre (2001)**, and **K. M. Anstreicher (2009)** — semidefinite relaxations, RLT cut strengthening, and moment-SOS theory.
- **B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025)** (`AlphaEvolve`), **M. Yuksekgonul et al. (2026)** (`TTT-Discover`), **E. Bicker (2026)** (`Aster`), **H. Ye et al. (2026)** (`SimpleTES`, `arXiv:2604.19341`), **Together AI (2026)** (`EinsteinArena`), and **Atris Labs / Carlos Toledo (2026)** (`0.3808585503...`) — modern evolutionary, test-time, and verified step-construction advances on the upper bound.
- **S. Kim and M. Pilanci (2026)** (`arXiv:2606.31182`, *AI-Assisted Discovery of Convex Relaxations via Dual Agents*, lower bound `0.37912`), **L. Price (2026)** (`0.38055470`), **W. Kirschenman (`willk30`, 2026)** (open `PR #419`, open `PR #420`: `0.38059129` 200-bit Arb lower bound and Lean discrete `19/50`), **J. P. Samar (2026)** (open `PR #429`: `N = 37,632` `0.38085563543000926425` and external `N = 75,264` upper benchmark `0.3808556354299993`; open `PR #443`: `0.380629230443` `21`-leaf WLOG $c_1 \ge 0$ + RLT + metric-triangle SDP lower bound — specifically credited here for RLT and metric-triangle cuts on `1b`), **T. Tao and `teorth/optimizationproblems` contributors (2025–2026)**, and **`sagaistrue` (2026)** (unverified heuristic note `10.5281/zenodo.23603555`).
- **S. N. Bernstein (1912)**, **P. de Casteljau (1959)**, and **the Lean 4 Team (`leanprover/lean4` `v4.34.1`)** — constructive Bernstein positivity, exact dyadic polynomial subdivision, and standalone kernel replay infrastructure.
