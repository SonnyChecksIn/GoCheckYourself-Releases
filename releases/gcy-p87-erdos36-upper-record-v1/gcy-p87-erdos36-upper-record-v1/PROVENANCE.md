# Provenance Ledger and Attribution (Shoulders of Giants)

- **Deposit ID:** `gcy-p87-erdos36-upper-record-v1` (The GCY Standard, `gcy-standard/2026`, Gates G1–G11)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **Archival Study Predictions Log (`data/study_predictions_archive.json`):**
  - `external_timestamp_authority: false` (predictions `P1`–`P4` were logged locally at `2026-11-30T00:11:37Z` UTC prior to optimization execution; no third-party external timestamp authority was used; archived sanitized alongside verified outcomes and empirical off-grid / cold-start `H0` diagnostics).

---

## 1. Archive Data Lineage, Sanitization & Verification Boundary

1. **Three Shipped Certified Upper Witnesses (`data/`):**
   - `data/cert_upper_step_75264_D1e22.json`: Schema `e36_step_exact_ntt_v1`, `N = 75,264`, `D = 10^22`, `exact_mass_int = 376320000000000000000000000`, `max_corr_int = 1433235927232178032138721377050637550341921569782`, `argmax_k = -17800`, exact reduced rational `716617963616089016069360688525318775170960784891 / 1881600000000000000000000000000000000000000000000` (`30d ceil: 0.380855635425217376737542882933`, `30d floor: ...932`), `subcell_d_l2_norm = 3.856735e-05`.
   - `data/cert_upper_step_37632_D1e22.json`: Schema `e36_step_exact_ntt_v1`, `N = 37,632`, `D = 10^22`, `exact_mass_int = 188160000000000000000000000`, `max_corr_int = 716617963620048063965821611719333338312280483188`, `argmax_k = 11642`, exact reduced rational `179154490905012015991455402929833334578070120797 / 470400000000000000000000000000000000000000000000` (`30d ceil: 0.380855635427321462566869479018`, `30d floor: ...017`), `subcell_d_l2_norm = 1.400528e-04`.
   - `data/cert_upper_dg1_18816_D1e20.json`: Schema `e36_dg1_exact_bernstein_ntt_v1`, `N = 18,816`, `D = 10^20`, `exact_lr_sum_int = 1881600000000000000000000`, `certified_U_int = 429970778173704105827293634997182363512661059`, `cubic_common_den = 1128960000000000000000000000000000000000000000`, `30d ceil: 0.380855635428805365847588608097`, `30d floor: ...096`, `bernstein_stats = {intervals_total: 37632, intervals_split: 1288, total_nodes: 49364, max_depth: 36 (equals verifier cap 36), pad_over_est: 4398046511104}`, `slope_l2_norm = 4.471295e-04`, discontinuous piecewise-linear profile (`32 / 18,815` continuous interior cell boundaries).
   - **Metadata Sanitization:** The `"source_dd_file"` provenance string in each shipped certificate was stripped to basename only (`dd_final_step_75264.txt`, `dd_final_step_37632.txt`, `dd_final_dg1_18816.txt`) so zero local machine paths exist anywhere in the release archive, leaving all mathematical witness arrays (`values`, `L_int`, `R_int`), denominators, prime lists, and rational bounds untouched.
   - **Full Offline Replay:** `scripts/verify_bundle.py` (pure Python 3 standard library only, `0` AST `assert`s, `zero_write = True`) recomputes ALL 6-prime deterministic NTT + CRT convolutions, direct top-peak big-integer checks, box and mass constraints, `DG-1` cubic continuity and de Casteljau Bernstein bisection across all `37,632` intervals, cross-document headline parity, cross-file dominance ordering, and `17/17` isolated planted Python negative controls from scratch.

2. **Standalone Zero-Mathlib Lean `4.34.1` Formal Core (`lean/`):**
   - `lean/Erdos36UpperRecordCertified.lean`: `126` constants, `11/11` targets (`10` `[propext, Quot.sound]`, `1` `[]` on `theorem9_concrete_upper_record_chain`), `27/27` pinned transitive local helpers (`38` total SHA-256 kernel pins recorded in `lean/b3_expr_pins.json` and embedded verbatim in `scripts/verify_bundle.py`).
   - `lean/CheckReplay.lean`: Independent zero-Mathlib kernel replay via `Lean.Kernel.Environment.replay` at `trustLevel = 0` with `classicalChoice = 0`, `-DwarningAsError=true`, `--verify-pins`, and `--emit-pins`.
   - `lean/Erdos36UpperRecordCertified_planted_fail.lean`: `12` isolated false mathematical statements (`PLANTED_CONTROL_1..12`) refuted individually by Lean `4.34.1`.

---

## 2. Companion Deposit Lineage (`Go Check Yourself`)

- **`gcy-p41-erdos36-v2`** (`Version DOI: 10.5281/zenodo.24592093`, `Concept DOI: 10.5281/zenodo.24565494`, superseding `v1` `10.5281/zenodo.24565495`, 2026) — 17-leaf 1D Bessel random-offset SDP certifying `0.380623402716 <= c* <= 0.380871622293` [17].
- **`gcy-p84-erdos36-lower-and-sdp-walls-v1`** (`Version DOI: 10.5281/zenodo.24658044`, `Concept DOI: 10.5281/zenodo.24658043`, 2026) — tightened `n = 240` MET continuum floor `c* >= 0.38063177492070689062`, three SDP obstruction theorems (91-atom even ceiling `< 0.3806434808813632`, `n = 20` odd-partition transition, Fourier D4 frequency-escape), and prior `DG-1(18,816)` / `Step(75,264)` upper witnesses (`0.38085563543000688707`) [18].

---

## 3. Attribution (Shoulders of Giants)

1-to-1 aligned with the References (`[1]`–`[21]`) in `MANUSCRIPT.md` Section 5 and verified programmatically in `scripts/verify_bundle.py`:

- **[1] P. Erdős (1955):** Formulation of the Minimum Overlap Problem (`#36`, with P. Scherk).
- **[2] T. S. Motzkin, K. E. Ralston, and J. L. Selfridge (1956)**, **[3] S. Świerczkowski (1958)**, and **[4] L. Moser (1959):** Early discrete upper (`5/12`, `0.4`) and lower bounds.
- **[5] P. Swinnerton-Dyer (1959)**, **[6] J. K. Haugland (1996)**, and **[7] J. K. Haugland (2016):** Step-function density equivalence `c* = C_1b` and `0.380926` `15`-step upper bound.
- **[8] E. P. White (2022):** Continuum lower bound `0.379005` (`arXiv:2201.05704`).
- **[9] B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025):** `AlphaEvolve` step-function upper bound (`arXiv:2511.02864`).
- **[10] M. Yuksekgonul et al. (2026)**, **[11] H. Ye et al. (2026)**, and **[12] Together AI & EinsteinArena (2026):** `TTT-Discover` (`0.380876`), `SimpleTES` (`0.380868`), and `CodexProLong` (`0.3808585749`).
- **[13] Atris Labs and C. Toledo (2026):** `114,688`-step upper construction (`0.38085855031642856010...`) and clean-room exact rational replay (`cert-machine`).
- **[14] S. Kim and M. Pilanci (2026), L. Price (2026), and W. Kirschenman (2026):** Prior lower bounds (`0.37912`, `0.38055470`, `0.38059129`) and `PR #419` (`N = 18,816`, `0.38085563543005381796`).
- **[15] J. P. Samar and W. Kirschenman (2026):** `PR #429` (`0.38085563543000926425` at `N = 37,632` and `0.3808556354299993*` at `N = 75,264`), `PR #443`, and merged consolidation `PR #467`.
- **[16] T. Tao and `teorth/optimizationproblems` contributors (2026):** Constant `1b` benchmark ledger and verification conventions.
- **[17] Sonny (2026)** & **[18] Sonny (2026):** Companion Go Check Yourself deposits `gcy-p41-erdos36-v2` and `gcy-p84-erdos36-lower-and-sdp-walls-v1`.
- **[19] S. N. Bernstein (1912)** & **[20] P. de Casteljau (1959):** Cubic Bernstein polynomial nonnegativity and exact dyadic subdivision.
- **[21] L. de Moura, S. Ullrich, and the Lean 4 Team (2026):** Lean `4.34.1` theorem prover.
