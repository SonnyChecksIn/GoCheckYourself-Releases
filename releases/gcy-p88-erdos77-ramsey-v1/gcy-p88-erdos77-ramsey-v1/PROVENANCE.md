# Provenance Ledger and Attribution (Shoulders of Giants)

- **Deposit ID:** `gcy-p88-erdos77-ramsey-v1` (The GCY Standard, `gcy-standard/2026`, Gates G1–G11)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **Archival Pre-Registered Study Log (`data/study_predictions_archive.json`):**
  - `external_timestamp_authority: false` (predictions `P1`–`P5` were logged locally at `2026-11-30T12:59:25Z` UTC with `PREDICTIONS_SHA256 = 78e823a9e8aab72d67e3dbacee8021f13aa4caa6ef3fd29da776c5a2c525616d` prior to optimization; no third-party external timestamp authority was used; archived sanitized alongside verified outcomes).

---

## 1. Archive Data Lineage, Sanitization & Audit Closures

1. **Five Smooth Certified Stages (`data/smooth_stage1_cert.json` .. `data/smooth_stage5_cert.json`):**
   - Schema `e77_smooth_cert_v1`, basis `lambda_ln_inv_lambda_poly_exp` (`d = 5`, `alphas = [1, 2, 4, 8, 16, 32, 64]`, exact 10-decimal rational `p`, `c_exp`, `c_M`, `gamma_Y`, `l0 = 0.0001`).
   - **Stage 1** (on GNNW v2 Theorem 1 `F_{0.03}` [7] `3.7992027396`): `14,739` cells, `<= 3.781161076010358014426361974755`.
   - **Stage 2** (on Stage 1): `13,436` cells, `<= 3.772312343994618977789442031189`.
   - **Stage 3** (on Stage 2): `14,097` cells, `<= 3.771177991331212303779890403193`.
   - **Stage 4** (on Stage 3): `13,699` cells, `<= 3.770806884287599424219898818225`.
   - **Stage 5** (on Stage 4, converged; Stage $4 \to 5$ gain `5.116516e-5 < 1e-4`): `13,188` cells, **`<= 3.770755719127262690495232969344`** (`20d` ceiling `3.77075571912726269050`; Lean `4.34.1` `theorem9` proves exact-integer `stage5_expF1_ub12 <= 3770755719128`, i.e., `3.770755719128` at $10^{-12}$ scale, linked to real $\exp(F_5(1))$ via `PAPER PROOF` / `COMPUTED (cert)`).
2. **Structured Literature Witnesses (`data/literature_counterexamples.json`):**
   - Exact coefficients and counterexample witnesses for HorizonMath `3.6960839126` (`arXiv:2603.15617v2` Appendix A.3 [8]) and Grinsztajn `3.791993699438612` (`maaxgrin/ramsey-3792-bound` [9]), plus compact legacy negative fixtures (`spoof_tail`, `nonconcave_poly12`).
   - All data files are normalized LF-only UTF-8 with zero local machine paths or third-party contact details.
3. **Hardening & Audit Closures Over Preliminary Track Prototypes:**
   - Explicit `1 - \lambda_0 E_1 > 0`, `1 - c_M\lambda_0 > 0`, and `1 - \lambda_0(E_2+c_2)/2 > 0` tail denominator guards;
   - Exact analytic `(0, 10^{-4}]` concavity proof closing any `0+` interval gap;
   - Strict `0 < x, y < 1` domain check in `verify_pair_in_region_qb`;
   - Exact `max(0, slope * mu0)` fix in `tail_A_reg_ub` for smooth regions with `g''(0) < 0`;
   - IEEE float64 underflow elimination (`sqrt(lo) * sqrt(hi)`) inside heuristic witness bracket search;
   - Dual verification (`160`-bit pure Python 3 stdlib `QBall` + `256`-bit `flint.arb`), avoiding dependence on Python `decimal` transcendental rounding.
4. **Standalone Zero-Mathlib Lean `4.34.1` Formal Core (`lean/`):**
   - `lean/Erdos77RamseyCertified.lean`: `138` constants, `12/12` target theorems (`4` with `[]` empty axiom list, `8` with `[propext, Quot.sound]`, `0 Classical.choice`), `53/53` transitive helper definitions pinned in `lean/b3_expr_pins.json` and embedded verbatim in `scripts/verify_bundle.py`.
   - Note on internal verification fixes applied during bundle preparation: `theorem7` integer ceiling rounding `(r_gpp_ub_num + 9999) / 10000` and `theorem8` exact `-10^10 * ln(0.9988)` scaling (`12 * 1000000 + 7209`, mirrored in `CONTROL_8` of `_planted_fail.lean`).
   - `lean/CheckReplay.lean`: `Kernel.Environment.replay` at `trustLevel = 0`, `-DwarningAsError=true`, `--emit-pins`, `--verify-pins`.
   - `lean/Erdos77RamseyCertified_planted_fail.lean`: `12` isolated false theorems individually rejected by Lean `4.34.1`.

---

## 2. Attribution (Shoulders of Giants)

1-to-1 aligned with the References (`[1]`–`[14]`) in `MANUSCRIPT.md` Section 6 and verified programmatically in `scripts/verify_bundle.py`:

- **[1] F. P. Ramsey (1930):** Existence theorem for monochromatic subgraphs (`Proc. London Math. Soc.` 30).
- **[2] P. Erdős and G. Szekeres (1935):** Binomial recurrence and $4^k$ diagonal Ramsey upper bound (`Compos. Math.` 2).
- **[3] P. Erdős (1947):** Probabilistic $\sqrt{2}^k$ lower bound (`Bull. Amer. Math. Soc.` 53).
- **[4] A. Thomason (1988), D. Conlon (2009), and A. Sah (2023):** Sub-exponential improvements on diagonal Ramsey numbers via quasirandomness.
- **[5] M. Campos, S. Griffiths, R. Morris, and J. Sahasrabudhe (2026):** Exponential improvement below $4^k$ (`Ann. of Math.` 203, `arXiv:2303.09521`).
- **[6] P. Gupta, N. Ndiaye, S. Norin, and L. Wei (2024):** Off-diagonal rate optimization framework (`arXiv:2407.19026v1`).
- **[7] P. Gupta, N. Ndiaye, S. Norin, and L. Wei (2026) and N. Ndiaye (2025):** Updated framework (`arXiv:2407.19026v2`, Theorem 1 `F_{0.03}`, Observation 10, Theorem 14, Lemma 15 replacing v1 Lemma 14) and Ph.D. thesis.
- **[8] E. Y. Wang et al. (2026):** HorizonMath benchmark and Appendix A.3 diagonal Ramsey construction (`arXiv:2603.15617v2`).
- **[9] M. Grinsztajn (2026):** Degree-14 polynomial optimization note and certificate (`maaxgrin/ramsey-3792-bound`).
- **[10] P. Balister, B. Bollobás, M. Campos, S. Griffiths, E. Hurley, R. Morris, J. Sahasrabudhe, and M. Tiba (2026):** Shorter proof and multicolor extension (`J. Amer. Math. Soc.` 39, `arXiv:2403.02803`).
- **[11] T. F. Bloom and Erdős Problems contributors (2026):** Erdős Problem `#77` problem catalog (`erdosproblems.com/77`).
- **[12] L. de Moura, S. Ullrich, and the Lean 4 Team (2026):** Lean `4.34.1` theorem prover.
- **[13] F. Johansson and the FLINT / Arb Team (2026):** Rigorous arbitrary-precision ball arithmetic (`python-flint`, `flint.arb`).
- **[14] Sonny (2026):** The GCY Standard (`gcy-standard/2026`, Gates G1–G11) and this companion verification deposit `gcy-p88-erdos77-ramsey-v1`.
