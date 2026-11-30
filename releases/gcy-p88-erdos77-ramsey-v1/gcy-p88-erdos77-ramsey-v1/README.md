# Globally Smooth C-Infinity Bootstrap Upper Bound (<= 3.77075571912726269050) for Erdős Problem #77 via Dual Pure-Stdlib / 256-Bit Arb Certification and Lean 4.34.1 Kernel Replay

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p88-erdos77-ramsey-v1`
- **Standard:** The GCY Standard (`https://gocheckyourself.org/standard/`, Gates G1–G11)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p88-erdos77-ramsey-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `05C55`, `05D10` (Primary); `65G20`, `68V15` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p88-erdos77-ramsey-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`21` sealed entries including `MANIFEST.json`, plus `SHA256SUMS.txt` itself = `22` files across `data/`, `lean/`, and `scripts/`) and verified offline with zero disk writes by `scripts/verify_bundle.py`.

## Headline Results & Strict Five-Tier Evidence Separation

For Erdős Problem #77 ($c_{\mathrm{Ramsey}} = \limsup_{k \to \infty} R(k, k)^{1/k}$), a 5-stage non-circular bootstrap in a globally $C^\infty$ real-analytic exponential-polynomial family starting strictly from `arXiv:2407.19026v2` Theorem 1 (`F_{0.03}`, `<= 3.799202739615937197...`, commonly quoted as `3.7992027396`) certifies the smallest upper bound among the cited works `[1]–[14]` as of `2026-11-30`:

1. **Stage 1 Smooth (on GNNW v2 Theorem 1 `F_{0.03}` alone, `COMPUTED (cert)`):**
   `<= 3.781161076010358014426361974755` (`14,739` cells; drop `1.804166e-2` below `3.7992027396`).
2. **Stages 2–4 Smooth Bootstrap Chain (`COMPUTED (cert)`):**
   - Stage 2 (on Stage 1): `<= 3.772312343994618977789442031189` (`13,436` cells; drop `8.848732e-3`).
   - Stage 3 (on Stage 2): `<= 3.771177991331212303779890403193` (`14,097` cells; drop `1.134353e-3`).
   - Stage 4 (on Stage 3): `<= 3.770806884287599424219898818225` (`13,699` cells; drop `3.711070e-4`).
3. **Stage 5 Converged Lead Bound (`COMPUTED (cert)` + `PAPER PROOF` + `CITED` [7]):**
   $$\limsup_{k \to \infty} R(k, k)^{1/k} \le \mathbf{3.770755719127262690495232969344} \qquad \bigl(\text{20d ceiling } 3.77075571912726269050;\; \text{COMPUTED (cert)} + \text{PAPER PROOF} + \text{CITED [7]}\bigr)$$
   (`13,188` cells; Stage $4 \to 5$ drop `5.116516e-5 < 1e-4`), improving by **`-0.028447`** on GNNW v2 Theorem 1 (`3.7992027396`) and **`-0.021238`** on Grinsztajn (`3.7919937`). Both pure Python 3 stdlib `160`-bit outward-rounded `QBall` and `256`-bit `flint.arb` agree within `<= 9.5e-31` across all five stages.
4. **Standalone Zero-Mathlib Lean `4.34.1` Core (`PROVED (theorem)`, `trustLevel = 0`, `0 Classical.choice`):**
   `lean/Erdos77RamseyCertified.lean` (`138` constants, `12/12` target theorems, `53/53` transitive helper SHA-256 pins, `leanchecker rc = 0`, `12/12` planted false Lean claims individually refuted under `-DwarningAsError=true`), including exact-integer kernel verification of Stage 5's scaled series evaluation `stage5_expF1_ub12 <= 3770755719128` (`3.770755719128` at $10^{-12}$ scale; its interpretation as real $\exp(F_5(1))$ rests on `PAPER PROOF` / `COMPUTED (cert)`).
5. **Respectful Literature Audit (`CITED` + `COMPUTED (cert)`; `theorem8` witness arithmetic `PROVED (theorem)`):**
   Structured exact refutations of the published proof certificates for `3.6960839126` (`arXiv:2603.15617v2` Appendix A.3 — one-sided orientation check accepting `(0.25, 0.9988)` outside `R(F_{0.03})` and below the random-coloring bound) and Grinsztajn `3.7919937` (relying on `arXiv:2407.19026v1` Lemma 14 across `x < 1/2` and `x -> 1`, which was replaced by Lemma 15 in `arXiv:2407.19026v2`; membership/non-membership in `R` rests on `CITED` random-coloring bounds and `PAPER PROOF` §2.2, while `theorem8` proves the concrete witness arithmetic). Refuting a published proof certificate does not refute whether tighter bounds exist (`OPEN`).
6. **Evidence Separation & What Stays Strictly `OPEN`:**
   - **`PROVED (theorem)`:** `12` Lean `4.34.1` theorems replayed at `trustLevel = 0` (`4` with empty `[]` axiom list, `8` with `[propext, Quot.sound]`, `0 Classical.choice`).
   - **`COMPUTED (cert)`:** Full 5-stage `QBall`/`Arb` interval sweeps across `(0, 1]`, literature counterexample sweeps, cross-document parity, and `17/17` isolated planted Python negative controls rejected.
   - **`PAPER PROOF (UNREFEREED)`:** Written analytic derivations in `MANUSCRIPT.md` Sections 2–3 connecting GNNW v2 Theorem 14 to the split remainder tail bounds, two-sided `Y_{F_reg}` tail containment, `(0, 1]` concavity closure, and cell monotonicity.
   - **`CITED`:** External foundations `[1]–[14]`, including Erdős [2], [3], CGMS [5], GNNW v1/v2 [6], [7], HorizonMath [8], and Grinsztajn [9].
   - **Strictly `OPEN`:** Exact determination of $c_{\mathrm{Ramsey}}$, improving lower bounds above $\sqrt{2}$, unrolling all `69,159` cell evaluations inside Lean, and independent third-party specialist peer review remain strictly **`OPEN`**.

## Bundle Contents (22 Files, 3 Directories)

- `MANUSCRIPT.md`: Specialist paper (`Sections 1–6`) with claim taxonomy, `12`-target Formal-to-Informal Bridge, non-goals, analytic tail/concavity proofs, factual literature audit, and `14` verified references.
- `EXPLAINER_EVERYONE.md` & `EXPLAINER_KIDS.md`: Plain-English guides preserving all scope and `OPEN` boundaries.
- `PROVENANCE.md`: Pre-registered workspace predictions log (`external_timestamp_authority: false`), certificate lineage, and Shoulders of Giants attribution (`[1]–[14]`).
- `LICENSE-CC-BY-4.0.txt`, `CITATION.cff`, `MANIFEST.json`, `SHA256SUMS.txt`: CC-BY-4.0 license, software citation metadata, and 1-to-1 cryptographic digests.
- `data/`: `smooth_stage1_cert.json`..`smooth_stage5_cert.json`, `literature_counterexamples.json`, and `study_predictions_archive.json`.
- `lean/`: `Erdos77RamseyCertified.lean`, `Erdos77RamseyCertified_planted_fail.lean` (`12` controls), `CheckReplay.lean`, `b3_expr_pins.json`, and `lean-toolchain`.
- `scripts/verify_bundle.py`: Zero-`assert`, zero-write pure Python 3 stdlib + optional `--with-arb` + Lean `4.34.1` `B3+/B4+` offline verifier (`--exact-stdlib`, `--with-arb`, `--skip-lean`, `--only-lean`, fail-closed `--lean`).

## Offline Verification Commands

Run from inside the unpacked `gcy-p88-erdos77-ramsey-v1/` directory (`0` bytes written inside unpacked directory):

```bash
# Pure Python 3 stdlib verification (Stages 0-3; zero third-party packages; skipping Lean):
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-3 (pure Python 3 stdlib) + Stage 4 (Lean 4.34.1 B3+/B4+):
python -B -O -I scripts/verify_bundle.py

# Dual-precision cross-check: Stages 0-3 + 256-bit flint.arb verification (requires python-flint):
python -B -O -I scripts/verify_bundle.py --with-arb --skip-lean

# Lean 4.34.1 B3+/B4+ verification only (strictly fail-closed on --lean and LEAN_BIN):
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
