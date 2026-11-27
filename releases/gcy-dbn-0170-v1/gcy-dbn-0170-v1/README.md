# `gcy-dbn-0170-v1` — Conditional Upper-Bound Certificates for the de Bruijn–Newman Constant ($\Lambda \le 17/100$, $343/2000$, $43/250$)

**Author:** Sonny  
**Standard:** `GCY-1` Release Standard (`Version 1.0.0`)  
**License:** `CC-BY-4.0`  
**Portal:** `https://gocheckyourself.org`

---

## Summary and Evidence Boundaries

This standalone archive packages three **CONDITIONAL** computer-assisted certificate sets for upper bounds on the de Bruijn–Newman constant $\Lambda$ built along the Polymath15 (2019), Platt–Trudgian (2021), and Gomila (2026) pipeline:

- **$\Lambda \le 17/100 = 0.170$** (`T = 3279/20000`, `y0 = 11/100`, `Y = 409909/500000`, `13,808,993` rows, `9` changed steps + frozen radius) — **`CONDITIONAL`**
- **$\Lambda \le 343/2000 = 0.1715$** (`T = 1643/10000`, `y0 = 12/100`, `Y = 819391/1000000`, `11,308,993` rows, `5` changed steps + frozen radius) — **`CONDITIONAL`**
- **$\Lambda \le 43/250 = 0.172$** (`T = 3271/20000`, `y0 = 13/100`, `Y = 820305/1000000`, `11,308,993` rows, `4` changed steps) — **`CONDITIONAL`**

By Rodgers and Tao (2020), $\Lambda \ge 0$, so the Riemann hypothesis ($\Lambda = 0$) remains **`OPEN`**. The sharpest peer-reviewed upper bound is $\Lambda \le 0.2$ (Polymath15 2019; Platt and Trudgian 2021). Several unrefereed 2026 preprints report smaller values (listed in `MANUSCRIPT.md` Section 1.2 and Section 7).

### What Is Verified Offline Here vs. What Remains Open

- **`PROVED (Lean 4.34.1 kernel)`** (`lean/DeBruijnNewmanCertified.lean`, `trustLevel = 0`, `64` constants, `30/30` targets, `0 Classical.choice`, `0 Quot.sound`, `0 sorry`, `0` warnings; `4/4` planted Lean negative controls refuted by `decide`): general algebraic cores (over $\mathbb{Z}$ with cleared denominators) of directed export, common-phase-credit removal, correction-cap transfer, high-height $R_2$ transfer with $\theta$-monotonicity, Möbius plus-branch iff, frozen block-charge domination, general frozen-radius rational bound for all $0 < t \le 1/2$ and $e^{1/25} < 25/24$, exact tuple/height-cover/Platt–Trudgian-margin/wall-geometry identities, all `15` frozen-radius subshards, all `42` finite directed binary64-to-decimal exports, wrong-direction control refutation, strict positivity of all `76` final gates, and exact recomposition of all plain/block/$R_2$ margins.
- **`PROVED (paper, scoped)`** (`MANUSCRIPT.md` Section 3): self-contained derivations of all changed proof steps under the explicitly named inherited premises.
- **`COMPUTED`** (`certificates/` + `scripts/verify_bundle.py`): all `42/42` immutable stage/gate/export files verified against their historical SHA-256 digests, full exact-rational verification of all `6` recipes, independent 95-digit outward-rounded interval recomputation of `CORRECTION-CAP.json` (with Machin $\pi$ and strict convexity check) and block-charge `H_4` / exact subset-product counts, exact wall geometry box-count re-derivation (`6912`, `6496`, `6272`), certificate-to-Lean exact list parity and headline values & counts parity in `MANUSCRIPT.md`, and `6/6` genuine planted Python negative controls.
- **`OPEN` / Not Shipped:** The inherited pipeline's open referee questions (`I1`–`I7`, `MANUSCRIPT.md` Section 2.4); independent fresh 64-bit FLINT/Arb regeneration of the 1–2 hour server stages (the raw `0.170` producer directory is archived off-machine and not included here); the two held `0.170` mollifier weight tables (`moll-691008.tab`, `moll-1080000.tab`, SHA-256 hashes pinned in `certificates/0p170/tuple.json`); and the Riemann hypothesis ($\Lambda = 0$).

---

## Archive Contents (`50` Files Total)

- `MANUSCRIPT.md` — Self-contained mathematical manuscript, complete changed-step derivations, audit ledger of all `19` legacy results, and `18` primary-source verified references.
- `README.md` — This overview and quick-start verification guide.
- `LICENSE-CC-BY-4.0.txt` — CC-BY-4.0 license text.
- `SHA256SUMS.txt` — Complete SHA-256 manifest covering all `49` sealed payload files (`0` extra files permitted).
- `certificates/0p170/` (`13` immutable files — held `.tab` files omitted), `certificates/0p1715/` (`13` immutable files), `certificates/0p172/` (`13` immutable files), `certificates/directed/` (`3` immutable files) — `42` sealed legacy certificate files preserved bit-for-bit.
- `lean/DeBruijnNewmanCertified.lean` — Standalone zero-Mathlib Lean 4.34.1 formalization.
- `lean/DeBruijnNewmanCertified_planted_fail.lean` — `4` paired planted negative controls (`exit != 0`).
- `lean/CheckReplay.lean` — Standalone zero-Mathlib `trustLevel = 0` kernel-replay verifier.
- `scripts/verify_bundle.py` — Zero-dependency Python 3 stdlib + pinned Lean 4.34.1 offline verifier (zero `assert` statements; safe under both `python -I` and `python -O -I`).

---

## Quick-Start Offline Verification

Unzip `gcy-dbn-0170-v1.zip` into a clean directory and run from inside `gcy-dbn-0170-v1/`:

```bash
python -I scripts/verify_bundle.py
```

Also verified under optimized mode (`python -O -I scripts/verify_bundle.py`). Expected final line: `ALL_BUNDLE_CHECKS_PASSED` (`exit code 0`, runtime $\approx 30$ seconds).

To run all `9` Python verification stages and planted Python controls without a local Lean 4.34.1 installation, pass `--skip-lean`:

```bash
python -I scripts/verify_bundle.py --skip-lean
```

Expected final line with `--skip-lean`: `PYTHON_STAGES_PASSED (Lean skipped via --skip-lean)` (`exit code 0`).
