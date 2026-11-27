# Certified Continuum Bounds and Minimizer Localization for Erdős Problem `#36` (Minimum Overlap): `0.380623402716 <= c* <= 0.380871622293` via a 17-Leaf 1D Bessel Random-Offset SDP

- **Author:** Sonny
- **Date (UTC):** 2026-11-27
- **Deposit Version:** 2.0.0 (superseding Version 1.0.0 DOI `10.5281/zenodo.24565495`, Concept DOI `10.5281/zenodo.24565494`)
- **License:** CC-BY-4.0

## Certified Results (Strict Outward Rounding)

Every displayed lower bound (and every diagnostic lower margin/pivot) is strictly floored downward; every upper bound and bracket width is strictly rounded upward:

- **Global Continuum Lower Bound (`PROVED` — paper reduction + 256-bit Arb / exact-integer certification + Lean-checked integer/rational algebraic core):**
  `c* >= 0.380623402716` (strict 16-dec floor `0.3806234027168730`; `17` compact 1D leaves covering `h in [0, 1]`, `112.96 KiB`, `24.3x` fewer leaves and `~4,840x` smaller than Version 1.0.0's `534 MiB` 413-leaf archive). The equivalence between Erdős's discrete limit `lim M(n)/n` and the continuum infimum `c*` is `CITED` from Swinnerton-Dyer's theorem as published in Haugland (1996) together with `L^1` density (Haugland 2016, White 2022). Complement-reflection symmetry is never assumed on `f` in the proof or verifier: Leaf 0's full unrestricted `223 x 223` dual matrix is certified strictly positive definite.
- **Self-Contained Upper Witnesses (`PROVED` — exact integer + 256-bit Arb / exact `isqrt`):**
  - `data/upper_pwl_dg1_n600.json` (`600`-piece degree-1 piecewise-linear cubic): `c* <= 0.380871622293` (strict 16-dec ceiling `0.3808716222921195`; stored outward IEEE-754 `ub_arb_hi = 0.38087162229211946` actively verified).
  - `data/upper_step_n1200.json` (`1200`-step piecewise-constant Kronecker): `c* <= 142826858367008447 / 375000000000000000 <= 0.380871622313` (strict 16-dec ceiling `0.3808716223120226`).
- **Self-Contained Two-Sided Bracket (`PROVED`):**
  `0.380623402716 <= c* <= 0.380871622293` (width `<= 0.000248219576 < 0.000249`).
- **Self-Contained Minimizer Localization Corollary (`PROVED`):**
  Leaves `3..16` (`[0.006, 1.000]`) certify `Omega(f) >= 0.380884317851` (strict 16-dec floor `0.3808843178519172`) for every admissible `f` with `|h(f)| >= 0.006`. Combined with any valid upper bound strictly below `0.3808843178519172` — such as our self-contained bundled witnesses `PWL600` (`<= 0.380871622293`, margin `>= 0.000012695559`) or `Step1200` (`<= 0.380871622313`) — every admissible `f` with `Omega(f) <= 0.3808843178519172` (in particular every global minimizer, if one exists, and eventually every minimizing sequence) satisfies `|h(f)| < 0.006`.
- **Exact Value of `c*`:** `OPEN`.

## One-Command Offline Verification

The verifier uses zero `assert` statements (`python -O -I` safe), writes zero files into the unzipped directory by default, and prints exact per-stage wall-clock timings. It offers BOTH a **zero-dependency pure-Python 3 stdlib exact-integer backend** (`--exact-stdlib`, requiring zero `pip install` packages) AND the default **256-bit `python-flint` Arb + `numpy`** backend, plus pinned **Lean 4.34.1** kernel replay:

```bash
# 1. Zero-dependency pure Python 3 stdlib exact-integer check (no python-flint, no numpy, no Lean; ~3-4 s):
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# 2. Python + 256-bit Arb dual PSD (Gershgorin + zero-shift Cholesky) + 18 controls (~10 s):
python -O -I scripts/verify_bundle.py --skip-lean

# 3. Full check (SHA-256 + 256-bit Arb dual PSD + PWL600/Step1200 + parity + 18 controls + Lean 4.34.1; ~20-35 s):
python -O -I scripts/verify_bundle.py

# Optional: write structured JSON summary to an external path (keeps bundle folder untouched):
python -O -I scripts/verify_bundle.py --report /path/to/report.json
```

**Root Integrity Anchor:** The published archive's cryptographic SHA-256 checksum (recorded in Zenodo metadata and `SHA256SUMS-RELEASE.txt`) is the root integrity anchor against archive replacement. Inside the archive, `SHA256SUMS.txt` and Stage 3 parity checks guard against accidental bundle drift, single-file corruption, and outward-rounding discrepancies.

## Bundle Contents

- `MANUSCRIPT.md` — complete self-contained mathematical derivation, continuum-to-discrete bridge, 17-leaf strict-floor ledger, upper witnesses, sourced benchmark table, and Formal-to-Informal Bridge & Non-Goals table.
- `README.md` — bundle overview, integrity anchor, and offline verification commands.
- `LICENSE-CC-BY-4.0.txt` — CC-BY-4.0 license text.
- `data/cert_global_1d_bessel_v2.json` — compact `17`-leaf exact-`u` 1D Bessel random-offset SDP dual certificate (`115,675` bytes).
- `data/upper_pwl_dg1_n600.json` — exact integer `600`-piece piecewise-linear upper witness (`8,934` bytes, outward `ub_arb_hi = 0.38087162229211946`).
- `data/upper_step_n1200.json` — exact integer `1200`-step piecewise-constant upper witness (`8,795` bytes).
- `lean/CheckReplay.lean` — standalone zero-Mathlib Lean 4.34.1 `trustLevel = 0` kernel replayer emitting canonical `(levelParams, Expr)` target types (`DECL_TYPE`) and all local helper definitions (`LOCAL_DECL`) for cryptographic pinning.
- `lean/Erdos36V2Certified.lean` — `11` kernel-replayed targets (`180` constants, `9` quantified discrete `Int` algebraic/symmetry/concavity/tiling theorems + `2` zero-axiom concrete cover & frozen outward rational bracket certificates, `0 Classical.choice`, all `11/11` target types and `41/41` local helper definitions SHA-256 pinned).
- `lean/Erdos36V2Certified_planted_fail.lean` — `4` planted Lean negative controls (all referencing module definitions and refuted by `decide`).
- `scripts/verify_bundle.py` — standalone zero-`assert` offline verifier (`--exact-stdlib` pure Python + 256-bit Arb backends, tightened Stage 3 parity, fail-closed `--lean`/`LEAN_BIN`, `18/18` built-in planted controls rejected).
- `SHA256SUMS.txt` — cryptographic SHA-256 manifest over all `10` sealed payload files.
