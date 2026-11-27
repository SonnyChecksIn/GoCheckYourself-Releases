# Certified Strong-Coupling Block-Contraction Bounds, with Conditional Correlation-Decay and Langevin Spectral-Gap Consequences, for Four-Dimensional Lattice Yang–Mills Theory: $SU(3)$ to $\beta_W = 0.6800$, $SU(2)$ to $\beta_W = 0.5073$, and Closed-2-Surface Fernández–Procacci Expansions

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p66-ym-su3-06800-strong-end-v1` (Version `1.0.0`, `2026-11-26`, `GCY-1` Standard)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

## Evidence Boundary Summary

- **`PROVED` (Lean 4.34.1 kernel, `trustLevel = 0`, `0 Classical.choice`, `0 Quot.sound`, `7` all-quantified algebraic theorems):** Cauchy cubic root radius monotonicity (`su3_cauchy_cubic_root_bound_general`), $2 \times 2$ root-block quadratic-form spectral-radius bound (`su3_root_block_quadratic_form_bound`), exact $SU(3)$ 2-step Schwinger–Dyson elimination (`su3_2step_sd_exact_elimination`), Two-Scale Variance algebraic discriminant identity & positivity (`two_scale_variance_discriminant_identity`, algebraic identity only), centered two-star oscillation improvement (`su2_centered_oscillation_strictly_tighter`, `axioms = []`), all-quantified bare multi-link Dobrushin–Shlosman incidence ceiling below $1/2$ for $d \ge 9$ (`su2_bare_ds_incidence_ceiling_lt_half`), and the Fernández–Procacci vs. Kotecký–Preiss cubic Taylor gap (`attack2_fp_gt_kp_cubic_taylor_gap`).
- **`COMPUTED` (256-bit FLINT Arb / exact `fmpq_mat` / exhaustive 4D DFS (sound bound `len(d1) <= 4*rem` only); global `(H2)`, `SC_Lip`, and Langevin spectral-gap consequences conditional on the §2.4 analytical bridges stated in `MANUSCRIPT.md`) + rational linear-algebra & arithmetic checked in Lean 4.34.1 (`axioms = []`, `5` certificates):**
  - 4D $SU(3)$ up to **`\beta_W = 0.6800`** (`> 3.626x` Shen–Zhu–Zhu [13]): `S-P_{50}` pure `(H2)` $\Gamma_0 \le 0.980858$, `SC_Lip(1/1000, 1/1000, \log 4)` $G_\eta \le 0.986749$, global $L^2_{\mathrm{GI}}$ Langevin gap $\ge 3.937 \times 10^{-5}$, **full unrestricted $L^2(\mathrm{SU}(3)^E, \mu_W)$ Langevin gap $\ge 4.947 \times 10^{-6}$** (`1,482` `TM4` boxes, exact full-block norm $8 c_S + 24 c_D = 9290896/10^7 = 0.9290896 < 1$ and envelope $8 c_S + 26 c_D = 9566932/10^7 < 1$ checked in Lean 4.34.1); plus exact $6 \times 6$ `S-P_1 @ 0.6360` ($\Gamma_0 = 402404385657 / 405337068868 \le 0.992765$, unrestricted Langevin gap $\ge 5.358 \times 10^{-5}$, rational inverse checked in Lean 4.34.1).
  - 4D $SU(2)$ up to **`\beta_W = 0.5073`** pure `(H2)` / **`0.5068`** `SC_Lip` on `SE-P_{100}` (`> 6.087x` Shen–Zhu–Zhu [13]; $L^2_{\mathrm{GI}}$ Langevin gap $\ge 1.451 \times 10^{-5}$, $S_E$-GI $\ge 1.162 \times 10^{-6}$, unrestricted pure-HS $> 0$), plus Lean-checked exact rational `V_{1,3} @ 0.4682` and `V_2 @ 0.4706` (full unrestricted $L^2$ Langevin gaps $\ge 8.190 \times 10^{-6}$ and $\ge 1.587 \times 10^{-6}$).
  - 4D closed-2-surface cluster expansion (`c(13) = 0`, `c(14) = 1316` = `1092 d2 + 224 d3 (2,4,8)`, exhaustive 4D DFS with sound bound `len(d1) <= 4*rem` only), strict **`FP > KP`** across `U(1) 0.1618 > 0.1616`, `SU(2) 0.2343 > 0.2337`, `SU(3) 0.4570 > 0.4566`, and `SU(4) 0.6905 > 0.6888`, periodic $L = 6$ axial-gauge neighbor audit (`14 / 16 / 18`), and non-discriminating strong-coupling $U(1)$ consistency check (`9` bounds $\le 0.3798 < 0.45 \ll 1.01$).
- **`PROVED` (analytic derivations in `MANUSCRIPT.md` §§2.2–2.3, 3.1–3.2, 4.1–4.2):** Direct-variance bound using the exact bound $H_D \le \gamma_W^2 V_{18}$, maximal-torus conjugation block-diagonalization, 16-corner convexity, Barta–Poincaré proof of $C_\sharp(b) \le 1/4$ ($b \ge 5/2$), centered $a_{\mathrm{two\text{-}stars}}$, $(L^\infty, L^2, L^2)$ degree-3 Hölder chain at $n_P = 14$, and Fernández–Procacci ($W_0 - 1$) tree-graph derivation.
- **`CONDITIONAL / STATED` (`MANUSCRIPT.md` §2.4 analytical block-to-global bridges — not proved in this deposit):** Overlapping-block Glauber–Poisson `(H2)` resolvent cancellation (eq. (7)), `SC_Lip` global lift (eq. (8)), and marginal Langevin spectral-gap transfer bounds $\rho_{B,\mathrm{GI}} \ge (1 - \Gamma_0) K_\ell / s_{\max}$ and $\rho_{B,\mathrm{unr}} \ge (1 - \Gamma_0) K_\ell (1 - \|M_{\mathrm{int}}^{\mathrm{full}}\|_1)$ (relying on prior block-Dobrushin–Shlosman / cluster-expansion and spectral-gap transfer frameworks alongside `CITED` [5–7, 10, 18]; Lean checks only the algebraic discriminant/contraction identity and exact rational norm bounds, not the functional-analytic block-to-global transfer).
- **`CITED`:** `19` verified primary-source references in `MANUSCRIPT.md` §7.
- **`OPEN`:** Bridging the intermediate crossover region ($\beta_W > 0.6800$ for $SU(3)$, $\beta_W > 0.5073$ for $SU(2)$) and establishing a four-dimensional continuum Yang–Mills mass gap (Jaffe–Witten [17]).

## One-Command Offline Verification

Requires Python 3 (`python-flint`, `numpy`, `scipy`) and standalone zero-Mathlib Lean `4.34.1`. From inside the unpacked `gcy-p66-ym-su3-06800-strong-end-v1/` folder, run:

```bash
python -I scripts/verify_bundle.py
```

Additional flags:
- `python -O -I scripts/verify_bundle.py` — identical full verification with Python optimization enabled (`0` `assert` statements in `scripts/verify_bundle.py`).
- `python -O -I scripts/verify_bundle.py --skip-lean` — runs exact manifest, SHA-256, 256-bit Arb & `fmpq_mat` suite, exhaustive 4D DFS ($n_P \le 12$, sound bound `len(d1) <= 4*rem` only), `MANUSCRIPT.md` & Lean parity checks, and `10/10` isolated planted Python controls without invoking Lean.
- `python -I scripts/verify_bundle.py --full-dfs14` — additionally replays the full exhaustive $n_P = 14$ closed-2-surface 4D DFS (sound bound `len(d1) <= 4*rem` only; `c(13) = 0`, `c(14) = 1316`) live.
- `--lean /path/to/lean` — specifies the Lean `4.34.1` binary explicitly.

## Bundle Contents (`8` Files)

- `MANUSCRIPT.md` — Complete mathematical manuscript (`Theorems 1–3`, Evidence Boundary Table explicitly marking the §2.4 conditional bridges, outward-rounded tables, and `19` verified primary-source references).
- `README.md` — This overview and offline verification guide.
- `LICENSE-CC-BY-4.0.txt` — Creative Commons Attribution 4.0 International license text.
- `lean/YMStrongEndCertified.lean` — Standalone zero-Mathlib Lean `4.34.1` module (`18` constants, `12/12` targets at `trustLevel = 0`, `0 Classical.choice`, `0 Quot.sound`, `6/12` strictly `axioms = []`, `6/12` `axioms = [propext]`: `7` all-quantified algebraic theorems + `5` exact rational linear-algebra & arithmetic certificates).
- `lean/YMStrongEndCertified_planted_fail.lean` — Planted Lean negative control (`4/4` false claims genuinely refuted by kernel `decide`).
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` kernel replay verifier.
- `scripts/verify_bundle.py` — Hardened zero-`assert` standalone verifier (manifest + SHA-256 + 256-bit Arb/exact rational suite + Exhaustive 4D DFS + `MANUSCRIPT.md`/Lean parity + `10/10` planted Python controls + Lean `4.34.1` compile/replay/`4/4` planted Lean controls).
- `SHA256SUMS.txt` — Exact SHA-256 digests of the `7` sealed payload files above.
