# Plain-English Guide: Tightening the Upper Record on Erdős's Minimum Overlap Problem (`#36`)

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p87-erdos36-upper-record-v1` (The GCY Standard)
- **Companion Deposits:** `gcy-p84-erdos36-lower-and-sdp-walls-v1` (`10.5281/zenodo.24658044`, Concept `10.5281/zenodo.24658043`) and `gcy-p41-erdos36-v2` (`10.5281/zenodo.24592093`, Concept `10.5281/zenodo.24565494`)

---

## What Question Is This About?

In 1955, Paul Erdős posed the **Minimum Overlap Problem (`#36`)**: suppose you split the numbers `1, 2, ..., 2N` into two equal-sized piles `A` and `B`, and slide `B` past `A` to count how many times `a - b = k` happens for the most common shift `k`. No matter how cleverly you divide the numbers, some shift always forces a big overlap. In the smooth continuum limit, that unavoidable peak fraction approaches a single constant called **`c*` (`C_1b`)** whose exact value remains strictly **`OPEN`**.

Any concrete function `f` on `[-1, 1]` with values in `[0, 1]` and total area `1` gives a proved **upper bound** on `c*`: if we prove that sliding `1 - f` over `f` never exceeds `U` for **any** shift `t in [-2, 2]`, then `c* <= U`. Earlier community records reached `0.38085855` (Atris Labs), `0.3808556354300069` (`gcy-p84`), and `0.3808556354299993*` (J. P. Samar `PR #429` / merged `PR #467`).

---

## Why Previous High-Resolution Grids Got Stuck (`PROVED` + `COMPUTED`)

Earlier `gcy-p84` step-function runs at `N = 37,632` and `N = 75,264` stalled only `7.59e-15` above `0.3808556354299993` for two complementary reasons:

1. **Even-Shift Sub-Cell Blindness (`PROVED`):** Splitting each coarse bar into `(a - d, a + d)` cancels linear derivatives at `d = 0` for every even shift (`theorem2` in Lean `4.34.1`).
2. **`~10^4x` Conditioning Disparity (`COMPUTED` gradient disparity + `PROVED` block mass):** When odd shifts wake up, coarse mean gradients (`~1.8e-3`) drown out sub-cell variations (`~2.1e-7`) by four orders of magnitude unless sub-cell differences are updated inside mass-preserving local blocks (`theorem3` in Lean `4.34.1`).

By cycling mass-preserving block-mean-fixed updates across staggered block sizes (`B = 16, 8, 4, 2`) and polishing in 31-digit Double-Double precision (`COMPUTED` search), all three shipped witnesses (`PROVED (cert)`) strictly improve on the tightest cited prior upper bound `0.3808556354299993*` (`PR #429` / merged `PR #467`, as of `2026-11-29`):

- **Lead Witness (`Step(75,264)`, `D = 10^22`, `PROVED (cert)`):** `<= 0.380855635425217376737542882933` (smallest upper bound among the cited works `[1]–[18]` as of `2026-11-29`) — beating `PR #467` by **`+4.781923e-12`** (`630.27x` larger margin than `gcy-p84`'s `+7.587e-15` gap to target) and beating `gcy-p84` by `+4.789510e-12`.
- **Half-Grid Witness (`Step(37,632)`, `D = 10^22`, `PROVED (cert)`):** `<= 0.380855635427321462566869479018` — beats `PR #467` (`N = 75,264`) using **half** as many cells (`+2.677837e-12`).
- **Quarter-Grid Witness (`DG-1(18,816)`, `D = 10^20`, `PROVED (cert)`):** `<= 0.380855635428805365847588608097` — a **discontinuous** piecewise-linear tilted-bar profile (`32 / 18,815` continuous joins) certified across **all continuous shifts** via exact integer cubic Bernstein subdivision (`1,288 / 37,632` dyadic splits, `max_depth = 36` matching the verifier depth cap), beating `PR #467` on **one-quarter** of the grid (`+1.193934e-12`).

---

## Honest Scope & What Stays `OPEN`

- **`PROVED` vs `PAPER PROOF` vs `COMPUTED`:** All three upper bounds are checked in pure Python 3 stdlib **without a single floating-point number** (6-prime Number-Theoretic Transform + CRT + big-integer spot checks + exact integer cubic Bernstein, alongside `17` isolated planted Python negative controls rejected). A standalone Lean `4.34.1` core (`126` constants, `11` theorems, `trustLevel = 0`, `0 Classical.choice`, `12` planted false claims rejected) certifies the discrete algebra, endpoint reductions, Bernstein soundness, and exact rational record comparisons (`axioms = []`). Continuous integral formulas live as unrefereed written proofs in `MANUSCRIPT.md`.
- **Tightened Sandwich & `OPEN` Status:** Paired with `gcy-p84`'s certified continuum floor `0.38063177492070689062`, the constant `c*` is bracketed in `[0.38063177492070689062, 0.380855635425217376737542882933]` (`width = 0.00022386050451048612`). Finding the exact value of `c*` remains strictly **`OPEN`**.

## Check Everything Offline Yourself

From inside the unpacked `gcy-p87-erdos36-upper-record-v1/` directory (`0` bytes modified on disk):

```bash
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
python -B -O -I scripts/verify_bundle.py
```
