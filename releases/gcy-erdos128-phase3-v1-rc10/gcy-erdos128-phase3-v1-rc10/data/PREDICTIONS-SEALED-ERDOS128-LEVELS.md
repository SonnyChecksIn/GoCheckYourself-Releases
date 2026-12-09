# Sealed predictions: Erdős #128 certificate-hierarchy ceilings (owner)

- **Sealed:** 2026-12-07T19:16Z by Claude (lead), recording Sonny's predictions as relayed in chat at 19:14Z. Private.
- **Status:** PREDICTION. Not established. Do not revise after any test result is seen. Corrections go in a new file that cites this one's SHA-256.

## Predictions (owner, verbatim numbers)
| ID | Quantity | Predicted value |
|---|---|---|
| E128-L8 | Level-8 ceiling | **0.025291** |
| E128-L9 | Level-9 ceiling | **0.024500** |

Reference points (not predictions):
- Razborov 2022: 27/1024 ≈ 0.026367.
- Current kernel-checked result: 0.0253.
- Conjecture: 1/50 = 0.02.

## Operational definitions (lead, fixed now, before any test)
- **Level-k host family:** the Phase 3 certificate architecture (the floor-half sparse-half reduction to labelled triangle-free host graphs, with a per-host certificate inequality), using hosts on k vertices.
  - Level 8 is the existing 410-host census.
  - Level 9 is the analogous complete census of 9-vertex admissible hosts.
- **Level-k ceiling C*_k:** the infimum of constants C for which some certificate in the level-k family makes every host inequality hold (the family optimum, with coefficients re-optimized).
  - It is determined by an exact or rigorously rounded optimum with a matching dual. The headline is not required to be kernel-checked for the ceiling to be determined.
- **E128-L8 HIT:** |C*_8 − 0.025291| ≤ 0.000010, certified by a primal certificate at C*_8 + 0.000010 and a dual infeasibility witness at C*_8 − 0.000010.
  - MISS otherwise.
- **E128-L9 HIT:** |C*_9 − 0.0245| ≤ 0.0001, with the same certification.
  - MISS otherwise.
- **Secondary (lead, recorded for completeness):** the fixed-coefficient margin analysis (Q3-R05..R07) on the existing cert0253 is a separate quantity. It is NOT C*_8 and does not settle E128-L8.
- **Not claimed:** nothing here says the conjecture is provable at any finite level.

## Why this is preregistered
The referee (R2, Q3-B) asks whether the hierarchy converges and what limits it. Sealing these numbers first means a hit or a miss is informative either way.
