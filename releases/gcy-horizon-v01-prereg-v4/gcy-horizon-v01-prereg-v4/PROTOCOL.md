# Horizon-v0.1 Pre-Registration Protocol (v4)

- **Owner:** Sonny (`gocheckyourself.org`)
- **Pre-Registration Bundle:** `gcy-horizon-v01-prereg-v4` (`0` live evaluation episodes included)
- **Pinned Stratum A Archive Source:** `SonnyChecksIn/GoCheckYourself-Releases` @ `b6e8efbf82057b813a8c8304c2b886237defc943`

## 1. Selection-Bias & Task-Pinning Commitment

Prior to running any live evaluation episode, this pre-registration freezes all `15` Stratum A tasks (`data/stratum_a_tasks.json`) directly to pinned public Zenodo/GitHub releases (`input_sha256`, `checker_cmd`, `checker_sha256`, `planted_fault_ids`), together with the deterministic `60`-slot SHA-256 Fisher–Yates 4-arm order (`data/stratum_a_schedule.json`, `seed = "horizon-v0.1-2026-12-04"`).

Every started episode—including `PASS`, `FAIL`, `TIMEOUT`, `BUDGET_HALT`, and `ABANDONED`—must be recorded under its true terminal status (`TIMEOUT`, `BUDGET_HALT`, and `ABANDONED` are all scored `verified_outcome.pass_bool = false` in binary comparisons).

## 2. Four Matched Arms (`N = 15` Pilot Pairs, `60` Runs)

| Arm ID | Configuration |
|---|---|
| `a_single_nogate` | Single seat, no automated verifier gate |
| `b_single_gate` | Single seat + pinned deterministic verifier receipt gate |
| `c_dual_gate` | Two independent seats + pinned verifier gate |
| `d_dual_gate_faults` | Two independent seats + pinned verifier gate + `51` pinned planted tamper faults |

## 3. Ground-Truth Rule

No episode receives `pass_bool = true` from model self-report. Only `independent_replay`, `external_acceptance`, or `official_evaluator` sets `verified_outcome`.

## 4. Pre-Specified Statistical Analysis Plan (Pilot Sizing Honesty)

1. **Primary Test & Primary Contrast:** Exact two-sided McNemar test comparing `b_single_gate` vs `a_single_nogate` (`alpha = 0.05`). Secondary contrasts (`c_dual_gate vs b_single_gate`, `d_dual_gate_faults vs c_dual_gate`) use Holm–Bonferroni correction across family comparisons; paired bootstrap (percentile `10,000` resamples) reports effect-size intervals.
2. **Explicit Power Scope (`N = 15`):** Exact two-sided McNemar at `N = 15` requires at least `6` vs `0` discordant pairs (`p = 0.0313`) to reach significance and reaches `>= 80%` unconditional power only for large binary pass-rate jumps (`>= +48` to `+58` percentage points). Subtle `10–25%` differences between gated arms will be reported descriptively as pilot effect-size estimates rather than confirmatory significance claims.
3. **Pooled Fault Recall (`51` faults in Arm `d`):** Aggregate planted-fault recall `sum(caught) / 51` reports exact Clopper–Pearson 95% confidence intervals (e.g., `51/51 -> [93.0%, 100%]`).
4. **Economics:** Report median and total `wall_clock_sec` and `compute_usd` per arm.

## 5. Self-Enforcing Draft 2020-12 Schema & Fail-Closed Scrubber

All exported episodes must validate against `data/episode_schema.json` (`additionalProperties: false`, Draft 2020-12 `allOf` pairing rules binding paired arms `(a)-(d)` to `stratum_a` and `task_id in hrz-task-a01..a15`, `verified_outcome.oneOf` enforcing `pass_bool == (terminal_status == "PASS")`, array-of-objects checks) and pass `scripts/horizon_scrubber.py` (recursive secret-key blocker, empty-claims JWT blocker, and `24/24` adversarial negative controls verified).
