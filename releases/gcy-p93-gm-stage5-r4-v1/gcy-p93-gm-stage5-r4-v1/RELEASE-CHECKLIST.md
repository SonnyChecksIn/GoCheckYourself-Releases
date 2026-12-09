# Release Verification Checklist (`gcy-p93-gm-stage5-r4-v1`, Version `1.0.0`)

- **Bundle ID:** `gcy-p93-gm-stage5-r4-v1`
- **Verified UTC:** `2026-12-05T20:45:01Z`
- **Cryptographic Integrity Anchor:** The published archive `SHA-256` digest is the root cryptographic integrity anchor for this release; `SHA256SUMS.txt` covers all `13` payload files 1-to-1.
- **Verified JSON Artifact (`data/stage5_r4_v2_verified.json`):** `SHA-256` `d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39` (`73,594` bytes)
- **Python Arb Verifier (`scripts/verify_gm_stage5_r4_v2.py`):** `SHA-256` `3bb1dcff7d453549dc8bd8fe1aa25b1fb44cab7c7ea003b1f6b514cb34c6aca5` (`117,787` bytes)

## Fresh-Extraction Verification Summary

| Environment | Command / Scope | Exit Code | Wall Time | Result |
|---|---|---|---|---|
| WSL `Ubuntu-24.04` (`Python 3.12.3`) | `sha256sum -c SHA256SUMS.txt` | `0` | `0.112 s` | **PASS** (`13/13 OK`) |
| WSL `Ubuntu-24.04` (`Python 3.12.3`, no `python-flint`) | `python3 -B -O -I scripts/verify_bundle.py` | `1` | `0.442 s` | **FAIL-CLOSED AS EXPECTED** (Stage 0–2 pass; Stage 3 requires `python-flint >= 0.9.0`, absent in WSL `Ubuntu-24.04`) |
| WSL `Ubuntu-24.04` (`Python 3.12.3` + `Lean 4.34.1`) | `python3 -B -O -I scripts/verify_bundle.py --exact-stdlib` | `0` | `2.965 s` (`3.642 s` outer) | **PASS** (`mode=STDLIB_ONLY`, `zero_write=True`, Stage 4 Lean `4.34.1` `leanchecker` + `PlantedFault` `exit 1`) |
| WSL `Ubuntu-24.04` (isolated `lean/`) | `lake build -- -DwarningAsError=true` | `0` | `2.054 s` | **PASS** (`4` jobs, zero warnings) |
| WSL `Ubuntu-24.04` (isolated `lean/`) | `lake env leanchecker VerifyAll` | `0` | `0.540 s` | **PASS** (`27` declarations) |
| WSL `Ubuntu-24.04` (isolated `lean/`) | `lake env lean -DwarningAsError=true VerifyAll.lean` | `0` | `0.403 s` | **PASS** (`0 sorryAx`; `[propext, Quot.sound]` + `[propext, Classical.choice, Quot.sound]` on `bn_div_bound`) |
| WSL `Ubuntu-24.04` (isolated `lean/`) | `lake env lean PlantedFault.lean` | `1` | `0.369 s` | **PASS (REJECTED AS PLANTED)** (`decide` proved `96 <= 90` false) |
| Windows (`Python 3.14`, `python-flint 0.9.0`) | `python -B -O -I scripts/verify_bundle.py --skip-lean` | `0` | `919.524 s` (`919.815 s` outer) | **PASS** (`mode=FULL`, `arb_256bit_replay=PASS`, `json_sha256=d9199060...4cb39`, `planted_faults=6/6`, `zero_write=True`) |
| WSL `Ubuntu-24.04` (adversarial probes) | `--lean /nonexistent_gcy_lean` & `README.md` tamper probe | `1` / `1` | `< 0.5 s` | **PASS (FAIL-CLOSED)** |

## Recorded Fresh-Extraction Logs

### 1. WSL `Ubuntu-24.04` (`sha256sum`, `--exact-stdlib`, and Isolated Lean `4.34.1`)

```text
=== sha256sum (exit=0, wall_s=0.112) ===
CITATION.cff: OK
data/stage5_r4_v2_verified.json: OK
lean/GmStage5R4V2Checker.lean: OK
lean/lakefile.toml: OK
lean/lean-toolchain: OK
lean/PlantedFault.lean: OK
lean/VerifyAll.lean: OK
LICENSE: OK
MANUSCRIPT.md: OK
README.md: OK
RELEASE-CHECKLIST.md: OK
scripts/verify_bundle.py: OK
scripts/verify_gm_stage5_r4_v2.py: OK

=== verify_bundle_default (exit=1, wall_s=0.442) ===
[Stage 0] PASS manifest_files=13 symlinks=0 duplicates=0 wall_s=0.004
[Stage 1] PASS ast_asserts=0 hygiene=PASS wall_s=0.085
[Stage 2] PASS stdlib_checks=PASS json_sha256=d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39 wall_s=0.010
BUNDLE_VERIFICATION_FAILED: python-flint >= 0.9.0 is required for Stage 3 full 256-bit arb replay and 6/6 planted faults; pass --exact-stdlib to run Stage 0-2 stdlib + Stage 4 Lean checks without python-flint

=== verify_bundle_exact_stdlib (exit=0, wall_s=3.642) ===
[Stage 0] PASS manifest_files=13 symlinks=0 duplicates=0 wall_s=0.003
[Stage 1] PASS ast_asserts=0 hygiene=PASS wall_s=0.077
[Stage 2] PASS stdlib_checks=PASS json_sha256=d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39 wall_s=0.017
[Stage 3] SKIPPED (--exact-stdlib; python-flint 256-bit arb replay omitted)
[Stage 4] PASS lean_4_34_1_leanchecker=PASS planted_fault=exit_1 wall_s=2.865
ALL_STAGES_PASS mode=STDLIB_ONLY zero_write=True total_wall_s=2.965

=== lean_build (exit=0, wall_s=2.054) ===
Build completed successfully (4 jobs).

=== leanchecker (exit=0, wall_s=0.540) ===
(exit=0, 0 errors)

=== planted_fault (exit=1, wall_s=0.369) ===
PlantedFault.lean:8:2: error: Tactic `decide` proved that the proposition
  32 * (5 * 3 - 3 * 4) <= 45 * (6 * 3 - 4 * 4)
is false
```

### 2. Full `256`-Bit `flint.arb` Replay + `6/6` Planted Faults (`Python 3.14` + `python-flint 0.9.0`)

```text
[Stage 0] PASS manifest_files=13 symlinks=0 duplicates=0 wall_s=0.008
[Stage 1] PASS ast_asserts=0 hygiene=PASS wall_s=0.111
[Stage 2] PASS stdlib_checks=PASS json_sha256=d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39 wall_s=0.022
[Stage 3] PASS arb_256bit_replay=PASS json_sha256=d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39 planted_faults=6/6 wall_s=919.356
[Stage 4] SKIPPED (--skip-lean)
ALL_STAGES_PASS mode=FULL zero_write=True total_wall_s=919.524
```

## Release Gate Checklist

1. Single deterministic root folder `gcy-p93-gm-stage5-r4-v1/`, zero directory entries, zero extra fields/comments, dual-build byte-identical.
2. UTF-8 LF with zero BOM across all documentation, script, and Lean files (`data/stage5_r4_v2_verified.json` preserved byte-for-byte with SHA-256 `d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39`).
3. `SHA256SUMS.txt` covers all `13` non-checksum files 1-to-1 with zero symlinks or duplicates.
4. `0` Python AST `assert` statements across all Python scripts (`scripts/verify_bundle.py` and `scripts/verify_gm_stage5_r4_v2.py`).
5. `zero_write=True` verified before/after snapshot on fresh extraction.
6. Exact `256`-bit `flint.arb` JSON parity (`d9199060...4cb39`) and `6/6` planted faults rejected (`exit 1`) with expected reason strings.
7. Isolated Lean `4.34.1` replay (`-DwarningAsError=true`, `leanchecker VerifyAll`, `PlantedFault.lean` exit `1`).
8. Fail-closed `--lean <path>` resolution (`exit 1` on invalid path) and E2E manifest tamper rejection (`exit 1`).
9. Explicit `PROVED` / `COMPUTED (arb)` / `CITED` / `CONDITIONAL` / `OPEN` labels and Formal-to-Informal Bridge table matching `R4-V2-CLOSURE-REPORT.md`.
10. Zero PII, zero local paths, zero AI credit, and zero restricted hype words across all release prose.
11. `CITATION.cff` and `LICENSE` (CC BY 4.0) bundled; Root Cryptographic Integrity Anchor stated in `MANUSCRIPT.md`, `README.md`, and `RELEASE-CHECKLIST.md`.
12. `ZENODO-METADATA.json`, `SITE-CARD-DRAFT.json`, and `EVERYONE-DRAFT.md` staged offline in the job folder (zero uploads, zero deploys, zero public site edits).
