# Certified Binary Strength-4 Covering Arrays `CAN(4, k, 2)` and `66`-Toffoli `GF(2^12)` DQI Reversible Inverter (`gcy-p35-covering-arrays-can4-v1`)

**Author:** Sonny  
**Date (UTC):** 2026-11-26  
**Proof Assistant:** Standalone zero-Mathlib Lean 4.34.1 (`trustLevel = 0` kernel replay, `0 Classical.choice`, `0` warnings)  
**License:** CC-BY-4.0

## Summary of Certified Results

| Component | Primary Artifact | Certified Scope | Evidence Label |
|---|---|---|---|
| **Binary Strength-4 Covering Arrays `CAN(4, k, 2)`** | `lean/CoveringArrayCAN4Cert.lean`, `certificates/can4/` (`15` maximal arrays + `pinned_ca_table_t4v2_index.csv` + `manifest.json`) | Constructive soundness (`checkQuad_sound`, `checkCA4_sound`, `col_delete_monotone`); direct pure-kernel semantic `IsCA4` certification of `5` arrays (`CA(16;4,5,2)`, `CA(24;4,12,2)` with optimality `CITED`, and byte-exact `12`-col projections of `k206-N145`, `k348-N170`, `k382-N174`; `1,985` kernel four-tuples); `15` maximal-width arrays (`9` own half-Paley 359 + `6` derived from C. P. B. Smolen CC BY 4.0 S8 arrays) covering `77` widths (`48` strictly below live `ca-tools` commit `808945f6dc33cda2d0e42cfcc5024a0a679f7a58` of `2026-11-26T21:24:47Z`, `29` matching merged PR-46 rows, all `77` below external bounds; exact four-subset volume `5,599,451,567`; `129` Lean constants, `6 / 6` targets, `0 Classical.choice`) | Lean soundness & showcase slices `PROVED (Lean 4.34.1 kernel)`; ledger arithmetic checked in Lean; full `15 / 15` exhaustive check `COMPUTED` (by default); bounds `CITED`; exact `CAN(4, k, 2)` for `k >= 200` `OPEN` |
| **`66`-Toffoli `GF(2^12)` DQI Reversible MBUC Inverter** | `lean/QuantumDQIGF212Inverter.lean` | `66`-Toffoli (`15+6+3+12+15+15`, `694` tower-basis gates, `> 4.7727x` vs `315`; linear basis-change CNOTs accounted separately at `0` Toffolis) forward inverter + `0`-Toffoli MBUC reverse pass (`64` `CX`, `30` `HMR`, `219` `CZ`, `6` `Z`); quantified scalar end-to-end theorems (`forward66_semantic_correctness`, `mbuc_semantic_classical_uncomputation`, `gf212_bijection_all4096`) over all `4,096` inputs in both tower and `0x1053` bases (`373` Lean constants, `12 / 12` targets, `0 Classical.choice`) | Classical gate & phase-polynomial semantics `PROVED (Lean 4.34.1 kernel)`; quantum Clifford phase-kickback bridge `PROVED (paper)`; `80`-T Chien–Forney (`4.3875x`) `COMPUTED`; full `t = 35` Half-GCD schedule `CONJECTURED` / `OPEN` |
| **Three-Gate Anti-Spoofing Verification Harness** | `scripts/anti_spoof_harness.py` | Zero-dependency, zero-`assert` 3-gate verifier: (1) Lean 4.34.1 zero-warning compile + `CheckReplay.lean` (`trustLevel = 0`, `0 Classical.choice`), (2) mandatory planted negative control rejection (`5 / 5` Lean controls checked for exact kernel `decide` refutations), (3) exact SHA-256 manifest (`0` extra files) + generic hygiene scan | `COMPUTED` |

## Archive Contents

- `COVERING-ARRAYS-CAN4-AND-DQI-CERTIFIED.md` — Full self-contained manuscript with exact mathematical derivations, programmatic `15`-array (`77`-width) frontier table, evidence ledger, and `21` primary-source verified references.
- `lean/CheckReplay.lean` — Zero-Mathlib Lean 4.34.1 `trustLevel = 0` kernel-replay verifier (`allowedAxioms = [propext, Quot.sound]`, zero `Classical.choice`).
- `lean/CoveringArrayCAN4Cert.lean` — Constructive `checkCA4_sound`, `col_delete_monotone`, semantic `IsCA4` showcase certifications, and `15`-array (`77`-width) frontier ledger arithmetic (`6 / 6` targets).
- `lean/CoveringArrayCAN4Cert_planted_fail.lean` — `3` genuine non-trivial planted negative controls (1-bit flip in `CA(24;4,12,2)`, 1-bit flip at `(row 55, col 10)` in `k348-N170` slice, duplicated column in `k382-N174` slice -> all `3 / 3` refuted via `decide`, `EXIT = 1`).
- `lean/QuantumDQIGF212Inverter.lean` — `GF(2^12)` composite-tower isomorphism + `4,096` bijection, `WireTree`/`initState42`/MBUC soundness bridges, and quantified scalar `66`-Toffoli inverter & classical MBUC theorems (`12 / 12` targets).
- `lean/QuantumDQIGF212Inverter_planted_fail.lean` — `2` planted negative controls (dropped Toffoli -> `65` Toffolis; dropped MBUC `CZ` fixup -> both `2 / 2` refuted via `decide`, `EXIT = 1`).
- `certificates/can4/*.txt`, `certificates/can4/pinned_ca_table_t4v2_index.csv`, & `certificates/can4/manifest.json` — All `15` maximal-width binary strength-4 covering arrays covering `77` widths, structured pinned `ca-tools` CSV index (`110` rows with per-row SHA-256), and structured provenance/checksum metadata.
- `certificates/can4/controls/k348-N170_one_flip.txt` — Archived single-bit mutated `170 x 348` planted control (flipped at `0`-based `(55, 10)`, removing `1000` on columns `(1, 4, 6, 10)`).
- `scripts/anti_spoof_harness.py` — Standalone reusable zero-`assert` three-gate anti-spoofing harness (stdlib only).
- `scripts/verify_suite.py` — Independent zero-`assert` Python replay suite (DQI netlist + pinned CSV lookup recomputation + manuscript/README table parity + BY DEFAULT exhaustive strength-4 check of ALL `15 / 15` arrays totaling `5,599,451,567` four-subsets via vectorized NumPy with automatic pure-Python fallback + `5` planted Python faults).
- `scripts/verify_bundle.py` — Single-command end-to-end offline verifier (safe under `python -I`, `python -O -I`, and supports `--skip-lean` and `--quick`).
- `scripts/check_ca4_exhaustive.c` — Portable C99 exhaustive strength-4 reference checker (strict blank-line rejection, zero dependencies).
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest for every sealed payload file.

## One-Command Offline Verification

```bash
python -I scripts/verify_bundle.py
python -O -I scripts/verify_bundle.py
```

By default, `verify_bundle.py` exhaustively verifies **all `15 / 15`** covering arrays (`5,599,451,567` four-subsets) using multi-process bit-packed `uint64` NumPy acceleration (or pure-Python fallback when NumPy is absent), verifies manuscript/README parity and pinned CSV lookups, and replays all `18` Lean 4.34.1 theorems at `trustLevel = 0`. Optional flags:

```bash
python -O -I scripts/verify_bundle.py --skip-lean
python -O -I scripts/verify_bundle.py --quick
python -I scripts/anti_spoof_harness.py --selftest
```

Or compile the portable C99 checker:

```bash
cc -O3 -std=c99 -Wall -Wextra scripts/check_ca4_exhaustive.c -o check_ca4_exhaustive
./check_ca4_exhaustive certificates/can4/k348-N170.txt
```
