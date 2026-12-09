# GCY Certified Module-Lattice SVP Ground-Truth Ladder v4

Deterministic certification bundle for structured module-lattice and matched random `q`-ary SVP ground truths across dimensions `32` through `72` and primes `q in {3329, 7681, 12289}` (ML-KEM, Kyber-classic, FN-DSA).

## Contents

- `data/ladder_spec.tsv` — canonical `65`-instance specification (`dim` `32..72`, `CRT_VAND`, `MOD_NEGA`, and matched `RAND_QARY` controls).
- `data/ladder_cert.bin` — compact binary certificate (`GCYSVPL1`) storing certified bases (`int16`/`int32`), short-vector witnesses, and strict graded tags (`T3` `EXACT_LAMBDA1` for Rungs 1–3 through `dim = 60`, `T5_GAP` `T2+T1` provable interval bounds for cliffed `dim = 60` and Rung 4 `dim = 64, 68, 72`).
- `data/ladder_audit_summary.json` — machine-readable heuristic-vs-ground-truth drift audit (`GH`, `GSA`, `CN11`), explicitly recording both `generator_nodes` and `verifier_nodes_by_rung` plus `pp`/permutation-test methodology.
- `src/ladder_verify.cpp` — standalone C++17 + GMP + OpenMP verifier (`int32` basis support, exact GMP Bareiss GSO checking `det(B)^2 == q^{2(d-r)}`, range-checked signed multiplication with `SHIFT=32` interval enumeration and exact GMP fallback counter, strict `T1`/`T2`/`T3`/`T4`/`T5_GAP` semantics comparing sorted canonical vector lists, and lossless frontier-partitioning across all thread counts `>= 1`). Note: `ladder_verify.cpp` shares specification/GSO/enumeration design scaffolding with the solver `ladder_gen`, and is paired with a zero-shared-code second-language cross-checker (`scripts/cross_check_ladder.py`).
- `scripts/cross_check_ladder.py` — independent pure-Python second-language cross-checker reconstructing `S` via the deterministic `SHA256(seed:counter)` stream, verifying `65/65` spec/cert pinning, witness non-triviality and norms, `2,912` basis rows in `L`, exact Python integer Bareiss `det(B)^2 == q^{2(d-r)}`, `1-to-1` parity with `lean/LadderCerts.lean` (`65/65` rows), and `data/ladder_audit_summary.json` statistics.
- `scripts/test_ladder_faults.py` — `12` negative-control fault rejections, positive GMP exact-fallback verification on a high-condition-number basis (`exact_fallbacks=1`), and thread-count invariance (`threads = 1, 4, 12` exact node-count parity).
- `scripts/verify_supplementary_stats.py` — live second-language verification of all unrounded Rung 1–2 paired/relative diffs and exact permutation p-values, `max(lambda_1/q) <= 0.773065`, Burnside `62+3=65` / `2,667` / `83,392` orbits (and `2`-slot stabilizers `{1,-1}`, `{1,127}`, `{1,129}` mod `256`), ML-KEM-512 damping threshold `2,140,356`, and all four supplementary `T4` short-pair enumerations replayed through unmodified `ladder_verify`.
- `scripts/verify_ladder.sh` — one-command zero-write replay harness (`TMPDIR` executability guard, 1-to-1 `SHA256SUMS.txt` audit, C++ verifier, pure-Python cross-checker, fault/invariance suite, hardened Lean kernel `decide` diagnostic verification, and live supplementary statistical/`T4` replay).
- `lean/` — zero-Mathlib Lean `4.34.1` soundness specification (`LadderSpec.lean` proves `6` constructive `Nat` arithmetic/interval/index/gap lemmas, five axiom-free and `scaled_interval_step_sound` using `[propext]`; `LadderCerts.lean` verifies the `65`-row rational table parity-checked against `ladder_cert.bin`; `VerifyAll.lean` proves the axiom-free four-part table/gap conjunction `all_ladder_soundness_verified` with `leanchecker`; `PlantedFault.lean` must fail with an explicit kernel `decide` diagnostic; exhaustive Fincke–Pohst enumeration itself runs in C++17+GMP rather than inside Lean).
- `SHA256SUMS.txt` — strict 1-to-1 SHA-256 manifest.

## One-Command Zero-Write Replay

Requires `g++` (C++17 + OpenMP), `libgmp-dev`, `python3`, and optionally Lean `4.34.1` (`lake`, `leanchecker`):

```bash
bash scripts/verify_ladder.sh 12
```

Pass `--require-lean` as the second argument to require Lean `4.34.1` `leanchecker` verification. Set `TMPDIR` to an executable directory if `/tmp` is mounted `noexec`.
