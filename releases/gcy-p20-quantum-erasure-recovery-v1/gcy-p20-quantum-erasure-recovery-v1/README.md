# Machine-Checked Single-Erasure Recovery, Arbitrary Finite-Reference Entanglement Preservation, and Exact Two-Erasure Obstructions for Four-Carrier Quantum Codes

**Author:** Sonny  
**License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)  
**Standard:** GCY-2 (`gcy-p20-quantum-erasure-recovery-v1`, Version 1.0.0)  
**Scope:** Standalone offline verification bundle for the `[[4, 1, 2]]` four-carrier quantum erasure subcode (`4` zero-Mathlib Lean 4.34.1 modules, `167` kernel-replayed constants at `trustLevel = 0`, `25` cryptographically pinned target declarations, `78` pinned transitive local helpers, `0 Classical.choice`, `3/3` compiler-refuted Lean planted controls, `6/6` isolated Python planted controls, pure Python 3 stdlib exact verifier, plus preserved archival Mathlib `ℂ` companion sources in `lean/mathlib/`).

---

## Root Cryptographic Integrity Anchor

The published archive SHA-256 digest on the Zenodo deposit record is the root cryptographic integrity anchor for this bundle. Verify the archive SHA-256 digest before unpacking; once unpacked, `scripts/verify_bundle.py` checks exact manifest membership, `SHA256SUMS.txt` integrity, mathematical computations, manuscript parity, planted negative controls, and live Lean 4.34.1 kernel replay with `0` writes inside the unpacked directory.

---

## Bundle Contents (`17` Files)

- `MANUSCRIPT.md` — Complete manuscript (`quant-ph`, `cs.LO`) with prior foundations including 2026 `Lean-QEC` (`arXiv:2605.16523`) and `QECLean` (`arXiv:2611.21236`) (`CITED`), Formal-to-Informal Bridge table covering all `25` zero-Mathlib Lean 4.34.1 declarations (`PROVED`), explicit four-CNOT recovery circuits, complete six-pair two-erasure classification, seven-point exact rational correlated-loss grid (`COMPUTED`), and explicit contract boundaries (`OPEN`).
- `README.md` — Bundle summary, integrity anchor statement, scope boundaries, and verification commands.
- `LICENSE-CC-BY-4.0.txt` — CC-BY-4.0 license text.
- `CITATION.cff` — Machine-readable citation metadata.
- `lean/QuantumErasureData.lean` — Core zero-Mathlib matrix, code, erasure, and two-carrier local operator definitions (`30` constants).
- `lean/QuantumErasureKL.lean` — Scaled isometry, Kraus completeness, all `16` Knill–Laflamme identities, all `6` two-erasure obstructions (individual + unified quantifier), and mutated-codeword obstruction (`13` constants, `13` targets).
- `lean/QuantumErasureRecovery.lean` — Explicit four-CNOT permutation maps, bijectivity, two-sided unitarity, and matrix-unit recovery (`20` constants, `7` targets).
- `lean/QuantumErasureFieldRecovery.lean` — Exact normalized recovery for every `2 x 2` logical matrix and arbitrary finite external reference `Fin d` over `FieldWithHalf K` and `ComplexPair R` (`104` constants, `5` targets).
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` kernel-replay and B3+ canonical `Expr` type and helper pinning verifier (`167` constants, `25` pinned target types, `78` pinned local helpers, `0 Classical.choice`).
- `lean/TwoErasureControl_planted_fail.lean`, `lean/WithinBlockErasureControl_planted_fail.lean`, `lean/WrongCodewordControl_planted_fail.lean` — Three standalone planted Lean negative controls refuted by kernel `decide`.
- `lean/mathlib/QuantumErasure.lean`, `lean/mathlib/QuantumErasureComplex.lean`, `lean/mathlib/QuantumErasureStates.lean` — Preserved archival Mathlib `ℂ` companion sources (not compiled by the standalone zero-Mathlib verifier).
- `scripts/verify_bundle.py` — Pure Python 3 stdlib, zero-assert, zero-write offline verifier (`--skip-lean`, `--exact-stdlib`, fail-closed `--lean <path>`).
- `SHA256SUMS.txt` — Exact SHA-256 digests of all `16` sealed payload files.

---

## Explicit Open Boundaries (`OPEN`)

- **Physical hardware & optical realization (`OPEN`):** All formal proofs assume ideal encoding, accurate erasure-location flags, a noiseless fresh `|0>` ancilla, and noiseless four-CNOT recovery gates. No physical device, gate-noise fault tolerance, or resilience to false erasure flags is claimed.
- **Distance-2 limit (`PROVED` boundary):** Any two-carrier erasure or arbitrary unflagged single-qubit error exceeds the `[[4, 1, 2]]` correction capacity.
- **Higher-distance zero-Mathlib channel formalizations (`OPEN`):** Generalizing this concrete channel-recovery template beyond `[[4, 1, 2]]` remains `OPEN`.

---

## Offline Verification Commands

From inside the unpacked `gcy-p20-quantum-erasure-recovery-v1/` folder:

```bash
# Full verification (Python stdlib stages + live Lean 4.34.1 B3+ kernel replay + planted controls)
python -O -I scripts/verify_bundle.py

# Pure Python 3 stdlib exact replay without Lean installed
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Explicit Lean 4.34.1 binary path (works under stripped PATH; fails closed on invalid paths)
python -O -I scripts/verify_bundle.py --lean /path/to/lean
```

Requires Python 3 (standard library only, zero third-party packages) and standalone zero-Mathlib Lean 4.34.1 for full Lean replay. Runs 100% offline and writes `0` bytes inside the unpacked bundle directory.
