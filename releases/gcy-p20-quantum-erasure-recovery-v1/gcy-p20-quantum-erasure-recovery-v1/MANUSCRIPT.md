# Machine-Checked Single-Erasure Recovery, Arbitrary Finite-Reference Entanglement Preservation, and Exact Two-Erasure Obstructions for Four-Carrier Quantum Codes

**Author:** Sonny  
**Primary Tracks:** Quantum Physics (`quant-ph`), Logic in Computer Science (`cs.LO`)  
**Verification Standard:** GCY-2 (`gcy-p20-quantum-erasure-recovery-v1`, Version 1.0.0) — standalone zero-Mathlib Lean 4.34.1 (`Kernel.Environment.replay`, `trustLevel = 0`, `167` replayed constants across `4` zero-Mathlib modules, `25` cryptographically pinned target declarations, `78` pinned transitive local helper definitions, `0 Classical.choice`, `0 sorry`, `0 native_decide`), `3/3` compiler-refuted planted Lean controls, `6/6` isolated planted Python negative controls, pure Python 3 stdlib exact verification (`--exact-stdlib`), plus preserved archival Mathlib `ℂ` companion sources under `lean/mathlib/`.

---

## Abstract

We present an offline-reproducible, zero-Mathlib Lean 4.34.1 formalization of single-erasure recovery, arbitrary finite-reference entanglement preservation, and exact two-erasure and wrong-codeword obstructions for the four-carrier `[[4, 1, 2]]` quantum erasure subcode (`W` with columns `e_0 + e_15` and `e_3 + e_12`, stabilizers `XXXX`, `ZZII`, `IIZZ`, an explicit two-dimensional subcode of the `[[4, 2, 2]]` family introduced by Grassl, Beth, and Pellizzari, 1997).

1. **Exact Knill–Laflamme Compression & Erasure Completeness (`PROVED`, `trustLevel = 0`):** In `lean/QuantumErasureData.lean` and `lean/QuantumErasureKL.lean` (zero Mathlib, `0 Classical.choice`), we verify `W^T W = 2I`, Kraus completeness of all four single-carrier partial-trace channels, and all `16` scaled Knill–Laflamme identities `W^T (|a><b|)_j W = delta_{ab} I` (`j in Fin 4`, `a, b in Fin 2`).
2. **Explicit Four-CNOT Unitary Recovery & Arbitrary Finite-Reference Entanglement (`PROVED`, `trustLevel = 0`):** In `lean/QuantumErasureRecovery.lean` and `lean/QuantumErasureFieldRecovery.lean` (zero Mathlib, `0 Classical.choice`), we certify two-sided unitarity (`U_j^T U_j = U_j U_j^T = I`) of explicit four-CNOT permutation decoders on the three surviving carriers plus a fresh `|0>` ancilla, prove exact matrix-unit recovery `recover j (erase j (encodedScaled E_ab)) = 2 E_ab`, and prove exact normalized recovery `stateRecoverF F j (stateEraseF F j (stateEncodeF F rho)) = rho` for every `2 x 2` logical matrix `rho` and every finite external reference dimension `d` over any characteristic-zero scalar algebra `FieldWithHalf K` and its complex-pair extension `ComplexPair R`. Archival Mathlib `ℂ` companion sources (`lean/mathlib/QuantumErasureStates.lean`, `lean/mathlib/QuantumErasureComplex.lean`, `lean/mathlib/QuantumErasure.lean`) are preserved for provenance and are not compiled by the standalone offline verifier.
3. **Complete Six-Pair Two-Erasure Obstructions, Dual-Method Pauli Classification & Correlated-Loss Grid (`PROVED` + `COMPUTED`):** We prove compiled Lean obstructions for all six erased carrier pairs (`{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}`, `{2, 3}` individually and via the unified quantifier `all_six_two_erasure_obstructions`) plus a mutated-codeword obstruction replacing `|0011>` with `|0101>` (`wrong_codeword_obstruction`), pair these with `3/3` compiler-refuted planted negative controls (`TwoErasureControl_planted_fail.lean`, `WithinBlockErasureControl_planted_fail.lean`, `WrongCodewordControl_planted_fail.lean`), independently dual-verify the surviving classical Pauli algebra (`span(I, X)` vs `span(I, Z)`) across all six pairs in exact Python arithmetic, and verify exact rational acceptance `A = (1 - p_pair)^4 [eta^4 + 4(1 - eta)eta^3]` and marginal carrier survival `eta (1 - p_pair)^2` across a seven-point correlated-loss grid.

Physical optical device realization, hardware gate errors, false erasure flags, and unflagged multi-error decoding remain explicitly outside the scope of this deposit (`OPEN`).

---

## 1. Prior Foundations & 2026 Formal-QEC Positioning (`CITED`)

No priority claim is made for the code space, the Knill–Laflamme criteria, or photonic erasure protection. This formalization builds directly on published quantum error-correction foundations and sits alongside concurrent 2026 Lean 4 QEC formalization frameworks:

- **Foundational Quantum Error-Correction Literature (`CITED`):**
  - M. Grassl, T. Beth, and T. Pellizzari (1997) [1] introduced the `[[4, 2, 2]]` four-qubit erasure code (`XXXX`, `ZZZZ`), of which the `[[4, 1, 2]]` space studied here (`+ ZZII`) is an explicit two-dimensional subcode.
  - E. Knill and R. Laflamme (1997) [2] established the necessary and sufficient scalar compression conditions (Theorem 3.2) and recovery-channel characterization (Theorem 3.3).
  - D. W. Leung, M. A. Nielsen, I. L. Chuang, and Y. Yamamoto (1997) [3] analyzed the four-qubit `[[4, 1, 2]]` amplitude-damping and loss code.
  - C.-Y. Lu, W.-B. Gao, J. Zhang, X.-Q. Zhou, T. Yang, and J.-W. Pan (2008) [4] realized the identical code space in the logical Hadamard basis (`Phi+ otimes Phi+`, `Phi- otimes Phi-`) against photon loss.
  - E. Knill, R. Laflamme, and G. J. Milburn (2001) [5], D. E. Browne and T. Rudolph (2005) [6], and T. C. Ralph, A. J. F. Hayes, and A. Gilchrist (2005) [7] established linear-optical fusion and probabilistic gate resource models.
- **2026 Lean 4 QEC Verification Landscape (`CITED`) and Distinct Technical Scope:**
  - **`Lean-QEC`** — M. Ehatamm, Y. Lee, X. Wu, and R. Tao (2026) [8] (*"End-to-End Formalization of Quantum Error Correction"*, `arXiv:2605.16523`) formalize stabilizer, CSS, and quantum LDPC error-correcting codes in Lean 4 using Mathlib and certified verification pipelines.
  - **`QECLean`** — S. Jain, N. Raveendran, and A. Albarghouthi (2026) [9] (*"Specifying & Verifying Quantum Error-Correcting Codes"*, `arXiv:2611.21236`) introduce a Lean 4 framework uniting stabilizer, binary symplectic, and homological code views with compositional code combinators and SAT-assisted distance certificates to verify parameters `[[n, k, d]]` of industrial qLDPC codes (including `[[360, 12, 24]]`) and parametric surface-code families.
  - **Distinct Scope of This Deposit:** Rather than computing asymptotic or large-block stabilizer distances via Mathlib or external SAT oracles, this deposit provides a **standalone zero-Mathlib, zero-SAT-oracle, `trustLevel = 0`, `0 Classical.choice`** concrete channel-level certification of the `[[4, 1, 2]]` erasure subcode: all `16/16` Knill–Laflamme compressions, explicit two-sided unitarity of four-CNOT permutation decoders, exact density-matrix restoration with arbitrary finite external reference entanglement (`Fin d`) over `FieldWithHalf K` and `ComplexPair R`, and complete `6/6` two-erasure plus wrong-codeword obstructions with cryptographic canonical `Expr` type and helper pinning (`B3+`).

---

## 2. Formal-to-Informal Bridge & Non-Goals

Every claim in this deposit carries an explicit evidence tag (`PROVED`, `COMPUTED`, `CITED`, or `OPEN`). The table below separates the `25` standalone zero-Mathlib Lean 4.34.1 kernel-replayed theorems from archival Mathlib companion files, pure-Python exact checks, and unverified hardware non-goals. Every axiom list in the `Axioms` column is cross-checked directly against live `CheckReplay.lean` `DECL_OK` output by `scripts/verify_bundle.py`.

### 2.1 Standalone Zero-Mathlib Lean 4.34.1 Targets (`PROVED`, `trustLevel = 0`, `0 Classical.choice`)

All four modules (`QuantumErasureData.lean`, `QuantumErasureKL.lean`, `QuantumErasureRecovery.lean`, `QuantumErasureFieldRecovery.lean`) compile offline with Lean 4.34.1 (`-DwarningAsError=true`, `0` warnings, `0` errors) and replay all `167` constants from scratch onto clean `Std` via `lean/CheckReplay.lean` at `trustLevel = 0` (`25/25` pinned target theorem `Expr` types, `78/78` pinned transitive local helper definitions, `0` custom axioms, `0` `opaque`, `0` `unsafe`, `0 Classical.choice`).

| Module | Target Declaration | Axioms | Formal Scope (`PROVED`) |
| --- | --- | --- | --- |
| `QuantumErasureKL.lean` | `QuantumErasure.scaled_isometry_entries` | `[]` | `W^T W = 2I` entrywise over `Int` |
| `QuantumErasureKL.lean` | `QuantumErasure.scaled_isometry` | `[Quot.sound]` | `W^T W = 2I` as functional matrix equality |
| `QuantumErasureKL.lean` | `QuantumErasure.erasure_complete_entries` | `[Quot.sound, propext]` | Kraus completeness `sum_b E_{jb}^T E_{jb} = I_16` for all `j : Fin 4` |
| `QuantumErasureKL.lean` | `QuantumErasure.all_knill_laflamme_entries` | `[]` | All `16` scaled Knill–Laflamme identities `W^T localUnit(j,a,b) W = delta_{ab} I` |
| `QuantumErasureKL.lean` | `QuantumErasure.all_knill_laflamme` | `[Quot.sound]` | Functional form of all `16` Knill–Laflamme compression identities |
| `QuantumErasureKL.lean` | `QuantumErasure.two_erasure_obstruction` | `[propext]` | Non-scalar diagonal compression for cross-block erased pair `{0, 2}` (`pairProjector02`) |
| `QuantumErasureKL.lean` | `QuantumErasure.two_erasure_obstruction_01` | `[propext]` | Non-zero off-diagonal compression `(0, 1) != 0` for within-block erased pair `{0, 1}` |
| `QuantumErasureKL.lean` | `QuantumErasure.two_erasure_obstruction_03` | `[propext]` | Non-scalar diagonal compression for cross-block erased pair `{0, 3}` |
| `QuantumErasureKL.lean` | `QuantumErasure.two_erasure_obstruction_12` | `[propext]` | Non-scalar diagonal compression for cross-block erased pair `{1, 2}` |
| `QuantumErasureKL.lean` | `QuantumErasure.two_erasure_obstruction_13` | `[propext]` | Non-scalar diagonal compression for cross-block erased pair `{1, 3}` |
| `QuantumErasureKL.lean` | `QuantumErasure.two_erasure_obstruction_23` | `[propext]` | Non-zero off-diagonal compression `(0, 1) != 0` for within-block erased pair `{2, 3}` |
| `QuantumErasureKL.lean` | `QuantumErasure.all_six_two_erasure_obstructions` | `[Quot.sound, propext]` | Unified quantifier over all `6` pairs `j < k`: explicit non-scalar witness `M 0 0 != M 1 1 or M 0 1 != 0` |
| `QuantumErasureKL.lean` | `QuantumErasure.wrong_codeword_obstruction` | `[propext]` | Population leakage for mutated codeword `|0011> -> |0101>` under single erasure `j = 1` |
| `QuantumErasureRecovery.lean` | `QuantumErasure.inverse_injective` | `[propext]` | Recovery permutation map `inverseIndex j` is injective for all `j : Fin 4` |
| `QuantumErasureRecovery.lean` | `QuantumErasure.inverse_surjective` | `[Quot.sound, propext]` | Recovery permutation map `inverseIndex j` is surjective for all `j : Fin 4` |
| `QuantumErasureRecovery.lean` | `QuantumErasure.unitary_early_entries` | `[propext]` | Two-sided unitarity `U^T U = U U^T = I` for erasures `j in {0, 1}` |
| `QuantumErasureRecovery.lean` | `QuantumErasure.unitary_late_entries` | `[propext]` | Two-sided unitarity `U^T U = U U^T = I` for erasures `j in {2, 3}` |
| `QuantumErasureRecovery.lean` | `QuantumErasure.recovery_unitary_entries` | `[propext]` | Unified two-sided unitarity across all four erasure locations `j : Fin 4` |
| `QuantumErasureRecovery.lean` | `QuantumErasure.recovery_basis_entries` | `[Quot.sound, propext]` | Entrywise matrix-unit recovery `recover j (erase j (encodedScaled E_ab)) = 2 E_ab` |
| `QuantumErasureRecovery.lean` | `QuantumErasure.recovery_basis` | `[Quot.sound, propext]` | Functional matrix-unit recovery across all `j, a, b` |
| `QuantumErasureFieldRecovery.lean` | `QuantumErasure.recovery_all_matrices_field` | `[Quot.sound, propext]` | Exact normalized recovery of every `2 x 2` logical matrix over any `FieldWithHalf K` |
| `QuantumErasureFieldRecovery.lean` | `QuantumErasure.recovery_arbitrary_reference_field` | `[Quot.sound, propext]` | Exact blockwise entanglement preservation for any finite external reference `Fin d` |
| `QuantumErasureFieldRecovery.lean` | `QuantumErasure.exists_exact_recovery_field` | `[Quot.sound, propext]` | Explicit existential recovery-channel witness over any `FieldWithHalf K` |
| `QuantumErasureFieldRecovery.lean` | `QuantumErasure.recovery_complex_pair` | `[Quot.sound, propext]` | Explicit recovery over complex-pair density matrices `ComplexPair R` |
| `QuantumErasureFieldRecovery.lean` | `QuantumErasure.recovery_complex_pair_reference` | `[Quot.sound, propext]` | Explicit complex-pair arbitrary finite-reference entanglement preservation |

### 2.2 Bridge to Archival Mathlib Sources, Python Checks & Non-Goals

| Layer | Location | Status | Exact Bridge & Scope Boundary |
| --- | --- | --- | --- |
| Standalone zero-Mathlib Lean 4.34.1 | `lean/QuantumErasure*.lean` | `PROVED` (replayed offline) | Complete formal proof over `Int`, arbitrary `FieldWithHalf K` (satisfied by `ℚ`, `ℝ`, `ℂ`), and `ComplexPair R` (`25` targets, `78` pinned helpers, `0 Classical.choice`). |
| Archival Mathlib `ℂ` companions | `lean/mathlib/QuantumErasure*.lean` | Archival companion source (not compiled by offline verifier) | Preserved verbatim for readers with a Mathlib Lake environment targeting Lean 4.34.1 + `Mathlib.Data.Complex.Basic`; NOT claimed as compiled by the zero-Mathlib `scripts/verify_bundle.py`. |
| Pure-Python stdlib dual verification | `scripts/verify_bundle.py` | `COMPUTED` (replayed offline) | Recomputes all `16` KL compressions, `4` four-CNOT circuits, all `6` two-erasure surviving Pauli algebras via two independent methods, and all `7` correlated-loss exact rationals, plus `6/6` planted Python controls. |
| Physical optical realization & fault tolerance | Section 4 | `OPEN` (non-goal) | Ideal gates, exact erasure flags, noiseless fresh ancilla, and single-erasure-only model; hardware gate noise, unflagged errors, and optical implementations remain strictly `OPEN`. |

---

## 3. Explicit Four-CNOT Recovery Circuits, Complete Six-Pair Classification & Correlated-Loss Grid (`PROVED` + `COMPUTED`)

### 3.1 Explicit Four-CNOT Location-Dependent Recovery Circuits (`PROVED` + `COMPUTED`)

Encoder (logical input on wire `2`, wires `0, 1, 3` initialized in `|0>`): `H(0)`, `CNOT(0 -> 1)`, `CNOT(0 -> 2)`, `CNOT(2 -> 3)`. After known erasure of carrier `j`, append a fresh `|0>` ancilla on wire `4`; applying the four-CNOT permutation circuit below maps the logical state onto wire `4` with syndrome on the indicated surviving wire:

| Erased Wire `j` | CNOT Sequence (Original Wire Labels) | Syndrome Wire | Permutation Unitarity |
| ---: | --- | --- | --- |
| `0` | `2->3, 1->2, 2->4, 4->2` | Wire `1` | `PROVED` (`U^T U = U U^T = I`) |
| `1` | `2->3, 0->2, 2->4, 4->2` | Wire `0` | `PROVED` (`U^T U = U U^T = I`) |
| `2` | `0->1, 3->0, 0->4, 4->0` | Wire `3` | `PROVED` (`U^T U = U U^T = I`) |
| `3` | `0->1, 2->0, 0->4, 4->0` | Wire `2` | `PROVED` (`U^T U = U U^T = I`) |

### 3.2 Complete Two-Erasure Classification Across All Six Carrier Pairs (`PROVED` + `COMPUTED`)

Every two-carrier erasure removes one logical Pauli axis and leaves only a commuting classical two-dimensional algebra (`span(I, X)` for within-block pairs `{0, 1}` and `{2, 3}`, or `span(I, Z)` for cross-block pairs `{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}`). All six pairs are machine-checked as non-scalar Knill–Laflamme obstructions in `lean/QuantumErasureKL.lean` and dual-verified in `scripts/verify_bundle.py` by both direct partial-trace channel action on `{I, X, Y, Z}` and independent `pairUnit` matrix compression:

| Erased Pair (0-Based) | Preserved Logical Algebra | Survivor Observable | Lean Obstruction Theorem | Full Qubit Recoverable? |
| --- | --- | --- | --- | --- |
| `{0, 1}` | `span(I, X)` | `X otimes X` | `two_erasure_obstruction_01` | No (`PROVED`) |
| `{0, 2}` | `span(I, Z)` | `Z otimes Z` | `two_erasure_obstruction` | No (`PROVED`) |
| `{0, 3}` | `span(I, Z)` | `Z otimes Z` | `two_erasure_obstruction_03` | No (`PROVED`) |
| `{1, 2}` | `span(I, Z)` | `Z otimes Z` | `two_erasure_obstruction_12` | No (`PROVED`) |
| `{1, 3}` | `span(I, Z)` | `Z otimes Z` | `two_erasure_obstruction_13` | No (`PROVED`) |
| `{2, 3}` | `span(I, X)` | `X otimes X` | `two_erasure_obstruction_23` | No (`PROVED`) |

### 3.3 Exact Rational Correlated-Loss Acceptance Grid (`eta = 8986318767 / 10^10`, `COMPUTED`)

Ring model with four independent carrier survivals (`eta`) and four adjacent-edge pair-loss events (`p_pair`): `A = (1 - p_pair)^4 [eta^4 + 4(1 - eta)eta^3]` and marginal single-carrier survival `eta (1 - p_pair)^2`. Every table entry below is computed in exact rational arithmetic (`fractions.Fraction`) and rounded to 14 decimal places via exact decimal scaling (zero binary floating-point drift):

| `p_pair` per Edge | Exact Rational `A` (14 d.p.) | Conditional Fidelity | Marginal Carrier Survival `eta(1 - p_pair)^2` |
| --- | ---: | ---: | ---: |
| `0/1` | `0.94636312629738` | `1` | `0.89863187670000` |
| `1/10000` | `0.94598463782486` | `1` | `0.89845215931098` |
| `1/1000` | `0.94258334818644` | `1` | `0.89683551157848` |
| `1/100` | `0.90907264313239` | `1` | `0.88074910235367` |
| `1/20` | `0.77081868113875` | `1` | `0.81101526872175` |
| `1/10` | `0.62090884716371` | `1` | `0.72789182012700` |
| `1/4` | `0.29943520793003` | `1` | `0.50548043064375` |

---

## 4. Exact Open Boundaries & Contract Limits (`OPEN`)

1. **Physical Hardware & Optical Realization (`OPEN`):** All theorems assume ideal state encoding, accurate erasure-location flags, a noiseless fresh `|0>` ancilla, and exact four-CNOT recovery gates. No physical optical device, gate-error fault-tolerance threshold, or resilience against false erasure flags is claimed.
2. **Two-Erasure & Unknown-Error Impossibility (`PROVED` boundary):** The code has parameters `[[4, 1, 2]]` (distance `d = 2`): it detects arbitrary single-qubit errors and corrects any known single erasure, but cannot recover an arbitrary logical qubit after any of the six two-carrier erasures (`all_six_two_erasure_obstructions`) or under arbitrary unflagged single-qubit errors (`W^T Z_0 Z_2 W = 2Z`, non-scalar).
3. **Generalization to Higher-Distance Erasure & qLDPC Families (`OPEN`):** Extending this zero-Mathlib concrete channel-level recovery template beyond `[[4, 1, 2]]` to larger code distances or multi-erasure codes remains `OPEN`.

---

## 5. Offline Reproducibility & Root Cryptographic Integrity Anchor

**Root Cryptographic Integrity Anchor:** The published archive SHA-256 digest (listed on the deposit metadata sheet) is the root cryptographic integrity anchor for this bundle; anyone modifying a local copy can modify internal files together, whereas checking the archive SHA-256 beforehand and then running `scripts/verify_bundle.py` catches accidental drift and verifies every bundled theorem, circuit, rational entry, and manifest digest from scratch.

From inside the unpacked `gcy-p20-quantum-erasure-recovery-v1/` directory, run:

```bash
python -O -I scripts/verify_bundle.py
```

Optional verification flags:

```bash
python -O -I scripts/verify_bundle.py --skip-lean
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
python -O -I scripts/verify_bundle.py --lean /path/to/lean
```

The verifier uses Python 3 stdlib only (`0` third-party packages, `0` AST `assert` statements), writes `0` bytes inside the unpacked bundle directory (compiling Lean `.olean` files inside a temporary directory), enforces exact disk-manifest and `SHA256SUMS.txt` integrity, recomputes all `16` KL compressions, `4` CNOT permutation circuits, dual-method `6`-pair Pauli channels, and `7`-point exact rational correlated-loss entries, cross-checks `MANUSCRIPT.md` and `README.md` parity plus bundle hygiene, rejects `6/6` isolated `python -O -I` planted Python controls, compiles all `4` zero-Mathlib Lean 4.34.1 modules with `-DwarningAsError=true`, executes `lean/CheckReplay.lean --emit-canonical` at `trustLevel = 0` (`167` constants, `25/25` pinned target types + `78/78` pinned local helpers independently re-hashed in Python + live Section 2.1 Bridge axiom cross-check), and verifies strict tactic refutation of all `3/3` planted Lean controls.

---

## 6. References

- [1] M. Grassl, T. Beth, and T. Pellizzari (1997), *"Codes for the quantum erasure channel"*, Phys. Rev. A 56, 33–38 (`arXiv:quant-ph/9610042`).
- [2] E. Knill and R. Laflamme (1997), *"Theory of quantum error-correcting codes"*, Phys. Rev. A 55, 900–911 (`arXiv:quant-ph/9604034`).
- [3] D. W. Leung, M. A. Nielsen, I. L. Chuang, and Y. Yamamoto (1997), *"Approximate quantum error correction can lead to better codes"*, Phys. Rev. A 56, 2567–2573 (`arXiv:quant-ph/9704002`).
- [4] C.-Y. Lu, W.-B. Gao, J. Zhang, X.-Q. Zhou, T. Yang, and J.-W. Pan (2008), *"Experimental quantum coding against photon loss error"*, Proc. Natl. Acad. Sci. U.S.A. 105, 11050–11054 (`arXiv:0804.2268`).
- [5] E. Knill, R. Laflamme, and G. J. Milburn (2001), *"A scheme for efficient quantum computation with linear optics"*, Nature 409, 46–52.
- [6] D. E. Browne and T. Rudolph (2005), *"Resource-efficient linear optical quantum computation"*, Phys. Rev. Lett. 95, 010501 (`arXiv:quant-ph/0405157`).
- [7] T. C. Ralph, A. J. F. Hayes, and A. Gilchrist (2005), *"Loss-tolerant optical qubits"*, Phys. Rev. Lett. 95, 100501 (`arXiv:quant-ph/0501184`).
- [8] M. Ehatamm, Y. Lee, X. Wu, and R. Tao (2026), *"End-to-End Formalization of Quantum Error Correction"* (`Lean-QEC`), `arXiv:2605.16523`.
- [9] S. Jain, N. Raveendran, and A. Albarghouthi (2026), *"Specifying & Verifying Quantum Error-Correcting Codes"* (`QECLean`), `arXiv:2611.21236`.
