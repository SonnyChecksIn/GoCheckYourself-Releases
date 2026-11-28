# Exact Eventual Multi-Port Routing in Open Quantum Networks: Algebraic Observability Criteria, Multi-Port Dissipativity, and a 21.5-Million-Configuration Static-Ladder Zero-Capacity Census

**Author:** Sonny  
**License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)  
**Standard:** GCY-2 (`gcy-p69-quantum-network-routing-v1`, Version 1.0.0)  
**Scope:** Standalone offline verification bundle for multi-exit open-quantum-network exact routing (`1` zero-Mathlib Lean 4.34.1 module, `619` kernel-replayed constants at `trustLevel = 0`, `27` cryptographically pinned target declarations, `206` pinned transitive local helpers, `0 Classical.choice`, `4/4` kernel-refuted Lean planted controls, `7/7` isolated Python planted controls, and full-scope pure Python 3 stdlib replay of all `80,843` dual-prime pair certificates covering `21,518,402` labelled static-ladder configurations).

---

## Root Cryptographic Integrity Anchor

The published archive SHA-256 digest on the Zenodo deposit record is the root cryptographic integrity anchor for this bundle. Verify the archive SHA-256 digest before unpacking; once unpacked, `scripts/verify_bundle.py` checks exact manifest membership, `SHA256SUMS.txt` integrity, full-scope `80,843`-representative certificate replay, manuscript and Lean-header parity, planted negative controls, and live Lean 4.34.1 kernel replay with `0` writes inside the unpacked directory.

---

## Bundle Contents (`14` Files)

- `MANUSCRIPT.md` — Complete manuscript (`quant-ph`, `math-ph`, `cs.LO`) with prior foundations (`CITED`), Section 2 Formal-to-Informal Bridge table covering all `27` zero-Mathlib Lean 4.34.1 declarations (`PROVED`), Section 3 continuous-time multi-port compactness proof, Section 4 complete 28-family `21,518,402`-configuration zero-capacity census (`COMPUTED`), and Section 5 explicit contract boundaries (`OPEN`).
- `README.md` — Bundle summary, integrity anchor statement, scope boundaries, and verification commands.
- `LICENSE-CC-BY-4.0.txt` — CC-BY-4.0 license text.
- `CITATION.cff` — Machine-readable citation metadata.
- `data/pair_certificates.jsonl` — All `80,843` symmetry-reduced ordered-pair certificates (`61,388` full-rank modular minors, `19,453` exact rational invariant kernels, `2` exceptional `n = 3` untwisted all-rung-cut representatives).
- `data/census_summary.json` — Clean 28-family summary of the `2,209,690` two-catcher and `19,308,712` three-catcher (`21,518,402` total) configurations and the `n = 3` exact polynomial closure.
- `lean/QuantumRoutingCertified.lean` — Standalone zero-Mathlib Lean 4.34.1 proof core (`619` constants, `27` target theorems: `8` axiom-free `[]`, `9` `[propext]`, `10` `[Quot.sound, propext]`, `0 Classical.choice`).
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` kernel-replay and B3+ canonical `Expr` type and helper pinning verifier (`619` constants, `27` pinned target types, `206` pinned local helpers, `0 Classical.choice`).
- `lean/QuantumRoutingCertified_planted_fail.lean`, `lean/PolyClosure_planted_fail.lean`, `lean/RankOverclaim_planted_fail.lean`, `lean/SplitterAndPrime_planted_fail.lean` — Four standalone planted Lean negative controls refuted by kernel `decide`.
- `scripts/verify_bundle.py` — Pure Python 3 stdlib, zero-assert, zero-write offline verifier (`--exact-stdlib`, `--skip-lean`, `--only-lean`, fail-closed `--lean <path>` / `LEAN_BIN`).
- `SHA256SUMS.txt` — Exact SHA-256 digests of all `13` sealed payload files.

---

## Explicit Open Boundaries (`OPEN`)

- **Continuous-time multi-port Mathlib instantiation (`OPEN`):** Section 3 proves the finite-dimensional continuous-time analytic dynamics bridge on paper (extending the unbundled archival Mathlib single-sink `Bridge.lean` compactness argument); machine-checked Mathlib improper-integral instantiation of `CaptureModel` for `m >= 2` ports remains `OPEN` outside this standalone zero-Mathlib bundle.
- **Finite static unit-coupling menu (`OPEN`):** The `21,518,402`-configuration zero-capacity census covers static unit-coupling twisted and untwisted ring ladders `n = 3..16`, `1`–`3`-rung cuts, and `2` or `3` always-on site catchers at rate `gamma = 2`. Larger ladders (`n > 16`), larger keys (`k > 3`), unequal rates, weighted couplings, switched controls, and arbitrary graph families remain `OPEN`.
- **Noisy channels, multi-excitation states & physical hardware (`OPEN`):** General open-system noise models, temporal pulse-shape preservation, multi-excitation dynamics, physical device realizations, and independent external peer review remain strictly `OPEN`.

---

## Offline Verification Commands

From inside the unpacked `gcy-p69-quantum-network-routing-v1/` folder:

```bash
# Full verification (full 80,843-row / 21,518,402-config stdlib replay + live Lean 4.34.1 B3+ replay + all planted controls)
python -O -I scripts/verify_bundle.py

# Pure Python 3 stdlib exact replay without Lean installed
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Fast Lean-focused verification (Stage 0 integrity + Lean header/Bridge parity + live Lean B3+ replay & 4/4 planted controls)
python -O -I scripts/verify_bundle.py --only-lean

# Explicit Lean 4.34.1 binary path (works under stripped PATH; fails closed on invalid paths)
python -O -I scripts/verify_bundle.py --lean /path/to/lean
```

Requires Python 3 (standard library only, zero third-party packages) and standalone zero-Mathlib Lean 4.34.1 for full Lean replay. Runs 100% offline and writes `0` bytes inside the unpacked bundle directory.
