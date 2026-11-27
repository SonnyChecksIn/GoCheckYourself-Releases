# Erdős Problem `#36` Standalone Verification Bundle (`0.38060033 <= c <= 0.38087360`)

- **Author:** Sonny
- **Date (UTC):** 2026-11-26
- **Bundle Slug:** `gcy-p41-erdos36-minimum-overlap-v1`
- **Contents:** Self-contained verification deposit for **Erdős Problem `#36` (Minimum Overlap)**:
  - **Certified full-domain lower bound (`COMPUTED`):** `c >= 0.380600332185 > 0.38060` across `413` dual-certificate leaves spanning `331` 3D boxes (`29,520` elementary cells of `[0, 2] x [0, 1] x [-1, 1]`, `0` gaps) + `9` exhaustive $\mathbb{R}^2$ `(c_8, d_8)` harmonic covers, independently audited via 400-bit Arb + exact rational Hermitian $LDL^*$ (Route 1) and pure-Python 512-bit dyadic Machin-$\pi$ + exact $\mathbb{Z}[i]$ Hermitian Sylvester/Bareiss (Route 2). Complete primal-dual derivation in `RELAXATION.md`.
  - **Certified 600-step asymmetric upper bound (`PROVED`):** `c <= 1190230014371 / 3125000000000 = 0.380873604599 < 0.3808737` (maximum `max_S = 114262081379616` attained at shifts `k = -45` and `k = +45`, carry-free base-$2^{64}$ Kronecker kernel-replayed over all `1,199` shifts in Lean 4; piecewise linearity of $M_f(t)$ between uniform grid nodes $t_k = 2k/600$ reduces the continuum supremum to the discrete node maximum, derived in `RELAXATION.md` §6).
  - **Certified two-sided bracket (`COMPUTED`):** Width `0.000273272413 < 0.000274`. Exact $c$ remains `OPEN`.

## Release Archives on Zenodo

1. **Core starter verification zip:** **`gcy-p41-erdos36-minimum-overlap-v1.zip`** (`~3.7 MiB`) — fast ~1-minute check verifying the 600-step upper bound, full 3D & $\mathbb{R}^2$ covers, direct 512-bit replay of the **global limiter leaf only** (reading the other 412 leaf bounds from `certificates/lower_chain_paper41_manifest.json`), Lean 4.34.1 `trustLevel = 0` checks (`14/14` targets), and `5/5` Python + `2/2` Lean planted negative controls.
2. **Complete leaf certificate archive:** **`gcy-p41-erdos36-all-413-leaf-certs-v1.tar`** (`~509.3 MiB`) — all **413/413** individual `.json.gz` dual certificates (`306` `paper32_accepted` + `107` `paper41_v1`) + `ALL_413_LEAVES_SHA256SUMS.txt` + `README_413_LEAVES.md`. **Full zero-trust verification of the lower bound requires replaying all `413/413` leaves from this archive via `--full-413-tar`.**

## One-Command Verification

Requires Python 3 (standard library only — zero third-party packages) and Lean 4.34.1:

```bash
python -I scripts/verify_bundle.py
```

### Optional Verification Flags

- `--skip-lean` — run only the SHA-256 and pure-stdlib certificate checks.
- `--lean /path/to/lean` — specify an explicit Lean 4.34.1 binary.
- `--full-413-tar <path>` or `--full-413-dir <path>` — verify all `413/413` leaf SHA-256 digests against `ALL_413_LEAVES_SHA256SUMS.txt` and replay the individual leaf dual certificates (`paper32_accepted` and `paper41_v1` formats).
- `--sample-413 <K>` — when paired with `--full-413-tar` / `--full-413-dir`, verify all `413/413` SHA-256 digests and replay a deterministic stratified sample of `K` leaves (always including the global limiter, both certificate formats, and infeasible/vertex/whole-box leaves). Set `--sample-413 0` (or omit) to replay **all `413/413` leaves** — works in both pure Python stdlib and `--use-arb`.
- `--workers <W>` — number of parallel worker processes for multi-leaf replay (default `1`).
- `--use-arb` — optional Route 1 replay using 400-bit `flint.arb` + exact rational Hermitian $LDL^*$ (`python-flint`) instead of the default zero-dependency pure-Python 512-bit dyadic + exact $\mathbb{Z}[i]$ Sylvester/Bareiss engine.

Examples:

```bash
# 1. Fast ~1-minute starter check (replays global limiter leaf only + full Lean 4.34.1 checks):
python -I scripts/verify_bundle.py

# 2. Full zero-trust 413/413 leaf replay via optional 400-bit python-flint Arb + LDL* (~20 min with 6 workers):
python -I scripts/verify_erdos36_certificates.py --full-413-tar ../gcy-p41-erdos36-all-413-leaf-certs-v1.tar --use-arb --workers 6

# 3. Full zero-trust 413/413 leaf replay in 100% pure Python stdlib (zero third-party packages; slower):
python -I scripts/verify_erdos36_certificates.py --full-413-tar ../gcy-p41-erdos36-all-413-leaf-certs-v1.tar --sample-413 0 --workers 6

# 4. Pure-stdlib 413-leaf SHA-256 check + stratified 12-leaf 512-bit spot replay (~7 min with 4 workers):
python -I scripts/verify_erdos36_certificates.py --full-413-tar ../gcy-p41-erdos36-all-413-leaf-certs-v1.tar --sample-413 12 --workers 4
```

## Directory Layout

- `ERDOS36-DEBUT.md` — standalone write-up with evidence labels (`PROVED`, `COMPUTED`, `CITED`, `OPEN`) and verified prior-work citations.
- `RELAXATION.md` — complete self-contained derivation of the primal-dual conic relaxation, all constraint families, dual objective, JSON field mapping, and step-function continuum reduction.
- `lean/CheckReplay.lean` — standalone zero-trust (`trustLevel = 0`) kernel replayer.
- `lean/Erdos36Paper41Foundations.lean` (+ `*_planted_fail.lean`) — 8 constructive generic integer soundness lemmas (0 `Classical.choice`).
- `lean/Erdos36Paper41CertifiedBounds.lean` (+ `*_planted_fail.lean`) — 6 kernel-replayed rational certificates, including the full 1,199-shift 600-step upper bound (0 `Classical.choice`).
- `certificates/upper_step_n600_03808736.json` — exact 600-step Erdős `#36` upper witness.
- `certificates/lower_chain_paper41_manifest.json` — full 413-leaf / 331-box / 29,520-cell manifest + all 19 root regions + all 9 $\mathbb{R}^2$ `(c_8, d_8)` harmonic covers.
- `certificates/limiter_paper41_cert.json.gz` — exact integer dual certificate of the global limiter (`0.380600332185`).
- `certificates/dual_audit_receipts.json` — independent Route 1 (400-bit Arb + $LDL^*$) and Route 2 (512-bit Dyadic + $\mathbb{Z}[i]$ Sylvester/Bareiss) full-chain audit receipts.
- `scripts/verify_erdos36_certificates.py` — pure-stdlib certificate verifier (including `5/5` real planted negative controls + full 413-leaf tar/dir replay).
- `scripts/verify_bundle.py` — full end-to-end bundle verifier.
- `SHA256SUMS.txt` — SHA-256 digests of every sealed file in the bundle.
