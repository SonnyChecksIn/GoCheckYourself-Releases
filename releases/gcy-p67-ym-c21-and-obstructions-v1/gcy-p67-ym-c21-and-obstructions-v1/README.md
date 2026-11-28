# Exact Four-Dimensional Rooted Plaquette-Complex Count $c(21) = 796,719$, Non-Abelian Six-Staple Commutator and Adjoint-Isometry Obstructions on Same-Plaquette Decimation, Clean-Room Haar-$SU(3)$ Covariance Audit, and Multi-Link Decimation Obstructions

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p67-ym-c21-and-obstructions-v1` (Version `1.0.0`, `2026-11-28`, `GCY-2` Standard)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **Prior Published Lineage:** Companion and technical addendum to published Version `1.0.0` (`10.5281/zenodo.24592592`) and `gcy-p66` (`10.5281/zenodo.24574537`), superseding the retracted unpublished draft `gcy-p67-ym-su3-07265-v2` (r1).
- **Companion Summary Page (non-normative mirror; all proofs and data are bundled offline here):** `https://gocheckyourself.org/reports/gcy-p67-ym-c21-and-obstructions-v1/`

## Retraction & Version `1.0.0` Safety Notice

Every 4D $SU(3)$ escape claim past $\beta_W = 0.7230$ (`0.7240`, `0.7255`, `0.7265` PASS and `SC_Lip 0.7230` PASS) from unpublished draft `gcy-p67-ym-su3-07265-v2` (r1) is **permanently retracted** after independent external peer review caught a dropped non-abelian commutator term $C(X, Y)$ in that draft's adjacent same-plaquette identity. Section 3 of `MANUSCRIPT.md` proves the stronger **Exact Adjoint-Isometry Equivalence Theorem** ($\|H_S^{\mathrm{adj}}\|_{\mathrm{op}} \equiv \|H_S^{\mathrm{opp}}\|_{\mathrm{op}}$ identically across $SU(3)^6$), ruling out any uniform adjacent/opposite operator-norm split. Certified unconditional 4D strong-coupling thresholds remain those of published Version `1.0.0` (`10.5281/zenodo.24592592`): 4D $SU(3)$ to `0.7230` (`SC_Lip 0.7200`, wall `0.7240`) and 4D $SU(2)$ to `0.5325` (`SC_Lip 0.5305`, wall `0.5330`), which are **100% unaffected** because Version `1.0.0` used uniform $H_S^{\mathrm{same}}$ (Cauchy–Schwarz with zero symmetry assumption) for all same-plaquette pairs.

## Evidence Boundary Summary

- **`PROVED` (paper, Sections 3–4) + Lean `4.34.1` core (`6/6` all-quantified targets at `trustLevel = 0`, `117` constants, `58/58` pinned local helpers, `0 Classical.choice`, `0` warnings, `6/6` planted Lean controls refuted):** Adjacent cross-Hessian commutator split & explicit non-vanishing 6-staple witness, Exact Adjoint-Isometry Equivalence ($H_S^{\mathrm{opp}} = H_S^{\mathrm{adj}} \circ \operatorname{Ad}_{U_{s_2}}$), exact $\mathfrak{su}(3)$ Böttcher–Wenzel identity, $Q_8$ frustration squared-norm gap & $SU(2)$ bare anti-aligned 2-link identity, periodic 2-link $D_2$ plaquette-tiling parity ($6 \mid n_2$), and forbidden-set / $B_2$ orbit-weighted partition counting (`= 31`, `21 * 37939 = 796719`). **Zero** main results carry `CONDITIONAL` status.
- **`COMPUTED` (zero-install pure Python stdlib + streaming `< 60 MB` Rust DFS + 2.5M clean-room Haar-$SU(3)$ MC & 2D Weyl quadrature + HiGHS MILP):**
  - **Exact `c(21) = 796,719 = 21 * 37,939`:** Dual-verified bit-for-bit across `sym-b2` (`61.770 s`, `1,731,869,539` nodes, `90` classes) and `mrv` (`149.250 s`, `3,900,611,008` nodes, `93` classes) in `< 60 MB` RAM (`rust/dfs_c21_probe.rs`), matching all $c(6)\text{--}c(20)$ identically.
  - **Commutator obstruction & Adjoint-Isometry witnesses (`data/commutator_obstruction_cert.json`):** Zero-MC exact 2D Weyl 6-staple witness ($M_u = 3\gamma_W W_{\mathrm{rot90}}$, exact ratio `1.5000 = 3/2`, `adjoint_isometry_err <= 7.0e-18`), full nonlinear 250k Haar-$SU(3)$ + 4-pt central FD 2-holonomy witness (`||H_adj||_op == ||H_opp||_op = 0.062888 < 0.085998` at `0.7230`, ratio `1.507x`, `FD vs H_adj <= 4.8e-9` vs `FD vs H_self >= 2.87e-2`), and 2,000-draw general-$E$ probe (`max_ratio = 5.387x`).
  - **Clean-room Haar-$SU(3)$ `Cov_LL`/`Cov_LR` sign-bug audit (`data/cleanroom_mc_cov_fix_cert.json`):** 2,500,000-sample MC at `0.7270` (`FD <= 1.17e-8`, all `10` configs strictly below Arb UB) + 2D Weyl quadrature (`0.306997 < 0.307069`, `0.023%` tight).
  - **Mandatory litmus & `KILLED` multi-link obstructions (`data/c21_and_litmus_cert.json`):** 4D $U(1)$ at $\beta = 0.20 \ll 1.01$ saturates (`1.26686 > 1`); 2-link $Q_8$ frustration cuts $H_{\mathrm{rot}}$ by `-58.7%` (partial) and `-93.4%` (maximal); periodic 2-link $D_2$ lattice replacement is `KILLED` globally by HiGHS MILP rigidity (`(2,2,2,2)` `n2 = 0`, `(3,2,2,2)` infeasible); 4D $SU(2)$ `0.5330` is `KILLED`.
- **`CITED`:** `21` primary-source references in `MANUSCRIPT.md` Section 6.2, including Version `1.0.0` (`10.5281/zenodo.24592592`) and `gcy-p66` (`10.5281/zenodo.24574537`).
- **`OPEN`:** Intermediate-coupling crossover ($\beta_W > 0.7230$ for 4D $SU(3)$, $\beta_W > 0.5325$ for 4D $SU(2)$), multi-link global block contraction, and the four-dimensional continuum Clay Yang–Mills existence and mass-gap problem.

## One-Command Offline Verification

All checks write **zero files** into the unpacked directory and execute identically under `python -I` and `python -O -I` (`0` Python AST `assert` statements). From inside the unpacked `gcy-p67-ym-c21-and-obstructions-v1/` folder:

### 1. Zero-Install Pure-Python Standard-Library Verification (Zero Third-Party Packages)

```bash
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
python -O -I scripts/verify_bundle.py --exact-stdlib
```

Verifies exact 2D Weyl 6-staple commutator witness & Adjoint-Isometry Equivalence (`< 1e-14`), exact 2D Weyl `all_I` quadrature, 64-digit `Decimal` Bessel $I_n$ for 4D $U(1)$ & $Q_8$ litmus, live exhaustive 4D DFS `c(6..12)` + `93`-class `c(21) = 796,719` parity, manuscript/README parity, and **`10/10` isolated `python -B -O -I` planted Python negative controls** (including the non-aligned 2-staple symmetry-assumption planted control), requiring zero third-party packages.

### 2. Default Full-Stack Verification (`numpy` + `scipy` + Lean `4.34.1`)

```bash
python -O -I scripts/verify_bundle.py
```

Runs everything above PLUS live 50,000-sample Haar-$SU(3)$ non-aligned 2-holonomy full-Hessian & `Cov_LR` 4-pt central finite-difference checks (`< 1e-6`), live HiGHS MILP rigidity on `(2,2,2,2)` and `(3,2,2,2)`, and pinned Lean `4.34.1` B3+/B4+ replay.

### 3. Additional Verification Modes

- `--only-lean` — runs Gate 0 integrity + pinned Lean `4.34.1` compilation (`-DwarningAsError=true`), `trustLevel = 0` kernel replay (`CheckReplay.lean --emit-canonical`, `6/6` pinned target types + `58/58` pinned local helper definitions/values, `0 Classical.choice`), and `6/6` planted Lean controls.
- `--skip-lean` — runs all Python/Weyl/MC/MILP/DFS/parity stages and `10/10` planted Python controls without invoking Lean `4.34.1`.
- `--lean /path/to/lean` (or `LEAN_BIN`) — explicit Lean `4.34.1` binary (both fail closed on invalid paths or wrong semantic version, print canonical path and SHA-256, and prepend the binary directory to subprocess `PATH`).
- `--run-rust-c21` — compiles `rust/dfs_c21_probe.rs` via `rustc -O` in a temp directory and replays live dual-mode (`sym-b2 == mrv`) `c(6..16)` (pass `--rust-max-np 21` for live `sym-b2` through `c(21) = 796,719`, `~62 s`, `< 60 MB` RAM).
- `--mc-samples N` — Haar-$SU(3)$ sample count in default mode (default `50000`).
- `--fast` — clearly marked non-certifying smoke check.

**Integrity Note:** The **published archive SHA-256** is the root cryptographic integrity anchor for this deposit (since anyone editing a local copy could also modify `scripts/verify_bundle.py`); internal `SHA256SUMS.txt`, structured table parity, exact axiom-set equality, and pinned canonical kernel `Expr` SHA-256 checks (`6/6` target types + `58/58` local helpers) guard against accidental drift, statement weakening, and helper-body mutation.

### Independent Rust Reproduction of `c(6)..c(21)`

```bash
rustc -O rust/dfs_c21_probe.rs -o /tmp/dfs_c21_probe
/tmp/dfs_c21_probe --mode sym-b2 --max-np 21
/tmp/dfs_c21_probe --mode mrv --max-np 21 --detail 21
```

## Bundle Contents (`12` Files)

- `MANUSCRIPT.md` — Complete monograph (Retraction & v1 Safety Audit, Exact `c(21) = 796,719`, Non-Abelian 6-Staple Commutator & Exact Adjoint-Isometry Equivalence Theorem, Clean-Room MC Audit, Litmus & `KILLED` Obstructions, 6-Theorem Formal-to-Informal Bridge, and `21` primary references).
- `README.md` — This overview and offline verification guide.
- `LICENSE-CC-BY-4.0.txt` — Creative Commons Attribution 4.0 International license text.
- `data/c21_and_litmus_cert.json` — Dual-mode exact `c(6)..c(21)` counts (`c(21) = 796,719`), full `93`-class `c(21)` MRV breakdown, 4D $U(1)$ consistency, 2-link $SU(2)$ $Q_8$ frustration, and `KILLED` MILP / `SU(2) @ 0.5330` diagnostics.
- `data/commutator_obstruction_cert.json` — Exact zero-MC 2D Weyl 6-staple commutator witness, deterministic 2-holonomy Haar-MC/FD witness, 2,000-draw general-$E$ probe, and explicit retraction / v1 safety lineage.
- `data/cleanroom_mc_cov_fix_cert.json` — 2,500,000-sample clean-room Haar-$SU(3)$ MC across `10` adversarial configurations at `0.7270`, exact 2D Weyl quadrature, and corrected `Cov_LL`/`Cov_LR` 4-pt central FD audit.
- `lean/YMC21ObstructionsV1.lean` — Standalone zero-Mathlib Lean `4.34.1` module (`117` constants, `6/6` all-quantified targets at `trustLevel = 0`, `0 Classical.choice`, `0` warnings).
- `lean/YMC21ObstructionsV1_planted_fail.lean` — Six planted false Lean propositions importing `YMC21ObstructionsV1` (`6/6` genuinely refuted by kernel `decide`).
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` kernel-replay verifier (`--emit-canonical`, B3+ target and local-helper canonical `Expr` serialization).
- `rust/dfs_c21_probe.rs` — Streaming `< 60 MB` RAM multi-threaded Rust 4D rooted minimum-edge-degree-2 plaquette-complex DFS (`mrv`, `min`, `sym-b2` through $n_P = 21$).
- `scripts/verify_bundle.py` — Hardened zero-`assert`, zero-write standalone offline verifier (zero-install `--exact-stdlib` + default live Haar MC/FD & HiGHS MILP + `10/10` isolated planted Python controls + pinned Lean `4.34.1` B3+/B4+).
- `SHA256SUMS.txt` — Exact SHA-256 digests of the `11` sealed payload files above.
