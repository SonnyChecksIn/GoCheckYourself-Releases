# Certified Exact Integer-Lattice Lower Bounds and Machine-Checked Lean 4 Proofs for Heilbronn's Problem in Convex Regions at n = 13 and n = 14

**Author:** Sonny  
**Date:** 2026-11-26 (UTC)  
**Series / Bundle ID:** `GCY-1` (`gcy-p17-heilbronn-convex-13-14-v1`)

## Summary of Machine-Checked Claims

Both witnesses below are formally kernel-checked exact rational lower bounds at integer-lattice scale $D = 10^{12}$, sitting roughly $1.5 \times 10^{-13}$ below the highest public (unformalized) 2026 exact fractions while strictly exceeding the published 2025 benchmarks.

| Size $n$ | Hull $h$ | Triples | Certified Exact Lower Bound (`PROVED`) | 2025 Benchmark (`CITED`) | 2026 Refinements (`CITED`) | Lean 4.34.1 Theorem |
|---:|---:|---:|:---|:---|:---|:---|
| $13$ | $10$ | $286$ | `720521051430937727064259 / 23289789216265858322978277` (`> 0.030937207921`) | `0.030936889034895654` (Novikov/Georgiev 2025; margin `> +3.188865e-7`) | `0.030937207921620639...` (`tejstead/heilbronn-site`, `spiralulam` Aug 2026; within `1.46e-13`) | `HeilbronnConvex1314.heilbronn_convex_13_certified_lb` |
| $14$ | $10$ | $364$ | `499999999996617524357834 / 17962621605267944719434237` (`> 0.027835580517`) | `0.027835571458482138` (Novikov/Georgiev 2025; margin `> +9.058895e-9` vs exact, `> +9.017377e-9` vs rounded `0.0278355715`) | `0.027835580517553683` (`EinsteinArena` Apr 2026, displayed `0.0278355805`) & `0.0278355805175536958...` (`tejstead/heilbronn-site`, `spiralulam` Aug 2026; within `1.77e-13`) | `HeilbronnConvex1314.heilbronn_convex_14_certified_lb` |

*Evidence scope:* All discrete integer-lattice inequalities, hull convexity, positive fan orientation, fan-to-shoelace identity, half-plane containment, exact minimum triangle areas with attainment, and strict rational comparisons are **`PROVED`** in standalone zero-Mathlib Lean `4.34.1` (`trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 warnings`), combined with the elementary real convex-hull reduction proved on paper in `MANUSCRIPT.md` §2. Second-order KKT active-set and reduced-Hessian diagnostics in `MANUSCRIPT.md` §4 are **`COMPUTED`**. Determining the exact values of $\Delta_{\mathrm{conv}}(13)$ and $\Delta_{\mathrm{conv}}(14)$, or surpassing the $2026$ KKT optima, remains **`OPEN`**.

## Bundle Contents (`9` Sealed Files)

- `MANUSCRIPT.md` — Self-contained mathematical write-up, Theorem 2.1 reduction proof, explicit $n = 13$ and $n = 14$ integer coordinate tables, KKT active-set analysis, evidence ledger, and 16 references.
- `README.md` — Bundle overview and one-command verification instructions.
- `certificates/heilbronn_13_14_exact_certificates.json` — Exact integer-lattice witnesses and exact rational fractions (zero floats).
- `lean/HeilbronnConvex1314Certified.lean` — Standalone zero-Mathlib Lean `4.34.1` certification module (`248` constants, `27` target theorems, `0` sorry, `0` warnings, `0` `Classical.choice`, `0` `native_decide`).
- `lean/HeilbronnConvex1314Certified_planted_fail_n13.lean` — Paired $n = 13$ planted negative control claiming `30937207922 / 10^12` (must fail compilation via `decide` refutation).
- `lean/HeilbronnConvex1314Certified_planted_fail_n14.lean` — Paired $n = 14$ planted negative control claiming `27835580518 / 10^12` (must fail compilation via `decide` refutation).
- `lean/CheckReplay.lean` — Anti-spoofing `Lean.Kernel.Environment.replay` checker (`trustLevel = 0`).
- `scripts/verify_bundle.py` — Zero-dependency Python 3 standard library + pinned Lean `4.34.1` verifier (explicit `VerificationError` checks safe under `python -O`, exact `8`-file manifest check, zero-float integer verification, Lean-vs-JSON cross-check, `8/8` real Python planted negative controls, Lean compile, `trustLevel = 0` kernel replay, and `2/2` Lean planted negative controls).
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest over all `8` sealed payload files.

## One-Command Offline Verification

From inside the unzipped `gcy-p17-heilbronn-convex-13-14-v1/` directory:

```bash
python -I scripts/verify_bundle.py
```

Requirements: Python 3.10+ (standard library only) and Lean `4.34.1` (auto-detected from `~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/` or `PATH`, or pass `--lean /path/to/lean`). Expected final line: `ALL_BUNDLE_CHECKS_PASSED` (exit code `0`).
