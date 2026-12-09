# Guth-Maynard Stage 5 Branch R4: Continuous Sigma-Interval Closure, Unconditional k=3 Threshold-Splitting, and Explicit Crossover Thresholds

- **Bundle ID:** `gcy-p93-gm-stage5-r4-v1` (`version: 1.0.0`, GCY Standard `gcy-standard/2026`)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **License:** CC BY 4.0 (`LICENSE`)
- **Cryptographic Integrity Anchor:** The published archive `SHA-256` digest is the root cryptographic integrity anchor for this deposit; `SHA256SUMS.txt` and `scripts/verify_bundle.py` verify every member 1-to-1 before copying checked bytes to a temporary workspace.

## Summary of Scope and Evidence Labels

- **`PROVED`:** Analytic convexity reduction on `[7/10, 8/10]`, `k=3` Threshold-Splitting, heuristic-free `C_mid` envelope and all-$T \ge 10^{1,413,251}$ monotonicity, plus `26` Lean `4.34.1` algebraic/combinatorial/convexity/overlap theorems (`lean/GmStage5R4V2Checker.lean`).
- **`COMPUTED (arb)`:** `256`-bit `flint.arb` adaptive $\sigma$-cover upper bounds (`T_sliver = 10^{1,413,240.104}` / `ceil = 1,413,241` for $|b_n| \le \tfrac{1}{2} d_2(n)$; `10^{420,324.5361}` / `ceil = 420,325` for $|b_n| \le 1$; `comp1a` `264,301.6755` / `ceil = 264,302`), $\sigma = 3/4$ crossover ceilings, `C_mid / (log T)^{250} <= 1.9311995e-420`, and $\lceil \log_{10}(\log x_0) \rceil$ thresholds (`21`, `24`), pinned deterministically in `data/stage5_r4_v2_verified.json` (`SHA-256`: `d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39`).
- **`CITED` / `CONDITIONAL`:** Guth-Maynard (`arXiv:2405.20552`) Terms 0-4 `lmm:SpectralBound` (`||a||_2^2`) and Terms 5-7 `lmm:Energy1`, Ingham/KLN (`arXiv:2507.15184`), Bellotti (`arXiv:2402.04272`, `arXiv:2405.12545`), Cully-Hugill-Johnston (`arXiv:2111.10001`), Platt-Trudgian (2021), Trudgian (2014), Heath-Brown (1979), Ingham (1940), Huxley (1972). `TrackB_core_k2` and `TrackB_full_uncond` are explicitly `CONDITIONAL` on the open `k=2` `L^2-Energy1` hypothesis.
- **`OPEN`:** Obtaining `thrm:LargeValues` at `k=2` under $\ell^2$ normalization alone (`arXiv:2405.20552` `L280`; `TrackB_k2_sup_uncond` yields $\log_{10} N = 2.103167773 \times 10^{12} > 1.745863817 \times 10^{12}$ at $\exp(6.7 \times 10^{12})$), explicit `[HB]` ($B > |T|^{1/2}$), `[Hu]`, and `[J]` constants, and external peer review. Nothing in this deposit establishes or refutes the Riemann Hypothesis.

## Quickstart Offline Verification

From inside the unpacked `gcy-p93-gm-stage5-r4-v1/` directory (writes `0` bytes inside the bundle directory):

```bash
# 1. Verify file manifest
sha256sum -c SHA256SUMS.txt

# 2. Full verification (requires Python 3, python-flint >= 0.9.0, and Lean 4.34.1)
python3 -B -O -I scripts/verify_bundle.py

# 3. Alternative modes
python3 -B -O -I scripts/verify_bundle.py --skip-lean       # Python + full 256-bit arb + 6 planted faults (no Lean)
python3 -B -O -I scripts/verify_bundle.py --exact-stdlib    # Pure Python 3 stdlib checks + Lean 4.34.1 (no python-flint)
python3 -B -O -I scripts/verify_bundle.py --lean /path/to/lean
```

Note on environment capabilities: Stage 3 (`scripts/verify_gm_stage5_r4_v2.py` full `256`-bit `flint.arb` replay and `6/6` planted `arb` faults) requires `python-flint >= 0.9.0`. In environments without `python-flint` (such as a bare stdlib Python 3 container), `--exact-stdlib` runs Stage 0 manifest/temp-copy isolation, Stage 1 AST zero-assert and hygiene checks, Stage 2 pure-stdlib JSON/SHA-256 and exact integer/rational cross-checks, Stage 4 Lean `4.34.1` kernel replay, and Stage 5 zero-write enforcement.

### Direct Lean `4.34.1` Replay (in a temporary copy of `lean/`)

```bash
lake build -- -DwarningAsError=true
lake env leanchecker VerifyAll
lake env lean -DwarningAsError=true VerifyAll.lean
lake env lean PlantedFault.lean   # Expected exit code: 1
```

## Bundle Contents

| Path | Role |
|---|---|
| `MANUSCRIPT.md` | Complete technical note, evidence labels, Formal-to-Informal Bridge table, `OPEN` walls, and planted controls |
| `README.md` | Verification instructions, environment notes, and file inventory |
| `CITATION.cff` | Structured citation metadata (`author: Sonny`, `CC-BY-4.0`) |
| `LICENSE` | Creative Commons Attribution 4.0 International (`CC BY 4.0`) |
| `RELEASE-CHECKLIST.md` | Recorded fresh-extraction logs, wall-clock timings, and Lean replay ledger |
| `SHA256SUMS.txt` | Sorted lowercase SHA-256 manifest covering all payload files 1-to-1 |
| `data/stage5_r4_v2_verified.json` | Deterministic `256`-bit `flint.arb` verified JSON ledger (`SHA-256`: `d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39`) |
| `scripts/verify_gm_stage5_r4_v2.py` | Full `256`-bit `flint.arb` verifier and `6`-fault negative control suite (`SHA-256`: `3bb1dcff7d453549dc8bd8fe1aa25b1fb44cab7c7ea003b1f6b514cb34c6aca5`) |
| `scripts/verify_bundle.py` | Stage 0 manifest-checked temporary-copy runner (`0` AST `assert`, `zero_write=True`) |
| `lean/GmStage5R4V2Checker.lean` | Zero-Mathlib Lean `4.34.1` algebraic/convexity/overlap checker (`27` declarations) |
| `lean/VerifyAll.lean` | `#print axioms` audit target for all `27` Lean declarations |
| `lean/PlantedFault.lean` | Lean planted negative control (expected `exit 1`) |
| `lean/lakefile.toml` | Standalone Lean package configuration (`warningAsError = true`) |
| `lean/lean-toolchain` | Pinned Lean toolchain (`leanprover/lean4:v4.34.1`) |
