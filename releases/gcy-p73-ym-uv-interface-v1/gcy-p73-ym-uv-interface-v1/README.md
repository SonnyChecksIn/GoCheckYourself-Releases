# Four-Dimensional Yang–Mills Continuum-UV Interface: HasExcitations Structural Bridge, Direct-Action Crossover Collapse, Frustrated SU(2) Collar Zero Modes, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p73-ym-uv-interface-v1` (Version `1.0.0`, `2026-11-28`, `GCY-2` Standard)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

## Main Result & Scope Summary

- **`HasExcitations` ($m < \infty$) Structural Bridge (`PROVED` / `CITED` / `CONDITIONAL`):** Note upfront that $m < \infty$ (non-trivial spectrum, $P_{E > 0} \ne 0$) is the easy direction excluding only a trivial 1D vacuum; the Millennium mass-gap question requires $m > 0$, which remains strictly **`OPEN`**. Maps all `8` adapter signatures and traces all `3` analytic/measure-theoretic `AbstractP7Certificate` fields (`short_distance_lb`, `unique_heat_collapse`, `line_trace_constant`) onto pinned declarations in `https://github.com/yang-mills-group/OpenAI-YM-20261028` at git commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464` (`CITED` upstream — not re-compiled or audited here; Mathlib adapter compilation remains `CONDITIONAL` on Mathlib). Proves the dependent transport bridge (`axioms = []`), intertwiner collapse and 1D vacuum factorization (`[propext]`), conditional `AbstractP7Certificate -> ¬(P_W ≡ 0)` implication, and a toy $\mathbb{N}$-valued cutoff lemma in standalone zero-Mathlib Lean `4.34.1`, alongside 95-digit `Decimal` evaluation of the asymptotic coefficient `3 dim(g) / pi^4` (`0.09239384` for $SU(2)$, `0.24638357` for $SU(3)$, `0.46196920` for $SU(4)$).
- **Large-Field Crossover Barrier ($\alpha = 1/5$) and Direct-Action Collapse ($\alpha = 2$) (`PROVED` / `COMPUTED`):** Proves the hard algebraic barrier $u \le 5 \Rightarrow \hat{\beta} > \exp(e^5) = 10^{64.4550}$ under literal `forcedAllowance` ($\alpha = 1/5$) + `Vac.treasury` ($c_{\log} \ge 1$), certifies the honest $D_{\mathrm{tile}}^4 = 81$ baseline (`10^{1073.58}`), literal $SU(2)$ (`c = 16`, `10^{3474.77}`), and literal $SU(3)$ (`c = 36`, `10^{4715.45}`), and proves that restoring the direct physical plaquette action exponent $\alpha = 2$ (plus matched Gaussian determinant cancellation) collapses these crossovers by over `1,070`–`4,710` orders of magnitude down to `409.34` (`838` $L = 3$ RG steps), `5,885.59` ($SU(2)$, `14,255` steps), `15,004.58` ($SU(3)$, `16,224` steps), and `63.84` ($D = 1$, matched Gaussian, 4D animal `1/20`), meeting direct fixed-threshold ($\tau = 0.50$) 4D $SU(2)$ Osterwalder–Seiler RP Chessboard thresholds (`120.3884 / 86.6683 / 67.7565 / 55.5068` 1-orient, `86.6683 / 64.0990 / 51.4298 / 43.2177` $2^4$-block, `2.169x` entropy reduction, `data/lf2_crossover_cert.json` SHA-256 `9e8b0d5a483a8f22bfe4dac21fc543ad1eb8183b1cd6bddc911086a9d0cb98c0`).
- **Quenched Collars, Axial-Tree Gauge Fixing, and Frustrated $SU(2)$ $S^2$ Obstruction (`PROVED` / `COMPUTED`):** Proves chemical-distance subadditivity (`axioms = []`), unified island-exit entropy percolation (`p < 1/4096`), Conditional Kotecký–Preiss mixed-boundary dominance, smooth-collar Markov factorization, 4D inward-pocket stability threshold $\kappa_{\mathrm{crit}}(n_{\mathrm{bad}}) = \max(0, 2 n_{\mathrm{bad}} - 6)$, and the exact completing-the-square identity $E_{\min}(\kappa) = 2\kappa - \kappa^2/2$ for frustrated 2-link $SU(2)$ shared rough plaquettes, where the global minimum set $\{u_1 + u_2 = \kappa I\}$ forms the $S^2$ orbit of global conjugation symmetry (making `Q.halo` absorption one sufficient remedy alongside collective-coordinate or gauge-orbit treatments). Pure-Python stdlib replay (`data/lf1_collar_and_gauge_cert.json` SHA-256 `eef793d29465ec0d340ea3a210874a7d89dc7a422c0a7a266abab6e3984f9d3f`) verifies 2D $U(1)$ axial spanning-tree gauge fixing (`32/72`, `72/162`, `128/288` unfixed zero modes reduced to `0` fixed zero modes with certified $LDL^T$ lower bound $\lambda_{\min} \ge 0.11215$, computed `0.112158` / `0.115804` / `0.112158`), nonlinear cosine $O(1/\beta)$ convergence to `0.25`, 180-digit `Decimal` `Z_2` and `Q_8` collars down to `2.12e-139`, unbuffered pocket flipping (`E[cos] = -0.9458`) vs halo recovery (`alpha = 1.9939`), and Model B's continuous 2D $S^2$ Goldstone zero-mode manifold (`[3, 2, 2, 3, 0]` zero modes for $\kappa \in \{0, 0.5, 1, 2, 4\}$).
- **Standalone Zero-Mathlib Lean `4.34.1` Core (`PROVED`):** `lean/YMUvInterfaceCertified.lean` compiles with `-DwarningAsError=true` (`0` errors, `0` warnings) and passes `lean/CheckReplay.lean` at `trustLevel = 0` (`295` local constants, `19/19` pinned canonical `Expr` theorem types, `58/58` pinned transitive local helpers, `0 Classical.choice`, `13` `[propext, Quot.sound]`, `3` `[propext]`, `3` `[]`, `10/10` standalone planted Lean controls refuted by kernel `decide`).
- **Explicit Open Walls (`OPEN`):** The four-dimensional continuum Yang–Mills existence and mass-gap problem ($m > 0$, Jaffe and Witten 2000), the non-perturbative crossover windows `(0.5325, ~55)` ($SU(2)$) and `(0.7230, ~106)` ($SU(3)$), in-repository $\alpha = 2$ realization on $\mu_m$, full uniform multi-link conditional polymer bounds on `Density.real_push`, Mathlib-enabled adapter compilation (`CONDITIONAL`), and external specialist peer review remain strictly **`OPEN`**.

## Cryptographic Integrity Anchor

The published SHA-256 digest of the release zip archive is the **root cryptographic integrity anchor** for this deposit. Verify the downloaded archive SHA-256 against the published Zenodo record before unpacking; once unpacked, `scripts/verify_bundle.py` enforces exact disk manifest parity, `SHA256SUMS.txt` verification across all `9` sealed payload files, pinned SHA-256 verification of both JSON data certificates, manuscript/README/Bridge/Lean-header parity, `12/12` isolated `python -O -I` planted negative controls, and canonical Lean type and helper digest pinning.

## Bundle Contents (`10` Files)

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full mathematical manuscript (Sections 1–6), Claim Taxonomy, Integrity Anchor, Formal-to-Informal Bridge & Non-Goals, proofs, tables, controls, and 13 references |
| `README.md` | Overview, scope boundary, integrity anchor notice, and offline verification commands |
| `LICENSE-CC-BY-4.0.txt` | Creative Commons Attribution 4.0 International license text |
| `data/lf2_crossover_cert.json` | 95-digit `Decimal` crossover tables (Regimes A–E), outward-rounded 4D $SU(2)$ RP Chessboard thresholds, and `HasExcitations` short-distance constants |
| `data/lf1_collar_and_gauge_cert.json` | 2D $U(1)$ axial-tree gauge Hessians, nonlinear cosine response, 180-digit `Z_2`/`Q_8` collars, 4D pocket Hessians & continuous collars, and frustrated $SU(2)$ $S^2$ Goldstone zero-mode certificate |
| `lean/YMUvInterfaceCertified.lean` | Standalone zero-Mathlib Lean `4.34.1` core (`295` constants, `19` target theorems, `0 Classical.choice`) |
| `lean/YMUvInterfaceCertified_planted_fail.lean` | `10` standalone planted Lean negative controls refuted by kernel `decide` |
| `lean/CheckReplay.lean` | Zero-Mathlib `trustLevel = 0` kernel-replay and canonical `Expr` SHA-256 type-and-helper pin verifier (`19` targets, `58` helpers) |
| `scripts/verify_bundle.py` | Pure Python 3 stdlib zero-assert, zero-write offline verifier (Stages 0–5) |
| `SHA256SUMS.txt` | Exact SHA-256 digests of the `9` sealed payload files |

## Offline Verification Commands

Requires Python 3 (standard library only — zero third-party packages) and optionally standalone zero-Mathlib Lean `4.34.1`. Every command writes `0` bytes inside the unpacked `gcy-p73-ym-uv-interface-v1/` folder.

```bash
# Full exact-stdlib + Lean 4.34.1 verification (default)
python -O -I scripts/verify_bundle.py

# Pure-Python exact-stdlib verification only (no Lean installation required)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Standalone Lean 4.34.1 verification only (with integrity and Bridge parity)
python -O -I scripts/verify_bundle.py --only-lean

# Explicit Lean 4.34.1 binary path (works with stripped PATH; fails closed on invalid binary)
python -O -I scripts/verify_bundle.py --lean /path/to/lean
```
