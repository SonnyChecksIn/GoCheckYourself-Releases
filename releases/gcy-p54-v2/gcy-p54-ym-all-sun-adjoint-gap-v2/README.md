# All-$SU(N)$ Shared-Link Adjoint Hopping Suppression, Dual-Normalization Kogut–Susskind Mass-Gap Bounds ($\mathbb{Z}^2, \mathbb{Z}^3$), and Exact $2\times 2$ Spin-Network Diagonalization

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p54-ym-all-sun-adjoint-gap-v2` (Version `2.0.0`, `2026-11-26`, `GCY-1` Standard)
- **Verification Summary:** Standalone zero-Mathlib Lean 4.34.1 (`trustLevel = 0`, `5/5` target theorems strictly `axioms = []`, `0` `Classical.choice`, `0` unfinished proofs, `0` warnings; `1/1` planted Lean control rejected) + Python exact-rational and sparse spin-network verification suite (`8/8` real planted negative controls rejected at exact labeled checks; zero `assert` statements, safe under both `python -I` and `python -O -I`).

## Evidence Boundary Summary

- **`PROVED` (Lean 4.34.1 kernel, `axioms = []`):** Exact all-$N \ge 2$ shared-link probability partition and Casimir ratio $> 2$, exact $O(N^4)$/$O(N^3)$ Schrieffer–Wolff cancellations $A(N)$ and $B(N)$, bare-$g$ monotonicity $S_{\mathrm{adj}}(N+1) > S_{\mathrm{adj}}(N)$ and floor $\ge 42$, canonical equal-$g_{\mathrm{phys}}$ dominance $S_{\mathrm{adj}}^{\mathrm{canon}}(N) > 1$ and $S_{C=+1}^{\mathrm{canon}}(N) > 3$ for every $N \ge 3$, signed `Int` Gershgorin degree floor, $\mathbb{Z}^2$/$\mathbb{Z}^3$ 2nd-order SW band signs and ratios, exact bare-$g$ rational algebra of the illustrative benchmark proxy model ($C_d = 48 M_d$, not rigorous lower bounds on the true Kogut–Susskind gap), and constructive positivity of every illustrative benchmark proxy threshold ($g_{\mathrm{proxy}} > 0$) alongside the qualitative cited stability threshold $c_*(d) > 0$.
- **`DERIVED` (self-contained analytic proofs in `YM-ALL-SUN-ADJOINT-GAP.md` §1–§3):** Haar projection split, quadratic Casimir formulas, 2nd-order Schrieffer–Wolff matrix elements (including the `1/4` factor for $N \ge 3$), exact bare-$g$ $\leftrightarrow$ canonical $H_{\mathrm{KS}}$ dictionary, plaquette operator norms $J(N, g) = \|V_p^{\mathrm{off}}\|_{\mathrm{op}}$, $C_d$-independence of relative threshold ratios, and the 1-line gauge-invariance reduction from $\bigotimes_e L^2(G)$ ($\Delta_0^{\mathrm{link}} = \Delta_0 / 4$) to $\mathcal{H}_{\mathrm{phys}}$.
- **`COMPUTED` (`scripts/verify_ym_adjoint_gap_suite.py`):** Exact rational tables ($N = 2..100$), Wigner-$6j$ checks, dual-normalization audit, illustrative benchmark proxy tables, finite-lattice `1x1`–`2x2` exact sparse spin-network diagonalization (`dim = 3745`, 4-valent central vertex intertwiner $i_c$, `max |[W_a, W_b]|_int = 4.441e-16`, $U(1)$ `2x2` converged at $m_{\max} = 5$ at bare $g = 0.7$, equal-$g_{\mathrm{phys}} = 1.1773$ sign reversal to `-6.29%`), and `8/8` real planted negative controls rejected at exact labeled checks.
- **`CITED`:** Published strong-coupling and lattice stability literature (`13` verified journal/arXiv references with DOIs in `YM-ALL-SUN-ADJOINT-GAP.md`, specifically crediting Yarotsky [7] for unbounded $H_E$ on periodic cubic $\bigotimes_e L^2(G)$ alongside unbounded Lie–Schwinger companion [13] and Euclidean classic Osterwalder–Seiler [12], cleanly separated from finite-dimensional / bounded-interaction theorems [4, 8, 10, 11]).
- **`OPEN`:** Extending uniform-in-volume Kogut–Susskind mass gaps down to the weak-coupling continuum limit $g \to 0$ on infinite $\mathbb{Z}^2, \mathbb{Z}^3, \mathbb{Z}^4$ (Jaffe–Witten 2000).

## Dual-Normalization Clarification Note (`v2`)

> **Normalization Convention Note.** The bare-$g$ parameterization in `YM-ALL-SUN-ADJOINT-GAP.md` (§1) equates the linearized speed of light $c_{\mathrm{light}} = \sqrt{\alpha\gamma} = \sqrt{2}$ in $H = \frac{\alpha}{2}\sum_{e,a}(E_e^a)^2 + \frac{\gamma}{2}\sum_{p,a}(\tilde{F}_p^a)^2 + O(\tilde{F}^4)$ (standard canonical $T^a$-generators with $\operatorname{Tr}(T^a T^b) = \frac{1}{2}\delta^{ab}$), giving $g_{\mathrm{phys}, U(1)} = 2^{-1/4} g$ ($\gamma/\alpha = 2/g^4$) for $U(1)$ and $g_{\mathrm{phys}, SU(N)} = 8^{1/4} g$ ($\gamma/\alpha = 1/(8 g^4)$) for $SU(N)$ ($N \ge 2$). Every single-$SU(N)$ result is identical up to exact rescaling $H_{\mathrm{KS}}(g_{\mathrm{phys}}) = H_{\mathrm{bare}}(g_{\mathrm{phys}}/8^{1/4})/\sqrt{2}$, while equal-bare-$g$ $SU(N)/U(1)$ ratios carry an exact factor of $16^k$ at perturbation order $k$ (`256` at 2nd order) and $16^{1/4} = 2$ in coupling thresholds relative to canonical equal-$g_{\mathrm{phys}}$ Kogut–Susskind normalization ($\gamma/\alpha = g_{\mathrm{phys}}^{-4}$). Under canonical equal-$g_{\mathrm{phys}}$ comparison, qualitative strong-coupling stability (`Theorem B`, rescaled via $g_{\mathrm{phys}}^* = 8^{1/4} g_{\mathrm{bare}}^*$), the strictly positive $\mathbb{Z}^2$ 2nd-order $SU(2)$ band shift ($+\frac{24}{35 g_{\mathrm{phys}}^6} > 0$ vs. $-\frac{5}{24 g_{\mathrm{phys}}^6} < 0$ for $U(1)$), and strict $O(N^4)$ bandwidth suppression for every $N \ge 3$ remain intact (`SU(3)`: `34/27 = 1.2593x` pure adjoint, `34/11 = 3.0909x` $C = +1$), whereas at $N = 2$ the equal-$g_{\mathrm{phys}}$ 2nd-order relative bandwidth ratio becomes `21/128 = 0.1641x`, order-1 $J/\Delta_0$ threshold ratios rescale by $2\times$ (`0.7598 -> 1.5197`), and the finite-lattice `2x2` connectivity lift at $g_{\mathrm{phys}} = 1.1773$ reverses sign from `+19.40%` (bare-$g$) to `-6.29%` (while intrinsic $SU(2)$ excited-state weights `35.79%` $s_{ab} \ge 1$ and `18.26%` $i_c \ge 1$ are convention-independent).

## One-Command End-to-End Verification

Requires Python 3 (with `numpy` and `scipy` for exact sparse `2x2` spin-network diagonalization) and standalone Lean 4.34.1 (zero Mathlib). From inside the unzipped `gcy-p54-ym-all-sun-adjoint-gap-v2/` root, run:

```bash
python -I scripts/verify_bundle.py
```

*(Also safe under `python -O -I scripts/verify_bundle.py`: zero `assert` statements are used. Pass `--lean /path/to/lean` to specify the Lean 4.34.1 binary explicitly, or `--skip-lean` to run manifest, SHA-256, and Python checks only.)*

This executes:
1. Exact on-disk manifest check (`9` expected files, `0` unexpected files) and `SHA256SUMS.txt` integrity verification over all `7` sealed manuscript, Lean, and script files.
2. `scripts/verify_ym_adjoint_gap_suite.py` (`YM_ALL_SUN_ADJOINT_UNIFORM_GAP_SUITE_ALL_PASS`), confirming all exact rational identities (`Theorem A`, dual-normalization dictionary, `Theorem B` SW2 bands and illustrative proxy algebra), exact finite-lattice spin-network diagonalization (`Theorem C`: `1x1`, `1x2`, `1x3`, and `2x2` with 4-valent central vertex intertwiner $i_c$, `max |[W_a, W_b]|_int = 4.441e-16`, converged $U(1)$ $m_{\max} = 5$ at $g = 0.7$, and equal-$g_{\mathrm{phys}} = 1.1773$ sign reversal), and `8/8` real planted negative controls (`NC1`–`NC8`) rejected at exact labeled checks.
3. Lean `4.34.1` version check, standalone zero-Mathlib compilation of `lean/YMAllSUNAdjointUniformGap.lean` (`0` errors, `0` warnings, `0` unfinished proofs), and `lean/CheckReplay.lean` kernel replay at `trustLevel = 0` (`5/5` target theorems strictly `axioms = []`, `0` `Classical.choice`).
4. Genuine kernel proof rejection (`EXIT = 1`) of `lean/YMAllSUNAdjointUniformGap_planted_fail.lean`.

## Bundle Contents (`9` Files)

- `YM-ALL-SUN-ADJOINT-GAP.md` — Complete self-contained manuscript (`Theorems A–D`, dual-normalization bare-$g$ vs. canonical equal-$g_{\mathrm{phys}}$ tables, evidence boundary table, `13` verified published references with DOIs).
- `README.md` — This overview and verification guide.
- `lean/YMAllSUNAdjointUniformGap.lean` — Standalone zero-Mathlib Lean 4.34.1 proof module (`5` target theorems, strictly `axioms = []`).
- `lean/YMAllSUNAdjointUniformGap_planted_fail.lean` — Planted Lean negative control importing `YMAllSUNAdjointUniformGap` (must fail compilation).
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` anti-spoofing kernel replay verifier.
- `scripts/verify_ym_adjoint_gap_suite.py` — Reproducible symbolic, dual-normalization, exact finite-lattice spin-network (`1x1`–`2x2`), and `8`-control verification script.
- `scripts/verify_bundle.py` — Hardened end-to-end standalone bundle verifier (zero `assert`s; manifest + SHA-256 + Python + Lean `4.34.1`).
- `SHA256SUMS.txt` — SHA-256 digests of the `7` sealed files above.
- `VERIFY-RECEIPT.txt` — Timestamped fresh-unzip verification receipt.
