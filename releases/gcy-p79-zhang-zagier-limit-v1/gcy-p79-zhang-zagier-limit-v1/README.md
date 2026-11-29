# Unconditional Off-Circle Support Reduction, Certified Five-Polynomial Ceiling Below 1/4, and Sublevel Capacity Threshold for the Zhang-Zagier Height Essential Minimum

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p79-zhang-zagier-limit-v1`
- **Companion Deposit:** Continues `gcy-p77-zhang-zagier-82a-v1` (`https://doi.org/10.5281/zenodo.24638084`)
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p79-zhang-zagier-limit-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `11R06` (Primary); `11G50`, `31A15`, `65G20`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p79-zhang-zagier-limit-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`13` sealed payload files plus `SHA256SUMS.txt`, `14` files total across `3` directories `data/`, `lean/`, `scripts/`) and verified by `scripts/verify_bundle.py`.

## Lead Results and Explicit Evidence Boundaries

This companion specialist paper extends `gcy-p77-zhang-zagier-82a-v1` (`10.5281/zenodo.24638084`, which certified $C_{82a} \ge 999{,}329/4{,}000{,}000 = 0.24983225$ and an independent PR-#330-free upper bound $0.253383$) on the essential minimum $C_{82a} := \liminf_{\alpha \in \overline{\mathbb{Q}}\setminus\{0,1\}} (h(\alpha) + h(1 - \alpha))$ of the Zhang-Zagier height. For full upper-bound honesty, the companion upper bound `0.253383` in `gcy-p77` (`10.5281/zenodo.24638084`) is **not claimed to be the best known**: live open PR `#330` on `teorth/optimizationproblems` (`0.2519694759*`, as of 20 Nov 2026) remains strictly tighter on the upper side.

Our two **lead results** are:

1. **Unconditional 2D Off-Circle Support Reduction and Growing-Basis Equivalence (`MANUSCRIPT.md` Section 2; `PAPER PROOF (UNREFEREED)` + `COMPUTED (256-bit FLINT/Arb)` + `PROVED` Lean arithmetic/algebraic guard core):** Closes all four conditional hypotheses of `gcy-p77` Proposition 4.1 unconditionally for every finite list $Q_1, \dots, Q_m \in \mathbb{Z}[w]$ ($m \ge 0$): global primal existence inside an explicit disk $K_{R_*}$, exact finite-dimensional Slater strong duality with dual reference measure equal to $\mu^*$, an unconditional strict degree budget $B^* \le 1 - \frac{I(\nu_0)}{2\log 2} \le 0.883478590017 < 0.8835 < 1$ (with Arb-certified $I(\nu_0) = \frac{3\sqrt{3}}{8\pi} L(2, \chi_{-3}) \in [0.16153297360953, 0.16153297360987]$), forcing algebraic-integer dominance $l^* = 0$ and strict positivity $L^* > 0$, uniqueness of $\mu^*$, and exact support containment $\operatorname{supp}(\mu^*) \subseteq \mathbb{T} \cup (1 - \mathbb{T})$. Taking all of $\mathbb{Z}[w]$ yields $V_{\mathbb{T}\cup(1-\mathbb{T})}(\mathbb{Z}[w]) = V_{\mathbb{C}}(\mathbb{Z}[w]) = V_{\mathrm{LP}}(\mathbb{Z}[z]) = C_{82a}$ via `[BMQS]` (`arXiv:2601.18978`).
2. **256-Bit FLINT/Arb Certified Continuous Five-Polynomial Ceiling Below `1/4` and Effective $w$-Plane Obstruction (`MANUSCRIPT.md` Section 3; `COMPUTED (256-bit FLINT/Arb)` + `PAPER PROOF (UNREFEREED)` + `PROVED` Lean full-bin structural and ordering core):** An explicit `150`-bin `6`-arc rational primal measure $\tilde{\mu}_5$ (`data/primal_5poly_arc_cert.json`) certifies $999{,}329/4{,}000{,}000 = 0.24983225 < V_5 \le 0.249834913651 < 249{,}835/1{,}000{,}000 < 1/4$ (and an explicit `96`-bin measure $\tilde{\mu}_0$ in `data/primal_0poly_cert.json` certifies pure-energy $V_0 \le 0.199852567249 < 0.20$), proving unconditionally that no $K = \infty$ refinement of $\{Q_1, \dots, Q_5\}$ can reach `0.249835` or `1/4` without a sixth violating polynomial. Pushing the measure to the $w$-plane with a uniform-disk mollifier drops $Q(1/4) \neq 0$, improves $-2C$ to $\log(\frac{4}{3} C_{\tilde{\tau}} d) + \frac{5}{4}$, and yields globally Arb-certified $C_{\tilde{\tau}} \le 1.6255113059 < 1.6256$ for $d \ge 4$.

**Supporting Sections (`MANUSCRIPT.md` Sections 4–5):** Section 4 establishes exact closed-form Möbius lune capacities ($\operatorname{cap}(E_0) = \frac{3\sqrt{3}}{8}$, $\operatorname{cap}(\mathbb{T} \cup (1 - \mathbb{T})) = \frac{3\sqrt{3}}{4}$, $\operatorname{cap}(w(E_H)) = \operatorname{cap}(E_H)^2$) and a 256-bit Arb-certified `8.08`-digit capacity-1 threshold $H_{\mathrm{cap}} \in [0.3263959853, 0.3263959937]$ strictly above `1/4` ($\operatorname{cap}(E_{1/4}) \approx 0.913565 < 1$) and PR `#330`, clarifying the exact distinction between the Fekete–Szegő max-conjugate threshold $H_{\mathrm{cap}}$ and the average-height essential minimum $C_{82a}$ targeted by Smith (`Ann. of Math. 2024`, `arXiv:2111.12660`) and `[BMQS]` (`arXiv:2601.18978`). Using an explicit `150`-bin `6`-arc rational primal measure $\tilde{\mu}_5$ (`data/primal_5poly_arc_cert.json`) certifying $V_5 \le 0.249834913651 < 249{,}835/1{,}000{,}000 < 1/4$, our structured negative cut search across `44,829` candidates through degree `160` (`43,483` explicitly itemized in `data/prong_d_cut_hunt_results.json` plus `235` cyclotomic irreducibles for $n \le 300$ and `1,111` deep-well factored candidates) validated its sensitivity via positive-control recovery of $Q_5$ at `-0.08588049` and found `0` new violating polynomials below `-10^{-7}`.

### Trust Boundary Summary

- **`PROVED` (Standalone Zero-Mathlib Lean `4.34.1`):** `lean/ZhangZagierLimitCertified.lean` (`117` kernel constants, `15/15` pinned target theorems [`6 []`, `4 [propext]`, `5 [Quot.sound, propext]`], `73/73` pinned local helper definitions, `trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `10/10` planted Lean controls refuted by kernel `decide`). Covers scaled-complex symmetries, elementary arithmetic guard lemmas, full-bin structural validity of `primal_5poly_arc_cert.json` (`150` bins) and `primal_0poly_cert.json` (`96` bins), and exact rational ordering on **input rational literals** whose analytic bounds are certified by Python/Arb (not proved analytically inside Lean).
- **`COMPUTED` (Pure-Python Stdlib & 256-Bit FLINT/Arb):** `--exact-stdlib --skip-lean` runs with zero third-party packages (`160`-bit pure-stdlib $I(\nu_0)$ and $B_{\max}$ certification, all `212/212` Lightning interior-pole checks, exact primal bin structural checks, verbatim Lean-to-JSON integer parity, receipt outward-rounding checks, prose/citation parity, and `10/10` planted Python stdlib controls). Full default mode adds live 256-bit FLINT/Arb replay of all `7` Prong A/B/C certifications (including the `5,653`-pair global Schur check) plus `6` Arb planted numerical controls (`16/16` planted Python total) and standalone Lean `4.34.1` B3+/B4+ verification.
- **`PAPER PROOF (UNREFEREED)` + `CONDITIONAL` on `CITED`:** Complete written analytic proofs of Theorems A1, A2, Corollary A3, Theorem B2, Theorem C1, and $\operatorname{cap}(\overline{\Omega_-}) \le 1$ in `MANUSCRIPT.md` Sections 2–4.
- **Strictly `OPEN` Walls:** Breaking `1/4 = 0.25` from below for $C_{82a}$ (or discovering a sixth violating polynomial), improving the upper bound below open PR `#330` (`0.2519694759*`, as of 20 Nov 2026), full analytic Lean formalization, and external specialist journal peer review all remain strictly `OPEN`.

## Bundle Contents (14 Files, 3 Directories)

- `MANUSCRIPT.md`: Complete specialist manuscript (Sections 1–8) with Evidence Taxonomy, Root Cryptographic Integrity Anchor, Formal-to-Informal Bridge, complete proofs of Theorems A1–A2, B1–B2, C1–C2, Prong D search ledger, prediction accounting, Lean/verifier summary, and `15` verified references.
- `README.md`: Overview, lead results, trust boundary summary, scope walls, and offline verification commands.
- `LICENSE-CC-BY-4.0.txt`: Creative Commons Attribution 4.0 International license text.
- `SHA256SUMS.txt`: Exact SHA-256 digests of the `13` sealed payload files.
- `data/primal_5poly_arc_cert.json`: Explicit `150`-bin `6`-arc rational primal measure certifying $V_5 \le 0.249834913651 < 249{,}835/1{,}000{,}000 < 1/4$.
- `data/primal_0poly_cert.json`: Explicit `96`-bin rational primal measure certifying pure-energy $V_0 \le 0.199852567249 < 0.20$.
- `data/prong_b_anatomy.json`: Equilibrium hierarchy $V_0 \dots V_5$, `6`-arc anatomy of $\mu_5^*$ ($N = 1600$), support capacities, and $\Omega_-$ scan.
- `data/prong_c_lightning_certificates.json`: Frozen Lightning Laplace rational-pole certificates ($H_{\mathrm{lo}}$, $H_{\mathrm{hi}}$, $H = 1/4$, $H = \text{PR \#330}$) and landmark capacity curve table.
- `data/prong_d_cut_hunt_results.json`: Prong D cut-search ledger (positive-control recovery of $Q_5$, candidate counts, top-25 smallest non-active irreducibles, `65`-poly cumulative QP check).
- `data/arb_certification_receipt.json`: Strictly outward-rounded 256-bit FLINT/Arb certification receipt checked field-by-field by `scripts/verify_bundle.py`.
- `lean/ZhangZagierLimitCertified.lean`: Standalone zero-Mathlib Lean `4.34.1` module (`117` constants, `15` pinned targets, `73` pinned local helper definitions, `0 Classical.choice`).
- `lean/CheckReplay.lean`: `trustLevel = 0` kernel-replay and canonical `(levelParams, Expr)` serializer.
- `lean/ZhangZagierLimitCertified_planted_fail.lean`: `10` planted Lean negative controls individually refuted by kernel `decide`.
- `scripts/verify_bundle.py`: Zero-assert offline verifier (Stages 0–6, supporting `--exact-stdlib`, `--skip-lean`, `--only-lean`, `--lean`; writes `0` bytes inside unpacked directory).

## Offline Verification Commands

From inside the unpacked `gcy-p79-zhang-zagier-limit-v1/` directory (writes `0` bytes inside the unpacked directory; works on read-only permissions):

```bash
# Zero-install pure-Python 3 stdlib replay (NO third-party packages required):
# Manifest & SHA256SUMS, 160-bit stdlib I(nu_0) & B_max, all 212 Lightning interior-pole checks,
# exact primal bin structural invariants, verbatim Lean-to-JSON parity, receipt outward checks,
# prose/citation parity, and 10/10 planted Python stdlib negative controls
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-4 (pure stdlib) + Stage 5 (all 7 live 256-bit FLINT/Arb
# global certifications + 5,653-pair global Schur check + 6 Arb planted controls -> 16/16 planted Python)
# + Stage 6 (standalone Lean 4.34.1 B3+/B4+ kernel replay + 10/10 planted Lean refutations)
python -B -O -I scripts/verify_bundle.py

# Full Python (stdlib + live 256-bit FLINT/Arb), skipping Lean
python -B -O -I scripts/verify_bundle.py --skip-lean

# Lean 4.34.1 B3+/B4+ stages only (fails closed on invalid --lean path)
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
