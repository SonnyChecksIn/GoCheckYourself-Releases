# Certified Nonlinear Upper Bound Below the 2020 Barnard-Steinerberger Barrier for the Autocorrelation Constant C_1c

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p78-autocorrelation-1c-upper-v1`
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p78-autocorrelation-1c-upper-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `42A85` (Primary); `26D10`, `42A82`, `65G20`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p78-autocorrelation-1c-upper-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`9` sealed payload files plus `SHA256SUMS.txt`, `10` files total across `3` directories) and verified by `scripts/verify_bundle.py`.

## Main Result and Explicit Evidence Boundaries

This deposit targets the Barnard-Steinerberger autocorrelation constant $C_{1c}$ (`constants/1c.md` in `teorth/optimizationproblems`), defined over all non-negative $f \in L^1(\mathbb{R})$ with $\int_{\mathbb{R}} f(x)\,dx = 1$ by
$$C_{1c} := \sup_{\substack{f \in L^1(\mathbb{R}),\; f \ge 0 \\ \int_{\mathbb{R}} f = 1}} \min_{0 \le t \le 1} \int_{\mathbb{R}} f(x) f(x+t)\,dx.$$

Our main result (`PROVED` finite algebraic & rational core in Lean `4.34.1` + `COMPUTED` rigorous 160-bit pure-Python stdlib AND 256-bit FLINT/Arb interval certification + `PAPER PROOF (UNREFEREED)` written Steps 0-3 + `CITED` [BS2020, MR2020]) is the strict quantitative upper bound
$$C_{1c} \;\le\; \frac{1{,}643{,}069}{4{,}000{,}000} \;=\; 0.41076725 \;<\; D_0 := \frac{1}{2(1 + \theta_0)} = 0.4107674881894053\dots$$
where $x^* \in (4.4934094579\dots)$ is the unique root of $\sin x - x \cos x = 0$ on $(\pi, 3\pi/2)$ and $\theta_0 := -\sin(x^*)/x^* = 0.2172336282\dots$. This strictly improves the 2020 Barnard-Steinerberger bound $D_0$ (`[BS2020]`, `[MR2020]`) by at least
$$D_0 - \frac{1{,}643{,}069}{4{,}000{,}000} \;\ge\; 2.3818940533767 \times 10^{-7}$$
for **every** non-negative $f \in L^1(\mathbb{R})$ with zero support, boundedness, $L^2$, monotonicity, or smoothness assumptions.

Earlier linear dual test-function arguments on $g = f \star f$ were proved unable to pass $D_0$ (`[MR2020, Thm 4.1]`, `CITED`), and no linear test-measure inequality $\min_{[0,1]} (f \star f) \le \int (f \star f)\,d\nu \le \lambda$ can pass the exact two-component mixture floor $0.4106833868\dots$ (`[Sag2026b]`, `CITED`). We bypass that linear barrier by periodizing $f$ modulo $L_0 = 2\pi / x^*$ onto $\mathbb{T}_{L_0}$, proving quantitative flat-top trapezoid mass concentration ($a \in [4059/10000, 4489/10000]$ via Pass-1 quadratic snapping and Pass-2 Chebyshev core exclusion), and applying a nonlinear rank-1 spike-bulk decomposition $F = F_S + F_B$ with center-of-mass Taylor remainder cancellation and finite-polynomial Fourier Cauchy-Schwarz duality across a contiguous 7-leaf cover (`data/cert_1c_upper_nonlinear.json`, 11.61 KiB).

### Trust Boundary and Verification Architecture

| Verification Layer | Artifact | Scope Verified | Evidence Tag | What Remains Outside This Layer |
|---|---|---|---|---|
| **1. Lean 4.34.1 Kernel Core** | `lean/Autocorrelation1cCertified.lean`, `lean/CheckReplay.lean`, `lean/Autocorrelation1cCertified_planted_fail.lean` | `262` kernel constants, `9` pinned target theorems (`8 [Quot.sound, propext]`, `1 []`), `108` pinned local helper definitions, `trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `7/7` planted Lean refutations: 8 exact `Int`/`Nat` algebraic lemmas plus `c1c_frozen_cover_and_pd_cert` checking the 7-leaf contiguous cover, all `175` strictly positive PD modes `w_n` normalizing to `w_0 + 2 sum w_n = 1`, all `175` dual modes `q_n`, exact concentration geometry, and `[Sag2026]_ub < 1643069/4000000 < D_0_lb`. | **`PROVED`** | Does **not** formalize Lebesgue integration, Tonelli/Fubini, real trigonometric functions, or interval arithmetic inside Lean. |
| **2. Pure-Python Stdlib Exact Interval Verifier** | `scripts/verify_bundle.py --exact-stdlib --skip-lean` | Zero third-party packages, zero floats in interval decisions: 160-bit outward-rounded integer-dyadic certification of Machin $\pi$, unique root $x^*$ (`x*sin(x) < 0`), $\theta_0, L_0, D_0, C_\tau$ (2048 subintervals), all geometric domain checks (including $L_0/2 - 2 r_1 - \rho > d_{B2}$), Pass-1 + Pass-2 exclusion on $[176/1000, 4059/10000]$ (64 subintervals, strict positive-discriminant check), adaptive 2nd-order Taylor trig certification on $[0, \pi]$ for all 7 leaves, all 7 positive contradiction gaps ($\ge +0.002839422618406$), strict outward receipt validation, 100% verbatim Lean-to-JSON parity (`350/350` modes), and `10/10` isolated planted Python controls. | **`COMPUTED` (160-bit Pure Stdlib)** | Relies on written analytic Steps 0-3 (`PAPER PROOF (UNREFEREED)`) connecting the certified inequalities to $C_{1c}$. |
| **3. Independent 256-Bit FLINT/Arb Replay** | `scripts/verify_bundle.py` (Stage 5) + `data/arb_certification_receipt.json` | Independent 256-bit (`ctx.dps = 80`) FLINT/Arb outward-rounded replay of the entire certificate, cross-checked leaf-by-leaf against Layer 2 (`< 10^{-12}` agreement on all 7 gaps) plus `2` additional Arb planted controls (`12/12` planted Python total). | **`COMPUTED` (256-bit FLINT/Arb)** | Relies on FLINT/Arb ball soundness and written analytic Steps 0-3 below. |
| **4. Written Analytic Proof (Steps 0-3)** | `MANUSCRIPT.md` Section 2 | Self-contained analytic derivation: Step 0 Tonelli periodization onto $\mathbb{T}_{L_0}$ & Fubini Fourier deficit identity; Step 1 flat-top trapezoid convolution & $L^1$ continuity maximum attainment; Step 2 Pass-1/Pass-2 Chebyshev core exclusion; Step 3 finite-polynomial Fubini bulk-bulk Cauchy-Schwarz duality & COM Lagrange Taylor cancellation. | **`PAPER PROOF (UNREFEREED)`** + **`CONDITIONAL`** on **`CITED`** [1, 2] | Not yet mechanized inside Lean; not yet externally journal-refereed. |

### Strictly `OPEN` Walls

- Determining the exact value of $C_{1c}$ inside the remaining interval $[0.4103781957\dots,\, 0.41076725]$ (`[Sag2026]` to this bound) remains strictly `OPEN`.
- Pushing the nonlinear upper bound below the `[Sag2026b]` linear-mixture floor (`0.4106833868...`) or narrowing the gap by orders of magnitude (e.g., via multi-radius concentration or coupled bulk cuts) remains `OPEN`.
- Determining whether `[Sag2026]` (`0.4103781957225154...`) is a global maximizer for $C_{1c}$ remains `OPEN` (Section 4 of `MANUSCRIPT.md` summarizes an uncertified `COMPUTED` $N = 2500$ KKT dual audit showing local optimality on the discretized grid).
- Mechanizing Lebesgue integration, trigonometric enclosures, and Steps 0-3 inside Lean, together with external specialist journal peer review, remains `OPEN`.

## Bundle Contents (10 Files, 3 Directories)

- `MANUSCRIPT.md`: Complete technical manuscript (Sections 1-6) with Evidence Taxonomy, Root Cryptographic Integrity Anchor, Formal-to-Informal Bridge and Non-Goals, complete proofs of Steps 0-3, KKT lower-bound audit summary, prediction accounting, Lean/verifier architecture, and 13 references.
- `README.md`: Overview, trust boundary summary, scope walls, and offline verification instructions.
- `LICENSE-CC-BY-4.0.txt`: Creative Commons Attribution 4.0 International license text.
- `SHA256SUMS.txt`: Exact SHA-256 digests of the 9 sealed payload files.
- `data/cert_1c_upper_nonlinear.json`: Frozen rational 7-leaf nonlinear dual certificate (`11,887` bytes, LF-normalized; `K = 24`, exact rational `w_n`, `q_n`, `u_0`, `u_1`, concentration parameters, target `1643069/4000000`).
- `data/arb_certification_receipt.json`: Strictly outward-rounded 256-bit FLINT/Arb and 160-bit stdlib certification receipt checked field-by-field by `scripts/verify_bundle.py`.
- `lean/Autocorrelation1cCertified.lean`: Standalone zero-Mathlib Lean `4.34.1` module (`262` constants, `9` pinned targets, `108` pinned local helper definitions, `0 Classical.choice`).
- `lean/CheckReplay.lean`: `trustLevel = 0` kernel-replay and canonical `(levelParams, Expr)` serializer.
- `lean/Autocorrelation1cCertified_planted_fail.lean`: `7` planted Lean negative controls individually refuted by kernel `decide`.
- `scripts/verify_bundle.py`: Zero-assert offline verifier (Stages 0-6, supporting `--exact-stdlib`, `--skip-lean`, `--only-lean`, `--lean`; writes `0` bytes inside unpacked directory).

## Offline Verification Commands

From inside the unpacked `gcy-p78-autocorrelation-1c-upper-v1/` directory (writes `0` bytes inside the unpacked directory; works on read-only permissions):

```bash
# Zero-install pure-Python 3 stdlib replay (NO third-party packages required):
# Full 160-bit outward-rounded integer-dyadic certification of 100% of the C_1c certificate,
# receipt outward checks, 100% verbatim Lean-to-JSON parity, and 10/10 planted Python controls
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-4 (160-bit pure stdlib) + Stage 5 (256-bit FLINT/Arb
# independent replay + 2 Arb planted controls -> 12/12 planted Python) + Stage 6 (standalone
# Lean 4.34.1 B3+/B4+ kernel replay + 7/7 planted Lean refutations)
python -B -O -I scripts/verify_bundle.py

# Full Python (160-bit stdlib + 256-bit FLINT/Arb), skipping Lean
python -B -O -I scripts/verify_bundle.py --skip-lean

# Lean 4.34.1 B3+/B4+ stages only (fails closed on invalid --lean path)
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
