# Tightening Erdős Problem `#36` (Minimum Overlap) to `0.380600332185 <= c <= 0.380873604599` via Exact Endpoint Enclosures, Parseval-Overlap Cuts, and Exhaustive Harmonic-Plane Tiling

- **Author:** Sonny
- **Date (UTC):** 2026-11-26
- **Bundle:** `gcy-p41-erdos36-minimum-overlap-v1` (standalone Erdős Problem `#36` verification deposit)
- **Complete Mathematical Formulation:** See `RELAXATION.md` (bundled in full inside the starter zip) for exact definitions of all primal variables, derivations of every constraint family, the dual objective formula, and the JSON field-to-constraint table.
- **Zenodo Release Files:**
  - Core starter verification zip: **`gcy-p41-erdos36-minimum-overlap-v1.zip`** (`~3.7 MiB`, fast ~1-minute check verifying the 600-step upper bound, full 3D and $\mathbb{R}^2$ cover geometry, direct 512-bit dyadic replay of the **global limiter leaf only** while reading the other 412 leaf bounds from `certificates/lower_chain_paper41_manifest.json`, standalone Lean 4.34.1 `trustLevel = 0` checks, and `5/5` Python + `2/2` Lean planted negative controls).
  - Complete leaf certificate archive: **`gcy-p41-erdos36-all-413-leaf-certs-v1.tar`** (`~509.3 MiB`, all **413/413** individual `.json.gz` dual certificates + `ALL_413_LEAVES_SHA256SUMS.txt` + `README_413_LEAVES.md`). **Full zero-trust verification of the lower bound requires replaying all 413 leaves from this companion archive via `--full-413-tar`** (`~20` minutes with `--use-arb --workers 6` using optional `python-flint`, or pure Python stdlib with `--sample-413 0`).
- **Formal verification:** Standalone zero-Mathlib Lean 4.34.1 (`trustLevel = 0`, 2 modules, 14/14 kernel-replayed target theorems, 0 `Classical.choice`, 0 `sorry`, 0 warnings, 2/2 paired `*_planted_fail.lean` negative controls rejected). Lean directly kernel-replays the 600-step upper bound over all `1,199` shifts (`PROVED`) and checks the generic integer soundness lemmas and concrete cover/cone data used by the lower-bound verifier; the full 413-leaf lower bound itself is verified by exact outward interval/rational arithmetic (`COMPUTED`).
- **Evidence labels:** Every claim is labeled `PROVED`, `COMPUTED`, `CITED`, `CONJECTURED`, or `OPEN`. The exact value of Erdős's minimum overlap constant $c$ remains `OPEN`.

---

## Abstract

Building on Erdős (1955), Moser (1959), Haugland (1996, 2016), White (2022), Georgiev–Gómez-Serrano–Tao–Wagner (2025), Kim–Pilanci (2026), and Yuksekgonul et al. (2026), we certify a tighter two-sided rational bracket on Erdős's minimum overlap constant $c$:

1. **Certified Full-Domain Lower Bound (`COMPUTED`):** Combining (i) exact cell-wise trigonometric endpoint enclosures with exact integer interior-extremum checks (`ExactTrig`), (ii) valid linear even and odd Parseval-overlap cuts (`EO(60, 60)`), and (iii) an exhaustive 2D $(c_8, d_8)$ tiling of $\mathbb{R}^2$ on the 9 limiting 3D boxes with separable concave vertex evaluation (fully derived in `RELAXATION.md`), we certify
   $$c \ge 0.380600332185 > 0.38060$$
   across `413` leaves spanning `331` 3D boxes (`29,520` elementary cells of $[0, 2] \times [0, 1] \times [-1, 1]$, `0` gaps) $\times \mathbb{R}^2$, independently audited across all `413/413` leaves by two disjoint exact-arithmetic routes: 400-bit Arb + exact rational Hermitian $LDL^*$ (Route 1) and pure-Python 512-bit dyadic Machin-$\pi$ + exact $\mathbb{Z}[i]$ Hermitian Sylvester/Bareiss arithmetic with zero third-party packages (Route 2, matching Route 1 to `119` decimal digits).
2. **Certified 600-Step Asymmetric Upper Bound (`PROVED`):** A 600-step asymmetric rational witness (`certificates/upper_step_n600_03808736.json`), verified over all `1,199` shifts inside standalone Lean 4 via carry-free Kronecker base-$2^{64}$ reflection, establishes
   $$c \le \frac{1190230014371}{3125000000000} = 0.380873604599 < 0.3808737.$$
   Because $f$ is piecewise constant on uniform grid spacing $\Delta = 2/600$, its overlap $M_f(t)$ is piecewise linear between grid nodes $t_k = 2k/600$ (derived in `RELAXATION.md` §6; integer interpolation lemma in `theorem1_piecewise_linear_max_principle`), so $\sup_{t \in [-2,2]} M_f(t) = \max_{|k| \le 600} M_f(2k/600)$.
3. **Certified Two-Sided Bracket (`COMPUTED`):** Combining both bounds compresses the certified bracket width to **`0.000273272413 < 0.000274`**. At the exact harmonic coordinates of the $n = 600$ witness, the same dual hierarchy certifies a local point lower bound of `0.380812955051` (local primal-dual gap `+0.00006065`, `COMPUTED`).

---

## 1. Problem Statement & Literature Progression (`CITED` / `PROVED` / `COMPUTED`)

For any measurable $f : [-1, 1] \to [0, 1]$ with $\int_{-1}^1 f(x)\,dx = 1$, define the overlap functional
$$M_f(t) = \int_{\mathbb{R}} f(x)\bigl(1 - f(x + t)\bigr)\,\mathbf{1}_{[-1,1]}(x)\mathbf{1}_{[-1,1]}(x + t)\,dx$$
and the minimum overlap constant $c = \inf_f \sup_{t \in [-2, 2]} M_f(t)$ (Erdős 1955; Moser 1959; Haugland 1996, 2016, `CITED`).

| Milestone | Certified Lower Bound | Certified Upper Bound | Bracket Width | Status |
|---|---|---|---|---|
| Moser (1959, lower $\sqrt{4-\sqrt{15}}$) / Haugland (2016, upper) (`CITED`) | `0.356393` | `0.380927` | `0.024534` | `CITED` |
| White (2022) (`CITED`) | `0.379005` | `0.380927` | `0.001922` | `CITED` |
| Georgiev–Gómez-Serrano–Tao–Wagner (2025) (`CITED`) | `0.379005` | `0.380924` | `0.001919` | `CITED` |
| Kim–Pilanci (2026) / Yuksekgonul et al. (2026) (`CITED`) | `0.37912` | `0.380876` | `0.001756` | `CITED` |
| **This Deposit (413 leaves / 331 3D boxes; 600-step witness)** | **`0.380600332185` (`COMPUTED`)** | **`0.380873604599` (`PROVED`)** | **`0.000273272` (`COMPUTED`)** | **`COMPUTED` / `PROVED`** |

---

## 2. Three Sound Dual Strengthenings (Full Derivation in `RELAXATION.md`)

Direct diagnostics on the limiting relaxation region near $c_1 \approx 0.3912$ showed that standard $R = 14$ Fourier-Toeplitz relaxations leaked spectral energy above $k = 14$ (`0.7587 > 0.5000`), paid `+0.000014` in midpoint Lipschitz trigonometric slack, and left quadratic slack at harmonic $k = 8$. Building on the base Fourier-moment relaxation of White (2022) and the Hermitian Toeplitz PSD constraints of Kim–Pilanci (2026) (all defined and derived in full in `RELAXATION.md`), we apply three exact strengthenings valid for every admissible measurable $f : [-1, 1] \to [0, 1]$ with $\int_{-1}^1 f = 1$:

1. **Exact Cell-Wise Trigonometric Enclosures (`ExactTrig`, derived in `RELAXATION.md` §3.5):** On every spatial cell $I_j = [2(j-1)/N, 2j/N]$, $\cos(\frac{r\pi t}{2})$ and $\sin(\frac{r\pi t}{2})$ are enclosed rigorously by their endpoint values plus exact integer interior-extremum checks, eliminating the $O(r/N)$ midpoint Lipschitz loss.
2. **Even and Odd Parseval-Overlap Linear Cuts (`EO(60, 60)`, derived in `RELAXATION.md` §3.8):** Writing $M_s(t) = \frac{1}{2}(M_f(t) + M_f(-t))$ on $[0, 2]$ (so $\sup_{t \in [0,2]} M_s(t) \le \sup_{t \in [-2,2]} M_f(t)$ and $\int_{-2}^2 M_f(t)\cos(\omega t)\,dt = 2\int_0^2 M_s(t)\cos(\omega t)\,dt$), Parseval's and Bessel's identities on $[-1, 1]$ yield:
   - $\frac{1}{2}\int_{-2}^2 M_f(t)\cos(k\pi t)\,dt = \int_0^2 M_s(t)\cos(k\pi t)\,dt = -\tfrac{1}{2}(c_k^2 + d_k^2) \le 0$ for all $k \ge 1$ (`mcos_neg`, $k = 15..60$);
   - $-\frac{1}{2}\sum_{k=1}^{60} \int_{-2}^2 M_f(t)\cos(k\pi t)\,dt = \tfrac{1}{2}\sum_{k=1}^{60}(c_k^2 + d_k^2) \le \tfrac{1}{4}$ (`par_even`);
   - $-\frac{1}{2}\sum_{k=2}^{60} \int_{-2}^2 M_f(t)\cos(k\pi t)\,dt \le \tfrac{1}{4} - \tfrac{1}{2}p_0^2$ whenever $c_1 \ge p_0 \ge 0$ (`par_even_ge2`; the generic integer sum-subtraction lemma used by the checker is kernel-checked in Lean 4 `theorem8_parseval_overlap_sum_soundness`);
   - odd-harmonic counterparts up to $M_{\mathrm{odd}} = 60$ via $\frac{1}{2}\int_{-2}^2 M_f(t)\cos((m + \tfrac{1}{2})\pi t)\,dt \le \frac{2}{\pi^2(2m+1)^2}$ (`modd_ub`) and the exact odd-harmonic Bessel cap $-\frac{1}{2}\sum_{m=0}^{59}\int_{-2}^2 M_f(t)\cos((m+\frac{1}{2})\pi t)\,dt \le \frac{1}{4} - \sum_{m=0}^{59}\frac{2}{\pi^2(2m+1)^2}$ (`par_odd`).
3. **Exhaustive $\mathbb{R}^2$ $(c_8, d_8)$ Harmonic Tiling (derived in `RELAXATION.md` §3.9):** On the `9` limiting 3D boxes remaining below `0.3806015`, $\mathbb{R}^2$ is partitioned into gap-free rectangles and half-planes with a concave quadratic `cosup_8` upper bound on every bounded rectangle and enforced zero multipliers on missing half-plane sides. Because the dual objective is a separable sum of five 1D concave quadratics in $(h, p, q, c_8, d_8)$, its minimum over every 5D box is attained at coordinate endpoints (the generic integer endpoint-minimum and interval-cover lemmas used by the checker are kernel-checked in Lean 4 `theorem6_separable_concave_5d_minimum` and `theorem7_r2_harmonic_cover_tautology`).

---

## 3. Full-Domain Dual Audit & 600-Step Upper Witness (`COMPUTED` / `PROVED`)

- **Coverage (`COMPUTED`):** `413` leaves covering `331` unique 3D boxes (`29,520` elementary cells of $[0, 2] \times [0, 1] \times [-1, 1]$ across all `19` root regions, `0` gaps) plus exact gap-free $\mathbb{R}^2$ $(c_8, d_8)$ covers on all `9` harmonic-expanded 3D boxes (`certificates/lower_chain_paper41_manifest.json`).
- **Global Limiter (`COMPUTED`):** `0.380600332185` (exact rational `0.380600332185733...`) at `central_leaf29_hL_hL_hL_pL_pL_qM_qM_qM_pR_pR_hL_c8_R1LR_dM` (`(N, T, R) = (400000, 10000, 14)`, $c_8 \in [7/100, 2/25]$, $d_8 \in [-2/125, 2/125]$), bundled in full in `certificates/limiter_paper41_cert.json.gz` (inside `gcy-p41-erdos36-minimum-overlap-v1.zip`) and byte-identical to `leaves/limiter_paper41_cert.json.gz` inside the companion 413-leaf archive (`gcy-p41-erdos36-all-413-leaf-certs-v1.tar`).
- **Complete 413/413 Companion Archive (`gcy-p41-erdos36-all-413-leaf-certs-v1.tar`):** Ships every individual `.json.gz` dual certificate (`306` `paper32_accepted` legacy midpoint-Lipschitz format + `107` `paper41_v1` exact-trigonometric format, including all `12` infeasible-box proofs) plus `ALL_413_LEAVES_SHA256SUMS.txt` so any verifier can independently replay all `413/413` leaves from scratch via `--full-413-tar`.
- **Independent Dual-Route Receipts (`certificates/dual_audit_receipts.json`, `COMPUTED`):** Route 1 (400-bit `flint.arb` + exact rational Hermitian $LDL^*$) and Route 2 (pure-Python 512-bit dyadic + exact $\mathbb{Z}[i]$ Sylvester/Bareiss) both audit all `413/413` leaves and agree to `119` decimal digits (`|R1 - R2| < 1e-118`).
- **600-Step Upper Bound (`certificates/upper_step_n600_03808736.json`, `PROVED`):** Exact integer numerators with $n = 600$, $D = 1{,}000{,}000$, `max_S = 114262081379616` attained at both shifts **`k = -45` and `k = +45`** (`k = ±45`), attaining $c \le 1190230014371 / 3125000000000 = 0.380873604599$, verified over all `1,199` shifts inside Lean 4 (`Erdos36Paper41Bounds.theorem9_sharp600_p41_kronecker_ub`).

---

## 4. Standalone Zero-Mathlib Lean 4.34.1 Verification Summary

Both Lean modules compile cleanly (`0` errors, `0` warnings, `0` `sorry`) and pass independent kernel replay via `lean/CheckReplay.lean` at `trustLevel = 0` with **zero `Classical.choice`** across all `14` target declarations. Scope is explicit: `theorem9_sharp600_p41_kronecker_ub` directly proves the 600-step upper bound over all `1,199` shifts (`PROVED`), while the remaining declarations formally check the generic integer soundness lemmas (`Foundations`) and concrete root cover, limiter 28 Lorentz cones, limiter $\mathbb{R}^2$ cover, and rational bracket inequalities (`CertifiedBounds`); the 413-leaf lower bound itself is certified by exact arithmetic replay (`COMPUTED`).

| Module | Targets | Axioms Used | Paired Planted Control |
|---|---:|---|---|
| `lean/Erdos36Paper41Foundations.lean` | 8 | `propext`, `Quot.sound` (`0` `Classical.choice`) | `Erdos36Paper41Foundations_planted_fail.lean` (`EXIT = 1`) |
| `lean/Erdos36Paper41CertifiedBounds.lean` | 6 | `propext` (`0` `Classical.choice`) | `Erdos36Paper41CertifiedBounds_planted_fail.lean` (`EXIT = 1`) |
| **Total** | **14** | **0 `Classical.choice`** | **2/2 rejected (`EXIT = 1`)** |

### Offline Verification Commands

1. **Fast ~1-minute starter verification** (SHA-256 digests, 600-step upper bound, 3D & $\mathbb{R}^2$ covers, direct 512-bit replay of the **global limiter leaf only** while reading the other 412 leaf bounds from the manifest, `5/5` real planted certificate faults rejected, both Lean 4.34.1 modules, `14/14` `trustLevel = 0` kernel replays, and `2/2` planted Lean controls rejected):
   ```bash
   python -I scripts/verify_bundle.py
   ```
2. **Full zero-trust verification of all `413/413` leaves** (required to independently certify the lower bound without trusting the manifest's 412 non-limiter entries):
   ```bash
   # Complete 413/413 replay via optional 400-bit python-flint Arb + exact rational Hermitian LDL* (~20 min with 6 workers):
   python -I scripts/verify_erdos36_certificates.py --full-413-tar ../gcy-p41-erdos36-all-413-leaf-certs-v1.tar --use-arb --workers 6

   # Complete 413/413 replay in 100% pure Python stdlib (zero third-party packages; slower):
   python -I scripts/verify_erdos36_certificates.py --full-413-tar ../gcy-p41-erdos36-all-413-leaf-certs-v1.tar --sample-413 0 --workers 6

   # Stratified 12-leaf pure-stdlib spot check + all 413/413 SHA-256 digests (~7 min with 4 workers):
   python -I scripts/verify_erdos36_certificates.py --full-413-tar ../gcy-p41-erdos36-all-413-leaf-certs-v1.tar --sample-413 12 --workers 4
   ```

---

## References (Shoulders of Giants)

- P. Erdős (1955), *Some remarks on number theory*, Riveon Lematematika 9, 45–48.
- L. Moser (1959), *On the minimal overlap problem of Erdős*, Acta Arithmetica 5, 117–119.
- J. K. Haugland (1996), *Advances in the minimum overlap problem*, J. Number Theory 58(1), 71–78.
- J. K. Haugland (2016), *The minimum overlap problem revisited*, arXiv:1609.08000.
- E. P. White (2022), *Erdős' minimum overlap problem*, arXiv:2201.05704.
- B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025), *Mathematical exploration and discovery at scale*, arXiv:2511.02864.
- S. Kim and M. Pilanci (2026), *AI-Assisted Discovery of Convex Relaxations via Dual Agents*, arXiv:2606.31182.
- M. Yuksekgonul, D. Koceja, X. Li, F. Bianchi, J. McCaleb, X. Wang, J. Kautz, Y. Choi, J. Zou, C. Guestrin, and Y. Sun (2026), *Learning to Discover at Test Time*, arXiv:2601.16175.
