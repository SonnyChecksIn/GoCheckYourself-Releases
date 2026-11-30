# Exact Zero-Float Upper Record (C_1b <= 0.38085563542521737674) for Erdős Problem #36 via Staggered Sub-Cell Relaxation and Integer Cubic Bernstein Certification

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p87-erdos36-upper-record-v1` (The GCY Standard, `gcy-standard/2026`, Gates G1–G11)
- **Predecessor Lineage:** Continues `gcy-p84-erdos36-lower-and-sdp-walls-v1` (`Version DOI: 10.5281/zenodo.24658044`, `Concept DOI: 10.5281/zenodo.24658043`) and `gcy-p41-erdos36-v2` (`Version DOI: 10.5281/zenodo.24592093`, `Concept DOI: 10.5281/zenodo.24565494`, superseding `v1` `10.5281/zenodo.24565495`) [17], [18]
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `11B30`, `11B75` (Primary); `90C05`, `68V15` (Secondary)

---

## Abstract

For Erdős's Minimum Overlap Problem (`#36`, constant `C_1b = c*`) [1], [2], [4], [5], [6], [7], [8], [16], we establish three exact zero-float upper bounds that strictly improve on the tightest cited prior upper bounds as of `2026-11-29`: J. P. Samar's `0.3808556354299993*` (`PR #429`, consolidated via `willk30` `PR #467` on `teorth/optimizationproblems` [15], [16]) and our prior `gcy-p84` upper witnesses (`0.38085563543000688707`) [18]. Diagnosing why naive `2x`/`4x` flat upsampling stalls — an exact algebraic **Even-Shift Sub-Cell Nullspace** (`theorem2`) paired with an `~10^4x` conditioning disparity between macroscopic cell-mean gradients (`||g_a||_2 ~ 1.8e-3`) and sub-cell difference sensitivities (`||g_d||_2 ~ 2.1e-7`) — we unlock sub-cell and slope degrees of freedom via staggered block-mean-fixed Barzilai–Borwein updates (`B = 16, 8, 4, 2`, offsets `0` and `B/2`) and 31-digit Double-Double polishing (`COMPUTED` search; `PROVED (cert)` final certificates). Pure Python 3 standard-library verification (`scripts/verify_bundle.py`, zero floats, zero third-party packages, `0` AST `assert` statements, `zero_write = True`, exact 6-prime deterministic NTT + CRT + big-integer direct checks + exact integer cubic Bernstein / de Casteljau bisection) certifies all three shipped witnesses strictly below `0.3808556354299993`:
1. **`Step(75,264)` (`D = 10^22`, Lead Record Witness — smallest upper bound among cited works `[1]–[18]` as of `2026-11-29`):** `C_1b <= 716617963616089016069360688525318775170960784891 / 1881600000000000000000000000000000000000000000000 <= 0.380855635425217376737542882933` (`0.38085563542521737674` outward 20d ceiling; `argmax_k = -17,800`), strictly beating `PR #467` (`0.3808556354299993`) by **`+4.781923262457117e-12`** (**`630.27x`** larger than `gcy-p84`'s `+7.587e-15` gap to target) and beating `gcy-p84` `Step(75,264)` by `+4.789510329217727e-12`.
2. **`Step(37,632)` (`D = 10^22`, Half-Grid Record):** `C_1b <= 179154490905012015991455402929833334578070120797 / 470400000000000000000000000000000000000000000000 <= 0.380855635427321462566869479018` (`argmax_k = 11,642`), beating `PR #467` (`N = 75,264`) on half the grid resolution by `+2.677837433130521e-12`.
3. **`DG-1(18,816)` (`D = 10^20`, Quarter-Grid Discontinuous Piecewise-Linear Cubic-Bernstein Record):** `C_1b <= 429970778173704105827293634997182363512661059 / 1128960000000000000000000000000000000000000000 <= 0.380855635428805365847588608097` (`1,288 / 37,632` dyadic de Casteljau splits, `49,364` nodes, `max_depth = 36` matching the verifier depth cap, `32 / 18,815` continuous joins), beating `PR #467` (`N = 75,264`) on one-quarter of the grid by `+1.193934152411392e-12`.

Paired with our prior certified continuum lower bound `L_cert = 0.38063177492070689062` (`gcy-p84` [18]), the tightened certified continuum sandwich is **`[0.38063177492070689062, 0.380855635425217376737542882933]`** (width `0.00022386050451048612` outward 20d ceiling). A standalone zero-Mathlib Lean `4.34.1` formal core (`lean/Erdos36UpperRecordCertified.lean`, `126` constants, `11/11` targets, `27/27` pinned transitive helpers, `trustLevel = 0`, `classicalChoice = 0`, `axioms = []` on the concrete record chain, `12/12` planted false Lean controls refuted individually) formalizes the discrete symmetries, seesaw nullspace, staggered mass conservation, Step affine endpoint reduction, `DG-1` cubic continuity, integer Bernstein / de Casteljau soundness, and exact rational record inequalities, while off-grid and cold-start basin diagnostics (`H0` confirmed) are archived as `COMPUTED` in `data/study_predictions_archive.json` (`external_timestamp_authority: false`). Determining the exact value of `c* = C_1b` remains strictly **`OPEN`**.

---

## 1. Problem Definition, Claim Taxonomy & Formal-to-Informal Bridge

### 1.1 Problem Statement and Headline Claim Ledger

For measurable $f : [-1, 1] \to [0, 1]$ with $\int_{-1}^1 f(x)\,dx = 1$, extend both $f$ and $g(x) := 1 - f(x)$ on $[-1, 1]$ by zero outside $[-1, 1]$, and define the cross-correlation overlap for $t \in [-2, 2]$ by
$$M_f(t) = \int_{-1}^{1} f(x)\,g(x + t)\,dx = \int_{[-1, 1] \cap ([-1, 1] - t)} f(x)\bigl(1 - f(x + t)\bigr)\,dx \qquad \bigl(M_f(\pm 2) = 0\bigr).$$
Under the Swinnerton-Dyer step-function density equivalence [5], [6], [7], [8], Erdős's Minimum Overlap constant `C_1b = c*` [1], [2], [4], [16] is
$$c^* = C_{1b} = \inf_{\substack{f : [-1, 1] \to [0, 1] \\ \int_{-1}^{1} f(x)\,dx = 1}} \sup_{t \in [-2, 2]} M_f(t).$$
Every admissible concrete profile $f \in \mathcal{F}$ immediately yields a valid mathematical upper bound $c^* \le \Omega(f) := \sup_{t \in [-2, 2]} M_f(t)$. By shifting coordinates $y = x + 1 \in [0, 2]$, the same integral takes the form $M_f(t) = \int_{[0,2] \cap ([0,2]-t)} f(y)\bigl(1 - f(y + t)\bigr)\,dy$ with $f : [0, 2] \to [0, 1]$ and $\int_0^2 f(y)\,dy = 1$.

Prior published and preprint upper-bound progression includes Erdős (`1955`, `1/2`, `4/9` unpublished) [1], Motzkin–Ralston–Selfridge (`1956`, `5/12`, `0.4`) [2], Haugland (`1996`, `0.382002`; `2016`, `arXiv:1609.08000`, `0.380926`) [6], [7], `AlphaEvolve` (`0.3809230*` / `0.380924`) [9], `TTT-Discover` (`0.380876*`) [10], `Together AI` (`0.380871`) [12], `SimpleTES` (`0.380868`) [11], `CodexProLong` on EinsteinArena (`0.3808585749`) [12], `Atris Labs` (`114,688` steps, `0.38085855031642856010...`) [13], `gcy-p41-erdos36-v2` (`0.380871622293`) [17], Will Kirschenman (`PR #419`, `N = 18,816`, `0.38085563543005381796*`) [14], `gcy-p84` (`Step(75,264)`, `0.38085563543000688707` and `DG-1(18,816)`, `0.38085563543000690329`) [18], and J. P. Samar (`PR #429` consolidated via `willk30` `PR #467`, `0.38085563543000926425` at `N = 37,632` and `0.3808556354299993*` at `N = 75,264`) [15].

| Claim / Witness | Exact Bound / Quantitative Value | Evidence Tag | Shipped Artifact |
|---|---|---|---|
| **Lead Record Witness `Step(75,264)` (`D = 10^22`, smallest among `[1]–[18]` as of `2026-11-29`)** | `<= 0.380855635425217376737542882933` (`+4.781923e-12` below `PR #467`; **`630.27x`** larger improvement than `gcy-p84`'s `+7.587e-15` gap; `||d||_2 = 3.856735e-05`) | **`PROVED (cert)`** + **`PAPER PROOF (UNREFEREED)`** | `data/cert_upper_step_75264_D1e22.json` |
| **Half-Grid Record `Step(37,632)` (`D = 10^22`)** | `<= 0.380855635427321462566869479018` (`+2.677837e-12` below `PR #467`; `||d||_2 = 1.400528e-04`) | **`PROVED (cert)`** + **`PAPER PROOF (UNREFEREED)`** | `data/cert_upper_step_37632_D1e22.json` |
| **Quarter-Grid Record `DG-1(18,816)` (`D = 10^20`)** | `<= 0.380855635428805365847588608097` (`+1.193934e-12` below `PR #467`; `1,288 / 37,632` dyadic splits, `49,364` nodes, `max_depth = 36` = depth cap, `||s||_2 = 4.471295e-04`, `32 / 18,815` continuous joins) | **`PROVED (cert)`** + **`PAPER PROOF (UNREFEREED)`** | `data/cert_upper_dg1_18816_D1e20.json` |
| **Discrete Algebraic & Rational Order Core** | `11` Lean `4.34.1` targets (`126` constants, `27` helpers, `trustLevel = 0`, `classicalChoice = 0`, `axioms = []` on `theorem9`; `12/12` planted Lean controls refuted) | **`PROVED (theorem)`** + **`PROVED (cert)`** | `lean/Erdos36UpperRecordCertified.lean` |
| **Continuum Sandwich with `gcy-p84` [18]** | `[0.38063177492070689062, 0.380855635425217376737542882933]` (width `0.00022386050451048612`) | **`PROVED (cert)`** + **`CITED`** (`gcy-p84` floor) | `lean/` + `scripts/verify_bundle.py` |
| **Off-Grid / Cold-Start Basin Diagnostics (`H0`)** | Smooth `N = 8,192..65,536` refine from above (`0.38087161 -> 0.3808557926`); core perturbations `0.380931..0.380981`; cold ladders `0.382147`, `0.381866` | **`COMPUTED`** (unshipped solver diagnostics) | `data/study_predictions_archive.json` |
| **Exact Value of `c* = C_1b`** | Remains uncertified below `0.3808556354252174` and above `0.38063177492070689062`; this deposit is unrefereed | **`OPEN`** | Non-goal boundary |

### 1.2 Root Cryptographic Integrity Anchor and Verification Discipline

The published archive SHA-256 digest of `gcy-p87-erdos36-upper-record-v1.zip` is the **root cryptographic integrity anchor** for this deposit. A user verifies the downloaded `.zip` archive directly against that published root SHA-256 digest; inside the unpacked archive, `SHA256SUMS.txt` seals every archive member except itself 1-to-1 across `data/`, `lean/`, and `scripts/`, `MANIFEST.json` records exact byte lengths and SHA-256 digests for all `17` payload files, and `scripts/verify_bundle.py` (pure Python 3 standard library, `0` AST `assert` statements, `zero_write = True`) verifies every unpacked member against `SHA256SUMS.txt` and `MANIFEST.json` (`Stage 0`, which are in turn anchored by the published archive SHA-256 digest), enforces cross-document headline-bound parity across all bundle Markdown documents (`Stage 1`), recomputes all three `data/` certificates from scratch (`Stage 2`), and embeds all `11` Lean `target_type_pins` together with all `27` transitive `helper_def_pins` (`38` total kernel SHA-256 pins) replayed by `lean/CheckReplay.lean` at `trustLevel = 0`. Data-file integrity rests on `SHA256SUMS.txt`, `MANIFEST.json`, the root archive digest, full mathematical witness recomputation, and Lean constant cross-checking (`Stage 2`), allowing independent resealed-data tamper probes to reach mathematical verification directly. Evidence tags throughout strictly distinguish:
- **`PROVED` (`PROVED (theorem)` / `PROVED (cert)`):** Mechanized Lean `4.34.1` kernel proofs over `Int` and exact zero-float `Fraction` / 6-prime NTT+CRT / integer cubic Bernstein replays on the three shipped witness files.
- **`PAPER PROOF (UNREFEREED)`:** Self-contained written mathematical arguments in Section 2 connecting continuous integrals $M_f(t)$ for $t \in [-2, 2]$ to exact discrete Step endpoint maxima and `DG-1` piecewise-cubic polynomials.
- **`COMPUTED`:** Floating-point optimization trajectories (`FP64` / Double-Double Rust runs, active-set counts, $L^2$ diagnostics, and unshipped off-grid/cold-start `H0` probes).
- **`CITED`:** External and predecessor bounds taken from the referenced literature [1]–[21].
- **`OPEN`:** Open mathematical questions outside the scope of this certificate (exact $c^*$, continuous optimality, external peer review).

### 1.3 Formal-to-Informal Bridge & Non-Goals

| Lean Declaration (`lean/Erdos36UpperRecordCertified.lean`) | Axioms | Machine Scope (`PROVED`) | What Remains Outside Lean (`PAPER PROOF` / `Python Exact` / `OPEN`) |
|---|---|---|---|
| `theorem1_step_complement_and_reflection_symmetry` | `[propext, Quot.sound]` | Complement $g_j = D - f_j$ and reflection $r_j = f_{N-1-j}$ swap lag $+k$ and $-k$ overlaps and preserve/complement mass over `sumRange`. | Continuous $L^1([-1, 1])$ change of variables for $t \in [-2, 2]$. |
| `theorem2_even_shift_subcell_seesaw_identity` | `[propext, Quot.sound]` | Exact `2x`-upsampling pair identity $(a_1 - d_1)(D - (a_2 - d_2)) + (a_1 + d_1)(D - (a_2 + d_2)) = 2 a_1(D - a_2) - 2 d_1 d_2$ over `Int`. | Numerical optimizer dynamics and dual weights (`COMPUTED`). |
| `theorem3_staggered_block_mass_preservation` | `[propext, Quot.sound]` | Preserving sums on adjacent sub-ranges `[0, a)` and `[a, a + b)` leaves global `sumRange (a + b)` mass invariant. | Cycle schedule over staggered offsets `(B, off)`. |
| `theorem4_step_affine_endpoint_reduction` | `[propext, Quot.sound]` | Exact homogenized convex combination bound $(D - r) v_0 + r v_1 \le D U$ for $0 \le r \le D$ and $v_0, v_1 \le U$. | Real-analysis derivation that `Step(N)` $M_f((k+\tau)h)$ equals $(1-\tau)M_f(kh) + \tau M_f((k+1)h)$ (`Section 2.1`, `PAPER PROOF (UNREFEREED)`). |
| `theorem5_dg1_lr_to_as_admissibility` | `[propext, Quot.sound]` | Exact equivalence between endpoint box $0 \le L, R \le D$ and $(A, S) = (L+R, R-L)$ diamond. | Piecewise integration of $f(x)(1 - f(x+t))$ into $Q_k(\tau)$ (`Section 2.2`, `PAPER PROOF (UNREFEREED)`). |
| `theorem6_dg1_cubic_exact_endpoint_continuity` | `[propext, Quot.sound]` | Exact integer cubic continuity identity `C0 + C1 + C2 + C3 = 3*ab1 - ss1` for all tuple inputs. | Full `2N` interval NTT + CRT accumulation in Python exact arithmetic. |
| `bern3_nonneg` & `theorem7_cubic_bernstein_nonneg_soundness` | `[propext, Quot.sound]` | Homogenized cubic $3 Q(u, t)$ equals exact `bern3` form; nonnegative Bernstein coefficients guarantee $Q \ge 0$ at every rational $t/D \in [0, 1]$. | Extension from rational $t/D \in [0, 1]$ to all real $\tau \in [0, 1]$ directly via nonnegative scaled Bernstein weights on each closed leaf $[L_m, R_m]$ (`PAPER PROOF (UNREFEREED)`). |
| `theorem8_de_casteljau_split_identity` & `theorem8b_de_casteljau_cover_soundness` | `[propext, Quot.sound]` | Exact integer de Casteljau left/right child identities and one-step `[0, 2*D]` cover soundness. | Iterative Python stack traversal across `37,632` intervals (`1,288` splits, `max_depth = 36` matching verifier cap `36`) in `scripts/verify_bundle.py`. |
| `theorem9_concrete_upper_record_chain` | **`[]` (empty)** | Exact integer cross-multiplied strict inequalities proving all 3 shipped bounds beat `PR #467` (`3808556354299993 / 10^16`) and `gcy-p84`, exact margins for all 3, and `> 630x` gap ratio vs `gcy-p84`. | All 6-prime NTT + Garner CRT + direct big-integer spot checks + Bernstein subdivisions run inside pure Python 3 stdlib `scripts/verify_bundle.py` (not unrolled inside the Lean kernel). |

**Explicit Non-Goals (`OPEN`):**
- Lean `4.34.1` does NOT import Mathlib or formalize $L^1([-1, 1])$ Lebesgue integration; the continuum-to-grid exactness proofs in Section 2 are `PAPER PROOF (UNREFEREED)`.
- The floating-point Double-Double Rust search scripts used during discovery are optimization heuristics (`COMPUTED`); certification does not depend on how the integer arrays `values`, `L_int`, `R_int` were found, only that they satisfy box constraints, mass constraints, and exact NTT/Bernstein evaluation in `scripts/verify_bundle.py`.
- Determining the exact infimum $c^* = C_{1b}$, closing the remaining `0.00022386050451048612` gap above `L_cert = 0.38063177492070689062`, and independent third-party specialist peer review remain strictly **`OPEN`**.

---

## 2. Continuum-to-Grid Reduction & Exact Certification Architecture (`PAPER PROOF (UNREFEREED)`)

### 2.1 Step(N) Continuum Supremum Equals Grid-Endpoint Maximum

Let $N \ge 2$ be an even integer, let $h = 2/N$, and partition $[0, 2]$ into $N$ equal intervals $I_j = [jh, (j+1)h]$ ($j = 0, \dots, N-1$). Given integer numerator vector $(v_0, \dots, v_{N-1}) \in \{0, \dots, D\}^N$ ($D \ge 1$) satisfying $\sum_{j=0}^{N-1} v_j = \frac{1}{2} N D$, define the step function
$$f(y) = \begin{cases} v_j / D, & y \in (jh, (j+1)h),\; 0 \le j \le N-1, \\ 0, & y \notin [0, 2], \end{cases}$$
with arbitrary finite values in $[0, 1]$ on the measure-zero boundary set $\{jh\}$. Then $f(y) \in [0, 1]$ a.e. and $\int_0^2 f(y)\,dy = h \sum_{j=0}^{N-1} v_j / D = \frac{2}{N D}\cdot \frac{N D}{2} = 1$, so $f$ is strictly admissible for $C_{1b}$.

> **Proposition 2.1 (Piecewise-Affine Exact Endpoint Theorem for `Step(N)`, `PAPER PROOF (UNREFEREED)`).**
> Define $b_j := D - v_j$ for $0 \le j < N$ and $v_j = b_j = 0$ for $j \notin \{0, \dots, N-1\}$. For any integer $k \in \{-N, \dots, N-1\}$ and $\tau \in [0, 1]$, set $t = (k + \tau)h \in [kh, (k+1)h]$. Then
> $$M_f\bigl((k + \tau)h\bigr) = (1 - \tau)\,M_f(kh) + \tau\,M_f\bigl((k + 1)h\bigr),$$
> where $M_f(kh) = \frac{2}{N D^2} C(k)$ and $C(k) := \sum_{j=\max(0,-k)}^{\min(N-1, N-1-k)} v_j b_{j+k}$ (`C(±N) = 0`). Consequently,
> $$\sup_{t \in [-2, 2]} M_f(t) = \max_{k \in \{-(N-1), \dots, N-1\}} \frac{2}{N D^2} C(k).$$

*Proof.* Outside $[0, 2]$, both $f$ and $g = (1 - f)\mathbf{1}_{[0,2]}$ vanish, so $M_f(\pm 2) = 0$ and for every $t = (k + \tau)h$ with $k \in \{-N, \dots, N-1\}$ and $\tau \in [0, 1]$ we have
$$M_f\bigl((k + \tau)h\bigr) = \sum_{j=0}^{N-1} \int_{jh}^{(j+1)h} \frac{v_j}{D}\,g\bigl(y + (k+\tau)h\bigr)\,dy.$$
Writing $y = jh + \xi h$ with $\xi \in (0, 1)$ shifts the argument to $(j + k + \tau + \xi)h$, which lies strictly inside $(j + k)h + (0, h)$ for $\xi \in (0, 1 - \tau)$ and strictly inside $(j + k + 1)h + (0, h)$ for $\xi \in (1 - \tau, 1)$. On the left subinterval of length $(1 - \tau)h$, $g$ equals $b_{j+k}/D$ constantly; on the right subinterval of length $\tau h$, $g$ equals $b_{j+k+1}/D$ constantly. Summing over $j = 0, \dots, N-1$ gives
$$M_f\bigl((k + \tau)h\bigr) = (1 - \tau) \frac{h}{D^2} \sum_{j=0}^{N-1} v_j b_{j+k} + \tau \frac{h}{D^2} \sum_{j=0}^{N-1} v_j b_{j+k+1} = (1 - \tau) M_f(kh) + \tau M_f\bigl((k+1)h\bigr).$$
Because an affine function $(1 - \tau) v_0 + \tau v_1$ on the closed interval $[0, 1]$ achieves its supremum at one of its endpoints $\tau \in \{0, 1\}$ (`theorem4_step_affine_endpoint_reduction` formalizes $(D - r)v_0 + r v_1 \le D U$ constructively over `Int`), taking the maximum over all $2N$ intervals $[kh, (k+1)h]$ (`M_f(±N h) = 0`) equals $\max_{|k| \le N-1} \frac{2}{N D^2} C(k)$. $\square$

For exact computation without floating-point rounding, `scripts/verify_bundle.py` zero-pads `(v_{N-1}, \dots, v_0)` and `(b_0, \dots, b_{N-1})` to power-of-two length $L = 2^{\lceil \log_2(2N + 2)\rceil}$, computes exact cyclic NTT convolutions modulo `6` deterministic 64-bit Miller–Rabin verified primes `p_i` satisfying $p_i \equiv 1 \pmod L$ and $\prod_{i=1}^6 p_i \approx 6.23 \times 10^{53} \gg 2 N D^2$, reconstructs every integer $C(k)$ uniquely via Garner/CRT, and additionally cross-checks the top `15` peak shifts using direct big-integer inner products.

### 2.2 Discontinuous Piecewise-Linear (`DG-1(N)`) Cubic Overlap & Exact Integer Bernstein Certification

For discontinuous piecewise-linear functions (`DG-1(N)`), each cell $I_j = [jh, (j+1)h]$ ($h = 2/N$) carries two integer endpoint numerators $(L_j, R_j) \in \{0, \dots, D\}^2$ (with no continuity forced across interior boundaries: `DG-1(18,816)` has `32 / 18,815` continuous joins $R_j = L_{j+1}$ and max jump `0.361654`), defining
$$f(jh + \xi h) = \frac{L_j}{D}(1 - \xi) + \frac{R_j}{D}\xi = \frac{A_j}{2D} + \frac{S_j}{D}\Bigl(\xi - \frac{1}{2}\Bigr) \qquad \bigl(\xi \in (0, 1)\bigr),$$
where $A_j = L_j + R_j$, $S_j = R_j - L_j$, and $\sum_{j=0}^{N-1} A_j = N D$ (`theorem5_dg1_lr_to_as_admissibility` proves $(L_j, R_j) \in [0, D]^2 \iff$ the `(A_j, S_j)` diamond, while in Python we verify both $0 \le L_j, R_j \le D$ and $0 \le (A_j \pm S_j)/2 \le D$ with integer parity). Setting $B_j = 2D - A_j$ for $0 \le j < N$ and zero outside $[0, N-1]$, let
$$\mathrm{AB}(k) = \sum_j A_j B_{j+k}, \quad \mathrm{ASB}(k) = \sum_j (A_j S_{j+k} + S_j B_{j+k}), \quad \mathrm{SS}(k) = \sum_j S_j S_{j+k}.$$

> **Proposition 2.2 (Exact Integer Cubic Formula and Bernstein Cover Soundness for `DG-1(N)`, `PAPER PROOF (UNREFEREED)`).**
> On every shift interval $t = (k + \tau)h$ ($k \in \{-N, \dots, N-1\}$, $\tau \in [0, 1]$),
> $$M_f\bigl((k + \tau)h\bigr) = \frac{Q_k(\tau)}{6 N D^2}, \qquad Q_k(\tau) = C_{k,0} + C_{k,1}\tau + C_{k,2}\tau^2 + C_{k,3}\tau^3,$$
> with integer coefficients (`ab_r = AB(k+r)`, `asb_r = ASB(k+r)`, `ss_r = SS(k+r)` for `r in {0, 1}`):
> $$C_{k,0} = 3\,\mathrm{ab}_0 - \mathrm{ss}_0, \qquad C_{k,1} = 3(\mathrm{ab}_1 - \mathrm{ab}_0 + \mathrm{asb}_1 - \mathrm{asb}_0 + \mathrm{ss}_0 + \mathrm{ss}_1),$$
> $$C_{k,2} = 3(\mathrm{asb}_0 - \mathrm{asb}_1) - 6\,\mathrm{ss}_1, \qquad C_{k,3} = 2(\mathrm{ss}_1 - \mathrm{ss}_0),$$
> satisfying exact endpoint continuity $C_{k,0} + C_{k,1} + C_{k,2} + C_{k,3} = 3\,\mathrm{ab}_1 - \mathrm{ss}_1 = C_{k+1,0}$ (`theorem6`). Moreover, if an integer $U_{\mathrm{int}}$ satisfies $U_{\mathrm{int}} - Q_k(\tau) \ge 0$ on $[0, 1]$ for all $2N$ intervals via exact cubic Bernstein [19] positivity (`d_0 = U_{\mathrm{int}} - C_{k,0}, d_1 = -C_{k,1}, d_2 = -C_{k,2}, d_3 = -C_{k,3}`, `theorem7`) and dyadic de Casteljau subdivision [20] (`theorem8`, `theorem8b`), then $\sup_{t \in [-2, 2]} M_f(t) \le \frac{U_{\mathrm{int}}}{6 N D^2}$ holds identically across the continuum.

*Proof.* Split $\int_0^1 \cdots d\xi$ at $\xi = 1 - \tau$. On $\xi \in (0, 1 - \tau)$, the shifted cell argument is $\eta = \xi + \tau \in (\tau, 1)$ in cell $j + k$; substituting $f = (A_j + S_j(2\xi - 1))/(2D)$ and $g = (B_{j+k} - S_{j+k}(2(\xi + \tau) - 1))/(2D)$ and evaluating elementary polynomial moments $\int_0^{1-\tau} (\xi - \frac{1}{2})^p (\xi + \tau - \frac{1}{2})^q\,d\xi$ ($p, q \in \{0, 1\}$), together with the complementary integral over $\xi \in (1 - \tau, 1)$ with $\eta = \xi + \tau - 1 \in (0, \tau)$ in cell $j + k + 1$, collects into $\frac{Q_k(\tau)}{12 D^2}\cdot h = \frac{Q_k(\tau)}{6 N D^2}$. Converting the difference polynomial $P_k(\tau) = U_{\mathrm{int}} - Q_k(\tau) = \sum_{m=0}^3 d_m \tau^m$ to homogenized Bernstein weights $b_0 = 3 d_0$, $b_1 = 3 d_0 + d_1$, $b_2 = 3 d_0 + 2 d_1 + d_2$, $b_3 = 3(d_0 + d_1 + d_2 + d_3)$ satisfies $3 P_k(t/D) D^3 = \mathrm{bern3}(b_0, b_1, b_2, b_3, D - t, t)$ (`theorem7`), and exact integer de Casteljau bisection `(8*b0, 4*(b0+b1), 2*(b0+2*b1+b2), mid)` and `(mid, 2*(b1+2*b2+b3), 4*(b2+b3), 8*b3)` with `mid = b0 + 3*b1 + 3*b2 + b3` recursively partitions $[0, 1]$ into a finite dyadic tree whose closed leaves $[L_m, R_m]$ of width $R_m - L_m = 2^{-d_m}$ cover $[0, 1]$ and each carry integer scaled leaf weights $(w_{m,0}, w_{m,1}, w_{m,2}, w_{m,3})$ satisfying $\min(w_{m,0}, w_{m,1}, w_{m,2}, w_{m,3}) \ge 0$ (`theorem8`, `theorem8b`). On each closed leaf $[L_m, R_m]$, setting $u = (R_m - \tau)/(R_m - L_m) \ge 0$ and $v = (\tau - L_m)/(R_m - L_m) \ge 0$ gives $3 P_k(\tau) (R_m - L_m)^{-3} = w_{m,0} u^3 + 3 w_{m,1} u^2 v + 3 w_{m,2} u v^2 + w_{m,3} v^3 \ge 0$ directly for every real $\tau \in [L_m, R_m]$, and since $(R_m - L_m)^{-3} = 8^{d_m} > 0$, $P_k(\tau) \ge 0$ across the entire leaf. $\square$

Why cubic Bernstein certification is indispensable here (and note on depth cap headroom): on `DG-1(18,816)`, the maximum over all grid endpoints $t = kh$ is `429970778173704105648362568784029445200823534 / (6 * 18816 * 10^40)` (attained at $k = -14,096$), whereas the certified cubic Bernstein bound `certified_U_int = 429970778173704105827293634997182363512661059` sits `178,931,066,213,152,918,311,837,525` integer units (`~1.584919e-19`) strictly higher because interior cubic curvature raises the true peak above the cell endpoints. Replacing `certified_U_int` by the endpoint maximum causes Bernstein verification to reject (`NC14`), proving that endpoint-only `Step`-style checking would be unsound on `DG-1`. Moreover, note transparently that `DG-1(18,816)` reaches `max_depth = 36` during de Casteljau bisection (`1,288` splits, `49,364` nodes), which equals the verifier's `max_depth = 36` cap (`0` levels of remaining depth headroom on that instance, though every active branch terminated on nonnegative Bernstein weights rather than failing the depth cap).

---

## 3. Optimization Diagnosis & Complete Certified Record Ledger

### 3.1 Breaking Even-Shift Sub-Cell Blindness and Conditioning Stiffness (`PROVED` + `COMPUTED`)

Why did `gcy-p84`'s `2x` and `4x` upsampled runs (`Step(37,632)` and `Step(75,264)`) stall just `+7.59e-15` above `0.3808556354299993`?
1. **Even-Shift Nullspace (`theorem2`, `PROVED`):** Splitting each coarse cell $m$ into $f_{2m} = a_m - d_m$, $f_{2m+1} = a_m + d_m$ yields $(a_1 - d_1)(D - (a_2 - d_2)) + (a_1 + d_1)(D - (a_2 + d_2)) = 2 a_1(D - a_2) - 2 d_1 d_2$. At flat upsampling ($d \equiv 0$), the linear derivative of EVERY even-shift overlap $M_f(2mh)$ with respect to $d$ vanishes identically!
2. **Odd-Shift Starvation & `~10^4x` Conditioning Gap (`COMPUTED`):** On upsampled `Step(18,816)`, even shifts lie `~2e-16..5.5e-16` above odd shifts, so high-penalty Waterfill ALM assigns zero dual weight to odd shifts (`o = 0`). Even when Log-Sum-Exp (`LSE`) smoothing activates odd shifts, a single global Barzilai–Borwein step size is dictated by the macroscopic gradient `||g_a||_2 = 1.773e-3`, starving the `~2.1e-7` sub-cell/slope directions (`~10^4x` smaller).
3. **Staggered Block-Mean-Fixed Updates (`theorem3`, `PROVED` + `COMPUTED`):** Subtracting local block means of `g` across staggered blocks `(B, off) in [(16,0), (16,8), (8,0), (8,4), (4,0), (4,2), (2,0), (2,1)]` preserves exact per-block mass (`theorem3`), breaks inter-cell boundary locks, and lets sub-cell steps scale independently (`||d||_2 = 3.856735e-05` on `Step(75,264)` and `1.400528e-04` on `Step(37,632)`; `||s||_2 = 4.471295e-04` on `DG-1(18,816)`). On the quantized `Step(75,264)` certificate, odd shifts within `1e-14` of the peak rise from `0` to `54` (alongside `5,090` even shifts; `1,381` odd and `6,073` even within `1e-13`), while `59.83%` of bins shift by `> 1e-9` relative to `gcy-p84` (`L^2 = 2.802341e-07`, `L_inf = 1.584338e-06`), with `max_ev - max_od = +6.059530e-15`. Note that macroscopic jumps `> 0.01` remain anchored on the `N = 9,408` structure.

### 3.2 Complete Certified Witness & Baseline Comparison Table (`PROVED (cert)` + `CITED`)

| Method / Witness | Grid `N` / Denom `D` | Exact Reduced Rational or Decimal Bound (`30d ceil` / `30d floor`) | Margin Below `PR #467` (`0.3808556354299993`) | Margin Below `gcy-p84` `Step(75,264)` | Source / Tag |
|---|---|---|---|---|---|
| **`Step(75,264)` (Lead Witness vs `[1]–[18]` as of `2026-11-29`)** | `75,264` / `10^22` | `716617963616089016069360688525318775170960784891 / 1881600000000000000000000000000000000000000000000` (`ceil: 0.380855635425217376737542882933`, `floor: ...932`, `argmax_k = -17,800`) | **`+4.781923262457117e-12`** (**`630.27x`** vs prior gap) | **`+4.789510329217727e-12`** | `data/cert_upper_step_75264_D1e22.json` (`PROVED (cert)`) |
| **`Step(37,632)` (Half-Grid Record)** | `37,632` / `10^22` | `179154490905012015991455402929833334578070120797 / 470400000000000000000000000000000000000000000000` (`ceil: 0.380855635427321462566869479018`, `floor: ...017`, `argmax_k = 11,642`) | **`+2.677837433130521e-12`** | **`+2.685424499891131e-12`** | `data/cert_upper_step_37632_D1e22.json` (`PROVED (cert)`) |
| **`DG-1(18,816)` (Quarter-Grid Cubic Bernstein)** | `18,816` / `10^20` | `429970778173704105827293634997182363512661059 / 1128960000000000000000000000000000000000000000` (`ceil: 0.380855635428805365847588608097`, `floor: ...096`, `argmax_k = -2,584`, `1,288 / 37,632` splits, `max_depth = 36` = cap `36`, `pad = 4,398,046,511,104`) | **`+1.193934152411392e-12`** | **`+1.201521219172001e-12`** (`+1.201537e-12` vs `gcy-p84` `DG-1(18,816)`) | `data/cert_upper_dg1_18816_D1e20.json` (`PROVED (cert)`) |
| `PR #429` / `PR #467` (`J. P. Samar` / `willk30`) | `75,264` | `0.3808556354299993*` (`= 3808556354299993 / 10^16`) | `0` (baseline) | `+7.587067e-15` | [15], [16] (`CITED`) |
| `gcy-p84` `Step(75,264)` | `75,264` / `10^22` | `0.380855635430006887066760609530` | `-7.587067e-15` | `0` (prior) | [18] (`CITED`) |
| `gcy-p84` `Step(37,632)` & `DG-1(18,816)` | `37,632` / `18,816` | `0.380855635430006888656549...` / `0.380855635430006903288049...` | `-7.589e-15` / `-7.603e-15` | `-1.590e-18` / `-1.622e-17` | [18] (`CITED`) |
| `PR #429` (`N = 37,632`) & `PR #419` (`N = 18,816`) | `37,632` / `18,816` | `0.38085563543000926425` / `0.38085563543005381796` | `-9.964e-15` / `-5.452e-14` | — | [14], [15] (`CITED`) |
| `Atris Labs` (`114,688`) / `TTT-Discover` / `Haugland (2016)` | `114,688` / `600` / `15` | `0.38085855031642856010...` / `0.380876` / `0.380926` | `-2.9149e-6` / `-2.0365e-5` / `-7.0365e-5` | — | [7], [10], [13] (`CITED`) |

All strict rational dominance inequalities from `0.38063177492070689062` (`gcy-p84` floor) and the purely-even SDP wall (`< 0.3806434808813632`) up through our three new witnesses, `PR #467`, `gcy-p84`, `PR #429(37,632)`, and `PR #419` — plus the `> 630x` gap improvement ratio — are formally proved inside `Erdos36UpperRecordCertified.theorem9_concrete_upper_record_chain` with `axioms = []`. Note that relative to our lead witness `Step(75,264)` (`0.380855635425217376737542882933`) and `L_cert = 0.38063177492070689062`, the purely-even linear-epigraph ceiling `< 0.3806434808813632` (`gcy-p84`) closes `5.229%` (`1.1706e-5`) from the bottom while blocking the remaining `94.77%` of the tightened `0.00022386050451048612` window for linear-epigraph SDP relaxations (`OPEN`).

---

## 4. Archival Predictions, Negative Controls & Strictly `OPEN` Boundaries

### 4.1 Local Workspace Predictions & Off-Grid Basin Audit (`COMPUTED`)

All four local workspace hypotheses recorded at `2026-11-30T00:11:37Z` prior to computation (`data/study_predictions_archive.json`, explicitly marked `external_timestamp_authority: false`) were confirmed. In particular, non-`9,408`-multiple resolution and perturbation runs supported null hypothesis **`H0` (single main-basin fine-discretization plateau)** rather than revealing a deeper alternative basin: smooth off-grid resamplings descended monotonically from above (`0.3808716126` at `N = 8,192` -> `0.3808679532` at `N = 10,000` -> `0.3808575905` at `N = 12,288` -> `0.3808560484` at `N = 20,000` -> `0.3808558282` at `N = 65,536` -> `0.3808557926` with staggered `N = 50,000`), core/gap perturbations landed strictly higher (`0.38093094..0.38098150`), and cold coarse-to-fine ladders stalled at `0.38214696` (`256 -> 16,384`) and `0.38186577` (`250 -> 16,000`).

### 4.2 Offline Pure-Stdlib Verifier, Lean `4.34.1` Kernel Replay & Planted Controls (`PROVED`)

`scripts/verify_bundle.py` (pure Python 3 standard library only, `0` AST `assert` statements, `zero_write = True`) executes:
- **Stage 0 (Archive Integrity):** 1-to-1 `SHA256SUMS.txt` and `MANIFEST.json` verification across all payload files plus zero-write before/after tree snapshots.
- **Stage 1 (AST, Hygiene & Cross-Document Parity):** Confirms `0` AST `assert`s, `0` third-party imports (`--exact-stdlib`), LF-only UTF-8 with no BOM, zero PII/AI/local-path/restricted-word leaks, exact H1 title and root-anchor parity, **live cert-derived headline bound, rational, sandwich-width, and anti-spoof token verification across `README.md`, `MANUSCRIPT.md`, `EXPLAINER_EVERYONE.md`, `EXPLAINER_KIDS.md`, and `PROVENANCE.md`**, all `11` Lean theorem names present in `MANUSCRIPT.md`, `[1]`–`[21]` 1-to-1 bibliography alignment, and `external_timestamp_authority: false`.
- **Stage 2 (Exact Zero-Float Witness Replays):** 6-prime deterministic Miller–Rabin + Garner CRT + top-15 direct big-int checks for `Step(75,264)` and `Step(37,632)`; full box/diamond, parity, mass, 6-prime NTT+CRT, cubic continuity, top-12 direct big-int, and exact integer cubic Bernstein / de Casteljau bisection across all `37,632` intervals for `DG-1(18,816)`; plus exact rational dominance ordering vs `PR #467`, `gcy-p84`, and `L_cert`.
- **Stage 3 (`17/17` Isolated Planted Python Negative Controls):** Rejects every planted tamper including negative/over-`D` bins (`NC01`–`NC02`), `+1` mass spoof (`NC03`), composite/duplicate/insufficient NTT primes (`NC04`–`NC06`), tampered `max_corr_int` and fraction numerator/ceil (`NC07`–`NC09`), `DG-1` endpoint/mass/denominator spoofs (`NC10`–`NC13`), **real `DG-1(18,816)` endpoint-max vs interior cubic peak spoof (`NC14`)**, tight-target threshold rejection (`NC15` synthetic flat `0.5` profile), **resealed-SHA mass-violation tamper (`NC16`)**, and **resealed `README.md` headline-bound digit spoof (`NC17`)**.
- **Stage 4 (Lean `4.34.1` `B3+/B4+` Replay & `12/12` Planted Lean Controls):** Fail-closed `--lean` and `LEAN_BIN` resolution with `PATH` prepending and `lean --version` check; `-DwarningAsError=true` temp compilation of `lean/Erdos36UpperRecordCertified.lean`; `lean/CheckReplay.lean` replay at `trustLevel = 0`, `classicalChoice = 0`, `126` constants, `11/11` target type SHA-256 pins (`10` `[propext, Quot.sound]`, `1` `[]`), `27/27` helper definition SHA-256 pins verified against `--emit-pins` + Python embedded constants + `lean/b3_expr_pins.json`; tampered-pin rejection self-test; and individual compilation refutation (inspecting Lean diagnostics) of all `12/12` false claims in `lean/Erdos36UpperRecordCertified_planted_fail.lean`.

**Strictly `OPEN`:** Exact determination of $c^* = C_{1b}$ inside `[0.38063177492070689062, 0.380855635425217376737542882933]`, continuum optimality, pushing `Step`/`DG-1` bounds further via `N >= 150,528` or higher-order quadrature, and independent external specialist peer review remain strictly **`OPEN`**.

---

## 5. References

[1] P. Erdős (1955), *Some remarks on number theory* (with P. Scherk), Riveon Lematematika 9, 45–48.
[2] T. S. Motzkin, K. E. Ralston, and J. L. Selfridge (1956), *Minimal overlap under translation*, Bull. Amer. Math. Soc. 62, 558.
[3] S. Świerczkowski (1958), *On the intersection of a linear set with the translation of its complement*, Colloq. Math. 5, 185–197.
[4] L. Moser (1959), *On the minimal overlap problem of Erdős*, Acta Arithmetica 5, 117–119.
[5] P. Swinnerton-Dyer (1959), unpublished step-function density equivalence communication on the minimum overlap problem, reported in J. K. Haugland (1996).
[6] J. K. Haugland (1996), *Advances in the minimum overlap problem*, J. Number Theory 58(1), 71–78.
[7] J. K. Haugland (2016), *The minimum overlap problem revisited*, `arXiv:1609.08000` (`15`-step upper bound `0.380926`).
[8] E. P. White (2022), *Erdős' minimum overlap problem*, `arXiv:2201.05704` (lower bound `0.379005`).
[9] B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025), *Mathematical exploration and discovery at scale*, `arXiv:2511.02864` (`AlphaEvolve`).
[10] M. Yuksekgonul et al. (2026), *Learning to Discover at Test Time*, `arXiv:2601.16175` (`TTT-Discover`, `0.380876`).
[11] H. Ye et al. (2026), *Structured Scaling of AI Discovery Across Diverse Scientific Domains*, `arXiv:2604.19341` (`SimpleTES`).
[12] Together AI and EinsteinArena Leaderboard (2026), `0.380871` and CodexProLong `0.3808585749`, recorded on `https://teorth.github.io/optimizationproblems/constants/1b.html`.
[13] Atris Labs and C. Toledo (2026), `114,688`-step upper construction (`0.38085855031642856010...`) and independent replay, `https://github.com/atrislabs/records` and `https://github.com/carlostoledo1891/cert-machine`.
[14] S. Kim and M. Pilanci (2026), L. Price (2026), and W. Kirschenman (2026), Erdős `#36` lower bounds (`0.37912`, `0.38055470`, `0.38059129` `PR #420`) and `PR #419` (`N = 18,816`, `0.38085563543005381796`), `https://github.com/teorth/optimizationproblems/pull/419` and `/420`.
[15] J. P. Samar and W. Kirschenman (2026), `teorth/optimizationproblems` `PR #429` (`0.38085563543000926425` at `N = 37,632` and `0.3808556354299993*` at `N = 75,264`), `PR #443` (`0.380629230443`), and merged consolidation `PR #467`, `https://github.com/teorth/optimizationproblems/pull/467`.
[16] T. Tao and `teorth/optimizationproblems` contributors (2026), Minimum Overlap (`1b`) benchmark repository, `https://teorth.github.io/optimizationproblems/constants/1b.html`.
[17] Sonny (2026), *Certified Continuum Bounds and Minimizer Localization for Erdős Problem #36 (`gcy-p41-erdos36-v2`)*, Zenodo `https://doi.org/10.5281/zenodo.24592093` (Concept DOI `10.5281/zenodo.24565494`, superseding `v1` `10.5281/zenodo.24565495`).
[18] Sonny (2026), *Tightened Continuum Lower Bound (`c* >= 0.38063177492070689062`), Three Semidefinite-Programming Obstruction Theorems, and Exact Cubic-Bernstein Upper Witness for Erdős Problem #36 (`gcy-p84-erdos36-lower-and-sdp-walls-v1`)*, Zenodo `https://doi.org/10.5281/zenodo.24658044` (Concept DOI `10.5281/zenodo.24658043`).
[19] S. N. Bernstein (1912), *Démonstration du théorème de Weierstrass fondée sur le calcul des probabilités*, Comm. Soc. Math. Kharkov 13(1), 1–2.
[20] P. de Casteljau (1959), *Courbes et surfaces à pôles*, Citroën technical note, Paris.
[21] L. de Moura, S. Ullrich, and the Lean 4 Team (2026), *The Lean 4 Theorem Prover (`v4.34.1`)*, `https://lean-lang.org/`.
