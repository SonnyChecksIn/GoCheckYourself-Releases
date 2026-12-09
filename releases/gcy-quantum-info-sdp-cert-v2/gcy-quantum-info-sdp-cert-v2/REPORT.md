# Exact Zero-Float Re-Certification of Known NPA Quantum Bell Inequality Bounds (v2)

- **Author:** Sonny (Go Check Yourself)
- **Claim Tags:** `[COMPUTED]` (all 7 SOS dual certificates, word-class reductions, and integer $P M P^T$ Gershgorin checks verified deterministically in pure-stdlib Python; exact rational re-certifications of known NPA bounds, not new bounds), `[PROVED]` (zero-Mathlib Lean 4.34.1 proves the elementary integer inequality and verifies the rational bound comparisons and ordering in `lean/VerifyAll.lean`), `[CITED]` (Bell 1964, Tsirelson 1980, Collins–Gisin 2004, NPA 2007/2008, Pál–Vértesi *Phys. Rev. A* 82, 022116, 2010, PNA 2010, Acín–Massar–Pironio 2012, Clarabel 2024).

## Re-Certified Results (`[COMPUTED]`)

Every quantum upper bound $B \le b_{\max} I$ is witnessed by an exact integer positive-definite dual matrix $M \in \mathbb{Z}^{d \times d}$ satisfying the affine sum-of-squares identity $b_{\max} I - B = \sum_{u,v} (M_{uv} / D_{\text{scale}}) w_u^\dagger w_v$ modulo $[A_x, B_y]=0, A_x^2=B_y^2=I$, with strict positivity certified in exact integers via lower-triangular congruence $B = P M P^T$ and strict Gershgorin diagonal dominance in `scripts/verify_bundle.py` (exact re-certifications of known literature bounds, not new sharper bounds):

| Benchmark | NPA Level | Matrix Dim | Exact Rational Bound | Decimal (12d) | Analytic / Reference Target |
|---|---|---:|---:|---:|---|
| `CHSH_L1` | `1` | 5 | `1414213569887 / 500000000000` | `2.828427139774` | $2\sqrt{2} \approx 2.8284271247$ |
| `Tilted_CHSH_a0.5_L1` | `1` | 5 | `13313708559321 / 4000000000000` | `3.328427139830` | Decoupled $2\sqrt{2} + 1/2$ |
| `Tilted_CHSH_a0.5_L1AB` | `1+AB` | 9 | `11661903897937 / 4000000000000` | `2.915475974484` | $\sqrt{8.5} \approx 2.9154759474$ |
| `I3322_L1AB` | `1+AB` | 16 | `7858467103 / 31250000000` | `0.251470947296` | Hierarchy Level `1+AB` |
| `I3322_L2` | `2` | 28 | `62734951441 / 250000000000` | `0.250939805764` | Hierarchy Level `2` |
| `I3322_L2AAB` | `2+AAB` | 64 | `501752373347 / 2000000000000` | `0.250876186673` | Intermediate `2+AAB` |
| `I3322_L3` | `3` | 88 | `1003503305759 / 4000000000000` | `0.250875826440` | Pál–Vértesi (2010) inf-dim $\approx 0.2508753845$ |

All 7 certificates pass pure-stdlib zero-float verification, **10/10** planted-fault negative controls, zero-Mathlib Lean 4.34.1 `leanchecker VerifyAll` (exit 0) for rational comparisons/ordering, and identical dual-Linux zero-write replay (`Ubuntu-24.04` and `Debian 13`). Infinite-dimensional `I3322` asymptotics remain `OPEN`.
