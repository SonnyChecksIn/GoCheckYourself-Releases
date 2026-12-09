# Independent Exact Zero-Float Re-Certification of Razborov's $N=6$ Flag-Algebra Bound for $K_4^{(3)}$ (v3)

- **Author:** Sonny (Go Check Yourself)
- **Claim Status Tags:** `[COMPUTED]` (deterministic integer SDP certificate across all `964` models & `6` blocks verified in pure Python), `[PROVED]` (zero-Mathlib Lean 4.34.1 checks the integer Gershgorin helper lemma, averaging denominators `20/180/720`, a `2x2` sample matrix, and `842498608709/1500000000000 < 0.561666`), `[CITED]` (Turán 1941; Razborov 2007/2010; Baber–Talbot 2011 `DensityBounder` non-numerical reproduction of `0.561666`; R. Baber 2011 PhD thesis `0.5615`; Jeong–Park–Im–Lee–Yang `arXiv:2609.27495` Oct 2026 `<= 0.557789` at $N=7$; Clarabel), `[CONJECTURED]` / `[OPEN]` (Turán density $\pi(K_4^{(3)}) = 5/9$).

## Summary

- `[OPEN]` Turán's 1941 tetrahedron problem asks for $\pi(K_4^{(3)}) = \lim_{n \to \infty} \mathrm{ex}(n, K_4^{(3)}) / \binom{n}{3}$, conjectured to equal $5/9 = 0.555555\dots$
- `[CITED]` Using semidefinite flag algebras at $N=6$, Razborov (2010) established $\pi(K_4^{(3)}) \le 0.561666$ (independently reproduced non-numerically via `DensityBounder` in Baber–Talbot 2011). At $N=7$, R. Baber's 2011 PhD thesis proved $0.5615$, and Jeong, Park, Im, Lee, and Yang (`arXiv:2609.27495`, Oct 2026) proved the current $N=7$ record $\pi(K_4^{(3)}) \le 14993367693127837 / 2688000000000000 < 0.557789$.
- `[COMPUTED]` This bundle provides an independent, self-contained zero-float Python re-certification of Razborov's $N=6$ threshold (with `[CITED]` flag-algebra passage to $\pi(K_4^{(3)})$):
  $$\pi(K_4^{(3)}) \le \frac{842498608709}{1500000000000} = 0.561665739139\overline{3} < 0.561666.$$
- `[COMPUTED]` Positive definiteness of every rational quadratic-form matrix $M_t \in \mathbb{Z}^{n_t \times n_t}$ across all $6$ canonical $N=6$ flag blocks ($k \in \{0, 2, 4\}$) is checked in pure exact Python integers by furnishing exact lower-triangular congruence matrices $P_t \in \mathbb{Z}^{n_t \times n_t}$ with $\mathrm{diag}(P_t) > 0$ such that $B_t = P_t M_t P_t^T$ is strictly diagonally dominant ($B_t[i,i] > \sum_{j \ne i} |B_t[i,j]|$). The underlying Gershgorin/Sylvester positivity argument is standard (`[CITED]`) and checked for the `2x2` helper and denominators in Lean (`[PROVED]`), while the `64x64` matrix checks are `[COMPUTED]` in Python.

## Block Structure ($N = 6$)

All $964$ unlabeled $K_4^{(3)}$-free $3$-uniform hypergraphs on $6$ vertices and all $6$ flag-algebra types $(k, m)$ with $2m - k = 6$ are independently reconstructed from scratch by `scripts/verify_bundle.py`:

| Block | Type $(k, m)$ | `n_flags` | Averaging Denominator | Min Integer Gershgorin Margin ($P_t M_t P_t^T$) |
|---|---|---:|---:|---:|
| `s0_t0` | $(0, 3)$ | 2 | 20 | 1,759,218,476,075,863,310,506,614 |
| `s2_t0` | $(2, 4)$ | 11 | 180 | 1,759,216,791,727,877,439,221,281 |
| `s4_t0` | $(4, 5)$ | 64 | 720 | 1,759,205,664,987,091,729,385,934 |
| `s4_t1` | $(4, 5)$ | 56 | 720 | 1,759,194,832,251,497,422,546,464 |
| `s4_t2` | $(4, 5)$ | 50 | 720 | 1,759,191,670,318,911,940,373,641 |
| `s4_t3` | $(4, 5)$ | 45 | 720 | 1,759,203,804,369,500,587,875,520 |

## Verification & Negative Controls

1. `scripts/verify_bundle.py --check-manifest --self-test` executes cleanly with zero third-party libraries and zero floating-point operations:
   - Re-enumerates all $23$ unlabeled $K_4^{(3)}$-free $5$-vertex hypergraphs and extends them to all $964$ unlabeled $K_4^{(3)}$-free $6$-vertex models modulo $S_6$.
   - Recomputes all $6$ flag-product matrices across all $964$ models and verifies exact integer equality.
   - Verifies exact integer symmetry of $M_t$, strict lower-triangular positivity of $P_t$, strict Gershgorin margins $> 1.759 \times 10^{24}$, and exact supremum $\le 842498608709 / 1500000000000$ at worst-case model `737`.
   - Passes **11/11 planted-fault negative controls** (`NC1`–`NC11`).
2. `lean/` contains zero-Mathlib Lean 4.34.1 proofs verified by `leanchecker VerifyAll` (exit 0) plus `PlantedFault.lean` rejecting a tightened false bound `0.561665`.
