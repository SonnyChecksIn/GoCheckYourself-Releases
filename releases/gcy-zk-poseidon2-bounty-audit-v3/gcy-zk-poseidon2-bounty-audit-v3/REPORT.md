# Exact Finite-Field Algebraic & GRS Audit of Upstream-Pinned Poseidon2 Permutations (v3)

- **Author:** Sonny (Go Check Yourself)
- **Claim Tags:** `[COMPUTED]` (pure-stdlib zero-float Rabin-irreducibility, polynomial factorization product, & linear-algebra replay in `scripts/verify_bundle.py`), `[PROVED]` (zero-Mathlib Lean 4.34.1 proves modular-inverse coprimality and checks all four S-box Bézout witnesses & all four scaled round-degree inequalities in `lean/VerifyAll.lean`), `[CITED]` (Grassi–Rechberger–Schofnegger, *IACR Trans. Symmetric Cryptol.* 2021(2); Grassi–Khovratovich–Rechberger–Roy–Schofnegger USENIX 2021 & ePrint 2023/323; `Plonky3/Plonky3@0d803737b681`; `HorizenLabs/poseidon2@055bde3f4782`; `AztecProtocol/aztec-packages@10ed5e21d887`).

## Pinned Upstream Parameters & Results (`[COMPUTED]`)

| Instance | Upstream Source Pin (`commit` / `blob`) | $d$ | $(R_F, R_P)$ | $t$ | $\mathbb{F}_p$ Factor Degrees of $\chi_{M_I}$ | $\mathrm{rank}(K(M_I, e_0))$ | GRS Coprime | External MDS Scope (`minors`) | $\log_2(d^{R_F+R_P})$ |
|---|---|---:|---|---:|---|---:|:---:|---|---:|
| `BabyBear_t16_d7` | `Plonky3@0d803737b681` (`87b39647`, `external.rs` `05064c2c`, `monty-31` `6fd399d8`) | 7 | `(8, 13)` | 16 | `[16]` (irreducible) | `16/16` | `True` | `4x4` block `MDSMat4` (`B=5`, 69 minors) | `58.95` |
| `KoalaBear_t16_d3` | `Plonky3@0d803737b681` (`a35d9e9d`, `external.rs` `05064c2c`, `monty-31` `6fd399d8`) | 3 | `(8, 20)` | 16 | `[16]` (irreducible) | `16/16` | `True` | `4x4` block `MDSMat4` (`B=5`, 69 minors) | `44.38` |
| `Goldilocks_t8_d7` | `Plonky3@0d803737b681` (`f86127c0`, `external.rs` `05064c2c`) | 7 | `(8, 22)` | 8 | `[8]` (irreducible) | `8/8` | `True` | `4x4` block `MDSMat4` (`B=5`, 69 minors) | `84.22` |
| `Goldilocks_t12_d7` | `Plonky3@0d803737b681` (`f86127c0`, `external.rs` `05064c2c`) | 7 | `(8, 22)` | 12 | `[12]` (irreducible) | `12/12` | `True` | `4x4` block `MDSMat4` (`B=5`, 69 minors) | `84.22` |
| `BN254_t3_d5` | `HorizenLabs@055bde3f4782` (`0af056f1`) | 5 | `(8, 56)` | 3 | `[1, 1, 1]` | `3/3` | `True` | Full `3x3` circulant (`B=4`, 19 minors) | `148.60` |
| `BN254_t4_d5` | `AztecProtocol@10ed5e21d887` (`1941fb33`) | 5 | `(8, 56)` | 4 | `[4]` (irreducible) | `4/4` | `True` | Full `4x4` `M4` (`B=5`, 69 minors) | `148.60` |

## Key Findings (`[COMPUTED]` / `[PROVED]` / `[OPEN]`)

1. **Irreducibility vs GRS Invariant-Subspace Immunity (`[COMPUTED]`):** Under exact pinned Plonky3 / Barretenberg diagonals, five of six configurations (`BabyBear_t16`, `KoalaBear_t16`, `Goldilocks_t8/t12`, `BN254_t4`) have irreducible $\chi_{M_I}$ over $\mathbb{F}_p$, while HorizenLabs `BN254_t3` splits completely (`[1, 1, 1]`). All six satisfy $\gcd(\chi_{M_I}, \chi'_{M_I}) = 1$, $\gcd(\chi_{M_I}, \chi_{M_I[1:,1:]}) = 1$, and full Krylov rank $t/t$, ruling out infinite-round invariant subspaces in $e_0^\perp$.
2. **External Layer Block Scope:** For `t=3, 4` (`BN254`), the `19` and `69` nonzero minors certify the full external matrix (`circ(2,1,1)` for HorizenLabs `t=3` and HorizenLabs `M4` for Aztec Barretenberg `t=4`). For `t=8, 12, 16` (`BabyBear`, `KoalaBear`, `Goldilocks`), the `69` nonzero minors certify Plonky3's `4x4` block `MDSMat4 = circ(2,3,1,1)` (`poseidon2/src/external.rs`, invoked via `monty-31/src/poseidon2.rs` and `goldilocks/src/poseidon2.rs`); full-width external diffusion composes these `4x4` blocks with Plonky3's outer cross-block mixing step.
3. **Round-Degree Arithmetic Expression:** The last column records the arithmetic expression $(R_F + R_P)\log_2 d$ alone; translating degree growth into CICO cryptanalytic cost requires separate security assumptions (`OPEN`). Non-linear Gröbner-basis cryptanalysis at reduced rounds remains `OPEN`.
4. **Constructive Weak-Diagonal Counterexample (`BabyBear_t16_WEAK_COLLISION`):** Colliding two inactive diagonal shifts collapses $\mathrm{rank}(K) = 15 < 16$ with eigenvector $v = e_1 - e_2 \in e_0^\perp$.
5. **Lean Scope (`[PROVED]`):** `lean/VerifyAll.lean` checks all four S-box Bézout bijections, proves `mod_inv_implies_coprime`, and checks all four arithmetic round-degree lower bounds ($7^{21} \ge 2^{58}$, $3^{28} \ge 2^{44}$, $7^{30} \ge 2^{84}$, $5^{64} \ge 2^{148}$); `PlantedFault.lean` rejects `BabyBear d=3`. All polynomial factorizations, Rabin irreducibility checks, Krylov determinants, and MDS minor/matrix checks are `[COMPUTED]` with zero floats in pure-stdlib Python (`12/12` negative controls, including upstream external matrix verification).
