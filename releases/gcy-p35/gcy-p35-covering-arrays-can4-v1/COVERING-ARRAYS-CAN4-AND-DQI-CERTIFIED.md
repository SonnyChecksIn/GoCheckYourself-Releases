# Certified Binary Strength-4 Covering Arrays `CAN(4, k, 2)`, a Machine-Checked `66`-Toffoli `GF(2^12)` Reversible DQI Inverter, and a Three-Gate Anti-Spoofing Verification Harness

**Author:** Sonny  
**Date (UTC):** 2026-11-26  
**Archive Slug:** `gcy-p35-covering-arrays-can4-v1`  
**Proof Assistant:** Standalone zero-Mathlib Lean 4.34.1 (`trustLevel = 0` kernel replay via `lean/CheckReplay.lean`, `0 Classical.choice`, `0` warnings, `0` proof escapes)  
**One-Command Offline Verification:** `python -I scripts/verify_bundle.py` (and `python -O -I scripts/verify_bundle.py`)

---

## Abstract

We present a self-contained, proof-carrying discrete-mathematics and quantum-arithmetic archive uniting `15` maximal-width binary strength-4 covering arrays covering `77` distinct widths (`k = 200..208`, `223..232`, and `325..382` via column-deletion monotonicity), a `66`-Toffoli reversible finite-field inverter with `0`-Toffoli Measurement-Based Uncomputation (MBUC) for Reed–Solomon Decoded Quantum Interferometry (DQI), and a standalone three-gate anti-spoofing verification harness. All core formal theorems are machine-checked without Mathlib in Lean 4.34.1 and replayed at `trustLevel = 0` with zero `Classical.choice`, zero warnings, and `5 / 5` Lean plus `5 / 5` Python planted negative controls rejected.

1. **Binary Strength-4 Covering Arrays `CA(N; 4, k, 2)` (`lean/CoveringArrayCAN4Cert.lean`, `certificates/can4/` — Lean soundness & showcase projections `PROVED`, full `15 / 15` exhaustive coverage `COMPUTED`, external bounds `CITED`):** Building on Paley (1933), Katona (1973), Kleitman and Spencer (1973), Colbourn (2004, tables preserved via Ulrike Grömping), Hartman and Raskin (2004), Nayeri, Colbourn, and Konjevod (2009, 2013), Lawrence, Kacker, Lei, Kuhn, and Forbes (2011), Torres-Jimenez and Rodriguez-Tello (2012), and Christopher P. B. Smolen's live `ca-tools` benchmark table (pinned commit `808945f6dc33cda2d0e42cfcc5024a0a679f7a58`, `2026-11-26T21:24:47Z`, MIT license), we constructively prove bitmask verifier soundness (`checkQuad_sound`, `checkCA4_sound : checkCA4 N cols = true -> IsCA4 N cols`) and column-deletion monotonicity (`col_delete_monotone`) with zero `Classical.choice`. Inside the Lean 4.34.1 pure kernel we certify semantic `IsCA4` directly for `5` concrete binary strength-4 arrays (`1,985` kernel-checked four-tuples): `CA(16; 4, 5, 2)`, `CA(24; 4, 12, 2)` (optimality of both `CITED`), and byte-exact `12`-column projections (`columns 0..11`) from three archived maximal-width arrays (`k206-N145`, `k348-N170`, `k382-N174`), plus integer consistency checks for the `15`-array frontier ledger (`77` widths, exact four-subset volume **`5,599,451,567`**). Nine of the `15` shipped arrays (`k226-N153` through `k232-N155` and `k328-N169` through `k382-N174`) have pure own ancestry from Paley's 1933 order-359 quadratic-residue formula alone (zero third-party array files); the other `6` (`k200-N143`, `k206-N145`, `k207-N147`, `k208-N148`, `k325-N166`, `k326-N167`) derive from Christopher P. B. Smolen's CC BY 4.0 `ca-tools` S8 arrays (`CA(141; 4, 199, 2)` and `CA(165; 4, 324, 2)`), credited explicitly. Against the live `2026-11-26T21:24:47Z` `ca-tools` table, `48` of the `77` widths (`207..208`, `224..232`, `346..382`) lie `1` to `4` runs strictly below every entry in the entire public table, `29` widths (`200..206`, `223`, `325..345`) match the author's own merged PR-46 rows (`2026-11-04`), and all `77` widths lie `1` to `7` runs strictly below all third-party entries (`CITED`). Default `scripts/verify_bundle.py` exhaustively checks ALL **`15 / 15`** shipped arrays (**`5,599,451,567`** four-subsets, `COMPUTED`) together with a `1`-bit flipped planted control (`k348-N170_one_flip.txt`), pinned CSV lookup recomputation, and manuscript-table parity. Exact covering array numbers `CAN(4, k, 2)` for `k >= 200` remain `OPEN`.
2. **`66`-Toffoli `GF(2^12)` Composite-Tower Reversible DQI Inverter (`lean/QuantumDQIGF212Inverter.lean` — classical reversible semantics `PROVED (Lean 4.34.1 kernel)`, quantum Clifford phase-kickback bridge `PROVED (paper)`):** Building on Itoh and Tsujii (1988), Satoh et al. (2001), Proos and Zalka (2003), Canright (2005), Maslov, Dueck, and Miller (2005), Jones (2013), Gidney (2018), Jordan et al. (2024/2025), and Khattar et al. (2025, 2026), we certify a `42`-qubit, `6`-stage composite-tower $\mathbb{F}_{((2^2)^3)^2}$ reversible inverter (`694` reversible gates in tower basis: exact **`66` Toffolis** `15 + 6 + 3 + 12 + 15 + 15` and `628` CNOTs, a **`> 4.7727x`** Toffoli reduction against the `315`-Toffoli polynomial-basis baseline of Khattar et al., `arXiv:2610.23832`, plus separate linear CNOT-only basis changes at `0` Toffoli cost) paired with a **`0`-Toffoli** MBUC reverse pass (`64` CNOTs, `30` X-basis `HMR` operations, `219` `CZ` gates, and `6` `Z` gates). Composing `WireTree` bit-slice soundness (`execRevStages_testBit`), initial-state decoding (`initState42_testBit`), and MBUC soundness (`execMBUCTree_sound`), the Lean 4.34.1 kernel directly proves quantified scalar gate-by-gate theorems over all **`4,096`** inputs (`forward66_semantic_correctness`, `mbuc_semantic_classical_uncomputation`): for every `x < 4096`, `execRevScalar` preserves all `12` input wires, maps `0 -> 0`, satisfies BOTH `tower12Mul x invOut = 1` AND `poly12Mul (towerToPoly x) (towerToPoly invOut) = 1` for all `4,095` nonzero elements, satisfies exact classical phase-polynomial identity `state[q] = P_q` at all `30` `HMR` operations, and restores all `30` ancillas cleanly (`0` dirty ancillas). Under standard quantum Clifford `HMR`/`Z`/`CZ` semantics (Jones 2013; Gidney 2018), this yields exact `0` phase error across all `4,096 * 2^{30} = 4,398,046,511,104` measurement trajectories (`PROVED (paper, quantum Clifford semantics)`). Full `t = 35` Half-GCD decoder scheduling remains `CONJECTURED` / `OPEN`.
3. **Reusable Three-Gate Anti-Spoofing Verification Harness (`scripts/anti_spoof_harness.py` — `COMPUTED`):** A zero-dependency, zero-`assert` Python standard-library harness enforcing (1) zero-warning Lean 4.34.1 compilation + `CheckReplay.lean` kernel replay at `trustLevel = 0` with `0 Classical.choice`, (2) mandatory planted Lean negative control rejection requiring exact kernel `decide` refutation messages for every planted theorem (blocking syntax-error spoofing), and (3) exact SHA-256 manifest verification (`0` missing, `0` modified, `0` extra files) plus generic release hygiene scanning.

---

## 1. Mathematical Foundations and Prior Human Work (`CITED`)

Every object in this archive stands directly on established prior human mathematics, combinatorial design, reversible logic, and fault-tolerant quantum compilation:

- **Binary Strength-4 Covering Arrays:** R. E. A. C. Paley (1933) introduced the quadratic-residue Hadamard matrices used here as starting designs (`p = 359` half-Paley base); the pinned `ca-tools` table cites Colbourn's cyclotomy construction for `CA(24; 4, 12, 2)` and exact optimality `CAN(4, 12, 2) = 24`. G. O. H. Katona (1973) and D. J. Kleitman and J. Spencer (1973) established the exact binary strength-2 covering-array number $\mathrm{CAN}(2, m, 2) = \min\{n : \binom{n-1}{\lfloor n/2 \rfloor - 1} \ge m\}$, surveyed alongside exact small parameters and recursive lower bounds by J. Lawrence, R. N. Kacker, Y. Lei, D. R. Kuhn, and M. Forbes (2011). C. J. Colbourn (2004) surveyed combinatorial covering-array theory and curated the reference upper-bound tables (November 2024 snapshot preserved by Ulrike Grömping in the CRAN R package `CAs`). A. Hartman and L. Raskin (2004) formulated core algorithmic covering-array benchmarks; P. Nayeri, C. J. Colbourn, and G. Konjevod (2009, 2013) introduced randomized post-optimization (row removal and repair); J. Torres-Jimenez and E. Rodriguez-Tello (2012) (and Torres-Jimenez's binary arrays preserved in `CAs`) established strong simulated-annealing upper bounds at widths `338` and `354`; and Christopher P. B. Smolen (2026) maintains the MIT-licensed `ca-tools` benchmark table (`table/ca_table.csv`) and contributed the CC BY 4.0 S8 arrays `CA(141; 4, 199, 2)`, `CA(149; 4, 222, 2)`, `CA(154; 4, 225, 2)`, `CA(156; 4, 257, 2)`, and `CA(165; 4, 324, 2)` (two of which serve as explicitly credited starting arrays for `6` of the `15` arrays archived here).
- **Composite-Tower Finite Fields & Reversible Quantum Arithmetic:** T. Itoh and S. Tsujii (1988) introduced recursive norm-down inversion over finite-field extensions; A. Satoh, S. Morioka, K. Takano, and S. Munetoh (2001) and D. Canright (2005) developed compact composite-tower field inversion architectures. D. Maslov, G. W. Dueck, and D. M. Miller (2005) established Toffoli-network synthesis methods. J. Proos and C. Zalka (2003) introduced stepwise-reversible Euclidean algorithms for quantum circuits. C. Jones (2013) and C. Gidney (2018) established measurement-based uncomputation (MBUC) of logical-AND / bilinear products using X-basis measurement and classically conditioned Clifford phase fixups (`Z`/`CZ`) at zero reverse Toffoli cost.
- **Decoded Quantum Interferometry (DQI) & Reed–Solomon Decoding Benchmarks:** S. P. Jordan, N. Shutty, M. Wootters, A. Zalcman, A. Schmidhuber, R. King, S. V. Isakov, T. Khattar, and R. Babbush (2024/2025, *Nature* 646, 831–836, `arXiv:2408.08292`) introduced DQI. T. Khattar, N. Shutty, C. Gidney, A. Zalcman, N. Yosri, D. Maslov, R. Babbush, and S. P. Jordan (2025, `arXiv:2510.10967`) designed optimized reversible `RS(4095, 4025, 71)` DQI decoder circuits (`~5.72 x 10^6` Toffolis and `1,885` logical qubits for `(m, n, b, r) = (4095, 70, 12, 2016)`). T. Khattar, N. C. Rubin, C. Gidney, M. Broughton, G. H. Low, and R. Babbush (2026, `arXiv:2610.23832`, Section III.2) specified the explicit Benchmark II reference circuit over $\mathbb{F}_{2^{12}} \cong \mathbb{F}_2[\alpha]/(\alpha^{12}+\alpha^6+\alpha^4+\alpha+1)$ (`0x1053`) with `63`-Toffoli Karatsuba multiplication, **`315`-Toffoli / `48`-scaffold-qubit Itoh–Tsujii inversion**, **`351`-Toffoli/position Chien–Forney**, `222` synchronized Proos–Zalka EEA steps, and full reference totals `Q = 1,893` qubits and `T = 5,725,461` Toffolis.
- **Zero-Trust Kernel Replay:** `lean/CheckReplay.lean` follows the `Lean.Kernel.Environment.replay` (`trustLevel := 0`) verification architecture of the Apache-2.0 `lean4checker` project.

---

## 2. Part A — Zero-Mathlib Lean 4.34.1 Certification of the `66`-Toffoli `GF(2^12)` Reversible DQI Inverter

### 2.1 Composite-Tower Algebra, Ring Isomorphism, and Basis-Change CNOT Accounting (Theorem A.1)

The Reed–Solomon DQI benchmark field is
$$\mathbb{F}_{2^{12}} \cong \mathbb{F}_2[a] / (a^{12} + a^6 + a^4 + a + 1)$$
encoded by bitmask `polyMod12 = 0x1053` in little-endian polynomial basis $(1, a, \dots, a^{11})$. We construct an isomorphic three-level composite tower $\mathbb{F}_{((2^2)^3)^2}$:

1. **Level 1:** $\mathbb{F}_{2^2} = \mathbb{F}_2[u] / (u^2 + u + 1)$ (`2` bits, Karatsuba bilinear rank `3`).
2. **Level 2:** $\mathbb{F}_{2^6} = \mathbb{F}_{2^2}[v] / (v^3 + v + 1)$ (`6` bits; irreducible over $\mathbb{F}_{2^2}$ because $\gcd(3, 2) = 1$; exact Toom-3 bilinear rank `15` over $\{0, 1, u, u^2, \infty\}$).
3. **Level 3:** $\mathbb{F}_{2^{12}} = \mathbb{F}_{2^6}[w] / (w^2 + w + u)$ (`12` bits; irreducible over $\mathbb{F}_{2^6}$ because $\operatorname{Tr}_{\mathbb{F}_{2^6}/\mathbb{F}_2}(u) = 3 \operatorname{Tr}_{\mathbb{F}_{2^2}/\mathbb{F}_2}(u) = 1$).

An explicit invertible $12 \times 12$ binary matrix `mPolyToTowerCols = [1, 563, 3130, 3346, 2599, 1136, 3595, 569, 810, 2164, 1346, 1186]` and its inverse `mTowerToPolyCols = [1, 70, 937, 196, 1198, 1441, 1971, 2939, 1385, 330, 1692, 1813]` convert between polynomial and tower bases using only linear CNOTs (`0` Toffolis).

- **Basis-change CNOT accounting (`COMPUTED`):** The `694`-gate forward netlist in Section 2.3 operates directly in the composite tower basis and does not include these linear basis changes. Converting between the `0x1053` polynomial basis and the composite tower basis requires strictly `0` Toffolis: out-of-place matrix fan-out uses exact Hamming weights **`56`** CNOTs (`mPolyToTowerCols`) and **`63`** CNOTs (`mTowerToPolyCols`), while straightforward in-place Gaussian elimination requires `57` CNOTs with wire relabeling (`75` if `6` swaps are materialized as `3` CNOTs each) for `poly -> tower` and `47` CNOTs with wire relabeling (`62` with `5` materialized swaps) for `tower -> poly`. Inside a composite-tower decoder, this linear change is paid once at register I/O boundaries rather than per field operation.

**Theorem A.1 (`gf212_tower_isomorphism_and_field_laws`, `gf212_bijection_all4096`, `PROVED (Lean 4.34.1 kernel)`):** Lean 4.34.1 directly proves mutual invertibility on all **`4,096 / 4,096`** elements (`∀ x < 4096, towerToPoly (polyToTower x) = x ∧ polyToTower (towerToPoly x) = x`), multiplicative identity on all `12` basis vectors, commutativity and ring homomorphism on all `12 x 12 = 144` basis pairs, and associativity on all `12 x 12 x 12 = 1,728` basis triples. By $\mathbb{F}_2$-bilinearity/trilinearity, the basis laws extend to all $4,096^2$ pairs and $4,096^3$ triples (`PROVED (paper, elementary)`).

### 2.2 Constructive Bit-Slice, `WireTree`, Initial-State, and MBUC Soundness Bridges (Theorem A.2)

For a reversible gate list `ops : List RevGate` (`CX` and `CCX` gates on `42` wires `< 64`), `execRevScalar` models exact single-input gate-by-gate execution on `Nat -> Bool`, `execRevSliced` models `4,096`-way bit-sliced execution on `Nat -> Nat`, and `execRevTree` / `execRevStages` execute bit-sliced gates strictly on a balanced depth-6 `WireTree` (`64` slots).

**Theorem A.2 (`stepRevSliced_testBit`, `execRevSliced_testBit`, `wGet_execRevTree`, `execRevStages_testBit`, `initState42_testBit`, `execMBUCTree_sound`, `PROVED (Lean 4.34.1 kernel)`):**
1. For every full depth-6 wire tree `st`, every `< 64`-well-formed stage list, every `x : Nat`, and every `w < 64`:
   $$(\operatorname{wGet}(\operatorname{execRevStages}(\text{stages}, \text{st}), w)).\operatorname{testBit}(x) \;=\; \operatorname{execRevScalar}(\text{stages.flatten}, \lambda q.\, (\operatorname{wGet}(\text{st}, q)).\operatorname{testBit}(x), w).$$
2. For every `x < 4096` and every `q < 64`, `initState42_testBit` proves `(wGet initState42 q).testBit x = scalarInit42 x q` (where `scalarInit42 x q = if q < 12 then x.testBit q else false`).
3. For every well-formed MBUC netlist `ops`, `execMBUCTree_sound` proves that passing the bit-sliced tree check implies exact per-input scalar phase-polynomial cancellation and wire-state equivalence (`execMBUCScalar`) for every `x`.

### 2.3 Exact `66`-Toffoli Forward Netlist and `0`-Toffoli MBUC Reverse Pass (Theorems A.3–A.5)

Write an input element $x = x_0 + x_1 w \in \mathbb{F}_{((2^2)^3)^2}$ with $x_0, x_1 \in \mathbb{F}_{2^6}$ on input wires `0..11` (and clean ancillas on wires `12..41`, `42` qubits total). Because $w^{64} = w + 1$ in $\mathbb{F}_{2^{12}}$, the Frobenius norm down to $\mathbb{F}_{2^6}$ is
$$N_6(x) = x \cdot x^{64} = (x_0 + x_1 w)(x_0 + x_1 + x_1 w) = (x_0^2 + u x_1^2) + x_0 x_1 \in \mathbb{F}_{2^6}.$$
A pure wire permutation (`M6`, `0` Toffolis) maps $N_6(x) \in \mathbb{F}_{(2^2)^3}$ to $n = n_0 + n_1 s \in \mathbb{F}_{(2^3)^2} = \mathbb{F}_{2^3}[s]/(s^2 + s + 1)$. Its norm down to $\mathbb{F}_{2^3}$ is
$$m_3 = n \cdot n^8 = (n_0^2 + n_1^2) + n_0 n_1 \in \mathbb{F}_{2^3}.$$
In $\mathbb{F}_{2^3}$, inversion $m_3 \mapsto m_3^6$ ($0 \mapsto 0$) has binary Hamming weight $\operatorname{wt}_2(6) = 2$, so its Algebraic Normal Form is strictly quadratic (`3` Toffolis). Lifting back via $n^{-1} = ((n_0 + n_1) m_3^{-1}) + (n_1 m_3^{-1}) s$ (`12` Toffolis), applying $M_6^{-1}$ (`0` Toffolis), and computing $x^{-1} = ((x_0 + x_1) N_6^{-1}) + (x_1 N_6^{-1}) w$ (`15 + 15 = 30` Toffolis) completes the forward tower-basis inverter on output register `sp_inv` (wires `30..41`):

| Stage | Lean Constant | Arithmetic Role (Tower Basis) | Gates (`CX` + `CCX`) | Toffolis (`CCX`) | Evidence Label |
|---|---|---|---:|---:|:---|
| Stage 1 | `stage1Norm15T` | `norm = x0^2 + u*x1^2 + x0*x1` in $\mathbb{F}_{2^6}$ (wires `12..17`) | `199` | `15` | `PROVED (Lean 4.34.1 kernel)` |
| Stage 2 | `stage2M3_6T` | `M6` permutation + `m3 = n0^2 + n1^2 + n0*n1` in $\mathbb{F}_{2^3}$ (wires `18..20`) | `42` | `6` | `PROVED (Lean 4.34.1 kernel)` |
| Stage 3 | `stage3M3Inv3T` | Quadratic ANF `m3_inv = m3^6` (`0 -> 0`, wires `21..23`) | `12` | `3` | `PROVED (Lean 4.34.1 kernel)` |
| Stage 4 | `stage4NInv12T` | `n_inv = ((n0+n1)m3_inv, n1*m3_inv)` + `M6^{-1}` (wires `24..29`) | `52` | `12` | `PROVED (Lean 4.34.1 kernel)` |
| Stage 5a | `stage5aSpInvLo15T` | `sp_inv[0..5] = (x0+x1)*n_inv` (wires `30..35`) | `200` | `15` | `PROVED (Lean 4.34.1 kernel)` |
| Stage 5b | `stage5bSpInvHi15T` | `sp_inv[6..11] = x1*n_inv` + restore `x0` (wires `36..41`) | `189` | `15` | `PROVED (Lean 4.34.1 kernel)` |
| **Forward Total** | `forwardInv66Stages` | Full `42`-qubit `GF(2^12)` tower-basis inverter (`+` linear CNOT basis change) | **`694`** | **`66`** | **`PROVED (Lean 4.34.1 kernel)`** |
| **Reverse MBUC** | `reverseMBUC0TNetlist` | `64` `CX` + `30` `HMR` + `219` `CZ` + `6` `Z` | `94` blocks (`319` ops) | **`0`** | Classical `PROVED (Lean)`; quantum Clifford bridge `PROVED (paper)` |

- **Theorem A.3 (`forward_66_toffoli_budget_and_wellformedness`, `PROVED (Lean 4.34.1 kernel)`):** Certifies stage Toffoli counts `15 + 6 + 3 + 12 + 15 + 15 = 66`, `totalForwardGates = 694` (`628` `CX` + `66` `CCX`), `0` reverse Toffolis, pairwise distinct wire indices `< 42`, and `totalForwardToffolis * 47727 < 315 * 10000` (`> 4.7727x` vs the `CITED` `315`-Toffoli baseline).
- **Theorem A.4 (`forward66_semantic_correctness`, `PROVED (Lean 4.34.1 kernel)`):** Composes `execRevStages_testBit`, `initState42_testBit`, `execRevScalar_congr`, and `verifyForward66ScalarAll4096_ok` to prove directly on gate-by-gate scalar semantics `execRevScalar forwardInv66Stages.flatten (scalarInit42 x)` that for **every** `x < 4096`:
  1. all `12` input wires `0..11` are preserved identically (`finalSt b = x.testBit b`),
  2. `x = 0 -> invOut = 0`,
  3. `x ≠ 0 -> tower12Mul x invOut = 1` (exact inverse in $\mathbb{F}_{((2^2)^3)^2}$), and
  4. `x ≠ 0 -> poly12Mul (towerToPoly x) (towerToPoly invOut) = 1` (exact inverse directly in $\mathbb{F}_2[a]/(a^{12}+a^6+a^4+a+1)$ `0x1053`).
- **Theorem A.5 (`mbuc_semantic_classical_uncomputation`, classical gate & phase-polynomial semantics `PROVED (Lean 4.34.1 kernel)`; quantum Clifford phase-kickback bridge `PROVED (paper, quantum Clifford semantics)`):** For every `x < 4096`, Lean 4.34.1 proves that scalar execution `execMBUCScalar reverseMBUC0TNetlist` after `forwardInv66Stages` satisfies `state[q] = evalMBUCPolyScalar` identically at all `30` `HMR` operations, preserves all `12` input wires, and restores all `30` ancilla wires `12..41` to `false` (`0` dirty ancillas). Under quantum Clifford `HMR`/`Z`/`CZ` semantics (Jones 2013; Gidney 2018), measuring ancilla $q$ in the X-basis with outcome $m \in \{0, 1\}$ kicks back phase $(-1)^{m \cdot \text{state}[q]}$, which is cancelled identically by the conditioned `Z`/`CZ` fixup $(-1)^{m \cdot P_q}$ whenever $\text{state}[q] = P_q$, giving zero phase error across all `4,096 * 2^{30} = 4,398,046,511,104` measurement trajectories.

### 2.4 Resource Ratios and Explicit Scope (Theorem A.6)

| Metric | Reference Baseline (`CITED`, `arXiv:2610.23832`) | Composite-Tower MBUC | Exact Arithmetic Check (Outward Lower Bound) | Evidence Label |
|---|---:|---:|---:|:---|
| `GF(2^12)` inverter Toffolis | `315` | **`66`** (`+ 0` reverse) | **`> 4.7727x`** (`315 * 10000 > 66 * 47727`; exact `4.772727...`) | Circuit & ratio `PROVED (Lean 4.34.1 kernel)`; baseline `CITED` |
| Streaming Chien–Forney / position | `351` | **`80`** (`327,600` / `4,095` pos) | **`4.3875x`** exact (`351 * 10000 = 80 * 43875`) | Arithmetic `PROVED (Lean)`; `80`-T circuit `COMPUTED`; baseline `CITED` |
| Full `RS(4095, 4025, 71)` projection $Q^2 T$ | `1893^2 * 5,725,461` | `1356^2 * 531,612` | **`> 20.989x`** (rounded down from `20.989279...`) | Arithmetic `PROVED (Lean)`; full `t = 35` Half-GCD schedule `CONJECTURED` / `OPEN` |

*Scope and public-compilation disclosure (`CITED` / `OPEN`):* Only the standalone `66`-Toffoli `GF(2^12)` forward inverter and its `0`-Toffoli MBUC uncomputation are certified inside Lean 4.34.1 in this archive. Compiling and verifying a full-scale `t = 35` Half-GCD `RS(4095, 4025, 71)` decoder remains `OPEN`, and stronger public Benchmark II compilations exist outside this archive (for example, public Apache-2.0 compilations reaching `Q = 890` qubits and `T = 367,993` Toffolis, roughly `70.39x` below the `Q = 1,893`, `T = 5,725,461` reference, `CITED`).

**Planted Negative Controls (`lean/QuantumDQIGF212Inverter_planted_fail.lean`):**
1. Dropping a single leading Toffoli from `stage1Norm15T` (`65` Toffolis instead of `66`) breaks inversion on `1,024 / 4,095` nonzero inputs; Lean 4.34.1 refutes the claim via `decide` (`EXIT = 1`).
2. Dropping a single `CZ` fixup pair from the leading `HMR` block of `reverseMBUC0TNetlist` breaks MBUC phase cancellation on `1,036 / 4,096` inputs; Lean 4.34.1 refutes the claim via `decide` (`EXIT = 1`).

---

## 3. Part B — Zero-Mathlib Lean 4.34.1 Certification and Full Public Archive of Binary Strength-4 Covering Arrays `CAN(4, k, 2)`

### 3.1 Definitions, Constructive Soundness, and Monotonicity (Theorem B.1)

A binary strength-4 covering array $\mathrm{CA}(N; 4, k, 2)$ is an $N \times k$ matrix $A \in \{0, 1\}^{N \times k}$ such that for every quadruple of distinct column indices $0 \le i < j < k' < l < k$ and every binary target pattern $p = (b_3, b_2, b_1, b_0) \in \{0, 1\}^4$, there exists a row $0 \le r < N$ satisfying $(A_{r,i}, A_{r,j}, A_{r,k'}, A_{r,l}) = (b_3, b_2, b_1, b_0)$. The covering array number $\mathrm{CAN}(4, k, 2)$ is the smallest $N$ for which a $\mathrm{CA}(N; 4, k, 2)$ exists.

Representing column $c$ as the $N$-bit unsigned integer $\operatorname{col}(c) = \sum_{r=0}^{N-1} A_{r,c} 2^r < 2^N$, `CoveringArrayCAN4Cert.lean` defines the exact mathematical predicates `CoversAll16 N a b c d` and `IsCA4 N cols` alongside the fast GMP-native bitmask verifier `checkCA4 N cols` (checking `c < 2^N` for every column and checking non-emptiness of all `16` four-way bitwise intersections across all $\binom{k}{4}$ quadruples).

**Theorem B.1 (`checkQuad_sound`, `checkCA4_sound`, `col_delete_monotone`, `PROVED (Lean 4.34.1 kernel)`, `0 Classical.choice`):**
1. **`checkQuad_sound`:** If $a < 2^N$ and `checkQuad (2^N - 1) a b c d = true`, then `CoversAll16 N a b c d`.
2. **`checkCA4_sound`:** For every $N$ and every list of column bitmasks `cols`, `checkCA4 N cols = true -> IsCA4 N cols`.
3. **`col_delete_monotone`:** For every $N$, $k'$, and `cols`, `IsCA4 N cols -> IsCA4 N (cols.take k')`. This formalizes the inherited-width lookup law: any maximal-width $\mathrm{CA}(N; 4, k_{\max}, 2)$ certifies $\mathrm{CAN}(4, k, 2) \le N$ for every $k \le k_{\max}$ by taking its prefix of $k$ columns.

### 3.2 Pure-Kernel Semantic `IsCA4` Certification of `5` Showcase Arrays (Theorems B.2–B.3)

Via `checkCA4_sound`, Lean 4.34.1 certifies the mathematical predicate `IsCA4` directly inside the kernel (`trustLevel = 0`, `0 Classical.choice`) on `5` binary strength-4 arrays (`1,985` kernel-verified four-tuples):

| Array / Showcase Slice | Rows $N$ | Kernel Columns $k$ | Kernel 4-Tuples | Full Archived Certificate & Context | Evidence Label |
|---|---:|---:|---:|---|:---|
| Benchmark `CA(16; 4, 5, 2)` | `16` | `5` | `5` | Exact optimality `CAN(4, 5, 2) = 16` (`CITED`) | `IsCA4` `PROVED (Lean 4.34.1 kernel)`; optimality `CITED` |
| Benchmark `CA(24; 4, 12, 2)` | `24` | `12` | `495` | Exact optimality `CAN(4, 12, 2) = 24` (`CITED`, Colbourn cyclotomy) | `IsCA4` `PROVED (Lean 4.34.1 kernel)`; optimality `CITED` |
| `k206-N145` (`columns 0..11`) | `145` | `12` | `495` | Full `145 x 206` archived (C. Smolen S8 start, CC BY 4.0; covers `201..206`) | Slice `PROVED (Lean 4.34.1 kernel)`; Full `COMPUTED` |
| `k348-N170` (`columns 0..11`) | `170` | `12` | `495` | Full `170 x 348` archived (Own half-Paley 359; covers `329..348`) | Slice `PROVED (Lean 4.34.1 kernel)`; Full `COMPUTED` |
| `k382-N174` (`columns 0..11`) | `174` | `12` | `495` | Full `174 x 382` archived (Own half-Paley 359; covers `373..382`) | Slice `PROVED (Lean 4.34.1 kernel)`; Full `COMPUTED` |

### 3.3 Current-Best `15`-Array Frontier Archive (`77` Covered Widths) Against Live `ca-tools` (`2026-11-26`) (Theorem B.4)

By `col_delete_monotone`, shipping only maximal-width arrays eliminates redundant column truncations while certifying all **`77`** distinct widths (`k = 200..208`, `223..232`, `325..382`) in **`15`** compact binary files archived verbatim in `certificates/can4/`. All table comparisons are pinned to Christopher P. B. Smolen's live `ca-tools` commit **`808945f6dc33cda2d0e42cfcc5024a0a679f7a58`** (`2026-11-26T21:24:47Z`, full `table/ca_table.csv` SHA-256 `4c27b26ad2fedf8345c6518b3f966f3c19352063d6bb073d9164dcb4c03f7a98`, MIT license). A structured `110`-row index of all relevant `t=4, v=2` rows (with verbatim per-row SHA-256 digests) is shipped in `certificates/can4/pinned_ca_table_t4v2_index.csv` (SHA-256 `e0a327834b53701161cf88821476d755f47356d7ebad0f5a8d2d58004ba249b8`), and `scripts/verify_suite.py` recomputes every live-table and external inherited-width lookup directly from that index file (`CITED` bounds rest strictly on the pinned public commit).

- **Two explicitly separated provenance families:**
  1. **Own half-Paley 359 line (`9` arrays: `k226-N153`, `k230-N154`, `k232-N155`, `k328-N169`, `k348-N170`, `k354-N171`, `k359-N172`, `k372-N173`, `k382-N174`):** Constructed solely from Paley's (1933) order-359 quadratic-residue half-Paley formula (`179 x 358`) via row removal / local-search repair (following Nayeri, Colbourn, and Konjevod 2009, 2013) and column-exchange extensions — zero third-party array files used as starting seeds. Notice `k348-N170` extends the own-base `CA(170; 4, 345..347, 2)` line to `348` columns at `170` rows, and `k328-N169` matches `169` rows at `327..328` without any third-party starting file.
  2. **Derived from Christopher P. B. Smolen's `ca-tools` S8 arrays (`6` arrays: `k200-N143`, `k206-N145`, `k207-N147`, `k208-N148` from Smolen's `CA(141; 4, 199, 2)`; `k325-N166`, `k326-N167` from Smolen's `CA(165; 4, 324, 2)`):** Explicitly derived from C. P. B. Smolen's public CC BY 4.0 `ca-tools` arrays with full attribution.
- **Transparent PR-46 and third-party disclosure (`CITED`):** On `2026-11-04`, `29` of these widths (`k = 200..206`, `223`, `325..345`) were merged into `ca-tools` as Sonny's VERIFIED PR-46 rows. Accordingly, the table below reports BOTH the **Live `ca-tools` bound** (all rows including PR-46) and the **External (non-Sonny) bound** (including C. Smolen's `S8` rows such as `CA(149; 4, 222, 2)`, `CA(154; 4, 225, 2)`, `CA(156; 4, 257, 2)`, Torres-Jimenez's `S1` rows `173 @ k=338` and `174 @ k=354`, and Power CZ3-9.8-5.1 `176 @ k=405`):
  - **`48` widths (`207..208`, `224..232`, `346..382`)** are **`1` to `4` runs strictly below** the entire live `2026-11-26T21:24:47Z` `ca-tools` table.
  - **`29` widths (`200..206`, `223`, `325..345`)** **match** Sonny's own merged PR-46 rows.
  - **All `77` widths** are **`1` to `7` runs strictly below** every third-party entry in `ca-tools` (`CITED`).

| Widths Covered | Runs $N$ | Live `ca-tools` Bound at $k_{\max}$ | External Bound at $k_{\max}$ | Four-Subsets $\binom{k_{\max}}{4}$ | Provenance | Archived File |
|---:|---:|---:|---:|---:|:---|:---|
| `200` | `143` | `143` (PR-46 match, row `14974`) | `148` ($-5$ vs $k=200$, row `14424`) | `64,684,950` | C. Smolen S8 start (CC BY 4.0) | `certificates/can4/k200-N143.txt` |
| `201..206` | `145` | `145` (PR-46 match, row `14980`) | `149` ($-4$ vs $k=222$, row `14425`) | `72,867,865` | C. Smolen S8 start (CC BY 4.0) | `certificates/can4/k206-N145.txt` |
| `207` | `147` | `149` ($-2$ vs $k=222$, row `14425`) | `149` ($-2$ vs $k=222$, row `14425`) | `74,303,685` | C. Smolen S8 start (CC BY 4.0) | `certificates/can4/k207-N147.txt` |
| `208` | `148` | `149` ($-1$ vs $k=222$, row `14425`) | `149` ($-1$ vs $k=222$, row `14425`) | `75,760,620` | C. Smolen S8 start (CC BY 4.0) | `certificates/can4/k208-N148.txt` |
| `223..226` | `153` | `156` ($-3$ vs $k=257$, row `14427`) | `156` ($-3$ vs $k=257$, row `14427`) | `105,835,800` | Own half-Paley 359 | `certificates/can4/k226-N153.txt` |
| `227..230` | `154` | `156` ($-2$ vs $k=257$, row `14427`) | `156` ($-2$ vs $k=257$, row `14427`) | `113,582,855` | Own half-Paley 359 | `certificates/can4/k230-N154.txt` |
| `231..232` | `155` | `156` ($-1$ vs $k=257$, row `14427`) | `156` ($-1$ vs $k=257$, row `14427`) | `117,612,110` | Own half-Paley 359 | `certificates/can4/k232-N155.txt` |
| `325` | `166` | `166` (PR-46 match, row `14982`) | `173` ($-7$ vs $k=338$, row `131`) | `456,326,325` | C. Smolen S8 start (CC BY 4.0) | `certificates/can4/k325-N166.txt` |
| `326` | `167` | `167` (PR-46 match, row `14983`) | `173` ($-6$ vs $k=338$, row `131`) | `461,994,975` | C. Smolen S8 start (CC BY 4.0) | `certificates/can4/k326-N167.txt` |
| `327..328` | `169` | `169` (PR-46 match, row `14985`) | `173` ($-4$ vs $k=338$, row `131`) | `473,490,550` | Own half-Paley 359 | `certificates/can4/k328-N169.txt` |
| `329..348` | `170` | `174` ($-4$ vs $k=354$, row `132`) | `174` ($-4$ vs $k=354$, row `132`) | `600,610,155` | Own half-Paley 359 | `certificates/can4/k348-N170.txt` |
| `349..354` | `171` | `174` ($-3$ vs $k=354$, row `132`) | `174` ($-3$ vs $k=354$, row `132`) | `643,304,376` | Own half-Paley 359 | `certificates/can4/k354-N171.txt` |
| `355..359` | `172` | `176` ($-4$ vs $k=405$, row `133`) | `176` ($-4$ vs $k=405$, row `133`) | `680,588,251` | Own half-Paley 359 | `certificates/can4/k359-N172.txt` |
| `360..372` | `173` | `176` ($-3$ vs $k=405$, row `133`) | `176` ($-3$ vs $k=405$, row `133`) | `785,115,765` | Own half-Paley 359 | `certificates/can4/k372-N173.txt` |
| `373..382` | `174` | `176` ($-2$ vs $k=405$, row `133`) | `176` ($-2$ vs $k=405$, row `133`) | `873,373,285` | Own half-Paley 359 | `certificates/can4/k382-N174.txt` |

- **Theorem B.4 (`public_frontier_ledger_arithmetic`, integer arithmetic checked in Lean 4.34.1 kernel; pinned bounds `CITED`, full-width arrays `COMPUTED`):** Checks exact arithmetic consistency derived directly from `publicCAN4FrontierLedger`: `15` maximal-width arrays covering `77` distinct widths (`48` strictly below live `ca-tools` + `29` matching merged PR-46 rows, all `77` strictly below external bounds) and exact `15`-array four-subset volume **`5,599,451,567`**.
- **Full-Width Exhaustive Verification BY DEFAULT (`COMPUTED`):** Default `python -I scripts/verify_bundle.py` (and `python -O -I scripts/verify_bundle.py`) exhaustively checks **ALL `15 / 15`** archived covering arrays (**`5,599,451,567`** four-subsets, zero sampling) via a multi-process bit-packed `uint64` vectorized NumPy verifier (with automatic pure-Python fallback if NumPy is absent). Portable C99 `scripts/check_ca4_exhaustive.c` provides an independent zero-dependency compiled reference checker.
- **Explicit Scope & Lower-Bound Gap (`OPEN` / `CITED`):** Exact minimum values `CAN(4, k, 2)` for `k >= 200` remain `OPEN`. Applying the recursive strength-reduction lower bound $\mathrm{CAN}(4, k, 2) \ge 4 \cdot \mathrm{CAN}(2, k - 2, 2)$ with Katona (1973) / Kleitman–Spencer (1973) exact $\mathrm{CAN}(2, m, 2)$ (reproduced in Lawrence et al. 2011) yields lower bounds `44` for `k = 200..208` ($\mathrm{CAN}(2, k-2, 2) = 11$) and `48` for `k = 223..382` ($\mathrm{CAN}(2, k-2, 2) = 12$), leaving exact gaps of **`99` to `126`** rows (`143 - 44 = 99` at `k = 200`; `174 - 48 = 126` at `k = 373..382`). External table comparisons rest strictly on the pinned public commit `808945f6dc33cda2d0e42cfcc5024a0a679f7a58` (`2026-11-26T21:24:47Z`).

**Planted Negative Controls (`lean/CoveringArrayCAN4Cert_planted_fail.lean` and `certificates/can4/controls/k348-N170_one_flip.txt`):**
1. Flipping bit `(row 0, col 0)` of `CA(24; 4, 12, 2)` creates a missing quadruple; Lean 4.34.1 refutes the claim via `decide` (`EXIT = 1`).
2. Flipping bit `(row 55, col 10)` (`0`-based) of `k348-N170` removes binary quadruple `1000` from columns `(1, 4, 6, 10)` (`0`-based); both Lean 4.34.1 (on `public_k348_N170_slice12`) and Python (on full `170 x 348` `k348-N170_one_flip.txt`) catch the exact same mutation and missing quadruple.
3. Duplicating column `0` onto column `1` of `public_k382_N174_slice12` destroys mixed patterns on `(0, 1, *, *)`; Lean 4.34.1 refutes the claim via `decide` (`EXIT = 1`).

---

## 4. Part C — Reusable Three-Gate Anti-Spoofing Verification Harness (`scripts/anti_spoof_harness.py` — `COMPUTED`)

`scripts/anti_spoof_harness.py` is a zero-dependency, zero-`assert` Python standard-library verifier enforcing three bundle-specific integrity gates:

1. **Gate 1 (Lean 4.34.1 Zero-Warning Compile + `trustLevel = 0` Kernel Replay):** Verifies exact Lean `4.34.1`, compiles every main module in a clean temporary sandbox requiring `returncode == 0` and empty stdout/stderr (`0` warnings), and replays every target declaration through `lean/CheckReplay.lean` at `trustLevel = 0` enforcing `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, `0` custom axioms, `0` `opaque`, and `0` `unsafe`.
2. **Gate 2 (Mandatory Planted Negative Control Rejection):** Compiles every `*_planted_fail.lean` against freshly compiled `.olean` artifacts and verifies `returncode != 0`, exact match between total error lines and expected planted count, AND one genuine kernel `"Tactic decide proved that the proposition"` (exact Lean backticked `decide` marker) refutation per planted theorem (`5 / 5` across both planted Lean suites — blocking syntax-error spoofing).
3. **Gate 3 (Exact SHA-256 Manifest + Generic Zero-Leak Hygiene Audit):** Verifies every byte of every file in `SHA256SUMS.txt` while rejecting any unexpected extra file on disk, and scans all text files for local filesystem paths, emails, and Lean proof-bypass tokens (`0` hits across the sealed archive; synthetic leak self-test confirms `>= 3` detections).

---

## 5. Certified Kernel Replay Summary (`PROVED (Lean 4.34.1 kernel)`)

| Lean 4.34.1 Module | Constants | Targets | Axioms (`CheckReplay`, `trustLevel = 0`) | Planted Controls Rejected |
|---|---:|---:|:---|:---|
| `QuantumDQIGF212Inverter.lean` | `373` | `12 / 12` | `⊆ [propext, Quot.sound]` (**`0` `Classical.choice`**) | `QuantumDQIGF212Inverter_planted_fail.lean` (`2 / 2` kernel `decide` refutations, `EXIT = 1`) |
| `CoveringArrayCAN4Cert.lean` | `129` | `6 / 6` | `⊆ [propext, Quot.sound]` (**`0` `Classical.choice`**) | `CoveringArrayCAN4Cert_planted_fail.lean` (`3 / 3` kernel `decide` refutations, `EXIT = 1`) |
| **Total** | **`502`** | **`18 / 18`** | **`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`, `0` warnings** | **`5 / 5` kernel `decide` refutations (`EXIT = 1`)** |

---

## 6. Evidence Ledger

| Claim | Evidence Label | Verification Artifact |
|---|---|---|
| `GF(2^12)` polynomial-to-tower basis laws (`144` pairs, `1,728` triples) & `4,096/4,096` bijection | `PROVED (Lean 4.34.1 kernel)` | `lean/QuantumDQIGF212Inverter.lean` (`gf212_tower_isomorphism_and_field_laws`, `gf212_bijection_all4096`) |
| Linear/bilinear extension of basis laws to all $4,096^2$ pairs and $4,096^3$ triples | `PROVED (paper, elementary)` | Section 2.1 (`F_2`-bilinearity) |
| `WireTree` bit-slice, `initState42`, and MBUC soundness bridges to scalar semantics | `PROVED (Lean 4.34.1 kernel)` | `lean/QuantumDQIGF212Inverter.lean` (`execRevStages_testBit`, `initState42_testBit`, `execMBUCTree_sound`) |
| `66`-Toffoli (`694`-gate tower-basis) quantified scalar `4,096/4,096` inversion in tower AND `0x1053` bases | `PROVED (Lean 4.34.1 kernel)` | `lean/QuantumDQIGF212Inverter.lean` (`forward_66_toffoli_budget_and_wellformedness`, `forward66_semantic_correctness`) |
| `0`-Toffoli MBUC classical phase-polynomial identity & clean ancilla restoration on all `4,096` inputs | `PROVED (Lean 4.34.1 kernel)` | `lean/QuantumDQIGF212Inverter.lean` (`mbuc_semantic_classical_uncomputation`) |
| Quantum Clifford phase-kickback bridge from `state[q] = P_q` to all `4,096 * 2^30` trajectories | `PROVED (paper, quantum Clifford semantics)` | Section 2.3 (Jones 2013; Gidney 2018) |
| Linear basis-change CNOT counts (`56` / `63` out-of-place; `57` / `47` in-place + relabeling; `0` Toffolis) | `COMPUTED` | Section 2.1 & `scripts/verify_suite.py` |
| Integer ratio arithmetic (`315/66 > 4.7727`, `351/80 = 4.3875`, `(1893^2*5725461)/(1356^2*531612) > 20.989`) | Arithmetic `PROVED (Lean)`; baselines `CITED` | `lean/QuantumDQIGF212Inverter.lean` (`rs4095_architectural_score_ratios`) |
| `80`-Toffoli/pos streaming Chien–Forney architecture | `COMPUTED` | Section 2.4 |
| Complete `t = 35` Half-GCD `RS(4095, 4025, 71)` schedule (`Q = 1,356, T = 531,612`; stronger public compilations `CITED`) | `CONJECTURED` / `OPEN` | Section 2.4 |
| Constructive soundness `checkCA4 N cols = true -> IsCA4 N cols` & column-deletion monotonicity | `PROVED (Lean 4.34.1 kernel)` | `lean/CoveringArrayCAN4Cert.lean` (`checkQuad_sound`, `checkCA4_sound`, `col_delete_monotone`) |
| Semantic `IsCA4` for `CA(16;4,5,2)`, `CA(24;4,12,2)` (optimality `CITED`), and `12`-col slices of `k206-N145`, `k348-N170`, `k382-N174` | `PROVED (Lean 4.34.1 kernel)` | `lean/CoveringArrayCAN4Cert.lean` (`benchmark_arrays_ca16_5_and_ca24_12`, `public_showcase_projections_certified`) |
| `15`-array frontier ledger arithmetic (`77` widths = `48` below live + `29` PR-46; `5,599,451,567` four-subsets) | Integer arithmetic checked in Lean; bounds `CITED`; full arrays `COMPUTED` | `lean/CoveringArrayCAN4Cert.lean` (`public_frontier_ledger_arithmetic`) & `certificates/can4/pinned_ca_table_t4v2_index.csv` |
| Full-width exhaustive strength-4 verification of ALL `15 / 15` archived arrays (`5,599,451,567` four-subsets) | `COMPUTED` | `certificates/can4/*.txt`, default `scripts/verify_bundle.py`, `scripts/check_ca4_exhaustive.c` |
| Exact minimum covering array numbers `CAN(4, k, 2)` for `k >= 200` (recursive LB gap `99` to `126`) | `OPEN` | Section 3.3 |
| Three-gate anti-spoofing harness & manuscript-table parity check | `COMPUTED` | `scripts/anti_spoof_harness.py`, `scripts/verify_suite.py` |

---

## 7. Primary-Source References (`CITED`)

1. R. E. A. C. Paley (1933), *On Orthogonal Matrices*, *Journal of Mathematics and Physics*, Vol. 12, Nos. 1–4, pp. 311–320, DOI: `10.1002/sapm1933121311`.
2. G. O. H. Katona (1973), *Two applications (for search theory and truth functions) of Sperner type theorems*, *Periodica Mathematica Hungarica*, Vol. 3, pp. 19–26, DOI: `10.1007/BF02018457`.
3. D. J. Kleitman and J. Spencer (1973), *Families of $k$-independent sets*, *Discrete Mathematics*, Vol. 6, Issue 3, pp. 255–262, DOI: `10.1016/0012-365X(73)90098-8`.
4. T. Itoh and S. Tsujii (1988), *A fast algorithm for computing multiplicative inverses in $\mathrm{GF}(2^m)$ using normal bases*, *Information and Computation*, Vol. 78, Issue 3, pp. 171–177, DOI: `10.1016/0890-5401(88)90024-7`.
5. A. Satoh, S. Morioka, K. Takano, and S. Munetoh (2001), *A Compact Rijndael Hardware Architecture with S-Box Optimization*, in *Advances in Cryptology – ASIACRYPT 2001*, Lecture Notes in Computer Science, pp. 239–254, DOI: `10.1007/3-540-45682-1_15`.
6. J. Proos and C. Zalka (2003), *Shor's discrete logarithm quantum algorithm for elliptic curves*, *Quantum Information and Computation*, Vol. 3, No. 4, pp. 317–344, `arXiv:quant-ph/0301141`.
7. C. J. Colbourn (2004), *Combinatorial aspects of covering arrays*, *Le Matematiche*, Vol. 59, Fasc. 1–2, pp. 125–172 (and the Colbourn covering array tables, Nov. 2024 snapshot preserved via Ulrike Grömping).
8. A. Hartman and L. Raskin (2004), *Problems and algorithms for covering arrays*, *Discrete Mathematics*, Vol. 284, Issues 1–3, pp. 149–156, DOI: `10.1016/j.disc.2003.11.029`.
9. D. Canright (2005), *A Very Compact S-Box for AES*, in *Cryptographic Hardware and Embedded Systems – CHES 2005*, Lecture Notes in Computer Science, pp. 441–455, DOI: `10.1007/11545262_32`.
10. D. Maslov, G. W. Dueck, and D. M. Miller (2005), *Toffoli network synthesis with templates*, *IEEE Transactions on Computer-Aided Design of Integrated Circuits and Systems*, Vol. 24, No. 6, pp. 807–817, DOI: `10.1109/TCAD.2005.847911`.
11. P. Nayeri, C. J. Colbourn, and G. Konjevod (2009, 2013), *Randomized post-optimization of covering arrays*, IWOCA 2009, LNCS, DOI: `10.1007/978-3-642-10217-2_40`; journal version in *European Journal of Combinatorics*, Vol. 34, Issue 1, pp. 91–103 (2013), DOI: `10.1016/j.ejc.2012.07.017`.
12. J. Lawrence, R. N. Kacker, Y. Lei, D. R. Kuhn, and M. Forbes (2011), *A Survey of Binary Covering Arrays*, *The Electronic Journal of Combinatorics*, Vol. 18, Issue 1, Paper #P84, DOI: `10.37236/571`.
13. J. Torres-Jimenez and E. Rodriguez-Tello (2012), *New bounds for binary covering arrays using simulated annealing*, *Information Sciences*, Vol. 185, Issue 1, pp. 137–152, DOI: `10.1016/j.ins.2011.09.020`.
14. C. Jones (2013), *Low-overhead constructions for the fault-tolerant Toffoli gate*, *Physical Review A*, Vol. 87, No. 2, 022328, DOI: `10.1103/PhysRevA.87.022328`.
15. C. Gidney (2018), *Halving the cost of quantum addition*, *Quantum*, Vol. 2, p. 74, DOI: `10.22331/q-2018-06-18-74`, `arXiv:1709.06648`.
16. U. Grömping (2024–2026), *CAs: Constructions for Covering Arrays*, R package on CRAN, `https://cran.r-project.org/package=CAs`, `https://github.com/ugroempi/CAs`.
17. S. P. Jordan, N. Shutty, M. Wootters, A. Zalcman, A. Schmidhuber, R. King, S. V. Isakov, T. Khattar, and R. Babbush (2025), *Optimization by decoded quantum interferometry*, *Nature*, Vol. 646, No. 8086, pp. 831–836, DOI: `10.1038/s41586-025-09527-5`, `arXiv:2408.08292` (2024).
18. T. Khattar, N. Shutty, C. Gidney, A. Zalcman, N. Yosri, D. Maslov, R. Babbush, and S. P. Jordan (2025), *Verifiable Quantum Advantage via Optimized DQI Circuits*, `arXiv:2510.10967`.
19. T. Khattar, N. C. Rubin, C. Gidney, M. Broughton, G. H. Low, and R. Babbush (2026), *Leveraging verifiable structure in quantum circuits to find more efficient compilations with agentic AI*, `arXiv:2610.23832`.
20. C. P. B. Smolen (2026), *ca-tools* covering-array upper-bound table and CC BY 4.0 S8 arrays (`CA(141; 4, 199, 2)`, `CA(165; 4, 324, 2)`), `https://github.com/chrispbsmolen/ca-tools` (pinned commit `808945f6dc33cda2d0e42cfcc5024a0a679f7a58`, `2026-11-26T21:24:47Z`, `table/ca_table.csv` SHA-256 `4c27b26ad2fedf8345c6518b3f966f3c19352063d6bb073d9164dcb4c03f7a98`, MIT License for table).
21. Lean FRO, *lean4checker* (`Lean.Kernel.Environment.replay` at `trustLevel := 0`), `https://github.com/leanprover/lean4checker` (Apache-2.0 License).
