# Higher-Arity Base-Dual Density Bounds, Matching-Complex Loose-Triangle Euler Laws, All-Rank Symplectic Non-Factorable Annihilators, and Reed-Muller Seam-1B Boundaries in Algebraic Proof Complexity over $\mathbb{F}_2$

**Author:** Sonny  
**Date (UTC):** 2026-11-27  
**License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)  
**Standard:** Go Check Yourself (`GCY-2`) Offline-Reproducible Archive (`gcy-ens-count3-v1.zip`)  
**Subject Area:** Algebraic Proof Complexity / Extended Nullstellensatz & Polynomial Calculus over $\mathbb{F}_2$

---

## Overview & Explicit Scope

This self-contained archive studies four concrete algebraic and combinatorial seams in **Algebraic Proof Complexity / Polynomial Calculus and Extended Nullstellensatz (`ENS`) over $\mathbb{F}_2$**, building on foundational scholarship by Cook and Reckhow (1979), Razborov (1987), Smolensky (1987), Razborov and Rudich (1997), Clegg, Edmonds, and Impagliazzo (1996), Beame, Impagliazzo, Krajíček, Pitassi, and Pudlák (BIKPP, 1996), Buss, Impagliazzo, Krajíček, Pudlák, Razborov, and Sgall (BIKPRS, 1996/97), Grigoriev (1998, 2001), Impagliazzo, Pudlák, and Sgall (1999), Ben-Sasson and Impagliazzo (1999), Buss, Grigoriev, Impagliazzo, and Pitassi (2001), Ben-Sasson and Wigderson (2001), Grochow and Pitassi (2014), Krajíček (1994, 1995, 2019), Dickson (1901), Reed (1954), Muller (1954), Goodman (1959), Dillon (1974), Rothaus (1976), Courtois and Meier (2003), and Carlet and Feng (2008).

**Key Distinction Upfront (`facAnnDeg` vs. Ordinary Algebraic Immunity `AI`):** Because $Q^2 = Q$ in the Boolean polynomial ring $\mathbb{F}_2[x_0, \dots, x_{s-1}]/(x_i^2 - x_i)$, every quadratic polynomial $Q$ satisfies $Q(1 + Q) = 0$ and therefore has ordinary algebraic immunity $\mathrm{AI}(Q) \le 2$ (Theorem 3 proves exact equality $\mathrm{AI}(Q_t) = \mathrm{AI}(1 + Q_t) = 2$ for all $t \ge 2$). By contrast, the **factorable annihilator degree** $\mathrm{facAnnDeg}(f)$ restricts annihilators to nonzero products of $r$ affine linear forms $\prod_{j=1}^r \ell_j$ (indicators of affine subspaces of codimension $\le r$, attaining exact codimension $r$ at the minimum) — the error-indicator class arising in rigid depth-2 $\mathrm{OR} \circ \mathrm{PARITY}$ `ENS` — under which $\mathrm{facAnnDeg}(Q_t) = t$ vs. $\mathrm{facAnnDeg}(1 + Q_t) = t + 1$ holds via the classical bent-function Walsh-Hadamard spectrum (`CITED` Dickson 1901; Dillon 1974; Rothaus 1976).

**Explicit Scope Statement (`OPEN`):** Unconditional super-polynomial lower bounds for full $\mathrm{AC}^0[2]$-Frege, Frege, Extended Frege, continuous-spectrum mixed-arity Seam 1B ($d' + r' > d_{\mathrm{NS}}$ without an arity gap), linear-degree ($k = \Theta(s)$) Seam 3 survival and exponential base-dual decay on sparse $\mathrm{Count}_3(H)$, existence of a linear 3-uniform vertex-degree-9-regular hypergraph on 26 vertices with $T_3 \le 728$, general $k \ge 3$ composite annihilator equality and zero-extra classification outside $\langle \prod Q_{t_j} \rangle$, and unconditional $\mathrm{P} \neq \mathrm{NP}$ remain strictly **`OPEN`**.

---

## Main Results (`PROVED` Paper + Lean-Checked Core, `CONDITIONAL` Seam-1B Bound, `COMPUTED` Exact $\mathbb{F}_2$ RREF)

1. **Theorem 1 — All-Arity Step-$r$ Binomial Inequality, Mixed-Degree Dual-Density Law, Higher-Arity Decay No-Go Ceiling, and IPS/BSW Comparison (`PROVED` paper + Lean-checked algebraic core, `COMPUTED`):**
   Proves $(s - d + r)^{\underline{r}}\,\mathrm{monDim}(s, d - r) \le d^{\underline{r}}\,\mathrm{monDim}(s, d)$ for all $1 \le r \le d \le s$, lifts the base-dual density and relative decay no-go inequalities to all $r \ge 1$ and arbitrary mixed-degree strata, and compares this proof-independent combinatorial counting bound ($\Theta(s^{1 - 1/r})$ for $R_r = O(s)$) against the classical size-to-degree/width tradeoffs of Impagliazzo, Pudlák, and Sgall (1999) and Ben-Sasson and Wigderson (2001, including initial width $w_0$). At $(s = 1000, R_r = 2000, q = 4)$, exact ceilings are $D = 11$ ($r = 2$), $48$ ($r = 3$), $97$ ($r = 4$), and $144$ ($r = 5$); exact $\mathbb{F}_2$ RREF on a sparse cubic ideal ($s = 14, R_3 = 20$) yields $\mathrm{dual}_4 = 1171 / 1471 = 0.7961$.
2. **Theorem 2 — Matching-Complex Koszul Euler Characteristic and Degree-3 Loose-Triangle Law on Linear Vertex-Degree-$3c$-Regular $\mathrm{Count}_3(H)$ (`PROVED` paper + Lean-checked combinatorial core, `COMPUTED`, `OPEN` at $n = 26$):**
   Proves matching-complex star annihilation, order-2 Koszul syzygy cancellation, the alternating binomial sum identity, exact degree-2 rank $R_2 = n\binom{3c-1}{2}$, and the exact degree-3 loose-triangle Euler polynomial $6\chi_3(H) + 6 T_3(H) = (c-1)^3 n^3 + (-27c^3 + 54c^2 - 33c + 6)n^2 + (216c^3 - 297c^2 + 116c - 11)n + 6$ alongside complete elementary combinatorial derivations of $M_2$, $M_3 + T_3$, and $\chi_3$. Exact $\mathbb{F}_2$ RREF confirms $\mathrm{dual}_3 = \chi_3(H)$ with zero discrepancy across every surviving linear vertex-degree-9-regular ($c = 3$, $n = 28, 29, 31, 32$; $T_3 = 826, 818, 824, 815$) and vertex-degree-6-regular ($c = 2$, $n = 43, 44, 46$; $T_3 = 189, 199, 176$) instance (explaining the cliff conditional on degree-3 Koszul acyclicity), separates single-monomial drops from multi-edge syzygy drops (`41 + 470` at $n = 43$; `1 + 330` at $n = 44$; `0` at $n = 46$), and shows at $c = 3, n = 26$ that Goodman's identity (`CITED` Goodman 1959) forces $T_3 \ge 702$ (within `27` of `729`) while 60,000 SA swaps reached $T_3 = 785 > 729$, leaving existence of $T_3 \le 728$ strictly **`OPEN`** / **`CONJECTURED`**.
3. **Theorem 3 — Complete All-Rank General (Non-Factorable) Symplectic Annihilator Classification, Constructive $\mathbb{F}_2$-Dimension Isomorphisms, Ordinary $\mathrm{AI} = 2$ vs. `facAnnDeg`, Dickson Arf-1 Transfer, and Composite Disjoint Additivity (`PROVED` paper + Lean-checked `BoolPoly` core, `COMPUTED`):**
   Proves on canonical multilinear `BoolPoly` that for EVERY rank $t \ge 0$ and EVERY degree $d \ge 0$, $\mathrm{Ann}_{\le d}(1 + Q_t) = \langle Q_t \rangle_{\le d}$ (zero extra annihilators anywhere) and $\mathrm{Ann}_{\le d}(Q_t) = \langle 1 + Q_t \rangle_{\le d}$ for all $d < t$; constructs explicit $\mathbb{F}_2$-vector-space isomorphisms (`HasF2Dim`) in Lean proving $\dim_{\mathbb{F}_2} \mathrm{Ann}_{\le d}(\mathrm{liftDummy}(m, Q_t)) = \mathrm{dummyLift}(\mathrm{annEvenDim}(t), m, d)$ and $\dim_{\mathbb{F}_2} \mathrm{Ann}_{\le d}(\mathrm{liftDummy}(m, 1 + Q_t)) = \mathrm{dummyLift}(\mathrm{annOddDim}(t), m, d)$ for ALL $t, m, d \in \mathbb{N}$ (giving exact difference $2^t \mathrm{monDim}(m, d - t)$ for $d \ge t$, $0$ for $d < t$); proves exact ordinary $\mathrm{AI}(Q_t) = \mathrm{AI}(1 + Q_t) = 2$ for all $t \ge 2$; verifies the canonical Arf-1 involution in Lean (transferring to all non-degenerate Arf-1 forms via `CITED` Dickson 1901); and proves bivariate ($k = 2$, $\ge$ direction) disjoint composite additivity $\mathrm{annDeg}(1 + p_1 p_2) \ge a_1 + a_2$. Exact $\mathbb{F}_2$ RREF confirms all $t = 1..4$ tables, dummy lifts (`19` vs `7`, `60` vs `36`), Arf-1 ($t = 3$), and composite `NAND_2` (`1`) vs `OR_2` (`25`).
4. **Theorem 4 — Constructive Reed-Muller Minimum-Weight Theorem, Conditional Narrow-Regime Seam-1B Bound, and Elementary `substSmall` Recursion Inequality (`PROVED` paper + Lean-checked constructive & zero-axiom core, `CONDITIONAL` Seam-1B bound, `COMPUTED`):**
   Re-proves Reed-Muller minimum weight $2^{s - d} \le \mathrm{wt}(p)$ (`CITED` Reed 1954; Muller 1954) constructively in Lean on `BoolPoly` with its tight witness attaining $\mathrm{wt} = 2^{s - d}$. Combined with the paper union-bound derivation from an `ENS` refutation, this yields a **`CONDITIONAL`** narrow-regime Seam-1B gate lower bound $M \ge 2^\Delta$ (conditional on $1 \notin I_{\le d'}(\mathcal{F}|_{a+V})$ and an arity gap $r' \ge d' + \Delta$), alongside the strictly zero-axiom (`axioms = []`) elementary `substSmall` recursion inequality $r_{\min} \le d + (r_{\min} - 1)e_s$ showing why continuous-spectrum mixed-arity Seam 1B remains `OPEN`. Verified exhaustively across all `65,808` nonzero functions for $s \in \{1..4\}$ (`65,535` at $s = 4$) and `300` random low-degree polynomials across $s \in \{10, 12\}$ (`COMPUTED`), with illustrative parameter arithmetic on the $n = 28, c = 3$ ($s' = 56$) instance — where exact $\mathbb{F}_2$ RREF computes $1 \notin I_3$, establishing $d_{\mathrm{NS}} \ge 4$ (`COMPUTED`, rather than exact equality at degree $4$) and $1 \notin I_{\le 2}$ on the whole space — giving $M_{\mathrm{1B}} \ge 256$ at $d' = 2, r_{\mathrm{1B}} = 10$ (`CONDITIONAL` on $1 \notin I_{\le 2}(\mathcal{F}|_{a+V})$ and the arity gap $r' \ge 10$, with Seam-1B placement $d' + r_{\mathrm{1B}} = 12 > d_{\mathrm{NS}}$ additionally `CONDITIONAL` on $d_{\mathrm{NS}} < 12$).

---

## Archive Contents (14 Files)

- `MANUSCRIPT.md` — Full self-contained manuscript with Claim Taxonomy, `facAnnDeg` vs. `AI` Definition, IPS/BSW Comparison, Complete Combinatorial Derivations, Constructive $\mathbb{F}_2$-Dimension Isomorphisms, Union-Bound Bridge, Formal-to-Informal Bridge and Non-Goals Table, Exact Computation Tables, and Honest `OPEN` Frontier Ledger.
- `README.md` — This guide.
- `LICENSE-CC-BY-4.0.txt` — Full CC-BY-4.0 license text.
- `lean/lean-toolchain` — Exact pinned Lean 4 toolchain (`leanprover/lean4:v4.34.1`).
- `lean/ENSCount3.lean` — Standalone zero-Mathlib Lean 4.34.1 algebraic/combinatorial core (`799` constants, `6/6` headline targets, `trustLevel = 0`, `0` `Classical.choice` across all `799` local declarations, `0` `sorry`, `0` `native_decide`, `2/6` strictly `axioms = []`, `1/6` strictly `[propext]`, `3/6` strictly `[propext, Quot.sound]`).
- `lean/CheckReplay.lean` — Standalone zero-Mathlib `trustLevel = 0` kernel-replay and B3+ pinning verifier (FIPS 180-4 SHA-256 self-tested at startup, pinning all `6/6` target theorem types, exact axiom sets, `0` `Classical.choice` across all local declarations, and all `112/112` transitive local helper definitions/inductives/constructors/recursors).
- `lean/ENSCount3_planted_fail_{1..5}.lean` — Five planted Lean negative controls refuted by the Lean kernel with expected `decide`/`rfl` diagnostics.
- `lean/ENSCount3_planted_twins_ok.lean` — Five paired true twins using the exact same tactics (`decide` and `rfl`) that compile cleanly with `-DwarningAsError=true`.
- `scripts/verify_bundle.py` — Zero-`assert`, pure Python 3 stdlib + Lean 4.34.1 offline verifier (writes zero files inside the unpacked directory; `15/15` real-path planted Python mutation controls).
- `SHA256SUMS.txt` — Exact SHA-256 digests of the 13 sealed payload files.

---

## Offline Verification

From inside the extracted `gcy-ens-count3-v1/` directory:

```bash
python -O -I scripts/verify_bundle.py
```

To point explicitly to a Lean `4.34.1` binary not on `PATH` (strictly fail-closed on missing or wrong-version binaries; its parent directory is prepended to `PATH` for `Lean.findSysroot` and `LEAN_SYSROOT` is set via `--print-prefix`):

```bash
python -O -I scripts/verify_bundle.py --lean /path/to/lean
```

For pure-Python standard-library verification without invoking Lean 4.34.1:

```bash
python -O -I scripts/verify_bundle.py --skip-lean
```

Requirements: Python 3 (standard library only; zero third-party packages) and standalone zero-Mathlib Lean `4.34.1` (optional via `--skip-lean`). The verifier checks its own AST for zero `assert` statements, enforces exact 14-file manifest, 2-directory tree, `SHA256SUMS.txt`, and pinned Lean file SHA-256 integrity, checks structured manuscript and README table/section parity, verifies `lean --version` matches exact semantic version `== 4.34.1` and prints the Lean binary path and SHA-256, runs live Lean 4.34.1 compilation (`-DwarningAsError=true`), compiles all `5/5` paired true twins, runs `trustLevel = 0` kernel replay via `lean/CheckReplay.lean --emit-canonical` inside a temporary directory (zero writes in the extracted archive; independently re-hashing all `6` canonical target types and all `112` canonical helper definitions in Python), confirms all `5/5` planted Lean controls fail with the exact expected `decide`/`rfl` diagnostics, recomputes every exact $\mathbb{F}_2$ table and hypergraph RREF result from scratch, rejects all `15/15` real-path planted Python mutation controls, and prints `GCY_ENS_COUNT3_V1_ALL_PASS`.

**Root Cryptographic Integrity Anchor:** The **published archive SHA-256 digest** of `gcy-ens-count3-v1.zip` is the root cryptographic integrity anchor (since anyone modifying a local unpacked copy could also edit `scripts/verify_bundle.py`), while the verifier's `SHA256SUMS.txt`, pinned Lean file hashes, `CheckReplay.lean` B3+ kernel hashes, and structured manuscript parity checks guard against accidental bundle or document drift.
