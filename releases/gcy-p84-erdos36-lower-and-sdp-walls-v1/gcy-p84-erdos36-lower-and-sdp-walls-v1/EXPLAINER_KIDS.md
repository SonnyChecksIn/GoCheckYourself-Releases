# For Young Explorers: Raising the Floor and Mapping Three Invisible Walls in Erdős's Puzzle

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p84-erdos36-lower-and-sdp-walls-v1`

---

## What Is the Overlap Puzzle?

Suppose you and a friend split the whole numbers from `1` to `2n` into two equal-sized teams, Team $A$ and Team $B$. You pick a shift number $k$ and count how many times an element of Team $A$ plus $k$ lands on Team $B$. Then you pick the **worst** shift $k$ that makes that match count as big as possible, while trying to arrange your teams so that even the worst shift stays small.

Paul Erdős asked in `1955`: when $n$ grows huge, what is the smallest possible fraction $c^*$ that the worst shift can reach? Because nobody knows $c^*$ exactly yet (it stays **`OPEN`**), mathematicians trap it inside a two-sided box — a **lower bound** (a floor $c^*$ can never go under) and an **upper bound** (a real team setup giving a ceiling $c^*$ can never beat).

---

## What This Bundle Built

1. **A Higher Floor (`PROVED` Matrix/Cover + `PAPER PROOF`): `c* >= 0.38063177492070689062`**
   From Moser (`1959`) at `0.356393` and Ethan White (`2022`) at `0.379005` up to `gcy-p41-erdos36-v2` at `0.3806234027168730` and open `PR #443` at `0.380629230443`, the floor kept climbing. By slicing the space of all strategies into `17` tighter pieces and guarding the trickiest piece (`[0, 0.0015]`) with a `240`-step grid and extra wrapped-boundary triangle rules, we raised the verified floor to **`0.38063177492070689062`** — sitting above our computed discrete `n = 256` Shor SDP check (`0.3806309530`, `COMPUTED`).
2. **Three "You Shall Not Pass" SDP Wall Findings (`PROVED` + `COMPUTED` + `HEURISTIC`)**
   Only a tiny gap (`0.00022386`) stays between our floor and the ceiling. Why couldn't standard optimization shortcuts cross that tiny gap? We built concrete counterexample teams and exact algebra explaining all three walls:
   - **Wall 1 (The Mirror-Symmetry Ceiling, `PROVED`):** We built `91` mirror-balanced shapes (`z_odd === 0`) whose average worst overlap stays strictly below **`0.3806434808813632`**. Any solver that only measures average overlap is trapped below `0.3806434808813632` — blocking **`94.70%`** of the prior `[0.3806316189, 0.3808556354]` gap (`94.77%` of our own tightened bracket). Checking how much the individual shapes disagree (**Self-Weighted Rayleigh variance**) shoots up above `0.4010` — showing one signal higher-degree solvers must track.
   - **Wall 2 (Why Odd Slices Stall on Tested Scans by Grid Size `20`, `PROVED` Lemma + `COMPUTED`):** Trying to cut odd asymmetries into tiny left/right slices works on grids `n = 12` and `16`, then stalls on all `5` tested scans at **`n = 20`** (`COMPUTED`), matching our Origin-Leaf lemma (`PROVED`) where mirror-balanced shapes read zero on every odd test.
   - **Wall 3 (High-Frequency Frequency-Escape Trick, `PROVED` Formula + `COMPUTED` Test):** Even if a solver tracks low-frequency waves cleanly up to `M = 12`, leftovers in an untracked high-frequency bucket can cancel wave fluctuations out cleanly (`Var === 0` affine formula `PROVED`, `91`-atom `K = 12` concrete check `< 0.3806434807923163` `COMPUTED`), while our worst-case truncation formula at `M <= 32` blows past **`2x`** the remaining gap (`PROVED`).
3. **Smooth-Cell & Step Ceilings Checked Down to Whole Integers (`PROVED` + `PAPER PROOF`)**
   Using big-integer arithmetic and exact Bernstein polynomials (no decimal rounding errors allowed), we checked a piecewise-linear (with jumps between pieces) ceiling on `18,816` cells (`<= 0.380855635430006903288049384773`) with **`0` extra splits** needed, and a `75,264`-step ceiling (`<= 0.380855635430006887066760609530`). An external open `75,264`-step benchmark (`PR #429`) sits slightly lower (`0.3808556354299993`, by less than `8` quadrillionths), and finding $c^*$ itself remains **`OPEN`**.

---

## Check Everything Offline

We packed **`22` wrong-answer traps** in Python and **`15` false claims** in Lean `4.34.1` alongside the real data so anyone can confirm our checkers refuse bad math on every check. Run the command in `README.md` to verify every single number from scratch without writing a single byte inside the folder.
