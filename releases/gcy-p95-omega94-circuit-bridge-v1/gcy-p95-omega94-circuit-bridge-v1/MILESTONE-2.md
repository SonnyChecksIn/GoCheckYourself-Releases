# Milestone 2: Verification of Traps (a)–(f)

Timestamp (UTC): `2026-12-05T19:18:25Z`

## Summary Table

| Trap | Question | Verified Outcome | Exact Evidence |
|---|---|---|---|
| (a) Total / non-promise | Does `Realizes` require exact 0/1 output on all `2^{t * n_w}` inputs? | **YES (`PROVED`)** | `distinctPower F w t` (`Network.lean:89-91`) and `flatten` (`Network.lean:81-83`) are total; `Net F (lists w t) .unit (fun x _ => distinctPower F w t x) v` enforces function equality on every `x : Val (lists w t)`. |
| (b) No free fan-out | Can `Net` read an input wire more than once without an explicit copy vertex? | **NO (`PROVED`)** | `Rewire` (`Network.lean:45-56`) is proved bijective in `Rewire.inverse` (`FunctionNetwork.lean:22-38`); `par`, `comp`, `trace` consume each wire once (`Network.lean:59-71`). Duplication requires explicit `Net.table .bit (.pair .bit .bit)` copy nodes (`wd = 3 ≤ 3`). |
| (c) Boundary & arity | Does `Realizes` count boundary bits (`m = v + t * listBits w`) and enforce `wd a + wd b ≤ 3`? | **YES (`PROVED`)** | `Net.table` requires `h : wd a + wd b ≤ 3` at cost `1` (`Network.lean:61`); `Realizes F w t m` sets `m = v + t * listBits w` (`Network.lean:93-94`). |
| (d) Explicit `σ`/`η` | Can `σ` / `η` be extracted explicitly or only existentially (`∃ η > 0`)? | **EXISTENTIAL ONLY (`PROVED` / `CITED`)** | `BatchDescent.hard` uses `Diagonal.hard_of_resists` (`Broadcast.lean:556-568`) via `by_contra bad` and existential `Encoded F` (`Compilation.lean:867`), plus `η = σ / 15` (`Reduction.lean:36`). `build/list.tex:137-162` likewise uses existential `a, δ, ξ > 0` from `[oaG]`/`[oaP]`. |
| (e) `t = 1` survival | Does any step require `t > 1` or field-lifting that fails at `t = 1`? | **NO — `t = 1` SURVIVES (`PROVED`)** | `manyList_full` (`Hard.lean:20-24`) quantifies `1 ≤ t` and `(t : ℝ) ≤ 2^(w^(1+η))`; at `t = 1`, `Nat.log 2 1 = 0`, `2^0 ≤ 1`, and `F = ZMod 2` directly satisfies `[Field (ZMod 2)] [Finite (ZMod 2)]` with zero field lifting. |
| (f) Paper vs Lean bounds | How does `thm:many` in `paper.pdf` compare with `manyList_full` and `manyList`? | **LEAN IS STRONGER (`PROVED`)** | Paper `thm:many`: `1 ≤ t ≤ 2^w`, `vol_k > t n_w w^σ`. Lean `manyList_full`: `1 ≤ t ≤ 2^(w^(1+η))`, `m > t * listBits w * w^η` (wider `t`, no factor of 3). Lean `manyList`: `1 ≤ t ≤ listBits w`, `3 * m > t * listBits w * w^σ`. |

## Detailed Notes

### (a) Total / Non-Promise Semantics
In `OAI/LinearAlgebra/MatrixExponent/Network.lean`:
- `flatten {a : Wire} : (w : ℕ) → Val (tree w a) → List (Val a)` (`L81-83`) builds a total list of length `2 ^ w` (`Tagged.length_flatten`, `Tags.lean:32`).
- `distinctPower F w t` (`L89-91`) returns `1` on `0` and `(if (flatten w x.1).Nodup then 1 else 0) * distinctPower F w t x.2` on `t + 1`.
- `Realizes F w t m` (`L93-94`) demands `Net F (lists w t) .unit (fun x _ => distinctPower F w t x) v`, which by equality of Lean functions `Val (lists w t) → Val .unit → F` holds for every single bitstring `x : Val (lists w t)`.

### (b) Wire Linearity / No Free Fan-Out
Every `Rewire a b f` (`Network.lean:45-56`) is a composition/product of `id`, `swap`, `assoc`, `assoc'`, `unit`, `unit'`. By `Rewire.inverse` (`FunctionNetwork.lean:22-38`), every `Rewire` admits a two-sided inverse. By structural induction on `Net` (`empty`, `table`, `par`, `comp`, `trace`, `pre`, `post`), every exterior wire of `lists w t` enters a single port of a `table` vertex. Reading a bit more than once requires explicit copy vertices `Net.table .bit (.pair .bit .bit) ...` (`wd .bit + wd (.pair .bit .bit) = 3 ≤ 3`), each adding `1` to `v`.

### (c) Boundary & Trivalent Vertex Accounting
`Net.table` (`Network.lean:61`) enforces `wd a + wd b ≤ 3` on every vertex table (gate tables, copy nodes, pin-to-1 nodes, discard nodes) at cost `1`. `Realizes F w t m` (`Network.lean:94`) sets `m = v + t * listBits w`, counting all vertices `v` plus all `t * listBits w` exterior input bits.

### (d) Existential Constants `σ` and `η`
- **Lean:** `BatchDescent.hard` (`Hard.lean:17`) calls `Processor.hard_of_descent`, which calls `Diagonal.hard_of_resists` (`Broadcast.lean:556`). That theorem begins `by_contra bad` (`¬ Tagged.Hard F`), passes `bad` to `BatchDescent.encoded` (`Compilation.lean:867`) -> `Encoded F` (`∃ P C c d, ...`) -> `descent` (`Encoded.lean:82`) -> `α = a / 2`, and derives `False` at a contradiction scale `w` (`Broadcast.lean:567, 650+`). `manyList_full` then sets `η = σ / 15` (`Reduction.lean:36`). Thus no explicit numerical lower bound for `σ` or `η` is constructively extracted; both exist via `Classical.choice` / contradiction.
- **Paper (`list.tex`):** Case 1 (no ports, `list.tex:125`) gives any `0 < σ < 1/2`; Case 2 (finite fields with ports, `list.tex:137-162`) requires `0 < σ < min(a/4, b*δ/4, 1/4)` where `a > 0` (`[oaG]`) and `δ, ξ > 0` (`[oaP]`) are existential.

### (e) `t = 1` & Direct `ZMod 2` Instantiation
In `Tagged/Reduction.lean:349-379`, `manyList_full` checks `1 ≤ t` and `(t : ℝ) ≤ 2 ^ ((w : ℝ) ^ (1 + η))`. At `t = 1`, `v := Nat.log 2 1 = 0`, `2 ^ 0 ≤ 1`, `0 ≤ (w + 1 : ℝ) ^ (1 + η)`, and `transfer` produces a `Net F (inputs (w + 0) (word (w + 0))) .unit (tag F (w + 0) (word (w + 0))) l` contradicting `Tagged.Hard F` at width `w`. No `t > 1` assumption exists, and `ZMod 2` directly satisfies `[Field (ZMod 2)] [Finite (ZMod 2)]` with no field-lifting needed.

### (f) Comparison of `thm:many` (`paper.pdf`) vs `manyList_full` / `manyList` (Lean)
- `paper.pdf` (`obstruction.tex:53-59`): `1 ≤ t ≤ 2^w`, `vol_k(D_w^{\otimes t}) > t n_w w^σ`.
- Lean `manyList_full` (`Hard.lean:20-24`): `1 ≤ t ≤ 2^(w^(1+η))`, `m > t * listBits w * w^η` (both wider `t` range and direct lower bound on `m` without a factor of `3`).
- Lean `manyList` (`Hard.lean:26-27`, `ListBounds.lean:20-23`): `1 ≤ t ≤ listBits w`, `3 * m > t * listBits w * w^σ` (where `listBits w = 2 * w * 2^w ≥ 2^w`, matching `vol_k ≤ 3 * m`).
