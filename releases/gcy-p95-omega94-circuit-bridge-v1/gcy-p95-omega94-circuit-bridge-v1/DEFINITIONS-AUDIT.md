# Definitional-Faithfulness Audit: `GcyCircuitBridge.lean`, `GcyCircuitUpperBound.lean` & OpenAI `BatchDescent.Hard`

Timestamp (UTC): `2026-12-05T20:32:30Z`
Upstream commit: `https://github.com/openai/math` @ `231fff3d84657fd4e36282e32c099d048bbe6b68`
Lean modules audited:
- `lean/GcyCircuitBridge.lean` (`21,422` bytes, `466` lines, SHA-256 `f9c9f25b2f8af798a867db9950d3404ab3209fce8c5dbf3dac55d33461bcd3f1`)
- `lean/GcyCircuitUpperBound.lean` (`23,630` bytes, `510` lines, SHA-256 `a275afda47cddb3423c44b4705c221c1d6c6300673a1575fc54fb4fb1f22dd0d`)

---

## 1. `distinctPower F w t` — Element Distinctness & Totality (`PROVED`)

### Verbatim Lean definitions

From `OAI/LinearAlgebra/MatrixExponent/Network.lean`:

```lean
-- Network.lean:14-22
inductive Wire
  | bit
  | unit
  | pair (a b : Wire)

abbrev Val : Wire → Type
  | .bit => Bool
  | .unit => Unit
  | .pair a b => Val a × Val b
```

```lean
-- Network.lean:73-94
abbrev word : ℕ → Wire
  | 0 => .unit
  | n + 1 => .pair .bit (word n)

abbrev tree : ℕ → Wire → Wire
  | 0, a => a
  | w + 1, a => .pair (tree w a) (tree w a)

def flatten {a : Wire} : (w : ℕ) → Val (tree w a) → List (Val a)
  | 0, x => [x]
  | w + 1, x => flatten w x.1 ++ flatten w x.2

abbrev lists (w : ℕ) : ℕ → Wire
  | 0 => .unit
  | t + 1 => .pair (tree w (word (2 * w))) (lists w t)

def distinctPower (F : Type) [Field F] (w : ℕ) : (t : ℕ) → Val (lists w t) → F
  | 0, _ => 1
  | t + 1, x => (if (flatten w x.1).Nodup then 1 else 0) * distinctPower F w t x.2

def Realizes (F : Type) [Field F] (w t m : ℕ) : Prop :=
  ∃ v, Net F (lists w t) .unit (fun x _ => distinctPower F w t x) v ∧ m = v + t * listBits w
```

From `OAI/LinearAlgebra/MatrixExponent/ListBounds.lean:13-14`:

```lean
/-- A list contains `2^w` records, each with `2*w` bits. -/
def listBits (w : ℕ) : ℕ := 2 * w * 2 ^ w
```

### Faithfulness & Totality Check
1. **Exact Element Distinctness:** `tree w (word (2 * w))` is a balanced binary tree of $2^w$ leaves, each leaf a $(2w)$-bit word (`word (2 * w)`). `flatten w` returns a `List (Val (word (2 * w)))` of exact length $2^w$ (`Tagged.length_flatten`, `Tagged/Tags.lean:32`). `(flatten w x.1).Nodup` holds if and only if all $2^w$ words in the list are pairwise distinct (`List.Nodup`). At `t = 1`, `Val (lists w 1) = Val (tree w (word (2 * w))) × Unit` has `wd (lists w 1) = 1 * listBits w = 2 * w * 2 ^ w` bits (`wd_lists`, `Distinctness.lean:11`), and `distinctPower F w 1 x = if (flatten w x.1).Nodup then 1 else 0`.
2. **Total (Non-Promise) Domain:** `distinctPower F w t` is a total Lean function of type `Val (lists w t) → F` defined across all $2^{t \cdot \mathrm{listBits}(w)}$ bitstrings in `Val (lists w t)`. There is zero promise hypothesis, zero well-formedness precondition on the words, and zero subset restriction: `Realizes F w t m` demands function equality `(fun x _ => distinctPower F w t x)` on the entire type `Val (lists w t)`.

---

## 2. `Net F a b k m` Volume `m` — Faithfulness as a Size Measure (`PROVED`)

### Verbatim Lean definitions

From `OAI/LinearAlgebra/MatrixExponent/Network.lean:40-71`:

```lean
def wd : Wire → ℕ
  | .bit => 1
  | .unit => 0
  | .pair a b => wd a + wd b

inductive Rewire : (a b : Wire) → (Val a → Val b) → Prop
  | id (a) : Rewire a a (fun x => x)
  | swap (a b) : Rewire (.pair a b) (.pair b a) (fun x => (x.2, x.1))
  | assoc (a b c) : Rewire (.pair (.pair a b) c) (.pair a (.pair b c))
      (fun x => (x.1.1, x.1.2, x.2))
  | assoc' (a b c) : Rewire (.pair a (.pair b c)) (.pair (.pair a b) c)
      (fun x => ((x.1, x.2.1), x.2.2))
  | unit (a) : Rewire (.pair a .unit) a (fun x => x.1)
  | unit' (a) : Rewire a (.pair a .unit) (fun x => (x, ()))
  | comp {a b c f g} : Rewire a b f → Rewire b c g → Rewire a c (fun x => g (f x))
  | par {a b c d f g} : Rewire a b f → Rewire c d g →
      Rewire (.pair a c) (.pair b d) (fun x => (f x.1, g x.2))

/-- The last index counts vertices, excluding exterior wires. -/
inductive Net (F : Type) [Field F] : (a b : Wire) → (Val a → Val b → F) → ℕ → Prop
  | empty : Net F .unit .unit (fun _ _ => 1) 0
  | table (a b) (k : Val a → Val b → F) (h : wd a + wd b ≤ 3) : Net F a b k 1
  | par {a b c d k l m n} : Net F a b k m → Net F c d l n →
      Net F (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n)
  | comp {a b c k l m n} : Net F a b k m → Net F b c l n →
      Net F a c (fun x z => ∑ y : Val b, k x y * l y z) (m + n)
  | trace {a b c k m} : Net F (.pair a c) (.pair b c) k m →
      Net F a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m
  | pre {a b c f k m} : Net F b c k m → Rewire a b f →
      Net F a c (fun x y => k (f x) y) m
  | post {a b c f k m} : Net F a b k m → Rewire c b f →
      Net F a c (fun x y => k x (f y)) m
```

From `OAI/LinearAlgebra/MatrixExponent/FunctionNetwork.lean:22-42`:

```lean
theorem Rewire.inverse {f : Val a → Val b} (h : Rewire a b f) :
    ∃ g, Rewire b a g ∧ ∀ x y, f x = y ↔ x = g y := by
  ...

/-- The graph tensor of `f` can be realized with at most `m` vertices. -/
def DNet (F : Type) [Field F] (a b : Wire) (f : Val a → Val b) (m : ℕ) : Prop :=
  ∃ v ≤ m, Net F a b (fun x y => if f x = y then 1 else 0) v
```

From `OAI/LinearAlgebra/MatrixExponent/Diagram/Permute.lean:158-159`:

```lean
theorem Rewire.reindex_exists {f : Val a → Val b} (h : Rewire a b f) :
    ∃ e : slots b ≃ slots a, f = reindex e := by
```

### Faithfulness & Expressiveness Check
1. **Exact cost accounting:** Only `Net.table` increments the vertex count (`+1`, requiring `wd a + wd b ≤ 3`). `Net.empty` has cost `0` (`wd .unit = 0`). `Net.par` and `Net.comp` sum vertex counts (`m + n`). `Net.trace`, `Net.pre`, and `Net.post` keep `m` unchanged. `Rewire` is proved bijective on bit-positions (`Rewire.inverse`, `Rewire.reindex_exists`), so `Rewire` never duplicates or discards a wire at cost `0`. In `Realizes F w t m`, `m = v + t * listBits w` (`Network.lean:94`) sums all vertices `v` and all `t * listBits w` exterior input bits.
2. **Expressiveness makes lower bounds at least as strong:** `Net.table a b k h` permits **any** arbitrary tensor table `k : Val a → Val b → F` on up to `3` incident bits (`wd a + wd b ≤ 3`) at unit cost `1`. In particular, it contains every fan-in-2 Boolean gate indicator table (`wd (.pair .bit .bit) + wd .bit = 3`), every `1`-bit copy vertex (`wd .bit + wd (.pair .bit .bit) = 3`), and every `1`-bit pin/discard vertex (`wd .bit + wd .unit = 1 ≤ 3`), alongside arbitrary weighted/non-Boolean trivalent tensors. A lower bound on `Net` size `m` is therefore at least as strong as (never weaker than) a lower bound restricted to Boolean gate tables.

---

## 3. Bridge Direction & Exact Fan-Out Accounting (`BoolCircuit → Net`) (`PROVED`)

### Verbatim Lean definitions and theorems (`lean/GcyCircuitBridge.lean`)

```lean
-- GcyCircuitBridge.lean:25-48
structure BoolGate (w : ℕ) where
  op : Bool → Bool → Bool
  left : Fin w
  right : Fin w

inductive BoolProg (n : ℕ) : ℕ → Type where
  | nil : BoolProg n 0
  | step {s : ℕ} : BoolProg n s → BoolGate (n + s) → BoolProg n (s + 1)

def BoolProg.evalWire {n : ℕ} : {s : ℕ} → BoolProg n s → (Fin n → Bool) → Fin (n + s) → Bool
  | 0, .nil, x, i => x i
  | _ + 1, .step p g, x, i =>
    Fin.lastCases (g.op (p.evalWire x g.left) (p.evalWire x g.right)) (p.evalWire x) i

structure BoolCircuit (n : ℕ) where
  size : ℕ
  prog : BoolProg n size
  output : Fin (n + size)

def BoolCircuit.eval {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  c.prog.evalWire x c.output
```

```lean
-- GcyCircuitBridge.lean:117-119
def ComputesDistinctness (w : ℕ) (c : BoolCircuit (listBits w)) : Prop :=
  ∀ x : Val (lists w 1),
    c.eval ((listsInputEquiv w).symm x) = decide (flatten w x.1).Nodup
```

### Exact Vertex / Wire Fan-Out Accounting
For any wire $k \in \mathrm{Fin}(n + s)$ with fan-out demand $d_k$:
- **Input wires (`fanout_dnet`, `L174-L181`):** `1` discard vertex ($d=0$), `1` identity wire vertex ($d=1$), or $d-1$ binary `dup` vertices ($d \ge 2$). Every case satisfies $\mathrm{cost}(d) \le d + 1$.
- **Gate outputs (`gate_fanout_dnet`, `L183-L195`):** `1` vertex ($d=0$ or $d=1$), or `1` gate vertex composed with $d-1$ `dup` vertices = $d$ vertices ($d \ge 2$). Every case satisfies $\mathrm{cost}(d) \le d + 1$.
- **Conservation of total wire demand:** Each of the $s$ gates adds `+2` to the demand sum of earlier wires (`hsum`, `L320`: `g.left` and `g.right`, uniformly whether distinct or equal), and the final circuit output adds `1` (`∑ i, dem i = 1`, `L386`), so total wire fan-out across all $n + s$ wires is $2s + 1$. Adding `1` final pin-to-1 vertex (`L395-L396`) gives:
  $$v \le n + 3s + 2 \quad \text{and} \quad m = v + n_w \le 2 n_w + 3s + 2.$$
  For $w \ge 1$ ($n_w = 2w \cdot 2^w \ge 4 \ge 2$), $m \le 4s + 3 n_w$, strictly linear in $n_w$ and $s$ with zero super-linear overhead.

---

## 4. `manyList_full` Quantifier Order & Finite Field (`PROVED`)

From `OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean:17-27`:

```lean
theorem hard (F : Type) [Field F] [Finite F] : Tagged.Hard F :=
  Processor.hard_of_descent (descent fun bad => compilation_of_encoded (encoded bad))

theorem manyList_full (F : Type) [Field F] [Finite F] :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ,
      1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) → Realizes F w t m →
      (t : ℝ) * listBits w * (w : ℝ) ^ η < m :=
  Tagged.manyList_full (hard F)
```

- **Field instantiation:** `F = ZMod 2` directly satisfies `[Field (ZMod 2)] [Finite (ZMod 2)]`.
- **Exact quantifier order:** `∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ, 1 ≤ t → (t : ℝ) ≤ 2^(w^(1+η)) → Realizes (ZMod 2) w t m → t * listBits w * w^η < m`.
- Thus `η = σ / 15 > 0` depends ONLY on `F = ZMod 2` (fixed prior to `w`, `t`, `m`, and the circuit/network), `∀ᶠ w` is independent of the network, `∀ m` quantifies over all trivalent networks realizing `distinctPower (ZMod 2) w t`, and `t = 1` satisfies both `1 ≤ 1` and `(1 : ℝ) ≤ 2^(w^(1+η))` for every `w : ℕ`.

---

## 5. Non-Explicitness of `σ` and `η` (`PROVED`)

`Processor.hard_of_descent` (`Processor/Resistance.lean:67-69`) invokes `Diagonal.hard_of_resists` (`Broadcast.lean:556-568`), which establishes `Tagged.Hard F` (`∃ σ : ℝ, 0 < σ ∧ ...`) by classical contradiction (`by_contra bad`, extracting witness `σ` via `Classical.choice` from `¬ Tagged.Hard F → False`), and `Tagged.manyList_full` sets `η := σ / 15` (`Tagged/Reduction.lean:36`). Consequently, the proved bound is $\Omega\bigl(n_w (\log n_w)^\eta\bigr)$ for an unspecified existential constant $\eta > 0$ (super-linear in input bit-length $n_w$, without a named numerical exponent).

---

## 6. Companion Preprints `[oaG]` / `[oaP]` & Reproduction Manifest (`COMPUTED`)

- **Direct imports of `lean/GcyCircuitBridge.lean` (`L1-L5`):** `Lean`, `OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard`, `OAI.LinearAlgebra.MatrixExponent.Diagram.Permute`, `OAI.LinearAlgebra.MatrixExponent.Distinctness`, `OAI.LinearAlgebra.MatrixExponent.CompareExchange`.
- **Transitive `OAI` closure of `GcyCircuitBridge`:** Exactly **`310`** `OAI.*` modules (`manifests/batch_descent_hard_manifest.sha256`'s `309` modules plus `OAI.LinearAlgebra.MatrixExponent.Distinctness`; `Diagram.Permute` and `CompareExchange` are already inside the `309`-module closure).
- **External import roots:** Strictly **`Lean`** and unmodified pinned **`Mathlib`** (`rev = d13f23b723b8a846827a245b89c10fc7d3f11612`, `git status --short` clean).
- **Zero companion-paper postulates:** Neither `GcyCircuitBridge` nor `BatchDescent.Hard` imports any external repository or postulates any theorem from `[oaG]` or `[oaP]`. All `45,556` declarations in the exported environment of `GcyCircuitBridge` (including `boolCircuit_net`, `realizes_of_boolCircuit`, and `boolean_element_distinctness_lower_bound`) pass `leanchecker` (`RC=0`) and `nanoda_bin` (`RC=0`) using strictly `[propext, Classical.choice, Quot.sound]`.

---

## 7. Non-Vacuity Upper-Bound Witness & `w = 0` Boundary (`lean/GcyCircuitUpperBound.lean`, `PROVED`)

- **Boundary at `w = 0` (`empty_boolCircuit_zero`):** `listBits 0 = 2 * 0 * 2 ^ 0 = 0`, and `IsEmpty (BoolCircuit 0)` holds because `BoolCircuit` has no constant wires (`BoolGate 0` requires input wire indices in `Fin 0`, which is empty, and `BoolCircuit 0` requires an output wire in `Fin (0 + s)`). Thus `not_exists_boolCircuit_zero` proves `¬ ∃ c : BoolCircuit (listBits 0), ComputesDistinctness 0 c` (`[propext, Classical.choice, Quot.sound]`). This degenerate `w = 0` boundary is harmless because `boolean_element_distinctness_lower_bound` holds asymptotically (`∀ᶠ w : ℕ in Filter.atTop`, using `w ≥ 1`).
- **Explicit witness for all `w ≥ 1` (`exists_boolCircuit_computesDistinctness`, `exists_boolCircuit_computesDistinctness_poly`):** For every `w ≥ 1`, `listBits w = 2 * w * 2 ^ w ≥ 4 > 0`. Using `flatten_eq_ofFn` and `nodup_iff_pairwise_bits`, `distinctnessCircuit w hw` builds a straight-line XOR-OR-AND pairwise comparison circuit across all ordered pairs `i ≠ j` in `Fin (2 ^ w)` and all `2 * w` bit positions, proving:
  - `ComputesDistinctness w (distinctnessCircuit w hw)`
  - `(distinctnessCircuit w hw).size ≤ 4 * (listBits w) ^ 2`
- **End-to-end non-vacuous lower bound (`nonvacuous_boolean_element_distinctness_lower_bound`):** Combines `boolean_element_distinctness_lower_bound` with `exists_boolCircuit_computesDistinctness_poly` over `Filter.atTop`, checked by `lake env lean -DwarningAsError=true` (`RC=0`), `lake env leanchecker GcyCircuitUpperBound` (`RC=0`), and `nanoda_bin` (`Checked 45676 declarations with no errors`, `NANODA_UB_RC=0`, strictly `[propext, Classical.choice, Quot.sound]`).
