# Paper Bridge: From Fan-In-2 Boolean Circuits to Trivalent `ZMod 2` Tensor Networks & Non-Vacuity Witness

Timestamp (UTC): `2026-12-05T20:32:00Z`

## 1. Fan-In-2 Boolean Circuit Model ($B_2$, Unbounded Fan-Out)
Let $n \ge 1$. A **fan-in-2 Boolean circuit** $C$ of **size** $s \ge 0$ on $n$ input bits is a straight-line sequence of $s$ gates over the full 2-input Boolean basis $B_2 = \{ \mathrm{op} : \{0,1\}^2 \to \{0,1\} \}$ (all 16 binary Boolean functions, including $\mathrm{AND}, \mathrm{OR}, \mathrm{NAND}, \mathrm{NOR}, \mathrm{XOR}, \mathrm{XNOR}$, projections, and constants):
- Wires are indexed by $k \in \{0, 1, \dots, n + s - 1\}$.
- Wires $0, \dots, n-1$ hold the input bits $x_0, \dots, x_{n-1} \in \{0,1\}$.
- Each gate $j \in \{0, \dots, s-1\}$ specifies a basis function $\mathrm{op}_j : \{0,1\}^2 \to \{0,1\}$ and two input wire indices $\ell_j, r_j \in \{0, \dots, n + j - 1\}$, and defines wire $n + j$ by
  $$v_{n+j}(x) = \mathrm{op}_j\bigl(v_{\ell_j}(x),\, v_{r_j}(x)\bigr).$$
- A designated output wire $o \in \{0, \dots, n + s - 1\}$ determines the circuit's total Boolean output $C(x) = v_o(x) \in \{0,1\}$ for every $x \in \{0,1\}^n$.
- Any wire $k$ may appear arbitrarily many times among $\{\ell_j, r_j\}_{j < s} \cup \{o\}$ (unbounded fan-out).

*(Boundary note at $n = 0$:* When $w = 0$, $\mathrm{listBits}(0) = 2 \cdot 0 \cdot 2^0 = 0$. Because `BoolCircuit` has no constant wires (`BoolGate 0` requires input wire indices in `Fin 0`, which is empty, and `BoolCircuit 0` requires an output wire in `Fin (0 + s)`), `IsEmpty (BoolCircuit (listBits 0))` is proved in `lean/GcyCircuitUpperBound.lean`. This boundary case is harmless because the lower bound in `boolean_element_distinctness_lower_bound` holds asymptotically (`∀ᶠ w`, where $w \ge 1$ and $\mathrm{listBits}(w) \ge 4 > 0$.)*

## 2. Exact Translation to a Trivalent `ZMod 2` Tensor Network (`Net (ZMod 2)`)
Let $k = \mathbb{F}_2$ (`ZMod 2`). For any wire $k \in \{0, \dots, n + s - 1\}$, let $d_k \ge 0$ denote its total fan-out count:
$$d_k := \#\{ j < s : \ell_j = k \} + \#\{ j < s : r_j = k \} + \mathbf{1}[o = k].$$
Summing over all $n + s$ wires gives the exact conservation identity:
$$\sum_{k=0}^{n+s-1} d_k = 2s + 1.$$

In `lean/GcyCircuitBridge.lean`, we construct a trivalent $\mathbb{F}_2$-tensor network (`Net (ZMod 2)`) with exterior input bundle `word n`, exterior output bundle `.unit`, and vertex count $v$:

1. **Fan-out / discard gadgets (`fanout d`):**
   - For $d = 0$: a single arity-1 discard table $T_{\mathrm{disc}}(b) = 1 \in \mathbb{F}_2$ (`1` vertex, arity $1 + 0 = 1 \le 3$).
   - For $d = 1$: a single arity-2 equality table $T_{\mathrm{id}}(a, b) = \mathbf{1}[a = b] \in \mathbb{F}_2$ (`1` vertex, arity $1 + 1 = 2 \le 3$).
   - For $d \ge 2$: start with the arity-3 copy table $T_{\mathrm{dup}}(a; b_1, b_2) = \mathbf{1}[a = b_1 \land a = b_2]$ (`1` vertex, arity $1 + 2 = 3 \le 3$), and chain $d - 2$ additional $T_{\mathrm{dup}}$ tables by wiring one output bit of the accumulated network into the input of the next $T_{\mathrm{dup}}$ via `Net.par` + `Net.trace` over that 1 internal bit (`0` extra vertices). This uses $d - 1$ vertices total for $d \ge 2$.
   - In every case $d \ge 0$, `fanout d` uses at most $d + 1$ vertices and represents the exact indicator function $\mathbf{1}[y = (a, a, \dots, a)]$.

2. **Gate-with-fanout gadgets (`gateFanout op d`):**
   - For $d = 0$: a single arity-2 trivial table $T_0((a,b)) = 1$ (`1` vertex, arity $2 + 0 = 2 \le 3$).
   - For $d = 1$: a single arity-3 gate table $T_{\mathrm{op}}((a,b), c) = \mathbf{1}[\mathrm{op}(a,b) = c]$ (`1` vertex, arity $2 + 1 = 3 \le 3$).
   - For $d \ge 2$: compose (`Net.comp`) $T_{\mathrm{op}}$ (`1` vertex) with `fanout d` ($d - 1$ vertices), using $d$ vertices total.
   - In every case $d \ge 0$, `gateFanout op d` uses at most $d + 1$ vertices and computes $\mathbf{1}[y = (\mathrm{op}(a,b), \dots, \mathrm{op}(a,b))]$.

3. **Gate-by-gate wiring via `Net.par` + `Rewire` + `Net.trace`:**
   For $0 \le r \le s$ and any demand profile $\mathrm{dem} : \mathrm{Fin}(n+r) \to \mathbb{N}$:
   - Base ($r = 0$): place `fanout (dem i)` in parallel (`Net.par`) across $i \in \mathrm{Fin}(n)$, using at most $n + \sum_{i<n} \mathrm{dem}(i)$ vertices.
   - Step ($r \to r + 1$, gate $g = (\mathrm{op}, \ell, r_{\mathrm{in}})$): set
     $$\mathrm{dem}'(i) := \mathrm{dem}(i) + \mathbf{1}[i = \ell] + \mathbf{1}[i = r_{\mathrm{in}}],$$
     so $\sum_i \mathrm{dem}'(i) = \bigl(\sum_{i < n+r} \mathrm{dem}(i)\bigr) + 2$. Take the network for $(r, \mathrm{dem}')$ in parallel (`Net.par`) with `gateFanout op (dem (n+r))`, apply a zero-vertex `Rewire` pulling out one copy of wire $\ell$ and one copy of wire $r_{\mathrm{in}}$ (uniformly handling both $\ell \ne r_{\mathrm{in}}$ and $\ell = r_{\mathrm{in}}$), and apply `Net.trace` over that 2-bit pair `.pair .bit .bit`.
   - Since the previous network computes $\mathbf{1}[y' = \text{expected}(x)]$ and `gateFanout` computes $\mathbf{1}[w = \text{copies}(\mathrm{op}(b_1, b_2))]$, the sum over $(b_1, b_2) \in \{0,1\}^2$ has exactly one nonzero term—namely $(b_1, b_2) = (v_\ell(x), v_{r_{\mathrm{in}}}(x))$—and equals $1$ (in $\mathbb{F}_2$, no cancellation) iff all remaining outputs equal their exact circuit values.
   - This adds at most $3 + \mathrm{dem}(n+r)$ to the vertex bound per gate, giving at $r = s$ with demand $\mathrm{dem}_{\mathrm{out}}(k) = \mathbf{1}[k = o]$ ($\sum_k \mathrm{dem}_{\mathrm{out}}(k) = 1$):
     $$v_{\mathrm{eval}} \le n + 3s + 1.$$

4. **Output pinning and exterior bit rewiring:**
   - Compose (`Net.comp`) the single output wire `.bit` with the arity-1 pin-to-1 table $T_{\mathrm{pin}}(b) = \mathbf{1}[b = 1]$ (`1` vertex, arity $1 + 0 = 1 \le 3$). Total vertices:
     $$v \le n + 3s + 2.$$
   - For $n = n_w = 2w\,2^w = \mathrm{listBits}(w)$ ($w \ge 1$, so $n_w \ge 4$), prepend a zero-vertex `Rewire` (`Net.pre`) mapping `lists w 1` to `word (listBits w)` (since `wd (lists w 1) = listBits w = wd (word (listBits w))`).
   - Total size $m = v + n_w$ satisfies:
     $$m \le 2 n_w + 3s + 2 \le 4s + 3 n_w = C \cdot s + C' \cdot n_w \qquad (C = 4,\; C' = 3).$$
   - On every $x \in \mathrm{Val}(\mathrm{lists}\; w\; 1)$, the network evaluates to $1 \in \mathbb{F}_2$ if $C(x) = 1$ and $0 \in \mathbb{F}_2$ if $C(x) = 0$. Hence if $C$ computes Element Distinctness on $2^w$ words of $2w$ bits, then `Realizes (ZMod 2) w 1 m` holds. (Here $w \ge 1$ is harmless vs. $w = 0$, where `BoolCircuit 0` has no constant wires and is `IsEmpty`, because `boolean_element_distinctness_lower_bound` quantifies `∀ᶠ w`.)

## 3. Composition with `BatchDescent.manyList_full (ZMod 2)` at `t = 1`
Instantiating `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full` at `F = ZMod 2` and `t = 1` (`1 ≤ 1` and `(1 : ℝ) ≤ 2 ^ (w ^ (1 + η))` hold for all `w : ℕ`) yields an existential constant $\eta > 0$ such that for all sufficiently large $w$ and any fan-in-2 Boolean circuit $C$ of size $s$ deciding Element Distinctness on $n_w = 2w\,2^w$ input bits:
$$n_w w^\eta < m \le 4s + 3 n_w \implies s > \frac{n_w w^\eta - 3 n_w}{4} = \Omega\bigl(n_w (\log n_w)^\eta\bigr).$$
(In fact, with the tighter bound $m \le 3s + 2n_w + 2$, $s > (n_w w^\eta - 2 n_w - 2)/3$.)

## 4. Explicit Non-Vacuity Witness (`lean/GcyCircuitUpperBound.lean`, `PROVED`)
To prove formally that `GcyCircuitBridge.boolean_element_distinctness_lower_bound` is never vacuously satisfied by `ComputesDistinctness w c → False`, `lean/GcyCircuitUpperBound.lean` constructs an explicit fan-in-2 Boolean circuit `distinctnessCircuit w hw : BoolCircuit (listBits w)` for every $w \ge 1$:
- Two constant gates initialize `falseWire` and `trueWire` from input wire `0` (`0 < listBits w` for $w \ge 1$).
- For every ordered pair of distinct record indices $i \ne j \in \mathrm{Fin}(2^w)$, `foldXorOr` computes $\bigvee_{k=0}^{2w-1} (b_{i,k} \oplus b_{j,k})$ using `2 * (2w)` gates (`xor` + `||`).
- `foldPairs` conjoins all pairs via `&&` onto `trueWire`, producing total size $s \le 2 + 2^{2w}(4w + 1) \le 4 n_w^2 = O(n_w^2)$.
- Thus `exists_boolCircuit_computesDistinctness`, `exists_boolCircuit_computesDistinctness_poly`, `eventually_exists_boolCircuit_computesDistinctness`, and `nonvacuous_boolean_element_distinctness_lower_bound` are all proved in Lean `4.34.1` with zero `sorry` and strictly `[propext, Classical.choice, Quot.sound]`.
