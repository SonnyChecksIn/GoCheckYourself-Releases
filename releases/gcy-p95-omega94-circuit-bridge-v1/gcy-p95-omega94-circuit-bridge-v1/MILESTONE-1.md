# Milestone 1: Source Pin, Companion Dependency Audit & Lean Core Correspondence

Timestamp (UTC): `2026-12-05T19:17:21Z`
Status: `COMPUTED` / `PROVED` (Lean core) / `CITED` (paper sources)

## 1. Source Pin & Deterministic SHA-256 Manifests (`COMPUTED`)
- **Upstream repository & commit:** `https://github.com/openai/math` @ `231fff3d84657fd4e36282e32c099d048bbe6b68`
- **Upstream preprint (`paper.pdf`):** `preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf`
  - Bytes: `1,075,142` | Pages: `111` | SHA-256: `ddde9ab7755596c6f0210c148985f9761f2c291582e4d0a045987ad1766e5a01`
- **`BatchDescent.Hard` closure (`309` OAI Lean modules):**
  - Bytes: `7,357,998` | Lines: `168,333`
  - Manifest file: `manifests/batch_descent_hard_manifest.sha256`
  - Manifest SHA-256: `7c43b9c70e67d42eafcfa69801de3e9e0c87a4b3b7da7bcc04f49adbb9958927`
- **`ExactExponent` closure (`592` OAI Lean modules; superset of the `309` modules):**
  - Bytes: `11,365,346` | Lines: `257,771`
  - Manifest file: `manifests/exact_exponent_manifest.sha256`
  - Manifest SHA-256: `61618faf8fbd6b09d050dc36aae41d5d760eb61505d84f761cf5d25f8d53a013`

## 2. Exact Verbatim Quotes from `build/obstruction.tex` (`CITED`)

1. **Size and volume definitions (`obstruction.tex:11-21`):**
   > A \emph{bit tensor} of arity \(u\) is a function \(\{0,1\}^u\to k\). In a tensor network each vertex carries such a table. A wire pairs two argument positions, and each unpaired position is a named exterior bit. For a fixed setting of the exterior bits, multiply the vertex entries and sum over all settings of the internal wires. This gives the tensor represented by the network. A network is \emph{trivalent} if each vertex has arity at most three. Its \emph{size} counts the vertices and exterior bits. Its \emph{volume} counts the vertices and all wires, including the exterior wires. These counts agree up to an absolute factor by trivalency.

2. **Theorem 2.2 (`thm:many`, Volume of list distinctness, `obstruction.tex:46-60`):**
   > For \(w\ge1\), let \(D_w\) be the zero-one tensor for a list of \(2^w\) words of \(2w\) bits each. Its value is one exactly when the words are pairwise distinct. It has \(n_w=2w\,2^w\) exterior bits. The tensor \(D_w^{\otimes t}\) tests distinctness separately within each of \(t\) independently specified lists. The network may connect vertices across lists. Let \(\operatorname{vol}_k\) denote minimum trivalent volume over \(k\).
   > \begin{theorem}[Volume of list distinctness]\label{thm:many}
   > There is a constant \(\sigma>0\), depending only on \(k\), such that for all sufficiently large \(w\) and every integer \(1\le t\le 2^w\),
   > \begin{equation}\label{eq:many}
   > \operatorname{vol}_k(D_w^{\otimes t}) > t n_w w^\sigma .
   > \end{equation}
   > \end{theorem}

3. **Boolean-to-tensor-network conversion in Proposition 2.3 (`prop:finitefield`, `obstruction.tex:74-78`):**
   > To realize this circuit as a tensor network, use the zero-one table of each gate, copy bits at fan-outs with equality tables, and pin the output to one. For each accepted input there is exactly one consistent assignment of the internal wires.

## 3. Companion Dependency Audit (`[oaG]` & `[oaP]` vs `BatchDescent.Hard` Lean Cone)
- **In `paper.pdf` (`build/list.tex`),** the proof of `thm:many` cites six external items from two same-day companion preprints:
  - `[oaG]` (*Euclidean geometry in the asymptotic spectrum of tensors*): `Definition def:tag` (`list.tex:15`), `Definition def:ports` (`list.tex:53`), `Proposition prop:oracle-descent` (`list.tex:146`).
  - `[oaP]` (*Circuit lower bounds for Hamiltonian cycle and the permanent*): `Theorem prod:main` (`list.tex:86`), `Corollary cor:graph-entropy` (`list.tex:98`), `Theorem thm:batches` (`list.tex:137`).
- **In Lean (`OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard`):**
  - **Self-contained inside the `309`-module closure (`COMPUTED`):** Lean does NOT import any external `[oaG]`/`[oaP]` companion paper prose or external Lean package. Instead, `BatchDescent.hard` is proved internally from `OAI.LinearAlgebra.MatrixExponent.*` + `OAI.LinearAlgebra.TensorSpectrum.*` (`Processor/Resistance.lean`, `Diagonal/Broadcast.lean`, `BatchDescent/Encoded.lean`, `BatchDescent/Compilation.lean`, `Rounds/*`, `Sphere/*`, `Assembly/*`, `Tagged/*`).
  - **External Lean dependencies (`COMPUTED`):** Strictly `Lean` and unmodified pinned `Mathlib` at commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (`git status --short` clean). No patched libraries.

## 4. Lean Core Receipt on `ExactExponent` & `Hard.lean` (`COMPUTED`)
- **`#print axioms`:** `square_exponent`, `dual_exponent`, `rectangular_exponent`, `OAI.LinearAlgebra.MatrixExponent.BatchDescent.hard`, `manyList_full`, and `manyList` all depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Kernel checks (`logs/WSL-LEAN-RECEIPT.txt`, `logs/nanoda.log`):** Clean-room build (`9,517` jobs, `BUILD_RC=0`), `lake env leanchecker OAI.LinearAlgebra.SpectralBooks.ExactExponent` (`LEANCHECKER_EXACT_RC=0`), `lake env leanchecker OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard` (`LEANCHECKER_HARD_RC=0`), and `lake env leanchecker GcyCheck` (`LEANCHECKER_GCY_RC=0`); `nanoda_bin` over the exported environment (`95,910` declarations checked, `NANODA_RC=0`), `sorry = 0`, `native_decide = 0`, `OAI opaques = 0` (`39` Mathlib/Lean core `opaqueInfo` constants in the `94,731`-constant `EXACT_EXP` cone, `21` in the `44,755`-constant `MANY_LIST` cone).

## 5. Field-by-Field Correspondence Table (`Network.lean`, `ListBounds.lean`, `Hard.lean` vs `paper.pdf`)

| Lean symbol & file | Exact Lean definition / type | Paper counterpart (`obstruction.tex`) |
|---|---|---|
| `Wire` (`Network.lean:14-17`) | `bit \| unit \| pair (a b : Wire)` | Binary tree of bit-wire positions |
| `Val` (`Network.lean:19-22`) | `Bool \| Unit \| Val a × Val b` | Bit-string assignments $\{0,1\}^u$ |
| `wd` (`Network.lean:40-43`) | `bit => 1`, `unit => 0`, `pair a b => wd a + wd b` | Arity $u$ (number of bits on a wire bundle) |
| `Rewire` (`Network.lean:45-56`) | Inductive relation on `Val a → Val b` closed under `id`, `swap`, `assoc`, `assoc'`, `unit`, `unit'`, `comp`, `par` | Pure bijective re-indexing/re-parenthesization of wire positions (0 vertices) |
| `Net F a b k v` (`Network.lean:59-71`) | Inductive predicate: `empty` (`0`), `table` (`wd a + wd b ≤ 3`, cost `1`), `par` (`m+n`), `comp` (sum over `Val b`, cost `m+n`), `trace` (sum over `Val c`, cost `m`), `pre`/`post` (`Rewire`, cost `m`) | Trivalent $k$-tensor network with $v$ vertices, summing product of vertex tables over all internal wires |
| `word n` (`Network.lean:73-75`) | `0 => .unit`, `n+1 => .pair .bit (word n)` | $n$-bit word (`2w` bits when `n = 2 * w`) |
| `tree w a` (`Network.lean:77-79`) | `0 => a`, `w+1 => .pair (tree w a) (tree w a)` | Balanced binary tree of $2^w$ records of type `a` |
| `flatten w` (`Network.lean:81-83`) | `Val (tree w a) → List (Val a)` of length $2^w$ | Ordered list of $2^w$ words |
| `lists w t` (`Network.lean:85-87`) | `0 => .unit`, `t+1 => .pair (tree w (word (2*w))) (lists w t)` | Exterior wire bundle of $t$ independent lists of $2^w$ words of $2w$ bits |
| `distinctPower F w t` (`Network.lean:89-91`) | `0 => 1`, `t+1 => (if (flatten w x.1).Nodup then 1 else 0) * distinctPower F w t x.2` | Tensor $D_w^{\otimes t}$: product over $t$ lists of $\mathbf{1}[\text{words pairwise distinct}]$ |
| `listBits w` (`ListBounds.lean:14`) | `2 * w * 2 ^ w` | Exterior bits per list $n_w = 2w\,2^w$ |
| `Realizes F w t m` (`Network.lean:93-94`) | `∃ v, Net F (lists w t) .unit (fun x _ => distinctPower F w t x) v ∧ m = v + t * listBits w` | Trivalent $k$-network realizing $D_w^{\otimes t}$ of size $m = v + t n_w$ |
| `ManyList P` (`ListBounds.lean:20-23`) | `∃ σ > 0, ∀ᶠ w, ∀ t m, 1 ≤ t → t ≤ listBits w → P w t m → t * listBits w * w^σ < 3 * m` | Lower bound $3m > t n_w w^\sigma$ (note trivalent $\operatorname{vol}_k \le 3m$ in `obstruction.tex`) |
| `BatchDescent.manyList_full` (`Hard.lean:20-24`) | `∀ F [Field F] [Finite F], ∃ η > 0, ∀ᶠ w, ∀ t m, 1 ≤ t → (t : ℝ) ≤ 2^(w^(1+η)) → Realizes F w t m → t * listBits w * w^η < m` | Strong size lower bound $m > t n_w w^\eta$ up to $t \le 2^{w^{1+\eta}}$ |
