import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# The extended Nullstellensatz model over F2 (reduced form)

23 October 2026.

Everything is stated in the *reduced* (multilinear) form that the degree-five draft, the union-theory packet and
the induction-candidate packet use (Lemma 0 of `pvnp-2bit-proof-001/PROOF-v2.md` identifies the reduced spaces
with the polynomial-ring spaces).

* `Mono α`  : a multilinear monomial over the variable type `α`, i.e. a finite set of variables; the product is
  the union (so `x * x = x`), the unit is the empty set, the degree is the cardinality.
* `Poly α`  : the Boolean ring `A[V]` of multilinear polynomials over F2 in the variables `α`, realised as the
  monoid algebra `(ZMod 2)[Mono α]`; `X m` is the monomial `m` as a polynomial.
* `old : Finset α` : the original variables `V_0`; `A` (the submodule `ENS.A old`) is the set of polynomials that
  use only original variables.
* `Gen α` : a generator `f` of a system (a reduced polynomial with its *charge*, the ordinary degree charged
  before reduction).  An *admitted row at budget D* with multipliers from `U` is `X m * f.poly` with `m ⊆ U` and
  `deg m + charge f ≤ D` (`ENS.Rows`); `ENS.W D G U` is their span.
* `Block α`, `Package α` : complete leveled ENS packages (Krajíček 2023, Definition 2.1): a block has arguments
  `g_1..g_m`, accuracy `h` and fresh selectors `r_{u,j}`; its companions are
  `E_i = g_i * Π_u (1 + Σ_j r_{u,j} g_j)` with charge `deg g_i + h (q + 1)`, `q` the largest argument degree
  (step 4 of the proof of Theorem A in the draft).  A package is a list of blocks; every companion of every block
  is present, so packages are complete by construction.  The selector field equations `r^2 - r` reduce to `0`
  and contribute nothing to any span (`ENS.W_cons_zero`); they are therefore not listed.
* `ENS.Wext old D F E = W_D(F, E)`, `ENS.R old D F = R_D(F)`, `ENS.C old D F E = C_D(F, E) = W_D(F,E) ∩ A`.
* A base design at budget `D` is a linear `ℓ₀ : Poly α →ₗ ZMod 2` with `ℓ₀ 1 = 1` killing `R_D(F)`.
* `ENS.Psi old φ` is the linear map `X (m₀ ⊔ s) ↦ φ_s * X m₀` (`m₀` the old part, `s` the selector part of a
  monomial), so `ℓ_φ = ℓ₀ ∘ Psi φ` is the functional `ℓ_φ(m₀ s) = ℓ₀(φ_s m₀)` of the written proof.
* `ENS.IsPseudoCompletion old ℓ₀ D F E φ` : `φ_1 = 1`, `φ_s ∈ A`, `deg φ_s ≤ |s|`, and `ℓ_φ` vanishes on
  `W_D(F, E)` (union-theory-001 THEOREM.md Section 5; induction-candidate-001 THEOREM.md Section 1).
-/

open Finset
open scoped Pointwise

noncomputable section

namespace ENS

/-! ## Monomials -/

/-- A multilinear monomial: a finite set of variables. -/
@[ext] structure Mono (α : Type*) where
  s : Finset α
deriving DecidableEq

variable {α : Type*} [DecidableEq α]

instance : CommMonoid (Mono α) where
  mul m n := ⟨m.s ∪ n.s⟩
  one := ⟨∅⟩
  mul_assoc a b c := Mono.ext (Finset.union_assoc _ _ _)
  one_mul a := Mono.ext (Finset.empty_union _)
  mul_one a := Mono.ext (Finset.union_empty _)
  mul_comm a b := Mono.ext (Finset.union_comm _ _)

@[simp] theorem Mono.mul_s (m n : Mono α) : (m * n).s = m.s ∪ n.s := rfl
@[simp] theorem Mono.one_s : (1 : Mono α).s = ∅ := rfl
@[simp] theorem Mono.mk_mul_mk (s t : Finset α) : (⟨s⟩ * ⟨t⟩ : Mono α) = ⟨s ∪ t⟩ := rfl
theorem Mono.eta (m : Mono α) : (⟨m.s⟩ : Mono α) = m := rfl

/-- The degree of a monomial is the number of its variables. -/
def Mono.deg (m : Mono α) : ℕ := m.s.card

theorem Mono.deg_mul_le (m n : Mono α) : (m * n).deg ≤ m.deg + n.deg := Finset.card_union_le _ _

/-! ## The Boolean ring of multilinear polynomials -/

/-- `A[V]`: multilinear polynomials over F2 in the variables `α`. -/
abbrev Poly (α : Type*) [DecidableEq α] := MonoidAlgebra (ZMod 2) (Mono α)

/-- The monomial `m` as a polynomial. -/
def X (m : Mono α) : Poly α := MonoidAlgebra.single m 1

/-- The variable `v` as a polynomial. -/
def Xv (v : α) : Poly α := X ⟨{v}⟩

theorem X_mul_X (m n : Mono α) : X m * X n = X (m * n) := by
  simp [X, MonoidAlgebra.single_mul_single]

@[simp] theorem X_one : X (1 : Mono α) = 1 := rfl

theorem X_ne_zero (m : Mono α) : X m ≠ 0 := by
  simp [X, MonoidAlgebra.single_eq_zero]

theorem coeff_X (m : Mono α) : (X m).coeff = Finsupp.single m 1 := rfl

@[simp] theorem support_X (m : Mono α) : (X m).coeff.support = {m} := by
  rw [coeff_X]; exact Finsupp.support_single_ne_zero m one_ne_zero

theorem single_eq_smul_X (m : Mono α) (r : ZMod 2) : MonoidAlgebra.single m r = r • X m := by
  rw [X, MonoidAlgebra.smul_single', mul_one]

/-- Every polynomial is the sum of its monomials. -/
theorem eq_sum_X (p : Poly α) : p = ∑ m ∈ p.coeff.support, p.coeff m • X m := by
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_smul, coeff_X, Finsupp.smul_single_one]
  exact (Finsupp.sum_single p.coeff).symm

/-- Linear maps agreeing on all monomials agree everywhere. -/
theorem Poly.linearMap_ext {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {f g : Poly α →ₗ[ZMod 2] M} (h : ∀ m : Mono α, f (X m) = g (X m)) : f = g := by
  apply LinearMap.ext
  intro p
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m r => rw [single_eq_smul_X, map_smul, map_smul, h m]

/-- The polynomial `p` uses only variables of `U`. -/
def Poly.VarsIn (p : Poly α) (U : Finset α) : Prop := ∀ m ∈ p.coeff.support, m.s ⊆ U

/-- The polynomial `p` has (multilinear) degree at most `d`. -/
def Poly.DegLE (p : Poly α) (d : ℕ) : Prop := ∀ m ∈ p.coeff.support, m.deg ≤ d

/-- The (multilinear) degree of a polynomial. -/
def Poly.deg (p : Poly α) : ℕ := p.coeff.support.sup Mono.deg

theorem Poly.degLE_deg (p : Poly α) : p.DegLE p.deg := fun m hm => Finset.le_sup (f := Mono.deg) hm

theorem Poly.deg_le_of_degLE {p : Poly α} {d : ℕ} (h : p.DegLE d) : p.deg ≤ d :=
  Finset.sup_le h

section closure

variable {U : Finset α}

theorem Poly.VarsIn.mono {p : Poly α} {U V : Finset α} (h : p.VarsIn U) (hUV : U ⊆ V) : p.VarsIn V :=
  fun m hm => (h m hm).trans hUV

theorem Poly.varsIn_zero : (0 : Poly α).VarsIn U := by simp [Poly.VarsIn]

theorem Poly.varsIn_X {m : Mono α} (h : m.s ⊆ U) : (X m).VarsIn U := by
  intro n hn; rw [support_X, Finset.mem_singleton] at hn; subst hn; exact h

theorem Poly.varsIn_one : (1 : Poly α).VarsIn U := by
  rw [← X_one]; exact Poly.varsIn_X (by simp)

theorem Poly.VarsIn.add {p q : Poly α} (hp : p.VarsIn U) (hq : q.VarsIn U) : (p + q).VarsIn U := by
  intro m hm
  rw [MonoidAlgebra.coeff_add] at hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

theorem Poly.VarsIn.smul {p : Poly α} (hp : p.VarsIn U) (c : ZMod 2) : (c • p).VarsIn U := by
  intro m hm
  rw [MonoidAlgebra.coeff_smul] at hm
  exact hp m (Finsupp.support_smul hm)

theorem Poly.VarsIn.mul {p q : Poly α} (hp : p.VarsIn U) (hq : q.VarsIn U) : (p * q).VarsIn U := by
  intro m hm
  have := MonoidAlgebra.support_coeff_mul_subset p q hm
  rw [Finset.mem_mul] at this
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  simp only [Mono.mul_s]
  exact Finset.union_subset (hp a ha) (hq b hb)

theorem Poly.VarsIn.sum {ι : Type*} (s : Finset ι) (f : ι → Poly α) (h : ∀ i ∈ s, (f i).VarsIn U) :
    (∑ i ∈ s, f i).VarsIn U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.varsIn_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Poly.VarsIn.listSum (l : List (Poly α)) (h : ∀ p ∈ l, p.VarsIn U) : l.sum.VarsIn U := by
  induction l with
  | nil => simpa using Poly.varsIn_zero
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem Poly.VarsIn.listProd (l : List (Poly α)) (h : ∀ p ∈ l, p.VarsIn U) : l.prod.VarsIn U := by
  induction l with
  | nil => simpa using Poly.varsIn_one
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (List.mem_cons_self ..)).mul (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem Poly.degLE_zero {d : ℕ} : (0 : Poly α).DegLE d := by simp [Poly.DegLE]

theorem Poly.degLE_X {m : Mono α} {d : ℕ} (h : m.deg ≤ d) : (X m).DegLE d := by
  intro n hn; rw [support_X, Finset.mem_singleton] at hn; subst hn; exact h

theorem Poly.degLE_one {d : ℕ} : (1 : Poly α).DegLE d := by
  rw [← X_one]; exact Poly.degLE_X (by simp [Mono.deg])

theorem Poly.DegLE.mono {p : Poly α} {d e : ℕ} (h : p.DegLE d) (hde : d ≤ e) : p.DegLE e :=
  fun m hm => (h m hm).trans hde

theorem Poly.DegLE.add {p q : Poly α} {d : ℕ} (hp : p.DegLE d) (hq : q.DegLE d) : (p + q).DegLE d := by
  intro m hm
  rw [MonoidAlgebra.coeff_add] at hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

theorem Poly.DegLE.smul {p : Poly α} {d : ℕ} (hp : p.DegLE d) (c : ZMod 2) : (c • p).DegLE d := by
  intro m hm
  rw [MonoidAlgebra.coeff_smul] at hm
  exact hp m (Finsupp.support_smul hm)

theorem Poly.DegLE.mul {p q : Poly α} {d e : ℕ} (hp : p.DegLE d) (hq : q.DegLE e) : (p * q).DegLE (d + e) := by
  intro m hm
  have := MonoidAlgebra.support_coeff_mul_subset p q hm
  rw [Finset.mem_mul] at this
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  exact (Mono.deg_mul_le a b).trans (Nat.add_le_add (hp a ha) (hq b hb))

theorem Poly.DegLE.sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Poly α) (h : ∀ i ∈ s, (f i).DegLE d) :
    (∑ i ∈ s, f i).DegLE d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.degLE_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A polynomial using only variables of `U` lies in the span of the monomials over `U`. -/
theorem Poly.mem_span_X_of_varsIn {p : Poly α} (hp : p.VarsIn U) :
    p ∈ Submodule.span (ZMod 2) {q : Poly α | ∃ m : Mono α, m.s ⊆ U ∧ q = X m} := by
  rw [eq_sum_X p]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hp m hm, rfl⟩)

/-- Linear maps agreeing on monomials over `U` agree on polynomials over `U`. -/
theorem Poly.linearMap_ext_varsIn {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {f g : Poly α →ₗ[ZMod 2] M} (h : ∀ m : Mono α, m.s ⊆ U → f (X m) = g (X m))
    {p : Poly α} (hp : p.VarsIn U) : f p = g p := by
  refine LinearMap.eqOn_span ?_ (Poly.mem_span_X_of_varsIn hp)
  rintro q ⟨m, hm, rfl⟩
  exact h m hm

end closure

/-! ## Generators, admitted rows and their spans -/

/-- A generator of a system: a reduced polynomial together with its charge (the ordinary degree charged before
reduction). -/
structure Gen (α : Type*) [DecidableEq α] where
  poly : Poly α
  charge : ℕ

/-- The admitted rows at budget `D` of the generator list `G`, with multipliers from the variable set `U`. -/
def Rows (D : ℕ) (G : List (Gen α)) (U : Finset α) : Set (Poly α) :=
  {p | ∃ f ∈ G, ∃ m : Mono α, m.s ⊆ U ∧ m.deg + f.charge ≤ D ∧ p = X m * f.poly}

/-- The span of the admitted rows. -/
def W (D : ℕ) (G : List (Gen α)) (U : Finset α) : Submodule (ZMod 2) (Poly α) :=
  Submodule.span (ZMod 2) (Rows D G U)

theorem row_mem_W {D : ℕ} {G : List (Gen α)} {U : Finset α} {f : Gen α} (hf : f ∈ G) {m : Mono α}
    (hm : m.s ⊆ U) (hd : m.deg + f.charge ≤ D) : X m * f.poly ∈ W D G U :=
  Submodule.subset_span ⟨f, hf, m, hm, hd, rfl⟩

theorem W_mono_D {D D' : ℕ} (h : D ≤ D') (G : List (Gen α)) (U : Finset α) : W D G U ≤ W D' G U := by
  refine Submodule.span_mono ?_
  rintro p ⟨f, hf, m, hm, hd, rfl⟩
  exact ⟨f, hf, m, hm, hd.trans h, rfl⟩

theorem W_mono_U (D : ℕ) (G : List (Gen α)) {U U' : Finset α} (h : U ⊆ U') : W D G U ≤ W D G U' := by
  refine Submodule.span_mono ?_
  rintro p ⟨f, hf, m, hm, hd, rfl⟩
  exact ⟨f, hf, m, hm.trans h, hd, rfl⟩

theorem W_mono_G (D : ℕ) {G G' : List (Gen α)} (h : ∀ f ∈ G, f ∈ G') (U : Finset α) : W D G U ≤ W D G' U := by
  refine Submodule.span_mono ?_
  rintro p ⟨f, hf, m, hm, hd, rfl⟩
  exact ⟨f, h f hf, m, hm, hd, rfl⟩

/-- A generator whose reduced polynomial is `0` (a Boolean axiom `x^2 - x` or a selector field equation
`r^2 - r`) contributes nothing to the span. -/
theorem W_cons_zero (D : ℕ) (c : ℕ) (G : List (Gen α)) (U : Finset α) :
    W D (⟨0, c⟩ :: G) U = W D G U := by
  apply le_antisymm
  · rw [W, Submodule.span_le]
    rintro p ⟨f, hf, m, hm, hd, rfl⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · simp
    · exact row_mem_W hf hm hd
  · exact W_mono_G D (fun f hf => List.mem_cons_of_mem _ hf) U

/-- **Lemma 1(b) of union-theory-001 (row calculus), row form.** Multiplying an admitted row at budget
`D - k` by a polynomial of degree `≤ k` over `U` gives an element of the span at budget `D`. -/
theorem mul_row_mem_W {D k : ℕ} {G : List (Gen α)} {U : Finset α} {a : Poly α} (ha : a.DegLE k)
    (haU : a.VarsIn U) {f : Gen α} (hf : f ∈ G) {m : Mono α} (hm : m.s ⊆ U)
    (hd : m.deg + k + f.charge ≤ D) : a * (X m * f.poly) ∈ W D G U := by
  rw [eq_sum_X a, Finset.sum_mul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [smul_mul_assoc, ← mul_assoc, X_mul_X]
  refine Submodule.smul_mem _ _ (row_mem_W hf ?_ ?_)
  · simp only [Mono.mul_s]
    exact Finset.union_subset (haU μ hμ) hm
  · calc (μ * m).deg + f.charge ≤ μ.deg + m.deg + f.charge := by
          exact Nat.add_le_add_right (Mono.deg_mul_le μ m) _
      _ ≤ k + m.deg + f.charge := Nat.add_le_add_right (Nat.add_le_add_right (ha μ hμ) _) _
      _ = m.deg + k + f.charge := by ring
      _ ≤ D := hd

/-- **Lemma 1(b) of union-theory-001, span form.** `a · W_D ⊆ W_{D+k}` for `deg a ≤ k`, `a` over `U`. -/
theorem mul_mem_W {D k : ℕ} {G : List (Gen α)} {U : Finset α} {a : Poly α} (ha : a.DegLE k)
    (haU : a.VarsIn U) {p : Poly α} (hp : p ∈ W D G U) : a * p ∈ W (D + k) G U := by
  have : W D G U ≤ (W (D + k) G U).comap (LinearMap.mulLeft (ZMod 2) a) := by
    rw [W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    show a * (X m * f.poly) ∈ W (D + k) G U
    exact mul_row_mem_W ha haU hf hm (by omega)
  exact this hp

/-! ## Packages -/

/-- A block of a complete leveled ENS package: arguments `g_1..g_m`, and for each accuracy index `u < h` the
list of its selectors `r_{u,1}..r_{u,m}` (`sel.length = h`; each entry has length `m`). -/
structure Block (α : Type*) [DecidableEq α] where
  args : List (Poly α)
  sel : List (List α)

namespace Block

variable (B : Block α)

/-- The accuracy `h`. -/
def h : ℕ := B.sel.length

/-- `q`, the largest argument degree. -/
def argDeg : ℕ := (B.args.map Poly.deg).foldr max 0

/-- `Σ_j r_{u,j} g_j` for the accuracy index `u`. -/
def selSum (u : ℕ) : Poly α := (((B.sel.getD u []).zip B.args).map fun rg => Xv rg.1 * rg.2).sum

/-- `Π_{u<h} (1 + Σ_j r_{u,j} g_j)`. -/
def factor : Poly α := ((List.range B.h).map fun u => 1 + B.selSum u).prod

/-- The companions `E_i = g_i · factor`, each with charge `deg g_i + h (q + 1)`. -/
def companions : List (Gen α) := B.args.map fun g => ⟨g * B.factor, g.deg + B.h * (B.argDeg + 1)⟩

/-- The selectors of the block. -/
def selectors : Finset α := B.sel.flatten.toFinset

theorem mem_getD_sel_subset (u : ℕ) : ∀ v ∈ B.sel.getD u [], v ∈ B.sel.flatten := by
  intro v hv
  rw [List.getD_eq_getElem?_getD] at hv
  cases hl : B.sel[u]? with
  | none => simp [hl] at hv
  | some l =>
    rw [hl] at hv
    exact List.mem_flatten.2 ⟨l, List.mem_of_getElem? hl, by simpa using hv⟩

end Block

/-- A complete leveled ENS package: a list of blocks. -/
structure Package (α : Type*) [DecidableEq α] where
  blocks : List (Block α)

namespace Package

variable (E : Package α)

/-- All companions of all blocks. -/
def gens : List (Gen α) := E.blocks.flatMap Block.companions

/-- All selectors of the package. -/
def sel : Finset α := (E.blocks.flatMap fun B => B.sel.flatten).toFinset

/-- The union of two packages: all blocks of both. -/
def union (E₁ E₂ : Package α) : Package α := ⟨E₁.blocks ++ E₂.blocks⟩

/-- The empty package (no blocks). -/
def empty : Package α := ⟨[]⟩

@[simp] theorem gens_union (E₁ E₂ : Package α) : (E₁.union E₂).gens = E₁.gens ++ E₂.gens := by
  simp [gens, union, List.flatMap_append]

@[simp] theorem sel_union (E₁ E₂ : Package α) : (E₁.union E₂).sel = E₁.sel ∪ E₂.sel := by
  simp [sel, union, List.flatMap_append, List.toFinset_append]

@[simp] theorem gens_empty : (empty : Package α).gens = [] := rfl
@[simp] theorem sel_empty : (empty : Package α).sel = ∅ := rfl

/-- Every generator of `E` uses only old variables and selectors of `E` (fresh selectors, arguments in the
variables of the package). -/
def GensIn (old : Finset α) : Prop := ∀ g ∈ E.gens, g.poly.VarsIn (old ∪ E.sel)

/-- Arguments use only old variables and selectors of the package (true for every leveled package). -/
def ArgsIn (old : Finset α) : Prop := ∀ B ∈ E.blocks, ∀ g ∈ B.args, g.VarsIn (old ∪ E.sel)

theorem selectors_subset_sel {B : Block α} (hB : B ∈ E.blocks) : B.selectors ⊆ E.sel := by
  intro v hv
  simp only [Block.selectors, List.mem_toFinset] at hv
  simp only [sel, List.mem_toFinset, List.mem_flatMap]
  exact ⟨B, hB, hv⟩

theorem gensIn_of_argsIn {old : Finset α} (h : E.ArgsIn old) : E.GensIn old := by
  intro g hg
  simp only [gens, List.mem_flatMap] at hg
  obtain ⟨B, hB, hgB⟩ := hg
  simp only [Block.companions, List.mem_map] at hgB
  obtain ⟨a, ha, rfl⟩ := hgB
  have hargs : ∀ g ∈ B.args, g.VarsIn (old ∪ E.sel) := h B hB
  refine (hargs a ha).mul ?_
  refine Poly.VarsIn.listProd _ ?_
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨u, _, rfl⟩ := hp
  refine Poly.varsIn_one.add ?_
  refine Poly.VarsIn.listSum _ ?_
  intro q hq
  rw [List.mem_map] at hq
  obtain ⟨⟨r, g⟩, hrg, rfl⟩ := hq
  have hr : r ∈ B.sel.getD u [] := (List.of_mem_zip hrg).1
  have hg : g ∈ B.args := (List.of_mem_zip hrg).2
  refine (Poly.varsIn_X ?_).mul (hargs g hg)
  intro v hv
  rw [Finset.mem_singleton] at hv
  rw [hv]
  exact Finset.mem_union_right _
    (selectors_subset_sel E hB (List.mem_toFinset.2 (B.mem_getD_sel_subset u r hr)))

end Package

/-! ## The spaces `W_D(F,E)`, `R_D(F)`, `C_D(F,E)` -/

variable (old : Finset α)

/-- `W_D(F, E)`: the span of all admitted rows of the extended system (base rows with multipliers in the
original variables and the selectors of `E`, companion rows). -/
def Wext (D : ℕ) (F : List (Gen α)) (E : Package α) : Submodule (ZMod 2) (Poly α) :=
  W D (F ++ E.gens) (old ∪ E.sel)

/-- `R_D(F)`: the span of the admitted base rows. -/
def R (D : ℕ) (F : List (Gen α)) : Submodule (ZMod 2) (Poly α) := W D F old

/-- `A`: the polynomials in the original variables only, as a submodule. -/
def A : Submodule (ZMod 2) (Poly α) where
  carrier := {p | p.VarsIn old}
  add_mem' := fun hp hq => hp.add hq
  zero_mem' := Poly.varsIn_zero
  smul_mem' := fun c _ hp => hp.smul c

theorem mem_A {p : Poly α} : p ∈ A old ↔ p.VarsIn old := Iff.rfl

/-- `C_D(F, E) = W_D(F, E) ∩ A`: the consequence space in the original variables. -/
def C (D : ℕ) (F : List (Gen α)) (E : Package α) : Submodule (ZMod 2) (Poly α) :=
  Wext old D F E ⊓ A old

/-- An extended Nullstellensatz refutation of degree `D` with the package `E` exists. -/
def HasExtRefutation (D : ℕ) (F : List (Gen α)) (E : Package α) : Prop := (1 : Poly α) ∈ C old D F E

theorem one_mem_C_iff (D : ℕ) (F : List (Gen α)) (E : Package α) :
    (1 : Poly α) ∈ C old D F E ↔ (1 : Poly α) ∈ Wext old D F E := by
  simp only [C, Submodule.mem_inf, mem_A, and_iff_left_iff_imp]
  intro _
  exact Poly.varsIn_one

theorem R_eq_Wext_empty (D : ℕ) (F : List (Gen α)) : R old D F = Wext old D F Package.empty := by
  simp [R, Wext]

/-- `R_D(F) ⊆ C_D(F, E)` when `F` is a base (its generators use old variables only). -/
theorem R_le_C (D : ℕ) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old) (E : Package α) :
    R old D F ≤ C old D F E := by
  refine le_inf ?_ ?_
  · exact (W_mono_G D (fun f hf => List.mem_append_left _ hf) old).trans (W_mono_U D _ Finset.subset_union_left)
  · rw [R, W, Submodule.span_le]
    rintro p ⟨f, hf, m, hm, _, rfl⟩
    exact (Poly.varsIn_X hm).mul (hF f hf)

/-! ## Designs and pseudo-completions -/

/-- A base design at budget `D`: `ℓ₀ 1 = 1` and `ℓ₀` kills `R_D(F)`. -/
def IsBaseDesign (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (F : List (Gen α)) : Prop :=
  ℓ₀ 1 = 1 ∧ ∀ p ∈ R old D F, ℓ₀ p = 0

/-- A design of `(F, E)` at budget `D`: `ℓ 1 = 1` and `ℓ` kills `W_D(F, E)`. -/
def IsDesign (ℓ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (F : List (Gen α)) (E : Package α) : Prop :=
  ℓ 1 = 1 ∧ ∀ p ∈ Wext old D F E, ℓ p = 0

/-- A design of `(F, E)` shows `1 ∉ C_D(F, E)`: no extended refutation of degree `D`. -/
theorem not_hasExtRefutation_of_isDesign {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    {E : Package α} (h : IsDesign old ℓ D F E) : ¬ HasExtRefutation old D F E := by
  intro h1
  rw [HasExtRefutation, one_mem_C_iff] at h1
  have := h.2 1 h1
  rw [h.1] at this
  exact one_ne_zero this

/-- The linear map `Ψ_φ : X (m₀ ⊔ s) ↦ φ_s · X m₀`, where `m₀ = m ∩ old` and `s = m \ old`. -/
def Psi (φ : Finset α → Poly α) : Poly α →ₗ[ZMod 2] Poly α :=
  (Finsupp.linearCombination (ZMod 2) fun m : Mono α => φ (m.s \ old) * X ⟨m.s ∩ old⟩).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

theorem Psi_X (φ : Finset α → Poly α) (m : Mono α) :
    Psi old φ (X m) = φ (m.s \ old) * X ⟨m.s ∩ old⟩ := by
  simp [Psi, coeff_X, Finsupp.linearCombination_single]

/-- `ℓ_φ = ℓ₀ ∘ Ψ_φ` : the functional `ℓ_φ(m₀ s) = ℓ₀(φ_s m₀)`. -/
def ellPhi (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (φ : Finset α → Poly α) : Poly α →ₗ[ZMod 2] ZMod 2 :=
  ℓ₀.comp (Psi old φ)

theorem ellPhi_apply (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (φ : Finset α → Poly α) (p : Poly α) :
    ellPhi old ℓ₀ φ p = ℓ₀ (Psi old φ p) := rfl

/-- `E` is `ℓ₀`-pseudo-completable at budget `D` with the polynomials `φ`
(union-theory-001, Section 5; induction-candidate-001 THEOREM.md, Section 1). -/
structure IsPseudoCompletion (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (F : List (Gen α)) (E : Package α)
    (φ : Finset α → Poly α) : Prop where
  one : φ ∅ = 1
  vars : ∀ s, (φ s).VarsIn old
  deg : ∀ s, (φ s).DegLE s.card
  kills : ∀ p ∈ Wext old D F E, ℓ₀ (Psi old φ p) = 0

/-- The per-step condition: `E` passes the step for `ℓ₀` (some pseudo-completion exists). -/
def Passes (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (F : List (Gen α)) (E : Package α) : Prop :=
  ∃ φ, IsPseudoCompletion old ℓ₀ D F E φ

theorem Psi_one (φ : Finset α → Poly α) (h1 : φ ∅ = 1) : Psi old φ 1 = 1 := by
  rw [← X_one, Psi_X]
  simp only [Mono.one_s, Finset.empty_sdiff, Finset.empty_inter, h1, one_mul]
  rfl

/-- A pseudo-completion with `ℓ₀ 1 = 1` is a design of `(F, E)`. -/
theorem IsPseudoCompletion.isDesign {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    {E : Package α} {φ : Finset α → Poly α} (h : IsPseudoCompletion old ℓ₀ D F E φ) (h1 : ℓ₀ 1 = 1) :
    IsDesign old (ellPhi old ℓ₀ φ) D F E := by
  refine ⟨?_, fun p hp => h.kills p hp⟩
  simp [ellPhi, Psi_one old φ h.one, h1]

/-- The restriction of `ℓ_φ` to `A` is `ℓ₀`. -/
theorem ellPhi_eq_on_A {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {φ : Finset α → Poly α} (h1 : φ ∅ = 1) {p : Poly α}
    (hp : p.VarsIn old) : ellPhi old ℓ₀ φ p = ℓ₀ p := by
  refine Poly.linearMap_ext_varsIn (f := ellPhi old ℓ₀ φ) (g := ℓ₀) ?_ hp
  intro m hm
  rw [ellPhi_apply, Psi_X]
  have h2 : m.s \ old = ∅ := Finset.sdiff_eq_empty_iff_subset.2 hm
  have h3 : m.s ∩ old = m.s := Finset.inter_eq_left.2 hm
  rw [h2, h3, h1, one_mul]

/-- A pseudo-completion forces `ℓ₀` to kill `C_D(F, E)`. -/
theorem IsPseudoCompletion.kills_C {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    {E : Package α} {φ : Finset α → Poly α} (h : IsPseudoCompletion old ℓ₀ D F E φ) {p : Poly α}
    (hp : p ∈ C old D F E) : ℓ₀ p = 0 := by
  rw [← ellPhi_eq_on_A old h.one (mem_A old |>.1 hp.2)]
  exact h.kills p hp.1

/-! ## `Ψ_φ` is `A`-linear -/

/-- `Ψ_φ (X μ · q) = X μ · Ψ_φ q` for an old monomial `μ`. -/
theorem Psi_X_old_mul (φ : Finset α → Poly α) {μs : Finset α} (hμ : μs ⊆ old) (q : Poly α) :
    Psi old φ (X ⟨μs⟩ * q) = X ⟨μs⟩ * Psi old φ q := by
  have : (Psi old φ).comp (LinearMap.mulLeft (ZMod 2) (X ⟨μs⟩)) =
      (LinearMap.mulLeft (ZMod 2) (X ⟨μs⟩)).comp (Psi old φ) := by
    apply Poly.linearMap_ext
    intro m
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, X_mul_X, Psi_X, Mono.mul_s]
    have h1 : (μs ∪ m.s) \ old = m.s \ old := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hμ, Finset.empty_union]
    have h2 : (μs ∪ m.s) ∩ old = μs ∪ m.s ∩ old := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hμ]
    rw [h1, h2, ← Mono.mk_mul_mk, ← X_mul_X]
    ring
  exact congrArg (fun L => L q) this

/-- `Ψ_φ (a · p) = a · Ψ_φ p` for `a ∈ A` (linearity in the old monomials). -/
theorem Psi_old_mul (φ : Finset α → Poly α) {a : Poly α} (ha : a.VarsIn old) (p : Poly α) :
    Psi old φ (a * p) = a * Psi old φ p := by
  rw [eq_sum_X a, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [smul_mul_assoc, map_smul, ← Mono.eta μ, Psi_X_old_mul old φ (ha μ hμ), smul_mul_assoc]

end ENS

end
