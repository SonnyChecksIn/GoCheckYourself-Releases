import TheoremI.TheoremID

/-!
# The planted false variants of Lemma I.2_D, each proved false

24 October 2026.

Each `FV_*` below is a variant of a statement proved in `TheoremID.lean` with one hypothesis dropped or one bound
tightened; each `not_FV_*` proves it false by an explicit counterexample over the variables `ℕ` with old
variables `{0}`.  (`FalseD.lean`, not imported anywhere, tries to prove them and must fail.)

* `FV_bound`     : the selector bound `D - 3` instead of `D - 2` (counterexample at `D = 3`: the block
  `x₀ (1 + r₁ x₀)` and its row `x₀ + r₁ x₀`; this also shows `D - 2` is attained).
* `FV_truncate`  : truncation at `D - 3` keeps a pseudo-completion (counterexample at `D = 3`, empty base,
  `ℓ₀` = sum of coefficients, `φ ≡ 1`).
* `FV_constArg`  : Lemma I.2_D with "every argument has degree exactly 1" weakened to "degree ≤ 1"
  (REVIEW.md Fix 1; counterexample at `D = 2`: arguments `1, x₀`, the companion of `1` has charge `2` and the
  selector part `r₁` of size `1 > D - 2`).
* `FV_levelTwo`  : Lemma I.2_D with level one dropped (an argument uses a selector of an earlier block,
  REVIEW.md Fix 2; counterexample at `D = 3`: selector part `r₁ r₂` of size `2 > D - 2`).
-/

open Finset

noncomputable section

namespace ENS.Counter

open ENS

/-! ## The false statements -/

/-- False variant 1: the bound `D - 3`. -/
def FV_bound : Prop :=
  ∀ (α : Type) [DecidableEq α] (old : Finset α) (E : Package α) (D : ℕ),
    Package.AffineL1 old E → Disjoint old E.sel → RowSelBound old D E (D - 3)

/-- False variant 2: truncation at `D - 3`. -/
def FV_truncate : Prop :=
  ∀ (α : Type) [DecidableEq α] (old : Finset α) (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (F : List (Gen α))
    (E : Package α) (φ : Finset α → Poly α),
    IsBaseDesign old ℓ₀ D F → (∀ f ∈ F, f.poly.VarsIn old) → Package.AffineL1 old E → Disjoint old E.sel →
    IsPseudoCompletion old ℓ₀ D F E φ →
    IsPseudoCompletion old ℓ₀ D F E (fun s => if s.card ≤ D - 3 then φ s else 0)

/-- False variant 3: arguments of degree `≤ 1` (constants allowed) instead of exactly `1`. -/
def FV_constArg : Prop :=
  ∀ (α : Type) [DecidableEq α] (old : Finset α) (E : Package α) (D : ℕ),
    (∀ B ∈ E.blocks, B.h = 1 ∧ ∀ a ∈ B.args, a.VarsIn old ∧ a.deg ≤ 1) → Disjoint old E.sel →
    RowSelBound old D E (D - 2)

/-- False variant 4: arguments over the old variables and the package's selectors (level one dropped). -/
def FV_levelTwo : Prop :=
  ∀ (α : Type) [DecidableEq α] (old : Finset α) (E : Package α) (D : ℕ),
    (∀ B ∈ E.blocks, B.h = 1 ∧ ∀ a ∈ B.args, a.VarsIn (old ∪ E.sel) ∧ a.deg = 1) → Disjoint old E.sel →
    RowSelBound old D E (D - 2)

/-! ## Small computations -/

abbrev old0 : Finset ℕ := {0}

theorem deg_Xv (v : ℕ) : (Xv v : Poly ℕ).deg = 1 := by
  simp [Poly.deg, Xv, support_X, Mono.deg]

theorem deg_one : (1 : Poly ℕ).deg = 0 := by
  rw [← X_one]; simp [Poly.deg, support_X, Mono.deg]

theorem coeff_X_apply (a b : Mono ℕ) [Decidable (a = b)] : (X a).coeff b = if a = b then 1 else 0 := by
  rw [coeff_X, Finsupp.single_apply]

theorem varsIn_Xv {v : ℕ} {U : Finset ℕ} (h : v ∈ U) : (Xv v : Poly ℕ).VarsIn U :=
  Poly.varsIn_X (by simpa using h)

/-! ## Counterexample 1: the bound `D - 3`, and sharpness of `D - 2` -/

/-- The block `x₀ (1 + r₁ x₀)`: argument `x₀`, accuracy one, selector `1`. -/
def B1 : Block ℕ := ⟨[Xv 0], [[1]]⟩
def E1 : Package ℕ := ⟨[B1]⟩

theorem E1_gens : E1.gens = [⟨Xv 0 * (1 + Xv 1 * Xv 0), 3⟩] := by
  simp [E1, B1, Package.gens, Block.companions, Block.factor, Block.h, Block.selSum, Block.argDeg, deg_Xv]

theorem E1_sel : E1.sel = {1} := by simp [E1, B1, Package.sel]

theorem E1_affine : Package.AffineL1 old0 E1 := by
  intro B hB
  simp only [E1, List.mem_singleton] at hB
  subst hB
  refine ⟨rfl, ?_⟩
  intro a ha
  simp only [B1, List.mem_singleton] at ha
  subst ha
  exact ⟨varsIn_Xv (by simp), deg_Xv 0⟩

theorem E1_disj : Disjoint old0 E1.sel := by rw [E1_sel]; decide

/-- The row `X 1 · (x₀ + r₁ x₀)` as a sum of two monomials. -/
theorem E1_row : X (1 : Mono ℕ) * (Xv 0 * (1 + Xv 1 * Xv 0)) = X ⟨{0}⟩ + X ⟨{0} ∪ ({1} ∪ {0})⟩ := by
  simp only [X_one, one_mul, mul_add, mul_one, Xv, X_mul_X, Mono.mk_mul_mk]

theorem E1_mem : (⟨{0} ∪ ({1} ∪ {0})⟩ : Mono ℕ) ∈ (X (1 : Mono ℕ) * (Xv 0 * (1 + Xv 1 * Xv 0))).coeff.support := by
  rw [E1_row, Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_apply, coeff_X_apply]
  decide

/-- **The bound `D - 2` is attained at `D = 3`** (so Lemma I.2_D cannot be improved). -/
theorem E1_sharp : ∃ g ∈ E1.gens, ∃ m : Mono ℕ, m.s ⊆ old0 ∪ E1.sel ∧ m.deg + g.charge ≤ 3 ∧
    ∃ n ∈ (X m * g.poly).coeff.support, (n.s \ old0).card = 3 - 2 := by
  refine ⟨⟨Xv 0 * (1 + Xv 1 * Xv 0), 3⟩, by rw [E1_gens]; exact List.mem_singleton_self _, 1, by simp,
    by simp [Mono.deg], ⟨{0} ∪ ({1} ∪ {0})⟩, E1_mem, ?_⟩
  decide

theorem not_FV_bound : ¬ FV_bound := by
  intro h
  obtain ⟨g, hg, m, hm, hd, n, hn, hcard⟩ := E1_sharp
  have := h ℕ old0 E1 3 E1_affine E1_disj g hg m hm hd n hn
  omega

/-! ## Counterexample 2: truncation at `D - 3` -/

/-- `ℓ₀` = the sum of the coefficients (evaluation at the all-ones point). -/
def ell1 : Poly ℕ →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.linearCombination (ZMod 2) fun _ : Mono ℕ => (1 : ZMod 2)).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

theorem ell1_X (m : Mono ℕ) : ell1 (X m) = 1 := by
  simp [ell1, coeff_X, Finsupp.linearCombination_single]

theorem R_nil (D : ℕ) : R old0 D ([] : List (Gen ℕ)) = ⊥ := by
  rw [R, W, Submodule.span_eq_bot]
  rintro p ⟨f, hf, _⟩
  simp at hf

theorem ell1_base : IsBaseDesign old0 ell1 3 [] := by
  refine ⟨by rw [← X_one, ell1_X], ?_⟩
  intro p hp
  rw [R_nil, Submodule.mem_bot] at hp
  rw [hp, map_zero]

theorem F_nil_old : ∀ f ∈ ([] : List (Gen ℕ)), f.poly.VarsIn old0 := by simp

theorem mono_eq_one_of_deg {m : Mono ℕ} (h : m.deg + 3 ≤ 3) : m = 1 := by
  have h0 : m.s.card = 0 := by simp only [Mono.deg] at h; omega
  exact Mono.ext (Finset.card_eq_zero.1 h0)

/-- `φ ≡ 1` is a pseudo-completion of `E1` for `ℓ₀ = ell1` at budget `3`. -/
theorem E1_pc : IsPseudoCompletion old0 ell1 3 [] E1 (fun _ => 1) := by
  refine isPseudoCompletion_of_companions old0 ell1_base F_nil_old rfl (fun _ => Poly.varsIn_one)
    (fun _ => Poly.degLE_one) ?_
  intro g hg m _ hd
  rw [E1_gens, List.mem_singleton] at hg
  subst hg
  rw [mono_eq_one_of_deg hd, E1_row, map_add, Psi_X, Psi_X, map_add, one_mul, one_mul, ell1_X, ell1_X]
  decide

theorem E1_trunc_fails :
    ¬ IsPseudoCompletion old0 ell1 3 [] E1 (fun s => if s.card ≤ 3 - 3 then (fun _ => (1 : Poly ℕ)) s else 0) := by
  intro h
  have hg : (⟨Xv 0 * (1 + Xv 1 * Xv 0), 3⟩ : Gen ℕ) ∈ E1.gens := by rw [E1_gens]; exact List.mem_singleton_self _
  have := h.companion_row old0 hg (m := 1) (by simp) (by simp [Mono.deg])
  have hA : (({0} : Finset ℕ) \ old0).card = 0 := by decide
  have hN : ((({0} ∪ ({1} ∪ {0})) : Finset ℕ) \ old0).card = 1 := by decide
  rw [E1_row, map_add, Psi_X, Psi_X, hA, hN] at this
  simp only [le_refl, ite_true, Nat.sub_self, one_ne_zero, ite_false, Nat.le_zero, one_mul, zero_mul, add_zero,
    ell1_X] at this

theorem not_FV_truncate : ¬ FV_truncate := fun h =>
  E1_trunc_fails (h ℕ old0 ell1 3 [] E1 (fun _ => 1) ell1_base F_nil_old E1_affine E1_disj E1_pc)

/-! ## Counterexample 3: a constant argument -/

/-- Arguments `1, x₀`, accuracy one, selectors `1, 2`: the companion of `1` is `1 + r₁ + r₂ x₀`, charge `2`. -/
def B3 : Block ℕ := ⟨[1, Xv 0], [[1, 2]]⟩
def E3 : Package ℕ := ⟨[B3]⟩

theorem E3_gen_mem : (⟨1 * (1 + (Xv 1 * 1 + Xv 2 * Xv 0)), 2⟩ : Gen ℕ) ∈ E3.gens := by
  simp [E3, B3, Package.gens, Block.companions, Block.factor, Block.h, Block.selSum, Block.argDeg, deg_Xv,
    deg_one]

theorem E3_sel : E3.sel = {1, 2} := by simp [E3, B3, Package.sel]

theorem E3_shape : ∀ B ∈ E3.blocks, B.h = 1 ∧ ∀ a ∈ B.args, a.VarsIn old0 ∧ a.deg ≤ 1 := by
  intro B hB
  simp only [E3, List.mem_singleton] at hB
  subst hB
  refine ⟨rfl, ?_⟩
  intro a ha
  simp only [B3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨Poly.varsIn_one, by rw [deg_one]; omega⟩
  · exact ⟨varsIn_Xv (by simp), by rw [deg_Xv]⟩

theorem E3_disj : Disjoint old0 E3.sel := by rw [E3_sel]; decide

theorem E3_row : X (1 : Mono ℕ) * (1 * (1 + (Xv 1 * 1 + Xv 2 * Xv 0))) =
    X ⟨∅⟩ + (X ⟨{1}⟩ + X ⟨{2} ∪ {0}⟩) := by
  simp only [X_one, one_mul, mul_one, Xv, X_mul_X, Mono.mk_mul_mk]
  rfl

theorem not_FV_constArg : ¬ FV_constArg := by
  intro h
  have hmem : (⟨{1}⟩ : Mono ℕ) ∈ (X (1 : Mono ℕ) * (1 * (1 + (Xv 1 * 1 + Xv 2 * Xv 0)))).coeff.support := by
    rw [E3_row, Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, coeff_X_apply, coeff_X_apply, coeff_X_apply]
    decide
  have := h ℕ old0 E3 2 E3_shape E3_disj _ E3_gen_mem 1 (by simp) (by simp [Mono.deg]) _ hmem
  revert this
  decide

/-! ## Counterexample 4: level one dropped -/

/-- Two blocks: `x₀ (1 + r₁ x₀)` and `r₁ (1 + r₂ r₁)` (the second argument is the selector `r₁` of the earlier one). -/
def B4 : Block ℕ := ⟨[Xv 1], [[2]]⟩
def E4 : Package ℕ := ⟨[B1, B4]⟩

theorem E4_gen_mem : (⟨Xv 1 * (1 + Xv 2 * Xv 1), 3⟩ : Gen ℕ) ∈ E4.gens := by
  simp [E4, B1, B4, Package.gens, Block.companions, Block.factor, Block.h, Block.selSum, Block.argDeg, deg_Xv]

theorem E4_sel : E4.sel = {1, 2} := by simp [E4, B1, B4, Package.sel]

theorem E4_shape : ∀ B ∈ E4.blocks, B.h = 1 ∧ ∀ a ∈ B.args, a.VarsIn (old0 ∪ E4.sel) ∧ a.deg = 1 := by
  intro B hB
  simp only [E4, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hB
  rw [E4_sel]
  rcases hB with rfl | rfl
  · refine ⟨rfl, ?_⟩
    intro a ha
    simp only [B1, List.mem_singleton] at ha
    subst ha
    exact ⟨varsIn_Xv (by simp), deg_Xv 0⟩
  · refine ⟨rfl, ?_⟩
    intro a ha
    simp only [B4, List.mem_singleton] at ha
    subst ha
    exact ⟨varsIn_Xv (by simp), deg_Xv 1⟩

theorem E4_disj : Disjoint old0 E4.sel := by rw [E4_sel]; decide

theorem E4_row : X (1 : Mono ℕ) * (Xv 1 * (1 + Xv 2 * Xv 1)) = X ⟨{1}⟩ + X ⟨{1} ∪ ({2} ∪ {1})⟩ := by
  simp only [X_one, one_mul, mul_add, mul_one, Xv, X_mul_X, Mono.mk_mul_mk]

theorem not_FV_levelTwo : ¬ FV_levelTwo := by
  intro h
  have hmem : (⟨{1} ∪ ({2} ∪ {1})⟩ : Mono ℕ) ∈ (X (1 : Mono ℕ) * (Xv 1 * (1 + Xv 2 * Xv 1))).coeff.support := by
    rw [E4_row, Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_apply, coeff_X_apply]
    decide
  have := h ℕ old0 E4 3 E4_shape E4_disj _ E4_gen_mem 1 (by simp) (by simp [Mono.deg]) _ hmem
  revert this
  decide

end ENS.Counter

end
