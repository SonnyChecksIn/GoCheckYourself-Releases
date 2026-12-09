import TheoremI.Model

/-!
# Tools for Theorem A: Boolean identities, selector substitutions, selector coefficients

24 October 2026.

Everything lives in the reduced model of `TheoremI/Model.lean` (reused unchanged from lean-theorem-i-002).

* `two_eq_zero`, `add_self`, `mul_self` : characteristic two, and every element of the Boolean ring `A[V]` is
  idempotent (draft, step 7: `v_k^2 = v_k`, `(1 + g_k) g_k = 0`).
* `eq_zero_or_one_of_degLE_zero` : a polynomial of degree `0` is `0` or `1` (draft, step 3: a constant argument).
* `subst S σ` : the algebra map that sends the selectors in `σ ⊆ S` to `1`, the other selectors in `S` to `0`, and
  fixes every other variable (draft, step 3; step 5 "take the constant coefficient").
* `coef S T` : the coefficient of the selector monomial `T` (as a polynomial in the variables outside `S`); the draft's
  "coefficient extraction" of steps 6 and 7.
* `coef_mem_W` : the coefficient at `T` of an admitted base row at budget `D` is an admitted row at budget `D - |T|`
  (draft, step 6: "removing one selector factor from a budget-four row leaves a budget-three old row").
* `coef_single`, `coef_pair` : the coefficients at `{a}` and `{a, b}` are sums of substitutions (inclusion-exclusion
  in characteristic two).
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-! ## Characteristic two and idempotence -/

theorem two_eq_zero : (2 : Poly α) = 0 := by
  have : (2 : Poly α) = (2 : ZMod 2) • (1 : Poly α) := by rw [two_smul]; norm_num
  rw [this, show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem add_self (p : Poly α) : p + p = 0 := by
  rw [← two_smul (ZMod 2) p, show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem sub_eq_add (p q : Poly α) : p - q = p + q := by
  rw [sub_eq_iff_eq_add, add_assoc, add_self, add_zero]

theorem frobenius_add (p q : Poly α) : (p + q) * (p + q) = p * p + q * q := by
  linear_combination (p * q) * (two_eq_zero : (2 : Poly α) = 0)

/-- **Every element of the Boolean ring `A[V]` is idempotent.** -/
theorem mul_self (p : Poly α) : p * p = p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [frobenius_add, hx, hy]
  | single m r =>
    rw [single_eq_smul_X, smul_mul_smul_comm, X_mul_X]
    have hm : m * m = m := Mono.ext (Finset.union_self _)
    have hr : r * r = r := by fin_cases r <;> rfl
    rw [hm, hr]

/-- `(1 + g) g = 0` (draft, step 7). -/
theorem one_add_mul_self (g : Poly α) : (1 + g) * g = 0 := by
  rw [add_mul, one_mul, mul_self, add_self]

/-! ## Polynomials of degree zero -/

theorem eq_smul_one_of_degLE_zero {p : Poly α} (h : p.DegLE 0) : p = p.coeff 1 • (1 : Poly α) := by
  conv_lhs => rw [eq_sum_X p]
  have hsub : p.coeff.support ⊆ {1} := by
    intro m hm
    have h0 : m.s.card = 0 := Nat.le_zero.1 (h m hm)
    rw [Finset.card_eq_zero] at h0
    rw [Finset.mem_singleton]
    exact Mono.ext h0
  rw [Finset.sum_subset hsub (fun m _ hm => by simp [Finsupp.notMem_support_iff.1 hm]),
    Finset.sum_singleton, X_one]

/-- A polynomial of degree `0` is `0` or `1`. -/
theorem eq_zero_or_one_of_degLE_zero {p : Poly α} (h : p.DegLE 0) : p = 0 ∨ p = 1 := by
  rw [eq_smul_one_of_degLE_zero h]
  generalize p.coeff 1 = c
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · left; exact zero_smul _ _
  · right; exact one_smul _ _

/-- A polynomial other than `0` and `1` has degree at least `1`. -/
theorem one_le_deg {p : Poly α} (h0 : p ≠ 0) (h1 : p ≠ 1) : 1 ≤ p.deg := by
  by_contra h
  have : p.DegLE 0 := (Poly.degLE_deg p).mono (by omega)
  rcases eq_zero_or_one_of_degLE_zero this with h' | h'
  · exact h0 h'
  · exact h1 h'

/-! ## Selector substitutions -/

/-- The image of a monomial under `subst S σ`: `X (m \ S)` if every selector of `m` in `S` lies in `σ`, else `0`. -/
def substFun (S σ : Finset α) : Mono α →* Poly α where
  toFun m := if m.s ∩ S ⊆ σ then X ⟨m.s \ S⟩ else 0
  map_one' := by
    simp only [Mono.one_s, Finset.empty_inter, Finset.empty_subset, if_true, Finset.empty_sdiff]
    rfl
  map_mul' m n := by
    simp only [Mono.mul_s, Finset.union_inter_distrib_right, Finset.union_subset_iff]
    by_cases hm : m.s ∩ S ⊆ σ <;> by_cases hn : n.s ∩ S ⊆ σ <;> simp only [hm, hn, and_self, and_false,
      false_and, if_true, if_false, mul_zero, zero_mul]
    rw [X_mul_X, Mono.mk_mul_mk, Finset.union_sdiff_distrib]

/-- The substitution `r ↦ 1` for `r ∈ σ`, `r ↦ 0` for `r ∈ S \ σ`, identity elsewhere (an algebra map, since every
element of the Boolean ring is idempotent this is a well-defined substitution of `A[V]`). -/
def subst (S σ : Finset α) : Poly α →ₐ[ZMod 2] Poly α :=
  MonoidAlgebra.lift (ZMod 2) (Poly α) (Mono α) (substFun S σ)

theorem subst_X (S σ : Finset α) (m : Mono α) :
    subst S σ (X m) = if m.s ∩ S ⊆ σ then X ⟨m.s \ S⟩ else 0 := by
  rw [subst, X, MonoidAlgebra.lift_single, one_smul]
  rfl

theorem subst_Xv_mem {S σ : Finset α} {r : α} (hr : r ∈ S) :
    subst S σ (Xv r) = if r ∈ σ then 1 else 0 := by
  rw [Xv, subst_X]
  have h1 : ({r} : Finset α) ∩ S = {r} := Finset.inter_eq_left.2 (Finset.singleton_subset_iff.2 hr)
  have h2 : ({r} : Finset α) \ S = ∅ := Finset.sdiff_eq_empty_iff_subset.2 (Finset.singleton_subset_iff.2 hr)
  rw [h1, h2]
  by_cases h : r ∈ σ
  · rw [if_pos (Finset.singleton_subset_iff.2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (Finset.singleton_subset_iff.1 h')), if_neg h]

/-- `subst` fixes polynomials in variables outside `S`. -/
theorem subst_of_varsIn {S σ U : Finset α} (hUS : Disjoint U S) {p : Poly α} (hp : p.VarsIn U) :
    subst S σ p = p := by
  have := Poly.linearMap_ext_varsIn (f := (subst S σ).toLinearMap) (g := LinearMap.id) (U := U) ?_ hp
  · simpa using this
  intro m hm
  simp only [AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq, subst_X]
  have h1 : m.s ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (hUS.mono_left hm)
  have h2 : m.s \ S = m.s := Finset.sdiff_eq_self_of_disjoint (hUS.mono_left hm)
  rw [h1, h2]
  simp

/-- **`subst` maps admitted rows into admitted rows of the old system (degree does not increase).** -/
theorem subst_mem_W {S σ U : Finset α} (hUS : Disjoint U S) {D : ℕ} {G : List (Gen α)}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) {p : Poly α} (hp : p ∈ W D G (U ∪ S)) : subst S σ p ∈ W D G U := by
  have : W D G (U ∪ S) ≤ (W D G U).comap (subst S σ).toLinearMap := by
    rw [W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    show subst S σ (X m * f.poly) ∈ W D G U
    rw [map_mul, subst_X, subst_of_varsIn hUS (hG f hf)]
    split_ifs
    · refine row_mem_W hf ?_ ?_
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        rcases Finset.mem_union.1 (hm hv.1) with h | h
        · exact h
        · exact absurd h hv.2
      · exact le_trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _) hd
    · rw [zero_mul]; exact Submodule.zero_mem _
  exact this hp

/-! ## Selector coefficients -/

/-- `coef S T p`: the coefficient of the selector monomial `T` in `p`, i.e. `X m ↦ X (m \ S)` if `m ∩ S = T`,
else `0`. -/
def coef (S T : Finset α) : Poly α →ₗ[ZMod 2] Poly α :=
  (Finsupp.linearCombination (ZMod 2) fun m : Mono α => if m.s ∩ S = T then X ⟨m.s \ S⟩ else 0).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

theorem coef_X (S T : Finset α) (m : Mono α) :
    coef S T (X m) = if m.s ∩ S = T then X ⟨m.s \ S⟩ else 0 := by
  simp [coef, coeff_X, Finsupp.linearCombination_single]

/-- `coef S T (X m * a) = [m ∩ S = T] X (m \ S) * a` for `a` in variables outside `S`. -/
theorem coef_X_mul {S U : Finset α} (hUS : Disjoint U S) (T : Finset α) (m : Mono α) {a : Poly α}
    (ha : a.VarsIn U) :
    coef S T (X m * a) = if m.s ∩ S = T then X ⟨m.s \ S⟩ * a else 0 := by
  have := Poly.linearMap_ext_varsIn (U := U)
    (f := (coef S T).comp (LinearMap.mulLeft (ZMod 2) (X m)))
    (g := if m.s ∩ S = T then LinearMap.mulLeft (ZMod 2) (X ⟨m.s \ S⟩) else 0) ?_ ha
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [this]
    split_ifs <;> simp
  intro n hn
  have hnS : Disjoint n.s S := hUS.mono_left hn
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, X_mul_X, coef_X, Mono.mul_s]
  have h1 : (m.s ∪ n.s) ∩ S = m.s ∩ S := by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hnS, Finset.union_empty]
  have h2 : (m.s ∪ n.s) \ S = (m.s \ S) ∪ n.s := by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hnS]
  rw [h1, h2]
  split_ifs
  · simp only [LinearMap.mulLeft_apply, X_mul_X]; rfl
  · simp

/-- On polynomials in variables outside `S`: `coef S ∅ a = a`. -/
theorem coef_empty_of_varsIn {S U : Finset α} (hUS : Disjoint U S) {a : Poly α} (ha : a.VarsIn U) :
    coef S ∅ a = a := by
  have h := coef_X_mul hUS ∅ (1 : Mono α) ha
  simp only [X_one, one_mul, Mono.one_s, Finset.empty_inter, if_true] at h
  rw [h, Finset.empty_sdiff]
  show X 1 * a = a
  rw [X_one, one_mul]

/-- On polynomials in variables outside `S`: `coef S T a = 0` for `T ≠ ∅`. -/
theorem coef_of_varsIn {S U : Finset α} (hUS : Disjoint U S) {T : Finset α} (hT : T ≠ ∅) {a : Poly α}
    (ha : a.VarsIn U) : coef S T a = 0 := by
  have h := coef_X_mul hUS T (1 : Mono α) ha
  simp only [X_one, one_mul, Mono.one_s, Finset.empty_inter] at h
  rw [h, if_neg (Ne.symm hT)]

/-- **Coefficient extraction on admitted rows.** The coefficient at a selector monomial `T` of an element of
`W_D(G, U ∪ S)` lies in `W_{D - |T|}(G, U)`. -/
theorem coef_mem_W {S U : Finset α} (hUS : Disjoint U S) {D : ℕ} {G : List (Gen α)}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) (T : Finset α) {p : Poly α} (hp : p ∈ W D G (U ∪ S)) :
    coef S T p ∈ W (D - T.card) G U := by
  have : W D G (U ∪ S) ≤ (W (D - T.card) G U).comap (coef S T) := by
    rw [W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    show coef S T (X m * f.poly) ∈ W (D - T.card) G U
    rw [coef_X_mul hUS T m (hG f hf)]
    split_ifs with hT
    · refine row_mem_W hf ?_ ?_
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        rcases Finset.mem_union.1 (hm hv.1) with h | h
        · exact h
        · exact absurd h hv.2
      · have hc := Finset.card_sdiff_add_card_inter m.s S
        rw [hT] at hc
        show (m.s \ S).card + f.charge ≤ D - T.card
        have : m.deg = m.s.card := rfl
        omega
    · exact Submodule.zero_mem _
  exact this hp

/-- `coef S ∅ = subst S ∅`. -/
theorem coef_empty_eq_subst (S : Finset α) : coef S ∅ = (subst S ∅).toLinearMap := by
  apply Poly.linearMap_ext
  intro m
  rw [coef_X, AlgHom.toLinearMap_apply, subst_X]
  simp only [Finset.subset_empty]

/-- **Coefficient of one selector**: `coef S {a} = subst S ∅ + subst S {a}`. -/
theorem coef_single (S : Finset α) (a : α) (p : Poly α) :
    coef S {a} p = subst S ∅ p + subst S {a} p := by
  have : coef S {a} = (subst S ∅).toLinearMap + (subst S {a}).toLinearMap := by
    apply Poly.linearMap_ext
    intro m
    simp only [coef_X, LinearMap.add_apply, AlgHom.toLinearMap_apply, subst_X, Finset.subset_empty]
    generalize m.s ∩ S = t
    by_cases ht : t = ∅
    · subst ht
      simp [add_self, (Finset.singleton_ne_empty a).symm]
    · rw [if_neg ht, zero_add]
      by_cases hta : t = {a}
      · rw [if_pos hta, if_pos hta.le]
      · rw [if_neg hta, if_neg]
        intro hs
        rcases Finset.subset_singleton_iff.1 hs with h | h
        · exact ht h
        · exact hta h
  rw [this]
  rfl

/-- For `t ⊆ {a, b}`, `t ⊆ σ` iff the members of `t` among `a, b` lie in `σ`. -/
theorem subset_iff_of_subset_pair {t σ : Finset α} {a b : α} (ht : t ⊆ {a, b}) :
    t ⊆ σ ↔ ((a ∈ t → a ∈ σ) ∧ (b ∈ t → b ∈ σ)) := by
  constructor
  · intro h; exact ⟨fun ha => h ha, fun hb => h hb⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases Finset.mem_insert.1 (ht hx) with rfl | hx'
    · exact h1 hx
    · rw [Finset.mem_singleton] at hx'; subst hx'; exact h2 hx

/-- **Coefficient of two distinct selectors**:
`coef S {a, b} = subst S ∅ + subst S {a} + subst S {b} + subst S {a, b}`. -/
theorem coef_pair (S : Finset α) {a b : α} (hab : a ≠ b) (p : Poly α) :
    coef S {a, b} p = subst S ∅ p + subst S {a} p + subst S {b} p + subst S {a, b} p := by
  have : coef S {a, b} = (subst S ∅).toLinearMap + (subst S {a}).toLinearMap + (subst S {b}).toLinearMap +
      (subst S {a, b}).toLinearMap := by
    apply Poly.linearMap_ext
    intro m
    simp only [coef_X, LinearMap.add_apply, AlgHom.toLinearMap_apply, subst_X]
    generalize X ⟨m.s \ S⟩ = x
    generalize m.s ∩ S = t
    by_cases hsub : t ⊆ {a, b}
    · have e1 := subset_iff_of_subset_pair (σ := ∅) hsub
      have e2 := subset_iff_of_subset_pair (σ := {a}) hsub
      have e3 := subset_iff_of_subset_pair (σ := {b}) hsub
      have e4 := subset_iff_of_subset_pair (σ := {a, b}) hsub
      have e5 : t = {a, b} ↔ (a ∈ t ∧ b ∈ t) := by
        constructor
        · rintro rfl; simp
        · rintro ⟨ha, hb⟩
          refine Finset.Subset.antisymm hsub ?_
          intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy'
          · exact ha
          · rw [Finset.mem_singleton] at hy'; subst hy'; exact hb
      have hba : b ≠ a := Ne.symm hab
      simp only [e1, e2, e3, e4, e5]
      by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;>
        simp [ha, hb, hab, hba, add_self]
    · have hn : ∀ σ : Finset α, σ ⊆ {a, b} → ¬ t ⊆ σ := fun σ hσ h => hsub (h.trans hσ)
      rw [if_neg (fun h => hsub h.le), if_neg (hn ∅ (Finset.empty_subset _)),
        if_neg (hn {a} (by simp)), if_neg (hn {b} (by simp)), if_neg (hn {a, b} le_rfl)]
      simp
  rw [this]
  rfl

end ENS

end
