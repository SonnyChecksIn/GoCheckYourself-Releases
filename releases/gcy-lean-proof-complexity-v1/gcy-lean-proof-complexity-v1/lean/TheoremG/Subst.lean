import TheoremI.Model

/-!
# Substitution homomorphisms of the Boolean ring `A[V]` and the transport lemma

24 October 2026.

Every element of `Poly α = F2[V]/(v² - v)` is idempotent (`Poly.mul_self`), so any assignment
`τ : α → Poly α` of a polynomial to each variable extends to an algebra endomorphism `subst τ` of `Poly α`
(`X m ↦ Π_{v ∈ m} τ v`).  Two instances are used:

* `selSubst S σ` : selectors `r ∈ S` go to `σ r`, every other variable is fixed.  This is the map `σ̃` of the
  proof of Theorem G (`rung2-001/THEOREM-G.md`, Section 1) in reduced form.
* the restriction by a partial matching (`PHP.lean`), where variables go to `0`, `1` or themselves.

`subst_W_le` (the transport lemma) is the single place where admitted rows are tracked through a substitution:
a row `X m · f` with `|m| + charge f ≤ D` goes to `σ̃(X m) · σ̃(f)`, and `σ̃(X m)` has degree at most
`|m| + (e - 1) · |m ∩ S|` when the variables of `S` go to polynomials of degree `≤ e`.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-! ## The Boolean ring is idempotent -/

theorem Poly.two_eq_zero : (2 : ZMod 2) = 0 := rfl

/-- Every multilinear polynomial over F2 is idempotent: `p * p = p`. -/
theorem Poly.mul_self (p : Poly α) : p * p = p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have hxy : x * y + y * x = 0 := by
      rw [mul_comm y x, ← two_smul (ZMod 2) (x * y), Poly.two_eq_zero, zero_smul]
    calc (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by ring
      _ = x + y := by rw [hx, hy, hxy, add_zero]
  | single m r =>
    rw [MonoidAlgebra.single_mul_single]
    have hm : m * m = m := Mono.ext (Finset.union_self _)
    have hr : r * r = r := by fin_cases r <;> rfl
    rw [hm, hr]

theorem Poly.prod_mul_self (s : Finset α) (τ : α → Poly α) :
    (∏ v ∈ s, τ v) * (∏ v ∈ s, τ v) = ∏ v ∈ s, τ v := Poly.mul_self _

/-- `Π_{v ∈ s ∪ t} = Π_{v ∈ s} · Π_{v ∈ t}` in the idempotent ring. -/
theorem Poly.prod_union_idem (s t : Finset α) (τ : α → Poly α) :
    ∏ v ∈ s ∪ t, τ v = (∏ v ∈ s, τ v) * ∏ v ∈ t, τ v := by
  rw [← Finset.prod_union_inter]
  have hsub : s ∩ t ⊆ s ∪ t := Finset.inter_subset_union
  rw [← Finset.prod_sdiff hsub, mul_assoc, Poly.prod_mul_self]

/-! ## Substitution -/

/-- The monoid homomorphism `m ↦ Π_{v ∈ m} τ v`. -/
def substMon (τ : α → Poly α) : Mono α →* Poly α where
  toFun m := ∏ v ∈ m.s, τ v
  map_one' := by simp
  map_mul' m n := by simp only [Mono.mul_s]; exact Poly.prod_union_idem _ _ τ

/-- The algebra endomorphism of `A[V]` sending each variable `v` to `τ v`. -/
def subst (τ : α → Poly α) : Poly α →ₐ[ZMod 2] Poly α :=
  MonoidAlgebra.lift (ZMod 2) (Poly α) (Mono α) (substMon τ)

theorem subst_X (τ : α → Poly α) (m : Mono α) : subst τ (X m) = ∏ v ∈ m.s, τ v := by
  rw [subst, X, MonoidAlgebra.lift_single, one_smul]; rfl

theorem prod_Xv (s : Finset α) : ∏ v ∈ s, Xv v = X (⟨s⟩ : Mono α) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Xv, X_mul_X, Mono.mk_mul_mk, Finset.insert_eq]

theorem subst_Xv (τ : α → Poly α) (v : α) : subst τ (Xv v) = τ v := by
  rw [Xv, subst_X]; simp

/-- Two algebra endomorphisms agreeing on every variable agree. -/
theorem algHom_ext_Xv {φ ψ : Poly α →ₐ[ZMod 2] Poly α} (h : ∀ v, φ (Xv v) = ψ (Xv v)) : φ = ψ := by
  apply MonoidAlgebra.algHom_ext
  · intro m
    have : MonoidAlgebra.single m (1 : ZMod 2) = X m := rfl
    rw [this, ← Mono.eta m, ← prod_Xv, map_prod, map_prod]
    exact Finset.prod_congr rfl fun v _ => h v
  · apply AlgHom.ext
    intro x
    have h1 := (φ.comp MonoidAlgebra.singleOneAlgHom).commutes x
    have h2 := (ψ.comp MonoidAlgebra.singleOneAlgHom).commutes x
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
    rw [h1, h2]

/-- A substitution fixing every variable of `U` fixes every polynomial over `U`. -/
theorem subst_eq_self {τ : α → Poly α} {U : Finset α} (hτ : ∀ v ∈ U, τ v = Xv v) {p : Poly α}
    (hp : p.VarsIn U) : subst τ p = p := by
  refine Poly.linearMap_ext_varsIn (f := (subst τ).toLinearMap) (g := LinearMap.id) ?_ hp
  intro m hm
  simp only [AlgHom.toLinearMap_apply, LinearMap.id_apply, subst_X]
  rw [Finset.prod_congr rfl fun v hv => hτ v (hm hv), prod_Xv]

/-- Degree and variables of `σ̃(X m)`: each variable `v ∈ S` contributes `e`, every other variable `1`. -/
theorem prod_degLE_varsIn {τ : α → Poly α} {S U' : Finset α} {e : ℕ} (s : Finset α)
    (hτ : ∀ v ∈ s, (τ v).VarsIn U' ∧ (τ v).DegLE (if v ∈ S then e else 1)) :
    (∏ v ∈ s, τ v).VarsIn U' ∧
      (∏ v ∈ s, τ v).DegLE (s.card + (e - 1) * (s.filter (· ∈ S)).card) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨Poly.varsIn_one, Poly.degLE_one⟩
  | insert a s ha ih =>
    have ih' := ih fun v hv => hτ v (Finset.mem_insert_of_mem hv)
    have ha' := hτ a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha]
    refine ⟨ha'.1.mul ih'.1, ?_⟩
    refine (ha'.2.mul ih'.2).mono ?_
    rw [Finset.card_insert_of_notMem ha, Finset.filter_insert]
    by_cases haS : a ∈ S
    · rw [if_pos haS, if_pos haS, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.1 h).1)]
      generalize (s.filter (· ∈ S)).card = t
      rw [Nat.mul_succ]
      omega
    · rw [if_neg haS, if_neg haS]
      omega

/-- A substitution sending every variable to a polynomial of degree `≤ 1` does not raise the degree. -/
theorem subst_degLE {τ : α → Poly α} (hτ : ∀ v, (τ v).DegLE 1) {p : Poly α} {d : ℕ} (hp : p.DegLE d) :
    (subst τ p).DegLE d := by
  rw [eq_sum_X p, map_sum]
  refine Poly.DegLE.sum _ _ fun m hm => ?_
  rw [map_smul, subst_X]
  refine Poly.DegLE.smul ?_ _
  have key : ∀ s : Finset α, (∏ v ∈ s, τ v).DegLE s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Poly.degLE_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact (hτ a).mul ih
  exact (key m.s).mono (hp m hm)

theorem subst_deg_le {τ : α → Poly α} (hτ : ∀ v, (τ v).DegLE 1) (p : Poly α) :
    (subst τ p).deg ≤ p.deg :=
  Poly.deg_le_of_degLE (subst_degLE hτ (Poly.degLE_deg p))

/-! ## The transport lemma -/

/-- **Transport of admitted rows through a substitution.**  Let `τ` send each variable `v ∈ U` to a
polynomial over `U'` of degree `≤ e` if `v ∈ S` and `≤ 1` otherwise.  Suppose every generator `f` of `G` is
either sent to `0`, or has charge `≥ c` and is sent to a generator `f'` of `G'` of charge `≤ charge f`.  Then
`τ̃` maps `W_D(G)` (multipliers over `U`) into `W_{D*}(G')` (multipliers over `U'`), with
`D* = D + (e - 1)(D - c)`. -/
theorem subst_W_le {τ : α → Poly α} {U U' S : Finset α} {e c D : ℕ} {G G' : List (Gen α)}
    (hτ : ∀ v ∈ U, (τ v).VarsIn U' ∧ (τ v).DegLE (if v ∈ S then e else 1))
    (hG : ∀ f ∈ G, subst τ f.poly = 0 ∨
      (c ≤ f.charge ∧ ∃ f' ∈ G', subst τ f.poly = f'.poly ∧ f'.charge ≤ f.charge))
    {p : Poly α} (hp : p ∈ W D G U) : subst τ p ∈ W (D + (e - 1) * (D - c)) G' U' := by
  have : W D G U ≤ (W (D + (e - 1) * (D - c)) G' U').comap (subst τ).toLinearMap := by
    rw [W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    show subst τ (X m * f.poly) ∈ W (D + (e - 1) * (D - c)) G' U'
    rw [map_mul]
    rcases hG f hf with h0 | ⟨hc, f', hf', hpoly, hch⟩
    · rw [h0, mul_zero]; exact Submodule.zero_mem _
    · rw [hpoly, subst_X, ← one_mul f'.poly, ← X_one]
      obtain ⟨hv, hdeg⟩ := prod_degLE_varsIn (τ := τ) (S := S) (U' := U') (e := e) m.s
        fun v hv => hτ v (hm hv)
      refine mul_row_mem_W hdeg hv hf' (by simp) ?_
      have ht : (m.s.filter (· ∈ S)).card ≤ m.s.card := Finset.card_filter_le _ _
      have hmul : (e - 1) * (m.s.filter (· ∈ S)).card ≤ (e - 1) * (D - c) :=
        Nat.mul_le_mul_left _ (by unfold Mono.deg at hd; omega)
      unfold Mono.deg at hd ⊢
      simp only [Mono.one_s, Finset.card_empty, zero_add]
      generalize (e - 1) * (m.s.filter (· ∈ S)).card = a at hmul ⊢
      generalize (e - 1) * (D - c) = b at hmul ⊢
      omega
  exact this hp

/-! ## Substituting selectors -/

/-- `σ̃` for the selector set `S`: `r ∈ S ↦ σ r`, every other variable fixed. -/
def selSubst (S : Finset α) (σ : α → Poly α) : α → Poly α := fun v => if v ∈ S then σ v else Xv v

theorem selSubst_of_mem {S : Finset α} {σ : α → Poly α} {v : α} (h : v ∈ S) : selSubst S σ v = σ v := if_pos h

theorem selSubst_of_not_mem {S : Finset α} {σ : α → Poly α} {v : α} (h : v ∉ S) : selSubst S σ v = Xv v :=
  if_neg h

theorem Poly.varsIn_Xv {v : α} {U : Finset α} (h : v ∈ U) : (Xv v).VarsIn U :=
  Poly.varsIn_X (by simpa using h)

theorem Poly.degLE_Xv (v : α) : (Xv v : Poly α).DegLE 1 := Poly.degLE_X (by simp [Mono.deg])

end ENS

end
