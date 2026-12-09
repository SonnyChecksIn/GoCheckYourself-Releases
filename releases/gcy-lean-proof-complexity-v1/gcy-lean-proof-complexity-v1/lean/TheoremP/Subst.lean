import TheoremI.TheoremI

/-!
# Substituting polynomials for selectors: the ring homomorphism `σ~` of Corollary P2

24 October 2026. Source: `union-theory-001/THEOREM.md`, Section 5, proof of
Corollary P2 ("extend σ to the ring homomorphism σ~ of A[S ∪ S'] that fixes A[S] and sends each selector of E'
to σ(r)").

* `ENS.Poly.mul_self`   : `A[V]` is a Boolean ring: every element is idempotent (THEOREM.md Section 1).
* `ENS.subst τ`         : the algebra endomorphism of `A[V]` sending each variable `v` to `τ v`
  (well defined on multilinear monomials because every `τ v` is idempotent).
* `ENS.selSubst S σ`    : `σ` on the selector set `S`, the identity elsewhere (so `subst (selSubst S σ)` is `σ~`).
* `ENS.subst_selSubst_X`: `σ~(m) = m \ S · Π_{r ∈ m ∩ S} σ(r)`.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-- **`A[V]` is a Boolean ring**: every multilinear polynomial over F2 is idempotent. -/
theorem Poly.mul_self (p : Poly α) : p * p = p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have h2 : x * y + y * x = 0 := by
      rw [mul_comm y x, ← two_smul (ZMod 2) (x * y), show (2 : ZMod 2) = 0 from rfl, zero_smul]
    calc (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by ring
      _ = x + y := by rw [hx, hy, h2, add_zero]
  | single m r =>
    rw [MonoidAlgebra.single_mul_single]
    have hm : m * m = m := Mono.ext (Finset.union_self _)
    have hr : ∀ r : ZMod 2, r * r = r := by decide
    rw [hm, hr r]

/-- Products over a union, in a Boolean ring: `Π_{s ∪ t} = Π_s · Π_t` (no disjointness needed). -/
theorem prod_union_idem (τ : α → Poly α) (s t : Finset α) :
    ∏ v ∈ s ∪ t, τ v = (∏ v ∈ s, τ v) * ∏ v ∈ t, τ v := by
  rw [← Finset.prod_union_inter, ← Finset.prod_sdiff (Finset.inter_subset_union (s := s) (t := t)),
    mul_assoc, Poly.mul_self]

/-- The monoid homomorphism `m ↦ Π_{v ∈ m} τ v` on multilinear monomials. -/
def substMono (τ : α → Poly α) : Mono α →* Poly α where
  toFun m := ∏ v ∈ m.s, τ v
  map_one' := by simp
  map_mul' m n := by simp only [Mono.mul_s]; exact prod_union_idem τ m.s n.s

/-- The substitution `v ↦ τ v`, an algebra endomorphism of `A[V]`. -/
def subst (τ : α → Poly α) : Poly α →ₐ[ZMod 2] Poly α :=
  MonoidAlgebra.lift (ZMod 2) (Poly α) (Mono α) (substMono τ)

theorem subst_X (τ : α → Poly α) (m : Mono α) : subst τ (X m) = ∏ v ∈ m.s, τ v := by
  rw [subst, X, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- A monomial is the product of its variables. -/
theorem prod_Xv (s : Finset α) : ∏ v ∈ s, Xv v = X ⟨s⟩ := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact X_one.symm
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Xv, X_mul_X, Mono.mk_mul_mk, Finset.insert_eq]

/-- `subst τ` agrees with `subst τ'` on polynomials over `U` when `τ = τ'` on `U`. -/
theorem subst_congr {τ τ' : α → Poly α} {U : Finset α} (h : ∀ v ∈ U, τ v = τ' v) {p : Poly α}
    (hp : p.VarsIn U) : subst τ p = subst τ' p := by
  have := Poly.linearMap_ext_varsIn (f := (subst τ).toLinearMap) (g := (subst τ').toLinearMap) ?_ hp
  · simpa using this
  intro m hm
  simp only [AlgHom.toLinearMap_apply, subst_X]
  exact Finset.prod_congr rfl fun v hv => h v (hm hv)

/-- `subst τ` fixes every polynomial over `U` when `τ` is the identity on `U`. -/
theorem subst_eq_self {τ : α → Poly α} {U : Finset α} (h : ∀ v ∈ U, τ v = Xv v) {p : Poly α}
    (hp : p.VarsIn U) : subst τ p = p := by
  have := Poly.linearMap_ext_varsIn (f := (subst τ).toLinearMap) (g := LinearMap.id) ?_ hp
  · simpa using this
  intro m hm
  simp only [AlgHom.toLinearMap_apply, LinearMap.id_apply, subst_X]
  rw [Finset.prod_congr rfl fun v hv => h v (hm hv), prod_Xv]

theorem Poly.DegLE.prod {τ : α → Poly α} {s : Finset α} (h : ∀ v ∈ s, (τ v).DegLE 1) :
    (∏ v ∈ s, τ v).DegLE s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.degLE_one (α := α) (d := 0))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun v hv => h v (Finset.mem_insert_of_mem hv))

theorem Poly.VarsIn.prod {τ : α → Poly α} {s : Finset α} {U : Finset α} (h : ∀ v ∈ s, (τ v).VarsIn U) :
    (∏ v ∈ s, τ v).VarsIn U := by
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.varsIn_one (U := U))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun v hv => h v (Finset.mem_insert_of_mem hv))

/-- `τ_{S,σ}`: `σ` on the selector set `S`, the identity elsewhere. -/
def selSubst (S : Finset α) (σ : α → Poly α) : α → Poly α := fun v => if v ∈ S then σ v else Xv v

/-- `σ~(m) = (m \ S) · Π_{r ∈ m ∩ S} σ(r)`. -/
theorem subst_selSubst_X (S : Finset α) (σ : α → Poly α) (m : Mono α) :
    subst (selSubst S σ) (X m) = X ⟨m.s \ S⟩ * ∏ v ∈ m.s ∩ S, σ v := by
  rw [subst_X]
  conv_lhs => rw [← Finset.sdiff_union_inter m.s S]
  rw [Finset.prod_union (Finset.disjoint_sdiff_inter m.s S)]
  congr 1
  · rw [Finset.prod_congr rfl fun v hv => by rw [selSubst, if_neg (Finset.mem_sdiff.1 hv).2], prod_Xv]
  · exact Finset.prod_congr rfl fun v hv => by rw [selSubst, if_pos (Finset.mem_inter.1 hv).2]

/-- `σ~` fixes every polynomial whose variables avoid `S`. -/
theorem subst_selSubst_eq_self {S U : Finset α} (σ : α → Poly α) (hUS : Disjoint U S) {p : Poly α}
    (hp : p.VarsIn U) : subst (selSubst S σ) p = p :=
  subst_eq_self (fun _ hv => if_neg (Finset.disjoint_left.1 hUS hv)) hp

end ENS

end

#print axioms ENS.Poly.mul_self
#print axioms ENS.subst_X
#print axioms ENS.subst_selSubst_X
