import TheoremG.Restriction

/-!
# The cube bridge: a reduced polynomial is `0` iff it vanishes at every Boolean point

24 October 2026.

THEOREM-G.md defines an `e`-completion by "every companion, after substituting `σ(r)` for every selector,
vanishes at every point of `{0,1}^{V_0}`".  `IsCompletion` (CompletionFloor.lean) asks instead that the
substituted companion is the zero element of the Boolean ring `A[V]`.  This file proves the two agree
(`isCompletion_kills_iff_cube`), via the evaluation homomorphism `eval a : A[V] → F2` at a point `a` and the
interpolation lemma `eq_zero_of_eval` (a multilinear polynomial over finitely many variables that vanishes at every
point is `0`; proved by splitting off one variable, `p = (1 + x) p|_{x=0} + x p|_{x=1}`).
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

theorem ZMod2.mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

/-- The monoid homomorphism `m ↦ Π_{v ∈ m} a v`. -/
def evalMon (a : α → ZMod 2) : Mono α →* ZMod 2 where
  toFun m := ∏ v ∈ m.s, a v
  map_one' := by simp
  map_mul' m n := by
    simp only [Mono.mul_s]
    rw [← Finset.prod_union_inter, ← Finset.prod_sdiff (Finset.inter_subset_union : m.s ∩ n.s ⊆ m.s ∪ n.s),
      mul_assoc, ZMod2.mul_self]

/-- Evaluation at the point `a ∈ {0,1}^α`. -/
def eval (a : α → ZMod 2) : Poly α →ₐ[ZMod 2] ZMod 2 :=
  MonoidAlgebra.lift (ZMod 2) (ZMod 2) (Mono α) (evalMon a)

theorem eval_X (a : α → ZMod 2) (m : Mono α) : eval a (X m) = ∏ v ∈ m.s, a v := by
  rw [eval, X, MonoidAlgebra.lift_single, one_smul]; rfl

theorem eval_Xv (a : α → ZMod 2) (v : α) : eval a (Xv v) = a v := by
  rw [Xv, eval_X]; simp

theorem eval_subst (a : α → ZMod 2) (τ : α → Poly α) (p : Poly α) :
    eval a (subst τ p) = eval (fun v => eval a (τ v)) p := by
  have : (eval a).toLinearMap.comp (subst τ).toLinearMap = (eval fun v => eval a (τ v)).toLinearMap := by
    apply Poly.linearMap_ext
    intro m
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, subst_X, map_prod, eval_X]
  exact congrArg (fun L => L p) this

/-- Fix the variable `v` to the constant `c`. -/
def upd (v : α) (c : Poly α) : α → Poly α := fun w => if w = v then c else Xv w

/-- Splitting off one variable: `p = (1 + x_v) p|_{v=0} + x_v p|_{v=1}`. -/
theorem split_var (v : α) (p : Poly α) :
    p = (1 + Xv v) * subst (upd v 0) p + Xv v * subst (upd v 1) p := by
  have : (LinearMap.id : Poly α →ₗ[ZMod 2] Poly α) =
      (LinearMap.mulLeft (ZMod 2) (1 + Xv v)).comp (subst (upd v 0)).toLinearMap +
      (LinearMap.mulLeft (ZMod 2) (Xv v)).comp (subst (upd v 1)).toLinearMap := by
    apply Poly.linearMap_ext
    intro m
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply, subst_X]
    by_cases hv : v ∈ m.s
    · rw [← Finset.mul_prod_erase _ _ hv, ← Finset.mul_prod_erase _ _ hv]
      have hrest : ∀ c : Poly α, ∏ w ∈ m.s.erase v, upd v c w = X ⟨m.s.erase v⟩ := by
        intro c
        rw [← prod_Xv]
        exact Finset.prod_congr rfl fun w hw => if_neg (Finset.ne_of_mem_erase hw)
      have hu : ∀ c : Poly α, upd v c v = c := fun c => if_pos rfl
      rw [hrest 0, hrest 1, hu, hu, zero_mul, mul_zero, zero_add, one_mul, Xv, X_mul_X, Mono.mk_mul_mk,
        ← Finset.insert_eq, Finset.insert_erase hv]
    · have hfix : ∀ c : Poly α, ∏ w ∈ m.s, upd v c w = X m := by
        intro c
        rw [← Mono.eta m, ← prod_Xv]
        exact Finset.prod_congr rfl fun w hw => if_neg (fun h : w = v => hv (h ▸ hw))
      rw [hfix, hfix, add_mul, one_mul, add_assoc, Poly.add_self_eq_zero, add_zero]
  exact congrArg (fun L => L p) this

theorem eval_upd (a : α → ZMod 2) (v : α) (c : Poly α) (hc : c = 0 ∨ c = 1) :
    (fun w => eval a (upd v c w)) = fun w => if w = v then eval a c else a w := by
  funext w
  by_cases h : w = v
  · simp [upd, h]
  · simp [upd, h, eval_Xv]

/-- **Interpolation.**  A multilinear polynomial over the finite variable set `U` that vanishes at every point is
`0`. -/
theorem eq_zero_of_eval (U : Finset α) :
    ∀ p : Poly α, p.VarsIn U → (∀ a : α → ZMod 2, eval a p = 0) → p = 0 := by
  induction U using Finset.induction_on with
  | empty =>
    intro p hp h0
    have hconst : ∀ q : Poly α, q.VarsIn ∅ → q = eval (fun _ => 0) q • (1 : Poly α) := by
      intro q hq
      refine Poly.linearMap_ext_varsIn (f := LinearMap.id)
        (g := LinearMap.smulRight (eval (fun _ : α => (0 : ZMod 2))).toLinearMap (1 : Poly α)) ?_ hq
      intro m hm
      have hm1 : m = 1 := Mono.ext (Finset.subset_empty.1 hm)
      subst hm1
      simp [eval_X]
    rw [hconst p hp, h0, zero_smul]
  | insert v U hv ih =>
    intro p hp h0
    have hpart : ∀ c : Poly α, (c = 0 ∨ c = 1) → subst (upd v c) p = 0 := by
      intro c hc
      refine ih _ (subst_varsIn ?_ hp) ?_
      · intro w hw
        by_cases h : w = v
        · simp only [upd, h, if_pos rfl]
          rcases hc with rfl | rfl
          · exact Poly.varsIn_zero
          · exact Poly.varsIn_one
        · simp only [upd, h, if_neg, not_false_eq_true]
          exact Poly.varsIn_Xv ((Finset.mem_insert.1 hw).resolve_left h)
      · intro a
        rw [eval_subst, eval_upd a v c hc]
        exact h0 _
    rw [split_var v p, hpart 0 (Or.inl rfl), hpart 1 (Or.inr rfl), mul_zero, mul_zero, add_zero]

/-- **The cube bridge.**  For a package whose generators use only original variables and its selectors, and a
table `σ` of polynomials over the original variables, "every substituted companion is `0` in `A[V]`" (the
`kills` field of `IsCompletion`) is equivalent to "every substituted companion vanishes at every point". -/
theorem isCompletion_kills_iff_cube {old : Finset α} {E : Package α} {σ : α → Poly α} (hE : E.GensIn old)
    (hσ : ∀ r ∈ E.sel, (σ r).VarsIn old) :
    (∀ g ∈ E.gens, subst (selSubst E.sel σ) g.poly = 0) ↔
      (∀ g ∈ E.gens, ∀ a : α → ZMod 2, eval a (subst (selSubst E.sel σ) g.poly) = 0) := by
  constructor
  · intro h g hg a; rw [h g hg, map_zero]
  · intro h g hg
    refine eq_zero_of_eval old _ (subst_varsIn ?_ (hE g hg)) (h g hg)
    intro v hv
    by_cases hs : v ∈ E.sel
    · rw [selSubst_of_mem hs]; exact hσ v hs
    · rw [selSubst_of_not_mem hs]
      exact Poly.varsIn_Xv ((Finset.mem_union.1 hv).resolve_right hs)

/-- `IsCompletion` in the written form: degree and variable bounds, and vanishing at every Boolean point. -/
theorem isCompletion_iff_cube {old : Finset α} {e : ℕ} {E : Package α} {σ : α → Poly α} (hE : E.GensIn old) :
    IsCompletion old e E σ ↔ (∀ r ∈ E.sel, (σ r).VarsIn old) ∧ (∀ r ∈ E.sel, (σ r).DegLE e) ∧
      ∀ g ∈ E.gens, ∀ a : α → ZMod 2, eval a (subst (selSubst E.sel σ) g.poly) = 0 := by
  constructor
  · intro h
    exact ⟨h.vars, h.deg, (isCompletion_kills_iff_cube hE h.vars).1 h.kills⟩
  · rintro ⟨hv, hd, hk⟩
    exact ⟨hv, hd, (isCompletion_kills_iff_cube hE hv).2 hk⟩

end ENS

end
