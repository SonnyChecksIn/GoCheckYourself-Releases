import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Certified reductions: when does a symmetry-restricted search transfer?

Sonny, 23 October 2026.  Standard facts, formalised for a certificate
format; nothing here is new.

* `ExactLinear`  — Reynolds / Maschke averaging: if `|G|` is invertible in the
  field, a G-equivariant linear system with a G-invariant right-hand side has a
  solution iff it has a G-invariant one.  Corollary: over `ZMod 2`, odd `|G|`.
  Without the hypothesis it fails (explicit `|G| = 2` counterexample over `ZMod 2`).
  Also the affine-subspace form (a nonempty G-stable affine subspace has a fixed point).
* `ExactConvex`  — a nonempty convex set stable under a finite group of affine maps
  has a fixed point (the group average).  This is the reason symmetry reduction is
  exact for SDP feasibility (Gatermann and Parrilo, "Symmetry groups, semidefinite
  programs, and sums of squares", J. Pure Appl. Algebra 192 (2004)).
  Without convexity it fails (explicit counterexample).
* `FindsOnly`    — a witness in a subset is a witness in the whole space; the converse
  fails.
* `Guarantee`    — the three certificate labels, what each licenses, and soundness of
  each license under that label's promise.  `FindsOnly` never licenses "impossible".

Credit: averaging over a finite group (Reynolds operator; Maschke's theorem uses the
same idea), Gatermann and Parrilo (2004) for the SDP use.

The group action is given as a plain map `ρ : G → (V →ₗ V)` (or affine maps) with the
composition law `ρ (g * h) = ρ g ∘ ρ h`; a Mathlib `Representation` is a special case
(`exists_invariant_solution_rep`).
-/

open Finset

namespace CertifiedReductions

/-! ## Averaging over a finite group -/

section Average

variable {G : Type*} [Fintype G]
variable (K : Type*) {V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The group average `(1/|G|) • Σ_g f g` (the Reynolds operator applied to an orbit). -/
def average (f : G → V) : V := (Fintype.card G : K)⁻¹ • ∑ g, f g

variable {K}

theorem average_const (hG : (Fintype.card G : K) ≠ 0) (b : V) :
    average K (fun _ : G => b) = b := by
  rw [average, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hG, one_smul]

theorem average_add (u v : G → V) :
    average K (fun g => u g + v g) = average K u + average K v := by
  simp [average, Finset.sum_add_distrib, smul_add]

theorem average_sub (u v : G → V) :
    average K (fun g => u g - v g) = average K u - average K v := by
  simp [average, Finset.sum_sub_distrib, smul_sub]

/-- Reindexing by left multiplication does not change the average. -/
theorem average_mulLeft [Group G] (h : G) (f : G → V) :
    average K (fun g => f (h * g)) = average K f := by
  unfold average
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft h) f

theorem linear_average (A : V →ₗ[K] W) (f : G → V) :
    A (average K f) = average K (fun g => A (f g)) := by
  simp [average, map_sum]

/-- An affine map commutes with the group average (needs `|G|` invertible, since the
weights `1/|G|` must sum to one). -/
theorem affine_average (hG : (Fintype.card G : K) ≠ 0) (f : V →ᵃ[K] W) (z : G → V) :
    f (average K z) = average K (fun g => f (z g)) := by
  have key : ∀ x, f x = f.linear x + f 0 := fun x => by simpa using f.map_vadd 0 x
  calc f (average K z) = f.linear (average K z) + f 0 := key _
    _ = average K (fun g => f.linear (z g)) + average K (fun _ : G => f 0) := by
        rw [average_const hG, linear_average]
    _ = average K (fun g => f.linear (z g) + f 0) := (average_add _ _).symm
    _ = average K (fun g => f (z g)) := by
        congr 1
        funext g
        exact (key (z g)).symm

end Average

/-! ## 1. ExactLinear -/

section ExactLinear

variable {G : Type*} [Group G] [Fintype G]
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The Reynolds average of a vector is fixed by every group element. -/
theorem average_orbit_fixed (ρ : G → V →ₗ[K] V)
    (hmul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v)) (v : V) (h : G) :
    ρ h (average K (fun g => ρ g v)) = average K (fun g => ρ g v) := by
  rw [linear_average]
  simp_rw [← hmul]
  exact average_mulLeft h (fun g => ρ g v)

omit [Group G] in
/-- The Reynolds operator fixes invariant vectors (so it is a projection onto them). -/
theorem average_orbit_of_invariant (hG : (Fintype.card G : K) ≠ 0) (ρ : G → V →ₗ[K] V)
    (u : V) (hu : ∀ g, ρ g u = u) : average K (fun g => ρ g u) = u := by
  simp_rw [hu]
  exact average_const hG u

/-- **ExactLinear.** `|G|` invertible in `K`, `A` equivariant, `b` invariant:
a solution of `A v = b` gives a G-invariant solution (its Reynolds average). -/
theorem exists_invariant_solution (ρV : G → V →ₗ[K] V) (ρW : G → W →ₗ[K] W)
    (hmul : ∀ g h v, ρV (g * h) v = ρV g (ρV h v))
    (hG : (Fintype.card G : K) ≠ 0)
    (A : V →ₗ[K] W) (hA : ∀ g v, A (ρV g v) = ρW g (A v))
    (b : W) (hb : ∀ g, ρW g b = b) :
    (∃ v, A v = b) → ∃ u, (∀ g, ρV g u = u) ∧ A u = b := by
  rintro ⟨v, hv⟩
  refine ⟨average K (fun g => ρV g v), average_orbit_fixed ρV hmul v, ?_⟩
  rw [linear_average]
  simp_rw [hA, hv, hb]
  exact average_const hG b

/-- ExactLinear as an equivalence: both "found" and "none" transfer. -/
theorem exists_solution_iff_invariant (ρV : G → V →ₗ[K] V) (ρW : G → W →ₗ[K] W)
    (hmul : ∀ g h v, ρV (g * h) v = ρV g (ρV h v))
    (hG : (Fintype.card G : K) ≠ 0)
    (A : V →ₗ[K] W) (hA : ∀ g v, A (ρV g v) = ρW g (A v))
    (b : W) (hb : ∀ g, ρW g b = b) :
    (∃ v, A v = b) ↔ ∃ u, (∀ g, ρV g u = u) ∧ A u = b :=
  ⟨exists_invariant_solution ρV ρW hmul hG A hA b hb, fun ⟨u, _, hu⟩ => ⟨u, hu⟩⟩

/-- The same statement for Mathlib's `Representation`. -/
theorem exists_invariant_solution_rep (ρV : Representation K G V) (ρW : Representation K G W)
    (hG : (Fintype.card G : K) ≠ 0)
    (A : V →ₗ[K] W) (hA : ∀ g v, A (ρV g v) = ρW g (A v))
    (b : W) (hb : ∀ g, ρW g b = b) :
    (∃ v, A v = b) → ∃ u, (∀ g, ρV g u = u) ∧ A u = b :=
  exists_invariant_solution (fun g => ρV g) (fun g => ρW g)
    (fun g h v => by rw [map_mul]; rfl) hG A hA b hb

omit [Group G] in
/-- Over `ZMod 2`, `|G|` is invertible exactly when it is odd. -/
theorem card_ne_zero_zmod_two_of_odd (hodd : Odd (Fintype.card G)) :
    (Fintype.card G : ZMod 2) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]
  exact hodd

/-- **Corollary (characteristic 2, odd order).** -/
theorem exists_invariant_solution_zmod_two {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (ρV : G → V →ₗ[ZMod 2] V) (ρW : G → W →ₗ[ZMod 2] W)
    (hmul : ∀ g h v, ρV (g * h) v = ρV g (ρV h v))
    (hodd : Odd (Fintype.card G))
    (A : V →ₗ[ZMod 2] W) (hA : ∀ g v, A (ρV g v) = ρW g (A v))
    (b : W) (hb : ∀ g, ρW g b = b) :
    (∃ v, A v = b) ↔ ∃ u, (∀ g, ρV g u = u) ∧ A u = b :=
  exists_solution_iff_invariant ρV ρW hmul (card_ne_zero_zmod_two_of_odd hodd) A hA b hb

/-- **Affine form** (the statement cited in the M6 note): a nonempty G-stable affine
subspace contains a G-fixed point when `|G|` is invertible. -/
theorem exists_fixed_point_affineSubspace (ρ : G → V →ᵃ[K] V)
    (hmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (hG : (Fintype.card G : K) ≠ 0)
    (S : AffineSubspace K V) (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S)
    {a : V} (ha : a ∈ S) :
    ∃ x ∈ S, ∀ g, ρ g x = x := by
  refine ⟨average K (fun g => ρ g a), ?_, fun h => ?_⟩
  · have hdir : average K (fun g => ρ g a - a) ∈ S.direction := by
      unfold average
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
      rw [← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction (hS g a ha) ha
    have heq : average K (fun g => ρ g a) = average K (fun g => ρ g a - a) +ᵥ a := by
      rw [average_sub, average_const hG, vadd_eq_add, sub_add_cancel]
    rw [heq]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir ha
  · rw [affine_average hG]
    simp_rw [← hmul]
    exact average_mulLeft h (fun g => ρ g a)

/-! ### Planted false statement for ExactLinear (its negation, proved)

Dropping `(card G : K) ≠ 0` breaks the theorem.  Counterexample over `ZMod 2`:
`G = Perm (Fin 2)` (order 2) swaps the two coordinates of `V = Fin 2 → ZMod 2`,
`A x = x 0 + x 1`, `W = ZMod 2` with the trivial action, `b = 1`.
`A (1, 0) = 1`, but every invariant `u` has `u 0 = u 1`, so `A u = 0`.
(The order-2 version of "even-order averaging kills ℓ(1)". ) -/

/-- The statement with the invertibility hypothesis removed. -/
def InvariantSolutionPrincipleNoCard (K : Type) [Field K] : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V W : Type) [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (ρV : G → V →ₗ[K] V) (ρW : G → W →ₗ[K] W),
    (∀ g h v, ρV (g * h) v = ρV g (ρV h v)) →
    ∀ (A : V →ₗ[K] W), (∀ g v, A (ρV g v) = ρW g (A v)) →
    ∀ (b : W), (∀ g, ρW g b = b) →
    (∃ v, A v = b) → ∃ u, (∀ g, ρV g u = u) ∧ A u = b

/-- Coordinate permutation `x ↦ x ∘ σ⁻¹`. -/
def permAct (σ : Equiv.Perm (Fin 2)) : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) σ.symm

theorem permAct_apply (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ZMod 2) (i : Fin 2) :
    permAct σ x i = x (σ.symm i) := rfl

/-- Sum of the two coordinates. -/
def sumCoords : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_add]

/-- The trivial action on `ZMod 2`. -/
def trivAct (_ : Equiv.Perm (Fin 2)) : ZMod 2 →ₗ[ZMod 2] ZMod 2 := LinearMap.id

theorem card_perm_fin_two : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

theorem invariantSolutionPrincipleNoCard_false :
    ¬ InvariantSolutionPrincipleNoCard (ZMod 2) := by
  intro hP
  have hmul : ∀ (g h : Equiv.Perm (Fin 2)) v, permAct (g * h) v = permAct g (permAct h v) := by
    intro g h v; funext i; rfl
  have hA : ∀ (g : Equiv.Perm (Fin 2)) v,
      sumCoords (permAct g v) = trivAct g (sumCoords v) := by
    intro g v
    exact Equiv.sum_comp g.symm v
  obtain ⟨u, hu, hAu⟩ := hP (Equiv.Perm (Fin 2)) (Fin 2 → ZMod 2) (ZMod 2) permAct
    trivAct hmul sumCoords hA 1 (fun _ => rfl)
    ⟨fun i => if i = 0 then 1 else 0, by simp [sumCoords]⟩
  have h01 : u 1 = u 0 := by
    have := congrFun (hu (Equiv.swap 0 1)) 0
    simpa [permAct_apply] using this
  have : sumCoords u = u 0 + u 1 := Fin.sum_univ_two u
  rw [this, h01] at hAu
  generalize u 0 = a at hAu
  fin_cases a <;> revert hAu <;> decide

/-- The counterexample group has even order, as the theorem requires. -/
theorem card_perm_fin_two_eq_zero : (Fintype.card (Equiv.Perm (Fin 2)) : ZMod 2) = 0 := by
  rw [card_perm_fin_two]; rfl

end ExactLinear

/-! ## 2. ExactConvex

Gatermann and Parrilo (2004): for a G-invariant SDP the feasible set is convex and
G-stable, so averaging any feasible point gives a G-fixed feasible point; feasibility can
be decided on the fixed-point subspace.  Below: the abstract convex statement.  The SDP
instance itself is not formalised here. -/

section ExactConvex

variable {G : Type*} [Group G] [Fintype G]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem card_ne_zero_real : (Fintype.card G : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- **ExactConvex.**  A nonempty convex set stable under a finite group of affine maps has
a G-fixed point: the group average of any of its points. -/
theorem exists_fixed_point_convex (ρ : G → V →ᵃ[ℝ] V)
    (hmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    {C : Set V} (hC : Convex ℝ C) (hS : ∀ g, ∀ x ∈ C, ρ g x ∈ C)
    {c : V} (hc : c ∈ C) :
    ∃ x ∈ C, ∀ g, ρ g x = x := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := card_ne_zero_real
  refine ⟨average ℝ (fun g => ρ g c), ?_, fun h => ?_⟩
  · unfold average
    rw [Finset.smul_sum]
    refine hC.sum_mem (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
      (fun g _ => hS g c hc)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hG]
  · rw [affine_average hG]
    simp_rw [← hmul]
    exact average_mulLeft h (fun g => ρ g c)

/-- ExactConvex as an equivalence: the convex set is nonempty iff it has a fixed point. -/
theorem nonempty_iff_fixed_point_convex (ρ : G → V →ᵃ[ℝ] V)
    (hmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    {C : Set V} (hC : Convex ℝ C) (hS : ∀ g, ∀ x ∈ C, ρ g x ∈ C) :
    C.Nonempty ↔ ∃ x ∈ C, ∀ g, ρ g x = x :=
  ⟨fun ⟨_, hc⟩ => exists_fixed_point_convex ρ hmul hC hS hc, fun ⟨x, hx, _⟩ => ⟨x, hx⟩⟩

/-! ### Planted false statement for ExactConvex (its negation, proved)

Dropping convexity breaks it: `C = {-1, 1} ⊆ ℝ`, `G = Perm (Fin 2)` acting by
`x ↦ sign σ * x`.  `C` is stable and nonempty; the only fixed point of `x ↦ -x` is `0 ∉ C`. -/

def FixedPointPrincipleNoConvexity : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G → ℝ →ᵃ[ℝ] ℝ),
    (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) →
    ∀ (C : Set ℝ), (∀ g, ∀ x ∈ C, ρ g x ∈ C) → C.Nonempty →
    ∃ x ∈ C, ∀ g, ρ g x = x

/-- `x ↦ sign σ * x` as an affine map. -/
def signAct (σ : Equiv.Perm (Fin 2)) : ℝ →ᵃ[ℝ] ℝ :=
  ((((Equiv.Perm.sign σ : ℤ) : ℝ)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap

theorem signAct_apply (σ : Equiv.Perm (Fin 2)) (x : ℝ) :
    signAct σ x = ((Equiv.Perm.sign σ : ℤ) : ℝ) * x := rfl

theorem fixedPointPrincipleNoConvexity_false : ¬ FixedPointPrincipleNoConvexity := by
  intro hP
  have hmul : ∀ (g h : Equiv.Perm (Fin 2)) x, signAct (g * h) x = signAct g (signAct h x) := by
    intro g h x
    simp only [signAct_apply, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    ring
  have hS : ∀ (g : Equiv.Perm (Fin 2)), ∀ x ∈ ({-1, 1} : Set ℝ), signAct g x ∈ ({-1, 1} : Set ℝ) := by
    intro g x hx
    rw [signAct_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;>
      rcases hx with rfl | rfl <;> simp [h]
  obtain ⟨x, hx, hfix⟩ := hP (Equiv.Perm (Fin 2)) signAct hmul {-1, 1} hS ⟨1, by simp⟩
  have h := hfix (Equiv.swap 0 1)
  rw [signAct_apply, Equiv.Perm.sign_swap (by decide)] at h
  rcases hx with rfl | rfl <;> norm_num at h

end ExactConvex

/-! ## 3. FindsOnly -/

section FindsOnly

/-- **FindsOnly (soundness).**  A witness found in a restricted space `X ⊆ S` is a witness
in `S`.  (In practice the found object is also re-checked at full size.) -/
theorem findsOnly_sound {α : Type*} {X S : Set α} (hXS : X ⊆ S) (Q : α → Prop) :
    (∃ x ∈ X, Q x) → ∃ x ∈ S, Q x :=
  fun ⟨x, hx, hq⟩ => ⟨x, hXS hx, hq⟩

/-- **FindsOnly (no completeness).**  Finding nothing in `X` says nothing about `S`. -/
theorem findsOnly_not_complete :
    ∃ (S X : Set ℕ) (Q : ℕ → Prop), X ⊆ S ∧ (∃ x ∈ S, Q x) ∧ ¬ ∃ x ∈ X, Q x :=
  ⟨Set.univ, ∅, fun _ => True, Set.empty_subset _, ⟨0, trivial, trivial⟩, by simp⟩

/-- The converse principle, as a statement. -/
def FindsOnlyConverse : Prop :=
  ∀ (S X : Set ℕ) (Q : ℕ → Prop), X ⊆ S → (∃ x ∈ S, Q x) → ∃ x ∈ X, Q x

theorem findsOnlyConverse_false : ¬ FindsOnlyConverse := by
  intro h
  obtain ⟨S, X, Q, hXS, hS, hX⟩ := findsOnly_not_complete
  exact hX (h S X Q hXS hS)

end FindsOnly

/-! ## 4. Guarantee labels -/

section Guarantee

/-- The label a reduction certificate carries. -/
inductive Guarantee
  | exact
  | findsOnly
  | unverified
  deriving DecidableEq, Repr

/-- What a restricted search may be reported as, for the full problem. -/
inductive Conclusion
  | found       -- "a witness exists in the full space"
  | impossible  -- "no witness exists in the full space"
  deriving DecidableEq, Repr

open Guarantee Conclusion

/-- Which conclusions each label licenses. -/
def licenses : Guarantee → Conclusion → Bool
  | exact, _ => true
  | findsOnly, found => true
  | findsOnly, impossible => false
  | unverified, _ => false

/-- What a certificate with label `g` promises about restricted space `X`, full space `S`
and property `Q`. -/
def Promise {α : Type*} : Guarantee → Set α → Set α → (α → Prop) → Prop
  | exact, S, X, Q => (∃ x ∈ X, Q x) ↔ ∃ x ∈ S, Q x
  | findsOnly, S, X, _ => X ⊆ S
  | unverified, _, _, _ => True

/-- What it means for a conclusion drawn from the restricted search to be correct. -/
def Valid {α : Type*} : Conclusion → Set α → Set α → (α → Prop) → Prop
  | found, S, X, Q => (∃ x ∈ X, Q x) → ∃ x ∈ S, Q x
  | impossible, S, X, Q => (¬ ∃ x ∈ X, Q x) → ¬ ∃ x ∈ S, Q x

/-- **FindsOnly never licenses "impossible".** -/
theorem findsOnly_not_licenses_impossible : licenses findsOnly impossible = false := rfl

/-- Only `Exact` licenses "impossible". -/
theorem licenses_impossible_iff (g : Guarantee) : licenses g impossible = true ↔ g = exact := by
  cases g <;> decide

/-- `Unverified` licenses nothing. -/
theorem unverified_licenses_nothing (c : Conclusion) : licenses unverified c = false := by
  cases c <;> rfl

/-- **Every license is sound under its label's promise.** -/
theorem licenses_sound {α : Type*} (g : Guarantee) (c : Conclusion) (S X : Set α) (Q : α → Prop)
    (hl : licenses g c = true) (hp : Promise g S X Q) : Valid c S X Q := by
  cases g <;> cases c <;> simp [licenses] at hl
  · exact fun h => hp.mp h
  · exact fun h h' => h (hp.mpr h')
  · exact findsOnly_sound hp Q

/-- Licensing "impossible" under the FindsOnly promise would be unsound. -/
theorem findsOnly_promise_not_impossible :
    ¬ ∀ (S X : Set ℕ) (Q : ℕ → Prop), Promise findsOnly S X Q → Valid impossible S X Q := by
  intro h
  obtain ⟨S, X, Q, hXS, hS, hX⟩ := findsOnly_not_complete
  exact h S X Q hXS hX hS

/-- Licensing "found" under the Unverified promise would be unsound. -/
theorem unverified_promise_not_found :
    ¬ ∀ (S X : Set ℕ) (Q : ℕ → Prop), Promise unverified S X Q → Valid found S X Q := by
  intro h
  obtain ⟨x, hx, -⟩ := h ∅ Set.univ (fun _ => True) trivial ⟨0, trivial, trivial⟩
  exact hx

/-- ExactLinear meets the `Exact` promise (restricted space = invariant vectors). -/
theorem exactLinear_promise {G K V W : Type*} [Group G] [Fintype G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρV : G → V →ₗ[K] V) (ρW : G → W →ₗ[K] W)
    (hmul : ∀ g h v, ρV (g * h) v = ρV g (ρV h v))
    (hG : (Fintype.card G : K) ≠ 0)
    (A : V →ₗ[K] W) (hA : ∀ g v, A (ρV g v) = ρW g (A v))
    (b : W) (hb : ∀ g, ρW g b = b) :
    Promise exact Set.univ {u | ∀ g, ρV g u = u} (fun v => A v = b) := by
  simp only [Promise, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  exact (exists_solution_iff_invariant ρV ρW hmul hG A hA b hb).symm

/-- ExactConvex meets the `Exact` promise (restricted space = fixed points in `C`). -/
theorem exactConvex_promise {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]
    (ρ : G → V →ᵃ[ℝ] V) (hmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    {C : Set V} (hC : Convex ℝ C) (hS : ∀ g, ∀ x ∈ C, ρ g x ∈ C) :
    Promise exact C {x | ∀ g, ρ g x = x} (fun x => x ∈ C) := by
  simp only [Promise, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, -, hx⟩; exact ⟨x, hx, hx⟩
  · rintro ⟨x, hx, -⟩
    obtain ⟨y, hy, hfix⟩ := exists_fixed_point_convex ρ hmul hC hS hx
    exact ⟨y, hfix, hy⟩

end Guarantee

end CertifiedReductions

#print axioms CertifiedReductions.average_const
#print axioms CertifiedReductions.average_add
#print axioms CertifiedReductions.average_sub
#print axioms CertifiedReductions.average_mulLeft
#print axioms CertifiedReductions.linear_average
#print axioms CertifiedReductions.affine_average
#print axioms CertifiedReductions.average_orbit_fixed
#print axioms CertifiedReductions.average_orbit_of_invariant
#print axioms CertifiedReductions.exists_invariant_solution
#print axioms CertifiedReductions.exists_solution_iff_invariant
#print axioms CertifiedReductions.exists_invariant_solution_rep
#print axioms CertifiedReductions.card_ne_zero_zmod_two_of_odd
#print axioms CertifiedReductions.exists_invariant_solution_zmod_two
#print axioms CertifiedReductions.exists_fixed_point_affineSubspace
#print axioms CertifiedReductions.permAct_apply
#print axioms CertifiedReductions.card_perm_fin_two
#print axioms CertifiedReductions.invariantSolutionPrincipleNoCard_false
#print axioms CertifiedReductions.card_perm_fin_two_eq_zero
#print axioms CertifiedReductions.card_ne_zero_real
#print axioms CertifiedReductions.exists_fixed_point_convex
#print axioms CertifiedReductions.nonempty_iff_fixed_point_convex
#print axioms CertifiedReductions.signAct_apply
#print axioms CertifiedReductions.fixedPointPrincipleNoConvexity_false
#print axioms CertifiedReductions.findsOnly_sound
#print axioms CertifiedReductions.findsOnly_not_complete
#print axioms CertifiedReductions.findsOnlyConverse_false
#print axioms CertifiedReductions.findsOnly_not_licenses_impossible
#print axioms CertifiedReductions.licenses_impossible_iff
#print axioms CertifiedReductions.unverified_licenses_nothing
#print axioms CertifiedReductions.licenses_sound
#print axioms CertifiedReductions.findsOnly_promise_not_impossible
#print axioms CertifiedReductions.unverified_promise_not_found
#print axioms CertifiedReductions.exactLinear_promise
#print axioms CertifiedReductions.exactConvex_promise
