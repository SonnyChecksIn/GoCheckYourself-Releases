import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.GeometricTopology.InvarianceOfDomain.Embeddings
import OAI.GeometricTopology.Schoenflies.Recognition
import OAI.Analysis.Sard.CriticalValues
import OAI.AlgebraicTopology.VanKampen.UniversalProperty
import OAI.Yamabe.Uhlenbeck.Compactness
import OAI.DifferentialTopology.MorseLemma
import OAI.Analysis.Fredholm.CompactOperators
import OAI.Analysis.Fredholm.IndexAlgebra
import OAI.Yamabe.Dirac.Weitzenbock
import OAI.AlgebraicTopology.AugmentedSingular.Excision
import OAI.GeometricTopology.Shrinking.BingCriterion
import OAI.GeometricTopology.SphereRecognition.EulerCharacteristic

namespace C6NonVacuityF381

open Set Function Topology Filter Metric MeasureTheory
open scoped Manifold ContDiff unitInterval

/-! ## 1. Invariance of Domain (`open_eqdim`) — concrete non-identity scaling witness -/
theorem witness_invariance_of_domain :
    IsOpen ((fun x : EuclideanSpace ℝ (Fin 2) => (2 : ℝ) • x) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl ?_ ?_ Metric.isOpen_ball
  · exact (continuous_const_smul (2 : ℝ)).continuousOn
  · intro x _ y _ hxy
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0) hxy

/-! ## 2. Morse–Sard (`measure_criticalValues`) — concrete smooth quadratic witness -/
theorem witness_sard_quadratic :
    (volume : Measure ℝ)
      ((fun x : ℝ => x ^ 2) '' (Set.univ ∩ {x | ¬ Function.Surjective ⇑(fderiv ℝ (fun t : ℝ => t ^ 2) x)})) = 0 := by
  refine OAI.Analysis.Sard.measure_criticalValues (volume : Measure ℝ) (fun x : ℝ => x ^ 2) Set.univ isOpen_univ ?_
  intro x _
  exact ((contDiff_id.pow 2).contDiffAt)

/-! ## 3. Hadamard's Lemma (`hadamard_lemma`) — concrete smooth function `x ↦ x^2 + x` -/
theorem witness_hadamard :
    ∃ g : ℝ → ℝ →L[ℝ] ℝ,
      (∀ z : ℝ, OAI.DifferentialTopology.SmoothAt g z) ∧
      g 0 = OAI.DifferentialTopology.differential (fun x : ℝ => x ^ 2 + x) 0 ∧
      ∀ z : ℝ, z ^ 2 + z = (0 ^ 2 + 0 : ℝ) + (g z) z := by
  refine OAI.DifferentialTopology.hadamard_lemma (E := ℝ) (F := ℝ) (f := fun x : ℝ => x ^ 2 + x) ?_
  intro z
  exact OAI.DifferentialTopology.smoothAt_iff.mpr
    (Filter.Eventually.of_forall fun _ => ((contDiff_id.pow 2).add contDiff_id).contDiffAt)

/-! ## 4. Morse Lemma (`SmoothAt.morse_lemma`) — concrete nondegenerate critical point at 0 -/
theorem witness_morse_lemma :
    ∃ (H : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (p : ℝ → ℝ),
      ContinuousLinearMap.IsInvertible H ∧
      (∀ u v : ℝ, (H u) v = (H v) u) ∧
      OAI.DifferentialTopology.LocalDiffeoAt p 0 ∧
      p 0 = 0 ∧
      (fun x : ℝ => x ^ 2) =ᶠ[nhds 0] fun x => (0 : ℝ) ^ 2 + (H (p x)) (p x) := by
  refine OAI.DifferentialTopology.SmoothAt.morse_lemma (E := ℝ) (f := fun x : ℝ => x ^ 2) ?_ ?_ ?_
  · exact OAI.DifferentialTopology.smoothAt_iff.mpr
      (Filter.Eventually.of_forall fun _ => (contDiff_id.pow 2).contDiffAt)
  · rw [OAI.DifferentialTopology.differential_eq_fderiv]
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) 0 (0 : ℝ) := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    simp [hd.hasFDerivAt.fderiv]
  · have hEq : OAI.DifferentialTopology.differential (fun x : ℝ => x ^ 2) =
        fun x : ℝ => (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
      ext x
      rw [OAI.DifferentialTopology.differential_eq_fderiv]
      have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      simp [hd.hasFDerivAt.fderiv, mul_comm, smul_eq_mul]
    rw [hEq]
    refine OAI.DifferentialTopology.LocalDiffeoAt.of_iso ?_ ?_
    · exact OAI.DifferentialTopology.smoothAt_iff.mpr
        (Filter.Eventually.of_forall fun _ =>
          (((contDiff_const.mul contDiff_id).smul contDiff_const).contDiffAt))
    · rw [OAI.DifferentialTopology.differential_eq_fderiv]
      have hs : HasDerivAt (fun x : ℝ => (2 * x : ℝ)) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
      have h2 := hs.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)
      rw [h2.fderiv]
      let e : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) :=
        { toFun := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ
          invFun := fun L => (2 : ℝ)⁻¹ * (L 1)
          map_add' := fun x y => ContinuousLinearMap.ext fun t => by simp [mul_add]; ring
          map_smul' := fun c x => ContinuousLinearMap.ext fun t => by simp; ring
          left_inv := fun x => by simp
          right_inv := fun L => ContinuousLinearMap.ext fun t => by
            have hx : L t = t * L 1 := by
              calc L t = L (t • (1 : ℝ)) := by simp
                _ = t * L 1 := by rw [L.map_smul, smul_eq_mul]
            simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
            rw [hx]
            ring
          continuous_toFun := (continuous_const.mul continuous_id).smul continuous_const
          continuous_invFun := continuous_const.mul (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous }
      refine ⟨e, ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun t => ?_⟩
      simp [e, mul_comm]

/-! ## 5. Atkinson / Fredholm (`isFredholm_of_parametrices` & `index_add_compact`) -/
theorem witness_fredholm_id :
    OAI.Analysis.Fredholm.IsFredholm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ∧
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) + 0).index =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).index := by
  have hF : OAI.Analysis.Fredholm.IsFredholm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    refine OAI.Analysis.Fredholm.isFredholm_of_parametrices
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ?_ ?_
    · simp only [ContinuousLinearMap.comp_id, sub_self]
      exact isCompactOperator_zero
    · simp only [ContinuousLinearMap.comp_id, sub_self]
      exact isCompactOperator_zero
  exact ⟨hF, OAI.Analysis.Fredholm.IsFredholm.index_add_compact hF isCompactOperator_zero⟩

/-! ## 6. Singular Excision (`excision`) — concrete ℝ open cover `{Iio 2, Ioi 0}` -/
theorem witness_excision_real :
    (OAI.AlgebraicTopology.AugmentedSingular.relativePushforward
      (k := ℤ) (⟨Subtype.val, continuous_subtype_val⟩ : C({x : ℝ // x < 2}, ℝ)) (Ioi (0 : ℝ))).QuasiIso := by
  refine OAI.AlgebraicTopology.AugmentedSingular.excision
    (⟨Subtype.val, continuous_subtype_val⟩ : C({x : ℝ // x < 2}, ℝ))
    IsEmbedding.subtypeVal ?_
  intro x _
  change x ∈ interior (Set.range (Subtype.val : {x : ℝ // x < 2} → ℝ)) ∪ interior (Ioi (0 : ℝ))
  have hr : Set.range (Subtype.val : {x : ℝ // x < 2} → ℝ) = Iio 2 := by
    ext t; simp
  rw [hr, isOpen_Iio.interior_eq, isOpen_Ioi.interior_eq]
  rcases lt_or_ge x 1 with h | h
  · exact Or.inl (show x < 2 from lt_trans h one_lt_two)
  · exact Or.inr (show (0 : ℝ) < x from lt_of_lt_of_le zero_lt_one h)

/-! ## 7. Bing Shrinking (`BingCondition.approximable`) — concrete compact metric space `[0, 1]` -/
theorem witness_bing_unit_interval :
    OAI.GeometricTopology.Shrinking.ApproximableByHomeomorphisms (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) ∅ := by
  refine OAI.GeometricTopology.Shrinking.BingCondition.approximable surjective_id continuous_id ?_
  intro ε hε
  refine ⟨Homeomorph.refl _, fun _ h => False.elim h, ?_, ?_⟩
  · intro x; simpa using hε
  · intro x y hxy; subst hxy; simpa using hε

/-! ## 8. Seifert–van Kampen (`StarCover.mapping`) — concrete `StarCover Unit Unit ℝ` -/
noncomputable def witnessStarCover : OAI.AlgebraicTopology.VanKampen.StarCover Unit Unit ℝ where
  U := Iio 2
  V _ := Ioi 0
  E _ _ := Ioo 0 2
  center := ⟨1, by simp⟩
  sideBasepoint _ := ⟨1, by simp⟩
  overlapBasepoint _ _ := ⟨1, by simp⟩
  overlap_subset_left _ _ x hx := hx.2
  overlap_subset_right _ _ x hx := hx.1
  common hxU hxV := ⟨(), hxV, hxU⟩
  cover x := by
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(), show (0 : ℝ) < x from lt_of_lt_of_le zero_lt_two h⟩
  disjoint_sides := fun i j hij => False.elim (hij (Subsingleton.elim i j))
  disjoint_overlaps _ := fun i j hij => False.elim (hij (Subsingleton.elim i j))
  openU := isOpen_Iio
  openV _ := isOpen_Ioi
  openE _ _ := isOpen_Ioo
  connU := isPathConnected_iff_pathConnectedSpace.mp ((convex_Iio (2 : ℝ)).isPathConnected ⟨1, by simp⟩)
  connV _ := isPathConnected_iff_pathConnectedSpace.mp ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1, by simp⟩)
  connE _ _ := isPathConnected_iff_pathConnectedSpace.mp ((convex_Ioo (0 : ℝ) 2).isPathConnected ⟨1, by simp⟩)
  preferred := ()
  leftPath _ _ := Quotient.mk _ (Path.refl _)
  rightPath _ _ := Quotient.mk _ (Path.refl _)

theorem witness_vankampen_real {G : Type} [Group G]
    (f : witnessStarCover.CenterGroup →* G)
    (g : ∀ i, witnessStarCover.SideGroup i →* G)
    (l : Unit → Unit → G)
    (h : witnessStarCover.Compatible f g l) :
    ∃! F : OAI.AlgebraicTopology.VanKampen.Loops ℝ witnessStarCover.basepoint →* G,
      F.comp witnessStarCover.fromU = f ∧
      (∀ i, F.comp (witnessStarCover.fromV i) = g i) ∧
      ∀ i j, F (witnessStarCover.stableLetter i j) = l i j :=
  witnessStarCover.mapping h

end C6NonVacuityF381
