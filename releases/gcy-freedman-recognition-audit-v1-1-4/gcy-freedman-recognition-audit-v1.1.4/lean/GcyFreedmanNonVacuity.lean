import Mathlib.Geometry.Manifold.PoincareConjecture
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.Basic
import OAI.GeometricTopology.SphereRecognition.SmoothSphere
import OAI.Yamabe.ExoticSphere

namespace GcyFreedmanNonVacuity

open scoped Manifold ContDiff ContinuousMap

/-- Pure-Mathlib statement matching `GcyFreedmanWrapper.GcySmoothTopPoincareFour`. -/
def GcySmoothTopPoincareFour : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M],
    Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

theorem gcy_smooth_top_poincare_4 : GcySmoothTopPoincareFour := by
  intro M _ _ _ _ _ heq
  exact OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy heq

/-! ## Witness 1: Standard `S⁴` (pure Mathlib) with identity and antipodal homotopy equivalences -/

abbrev StdS4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1

theorem witness1_sphere4_refl_wrapper :
    Nonempty (StdS4 ≃ₜ StdS4) :=
  gcy_smooth_top_poincare_4 StdS4 ⟨ContinuousMap.HomotopyEquiv.refl StdS4⟩

theorem witness1_sphere4_refl_oai :
    Nonempty (OAI.Yamabe.Sphere4 ≃ₜ OAI.Yamabe.Sphere4) :=
  OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy
    ⟨ContinuousMap.HomotopyEquiv.refl OAI.Yamabe.Sphere4⟩

/-- Nontrivial self-homeomorphism (hence nontrivial self-homotopy equivalence) of `S⁴`:
antipodal negation `x ↦ -x`. -/
noncomputable def antipodalS4 : StdS4 ≃ₜ StdS4 where
  toFun x := ⟨-x.1, by simp [mem_sphere_zero_iff_norm.mp x.2]⟩
  invFun x := ⟨-x.1, by simp [mem_sphere_zero_iff_norm.mp x.2]⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk
    (fun x => by simp [mem_sphere_zero_iff_norm.mp x.2])
  continuous_invFun := continuous_subtype_val.neg.subtype_mk
    (fun x => by simp [mem_sphere_zero_iff_norm.mp x.2])

theorem antipodalS4_nontrivial : antipodalS4 ≠ Homeomorph.refl StdS4 := by
  intro h
  let p : StdS4 := ⟨PiLp.single 2 (0 : Fin 5) (1 : ℝ), by
    simp [PiLp.norm_single]⟩
  have hp : antipodalS4 p = p := congrFun (congrArg DFunLike.coe h) p
  have hneg : -p.1 = p.1 := by simpa [antipodalS4] using congrArg Subtype.val hp
  have hzero : p.1 = 0 := by
    have h2 : (2 : ℝ) • p.1 = 0 := by
      rw [two_smul]
      calc p.1 + p.1 = -p.1 + p.1 := by rw [hneg]
      _ = 0 := neg_add_cancel p.1
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

theorem witness1_sphere4_antipodal_wrapper :
    Nonempty (StdS4 ≃ₜ StdS4) :=
  gcy_smooth_top_poincare_4 StdS4 ⟨antipodalS4.toHomotopyEquiv⟩

theorem witness1_sphere4_antipodal_oai :
    Nonempty (OAI.Yamabe.Sphere4 ≃ₜ OAI.Yamabe.Sphere4) :=
  OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy
    ⟨antipodalS4.toHomotopyEquiv⟩

/-! ## Witness 2: Independent pure-Mathlib closed smooth 4-manifold `S² × S²` (zero `OAI`)

Note: `S² × S²` is NOT homotopy equivalent to `S⁴` (`H₂(S² × S²) ≅ ℤ² ≠ 0`); its role here
is proving that the full 5-typeclass closed smooth 4-manifold hypothesis bundle
(`[TopologicalSpace] [T2Space] [CompactSpace] [ChartedSpace (EuclideanSpace ℝ (Fin 4))] [IsManifold (𝓡 4) ∞]`)
is genuinely inhabited by a concrete second smooth 4-manifold constructed purely from Mathlib. -/

abbrev StdS2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

noncomputable def e2ProdLinearEquivE4 : (E2 × E2) ≃ₗ[ℝ] E4 where
  toFun p := WithLp.toLp 2 (fun i : Fin 4 =>
    if h : i.1 < 2 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 2, by omega⟩)
  invFun q :=
    (WithLp.toLp 2 (fun i : Fin 2 => q ⟨i.1, by omega⟩),
     WithLp.toLp 2 (fun i : Fin 2 => q ⟨i.1 + 2, by omega⟩))
  map_add' p₁ p₂ := by
    ext i
    fin_cases i <;> simp
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    ext i
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  right_inv q := by
    ext i
    fin_cases i <;> simp

noncomputable def e2ProdEquivE4 : (E2 × E2) ≃L[ℝ] E4 :=
  e2ProdLinearEquivE4.toContinuousLinearEquiv

theorem witness2_pure_mathlib_S2_prod_S2_manifold_bundle :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) (_ : IsManifold (𝓡 4) ∞ X),
      Nonempty (X ≃ₜ (StdS2 × StdS2)) := by
  let h : OpenPartialHomeomorph (ModelProd E2 E2) E4 :=
    { e2ProdEquivE4.toHomeomorph.toOpenPartialHomeomorph with }
  let cs : ChartedSpace E4 (StdS2 × StdS2) :=
    { atlas := (fun c : OpenPartialHomeomorph (StdS2 × StdS2) (ModelProd E2 E2) => c.trans h) ''
        atlas (ModelProd E2 E2) (StdS2 × StdS2)
      chartAt x := (chartAt (ModelProd E2 E2) x).trans h
      mem_chart_source x := ⟨ChartedSpace.mem_chart_source x, by simp [h]⟩
      chart_mem_atlas x := ⟨chartAt (ModelProd E2 E2) x, ChartedSpace.chart_mem_atlas x, rfl⟩ }
  have hProd : IsManifold ((𝓡 2).prod (𝓡 2)) ∞ (StdS2 × StdS2) :=
    IsManifold.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  have hMan : @IsManifold ℝ _ E4 _ _ E4 _ (𝓡 4) ∞ (StdS2 × StdS2) _ cs := by
    refine @isManifold_of_contDiffOn ℝ _ E4 _ _ E4 _ (𝓡 4) ∞ (StdS2 × StdS2) _ cs ?_
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    let I2 := (𝓡 2).prod (𝓡 2)
    have hcomp := (contDiffGroupoid ∞ I2).compatible hc₁ hc₂
    have hcd : ContDiffOn ℝ ∞ (⇑I2 ∘ ⇑(c₁.symm ≫ₕ c₂) ∘ ⇑I2.symm)
        (I2.symm ⁻¹' (c₁.symm ≫ₕ c₂).source ∩ Set.range I2) :=
      hcomp.1
    have hfun : Set.EqOn (⇑(𝓡 4) ∘ ⇑((c₁.trans h).symm ≫ₕ (c₂.trans h)) ∘ ⇑(𝓡 4).symm)
        (fun y : E4 => e2ProdEquivE4 ((⇑I2 ∘ ⇑(c₁.symm ≫ₕ c₂) ∘ ⇑I2.symm) (e2ProdEquivE4.symm y)))
        ((𝓡 4).symm ⁻¹' ((c₁.trans h).symm ≫ₕ (c₂.trans h)).source ∩ Set.range (𝓡 4)) := by
      intro y _
      simp [h, I2, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, Function.comp]
      try rfl
    have hmaps : Set.MapsTo (fun y : E4 => e2ProdEquivE4.symm y)
        ((𝓡 4).symm ⁻¹' ((c₁.trans h).symm ≫ₕ (c₂.trans h)).source ∩ Set.range (𝓡 4))
        (I2.symm ⁻¹' (c₁.symm ≫ₕ c₂).source ∩ Set.range I2) := by
      intro y hy
      have hy1 : y ∈ ((c₁.trans h).symm ≫ₕ (c₂.trans h)).source := by simpa using hy.1
      refine ⟨?_, ⟨e2ProdEquivE4.symm y, rfl⟩⟩
      simpa [h, I2, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using hy1
    exact ((e2ProdEquivE4.contDiff.contDiffOn).comp
      (hcd.comp (e2ProdEquivE4.symm.contDiff.contDiffOn) hmaps) (Set.mapsTo_univ _ _)).congr hfun
  exact ⟨StdS2 × StdS2, inferInstance, inferInstance, inferInstance, cs, hMan,
    ⟨Homeomorph.refl _⟩⟩

/-! ## Witness 3: `OAI.Yamabe.exotic_four_sphere_exists` -/

theorem witness3_exotic_four_sphere_instantiation :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M) (_ : IsManifold (𝓡 4) ∞ M),
      Nonempty (M ≃ₜ OAI.Yamabe.Sphere4) ∧
        ¬ Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ OAI.Yamabe.Sphere4) := by
  obtain ⟨M, t, c, hm, ⟨e⟩, hd⟩ := OAI.Yamabe.exotic_four_sphere_exists
  let _ : T2Space M := e.symm.t2Space
  let _ : CompactSpace M := e.symm.compactSpace
  refine ⟨M, t, inferInstance, inferInstance, c, hm, ?_, hd⟩
  exact gcy_smooth_top_poincare_4 M ⟨e.toHomotopyEquiv⟩

#print axioms GcyFreedmanNonVacuity.gcy_smooth_top_poincare_4
#print axioms GcyFreedmanNonVacuity.witness1_sphere4_refl_wrapper
#print axioms GcyFreedmanNonVacuity.witness1_sphere4_refl_oai
#print axioms GcyFreedmanNonVacuity.antipodalS4_nontrivial
#print axioms GcyFreedmanNonVacuity.witness1_sphere4_antipodal_wrapper
#print axioms GcyFreedmanNonVacuity.witness1_sphere4_antipodal_oai
#print axioms GcyFreedmanNonVacuity.witness2_pure_mathlib_S2_prod_S2_manifold_bundle
#print axioms GcyFreedmanNonVacuity.witness3_exotic_four_sphere_instantiation

end GcyFreedmanNonVacuity
