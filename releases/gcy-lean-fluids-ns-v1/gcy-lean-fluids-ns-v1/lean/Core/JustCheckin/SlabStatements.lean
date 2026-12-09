                                             
                                                   
                                                         
                                                             
                                                                      
import JustCheckin.SlabDriftSupport
import JustCheckin.SlabModeSupport
import JustCheckin.SlabFourierLinearSupport
import JustCheckin.SlabReconstructedSupport
import JustCheckin.SlabSpatialSupport
import JustCheckin.SlabTensorDifferentialSupport
import JustCheckin.SlabAdvectionSupport
import JustCheckin.SlabResidualSupport
import JustCheckin.SlabTimeIntegralSupport
import JustCheckin.SlabClosedSeries
import JustCheckin.SlabClosedFamily
import JustCheckin.SlabPressureOperator
import JustCheckin.SlabPressureSeries
import JustCheckin.SlabTimeCoefficientSupport
import JustCheckin.SlabSliceSupport
import JustCheckin.SlabScalarSeriesSupport
import JustCheckin.SlabPressureGradientSupport
import JustCheckin.SlabPressureJetSupport
import JustCheckin.SlabForcePathSupport

import JustCheckin.EscapeReplayEnergy
import JustCheckin.EscapeReplayGlobal
import JustCheckin.EscapeReplayGlue
import JustCheckin.EscapeReplayQuant
import JustCheckin.EscapeReplaySmooth
import JustCheckin.EscapeReplayTransport

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff Topology
namespace JustCheckin.A3
open JustCheckin Statement
attribute [local instance] Classical.propDecidable

                                                                                           
theorem physical_coefficient_bridge (v : Space → Space) (k : Frequency) :
    Statement.fourierCoefficient v k =
      A2.coefficient (fun x => Statement.complexify (v (coordinates.symm x))) k := by
  unfold Statement.fourierCoefficient A2.coefficient Statement.cube A2.cube
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have he : -(2 * (Real.pi : ℂ) * Complex.I) *
      (∑ j : Fin 3, (k j : ℂ) * (x j : ℂ)) =
      (A2.phase (-k) x : ℂ) * Complex.I := by
    simp [A2.phase, Fin.sum_univ_succ]
    <;> push_cast
    <;> ring
  exact congrArg (fun c : ℂ => Complex.exp c • Statement.complexify (v (coordinates.symm x))) he

                                                                                          
theorem smooth_initial_coefficients (v0 : Space → Space) (hv0 : SmoothDatum v0) :
    ∃ u0 : H3Vec, GoodCoefficients u0 ∧ A2.rapid u0 ∧ dataMatch v0 u0 := by
  exact smooth_initial_core v0 hv0

                                                                                            
theorem smooth_force_coefficients (T : ℝ) (hT : 0 < T) (h : Velocity) (hh : SlabForce T h) :
    ∀ n m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Summable (fun k => lambda k^m * ‖projectedCoefficient ((slabTimePartial T)^[n] h) t k‖) ∧
      (∑' k, lambda k^m * ‖projectedCoefficient ((slabTimePartial T)^[n] h) t k‖) ≤ C := by
  exact smooth_force_core T hT h hh

                                                                                        
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem physical_force_path (T : ℝ) (hT : 0 < T) (h : Velocity) (hh : SlabForce T h)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ t ∈ Icc (0 : ℝ) T, hnorm 3 h t ≤ K) :
    ∃ H : A1.Path T, A1.GoodPath H ∧ forceMatch h H ∧ ‖H‖ ≤ K := by
  classical
  choose u hu using fun t : Icc (0 : ℝ) T => ForcePathSupport.slice_model T h hh.smooth hh.periodic t
  let V : Icc (0 : ℝ) T → H3Vec := fun t => lerayH3 (u t)
  have hmatch (t : Icc (0 : ℝ) T) (k : Frequency) :
      physicalCoefficient (V t) k = projectedCoefficient h t k := by
    rw [show V t = lerayH3 (u t) from rfl, ModeSupport.projection_physical,hu t k]
    rfl
  have hgood (t : Icc (0 : ℝ) T) : GoodCoefficients (V t) := by
    have hs : ContDiff ℝ ∞ (fun x : Space => h (x,t)) :=
      contDiffOn_univ.mp (hh.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨Set.mem_univ _,t.property⟩))
    have hm : Statement.cubeIntegral (fun x => h (x,t)) = 0 := hh.mean_zero t t.property
    obtain ⟨h0,hr⟩ := ForcePathSupport.model_mean_reality _ hs hm (u t) (hu t)
    exact ForcePathSupport.projected_good _ h0 hr
  have hstored (t : Icc (0 : ℝ) T) (k : Frequency) :
      V t k = ((lambda k^3 : ℝ) : ℂ) • projectedCoefficient h t k := by
    rw [UniformCoefficientsSupport.h3_eq_lambda_smul (V t) k,hmatch t k]
  obtain ⟨C,hC,hbound⟩ := UniformCoefficientsSupport.smooth_force_core T hT h hh 0 6
  have hsingle (t : Icc (0 : ℝ) T) (k : Frequency) :
      lambda k^6 * ‖projectedCoefficient h t k‖ ≤ C := by
    have hs := hbound t t.property
    simp only [Function.iterate_zero_apply] at hs
    exact (Summable.le_tsum hs.1 k (fun j _ => by positivity)).trans hs.2
  have hmajor (t : Icc (0 : ℝ) T) (k : Frequency) : ‖V t k‖ ≤ C / lambda k^3 := by
    rw [hstored,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos (lambda_pos k) 3)]
    apply (le_div_iff₀ (pow_pos (lambda_pos k) 3)).2
    calc
      lambda k^3 * ‖projectedCoefficient h t k‖ * lambda k^3 =
          lambda k^6 * ‖projectedCoefficient h t k‖ := by ring
      _ ≤ C := hsingle t k
  have hcoefcont (k : Frequency) : Continuous (fun t : Icc (0 : ℝ) T => V t k) := by
    have hc := ForcePathSupport.physical_coefficient_continuous T hT h hh.smooth.continuousOn k
    have hp : Continuous (fun t : Icc (0 : ℝ) T => projectedCoefficient h t k) :=
      Continuous.comp' (g := fun q : CSpace => lerayMode k q)
        (f := fun t : Icc (0 : ℝ) T => Statement.fourierCoefficient (fun x => h (x,t)) k)
        (lerayMode k).continuous hc
    have hs : Continuous (fun t : Icc (0 : ℝ) T => ((lambda k^3 : ℝ) : ℂ) • projectedCoefficient h t k) :=
      Continuous.smul (f := fun _ : Icc (0 : ℝ) T => ((lambda k^3 : ℝ) : ℂ))
        (g := fun t : Icc (0 : ℝ) T => projectedCoefficient h t k) continuous_const hp
    exact hs.congr (fun t => (hstored t k).symm)
  have hV : Continuous V := by
    apply continuous_iff_continuousAt.mpr
    intro t0
    apply ForcePathSupport.lp_tendsto_of_dominated V (V t0) (fun k => 4*C^2*WeightKernel.B k)
      (WeightKernel.B_hasSum.summable.mul_left (4*C^2))
      (fun k => (hcoefcont k).continuousAt.tendsto)
    exact Filter.Eventually.of_forall (fun t k => by
      have hl : 0 < lambda k := lambda_pos k
      have hn : ‖V t k - V t0 k‖ ≤ 2*C/lambda k^3 := by
        calc
          _ ≤ ‖V t k‖ + ‖V t0 k‖ := norm_sub_le _ _
          _ ≤ C/lambda k^3 + C/lambda k^3 := add_le_add (hmajor t k) (hmajor t0 k)
          _ = _ := by ring
      calc
        ‖V t k - V t0 k‖^2 ≤ (2*C/lambda k^3)^2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
        _ = (4*C^2) * (1/lambda k^6) := by field_simp; ring
        _ ≤ (4*C^2) * WeightKernel.B k :=
          mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) (by positivity))
  let H : A1.Path T := ⟨V,hV⟩
  refine ⟨H,fun t => hgood t,fun t k => hmatch t k,?_⟩
  apply (ContinuousMap.norm_le H hK).2
  intro t
  have hn : ‖V t‖ ≤ Statement.sobolevNorm 3 (fun x => h (x,t)) :=
    (lerayH3_norm_le (u t)).trans_eq (ForcePathSupport.norm_of_match _ _ (hu t))
  exact hn.trans (hb t t.property)


                                                                                      
theorem physical_tensor_coefficients (u v : H3Vec) (k : Frequency) :
    tensorCoefficient (fun x => A1.outer (A2.reconstruct u x) (A2.reconstruct v x)) k =
      physicalTensorCoefficient (A1.tensorProduct u v) k := by
  classical
  let L (b : CSpace) : CSpace →L[ℂ] CTensor :=
    ({ toFun := fun a => A1.outer a b
       map_add' := fun a c => ShiftedProduct.outer_add_left a c b
       map_smul' := fun c a => ShiftedProduct.outer_smul_left c a b } : CSpace →ₗ[ℂ] CTensor).mkContinuous
      ‖b‖ (fun a => by simp [A1.outer_norm, mul_comm])
  let R (a : CSpace) : CSpace →L[ℂ] CTensor :=
    ({ toFun := fun b => A1.outer a b
       map_add' := fun b c => ShiftedProduct.outer_add_right a b c
       map_smul' := fun c b => ShiftedProduct.outer_smul_right c a b } : CSpace →ₗ[ℂ] CTensor).mkContinuous
      ‖a‖ (fun b => by simp [A1.outer_norm])
  have hchar (p q : Frequency) (x : Coords) :
      A2.character (p+q) x = A2.character p x * A2.character q x := by
    unfold A2.character
    rw [← Complex.exp_add]
    congr 1
    simp [A2.phase, Fin.sum_univ_succ]
    <;> push_cast
    <;> ring
  let F (p : Frequency) (x : Coords) : CTensor :=
    A2.character (p-k) x • A1.outer (physicalCoefficient u p) (A2.reconstruct v x)
  let C (p : Frequency) : ℝ := ‖physicalCoefficient u p‖ * (2 * ‖v‖)
  have hc (p : Frequency) : Continuous (F p) := by
    have hr : Continuous (fun x => A1.outer (physicalCoefficient u p) (A2.reconstruct v x)) :=
      (R (physicalCoefficient u p)).continuous.comp' (A2.reconstruction_continuous v)
    exact ((A2.character_properties (p-k)).2).smul hr
  have hi (p : Frequency) : IntegrableOn (F p) A2.cube := (hc p).integrableOn_Icc
  have hvol : (volume : Measure Coords).real A2.cube = 1 := by
    simp [Measure.real, A2.cube, Real.volume_Icc_pi]
  have hb (p : Frequency) (x : Coords) : ‖F p x‖ ≤ C p := by
    simp only [F, norm_smul, (A2.character_properties (p-k)).1 x, one_mul, A1.outer_norm]
    exact mul_le_mul_of_nonneg_left ((A2.reconstruction_summable v).2.1 x) (norm_nonneg _)
  have hn (p : Frequency) : (∫ x in A2.cube, ‖F p x‖) ≤ C p := by
    have hiC : IntegrableOn (fun _ : Coords => C p) A2.cube := continuous_const.integrableOn_Icc
    calc
      _ ≤ ∫ x : Coords in A2.cube, C p :=
        integral_mono_ae (hi p).norm hiC (Filter.Eventually.of_forall (hb p))
      _ = C p := by rw [setIntegral_const]; simp [hvol]
  have hs : Summable (fun p : Frequency => ∫ x in A2.cube, ‖F p x‖) := by
    apply Summable.of_nonneg_of_le (fun p => integral_nonneg (fun x => norm_nonneg (F p x))) hn
    exact (ShiftedProduct.all_coefficients_summable u).mul_right (2 * ‖v‖)
  have hpoint (x : Coords) :
      A2.character (-k) x • A1.outer (A2.reconstruct u x) (A2.reconstruct v x) =
        ∑' p, F p x := by
    have hmap := ((A2.character (-k) x) • L (A2.reconstruct v x)).map_tsum
      ((A2.reconstruction_summable u).1 x)
    change A2.character (-k) x • A1.outer (∑' p, A2.term u p x) (A2.reconstruct v x) =
      ∑' p, A2.character (-k) x • A1.outer (A2.term u p x) (A2.reconstruct v x) at hmap
    change A2.character (-k) x • A1.outer (∑' p, A2.term u p x) (A2.reconstruct v x) = _
    rw [hmap]
    apply tsum_congr
    intro p
    dsimp only [F]
    simp only [A2.term, ShiftedProduct.outer_smul_left, smul_smul]
    rw [← hchar (-k) p x, show (-k)+p = p-k by abel]
  have hint (p : Frequency) :
      (∫ x in A2.cube, F p x) = A1.outer (physicalCoefficient u p) (physicalCoefficient v (k-p)) := by
    let G (x : Coords) : CSpace := A2.character (-(k-p)) x • A2.reconstruct v x
    have hiG : IntegrableOn G A2.cube :=
      (((A2.character_properties (-(k-p))).2).smul (A2.reconstruction_continuous v)).integrableOn_Icc
    have he (x : Coords) : F p x = R (physicalCoefficient u p) (G x) := by
      change A2.character (p-k) x • A1.outer (physicalCoefficient u p) (A2.reconstruct v x) =
        R (physicalCoefficient u p) (A2.character (-(k-p)) x • A2.reconstruct v x)
      rw [map_smul]
      change A2.character (p-k) x • A1.outer (physicalCoefficient u p) (A2.reconstruct v x) =
        A2.character (-(k-p)) x • A1.outer (physicalCoefficient u p) (A2.reconstruct v x)
      rw [show p-k = -(k-p) by abel]
    calc
      _ = ∫ x in A2.cube, R (physicalCoefficient u p) (G x) :=
        integral_congr_ae (Filter.Eventually.of_forall he)
      _ = R (physicalCoefficient u p) (A2.coefficient (A2.reconstruct v) (k-p)) := by
        exact (R (physicalCoefficient u p)).integral_comp_comm hiG
      _ = A1.outer (physicalCoefficient u p) (physicalCoefficient v (k-p)) := by
        rw [A2.coefficient_recovery]
        rfl
  have hphys : physicalTensorCoefficient (A1.tensorProduct u v) k =
      ∑' p : Frequency, A1.outer (physicalCoefficient u p) (physicalCoefficient v (k-p)) := by
    have hl : (((lambda k)^3 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (lambda_pos k) 3).ne'
    unfold A1.tensorProduct
    rw [dif_pos (A1.tensorSeries_mem u v)]
    change ((((lambda k)^3 : ℝ) : ℂ)⁻¹) •
      ((((lambda k)^3 : ℝ) : ℂ) • ∑' p : Frequency,
        A1.outer (physicalCoefficient u p) (physicalCoefficient v (k-p))) = _
    rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
  calc
    tensorCoefficient (fun x => A1.outer (A2.reconstruct u x) (A2.reconstruct v x)) k =
        ∫ x in A2.cube, ∑' p, F p x := by
      unfold tensorCoefficient
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∑' p, ∫ x in A2.cube, F p x :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = ∑' p : Frequency, A1.outer (physicalCoefficient u p) (physicalCoefficient v (k-p)) := by
      simp_rw [hint]
    _ = physicalTensorCoefficient (A1.tensorProduct u v) k := hphys.symm

                                                                                   
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem mild_mode_equation (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (u0 : H3Vec) (H w : A1.Path T) (hH : A1.GoodPath H) (hw : A1.GoodPath w)
    (hm : Mild ν u0 H w) : ∀ t : Icc (0 : ℝ) T, ∀ k,
      HasDerivWithinAt (fun s => physicalCoefficient (A1.evalPath w s) k)
        (modeRHS ν H w t k) (Icc (0 : ℝ) T) t := by
  classical
  intro t k
  let a : ℝ := ν * 4 * Real.pi^2 * kSq k
  let U : ℝ → H3Vec := ModeSupport.extend hT.le w
  let F : ℝ → H3Vec := ModeSupport.extend hT.le H
  let D : CTensor →L[ℂ] CSpace := (divergenceLinear k).mkContinuous
    (2 * Real.pi * Real.sqrt (kSq k)) (fun q => divergenceLinear_norm_le k q)
  let N : H3Tensor →L[ℂ] CSpace := (lerayMode k).comp (D.comp (ModeSupport.physicalTensorMap k))
  let G : ℝ → CSpace := fun s => ModeSupport.physicalMap k (F s) -
    N (A1.tensorProduct (U s) (U s))
  have hU : Continuous U := ModeSupport.extend_continuous hT.le w
  have hF : Continuous F := ModeSupport.extend_continuous hT.le H
  have hpair : Continuous (fun s : ℝ => (U s,U s)) := hU.prodMk hU
  have hQ : Continuous (fun s : ℝ => A1.tensorProduct (U s) (U s)) := by
    exact Continuous.comp' (g := fun p : H3Vec × H3Vec => A1.tensorProduct p.1 p.2)
      (f := fun s : ℝ => (U s,U s)) ModeSupport.tensor_joint_continuous hpair
  have hNG : Continuous (fun s : ℝ => N (A1.tensorProduct (U s) (U s))) := by
    exact Continuous.comp' (g := fun q : H3Tensor => N q)
      (f := fun s : ℝ => A1.tensorProduct (U s) (U s)) N.continuous hQ
  have hFG : Continuous (fun s : ℝ => ModeSupport.physicalMap k (F s)) := by
    exact Continuous.comp' (g := fun q : H3Vec => ModeSupport.physicalMap k q)
      (f := F) (ModeSupport.physicalMap k).continuous hF
  have hG : Continuous G := hFG.sub hNG
  have hreal (r : ℝ) (v : CSpace) : (r : ℂ) • v = r • v := by
    ext j
    simp [PiLp.smul_apply, Complex.real_smul]
  have hfactor (r : ℝ) : heatFactor ν r k = Real.exp (-a*r) := by
    unfold heatFactor a
    congr 1
    ring
  have hN (s : ℝ) : N (A1.tensorProduct (U s) (U s)) =
      lerayMode k (divergenceLinear k (physicalTensorCoefficient (A1.tensorProduct (U s) (U s)) k)) := rfl
  have hiL := (A1.linear_properties ν T 0 ‖H‖ hν hT (le_refl 0) (norm_nonneg H)
    0 (by simp [GoodCoefficients]) (by simp) H hH (le_refl ‖H‖)).1
  have hiN := (A1.nonlinear_properties ν T hν hT w w hw hw).1
  have hlinear (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      physicalCoefficient (A1.linear ν u0 H s) k =
        Real.exp (-a*s) • physicalCoefficient u0 k +
          ∫ r in Icc (0 : ℝ) s, Real.exp (-a*(s-r)) • ModeSupport.physicalMap k (F r) := by
    change ModeSupport.physicalMap k (A1.heat ν s u0 +
      ∫ r in Icc (0 : ℝ) s, A1.heat ν (s-r) (lerayH3 (A1.evalPath H r))) = _
    rw [map_add, ← (ModeSupport.physicalMap k).integral_comp_comm (hiL s hs)]
    rw [ModeSupport.physicalMap_apply, ModeSupport.heat_physical ν s hν hs.1, hfactor, hreal]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1,hr.2.trans hs.2⟩
    have hgood : GoodCoefficients (A1.evalPath H r) := by
      simpa only [A1.evalPath, dif_pos hrT] using hH ⟨r,hrT⟩
    change physicalCoefficient (A1.heat ν (s-r) (lerayH3 (A1.evalPath H r))) k =
      Real.exp (-a*(s-r)) • physicalCoefficient (F r) k
    rw [ModeSupport.heat_physical ν (s-r) hν (sub_nonneg.mpr hr.2),
      ModeSupport.projection_physical, ModeSupport.projection_good _ hgood]
    rw [hfactor, hreal, ModeSupport.eval_extend hT.le H r hrT]
  have hnonlinear (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      physicalCoefficient (A1.nonlinear ν w w s) k =
        ∫ r in Icc (0 : ℝ) s, Real.exp (-a*(s-r)) • N (A1.tensorProduct (U r) (U r)) := by
    change ModeSupport.physicalMap k (∫ r in Icc (0 : ℝ) s,
      A1.heatDiv ν (s-r) (A1.tensorProduct (A1.evalPath w r) (A1.evalPath w r))) = _
    rw [← (ModeSupport.physicalMap k).integral_comp_comm (hiN s hs)]
    apply integral_congr_ae
    have hne : ∀ᵐ r : ℝ ∂volume.restrict (Icc (0 : ℝ) s), r ≠ s :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with r hr hne
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1,hr.2.trans hs.2⟩
    change physicalCoefficient (A1.heatDiv ν (s-r) (A1.tensorProduct (A1.evalPath w r) (A1.evalPath w r))) k =
      Real.exp (-a*(s-r)) • N (A1.tensorProduct (U r) (U r))
    rw [ModeSupport.heatDiv_physical ν (s-r) hν (sub_pos.mpr (lt_of_le_of_ne hr.2 hne)),
      hfactor, hreal, ModeSupport.eval_extend hT.le w r hrT]
    rfl
  have hmode (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      physicalCoefficient (A1.evalPath w s) k =
        ModeSupport.integratingFactor a (physicalCoefficient u0 k) G s := by
    have he := congrArg (fun q : H3Vec => ModeSupport.physicalMap k q) (hm ⟨s,hs⟩)
    rw [map_sub] at he
    change physicalCoefficient (w ⟨s,hs⟩) k =
      physicalCoefficient (A1.linear ν u0 H s) k - physicalCoefficient (A1.nonlinear ν w w s) k at he
    rw [hlinear s hs, hnonlinear s hs] at he
    have hIF : IntegrableOn (fun r => Real.exp (-a*(s-r)) • ModeSupport.physicalMap k (F r)) (Icc (0 : ℝ) s) := by
      have heC : Continuous (fun r : ℝ => Real.exp (-a*(s-r))) := by fun_prop
      exact (heC.smul hFG).integrableOn_Icc
    have hIN : IntegrableOn (fun r => Real.exp (-a*(s-r)) • N (A1.tensorProduct (U r) (U r))) (Icc (0 : ℝ) s) := by
      have heC : Continuous (fun r : ℝ => Real.exp (-a*(s-r))) := by fun_prop
      exact (heC.smul hNG).integrableOn_Icc
    have hint : (∫ r in Icc (0 : ℝ) s, Real.exp (-a*(s-r)) • ModeSupport.physicalMap k (F r)) -
        (∫ r in Icc (0 : ℝ) s, Real.exp (-a*(s-r)) • N (A1.tensorProduct (U r) (U r))) =
          Real.exp (-a*s) • ∫ r in 0..s, Real.exp (a*r) • G r := by
      rw [← integral_sub hIF hIN, intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc,
        ← integral_smul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      change Real.exp (-a*(s-r)) • ModeSupport.physicalMap k (F r) -
        Real.exp (-a*(s-r)) • N (A1.tensorProduct (U r) (U r)) =
          Real.exp (-a*s) • (Real.exp (a*r) • (ModeSupport.physicalMap k (F r) - N (A1.tensorProduct (U r) (U r))))
      rw [← smul_sub, smul_smul, ← Real.exp_add]
      congr 2
      ring
    have heval : A1.evalPath w s = w ⟨s,hs⟩ := by simp [A1.evalPath,hs]
    rw [heval, he]
    unfold ModeSupport.integratingFactor
    rw [smul_add]
    calc
      _ = Real.exp (-a*s) • physicalCoefficient u0 k +
          ((∫ r in Icc (0 : ℝ) s, Real.exp (-a*(s-r)) • ModeSupport.physicalMap k (F r)) -
            (∫ r in Icc (0 : ℝ) s, Real.exp (-a*(s-r)) • N (A1.tensorProduct (U r) (U r)))) := by abel
      _ = _ := by rw [hint]
  have hd : HasDerivWithinAt (ModeSupport.integratingFactor a (physicalCoefficient u0 k) G)
      ((-a) • ModeSupport.integratingFactor a (physicalCoefficient u0 k) G t + G t) (Icc (0 : ℝ) T) t :=
    (ModeSupport.integratingFactor_derivative a (physicalCoefficient u0 k) G hG t).hasDerivWithinAt
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) T := t.property
  have hc : HasDerivWithinAt (fun s => physicalCoefficient (A1.evalPath w s) k)
      ((-a) • physicalCoefficient (w t) k + G t) (Icc (0 : ℝ) T) t := by
    have hvalue : ModeSupport.integratingFactor a (physicalCoefficient u0 k) G t = physicalCoefficient (w t) k := by
      rw [← hmode t ht]
      simp [A1.evalPath,ht]
    rw [hvalue] at hd
    exact hd.congr (fun s hs => hmode s hs) (hmode t ht)
  have hFval : F (t : ℝ) = H t := by
    dsimp only [F]
    rw [← ModeSupport.eval_extend hT.le H t ht]
    simp [A1.evalPath,ht]
  have hUval : U (t : ℝ) = w t := by
    dsimp only [U]
    rw [← ModeSupport.eval_extend hT.le w t ht]
    simp [A1.evalPath,ht]
  have hGt : G t = physicalCoefficient (H t) k -
      lerayMode k (divergenceLinear k (physicalTensorCoefficient (A1.tensorProduct (w t) (w t)) k)) := by
    dsimp only [G]
    rw [hFval,hUval]
    rfl
  have hcoeff : (-(ν * 4 * Real.pi^2 * kSq k : ℝ) : ℂ) • physicalCoefficient (w t) k =
      (-a) • physicalCoefficient (w t) k := by
    simpa only [a, Complex.ofReal_neg] using hreal (-a) (physicalCoefficient (w t) k)
  have heRHS : modeRHS ν H w t k = (-a) • physicalCoefficient (w t) k + G t := by
    unfold modeRHS
    rw [hcoeff, hGt]
    abel
  rw [heRHS]
  exact hc

                                                                                         
theorem physical_strong_divergence (u : H3Vec) (hu : GoodCoefficients u)
    (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x) (hc : dataMatch v u) :
    ∀ x, ∑ j : Fin 3, (fderiv ℝ v x (EuclideanSpace.single j 1)) j = 0 := by
  classical
  let L (j : Fin 3) : Space →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  let φ (j : Fin 3) (x : Coords) : ℂ := L j (v (coordinates.symm x))
  have hφ (j : Fin 3) : ContDiff ℝ ∞ (φ j) :=
    (L j).contDiff.comp (hv.comp coordinates.symm.contDiff)
  have hpφ (j : Fin 3) : A2.periodicScalar (φ j) := by
    intro x i
    change L j (v (coordinates.symm (x + Pi.single i 1))) = L j (v (coordinates.symm x))
    have he : coordinates.symm (x + Pi.single i 1) =
        coordinates.symm x + EuclideanSpace.single i 1 := by ext r; simp [coordinates]
    rw [he, hp]
  let F (x : Coords) : CSpace := Statement.complexify (v (coordinates.symm x))
  have hF : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞ (fun x => (EuclideanSpace.equiv (Fin 3) ℂ).symm (fun j => φ j x))
    let M : (Fin 3 → ℂ) →L[ℝ] CSpace :=
      (EuclideanSpace.equiv (Fin 3) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
    have hq : ContDiff ℝ ∞ (fun x : Coords => fun j => φ j x) := contDiff_pi.mpr hφ
    exact M.contDiff.comp hq
  have hcoeff (j : Fin 3) (k : Frequency) : A2.scalarCoefficient (φ j) k =
      physicalCoefficient u k j := by
    have hi : IntegrableOn (fun x => A2.character (-k) x • F x) A2.cube :=
      ((A2.character_properties (-k)).2.smul hF.continuous).integrableOn_Icc
    have he := (EuclideanSpace.proj j).integral_comp_comm hi
    change A2.scalarCoefficient (φ j) k = (A2.coefficient F k) j at he
    rw [← physical_coefficient_bridge v k, ← hc k] at he
    exact he
  let d (j : Fin 3) (x : Coords) : ℂ := fderiv ℝ (φ j) x (Pi.single j 1)
  let D (x : Coords) : ℂ := ∑ j, d j x
  have hd (j : Fin 3) : ContDiff ℝ ∞ (d j) ∧ A2.periodicScalar (d j) :=
    A2.scalarPartial_regular (φ j) (hφ j) (hpφ j) j
  have hD : ContDiff ℝ ∞ D := ContDiff.sum (fun j _ => (hd j).1)
  have hpD : A2.periodicScalar D := by
    intro x i
    change (∑ j, d j (x + Pi.single i 1)) = ∑ j, d j x
    apply Finset.sum_congr rfl
    intro j _
    exact (hd j).2 x i
  have hDc (k : Frequency) : A2.scalarCoefficient D k = 0 := by
    have hi (j : Fin 3) : IntegrableOn (fun x => A2.character (-k) x * d j x) A2.cube :=
      ((A2.character_properties (-k)).2.mul (hd j).1.continuous).integrableOn_Icc
    unfold A2.scalarCoefficient D
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum Finset.univ (fun j _ => hi j)]
    change (∑ j, A2.scalarCoefficient (d j) k) = 0
    have hdc (j : Fin 3) : A2.scalarCoefficient (d j) k =
        A2.frequencyFactor k j * A2.scalarCoefficient (φ j) k :=
      A2.scalarCoefficient_derivative (φ j) (hφ j) (hpφ j) j k
    simp_rw [hdc, hcoeff]
    have hsol : ∑ j : Fin 3, (k j : ℂ) * physicalCoefficient u k j = 0 := by
      unfold physicalCoefficient
      simp only [PiLp.smul_apply, smul_eq_mul]
      calc
        _ = (((lambda k^3 : ℝ) : ℂ)⁻¹) * ∑ j : Fin 3, (k j : ℂ) * u k j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ = 0 := by rw [hu.2.2 k, mul_zero]
    simp only [A2.frequencyFactor]
    calc
      _ = ((2 * Real.pi : ℂ) * Complex.I) * ∑ j : Fin 3, (k j : ℂ) * physicalCoefficient u k j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = 0 := by rw [hsol, mul_zero]
  let e0 : CSpace := EuclideanSpace.single 0 1
  have hDz : (fun x => D x • e0) = (fun _ : Coords => (0 : CSpace)) := by
    apply A2.physical_coefficients_unique (fun x => D x • e0) (fun _ => 0)
      (hD.continuous.smul continuous_const) continuous_const
    · intro x i; change D (x + Pi.single i 1) • e0 = D x • e0; rw [hpD x i]
    · intro x i; rfl
    · intro k
      unfold A2.coefficient
      simp only [smul_smul, smul_zero, integral_zero]
      rw [integral_smul_const]
      change A2.scalarCoefficient D k • e0 = 0
      rw [hDc, zero_smul]
  have hzero (x : Coords) : D x = 0 := by
    have he := congrArg (fun G : Coords → CSpace => G x 0) hDz
    simpa [e0, PiLp.smul_apply, smul_eq_mul] using he
  have hder (j : Fin 3) (x : Coords) :
      d j x = ((fderiv ℝ v (coordinates.symm x) (EuclideanSpace.single j 1)) j : ℂ) := by
    have he := (L j).hasFDerivAt.comp x
      ((hv.differentiable (by norm_num) (coordinates.symm x)).hasFDerivAt.comp x
        coordinates.symm.hasFDerivAt)
    change HasFDerivAt (φ j) _ x at he
    dsimp only [d]
    rw [he.fderiv]
    simp [L, coordinates]
  intro x
  have he := hzero (coordinates x)
  change (∑ j, d j (coordinates x)) = 0 at he
  simp_rw [hder, ContinuousLinearEquiv.symm_apply_apply] at he
  exact_mod_cast he


                                                                                           
theorem poisson_mode_gradient (k : Frequency) (v : CSpace) :
    ((2 * (Real.pi : ℂ) * Complex.I) * poissonMode k v) • frequencyComplex k =
      v - lerayMode k v := by
  classical
  have hmode : lerayMode k v = v -
      (((kSq k : ℂ)⁻¹ * frequencyDot k v) • frequencyComplex k) := by
    change lerayLinear k v = _
    simp [lerayLinear, smul_smul]
  rw [hmode]
  by_cases hk : k = 0
  · subst k
    simp [poissonMode, kSq, frequencyDot, frequencyComplex]
  · have hsq : kSq k ≠ 0 := by
      intro hz
      apply hk
      funext j
      have hj : (k j : ℝ)^2 ≤ kSq k := by
        exact Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j)
      have hj0 : (k j : ℝ) = 0 := by rw [hz] at hj; nlinarith [sq_nonneg (k j : ℝ)]
      exact_mod_cast hj0
    have hsqC : (kSq k : ℂ) ≠ 0 := by exact_mod_cast hsq
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [poissonMode, if_neg hk]
    have he : ((2 * (Real.pi : ℂ) * Complex.I) *
        (-(Complex.I / (2 * (Real.pi : ℂ) * (kSq k : ℂ))) * frequencyDot k v)) =
        (kSq k : ℂ)⁻¹ * frequencyDot k v := by
      field_simp
      <;> ring_nf
      <;> simp [Complex.I_sq]
    rw [he]
    abel

                                                                                           
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem periodic_pressure_reconstruction (T : ℝ) (hT : 0 < T) (b : Velocity)
    (hb : ContDiffOn ℝ ∞ b (slab T)) (hp : PeriodicOn T b) :
    PressurePotential T b (periodicPressure b) ∧
      (∀ t ∈ Icc (0 : ℝ) T, Summable (fun k =>
        ‖poissonMode k (Statement.fourierCoefficient (fun x => b (x,t)) k)‖)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ k,
        A2.scalarCoefficient (fun x => periodicPressure b (coordinates.symm x,t)) k =
          poissonMode k (Statement.fourierCoefficient (fun x => b (x,t)) k)) := by
  classical
  let c : ℝ → Frequency → ℂ := fun t k =>
    poissonMode k (Statement.fourierCoefficient (fun x => b (x,t)) k)
  have hsummable (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Summable (fun k => ‖c t k‖) := by
    obtain ⟨C,hC,hbound⟩ := UniformCoefficientsSupport.raw_smooth_force_core T hT b hb hp 0 1
    have hs := (hbound t ht).1
    apply hs.of_nonneg_of_le (fun k => norm_nonneg _)
    intro k
    simpa only [c,pow_one,Function.iterate_zero_apply,UniformCoefficientsSupport.rawCoefficient]
      using PressureOperatorSupport.poisson_bound k (Statement.fourierCoefficient (fun x => b (x,t)) k)
  have hconj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ∀ k, c t (-k) = star (c t k) := by
    apply ScalarSeriesSupport.poisson_conjugate
    exact ScalarSeriesSupport.real_coefficient_conjugate _
      (SliceSupport.smooth_slice T b hb t ht).continuous
  have hcomplex (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Coords) :
      (periodicPressure b (coordinates.symm x,t) : ℂ) = ScalarSeriesSupport.sum (c t) x := by
    change (((∑' k, A2.character k (coordinates (coordinates.symm x)) * c t k).re : ℝ) : ℂ) = _
    rw [coordinates.apply_symm_apply]
    exact ScalarSeriesSupport.real_sum (c t) (hconj t ht) x
  have hcoeff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (k : Frequency) :
      A2.scalarCoefficient (fun x => (periodicPressure b (coordinates.symm x,t) : ℂ)) k = c t k := by
    simp_rw [hcomplex t ht]
    exact ScalarSeriesSupport.coefficient_sum (c t) (hsummable t ht) k
  have hsmooth : ContDiffOn ℝ ∞ (periodicPressure b) (slab T) := by
    have h := Complex.reCLM.contDiff.comp_contDiffOn
      (PressureJetSupport.series_smooth T hT b hb hp (0,0))
    exact h.congr (fun z hz => PressureSeriesSupport.pressure_eq_base_series T b z)
  have hperiodic : PeriodicOn T (periodicPressure b) := by
    intro z hz j
    unfold periodicPressure
    congr 1
    apply tsum_congr
    intro k
    have he : coordinates (z.1 + EuclideanSpace.single j 1) = coordinates z.1 + Pi.single j 1 := by
      ext r;simp [coordinates,Pi.single_apply,eq_comm]
    rw [he,A2.character_periodic]
  refine ⟨⟨hsmooth,hperiodic,?_,?_⟩,hsummable,?_⟩
  · intro t ht
    have hc0 := hcoeff t ht 0
    have hchar : ∀ x : Coords, A2.character (-0) x = 1 := by intro x;simp [A2.character,A2.phase]
    have hInt : (∫ x in A2.cube, (periodicPressure b (coordinates.symm x,t) : ℂ)) = 0 := by
      simpa only [A2.scalarCoefficient,hchar,one_mul,c,poissonMode,if_pos rfl] using hc0
    have hi : IntegrableOn (fun x : Coords => (periodicPressure b (coordinates.symm x,t) : ℂ)) A2.cube :=
      (Complex.ofRealCLM.continuous.comp
        ((SliceSupport.smooth_slice T _ hsmooth t ht).continuous.comp coordinates.symm.continuous)).integrableOn_Icc
    have he := Complex.reCLM.integral_comp_comm hi
    rw [hInt,map_zero] at he
    simpa only [Complex.reCLM_apply,Complex.ofReal_re,scalarMean,Statement.cubeIntegral,A2.cube,Statement.cube] using he
  · intro t ht k
    rw [PressureGradientSupport.gradient_coefficients T hT _ hsmooth hperiodic t ht k,hcoeff t ht k]
    exact poisson_mode_gradient k _
  · intro t ht k
    exact hcoeff t ht k


                                                                                         
theorem mild_smooth_through_zero (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (v0 : Space → Space) (hv0 : SmoothDatum v0) (u0 : H3Vec) (hc : dataMatch v0 u0)
    (h : Velocity) (hh : SlabForce T h) (H w : A1.Path T)
    (hH : A1.GoodPath H) (hw : A1.GoodPath w) (hf : forceMatch h H)
    (hm : Mild ν u0 H w) : ContDiffOn ℝ ∞ (physicalPath w) (slab T) := by
  exact s03_core ν T hν hT v0 hv0 u0 hc h hh H w hH hw hf hm

                                                                                               
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem mild_to_classical (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (v0 : Space → Space) (hv0 : SmoothDatum v0) (u0 : H3Vec) (hc : dataMatch v0 u0)
    (h : Velocity) (hh : SlabForce T h) (H w : A1.Path T)
    (hH : A1.GoodPath H) (hw : A1.GoodPath w) (hf : forceMatch h H)
    (hm : Mild ν u0 H w) (hs : ContDiffOn ℝ ∞ (physicalPath w) (slab T))
    (π : Pressure) (hπ : PressurePotential T
      (fun z => h z - slabAdvection T (physicalPath w) (physicalPath w) z) π) :
    LocalClassical ν T h v0 (physicalPath w) π := by
  classical
  let U : Velocity := physicalPath w
  have hpU : PeriodicOn T U := ReconstructedSupport.path_periodic w
  have hslice (t : Icc (0 : ℝ) T) : ContDiff ℝ ∞ (fun x => U (x,t)) :=
    SliceSupport.smooth_slice T U hs t t.property
  have hper (t : Icc (0 : ℝ) T) : ∀ x j, U (x+EuclideanSpace.single j 1,t) = U (x,t) :=
    SliceSupport.slice_periodic T U hpU t t.property
  have hmatch (t : Icc (0 : ℝ) T) : dataMatch (fun x => U (x,t)) (w t) := by
    intro k
    have he := ReconstructedSupport.path_coeff w hw t k
    simpa only [A1.evalPath,dif_pos t.property] using he.symm
  have hdiv (t : Icc (0 : ℝ) T) (x : Space) :
      ∑ j : Fin 3, (fderiv ℝ (fun y => U (y,t)) x (EuclideanSpace.single j 1)) j = 0 :=
    physical_strong_divergence (w t) (hw t) _ (hslice t) (hper t) (hmatch t) x
  have hAdvSmooth := SpatialSupport.advection_smooth T hT U U hs hs
  have hLapSmooth := SpatialSupport.laplacian_smooth T hT U hs
  have hTimeSmooth := SpatialSupport.time_smooth T hT U hs
  have hGradSmooth := PressureGradientSupport.gradient_smooth T hT π hπ.smooth
  have hadv (t : Icc (0 : ℝ) T) (k : Frequency) :
      Statement.fourierCoefficient (fun x => slabAdvection T U U (x,t)) k =
        divergenceLinear k (physicalTensorCoefficient (A1.tensorProduct (w t) (w t)) k) := by
    have he : (fun x => slabAdvection T U U (x,t)) =
        fun x => fderiv ℝ (fun y => U (y,t)) x (U (x,t)) := by
      funext x
      exact (SliceSupport.slice_fderiv T U hs (x,t) ⟨Set.mem_univ _,t.property⟩ (U (x,t))).symm
    rw [he,AdvectionSupport.advection_coefficient _ (hslice t) (hper t) (hdiv t)]
    have hpoint (x : Coords) : Statement.complexify (U (coordinates.symm x,t)) = A2.reconstruct (w t) x := by
      change Statement.complexify (A2.realField (A1.evalPath w t) (coordinates (coordinates.symm x))) = _
      rw [coordinates.apply_symm_apply,A1.evalPath,dif_pos t.property]
      exact SliceSupport.reconstructed_complex _ (hw t) x
    simp_rw [hpoint]
    rw [physical_tensor_coefficients]
  have hres (t : Icc (0 : ℝ) T) (k : Frequency) :
      Statement.fourierCoefficient (fun x => slabResidual ν T h U π (x,t)) k = 0 := by
    let d : ℝ := 4*Real.pi^2*kSq k
    let V := Statement.fourierCoefficient (fun x => U (x,t)) k
    let F := Statement.fourierCoefficient (fun x => h (x,t)) k
    let A := Statement.fourierCoefficient (fun x => slabAdvection T U U (x,t)) k
    let D := Statement.fourierCoefficient (fun x => slabTimePartial T U (x,t)) k
    let G := Statement.fourierCoefficient (fun x => slabGradient T π (x,t)) k
    have hTc := ReconstructedSupport.time_coefficient T hT w hw hs (modeRHS ν H w)
      (mild_mode_equation ν T hν hT u0 H w hH hw hm) t k
    have hUcoeff := (hmatch t) k
    have hD : D = (((-(ν*d) : ℝ) : ℂ)) • V + lerayMode k F - lerayMode k A := by
      have hTc' : D = modeRHS ν H w t k := hTc
      rw [hTc']
      unfold modeRHS
      rw [hf t k,← hadv t k,hUcoeff]
      dsimp only [projectedCoefficient,D,d,V,F,A]
      congr 2
      push_cast
      ring
    have hGb := hπ.gradient_coefficients t t.property k
    have hbc : Statement.fourierCoefficient
        (fun x => h (x,t) - slabAdvection T U U (x,t)) k = F-A :=
      FourierLinearSupport.coefficient_sub _ _
        (SliceSupport.smooth_slice T h hh.smooth t t.property).continuous
        (SliceSupport.smooth_slice T _ hAdvSmooth t t.property).continuous k
    have hG : G = (F-A)-lerayMode k (F-A) := by
      change G = Statement.fourierCoefficient _ k - lerayMode k (Statement.fourierCoefficient _ k) at hGb
      rw [hbc] at hGb
      exact hGb
    have hL := SpatialSupport.laplacian_coefficient T hT U hs hpU t t.property k
    have he := ResidualSupport.residual_coefficient ν
      (fun x => slabTimePartial T U (x,t)) (fun x => slabAdvection T U U (x,t))
      (fun x => slabLaplacian T U (x,t)) (fun x => slabGradient T π (x,t)) (fun x => h (x,t))
      (SliceSupport.smooth_slice T _ hTimeSmooth t t.property).continuous
      (SliceSupport.smooth_slice T _ hAdvSmooth t t.property).continuous
      (SliceSupport.smooth_slice T _ hLapSmooth t t.property).continuous
      (SliceSupport.smooth_slice T _ hGradSmooth t t.property).continuous
      (SliceSupport.smooth_slice T _ hh.smooth t t.property).continuous k
    change Statement.fourierCoefficient (fun x => slabResidual ν T h U π (x,t)) k = _ at he
    rw [he,hL]
    simpa only [D,A,V,G,F,d,Complex.ofReal_neg] using ResidualSupport.projected_balance ν d k V F A D G hD hG
  refine ⟨hs,hπ.smooth,hpU,hπ.periodic,?_,hπ.mean_zero,?_,?_,?_⟩
  · intro t ht
    exact ReconstructedSupport.path_mean w hw hs t ht
  · intro x
    exact ReconstructedSupport.path_initial ν T hν hT v0 hv0 u0 hc H w hm x
  · intro z hz
    have hsR := ResidualSupport.residual_smooth ν T hT h U π hh.smooth hs hπ.smooth
    have hpR := ResidualSupport.residual_periodic ν T hT h U π hs hπ.smooth hh.periodic hpU hπ.periodic
    exact ReconstructedSupport.zero_from_coefficients (fun x => slabResidual ν T h U π (x,z.2))
      (SliceSupport.smooth_slice T _ hsR z.2 hz.2).continuous
      (SliceSupport.slice_periodic T _ hpR z.2 hz.2)
      (hres ⟨z.2,hz.2⟩) z.1
  · intro z hz
    have he := hdiv ⟨z.2,hz.2⟩ z.1
    unfold slabDivergence
    convert he using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [SliceSupport.slice_fderiv T U hs z hz (EuclideanSpace.single j 1)]
    rfl


                                                                                               
theorem classical_uniqueness (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (h : Velocity) (v0 : Space → Space) (u v : Velocity) (p q : Pressure)
    (hu : LocalClassical ν T h v0 u p) (hv : LocalClassical ν T h v0 v q) :
    (∀ z ∈ slab T, u z = v z) ∧ (∀ z ∈ slab T, p z = q z) := by
  exact stepC_classical_uniqueness ν T hν hT h v0 u v p q hu hv

                                                                                                   
theorem local_physical_existence (ν M K : ℝ) (hν : 0 < ν) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (v0 : Space → Space) (hv0 : SmoothDatum v0) (hv : Statement.sobolevNorm 3 v0 ≤ M)
    (h : Velocity) (hh : GlobalForce h) (hb : ∀ t ∈ times, hnorm 3 h t ≤ K) :
    ∃ u : Velocity, ∃ π : Pressure,
      LocalClassical ν (A1.restartTau ν M K) h v0 u π ∧
      ∀ t ∈ Icc (0 : ℝ) (A1.restartTau ν M K), hnorm 3 u t ≤ 2 * (M+1) := by
  exact existence_of_equation_side physical_force_path periodic_pressure_reconstruction mild_to_classical
    ν M K hν hM hK v0 hv0 hv h hh hb

                                                                          
theorem uniform_physical_restart (ν T M K : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (h : Velocity) (hh : GlobalForce h)
    (hb : ∀ t ∈ times, hnorm 3 h t ≤ K) (u : Velocity) (π : Pressure)
    (hu : LocalClassical ν T h (fun _ => 0) u π)
    (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) T) (hsize : hnorm 3 u t0 ≤ M) :
    ∃ v : Velocity, ∃ q : Pressure,
      LocalClassical ν (A1.restartTau ν M K) (timeShift t0 h) (fun x => u (x,t0)) v q := by
  exact restart_of_existence local_physical_existence ν T M K hν hT hM hK h hh hb u π hu t0 ht0 hsize

                                                                                              
theorem global_from_apriori_bound (ν M K : ℝ) (hν : 0 < ν) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (h : Velocity) (hh : GlobalForce h) (hb : ∀ t ∈ times, hnorm 3 h t ≤ K)
    (hap : ∀ T : ℝ, 0 < T → ∀ u : Velocity, ∀ π : Pressure,
      LocalClassical ν T h (fun _ => 0) u π → ∀ t ∈ Icc (0 : ℝ) T, hnorm 3 u t ≤ M) :
    ∃ u : Velocity, ∃ π : Pressure,
      GlobalClassical ν h (fun _ => 0) u π ∧ ∀ t ∈ times, hnorm 3 u t ≤ M := by
  exact stepG_global_from_apriori ν M K hν hM hK h hh hb
    (fun v0 hv0 hv => local_physical_existence ν M K hν hM hK v0 hv0 hv h hh hb)
    (fun T hT u π hu t0 ht0 hs => uniform_physical_restart ν T M K hν hT hM hK h hh hb u π hu t0 ht0 hs) hap

                                                                           
theorem pull_pressure_jump (π : Pressure) (Y a : ℝ → Space) (hp : Statement.Periodic π)
    (z : SpaceTime) (hz : z ∈ domain) (j : Fin 3) :
    pullPressure π Y a (z.1 + EuclideanSpace.single j 1,z.2) -
      pullPressure π Y a z = a z.2 j := by
  have hz' : (z.1 - Y z.2,z.2) ∈ domain := ⟨Set.mem_univ _, hz.2⟩
  have hper := hp (z.1 - Y z.2,z.2) hz' j
  have harg : z.1 + EuclideanSpace.single j 1 - Y z.2 =
      (z.1 - Y z.2) + EuclideanSpace.single j 1 := by abel
  have hsingle : inner ℝ (a z.2) (EuclideanSpace.single j 1) = a z.2 j := by
    simp [PiLp.inner_apply, RCLike.inner_apply, PiLp.single_apply, Pi.single_apply]
  unfold pullPressure
  rw [harg, hper, inner_add_right, hsingle]
  ring

                                                                                      
theorem affine_pressure_gradient (a : ℝ → Space) (ha : ContDiffOn ℝ ∞ a times)
    (z : SpaceTime) (hz : z ∈ domain) :
    Statement.gradient (affinePressure a) z = a z.2 := by
  have hu : UniqueDiffOn ℝ domain :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))
  have ham : MapsTo (fun q : SpaceTime => q.2) domain times := fun q hq => hq.2
  have had : DifferentiableWithinAt ℝ a times z.2 :=
    (ha z.2 hz.2).differentiableWithinAt (by norm_num)
  have hcomp := had.hasFDerivWithinAt.comp z
    (hasFDerivAt_snd (p := z)).hasFDerivWithinAt ham
  have hd := hcomp.inner ℝ (hasFDerivAt_fst (p := z)).hasFDerivWithinAt
  have he := hd.fderivWithin (hu z hz)
  simp only [Function.comp_apply] at he
  apply coordinates.injective
  ext j
  change Statement.derivative (affinePressure a) z (spatialDirection j) = a z.2 j
  rw [Statement.derivative, show affinePressure a =
    (fun q : SpaceTime => inner ℝ (a q.2) q.1) from rfl, he]
  simp [spatialDirection, fderivInnerCLM, PiLp.inner_apply, RCLike.inner_apply,
    PiLp.single_apply, Pi.single_apply]


                                                                                             
theorem drift_residual_identity (ν : ℝ) (f w : Velocity) (π : Pressure) (Y : ℝ → Space)
    (hf : Smooth f) (hw : Smooth w) (hp : Smooth π) (hY : ContDiffOn ℝ ∞ Y times)
    (hc : ContDiffOn ℝ ∞ (Statement.meanForce f) times) (z : SpaceTime) (hz : z ∈ domain) :
    Statement.residual ν f (pullVelocity w Y) (pullPressure π Y (pressureSlope f Y)) z =
      Statement.residual ν (movedForce f Y) w π (z.1 - Y z.2,z.2) := by
  have hslope : ContDiffOn ℝ ∞ (pressureSlope f Y) times :=
    hc.sub (DriftSupport.acceleration_smooth Y hY)
  let q : SpaceTime := DriftSupport.shift Y z
  let V : Space := Statement.speed Y z.2
  have htime : Statement.timePartial (pullVelocity w Y) z =
      Statement.timePartial w q - Statement.derivative w q (V,0) + Statement.acceleration Y z.2 := by
    have he := DriftSupport.velocity_derivative w hw Y hY z hz 0 1
    change Statement.timePartial (pullVelocity w Y) z = _ at he
    rw [he]
    simp only [one_smul, zero_sub]
    have harg : (-Statement.speed Y z.2,(1 : ℝ)) =
        ((0 : Space),1) - (V,0) := by dsimp only [V]; simp
    rw [harg, map_sub]
    rfl
  have hadv : Statement.derivative (pullVelocity w Y) z (pullVelocity w Y z,0) =
      Statement.derivative w q (w q,0) + Statement.derivative w q (V,0) := by
    rw [DriftSupport.velocity_derivative w hw Y hY z hz]
    simp only [zero_smul, sub_zero, add_zero]
    change Statement.derivative w q (w q + V,0) = _
    have harg : (w q + V,(0 : ℝ)) = (w q,0) + (V,0) := by simp
    rw [harg, map_add]
  have hgrad := DriftSupport.pressure_gradient π hp Y (pressureSlope f Y) hY hslope
    (fun r hr => affine_pressure_gradient _ hslope r hr) z hz
  have hforce : movedForce f Y q = f z - Statement.meanForce f z.2 := by
    simp [movedForce, q, DriftSupport.shift, Statement.centeredForce]
  unfold Statement.residual
  rw [htime, hadv, DriftSupport.velocity_laplacian w hw Y hY z hz, hgrad]
  change Statement.timePartial w q - Statement.derivative w q (V,0) + Statement.acceleration Y z.2 +
    (Statement.derivative w q (w q,0) + Statement.derivative w q (V,0)) -
      ν • Statement.laplacian w q + (Statement.gradient π q + pressureSlope f Y z.2) - f z =
      Statement.timePartial w q + Statement.derivative w q (w q,0) - ν • Statement.laplacian w q +
        Statement.gradient π q - movedForce f Y q
  rw [hforce]
  unfold pressureSlope
  abel


                                                                                 
theorem pull_pressure_periodic_iff (π : Pressure) (Y a : ℝ → Space)
    (hp : Statement.Periodic π) :
    Statement.Periodic (pullPressure π Y a) ↔ ∀ t ∈ times, a t = 0 := by
  constructor
  · intro hall t ht
    have hz : ((0 : Space),t) ∈ domain := ⟨Set.mem_univ _,ht⟩
    ext j
    have hj := pull_pressure_jump π Y a hp (0,t) hz j
    have he := hall (0,t) hz j
    rw [he, sub_self] at hj
    simpa using hj.symm
  · intro ha z hz j
    have hj := pull_pressure_jump π Y a hp z hz j
    rw [ha z.2 hz.2] at hj
    simpa only [PiLp.zero_apply, sub_eq_zero] using hj

                                                                                          
theorem pullback_printed_solution (ν : ℝ) (f w : Velocity) (π : Pressure) (Y : ℝ → Space)
    (hf : Smooth f) (hc : ContDiffOn ℝ ∞ (Statement.meanForce f) times)
    (hY : ContDiffOn ℝ ∞ Y times) (hY0 : Y 0 = 0) (hV0 : Statement.speed Y 0 = 0)
    (hb : GlobalClassical ν (movedForce f Y) (fun _ => 0) w π) :
    Statement.PrintedSolution ν f (pullVelocity w Y) (pullPressure π Y (pressureSlope f Y)) := by
  have hslope : ContDiffOn ℝ ∞ (pressureSlope f Y) times :=
    hc.sub (DriftSupport.acceleration_smooth Y hY)
  refine {
    velocity_smooth := DriftSupport.velocity_smooth w hb.velocity_smooth Y hY
    pressure_smooth := DriftSupport.pressure_smooth π hb.pressure_smooth Y (pressureSlope f Y) hY hslope
    momentum := ?_
    incompressible := ?_
    initial_rest := ?_
    velocity_periodic := ?_ }
  · intro z hz
    rw [drift_residual_identity ν f w π Y hf hb.velocity_smooth hb.pressure_smooth hY hc z hz]
    exact hb.momentum _ ⟨Set.mem_univ _,hz.2⟩
  · intro z hz
    rw [DriftSupport.velocity_divergence w hb.velocity_smooth Y hY z hz]
    exact hb.incompressible _ ⟨Set.mem_univ _,hz.2⟩
  · intro x
    simp [pullVelocity, hb.initial_trace, hV0]
  · intro z hz j
    have hpw := hb.velocity_periodic (z.1 - Y z.2,z.2) ⟨Set.mem_univ _,hz.2⟩ j
    unfold pullVelocity
    rw [show z.1 + EuclideanSpace.single j 1 - Y z.2 =
      (z.1 - Y z.2) + EuclideanSpace.single j 1 by abel, hpw]

                                                                                               
theorem clay_force_budget (f : Velocity) (hf : Statement.ForceAdmissible f) :
    Statement.BudgetWellDefined f ∧ 0 ≤ Statement.forceSize f ∧
      ContDiffOn ℝ ∞ (Statement.meanForce f) times ∧ GlobalForce (Statement.centeredForce f) ∧
      (∀ t ∈ times, Statement.gNorm f 7 t ≤ Statement.forceSize f) := by
  exact clay_force_core f hf

                                                                                     
theorem drift_direction_unit : ‖Statement.driftDirection‖ = 1 ∧ 0 < Statement.primitiveConstant := by
  have hpos : 0 < Statement.directionLength := by
    unfold Statement.directionLength
    apply Real.sqrt_pos.2
    positivity
  have hn : ‖coordinates.symm ![1, Statement.theta, Statement.theta ^ 2]‖ =
      Statement.directionLength := by
    rw [EuclideanSpace.norm_eq]
    unfold Statement.directionLength
    congr 1
    simp [coordinates, Fin.sum_univ_succ]
    ring
  constructor
  · unfold Statement.driftDirection
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, hn, inv_mul_cancel₀ hpos.ne']
  · unfold Statement.primitiveConstant
    positivity

                                                                                 
theorem cubic_direction_lower_bound : ∀ k : Frequency, k ≠ 0 →
    1 / (Statement.directionLength^3 * kSq k) ≤
      |inner ℝ (frequencyReal k) Statement.driftDirection| := by
  intro k hk
  exact cubic_small_divisor k hk

                                                                                  
theorem quantitative_speed_margins (ν D K : ℝ) (hν : 0 < ν) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    1 ≤ scalarW ν D K ∧ 20 * D * K / scalarW ν D K < 1/2 ∧
      scalarH ν D K / scalarW ν D K < Statement.delta ν / 4 := by
  have hH : 0 ≤ scalarH ν D K := by unfold scalarH; positivity
  have ha : 0 < ν * Real.pi ^ 2 := by positivity
  have hDK : 0 ≤ D * K := mul_nonneg hD hK
  have hq : 0 ≤ 24 * scalarH ν D K / (ν * Real.pi ^ 2) := by positivity
  have hW : scalarW ν D K = 1 + 40 * D * K + 24 * scalarH ν D K / (ν * Real.pi ^ 2) := rfl
  have hW1 : 1 ≤ scalarW ν D K := by rw [hW]; nlinarith
  have hWpos : 0 < scalarW ν D K := by linarith
  refine ⟨hW1, ?_, ?_⟩
  · rw [div_lt_iff₀ hWpos, hW]; nlinarith
  · rw [div_lt_iff₀ hWpos, hW]
    have hc : (ν * Real.pi ^ 2) / 24 * (24 * scalarH ν D K / (ν * Real.pi ^ 2)) =
        scalarH ν D K := by field_simp
    unfold Statement.delta
    nlinarith [mul_nonneg (le_of_lt ha) hDK]

                                                                                         
theorem directional_primitive (f : Velocity) (hf : Statement.ForceAdmissible f) :
    GlobalForce (primitive f) ∧
      (∀ z ∈ domain, Statement.derivative (primitive f) z (Statement.driftDirection,0) =
        Statement.centeredForce f z) ∧
      (∀ r : ℕ, r ≤ 5 → ∀ t ∈ times,
        hnorm r (primitive f) t ≤ Statement.primitiveConstant * Statement.gNorm f (r+2) t) ∧
      (∀ r : ℕ, r ≤ 3 → ∀ t ∈ times,
        hnorm r (Statement.timePartial (primitive f)) t ≤
          Statement.primitiveConstant * Statement.gtNorm f (r+2) t) := by
  exact directional_primitive_core f hf

                                                                                   
theorem smooth_drift_cutoff (W : ℝ) (hW : 1 ≤ W) :
    ContDiff ℝ ∞ rho ∧ ContDiff ℝ ∞ chi ∧
      (∀ s, 0 ≤ rho s ∧ rho s ≤ 1 ∧ 0 ≤ chi s ∧ chi s ≤ 1 ∧ 0 ≤ deriv chi s) ∧
      (∀ s, chi s ≠ 0 → rho s = 1) ∧
      IntegrableOn (fun t => deriv chi (W*t)) times ∧
      (∫ t in times, deriv chi (W*t)) = 1/W ∧
      ContDiffOn ℝ ∞ (driftPathWith W) times ∧ driftPathWith W 0 = 0 ∧
      Statement.speed (driftPathWith W) 0 = 0 ∧
      (∀ t ∈ times, ‖Statement.speed (driftPathWith W) t‖ ≤ W) ∧
      (∀ t : ℝ, 1/(2*W) ≤ t → Statement.speed (driftPathWith W) t = W • Statement.driftDirection) := by
  have hW0 : 0 < W := by linarith
  have hunit : ‖Statement.driftDirection‖ = 1 := drift_direction_unit.1
  refine ⟨rho_contDiff, chi_contDiff, ?_, rho_one_of_chi, (deriv_chi_integral W hW0).1,
    (deriv_chi_integral W hW0).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨(rho_bounds s).1, (rho_bounds s).2, (chi_bounds s).1, (chi_bounds s).2,
      chi_monotone.deriv_nonneg⟩
  · have hc : ContDiff ℝ ∞ fun t => (W * rhoPrim W t) • Statement.driftDirection :=
      (contDiff_const.mul (rhoPrim_contDiff W)).smul contDiff_const
    exact hc.contDiffOn.congr fun t ht => driftPathWith_eq W t ht
  · rw [driftPathWith_eq W 0 (show (0:ℝ) ∈ times from le_refl (0:ℝ))]
    simp [rhoPrim]
  · rw [driftPathWith_speed W 0 (show (0:ℝ) ∈ times from le_refl (0:ℝ)), mul_zero,
      rho_zero_of 0 le_rfl]
    simp
  · intro t ht
    rw [driftPathWith_speed W t ht, norm_smul, hunit, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hW0.le (rho_bounds _).1)]
    nlinarith [(rho_bounds (W*t)).2]
  · intro t ht
    have hpos : 0 < 1/(2*W) := by positivity
    have ht0 : t ∈ times := le_of_lt (lt_of_lt_of_le hpos ht)
    rw [driftPathWith_speed W t ht0, rho_one_of (W*t), mul_one]
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2*W)).1 ht
    linarith

                                                                                              
theorem translation_isometry (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x) (b : Space) (r : ℕ) :
    Statement.sobolevNorm r (fun x => v (x+b)) = Statement.sobolevNorm r v ∧
      Statement.cubeIntegral (fun x => ‖v (x+b)‖^2) = Statement.cubeIntegral (fun x => ‖v x‖^2) := by
  exact translation_isometry_core v hp b r

                                                                                         
theorem drift_response_decomposition (ν : ℝ) (hν : 0 < ν) (f : Velocity)
    (hf : Statement.ForceAdmissible f) :
    GlobalForce (responseA ν f) ∧ GlobalForce (responseB ν f) ∧
      (∀ z ∈ domain, movedForce f (chosenDrift ν f) z =
        Statement.timePartial (responseA ν f) z + responseB ν f z) ∧
      (∀ r : ℕ, r ≤ 5 →
        (∀ t ∈ times, hnorm r (responseA ν f) t ≤
          Statement.primitiveConstant * Statement.forceSize f / Statement.escapeSpeed ν f) ∧
        IntegrableOn (hnorm r (responseA ν f)) times ∧
        (∫ t in times, hnorm r (responseA ν f) t) ≤
          Statement.primitiveConstant * Statement.forceSize f / Statement.escapeSpeed ν f) ∧
      IntegrableOn (hnorm 3 (responseB ν f)) times ∧
      (∫ t in times, hnorm 3 (responseB ν f) t) ≤
        (1+2*Statement.primitiveConstant) * Statement.forceSize f / Statement.escapeSpeed ν f := by
  exact drift_response_core ν hν f hf

                                                                                         
theorem physical_transport_estimates (u v : Velocity) (hu : GlobalForce u) (hv : GlobalForce v)
    (hd : ∀ z ∈ domain, Statement.divergence u z = 0) : ∀ t ∈ times,
    l2norm (commutator u v) t ≤ 12 * hnorm 3 u t * hnorm 3 v t ∧
      hnorm 3 (advection u v) t ≤ 8 * hnorm 3 u t * hnorm 4 v t ∧
      |Statement.cubeIntegral (fun x => inner ℝ (J3 (advection u v) (x,t)) (J3 v (x,t)))| ≤
        12 * hnorm 3 u t * (hnorm 3 v t)^2 := by
  exact stepD_physical_transport_estimates u v hu hv hd

                                                                                           
theorem response_forcing_budget (ν : ℝ) (hν : 0 < ν) (f : Velocity)
    (hf : Statement.ForceAdmissible f) :
    IntegrableOn (qForce ν f) times ∧ IntegrableOn (beta ν f) times ∧
      (∀ t ∈ times, 0 ≤ qForce ν f t ∧ 0 ≤ beta ν f t) ∧
      (∫ t in times, qForce ν f t) ≤ Statement.responseBudget ν f / Statement.escapeSpeed ν f ∧
      (∫ t in times, beta ν f t) ≤
        20 * Statement.primitiveConstant * Statement.forceSize f / Statement.escapeSpeed ν f := by
  exact stepE_forcing_budget (fun u v hu hv hd t ht => (physical_transport_estimates u v hu hv hd t ht).2.1) ν hν f hf

                                                                                              
theorem response_energy_inequality (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (f : Velocity) (hf : Statement.ForceAdmissible f) (u : Velocity) (π : Pressure)
    (hu : LocalClassical ν T (movedForce f (chosenDrift ν f)) (fun _ => 0) u π) :
    let z : Velocity := fun p => u p - corrector ν f p
    let y : ℝ → ℝ := hnorm 3 z
    ContinuousOn y (Icc (0 : ℝ) T) ∧ y 0 = 0 ∧
      DifferentiableOn ℝ (fun t => (y t)^2) (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Ioo (0 : ℝ) T,
        (1/2 : ℝ) * deriv (fun s => (y s)^2) t + ν * dissipation z t ≤
          12 * (y t)^3 + beta ν f t * (y t)^2 + qForce ν f t * y t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, 4 * Real.pi^2 * (y t)^2 ≤ dissipation z t) := by
  exact response_energy_core ν T hν hT f hf u π hu

                                                                                           
theorem zero_safe_comparison (ν D K T : ℝ) (hν : 0 < ν) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hT : 0 < T) (y β q : ℝ → ℝ) (hy : ContinuousOn y (Icc (0 : ℝ) T))
    (hy0 : y 0 = 0) (hyp : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ y t)
    (hdy : DifferentiableOn ℝ (fun t => (y t)^2) (Icc (0 : ℝ) T))
    (hβ : ContinuousOn β times) (hq : ContinuousOn q times)
    (hpos : ∀ t ∈ times, 0 ≤ β t ∧ 0 ≤ q t)
    (hiβ : IntegrableOn β times) (hiq : IntegrableOn q times)
    (hbβ : (∫ t in times, β t) ≤ 20*D*K/scalarW ν D K)
    (hbq : (∫ t in times, q t) ≤ scalarH ν D K/scalarW ν D K)
    (he : ∀ t ∈ Ioo (0 : ℝ) T,
      (1/2 : ℝ) * deriv (fun s => (y s)^2) t + ν*4*Real.pi^2*(y t)^2 ≤
        12*(y t)^3 + β t*(y t)^2 + q t*y t) :
    ∀ t ∈ Icc (0 : ℝ) T,
      y t ≤ Real.exp (20*D*K/scalarW ν D K) * scalarH ν D K/scalarW ν D K ∧
      y t < Statement.delta ν / 2 := by
  obtain ⟨hW1, hβm, hqm⟩ := quantitative_speed_margins ν D K hν hD hK
  have hWpos : 0 < scalarW ν D K := by linarith
  have hH : 0 ≤ scalarH ν D K := by unfold scalarH; positivity
  have ha0 : 0 ≤ 20*D*K/scalarW ν D K := by positivity
  have hb0 : 0 ≤ scalarH ν D K/scalarW ν D K := by positivity
  have hhalf : Real.exp (1/2) < 2 := exp_half_lt_two
  have hexp : Real.exp (20*D*K/scalarW ν D K) < 2 :=
    lt_trans (Real.exp_lt_exp.2 hβm) hhalf
  have hsmall : Real.exp (20*D*K/scalarW ν D K) * (scalarH ν D K/scalarW ν D K) <
      Statement.delta ν / 2 := by
    have := mul_le_mul_of_nonneg_right hexp.le hb0
    linarith
  have hcore := comparison_core T (20*D*K/scalarW ν D K) (scalarH ν D K/scalarW ν D K)
    (Statement.delta ν / 2) hT y β q hyp hy0 hdy hβ hq hpos hiβ hiq hbβ hbq hsmall ?_
  · intro t ht
    have h := hcore t ht
    refine ⟨by rw [mul_div_assoc]; exact h, lt_of_le_of_lt h hsmall⟩
  · intro t ht hyc
    have hyt : 0 ≤ y t := hyp t (Ioo_subset_Icc_self ht)
    have h12 : 12 * y t ≤ ν * 4 * Real.pi ^ 2 := by
      unfold Statement.delta at hyc
      have : 0 < ν * Real.pi ^ 2 := by positivity
      nlinarith
    have hcub : 12 * (y t)^3 ≤ ν * 4 * Real.pi ^ 2 * (y t)^2 := by
      have := mul_le_mul_of_nonneg_right h12 (sq_nonneg (y t))
      nlinarith
    have := he t ht
    linarith

                                                                                  
theorem local_response_bound (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (f : Velocity) (hf : Statement.ForceAdmissible f) (u : Velocity) (π : Pressure)
    (hu : LocalClassical ν T (movedForce f (chosenDrift ν f)) (fun _ => 0) u π) :
    ∀ t ∈ Icc (0 : ℝ) T, hnorm 3 u t ≤ Statement.responseCap ν f := by
  intro t ht
  obtain ⟨hyc, hy0, hdy, he, hgap⟩ := response_energy_inequality ν T hν hT f hf u π hu
  obtain ⟨hiq, hiβ, hpos, hbq, hbβ⟩ := response_forcing_budget ν hν f hf
  obtain ⟨_, hF0, _, _, _⟩ := clay_force_core f hf
  obtain ⟨hcG, _, hcA⟩ := corrector_props ν hν f hf
  obtain ⟨_, _, _, hAb, _⟩ := drift_response_decomposition ν hν f hf
  have hD : 0 ≤ Statement.primitiveConstant := by
    unfold Statement.primitiveConstant Statement.directionLength; positivity
  have he' : ∀ s ∈ Ioo (0 : ℝ) T,
      (1/2 : ℝ) * deriv (fun s => (hnorm 3 (fun p => u p - corrector ν f p) s)^2) s +
        ν*4*Real.pi^2*(hnorm 3 (fun p => u p - corrector ν f p) s)^2 ≤
      12*(hnorm 3 (fun p => u p - corrector ν f p) s)^3 +
        beta ν f s*(hnorm 3 (fun p => u p - corrector ν f p) s)^2 +
        qForce ν f s*hnorm 3 (fun p => u p - corrector ν f p) s := by
    intro s hs
    have h1 := he s hs
    have h2 := mul_le_mul_of_nonneg_left (hgap s (Ioo_subset_Icc_self hs)) hν.le
    linarith
  have hcmp := zero_safe_comparison ν Statement.primitiveConstant (Statement.forceSize f) T hν hD hF0 hT
    (hnorm 3 (fun p => u p - corrector ν f p)) (beta ν f) (qForce ν f) hyc hy0
    (fun s _ => Real.sqrt_nonneg _) hdy (beta_continuousOn ν hν f hf) (qForce_continuousOn ν hν f hf)
    (fun s hs => ⟨(hpos s hs).2, (hpos s hs).1⟩) hiβ hiq hbβ hbq he' t ht
  have hy := hcmp.2
                                                  
  have hus := slab_slice_smooth T u hu.velocity_smooth t ht
  have hup : ∀ x j, u (x + EuclideanSpace.single j 1, t) = u (x,t) :=
    fun x j => hu.velocity_periodic (x,t) ⟨mem_univ _, ht⟩ j
  have hcs := stepE_slice_smooth _ hcG.smooth t ht.1
  have hcp : ∀ x j, corrector ν f (x + EuclideanSpace.single j 1, t) = corrector ν f (x,t) :=
    fun x j => hcG.periodic (x,t) ⟨mem_univ _, ht.1⟩ j
  have hzs : ContDiff ℝ ∞ (fun x => u (x,t) - corrector ν f (x,t)) := hus.sub hcs
  have hzp : ∀ x j, (fun x => u (x,t) - corrector ν f (x,t)) (x + EuclideanSpace.single j 1) =
      (fun x => u (x,t) - corrector ν f (x,t)) x := fun x j => by simp only; rw [hup, hcp]
  have hadd := sobolevNorm_add_le (fun x => u (x,t) - corrector ν f (x,t)) (fun x => corrector ν f (x,t))
    hzs.continuous hcs.continuous 3 (smooth_sobolev_summable _ hzs hzp 3)
    (smooth_sobolev_summable _ hcs hcp 3)
  have hsplit : hnorm 3 u t ≤ hnorm 3 (fun p => u p - corrector ν f p) t + hnorm 3 (corrector ν f) t := by
    have e : (fun x => u (x,t)) = fun x => (u (x,t) - corrector ν f (x,t)) + corrector ν f (x,t) :=
      funext fun x => (sub_add_cancel _ _).symm
    show Statement.sobolevNorm 3 (fun x => u (x,t)) ≤ _
    rw [e]; exact hadd.2
  have hW1 := escapeSpeed_ge_one ν hν f hF0
  have hc3 : hnorm 3 (corrector ν f) t ≤ Statement.primitiveConstant * Statement.forceSize f := by
    refine (hcA 3 t ht.1).trans (((hAb 3 (by norm_num)).1 t ht.1).trans ?_)
    exact div_le_self (mul_nonneg hD hF0) hW1
  unfold Statement.responseCap
  linarith

                                                                                        
theorem global_drift_base (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    ∃ w : Velocity, ∃ π : Pressure,
      GlobalClassical ν (movedForce f (chosenDrift ν f)) (fun _ => 0) w π ∧
      ∀ t ∈ times, hnorm 3 w t ≤ Statement.responseCap ν f := by
  have hD : 0 ≤ Statement.primitiveConstant := by
    unfold Statement.primitiveConstant Statement.directionLength; positivity
  have hF := (clay_force_core f hf).2.1
  have hM : 0 ≤ Statement.responseCap ν f := by
    unfold Statement.responseCap Statement.delta
    exact add_nonneg (mul_nonneg hD hF) (by positivity)
  exact global_from_apriori_bound ν (Statement.responseCap ν f) (Statement.forceSize f) hν hM hF
    _ (movedForce_globalForce ν hν f hf) (movedForce_hnorm_le ν f hf)
    (fun T hT u π hu => local_response_bound ν T hν hT f hf u π hu)

                                                                                             
theorem pulled_cell_energy (w : Velocity) (hw : Smooth w) (hp : Statement.Periodic w)
    (Y : ℝ → Space) (W M : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hb : ∀ t ∈ times, hnorm 3 w t ≤ M)
    (hs : ∀ t ∈ times, ‖Statement.speed Y t‖ ≤ W) : ∀ t ∈ times,
    IntegrableOn (fun x : Coords => ‖pullVelocity w Y (coordinates.symm x,t)‖^2) Statement.cube ∧
      Real.sqrt (Statement.cubeIntegral (fun x => ‖pullVelocity w Y (x,t)‖^2)) ≤ W+M := by
  exact pulled_cell_energy_core w hw hp Y W M hW hM hb hs

                                                                                                  
theorem escape_from_rest : Statement.CorrectedTheorem3Statement := by
  intro ν hν f hf
  obtain ⟨hbud, hF0, hmean, _, _⟩ := clay_force_budget f hf
  have hW1 := escapeSpeed_ge_one ν hν f hF0
  obtain ⟨_, _, _, _, _, _, hYs, hY0, hV0, hVb, hVt⟩ :=
    smooth_drift_cutoff (Statement.escapeSpeed ν f) hW1
  obtain ⟨w, π, hG, hwb⟩ := global_drift_base ν hν f hf
  have hD : 0 ≤ Statement.primitiveConstant := by
    unfold Statement.primitiveConstant Statement.directionLength; positivity
  have hM : 0 ≤ Statement.responseCap ν f := by
    unfold Statement.responseCap Statement.delta
    exact add_nonneg (mul_nonneg hD hF0) (by positivity)
  have hcell := pulled_cell_energy w hG.velocity_smooth hG.velocity_periodic (chosenDrift ν f)
    (Statement.escapeSpeed ν f) (Statement.responseCap ν f) (by linarith) hM hwb hVb
  refine ⟨pullVelocity w (chosenDrift ν f), w,
    pullPressure π (chosenDrift ν f) (pressureSlope f (chosenDrift ν f)), π, chosenDrift ν f, ?_⟩
  exact
    { budget_valid := hbud
      printed := pullback_printed_solution ν f w π (chosenDrift ν f) hf.force_smooth hmean hYs hY0 hV0 hG
      speed_ge_one := hW1
      base_velocity_smooth := hG.velocity_smooth
      base_pressure_smooth := hG.pressure_smooth
      base_velocity_periodic := hG.velocity_periodic
      base_pressure_periodic := hG.pressure_periodic
      drift_smooth := hYs
      drift_initial := hY0
      drift_initial_speed := hV0
      speed_bound := hVb
      speed_tail := hVt
      velocity_formula := fun z _ => rfl
      pressure_formula := fun z _ => rfl
      response_bound := hwb
      cell_energy_bound := fun t ht => (hcell t ht).2 }

end JustCheckin.A3
