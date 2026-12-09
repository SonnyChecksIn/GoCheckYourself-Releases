                                              
                                                 
                                                          
                                                                    
                                                                    
                           
import JustCheckin.SlabDefinitions
import JustCheckin.SlabModeSupport
import JustCheckin.SlabUniformCoefficients

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff BigOperators Topology
namespace JustCheckin.A3.ForcePathSupport
open JustCheckin Statement A2

theorem lp_tendsto_of_dominated {α : Type*} {l : Filter α}
    (F : α → H3Vec) (v : H3Vec) (bound : Frequency → ℝ)
    (hsum : Summable bound) (hc : ∀ k, Tendsto (fun t => F t k) l (𝓝 (v k)))
    (hb : ∀ᶠ t in l, ∀ k, ‖F t k - v k‖^2 ≤ bound k) : Tendsto F l (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let D (t : α) : H3Vec := F t - v
  have he (t : α) : ‖D t‖^2 = ∑' k, ‖D t k‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (D t)
  have hc' (k : Frequency) : Tendsto (fun t => ‖D t k‖^2) l (𝓝 0) := by
    have hh := ((hc k).sub (tendsto_const_nhds : Tendsto (fun _ : α => v k) l (𝓝 (v k)))).norm.pow 2
    simpa [D] using hh
  have hb' : ∀ᶠ t in l, ∀ k, ‖‖D t k‖^2‖ ≤ bound k := by
    filter_upwards [hb] with t ht
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖D t k‖)]
    exact ht k
  have hh := tendsto_tsum_of_dominated_convergence hsum hc' hb'
  have hs : Tendsto (fun t => ‖D t‖^2) l (𝓝 0) := by
    simpa only [← he, tsum_zero] using hh
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, D] using h

theorem physical_coefficient_continuous (T : ℝ) (hT : 0 < T) (h : Velocity)
    (hh : ContinuousOn h (slab T)) (k : Frequency) :
    Continuous (fun t : Icc (0 : ℝ) T => Statement.fourierCoefficient (fun x => h (x,t)) k) := by
  let ext (p : Coords × ℝ) : Space :=
    h (coordinates.symm p.1, (ModeSupport.clamp T hT.le p.2 : ℝ))
  have hm : Continuous (fun p : Coords × ℝ =>
      (coordinates.symm p.1, (ModeSupport.clamp T hT.le p.2 : ℝ))) :=
    (coordinates.symm.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp ((ModeSupport.clamp_continuous T hT.le).comp continuous_snd))
  have hext : Continuous ext := hh.comp_continuous hm
    (fun p => ⟨Set.mem_univ _,(ModeSupport.clamp T hT.le p.2).property⟩)
  let Q : ℝ → Coords → CSpace := fun t x => character (-k) x • UniformCoefficientsSupport.complexifyCLM (ext (x,t))
  have hQ : Continuous (Function.uncurry Q) := by
    change Continuous (fun p : ℝ × Coords => character (-k) p.2 • UniformCoefficientsSupport.complexifyCLM (ext (p.2,p.1)))
    have hc : Continuous (fun p : ℝ × Coords => character (-k) p.2) :=
      (character_properties (-k)).2.comp continuous_snd
    have hf : Continuous (fun p : ℝ × Coords => ext (p.2,p.1)) :=
      hext.comp (continuous_snd.prodMk continuous_fst)
    exact hc.smul (UniformCoefficientsSupport.complexifyCLM.continuous.comp' hf)
  have hI : Continuous (fun t => ∫ x in A2.cube, Q t x) :=
    continuous_parametric_integral_of_continuous hQ (by unfold A2.cube; exact isCompact_Icc)
  have ht (t : Icc (0 : ℝ) T) :
      (ModeSupport.clamp T hT.le (t : ℝ) : ℝ) = t := by
    simp only [ModeSupport.clamp, min_eq_right t.property.2, max_eq_right t.property.1]
  have hsame (t : Icc (0 : ℝ) T) :
      (∫ x in A2.cube, Q t x) = Statement.fourierCoefficient (fun x => h (x,t)) k := by
    rw [UniformCoefficientsSupport.fourier_bridge]
    unfold coefficient
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [Q, ext, ht]
    rfl
  have hIt : Continuous (fun t : Icc (0 : ℝ) T => ∫ x in A2.cube, Q t x) :=
    hI.comp continuous_subtype_val
  exact hIt.congr (fun t => hsame t)

theorem slice_model (T : ℝ) (h : Velocity) (hs : ContDiffOn ℝ ∞ h (slab T))
    (hp : PeriodicOn T h) (t : Icc (0 : ℝ) T) :
    ∃ u : H3Vec, dataMatch (fun x => h (x,t)) u := by
  let F : Coords → CSpace := fun x => UniformCoefficientsSupport.complexifyCLM (h (coordinates.symm x,t))
  have hslice : ContDiff ℝ ∞ (fun x : Coords => h (coordinates.symm x,t)) :=
    contDiffOn_univ.mp (hs.comp
      (coordinates.symm.contDiff.prodMk contDiff_const).contDiffOn
      (fun x _ => ⟨Set.mem_univ _,t.property⟩))
  have hF : ContDiff ℝ ∞ F := UniformCoefficientsSupport.complexifyCLM.contDiff.comp hslice
  have hpF : periodicVector F := by
    intro x j
    change UniformCoefficientsSupport.complexifyCLM (h (coordinates.symm (x + Pi.single j 1),t)) = _
    rw [UniformCoefficientsSupport.coords_symm_add_single, hp (coordinates.symm x,(t : ℝ)) ⟨Set.mem_univ _,t.property⟩ j]
  obtain ⟨u, ⟨hcoef, _⟩, _⟩ := smooth_physical_roundtrip F hF hpF
  refine ⟨u, ?_⟩
  intro k
  rw [hcoef k, UniformCoefficientsSupport.fourier_bridge]
  rfl

theorem model_mean_reality (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hm : Statement.cubeIntegral v = 0) (u : H3Vec) (hc : dataMatch v u) :
    u 0 = 0 ∧ ∀ k j, u (-k) j = star (u k j) := by
  let F : Coords → CSpace := fun x => UniformCoefficientsSupport.complexifyCLM (v (coordinates.symm x))
  have hvc : ContDiff ℝ ∞ (fun x : Coords => v (coordinates.symm x)) := hv.comp coordinates.symm.contDiff
  have hF : ContDiff ℝ ∞ F := UniformCoefficientsSupport.complexifyCLM.contDiff.comp hvc
  have hcoef (k : Frequency) : physicalCoefficient u k = coefficient F k := by
    rw [hc k,UniformCoefficientsSupport.fourier_bridge]
    rfl
  constructor
  · have h0 : coefficient F 0 = 0 := by
      unfold coefficient
      have hc0 : ∀ x, character (-0) x = 1 := by intro x; simp [character, phase]
      simp only [hc0,one_smul,F]
      have hi : IntegrableOn (fun x : Coords => v (coordinates.symm x)) A2.cube := hvc.continuous.integrableOn_Icc
      rw [UniformCoefficientsSupport.complexifyCLM.integral_comp_comm hi]
      change UniformCoefficientsSupport.complexifyCLM (Statement.cubeIntegral v) = 0
      rw [hm,map_zero]
    rw [UniformCoefficientsSupport.h3_eq_lambda_smul u 0,hcoef 0,h0,smul_zero]
  · intro k j
    rw [UniformCoefficientsSupport.h3_eq_lambda_smul u (-k),UniformCoefficientsSupport.h3_eq_lambda_smul u k,lambda_neg,hcoef,hcoef]
    have hcomp (q : Frequency) : coefficient F q j = ∫ x in A2.cube, character (-q) x * F x j :=
      UniformCoefficientsSupport.coefficient_component F hF.continuous q j
    have hreal : ∀ x, star (F x j) = F x j := by intro x; simp [F,UniformCoefficientsSupport.complexifyCLM]
    show (((lambda k^3 : ℝ) : ℂ)) * coefficient F (-k) j =
      star ((((lambda k^3 : ℝ) : ℂ)) * coefficient F k j)
    rw [star_mul',Complex.star_def,Complex.conj_ofReal,hcomp,hcomp,← Complex.star_def]
    congr 1
    rw [Complex.star_def,← integral_conj]
    congr 1
    funext x
    have h1 := UniformCoefficientsSupport.star_character k x
    have h2 := hreal x
    rw [Complex.star_def] at h1 h2
    rw [map_mul,h1,h2,neg_neg]

theorem projected_good (u : H3Vec) (h0 : u 0 = 0)
    (hr : ∀ k j, u (-k) j = star (u k j)) : GoodCoefficients (lerayH3 u) := by
  have he (k : Frequency) : lerayH3 u k = lerayMode k (u k) := rfl
  have hp (k : Frequency) (v : CSpace) : lerayMode k v =
      v - (((kSq k : ℂ)⁻¹ * frequencyDot k v) • frequencyComplex k) := by
    change lerayLinear k v = _
    simp [lerayLinear,smul_smul]
  refine ⟨?_,?_,?_⟩
  · rw [he,h0,map_zero]
  · intro k j
    have hd : frequencyDot (-k) (u (-k)) = -star (frequencyDot k (u k)) := by
      simp [frequencyDot,hr]
    rw [he,he,hp,hp]
    simp [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hr,kSq_neg,hd,
      frequencyComplex,Complex.star_def]
    <;> ring
  · intro k
    have hq : frequencyDot k (frequencyComplex k) = (kSq k : ℂ) := by
      simp [frequencyDot,frequencyComplex,kSq,Fin.sum_univ_succ,pow_two]
      <;> push_cast
      <;> ring
    have hd : frequencyDot k (lerayMode k (u k)) = 0 := by
      rw [hp,map_sub,map_smul,hq]
      by_cases hk : kSq k = 0
      · have hk0 : k = 0 := by
          funext j
          have hj : (k j : ℝ)^2 ≤ kSq k :=
            Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j)
          have hz : (k j : ℝ) = 0 := by rw [hk] at hj; nlinarith [sq_nonneg (k j : ℝ)]
          exact_mod_cast hz
        subst k
        simp [frequencyDot]
      · have hkC : (kSq k : ℂ) ≠ 0 := by exact_mod_cast hk
        simp only [smul_eq_mul]
        field_simp
        <;> ring
    have hd' : frequencyDot k (lerayH3 u k) = 0 := by rw [he]; exact hd
    simpa [frequencyDot] using hd'

theorem norm_of_match (v : Space → Space) (u : H3Vec) (hc : dataMatch v u) :
    ‖u‖ = Statement.sobolevNorm 3 v := by
  change (∀ k, physicalCoefficient u k = Statement.fourierCoefficient v k) at hc
  unfold Statement.sobolevNorm Statement.sobolevSquare
  simp only [show 2*3=6 from rfl]
  simp_rw [← hc]
  rw [← (weighted_norm_identity u).2,Real.sqrt_sq_eq_abs,abs_norm]

end JustCheckin.A3.ForcePathSupport
