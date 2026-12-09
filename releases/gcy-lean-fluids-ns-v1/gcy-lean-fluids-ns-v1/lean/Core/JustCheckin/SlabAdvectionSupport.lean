                                              
                                                                  
                                                                 
                                                               
                                                          
import JustCheckin.SlabDefinitions
import JustCheckin.SlabUniformCoefficients
import JustCheckin.SlabTensorDifferentialSupport

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace JustCheckin.A3.AdvectionSupport
open JustCheckin Statement TensorDifferentialSupport

theorem divergence_component (k : Frequency) (Q : CTensor) (i : Fin 3) :
    divergenceLinear k Q i = ∑ j : Fin 3, A2.frequencyFactor k j * Q (i,j) := by
  fin_cases i
  all_goals simp [divergenceLinear,A2.frequencyFactor,Fin.sum_univ_succ,
    PiLp.single_apply,Pi.single_apply,PiLp.smul_apply,smul_eq_mul]

theorem advection_coefficient (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x+EuclideanSpace.single j 1)=v x)
    (hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ v x (EuclideanSpace.single j 1)) j = 0)
    (k : Frequency) :
    Statement.fourierCoefficient (fun x => fderiv ℝ v x (v x)) k =
      divergenceLinear k (tensorCoefficient (fun x => A1.outer
        (Statement.complexify (v (coordinates.symm x)))
        (Statement.complexify (v (coordinates.symm x)))) k) := by
  let F : Coords → CTensor := fun x => A1.outer
    (Statement.complexify (v (coordinates.symm x)))
    (Statement.complexify (v (coordinates.symm x)))
  have hF : ContDiff ℝ ∞ F := by
    let M : (Fin 3×Fin 3 → ℂ) →L[ℝ] CTensor :=
      (EuclideanSpace.equiv (Fin 3×Fin 3) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
    have hq : ContDiff ℝ ∞ (fun x : Coords => fun ij : Fin 3×Fin 3 =>
        component v ij.1 x * component v ij.2 x) :=
      contDiff_pi.mpr (fun ij => (component_smooth v hv ij.1).mul (component_smooth v hv ij.2))
    exact M.contDiff.comp hq
  have hT (i j : Fin 3) : tensorCoefficient F k (i,j) =
      A2.scalarCoefficient (fun x => component v i x * component v j x) k := by
    have hi : IntegrableOn (fun x : Coords => A2.character (-k) x • F x) A2.cube :=
      ((A2.character_properties (-k)).2.smul hF.continuous).integrableOn_Icc
    have he := (EuclideanSpace.proj (i,j) : CTensor →L[ℂ] ℂ).integral_comp_comm hi
    have he' : tensorCoefficient F k (i,j) = ∫ x in A2.cube, A2.character (-k) x * F x (i,j) := by
      simpa [tensorCoefficient] using he.symm
    rw [he']
    unfold A2.scalarCoefficient
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    rfl
  have hAdv : Continuous (fun x : Space => fderiv ℝ v x (v x)) :=
    (hv.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk hv.continuous)
  let Q : Coords → CSpace := fun x => UniformCoefficientsSupport.complexifyCLM
    (fderiv ℝ v (coordinates.symm x) (v (coordinates.symm x)))
  have hQ : Continuous Q := UniformCoefficientsSupport.complexifyCLM.continuous.comp
    (hAdv.comp coordinates.symm.continuous)
  ext i
  rw [UniformCoefficientsSupport.fourier_bridge]
  change A2.coefficient Q k i = divergenceLinear k (tensorCoefficient F k) i
  rw [UniformCoefficientsSupport.coefficient_component Q hQ k i,divergence_component]
  have he : (fun x => A2.character (-k) x * Q x i) = fun x => A2.character (-k) x *
      ((fderiv ℝ v (coordinates.symm x) (v (coordinates.symm x))) i : ℂ) := by funext x;rfl
  rw [he]
  change A2.scalarCoefficient _ k = _
  rw [advection_component_coefficient v hv hp hdiv i k]
  apply Finset.sum_congr rfl
  intro j _
  rw [hT]

end JustCheckin.A3.AdvectionSupport
