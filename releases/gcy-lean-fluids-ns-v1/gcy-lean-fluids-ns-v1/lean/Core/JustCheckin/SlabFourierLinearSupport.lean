                                              
                                                                  
                                                                    
                                                                             
                           
import JustCheckin.SlabDefinitions
import JustCheckin.SlabUniformCoefficients

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace JustCheckin.A3.FourierLinearSupport
open JustCheckin Statement

theorem complexify_eq (v : Space) : UniformCoefficientsSupport.complexifyCLM v = Statement.complexify v := by
  ext j
  rfl

theorem real_smul_complex (r : ℝ) (v : CSpace) : (r : ℂ) • v = r • v := by
  ext j
  simp [PiLp.smul_apply,Complex.real_smul]

theorem coefficient_add (v w : Space → Space) (hv : Continuous v) (hw : Continuous w) (k : Frequency) :
    Statement.fourierCoefficient (fun x => v x + w x) k =
      Statement.fourierCoefficient v k + Statement.fourierCoefficient w k := by
  simp_rw [UniformCoefficientsSupport.fourier_bridge]
  let C := UniformCoefficientsSupport.complexifyCLM
  have hi (q : Space → Space) (hq : Continuous q) : IntegrableOn
      (fun x : Coords => A2.character (-k) x • C (q (coordinates.symm x))) A2.cube :=
    ((A2.character_properties (-k)).2.smul
      (C.continuous.comp (hq.comp coordinates.symm.continuous))).integrableOn_Icc
  change (∫ x in A2.cube, A2.character (-k) x • C (v (coordinates.symm x) + w (coordinates.symm x))) = _
  simp_rw [map_add,smul_add]
  rw [integral_add (hi v hv) (hi w hw)]
  rfl

theorem coefficient_neg (v : Space → Space) (k : Frequency) :
    Statement.fourierCoefficient (fun x => -v x) k = -Statement.fourierCoefficient v k := by
  simp_rw [UniformCoefficientsSupport.fourier_bridge]
  change (∫ x in A2.cube, A2.character (-k) x • UniformCoefficientsSupport.complexifyCLM (-v (coordinates.symm x))) = _
  simp_rw [map_neg,smul_neg]
  rw [integral_neg]
  rfl

theorem coefficient_sub (v w : Space → Space) (hv : Continuous v) (hw : Continuous w) (k : Frequency) :
    Statement.fourierCoefficient (fun x => v x - w x) k =
      Statement.fourierCoefficient v k - Statement.fourierCoefficient w k := by
  simp only [sub_eq_add_neg]
  rw [coefficient_add v (fun x => -w x) hv hw.neg k,coefficient_neg]

theorem coefficient_smul (r : ℝ) (v : Space → Space) (k : Frequency) :
    Statement.fourierCoefficient (fun x => r • v x) k = (r : ℂ) • Statement.fourierCoefficient v k := by
  simp_rw [UniformCoefficientsSupport.fourier_bridge]
  change (∫ x in A2.cube, A2.character (-k) x • UniformCoefficientsSupport.complexifyCLM (r • v (coordinates.symm x))) = _
  simp_rw [map_smul,← real_smul_complex,smul_smul]
  unfold A2.coefficient
  simp_rw [← complexify_eq]
  rw [← integral_smul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp only [smul_smul]
  congr 1
  ring

end JustCheckin.A3.FourierLinearSupport
