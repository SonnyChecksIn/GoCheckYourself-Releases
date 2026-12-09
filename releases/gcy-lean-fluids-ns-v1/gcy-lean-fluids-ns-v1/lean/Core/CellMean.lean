import ConstructionMean

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
namespace CellMean
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

def center : Space := toSpace (fun _ => -(1/2 : ℝ))
def affine (y : Coords) : Space := toSpace y + center

@[simp] theorem center_apply (i : Fin 3) : center i = -(1/2 : ℝ) := rfl
@[simp] theorem toSpace_symm_apply (x : Space) (i : Fin 3) : toSpace.symm x i = x i := rfl

theorem affine_measurePreserving : MeasurePreserving affine := by
  exact (measurePreserving_add_right volume center).comp (PiLp.volume_preserving_toLp (Fin 3))

theorem affine_measurableEmbedding : MeasurableEmbedding affine := by
  exact (Homeomorph.addRight center).measurableEmbedding.comp toSpace.toHomeomorph.measurableEmbedding

theorem affine_image_cube : affine '' cube = NavierStokes.PeriodicPaper.fundamentalCube := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    have hlo : 0 ≤ y i := hy.1 i
    have hhi : y i ≤ 1 := hy.2 i
    change |y i + (-(1/2 : ℝ))| ≤ 1/2
    rw [abs_le]
    constructor <;> linarith
  · intro hx
    refine ⟨toSpace.symm (x-center),?_,?_⟩
    · constructor
      · intro i
        have hl := (abs_le.mp (hx i)).1
        simp only [toSpace_symm_apply,PiLp.sub_apply,center_apply,Pi.zero_apply,sub_neg_eq_add]
        linarith
      · intro i
        have hh := (abs_le.mp (hx i)).2
        simp only [toSpace_symm_apply,PiLp.sub_apply,center_apply,Pi.one_apply,sub_neg_eq_add]
        linarith
    · simp only [affine,ContinuousLinearEquiv.apply_symm_apply,sub_add_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact coordinates for the centered cell integral. -/
theorem centered_integral_eq_cubeIntegral (g : Space → E) :
    (∫ x in NavierStokes.PeriodicPaper.fundamentalCube, g x) =
      cubeIntegral (fun x => g (x+center)) := by
  rw [← affine_image_cube]
  have h := affine_measurePreserving.setIntegral_image_emb affine_measurableEmbedding g cube
  exact h

@[simp] theorem cubeIntegral_const (v : E) : cubeIntegral (fun _ : Space => v) = v := by
  have hv : (volume : Measure Coords) cube = 1 := by
    simp [cube,Real.volume_Icc_pi]
  unfold cubeIntegral
  rw [integral_const]
  simp [cubeMeasure,Measure.real,hv]

#print axioms affine_image_cube
#print axioms centered_integral_eq_cubeIntegral
#print axioms cubeIntegral_const
end CellMean
