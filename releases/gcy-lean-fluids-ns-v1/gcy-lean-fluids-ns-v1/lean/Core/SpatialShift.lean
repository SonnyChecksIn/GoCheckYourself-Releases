import NavierStokes.R3.ProblemStatement
import NavierStokes.ResidualRegularity

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace SpatialShift
open NavierStokes.ProblemStatement

def field {E : Type*} (c : Space) (F : SpaceTime → E) : SpaceTime → E :=
  fun z => F (z.1,z.2+c)

theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Space) {F : SpaceTime → E} (hF : ContDiffOn ℝ ∞ F futureDomain) :
    ContDiffOn ℝ ∞ (field c F) futureDomain := by
  have hm : ContDiff ℝ ∞ (fun z : SpaceTime => (z.1,z.2+c)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  exact hF.comp hm.contDiffOn (fun z hz => ⟨hz.1,mem_univ _⟩)
theorem periodic {E : Type*} (c : Space) {F : SpaceTime → E} {I : Set ℝ}
    (hF : UnitSpatialPeriodsOn I F) : UnitSpatialPeriodsOn I (field c F) := by
  intro t ht x i
  simpa only [field,add_assoc,add_comm c (coordinateVector i)] using hF t ht (x+c) i

theorem time (c : Space) (u : VelocityField) (t : ℝ) (x : Space) :
    temporalDerivative (field c u) t x = temporalDerivative u t (x+c) := rfl

theorem spatial (c : Space) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDerivative (field c u) t x = spatialDerivative u t (x+c) := by
  unfold spatialDerivative field
  exact fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : Space => u (t,y)) c

theorem advection_eq (c : Space) (u : VelocityField) (t : ℝ) (x : Space) :
    advection (field c u) t x = advection u t (x+c) := by
  simp only [advection,spatial,field]

theorem divergence_eq (c : Space) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence (field c u) t x = spatialDivergence u t (x+c) := by
  simp only [spatialDivergence,spatial]

theorem gradient_eq (c : Space) (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient (field c p) t x = pressureGradient p t (x+c) := by
  simp only [pressureGradient,field]
  rw [fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : Space => p (t,y)) c]

theorem laplacian_eq (c : Space) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialLaplacian (field c u) t x = spatialLaplacian u t (x+c) := by
  unfold spatialLaplacian
  simp_rw [spatial]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun y : Space => spatialDerivative u t y (coordinateVector i)) c]

theorem residual_eq (c : Space) (ν : ℝ) (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν (field c u) (field c p) t x =
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t (x+c) := by
  simp only [NavierStokesR3.ProblemStatement.navierStokesResidual,time,advection_eq,
    laplacian_eq,gradient_eq]

#print axioms smooth
#print axioms periodic
#print axioms residual_eq
end SpatialShift
