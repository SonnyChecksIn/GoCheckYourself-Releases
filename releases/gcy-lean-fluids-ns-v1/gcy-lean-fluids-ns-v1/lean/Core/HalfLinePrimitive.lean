import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Lattice

                                                                     
noncomputable section
open Set
open scoped ContDiff

namespace JustExploringPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extension (f : ℝ → E) (t : ℝ) : E := f (max t 0)

def primitive (f : ℝ → E) (t : ℝ) : E := ∫ s in (0 : ℝ)..t, extension f s

theorem continuous_extension {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) :
    Continuous (extension f) := by
  exact hf.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)

theorem primitive_hasDerivAt {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) (t : ℝ) :
    HasDerivAt (primitive f) (extension f t) t := by
  have hc := continuous_extension hf
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem derivative_primitive {f : ℝ → E} (hf : ContinuousOn f (Ici 0))
    {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (primitive f) (Ici 0) t = f t := by
  have h := (primitive_hasDerivAt hf t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 t ht)
  simpa [extension, max_eq_left (show 0 ≤ t from ht)] using h

theorem smooth_primitive {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ici 0)) :
    ContDiffOn ℝ ∞ (primitive f) (Ici 0) := by
  apply (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
  refine ⟨?_, ?_⟩
  · intro t ht
    exact (primitive_hasDerivAt hf.continuousOn t).differentiableAt.differentiableWithinAt
  · exact hf.congr (fun t ht => derivative_primitive hf.continuousOn ht)

theorem primitive_zero (f : ℝ → E) : primitive f 0 = 0 := by
  simp [primitive]

def normalizationPath (slope : ℝ → E) : ℝ → E :=
  primitive (primitive (fun t => -slope t))

theorem normalizationPath_smooth {slope : ℝ → E}
    (hs : ContDiffOn ℝ ∞ slope (Ici 0)) :
    ContDiffOn ℝ ∞ (normalizationPath slope) (Ici 0) :=
  smooth_primitive (smooth_primitive hs.neg)

theorem normalizationPath_speed {slope : ℝ → E}
    (hs : ContDiffOn ℝ ∞ slope (Ici 0)) {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (normalizationPath slope) (Ici 0) t = primitive (fun s => -slope s) t :=
  derivative_primitive (smooth_primitive hs.neg).continuousOn ht

theorem normalizationPath_acceleration {slope : ℝ → E}
    (hs : ContDiffOn ℝ ∞ slope (Ici 0)) {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (derivWithin (normalizationPath slope) (Ici 0)) (Ici 0) t = -slope t := by
  have he : EqOn (derivWithin (normalizationPath slope) (Ici 0))
      (primitive (fun s => -slope s)) (Ici 0) := fun s hs' => normalizationPath_speed hs hs'
  rw [derivWithin_congr he (he ht)]
  exact derivative_primitive hs.neg.continuousOn ht

theorem normalizationPath_initial (slope : ℝ → E) : normalizationPath slope 0 = 0 :=
  primitive_zero _

theorem normalizationPath_initial_speed {slope : ℝ → E}
    (hs : ContDiffOn ℝ ∞ slope (Ici 0)) :
    derivWithin (normalizationPath slope) (Ici 0) 0 = 0 := by
  rw [normalizationPath_speed hs (by simp), primitive_zero]

end JustExploringPath

#print axioms JustExploringPath.continuous_extension
#print axioms JustExploringPath.primitive_hasDerivAt
#print axioms JustExploringPath.derivative_primitive
#print axioms JustExploringPath.smooth_primitive
#print axioms JustExploringPath.primitive_zero
#print axioms JustExploringPath.normalizationPath_smooth
#print axioms JustExploringPath.normalizationPath_speed
#print axioms JustExploringPath.normalizationPath_acceleration
#print axioms JustExploringPath.normalizationPath_initial
#print axioms JustExploringPath.normalizationPath_initial_speed
