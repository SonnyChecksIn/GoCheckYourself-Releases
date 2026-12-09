import HeatSmoothing
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set
open scoped ContDiff
namespace ForcedBreakdown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sliceDirectional (v : E) (F : ℝ × E → ℂ) (z : ℝ × E) : ℂ :=
  fderiv ℝ (fun y => F (z.1,y)) z.2 v

theorem sliceDirectional_eq {F : ℝ × E → ℂ} {t : ℝ} {x : E}
    (hF : DifferentiableAt ℝ F (t,x)) (v : E) :
    sliceDirectional v F (t,x) = fderiv ℝ F (t,x) (0,v) := by
  have hd := hF.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  change (fderiv ℝ (F ∘ Prod.mk t) x) v = _
  rw [hd.fderiv]
  rfl

theorem sliceDirectional_smoothOn {I : Set ℝ} {F : ℝ × E → ℂ}
    (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) (v : E) :
    ContDiffOn ℝ ∞ (sliceDirectional v F) (I ×ˢ univ) := by
  have hopen : IsOpen (I ×ˢ (univ : Set E)) := hI.prod isOpen_univ
  have hfd := (contDiffOn_infty_iff_fderiv_of_isOpen hopen).mp hF
  have hh : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z (0,v)) (I ×ˢ univ) :=
    hfd.2.clm_apply contDiffOn_const
  apply hh.congr
  intro z hz
  exact sliceDirectional_eq ((hF.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)) v

def sliceElliptic (c : ℂ) (v : E) (F : ℝ × E → ℂ) (z : ℝ × E) : ℂ :=
  F z-c*sliceDirectional v (sliceDirectional v F) z

theorem sliceElliptic_smoothOn {I : Set ℝ} {F : ℝ × E → ℂ}
    (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) (c : ℂ) (v : E) :
    ContDiffOn ℝ ∞ (sliceElliptic c v F) (I ×ˢ univ) :=
  hF.sub (contDiffOn_const.mul (sliceDirectional_smoothOn hI (sliceDirectional_smoothOn hI hF v) v))

def threeSliceElliptic (c : ℂ) (v0 v1 v2 : E) (F : ℝ × E → ℂ) : ℝ × E → ℂ :=
  sliceElliptic c v0 (sliceElliptic c v1 (sliceElliptic c v2 F))

theorem threeSliceElliptic_smoothOn {I : Set ℝ} {F : ℝ × E → ℂ}
    (hI : IsOpen I) (hF : ContDiffOn ℝ ∞ F (I ×ˢ univ)) (c : ℂ) (v0 v1 v2 : E) :
    ContDiffOn ℝ ∞ (threeSliceElliptic c v0 v1 v2 F) (I ×ˢ univ) :=
  sliceElliptic_smoothOn hI (sliceElliptic_smoothOn hI (sliceElliptic_smoothOn hI hF c v2) c v1) c v0

#print axioms sliceDirectional_eq
#print axioms sliceDirectional_smoothOn
#print axioms sliceElliptic_smoothOn
#print axioms threeSliceElliptic_smoothOn
end ForcedBreakdown
