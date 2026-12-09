import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

                                                                              
namespace JustExploringPressure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem increment_constant (p : E → ℝ) (v : E)
    (hp : Differentiable ℝ p)
    (hperiod : ∀ x, fderiv ℝ p (x + v) = fderiv ℝ p x) (x y : E) :
    p (x + v) - p x = p (y + v) - p y := by
  have hs : Differentiable ℝ (fun z => p (z + v) - p z) := by
    fun_prop
  apply is_const_of_fderiv_eq_zero hs _ x y
  intro z
  have hz : HasFDerivAt (fun w => p (w + v) - p w)
      (fderiv ℝ p (z + v) - fderiv ℝ p z) z := by
    exact ((hp (z + v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const v)).sub (hp z).hasFDerivAt
  rw [hz.fderiv, hperiod z, sub_self]

theorem affine_removed_periodic (p : E → ℝ) (a : E →L[ℝ] ℝ) (v : E)
    (hjump : ∀ x, p (x + v) - p x = a v) :
    Function.Periodic (fun x => p x - a x) v := by
  intro x
  have h := hjump x
  change p (x + v) - a (x + v) = p x - a x
  rw [map_add]
  linarith

theorem affine_decomposition (p : E → ℝ) (a : E →L[ℝ] ℝ)
    (hp : Differentiable ℝ p) (periods : Set E)
    (hperiod : ∀ v ∈ periods, ∀ x, fderiv ℝ p (x + v) = fderiv ℝ p x)
    (hvalues : ∀ v ∈ periods, a v = p v - p 0) :
    ∃ q : E → ℝ, Differentiable ℝ q ∧
      (∀ x, p x = q x + a x) ∧
      (∀ v ∈ periods, Function.Periodic q v) := by
  refine ⟨fun x => p x - a x, hp.sub a.differentiable, ?_, ?_⟩
  · intro x
    ring
  · intro v hv
    apply affine_removed_periodic
    intro x
    simpa only [zero_add, hvalues v hv] using
      increment_constant p v hp (hperiod v hv) x 0

theorem translation_transport_cancel (ut transport acceleration lap grad slope drift : E)
    (hpde : ut + transport = lap - (grad + slope))
    (hacceleration : acceleration = -slope) :
    (ut + drift - acceleration) + (transport - drift) = lap - grad := by
  rw [hacceleration]
  calc
    (ut + drift - -slope) + (transport - drift) = (ut + transport) + slope := by abel
    _ = lap - grad := by rw [hpde]; abel

theorem initial_velocity_preserved (u : E → E) (Y velocity : E)
    (hY : Y = 0) (hv : velocity = 0) (x : E) :
    u (x + Y) - velocity = u x := by
  simp [hY, hv]

theorem fluctuation_translation (u : E → E) (mean initialMean drift shift : E)
    (hmean : mean = initialMean + drift) (x : E) :
    (u (x + shift) - drift) - initialMean = u (x + shift) - mean := by
  rw [hmean]
  abel

end JustExploringPressure

#print axioms JustExploringPressure.increment_constant
#print axioms JustExploringPressure.affine_removed_periodic
#print axioms JustExploringPressure.affine_decomposition
#print axioms JustExploringPressure.translation_transport_cancel
#print axioms JustExploringPressure.initial_velocity_preserved
#print axioms JustExploringPressure.fluctuation_translation
