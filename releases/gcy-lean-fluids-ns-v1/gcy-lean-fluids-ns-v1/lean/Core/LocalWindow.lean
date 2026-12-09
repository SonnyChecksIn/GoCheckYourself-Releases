import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

                                                
                                                                                                               

namespace ClayWording.NonlinearSource.LocalWindow

open Set

theorem reciprocal_envelope (a da : ℝ → ℝ) (nu T : ℝ) (hnu : 0 < nu) (hT : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, HasDerivAt a (da t) t)
    (hpos : ∀ t ∈ Icc 0 T, 0 < a t)
    (hrate : ∀ t ∈ Icc 0 T, da t ≤ (a t)^3/(4*nu)) :
    ∀ t ∈ Icc 0 T, 1/(a 0)^2-t/(2*nu) ≤ 1/(a t)^2 := by
  let f := fun t => ((a t)^2)⁻¹ + t/(2*nu)
  let df := fun t => ((a t)^3-4*nu*da t)/(2*nu*(a t)^3)
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t := by
    intro t ht
    have hn : (a t)^2 ≠ 0 := pow_ne_zero _ (ne_of_gt (hpos t ht))
    have hc := ((ha t ht).pow 2).inv hn
    convert hc.add ((hasDerivAt_id t).div_const (2*nu)) using 1
    · rfl
    · dsimp [df]
      field_simp [ne_of_gt hnu, ne_of_gt (hpos t ht)]
      <;> ring
  have hn : ∀ t ∈ Icc 0 T, 0 ≤ df t := by
    intro t ht
    have hb : 4*nu*da t ≤ (a t)^3 := by
      have hh := (le_div_iff₀ (by positivity : 0 < 4*nu)).mp (hrate t ht)
      nlinarith
    have hpa : 0 < a t := hpos t ht
    exact div_nonneg (sub_nonneg.mpr hb) (by positivity)
  have hc : ContinuousOn f (Icc 0 T) := by
    intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn f (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hn t (interior_subset ht))
  intro t ht
  have hle := hm ⟨le_rfl,hT⟩ ht ht.1
  dsimp [f] at hle
  simpa only [zero_div, add_zero, one_div] using (sub_le_iff_le_add.mpr hle)

theorem square_envelope (a a0 nu t : ℝ) (ha : 0 < a) (ha0 : 0 < a0) (hnu : 0 < nu)
    (hdenom : 0 < 1-a0^2*t/(2*nu))
    (hrec : 1/a0^2-t/(2*nu) ≤ 1/a^2) :
    a^2 ≤ a0^2/(1-a0^2*t/(2*nu)) := by
  have hm := mul_le_mul_of_nonneg_right hrec (by positivity : 0 ≤ a^2*a0^2)
  have hleft : (1/a0^2-t/(2*nu))*(a^2*a0^2) =
      (1-a0^2*t/(2*nu))*a^2 := by field_simp <;> ring
  have hright : (1/a^2)*(a^2*a0^2)=a0^2 := by field_simp <;> ring
  rw [hleft,hright] at hm
  apply (le_div_iff₀ hdenom).mpr
  nlinarith

end ClayWording.NonlinearSource.LocalWindow

#print axioms ClayWording.NonlinearSource.LocalWindow.reciprocal_envelope
#print axioms ClayWording.NonlinearSource.LocalWindow.square_envelope
