import ShearMatrixV2
import Mathlib.Analysis.Polynomial.Basic

                                                                                     
set_option autoImplicit false
namespace PhaseDominance
open ShearMatrixV2

theorem rational_phase_witness (a c : Rat) (hc : 0<c) :
    ∃ T : Rat, 0<T ∧ a-2*c*T<0 ∧ 0<a+2*c*T := by
  let T : Rat := (|a|+1)/(2*c)
  have hp : 0<T := by dsimp [T]; positivity
  have he : 2*c*T=|a|+1 := by
    dsimp [T]
    field_simp
  refine ⟨T,hp,?_,?_⟩ <;> nlinarith [le_abs_self a,neg_abs_le a]

theorem all_level_phase_witness (k : Nat) (a : Rat) :
    ∃ T : Rat, 0<T ∧ a-2*matrix k 2 (2+(k:Int))*T<0 ∧
      0<a+2*matrix k 2 (2+(k:Int))*T :=
  rational_phase_witness a _ (matrix_top_positive k)

theorem negative_leading_unbounded (P : Polynomial Real)
    (hd : 0<P.degree) (hc : P.leadingCoeff<0) (bound : Real) :
    ∃ A : Real, 0<A ∧ P.eval A<bound := by
  have ht := P.tendsto_atBot_of_leadingCoeff_nonpos hd hc.le
  have he : ∀ᶠ A in Filter.atTop, P.eval A<bound :=
    ht.eventually (Filter.eventually_lt_atBot bound)
  have hp : ∀ᶠ A : Real in Filter.atTop, 0<A := Filter.eventually_gt_atTop 0
  exact (hp.and he).exists

#print axioms rational_phase_witness
#print axioms all_level_phase_witness
#print axioms negative_leading_unbounded
end PhaseDominance
