import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
/- Author: Sonny. -/
set_option autoImplicit false
namespace CNFIncidence
theorem factorization {R : Type*} [CommRing R] (yj yh f rest m : R) :
    m*(yj*yh*(f*rest)) = (yj*f)*(m*yh*rest) := by ring
theorem degree_account (width extra : ℕ) (hw : 1 ≤ width) :
    2+1+(width-1)+extra = width+2+extra := by omega
#print axioms CNFIncidence.factorization
#print axioms CNFIncidence.degree_account
end CNFIncidence
