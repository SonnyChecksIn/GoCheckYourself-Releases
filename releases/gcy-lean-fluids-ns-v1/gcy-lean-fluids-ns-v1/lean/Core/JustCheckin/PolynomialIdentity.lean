                                                                           
                                                                         
                                                                         
                                                              
  
import Mathlib.Tactic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators
namespace JustCheckin.PolynomialIdentity

def order (a : Fin 3 → Fin 4) : ℕ := ∑ j, (a j : ℕ)
def multiWeight (a : Fin 3 → Fin 4) : ℕ :=
  Nat.factorial 3 / (Nat.factorial (3 - order a) * ∏ j, Nat.factorial (a j : ℕ))

theorem identity (q : Fin 3 → ℝ) :
    (∑ a : Fin 3 → Fin 4, if order a ≤ 3 then
      (multiWeight a : ℝ) * ∏ i : Fin 3, (q i) ^ (2 * (a i : ℕ)) else 0) =
    (1 + (q 0)^2 + (q 1)^2 + (q 2)^2)^3 := by
  classical
  let modes : Finset (Fin 3 → Fin 4) := {![0,0,0], ![0,0,1], ![0,0,2], ![0,0,3], ![0,1,0], ![0,1,1], ![0,1,2], ![0,1,3], ![0,2,0], ![0,2,1], ![0,2,2], ![0,2,3], ![0,3,0], ![0,3,1], ![0,3,2], ![0,3,3], ![1,0,0], ![1,0,1], ![1,0,2], ![1,0,3], ![1,1,0], ![1,1,1], ![1,1,2], ![1,1,3], ![1,2,0], ![1,2,1], ![1,2,2], ![1,2,3], ![1,3,0], ![1,3,1], ![1,3,2], ![1,3,3], ![2,0,0], ![2,0,1], ![2,0,2], ![2,0,3], ![2,1,0], ![2,1,1], ![2,1,2], ![2,1,3], ![2,2,0], ![2,2,1], ![2,2,2], ![2,2,3], ![2,3,0], ![2,3,1], ![2,3,2], ![2,3,3], ![3,0,0], ![3,0,1], ![3,0,2], ![3,0,3], ![3,1,0], ![3,1,1], ![3,1,2], ![3,1,3], ![3,2,0], ![3,2,1], ![3,2,2], ![3,2,3], ![3,3,0], ![3,3,1], ![3,3,2], ![3,3,3]}
  have hall : (Finset.univ : Finset (Fin 3 → Fin 4)) = modes := by
    decide
  rw [hall]
  norm_num (config := { maxSteps := 2000000 }) [modes, order, multiWeight, Fin.sum_univ_succ, Fin.prod_univ_succ]
  <;> ring

end JustCheckin.PolynomialIdentity
