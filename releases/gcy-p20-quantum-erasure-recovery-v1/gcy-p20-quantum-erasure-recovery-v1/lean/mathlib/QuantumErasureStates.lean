import QuantumErasureRecovery
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace QuantumErasure

variable {K : Type*} [Field K] [CharZero K]

def stateSum {n : Nat} (f : Fin n → K) : K :=
  (List.ofFn f).foldl (fun x y => x + y) 0

def stateEncode (rho : Logical → Logical → K) : Physical → Physical → K :=
  fun r s => (1 / 2 : K) *
    stateSum (fun a : Logical => stateSum (fun b : Logical =>
      (W r a : K) * rho a b * (W s b : K)))

def stateErase (j : Fin 4) (rho : Physical → Physical → K) : Survivor → Survivor → K :=
  fun r s => stateSum (fun b : Logical => rho (inserted j b r) (inserted j b s))

def stateAttachZero (rho : Survivor → Survivor → K) : Physical → Physical → K :=
  fun r s => if r.val % 2 = 0 ∧ s.val % 2 = 0 then rho (lowIndex r) (lowIndex s) else 0

def stateRecover (j : Fin 4) (rho : Survivor → Survivor → K) : Logical → Logical → K :=
  fun a b => stateSum (fun s : Survivor =>
    stateAttachZero rho (inverseIndex j (outputIndex s a)) (inverseIndex j (outputIndex s b)))

theorem recovery_all_matrices (j : Fin 4) (rho : Logical → Logical → K) :
    stateRecover j (stateErase j (stateEncode rho)) = rho := by
  fin_cases j <;> funext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [stateRecover, stateErase, stateEncode, stateAttachZero, stateSum,
      W, inserted, inverseIndex, outputIndex, lowIndex, List.ofFn_succ] <;> ring

def recoveryWithReference {d : Nat} (j : Fin 4)
    (rho : (Fin d × Logical) → (Fin d × Logical) → K) :
    (Fin d × Logical) → (Fin d × Logical) → K :=
  fun x y => stateRecover j (stateErase j
    (stateEncode (fun a b => rho (x.1, a) (y.1, b)))) x.2 y.2

theorem recovery_arbitrary_reference {d : Nat} (j : Fin 4)
    (rho : (Fin d × Logical) → (Fin d × Logical) → K) :
    recoveryWithReference j rho = rho := by
  funext x y
  exact congrFun (congrFun (recovery_all_matrices j
    (fun a b => rho (x.1, a) (y.1, b))) x.2) y.2

#print axioms QuantumErasure.stateSum
#print axioms QuantumErasure.stateEncode
#print axioms QuantumErasure.stateErase
#print axioms QuantumErasure.stateAttachZero
#print axioms QuantumErasure.stateRecover
#print axioms QuantumErasure.recovery_all_matrices
#print axioms QuantumErasure.recoveryWithReference
#print axioms QuantumErasure.recovery_arbitrary_reference

end QuantumErasure
