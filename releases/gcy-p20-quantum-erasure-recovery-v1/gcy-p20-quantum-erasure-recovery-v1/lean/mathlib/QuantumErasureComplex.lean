import QuantumErasureStates
import Mathlib.Data.Complex.Basic

namespace QuantumErasure

theorem recovery_complex (j : Fin 4) (rho : Logical → Logical → ℂ) :
    stateRecover j (stateErase j (stateEncode rho)) = rho :=
  recovery_all_matrices j rho

theorem recovery_complex_reference {d : Nat} (j : Fin 4)
    (rho : (Fin d × Logical) → (Fin d × Logical) → ℂ) :
    recoveryWithReference j rho = rho :=
  recovery_arbitrary_reference j rho

theorem exists_exact_recovery (j : Fin 4) :
    ∃ D : ((Survivor → Survivor → ℂ) → Logical → Logical → ℂ),
      ∀ rho : Logical → Logical → ℂ,
        D (stateErase j (stateEncode rho)) = rho := by
  exact ⟨stateRecover j, fun rho => recovery_complex j rho⟩

#print axioms QuantumErasure.recovery_complex
#print axioms QuantumErasure.recovery_complex_reference
#print axioms QuantumErasure.exists_exact_recovery

end QuantumErasure
