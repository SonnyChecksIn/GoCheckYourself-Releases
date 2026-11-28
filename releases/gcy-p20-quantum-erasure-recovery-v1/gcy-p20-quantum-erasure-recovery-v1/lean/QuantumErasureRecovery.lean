import QuantumErasureData

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace QuantumErasure

def inverseIndex (j : Fin 4) (r : Physical) : Physical :=
  if j.val < 2 then
    (#[0, 6, 2, 4, 7, 1, 5, 3, 14, 8, 12, 10, 9, 15, 11, 13] : Array Physical)[r.val]'r.isLt
  else
    (#[0, 12, 14, 2, 4, 8, 10, 6, 13, 1, 3, 15, 9, 5, 7, 11] : Array Physical)[r.val]'r.isLt

def recoveryUnitary (j : Fin 4) : Mat 16 16 :=
  fun r s => if s = inverseIndex j r then 1 else 0

def lowIndex (r : Physical) : Survivor := ⟨r.val / 2, by omega⟩

def outputIndex (s : Survivor) (a : Logical) : Physical :=
  ⟨2 * s.val + a.val, by omega⟩

def attachZero (A : Mat 8 8) : Mat 16 16 :=
  fun r s => if r.val % 2 = 0 ∧ s.val % 2 = 0 then A (lowIndex r) (lowIndex s) else 0

def unitaryConjugation (j : Fin 4) (A : Mat 16 16) : Mat 16 16 :=
  fun r s => A (inverseIndex j r) (inverseIndex j s)

def recover (j : Fin 4) (A : Mat 8 8) : Mat 2 2 :=
  fun a b => sumFin (fun s : Survivor =>
    unitaryConjugation j (attachZero A) (outputIndex s a) (outputIndex s b))

theorem inverse_injective :
    ∀ (j : Fin 4) (r s : Physical),
      inverseIndex j r = inverseIndex j s → r = s := by
  decide

theorem inverse_surjective :
    ∀ (j : Fin 4) (r : Physical), ∃ s : Physical, inverseIndex j s = r := by
  decide

theorem unitary_early_entries :
    ∀ r s : Physical,
      mul (transpose (recoveryUnitary 0)) (recoveryUnitary 0) r s = eye 16 r s ∧
      mul (recoveryUnitary 0) (transpose (recoveryUnitary 0)) r s = eye 16 r s := by
  decide

theorem unitary_late_entries :
    ∀ r s : Physical,
      mul (transpose (recoveryUnitary 2)) (recoveryUnitary 2) r s = eye 16 r s ∧
      mul (recoveryUnitary 2) (transpose (recoveryUnitary 2)) r s = eye 16 r s := by
  decide

theorem recovery_unitary_entries :
    ∀ (j : Fin 4) (r s : Physical),
      mul (transpose (recoveryUnitary j)) (recoveryUnitary j) r s = eye 16 r s ∧
      mul (recoveryUnitary j) (transpose (recoveryUnitary j)) r s = eye 16 r s := by
  intro j
  exact Fin.cases unitary_early_entries (fun a =>
    Fin.cases unitary_early_entries (fun b =>
      Fin.cases unitary_late_entries (fun c =>
        Fin.cases unitary_late_entries (fun z => Fin.elim0 z) c) b) a) j

theorem recovery_basis_entries :
    ∀ (j : Fin 4) (a b i k : Logical),
      recover j (erase j (encodedScaled (logicalUnit a b))) i k =
        2 * logicalUnit a b i k := by
  decide

theorem recovery_basis (j : Fin 4) (a b : Logical) :
    recover j (erase j (encodedScaled (logicalUnit a b))) =
      fun i k => 2 * logicalUnit a b i k := by
  funext i k
  exact recovery_basis_entries j a b i k

end QuantumErasure
