/- Author: Sonny. Parameterized reduction and a semantic wrong-table counterexample.
   Author: Sonny. -/
import Encoding
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace GCY.ShaHardness
open GCY.ShaReference
open GCY.Sha256Reference

theorem compile_correct_for (q : Bool → Bool → Digest256)
    (law : ∀ a b, bit2 (q a b) = nand a b) (C : Circuit) :
    CircuitSAT C ↔ ∃ d, HashSolution (compile C).network q bit2 d := by
  exact (circuit_boolean_iff C).trans ((triple_exists_iff (booleanNetwork C)).symm.trans
    (hash_exists_iff (triple (booleanNetwork C)) q bit2 law).symm)

def wrongQ (a b : Bool) : Digest256 :=
  if a = false ∧ b = false then observedQ true true else observedQ a b

theorem wrongQ_zero_bit : bit2 (wrongQ false false) = false := by decide

theorem wrongQ_every_network_consistent {I : Type} (N : Network I) :
    ∃ d, HashSolution N wrongQ bit2 d := by
  refine ⟨fun _ => observedQ true true, ?_⟩
  intro i
  change observedQ true true = wrongQ (bit2 (observedQ true true)) (bit2 (observedQ true true))
  decide

def falseCircuit : Circuit where
  inputs := 1
  gates := 3
  left := fun j => if j.val < 2 then 0 else 2
  right := fun j => if j.val = 0 then 0 else if j.val = 1 then 1 else 2
  earlierLeft := by intro j; split <;> simp_all <;> omega
  earlierRight := by intro j; split <;> simp_all <;> split <;> simp_all <;> omega
  output := 3

theorem falseCircuit_unsat : ¬CircuitSAT falseCircuit := by
  rintro ⟨w,hw,hout⟩
  change Fin 4 → Bool at w
  have h0 := hw (0 : Fin 3)
  have h1 := hw (1 : Fin 3)
  have h2 := hw (2 : Fin 3)
  change w 1 = nand (w 0) (w 0) at h0
  change w 2 = nand (w 0) (w 1) at h1
  change w 3 = nand (w 2) (w 2) at h2
  change w 3 = true at hout
  have ht : w 2 = true := by
    rw [h1,h0]
    cases w 0 <;> rfl
  have hf : w 3 = false := by simpa [ht,nand] using h2
  rw [hf] at hout
  cases hout

theorem wrongQ_reduction_false :
    ¬(CircuitSAT falseCircuit ↔ ∃ d, HashSolution (compile falseCircuit).network wrongQ bit2 d) := by
  intro h
  exact falseCircuit_unsat (h.mpr (wrongQ_every_network_consistent _))

def RecordYes (R : RecordInstance) : Prop := NoSelf R.network ∧ RecordConsistent R
theorem compile_strict_correct (C : Circuit) : CircuitSAT C ↔ RecordYes (compile C) := by
  constructor
  · intro h
    exact ⟨compile_no_self C,(compile_correct C).mp h⟩
  · intro h
    exact (compile_correct C).mpr h.2

#print axioms falseCircuit_unsat
#print axioms wrongQ_reduction_false
#print axioms compile_strict_correct
end GCY.ShaHardness
