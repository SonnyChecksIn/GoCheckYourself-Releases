/- Author: Sonny.
   Correctness of a concrete NAND-circuit reduction. Complexity is separate. -/
import Discharged
import Lean

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace GCY.ShaHardness
open GCY.ShaReference
open GCY.Sha256Reference

structure Circuit where
  inputs : Nat
  gates : Nat
  left : Fin gates → Fin (inputs + gates)
  right : Fin gates → Fin (inputs + gates)
  earlierLeft : ∀ j, (left j).val < inputs + j.val
  earlierRight : ∀ j, (right j).val < inputs + j.val
  output : Fin (inputs + gates)

def inputWire (C : Circuit) (i : Fin C.inputs) : Fin (C.inputs+C.gates) :=
  ⟨i.val, by omega⟩
def gateWire (C : Circuit) (j : Fin C.gates) : Fin (C.inputs+C.gates) :=
  ⟨C.inputs+j.val, by omega⟩
def CircuitAssignment (C : Circuit) (w : Fin (C.inputs+C.gates) → Bool) : Prop :=
  (∀ j, w (gateWire C j) = nand (w (C.left j)) (w (C.right j))) ∧
  w C.output = true
def CircuitSAT (C : Circuit) : Prop := ∃ w, CircuitAssignment C w

inductive Node (n m : Nat) where
  | input : Fin n → Node n m
  | neg : Fin n → Node n m
  | gate : Fin m → Node n m
  | outputNeg : Node n m
  | close : Node n m
  deriving DecidableEq

def wireNode (C : Circuit) (i : Fin (C.inputs+C.gates)) : Node C.inputs C.gates :=
  if h : i.val < C.inputs then Node.input ⟨i.val,h⟩
  else Node.gate ⟨i.val-C.inputs, by omega⟩

@[simp] theorem wireNode_input (C : Circuit) (i : Fin C.inputs) :
    wireNode C (inputWire C i) = Node.input i := by
  simp [wireNode, inputWire, i.isLt]

@[simp] theorem wireNode_gate (C : Circuit) (j : Fin C.gates) :
    wireNode C (gateWire C j) = Node.gate j := by
  simp [wireNode, gateWire]

def booleanNetwork (C : Circuit) : Network (Node C.inputs C.gates) where
  left := fun
    | .input i => .neg i
    | .neg i => .input i
    | .gate j => wireNode C (C.left j)
    | .outputNeg => wireNode C C.output
    | .close => .close
  right := fun
    | .input i => .neg i
    | .neg i => .input i
    | .gate j => wireNode C (C.right j)
    | .outputNeg => wireNode C C.output
    | .close => .outputNeg

def nodeValues (C : Circuit) (w : Fin (C.inputs+C.gates) → Bool) :
    Node C.inputs C.gates → Bool
  | .input i => w (inputWire C i)
  | .neg i => !(w (inputWire C i))
  | .gate j => w (gateWire C j)
  | .outputNeg => !(w C.output)
  | .close => true

@[simp] theorem values_wire (C : Circuit) (w : Fin (C.inputs+C.gates) → Bool)
    (i : Fin (C.inputs+C.gates)) : nodeValues C w (wireNode C i) = w i := by
  unfold wireNode
  split
  · rfl
  · rename_i h
    change w (gateWire C ⟨i.val-C.inputs, by omega⟩) = w i
    congr 1
    apply Fin.ext
    simp [gateWire]
    omega

theorem circuit_to_boolean (C : Circuit) (w : Fin (C.inputs+C.gates) → Bool)
    (hw : CircuitAssignment C w) : Solution (booleanNetwork C) (nodeValues C w) := by
  intro i
  cases i with
  | input i =>
      change w (inputWire C i) = nand (!(w (inputWire C i))) (!(w (inputWire C i)))
      rw [nand_diag, double_not]
  | neg i =>
      exact (nand_diag (w (inputWire C i))).symm
  | gate j =>
      change w (gateWire C j) = nand (nodeValues C w (wireNode C (C.left j)))
        (nodeValues C w (wireNode C (C.right j)))
      rw [values_wire, values_wire]
      exact hw.1 j
  | outputNeg =>
      change Bool.not (w C.output) = nand (nodeValues C w (wireNode C C.output))
        (nodeValues C w (wireNode C C.output))
      rw [values_wire]
      exact (nand_diag (w C.output)).symm
  | close =>
      change true = nand true (!(w C.output))
      rw [hw.2]
      rfl

theorem boolean_to_circuit (C : Circuit) (b : Node C.inputs C.gates → Bool)
    (hb : Solution (booleanNetwork C) b) :
    CircuitAssignment C (fun i => b (wireNode C i)) := by
  constructor
  · intro j
    simpa [booleanNetwork] using hb (Node.gate j)
  · have ho := hb Node.outputNeg
    change b Node.outputNeg = nand (b (wireNode C C.output)) (b (wireNode C C.output)) at ho
    have hc := hb Node.close
    change b Node.close = nand (b Node.close) (b Node.outputNeg) at hc
    rw [ho] at hc
    exact closing_forces_true (b Node.close) (b (wireNode C C.output)) hc

theorem circuit_boolean_iff (C : Circuit) :
    CircuitSAT C ↔ ∃ b, Solution (booleanNetwork C) b := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨nodeValues C w,circuit_to_boolean C w hw⟩
  · rintro ⟨b,hb⟩
    exact ⟨fun i => b (wireNode C i),boolean_to_circuit C b hb⟩

structure RecordInstance where
  n : Nat
  m : Nat
  network : Network (Node n m × Role)

def RecordConsistent (R : RecordInstance) : Prop :=
  ∃ d, HashSolution R.network (fun a b => referenceH (asciiPair a b)) bit2 d

def compile (C : Circuit) : RecordInstance :=
  ⟨C.inputs,C.gates,triple (booleanNetwork C)⟩

theorem compile_no_self (C : Circuit) : NoSelf (compile C).network :=
  triple_no_self (booleanNetwork C)

theorem compile_correct (C : Circuit) : CircuitSAT C ↔ RecordConsistent (compile C) := by
  exact (circuit_boolean_iff C).trans
    (sha256_no_self_equivalence (booleanNetwork C)).2.symm

#print axioms circuit_to_boolean
#print axioms boolean_to_circuit
#print axioms compile_correct
#print compile_correct
end GCY.ShaHardness
