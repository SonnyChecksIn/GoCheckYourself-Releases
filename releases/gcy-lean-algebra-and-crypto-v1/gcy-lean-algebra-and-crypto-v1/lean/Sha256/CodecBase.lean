/- Author: Sonny. Total parsing of the concrete bit frames. No complexity assumption.
   Author: Sonny. -/
import ControlFacts
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace GCY.ShaHardness
open GCY.ShaReference

def readUnary : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::s => some (0,s)
  | true::s => (readUnary s).map (fun p => (p.1+1,p.2))

theorem unary_succ (n : Nat) : unary (n+1) = true::unary n := by
  simp [unary,List.replicate_succ]

@[simp] theorem readUnary_append (n : Nat) (tail : List Bool) :
    readUnary (unary n ++ tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unary_succ]; simp [readUnary,ih]

@[simp] theorem readUnary_unary (n : Nat) : readUnary (unary n) = some (n,[]) := by
  simpa using readUnary_append n []

def encodePairs (ps : List (Nat × Nat)) : List Bool :=
  ps.flatMap (fun p => unary p.1 ++ unary p.2)

def readPairs : Nat → List Bool → Option (List (Nat × Nat) × List Bool)
  | 0,s => some ([],s)
  | k+1,s => do
      let (a,s1) ← readUnary s
      let (b,s2) ← readUnary s1
      let (ps,s3) ← readPairs k s2
      pure ((a,b)::ps,s3)

@[simp] theorem readPairs_append (ps : List (Nat × Nat)) (tail : List Bool) :
    readPairs ps.length (encodePairs ps ++ tail) = some (ps,tail) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [encodePairs] at ih
      simp [readPairs,encodePairs,List.append_assoc,ih]

def circuitPairs (C : Circuit) : List (Nat × Nat) :=
  List.ofFn (fun j : Fin C.gates => ((C.left j).val,(C.right j).val))

def recordPairs (R : RecordInstance) : List (Nat × Nat) :=
  (allRecords R.n R.m).map (fun i => (recordId (R.network.left i),recordId (R.network.right i)))

theorem encodeCircuit_pairs (C : Circuit) : encodeCircuit C =
    unary C.inputs ++ unary C.gates ++ encodePairs (circuitPairs C) ++ unary C.output.val := by
  simp [encodeCircuit,circuitPairs,encodePairs,List.flatMap_def,Function.comp_def]

theorem encodeRecord_pairs (R : RecordInstance) : encodeRecord R =
    unary R.n ++ unary R.m ++ encodePairs (recordPairs R) := by
  simp [encodeRecord,recordPairs,encodePairs,List.flatMap_map]

def readCircuitFields (s : List Bool) : Option (Nat × Nat × List (Nat × Nat) × Nat) := do
  let (n,s1) ← readUnary s
  let (m,s2) ← readUnary s1
  let (ps,s3) ← readPairs m s2
  let (o,rest) ← readUnary s3
  if rest = [] then pure (n,m,ps,o) else none

def readRecordFields (s : List Bool) : Option (Nat × Nat × List (Nat × Nat)) := do
  let (n,s1) ← readUnary s
  let (m,s2) ← readUnary s1
  let (ps,rest) ← readPairs (recordCount n m) s2
  if rest = [] then pure (n,m,ps) else none

@[simp] theorem circuit_fields_roundtrip (C : Circuit) :
    readCircuitFields (encodeCircuit C) = some (C.inputs,C.gates,circuitPairs C,C.output.val) := by
  rw [encodeCircuit_pairs]
  have h : (circuitPairs C).length = C.gates := by simp [circuitPairs]
  have hp := readPairs_append (circuitPairs C) (unary C.output.val)
  rw [h] at hp
  simp [readCircuitFields,List.append_assoc,hp]

@[simp] theorem record_fields_roundtrip (R : RecordInstance) :
    readRecordFields (encodeRecord R) = some (R.n,R.m,recordPairs R) := by
  rw [encodeRecord_pairs]
  have h : (recordPairs R).length = recordCount R.n R.m := by simp [recordPairs]
  have hp := readPairs_append (recordPairs R) []
  rw [h] at hp
  simp only [List.append_nil] at hp
  simp [readRecordFields,List.append_assoc,hp]

#print axioms circuit_fields_roundtrip
#print axioms record_fields_roundtrip
end GCY.ShaHardness
