/- Author: Sonny. Tagged records are exactly numeric vertices with two reference ports.
   Author: Sonny. -/
import CircuitEvaluation
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace GCY.ShaHardness
open GCY.ShaReference
open GCY.Sha256Reference

def nodeFin {n m : Nat} (i : Node n m) : Fin (baseCount n m) := ⟨nodeId i,nodeId_lt i⟩
def recordFin {n m : Nat} (i : Node n m × Role) : Fin (recordCount n m) := ⟨recordId i,recordId_lt i⟩

def decodeNode (n m : Nat) (i : Fin (baseCount n m)) : Node n m :=
  if h0 : i.val<n then .input ⟨i.val,h0⟩
  else if h1 : i.val<2*n then .neg ⟨i.val-n,by omega⟩
  else if h2 : i.val<2*n+m then .gate ⟨i.val-2*n,by omega⟩
  else if i.val=2*n+m then .outputNeg else .close

theorem decodeNode_id (n m : Nat) (i : Fin (baseCount n m)) :
    nodeId (decodeNode n m i)=i.val := by
  have hi:=i.isLt
  unfold baseCount at hi
  unfold decodeNode
  split
  · rfl
  · split
    · simp only [nodeId]; omega
    · split
      · simp only [nodeId]; omega
      · split
        · simp only [nodeId]; omega
        · simp only [nodeId]; omega

def decodeRole (i : Nat) : Role := if i%3=0 then .base else if i%3=1 then .neg else .copy
theorem decodeRole_id (i : Nat) : roleId (decodeRole i)=i%3 := by
  have hi : i%3<3 := Nat.mod_lt _ (by decide)
  unfold decodeRole
  split
  · simp_all [roleId]
  · split <;> simp_all [roleId] <;> omega

def decodeRecord (n m : Nat) (i : Fin (recordCount n m)) : Node n m × Role :=
  (decodeNode n m ⟨i.val/3,by have hi:=i.isLt; unfold recordCount at hi; omega⟩,decodeRole i.val)

theorem decodeRecord_id (n m : Nat) (i : Fin (recordCount n m)) :
    recordId (decodeRecord n m i)=i.val := by
  unfold recordId decodeRecord
  rw [decodeNode_id,decodeRole_id]
  change 3*(i.val/3)+i.val%3=i.val
  omega

@[simp] theorem decodeRecord_recordFin {n m : Nat} (i : Node n m × Role) :
    decodeRecord n m (recordFin i)=i := by
  apply recordId_injective
  exact decodeRecord_id n m (recordFin i)

@[simp] theorem recordFin_decodeRecord {n m : Nat} (i : Fin (recordCount n m)) :
    recordFin (decodeRecord n m i)=i := by
  apply Fin.ext
  exact decodeRecord_id n m i

def numericNetwork (R : RecordInstance) : Network (Fin (recordCount R.n R.m)) where
  left := fun i => recordFin (R.network.left (decodeRecord R.n R.m i))
  right := fun i => recordFin (R.network.right (decodeRecord R.n R.m i))

theorem numeric_consistency_iff (R : RecordInstance) :
    RecordConsistent R ↔ ∃ d, HashSolution (numericNetwork R)
      (fun a b => referenceH (asciiPair a b)) bit2 d := by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨fun i => d (decodeRecord R.n R.m i),?_⟩
    intro i
    simpa [numericNetwork] using hd (decodeRecord R.n R.m i)
  · rintro ⟨d,hd⟩
    refine ⟨fun i => d (recordFin i),?_⟩
    intro i
    simpa [numericNetwork] using hd (recordFin i)

theorem numeric_no_self_iff (R : RecordInstance) : NoSelf R.network ↔ NoSelf (numericNetwork R) := by
  constructor
  · intro h i
    constructor
    · intro he
      have hh:=congrArg (decodeRecord R.n R.m) he
      exact (h (decodeRecord R.n R.m i)).1 (by simpa [numericNetwork] using hh)
    · intro he
      have hh:=congrArg (decodeRecord R.n R.m) he
      exact (h (decodeRecord R.n R.m i)).2 (by simpa [numericNetwork] using hh)
  · intro h i
    constructor
    · intro he
      have hh : (numericNetwork R).left (recordFin i)=recordFin i := by simp [numericNetwork,he]
      exact (h (recordFin i)).1 hh
    · intro he
      have hh : (numericNetwork R).right (recordFin i)=recordFin i := by simp [numericNetwork,he]
      exact (h (recordFin i)).2 hh

theorem numeric_compile_correct (C : Circuit) : CircuitSAT C ↔
    NoSelf (numericNetwork (compile C)) ∧
    ∃ d, HashSolution (numericNetwork (compile C))
      (fun a b => referenceH (asciiPair a b)) bit2 d := by
  exact (compile_strict_correct C).trans
    (and_congr (numeric_no_self_iff _) (numeric_consistency_iff _))

#print axioms decodeRecord_id
#print axioms numeric_compile_correct
end GCY.ShaHardness
