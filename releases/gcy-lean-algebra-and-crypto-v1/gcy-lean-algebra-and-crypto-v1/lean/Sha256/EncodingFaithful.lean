/- Author: Sonny. Encoding faithfulness and the target bit-string language.
   Author: Sonny. -/
import CodecBase
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace GCY.ShaHardness
open GCY.ShaReference

theorem nodeId_injective {n m : Nat} {a b : Node n m} (h : nodeId a = nodeId b) : a=b := by
  cases a <;> cases b <;> simp only [nodeId] at h
  all_goals first | rfl | (exfalso; omega) | (congr 1; apply Fin.ext; omega)

theorem roleId_injective {a b : Role} (h : roleId a = roleId b) : a=b := by
  cases a <;> cases b <;> simp_all [roleId]

theorem recordId_injective {n m : Nat} {a b : Node n m × Role}
    (h : recordId a = recordId b) : a=b := by
  have ha := roleId_lt a.2
  have hb := roleId_lt b.2
  have hn : nodeId a.1 = nodeId b.1 := by unfold recordId at h; omega
  have hr : roleId a.2 = roleId b.2 := by unfold recordId at h; omega
  exact Prod.ext (nodeId_injective hn) (roleId_injective hr)

theorem allNodes_mem {n m : Nat} (i : Node n m) : i ∈ allNodes n m := by
  cases i <;> simp [allNodes,List.mem_ofFn]

theorem allRoles_mem (r : Role) : r ∈ allRoles := by cases r <;> simp [allRoles]

theorem allRecords_mem {n m : Nat} (i : Node n m × Role) : i ∈ allRecords n m := by
  exact List.mem_flatMap.mpr ⟨i.1,allNodes_mem i.1,
    List.mem_map.mpr ⟨i.2,allRoles_mem i.2,rfl⟩⟩

theorem same_record_pairs {n m : Nat} (N N' : Network (Node n m × Role))
    (h : (allRecords n m).map (fun i => (recordId (N.left i),recordId (N.right i))) =
      (allRecords n m).map (fun i => (recordId (N'.left i),recordId (N'.right i)))) : N=N' := by
  have hp := List.map_inj_left.mp h
  have hl : N.left=N'.left := by
    funext i
    exact recordId_injective (congrArg Prod.fst (hp i (allRecords_mem i)))
  have hr : N.right=N'.right := by
    funext i
    exact recordId_injective (congrArg Prod.snd (hp i (allRecords_mem i)))
  cases N
  cases N'
  simp_all

theorem encodeRecord_injective {R S : RecordInstance} (h : encodeRecord R=encodeRecord S) : R=S := by
  have he := congrArg readRecordFields h
  simp only [record_fields_roundtrip,Option.some.injEq,Prod.mk.injEq] at he
  cases R with
  | mk n m N =>
    cases S with
    | mk n' m' N' =>
      rcases he with ⟨hn,hm,hp⟩
      dsimp only at hn hm
      cases hn
      cases hm
      have hN : N=N' := same_record_pairs N N' hp
      cases hN
      rfl

def RecordBitLanguage (s : List Bool) : Prop :=
  ∃ R, encodeRecord R=s ∧ RecordYes R

theorem encodeRecord_language (R : RecordInstance) :
    RecordBitLanguage (encodeRecord R) ↔ RecordYes R := by
  constructor
  · rintro ⟨S,h,hs⟩
    have he := encodeRecord_injective h
    simpa [he] using hs
  · intro h
    exact ⟨R,rfl,h⟩

theorem encoded_compile_correct (C : Circuit) :
    CircuitSAT C ↔ RecordBitLanguage (encodeRecord (compile C)) :=
  (compile_strict_correct C).trans (encodeRecord_language (compile C)).symm

theorem encoded_compile_size (C : Circuit) :
    (encodeRecord (compile C)).length ≤ 72*(encodeCircuit C).length^2+(encodeCircuit C).length :=
  outputSize_polynomial C

#print axioms encodeRecord_injective
#print axioms encoded_compile_correct
#print axioms encoded_compile_size
end GCY.ShaHardness
