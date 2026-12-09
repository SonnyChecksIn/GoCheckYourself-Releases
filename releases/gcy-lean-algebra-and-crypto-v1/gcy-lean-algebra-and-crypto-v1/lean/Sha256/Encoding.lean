/- Author: Sonny. Explicit unary, self-delimiting encodings over Bool.
   Author: Sonny. -/
import CircuitReduction
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace GCY.ShaHardness
open GCY.ShaReference

def unary (n : Nat) : List Bool := List.replicate n true ++ [false]
@[simp] theorem unary_length (n : Nat) : (unary n).length = n+1 := by
  simp [unary]

def allNodes (n m : Nat) : List (Node n m) :=
  List.ofFn Node.input ++ List.ofFn Node.neg ++ List.ofFn Node.gate ++ [.outputNeg,.close]

def allRoles : List Role := [.base,.neg,.copy]
def allRecords (n m : Nat) : List (Node n m × Role) :=
  (allNodes n m).flatMap (fun i => allRoles.map (fun r => (i,r)))

def baseCount (n m : Nat) : Nat := 2*n+m+2
def recordCount (n m : Nat) : Nat := 3 * baseCount n m

@[simp] theorem allNodes_length (n m : Nat) :
    (allNodes n m).length = baseCount n m := by
  simp [allNodes,baseCount]
  omega

theorem flatMap_const_length {A B : Type} (xs : List A) (f : A → List B) (k : Nat)
    (hk : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,hk a (by simp)]
      rw [ih (by intro x hx; exact hk x (by simp [hx]))]
      simp [Nat.add_mul,Nat.add_comm]

@[simp] theorem allRecords_length (n m : Nat) :
    (allRecords n m).length = recordCount n m := by
  unfold allRecords recordCount
  rw [flatMap_const_length _ _ 3]
  · rw [allNodes_length]
    omega
  · intro x hx
    simp [allRoles]

def nodeId {n m : Nat} : Node n m → Nat
  | .input i => i.val
  | .neg i => n+i.val
  | .gate j => 2*n+j.val
  | .outputNeg => 2*n+m
  | .close => 2*n+m+1

def roleId : Role → Nat
  | .base => 0
  | .neg => 1
  | .copy => 2

def recordId {n m : Nat} (p : Node n m × Role) : Nat := 3*nodeId p.1+roleId p.2

theorem nodeId_lt {n m : Nat} (i : Node n m) : nodeId i < baseCount n m := by
  cases i <;> simp [nodeId,baseCount] <;> omega
theorem roleId_lt (r : Role) : roleId r < 3 := by cases r <;> decide
theorem recordId_lt {n m : Nat} (p : Node n m × Role) :
    recordId p < recordCount n m := by
  have h := nodeId_lt p.1
  have k := roleId_lt p.2
  simp only [recordId,recordCount]
  omega

def encodeCircuit (C : Circuit) : List Bool :=
  unary C.inputs ++ unary C.gates ++
  (List.ofFn (fun j : Fin C.gates =>
    unary (C.left j).val ++ unary (C.right j).val)).flatten ++ unary C.output.val

def encodeRecord (R : RecordInstance) : List Bool :=
  unary R.n ++ unary R.m ++ (allRecords R.n R.m).flatMap
    (fun i => unary (recordId (R.network.left i)) ++ unary (recordId (R.network.right i)))

def inputSize (C : Circuit) : Nat := (encodeCircuit C).length
def outputSize (C : Circuit) : Nat := (encodeRecord (compile C)).length

theorem inputSize_lower (C : Circuit) : C.inputs+C.gates+2 ≤ inputSize C := by
  simp [inputSize,encodeCircuit]
  omega

theorem flatMap_length_le {A B : Type} (xs : List A) (f : A → List B) (k : Nat)
    (hk : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ha := hk a (by simp)
      have ht := ih (by intro x hx; exact hk x (by simp [hx]))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem encodeRecord_length_le (R : RecordInstance) :
    (encodeRecord R).length ≤ R.n+R.m+2 + 2*(recordCount R.n R.m)^2 := by
  have h := flatMap_length_le (allRecords R.n R.m)
    (fun i => unary (recordId (R.network.left i)) ++ unary (recordId (R.network.right i)))
    (2*recordCount R.n R.m) (by
      intro i hi
      have hl := recordId_lt (R.network.left i)
      have hr := recordId_lt (R.network.right i)
      simp only [List.length_append,unary_length]
      omega)
  simp only [allRecords_length] at h
  simp only [encodeRecord,List.length_append,unary_length]
  have hm : recordCount R.n R.m * (2*recordCount R.n R.m) = 2*(recordCount R.n R.m)^2 := by
    simp [Nat.pow_succ, Nat.mul_left_comm]
  omega

theorem compile_record_count (C : Circuit) :
    recordCount (compile C).n (compile C).m = 6*C.inputs+3*C.gates+6 := by
  simp [compile,recordCount,baseCount,Nat.mul_add]
  omega

theorem count_le_input (C : Circuit) :
    recordCount (compile C).n (compile C).m ≤ 6*inputSize C := by
  have h := inputSize_lower C
  rw [compile_record_count]
  omega

theorem outputSize_polynomial (C : Circuit) :
    outputSize C ≤ 72*(inputSize C)^2 + inputSize C := by
  have h := encodeRecord_length_le (compile C)
  have hc := count_le_input C
  have hi := inputSize_lower C
  have hs := Nat.mul_self_le_mul_self hc
  change recordCount C.inputs C.gates * recordCount C.inputs C.gates ≤
    (6*inputSize C)*(6*inputSize C) at hs
  have he : (6*inputSize C)*(6*inputSize C) = 36*(inputSize C)^2 := by
    simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [he] at hs
  have hs' : (recordCount C.inputs C.gates)^2 ≤ 36*(inputSize C)^2 := by
    simpa [Nat.pow_succ] using hs
  have h' : outputSize C ≤ C.inputs+C.gates+2 + 2*(recordCount C.inputs C.gates)^2 := h
  omega

#print axioms compile_record_count
#print axioms outputSize_polynomial
#print outputSize_polynomial
end GCY.ShaHardness
