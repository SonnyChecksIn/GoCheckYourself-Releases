/- Author: Sonny. Total circuit decoder with canonical re-encoding check.
   Author: Sonny. -/
import EncodingFaithful
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace GCY.ShaHardness

def pairAt (ps : List (Nat × Nat)) (j : Nat) : Nat × Nat := ps[j]?.getD (0,0)
def RawValid (n m : Nat) (ps : List (Nat × Nat)) (o : Nat) : Prop :=
  ps.length=m ∧ (∀ j : Fin m,
    (pairAt ps j.val).1 < n+j.val ∧ (pairAt ps j.val).2 < n+j.val) ∧ o<n+m

instance (n m : Nat) (ps : List (Nat × Nat)) (o : Nat) : Decidable (RawValid n m ps o) := by
  unfold RawValid
  infer_instance

def makeCircuit (n m : Nat) (ps : List (Nat × Nat)) (o : Nat) : Option Circuit :=
  if h : RawValid n m ps o then
    some {
      inputs := n
      gates := m
      left := fun j => ⟨(pairAt ps j.val).1, by have hj:=j.isLt; have hp:=(h.2.1 j).1; omega⟩
      right := fun j => ⟨(pairAt ps j.val).2, by have hj:=j.isLt; have hp:=(h.2.1 j).2; omega⟩
      earlierLeft := fun j => (h.2.1 j).1
      earlierRight := fun j => (h.2.1 j).2
      output := ⟨o,h.2.2⟩ }
  else none

@[simp] theorem pairAt_circuit (C : Circuit) (j : Fin C.gates) :
    pairAt (circuitPairs C) j.val = ((C.left j).val,(C.right j).val) := by
  simp [pairAt,circuitPairs]

theorem rawValid_circuit (C : Circuit) :
    RawValid C.inputs C.gates (circuitPairs C) C.output.val := by
  refine ⟨by simp [circuitPairs],?_,C.output.isLt⟩
  intro j
  simpa using And.intro (C.earlierLeft j) (C.earlierRight j)

@[simp] theorem makeCircuit_roundtrip (C : Circuit) :
    makeCircuit C.inputs C.gates (circuitPairs C) C.output.val = some C := by
  unfold makeCircuit
  rw [dite_eq_left (rawValid_circuit C)]
  congr 1
  cases C with
  | mk n m l r hl hr o =>
      congr 1
      · funext j
        apply Fin.ext
        exact congrArg Prod.fst (pairAt_circuit ⟨n,m,l,r,hl,hr,o⟩ j)
      · funext j
        apply Fin.ext
        exact congrArg Prod.snd (pairAt_circuit ⟨n,m,l,r,hl,hr,o⟩ j)

def decodeCircuit (s : List Bool) : Option Circuit := do
  let (n,m,ps,o) ← readCircuitFields s
  let C ← makeCircuit n m ps o
  if encodeCircuit C=s then some C else none

@[simp] theorem decodeCircuit_roundtrip (C : Circuit) : decodeCircuit (encodeCircuit C) = some C := by
  simp [decodeCircuit]

theorem decodeCircuit_sound {s : List Bool} {C : Circuit}
    (h : decodeCircuit s=some C) : encodeCircuit C=s := by
  unfold decodeCircuit at h
  cases hf : readCircuitFields s with
  | none => simp [hf] at h
  | some f =>
      rcases f with ⟨n,m,ps,o⟩
      cases hc : makeCircuit n m ps o with
      | none => simp [hf,hc] at h
      | some D =>
          rw [hf] at h
          change (makeCircuit n m ps o >>= fun D => if encodeCircuit D=s then some D else none) = some C at h
          rw [hc] at h
          change (if encodeCircuit D=s then some D else none) = some C at h
          split at h
          · rename_i he
            cases h
            exact he
          · simp at h

theorem encodeCircuit_injective {C D : Circuit} (h : encodeCircuit C=encodeCircuit D) : C=D := by
  have he := congrArg decodeCircuit h
  simpa using he

def CircuitBitLanguage (s : List Bool) : Prop := ∃ C, encodeCircuit C=s ∧ CircuitSAT C
theorem encodeCircuit_language (C : Circuit) :
    CircuitBitLanguage (encodeCircuit C) ↔ CircuitSAT C := by
  constructor
  · rintro ⟨D,h,hd⟩
    have he:=encodeCircuit_injective h
    simpa [he] using hd
  · intro h
    exact ⟨C,rfl,h⟩

def reduceBits (s : List Bool) : List Bool :=
  match decodeCircuit s with
  | some C => encodeRecord (compile C)
  | none => encodeRecord (compile falseCircuit)

theorem reduceBits_correct (s : List Bool) :
    CircuitBitLanguage s ↔ RecordBitLanguage (reduceBits s) := by
  cases hd : decodeCircuit s with
  | some C =>
      have he:=decodeCircuit_sound hd
      have hsource : CircuitBitLanguage s ↔ CircuitSAT C := by
        rw [←he]
        exact encodeCircuit_language C
      simpa [reduceBits,hd] using hsource.trans (encoded_compile_correct C)
  | none =>
      have hs : ¬CircuitBitLanguage s := by
        rintro ⟨C,he,hc⟩
        have hh := decodeCircuit_roundtrip C
        rw [he,hd] at hh
        contradiction
      have ht : ¬RecordBitLanguage (encodeRecord (compile falseCircuit)) := by
        intro h
        exact falseCircuit_unsat ((encoded_compile_correct falseCircuit).mpr h)
      simp [reduceBits,hd,hs,ht]

theorem default_length_le : (encodeRecord (compile falseCircuit)).length ≤ 1000 := by decide

theorem reduceBits_length (s : List Bool) :
    (reduceBits s).length ≤ 72*s.length^2+s.length+1000 := by
  cases hd : decodeCircuit s with
  | some C =>
      have he:=decodeCircuit_sound hd
      have hb:=encoded_compile_size C
      rw [he] at hb
      simp only [reduceBits,hd] 
      omega
  | none =>
      simp only [reduceBits,hd]
      have hb:=default_length_le
      omega

#print axioms decodeCircuit_roundtrip
#print axioms encodeCircuit_injective
#print axioms reduceBits_correct
#print axioms reduceBits_length
#print reduceBits_correct
#print reduceBits_length
end GCY.ShaHardness
