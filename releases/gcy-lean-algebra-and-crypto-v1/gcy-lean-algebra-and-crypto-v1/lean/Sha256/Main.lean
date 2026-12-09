/- Author: Sonny. Exact completed claims. This is not a machine-model NP-hardness theorem.
   Author: Sonny. -/
import NumericView
set_option autoImplicit false
namespace GCY.ShaHardness
open GCY.ShaReference

theorem bit_selected_sha_reduction_certificate :
    (∀ s : List Bool, CircuitBitLanguage s ↔ RecordBitLanguage (reduceBits s)) ∧
    (∀ s : List Bool, (reduceBits s).length ≤ 72*s.length^2+s.length+1000) ∧
    (∀ C : Circuit, NoSelf (compile C).network) :=
  ⟨reduceBits_correct,reduceBits_length,compile_no_self⟩

#print axioms circuitSAT_eval_iff
#print axioms compile_correct
#print axioms compile_strict_correct
#print axioms encoded_compile_correct
#print axioms encoded_compile_size
#print axioms numeric_compile_correct
#print axioms circuit_fields_roundtrip
#print axioms record_fields_roundtrip
#print axioms encodeCircuit_injective
#print axioms encodeRecord_injective
#print axioms decodeCircuit_roundtrip
#print axioms decodeCircuit_sound
#print axioms reduceBits_correct
#print axioms reduceBits_length
#print axioms outputSize_polynomial
#print axioms wrongQ_reduction_false
#print axioms bit_selected_sha_reduction_certificate
#check bit_selected_sha_reduction_certificate
#check reduceBits_correct
#check reduceBits_length
#check circuitSAT_eval_iff
#check numeric_compile_correct
#print RecordBitLanguage
#print RecordYes
#print RecordConsistent
#print GCY.ShaReference.HashSolution
#print GCY.ShaReference.bit2
#eval ("default encoded output length",(encodeRecord (compile falseCircuit)).length)
end GCY.ShaHardness
