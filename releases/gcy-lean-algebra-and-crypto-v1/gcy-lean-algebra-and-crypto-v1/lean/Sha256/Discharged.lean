/- Author: Sonny. Four SHA rows are proved, not hypotheses. No end-to-end complexity claim.
   Author: Sonny. -/
import RowFF
import RowFT
import RowTF
import RowTT
import NistOneProof
import NistTwoProof

set_option autoImplicit false
namespace GCY.Sha256Reference
open GCY.ShaReference

theorem reference_rows : ShaRows referenceH :=
  {ff := row_ff, ft := row_ft, tf := row_tf, tt := row_tt}

theorem reference_nand_law (a b : Bool) :
    bit2 (referenceH (asciiPair a b)) = nand a b :=
  actual_sha_law referenceH reference_rows a b

theorem sha256_no_self_equivalence {I : Type} (N : Network I) :
    NoSelf (triple N) ∧
    ((∃ d, HashSolution (triple N)
        (fun a b => referenceH (asciiPair a b)) bit2 d) ↔
      ∃ b, Solution N b) :=
  actual_sha_no_self_equivalence N referenceH reference_rows

#print axioms reference_rows
#print axioms reference_nand_law
#print axioms sha256_no_self_equivalence
#print reference_rows
#print reference_nand_law
#print sha256_no_self_equivalence
end GCY.Sha256Reference
