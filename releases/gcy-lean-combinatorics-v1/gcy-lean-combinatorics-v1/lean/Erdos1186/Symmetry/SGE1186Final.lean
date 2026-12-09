import SGE1186.Weights
import SGCentro
import SGE1186.PlustRow000
import SGE1186.PlustRow001
import SGE1186.PlustRow002
import SGE1186.PlustRow003
import SGE1186.PlustRow004
import SGE1186.PlustRow005
import SGE1186.PlustRow006
import SGE1186.PlustRow007
import SGE1186.PlustRow008
import SGE1186.PlustRow009
import SGE1186.PlustRow010
import SGE1186.PlustRow011
import SGE1186.PlustRow012
import SGE1186.PlustRow013
import SGE1186.PlustRow014
import SGE1186.PlustRow015
import SGE1186.PlustRow016
import SGE1186.PlustRow017
import SGE1186.PlustRow018
import SGE1186.PlustRow019
import SGE1186.PlustRow020
import SGE1186.PlustRow021
import SGE1186.PlustRow022
import SGE1186.PlustRow023
import SGE1186.PlustRow024
import SGE1186.PlustRow025
import SGE1186.PlustRow026
import SGE1186.PlustRow027
import SGE1186.PlustRow028
import SGE1186.PlustRow029
import SGE1186.PlustRow030
import SGE1186.PlustRow031
import SGE1186.PlustRow032
import SGE1186.PlustRow033
import SGE1186.PlustRow034
import SGE1186.PlustRow035
import SGE1186.PlustRow036
import SGE1186.PlustRow037
import SGE1186.PlustRow038
import SGE1186.PlustRow039
import SGE1186.PlustRow040
import SGE1186.PlustRow041
import SGE1186.PlustRow042
import SGE1186.PlustRow043
import SGE1186.PlustRow044
import SGE1186.PlustRow045
import SGE1186.PlustRow046
import SGE1186.PlustRow047
import SGE1186.PlustRow048
import SGE1186.PlustRow049
import SGE1186.PlustRow050
import SGE1186.PlustRow051
import SGE1186.PlustRow052
import SGE1186.PlustRow053
import SGE1186.PlustRow054
import SGE1186.PlustRow055
import SGE1186.PlustRow056
import SGE1186.PlustRow057
import SGE1186.PlustRow058
import SGE1186.PlustRow059
import SGE1186.PlustRow060
import SGE1186.PlustRow061
import SGE1186.PlustRow062
import SGE1186.PlustRow063
import SGE1186.MinustRow000
import SGE1186.MinustRow001
import SGE1186.MinustRow002
import SGE1186.MinustRow003
import SGE1186.MinustRow004
import SGE1186.MinustRow005
import SGE1186.MinustRow006
import SGE1186.MinustRow007
import SGE1186.MinustRow008
import SGE1186.MinustRow009
import SGE1186.MinustRow010
import SGE1186.MinustRow011
import SGE1186.MinustRow012
import SGE1186.MinustRow013
import SGE1186.MinustRow014
import SGE1186.MinustRow015
import SGE1186.MinustRow016
import SGE1186.MinustRow017
import SGE1186.MinustRow018
import SGE1186.MinustRow019
import SGE1186.MinustRow020
import SGE1186.MinustRow021
import SGE1186.MinustRow022
import SGE1186.MinustRow023
import SGE1186.MinustRow024
import SGE1186.MinustRow025
import SGE1186.MinustRow026
import SGE1186.MinustRow027
import SGE1186.MinustRow028
import SGE1186.MinustRow029
import SGE1186.MinustRow030
import SGE1186.MinustRow031
import SGE1186.MinustRow032
import SGE1186.MinustRow033
import SGE1186.MinustRow034
import SGE1186.MinustRow035
import SGE1186.MinustRow036
import SGE1186.MinustRow037
import SGE1186.MinustRow038
import SGE1186.MinustRow039
import SGE1186.MinustRow040
import SGE1186.MinustRow041
import SGE1186.MinustRow042
import SGE1186.MinustRow043
import SGE1186.MinustRow044
import SGE1186.MinustRow045
import SGE1186.MinustRow046
import SGE1186.MinustRow047
import SGE1186.MinustRow048
import SGE1186.MinustRow049
import SGE1186.MinustRow050
import SGE1186.MinustRow051
import SGE1186.MinustRow052
import SGE1186.MinustRow053
import SGE1186.MinustRow054
import SGE1186.MinustRow055
import SGE1186.MinustRow056
import SGE1186.MinustRow057
import SGE1186.MinustRow058
import SGE1186.MinustRow059
import SGE1186.MinustRow060
import SGE1186.MinustRow061
import SGE1186.MinustRow062
import SGE1186.MinustRow063
set_option maxRecDepth 100000
namespace SGE1186
open SGBridge SGCentro Matrix
theorem plus_relation : plusT = gram plusFactor plusWeights := by
  ext i j
  fin_cases i
  · exact plusT_row_0 j
  · exact plusT_row_1 j
  · exact plusT_row_2 j
  · exact plusT_row_3 j
  · exact plusT_row_4 j
  · exact plusT_row_5 j
  · exact plusT_row_6 j
  · exact plusT_row_7 j
  · exact plusT_row_8 j
  · exact plusT_row_9 j
  · exact plusT_row_10 j
  · exact plusT_row_11 j
  · exact plusT_row_12 j
  · exact plusT_row_13 j
  · exact plusT_row_14 j
  · exact plusT_row_15 j
  · exact plusT_row_16 j
  · exact plusT_row_17 j
  · exact plusT_row_18 j
  · exact plusT_row_19 j
  · exact plusT_row_20 j
  · exact plusT_row_21 j
  · exact plusT_row_22 j
  · exact plusT_row_23 j
  · exact plusT_row_24 j
  · exact plusT_row_25 j
  · exact plusT_row_26 j
  · exact plusT_row_27 j
  · exact plusT_row_28 j
  · exact plusT_row_29 j
  · exact plusT_row_30 j
  · exact plusT_row_31 j
  · exact plusT_row_32 j
  · exact plusT_row_33 j
  · exact plusT_row_34 j
  · exact plusT_row_35 j
  · exact plusT_row_36 j
  · exact plusT_row_37 j
  · exact plusT_row_38 j
  · exact plusT_row_39 j
  · exact plusT_row_40 j
  · exact plusT_row_41 j
  · exact plusT_row_42 j
  · exact plusT_row_43 j
  · exact plusT_row_44 j
  · exact plusT_row_45 j
  · exact plusT_row_46 j
  · exact plusT_row_47 j
  · exact plusT_row_48 j
  · exact plusT_row_49 j
  · exact plusT_row_50 j
  · exact plusT_row_51 j
  · exact plusT_row_52 j
  · exact plusT_row_53 j
  · exact plusT_row_54 j
  · exact plusT_row_55 j
  · exact plusT_row_56 j
  · exact plusT_row_57 j
  · exact plusT_row_58 j
  · exact plusT_row_59 j
  · exact plusT_row_60 j
  · exact plusT_row_61 j
  · exact plusT_row_62 j
  · exact plusT_row_63 j
theorem minus_relation : minusT = gram minusFactor minusWeights := by
  ext i j
  fin_cases i
  · exact minusT_row_0 j
  · exact minusT_row_1 j
  · exact minusT_row_2 j
  · exact minusT_row_3 j
  · exact minusT_row_4 j
  · exact minusT_row_5 j
  · exact minusT_row_6 j
  · exact minusT_row_7 j
  · exact minusT_row_8 j
  · exact minusT_row_9 j
  · exact minusT_row_10 j
  · exact minusT_row_11 j
  · exact minusT_row_12 j
  · exact minusT_row_13 j
  · exact minusT_row_14 j
  · exact minusT_row_15 j
  · exact minusT_row_16 j
  · exact minusT_row_17 j
  · exact minusT_row_18 j
  · exact minusT_row_19 j
  · exact minusT_row_20 j
  · exact minusT_row_21 j
  · exact minusT_row_22 j
  · exact minusT_row_23 j
  · exact minusT_row_24 j
  · exact minusT_row_25 j
  · exact minusT_row_26 j
  · exact minusT_row_27 j
  · exact minusT_row_28 j
  · exact minusT_row_29 j
  · exact minusT_row_30 j
  · exact minusT_row_31 j
  · exact minusT_row_32 j
  · exact minusT_row_33 j
  · exact minusT_row_34 j
  · exact minusT_row_35 j
  · exact minusT_row_36 j
  · exact minusT_row_37 j
  · exact minusT_row_38 j
  · exact minusT_row_39 j
  · exact minusT_row_40 j
  · exact minusT_row_41 j
  · exact minusT_row_42 j
  · exact minusT_row_43 j
  · exact minusT_row_44 j
  · exact minusT_row_45 j
  · exact minusT_row_46 j
  · exact minusT_row_47 j
  · exact minusT_row_48 j
  · exact minusT_row_49 j
  · exact minusT_row_50 j
  · exact minusT_row_51 j
  · exact minusT_row_52 j
  · exact minusT_row_53 j
  · exact minusT_row_54 j
  · exact minusT_row_55 j
  · exact minusT_row_56 j
  · exact minusT_row_57 j
  · exact minusT_row_58 j
  · exact minusT_row_59 j
  · exact minusT_row_60 j
  · exact minusT_row_61 j
  · exact minusT_row_62 j
  · exact minusT_row_63 j

/-- The published diagonal is a palindrome (checked by the kernel). -/
theorem diag_palindrome : ∀ i : Fin 128, diagonal[127 - i.val]! = diagonal[i.val]! := by decide +kernel

/-- The rule matrix is reversal-invariant: proved from the rule, for every entry. -/
theorem entry_centro (i j : Nat) (hi : i < 128) (hj : j < 128) :
    originalEntry (128 - (i + 1)) (128 - (j + 1)) = originalEntry i j := by
  have e1 : (128 - (j + 1) + 2 ≤ 2 * (128 - (i + 1) + 1) ∧ 2 * (128 - (i + 1) + 1) ≤ 128 - (j + 1) + 129) ↔
      (j + 2 ≤ 2 * (i + 1) ∧ 2 * (i + 1) ≤ j + 129) := by omega
  have e2 : (128 - (i + 1) + 2 ≤ 2 * (128 - (j + 1) + 1) ∧ 2 * (128 - (j + 1) + 1) ≤ 128 - (i + 1) + 129) ↔
      (i + 2 ≤ 2 * (j + 1) ∧ 2 * (j + 1) ≤ i + 129) := by omega
  unfold originalEntry
  simp only [e1, e2]
  by_cases h : i = j
  · subst h
    have h127 : 128 - (i + 1) = 127 - i := by omega
    simp only [if_true, h127]
    rw [diag_palindrome ⟨i, hi⟩]
  · have h' : ¬ (128 - (i + 1) = 128 - (j + 1)) := by omega
    simp only [h, h', if_false]

theorem centro (x y : Fin (64 + 64)) : targetQ x.rev y.rev = targetQ x y := by
  unfold targetQ
  rw [Fin.val_rev, Fin.val_rev]
  exact congrArg (fun z : Int => (z : ℚ)) (entry_centro x.val y.val x.isLt y.isLt)

/-- Main theorem: the full 128 x 128 matrix 4A + diag(u) of the published witness is PSD over ℝ,
from the two kernel-checked 64 x 64 reversal blocks and the generic lemma `psd_of_blocks_fin`. -/
theorem target_psd_real : (toRealMatrix targetQ).PosSemidef := by
  apply psd_of_blocks_fin (m := 64)
  · intro x y
    simp only [toRealMatrix, centro]
  · have h : plusBlock ((toRealMatrix targetQ).submatrix finSumFinEquiv finSumFinEquiv) = toRealMatrix plusT := by
      ext i j
      simp only [plusBlock, toRealMatrix, plusT, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]
      rw [map_add]
    rw [h]
    exact compact_sound _ _ _ plus_relation plus_nonneg
  · have h : minusBlock ((toRealMatrix targetQ).submatrix finSumFinEquiv finSumFinEquiv) = toRealMatrix minusT := by
      ext i j
      simp only [minusBlock, toRealMatrix, minusT, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]
      rw [map_sub]
    rw [h]
    exact compact_sound _ _ _ minus_relation minus_nonneg

#print axioms plus_relation
#print axioms minus_relation
#print axioms centro
#print axioms target_psd_real
end SGE1186
