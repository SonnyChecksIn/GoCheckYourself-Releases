import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- GCY.
The integral sign algebra in W'. The analytic weak-form bridge is separate.
-/
namespace NSLemmas

theorem printed_identity_iff (A B L F P : ℝ)
    (hW : -A - B = L + F + P) :
    (A - B = L + F - P) ↔ A + P = 0 := by
  constructor <;> intro h <;> linarith

theorem time_corrected_identity_iff (A B L F P : ℝ)
    (hW : -A - B = L + F + P) :
    (-A - B = L + F - P) ↔ P = 0 := by
  constructor <;> intro h <;> linarith

theorem pressure_corrected_identity_iff (A B L F P : ℝ)
    (hW : -A - B = L + F + P) :
    (A - B = L + F + P) ↔ A = 0 := by
  constructor <;> intro h <;> linarith

theorem divergence_free_printed_identity_iff (A B L F : ℝ)
    (hW : -A - B = L + F) :
    (A - B = L + F) ↔ A = 0 := by
  constructor <;> intro h <;> linarith

end NSLemmas
