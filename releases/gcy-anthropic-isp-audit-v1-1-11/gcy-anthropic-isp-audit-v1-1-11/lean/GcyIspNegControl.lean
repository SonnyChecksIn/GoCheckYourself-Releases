import Mathlib
import Solution

namespace GcyNegControl

/-- Planted negative control: dropping `IsClosed` (claiming an operator with no
nontrivial invariant subspace at all, not even non-closed ones) must fail to unify
with `Solution.onL2`. -/
def GcyStrongerNoClosed : Prop :=
  ∃ T : ↥(lp (fun _ : ℕ => ℂ) 2) →L[ℂ] ↥(lp (fun _ : ℕ => ℂ) 2),
    ∀ M : Submodule ℂ ↥(lp (fun _ : ℕ => ℂ) 2),
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

theorem neg_control_must_fail : GcyStrongerNoClosed := by
  exact Solution.onL2

end GcyNegControl
