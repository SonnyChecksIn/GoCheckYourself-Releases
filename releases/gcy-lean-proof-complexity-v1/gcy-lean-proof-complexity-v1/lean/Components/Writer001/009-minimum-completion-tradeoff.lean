import Mathlib.Order.Lattice.Nat
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
namespace Tradeoff
theorem minimum_excess_plus_completion {P : Type*} [Nonempty P]
    (size kappa : P → ℕ) (mu nu : ℕ)
    (hmu : ∀ p, mu ≤ size p)
    (hreuse : ∀ p, nu ≤ size p + kappa p)
    (hclean : ∃ p, size p = nu ∧ kappa p = 0) :
    sInf (Set.range (fun p => (size p - mu) + kappa p)) = nu - mu := by
  apply Nat.le_antisymm
  · obtain ⟨p,hsize,hk⟩ := hclean
    have h := Nat.sInf_le (s := Set.range (fun p => (size p - mu) + kappa p))
      (Set.mem_range_self p)
    simpa [hsize,hk] using h
  · have hn : (Set.range (fun p => (size p - mu) + kappa p)).Nonempty :=
      Set.range_nonempty _
    obtain ⟨p,hp⟩ := Nat.sInf_mem hn
    have hm := hmu p
    have hr := hreuse p
    calc
      nu - mu ≤ (size p - mu) + kappa p := by omega
      _ = _ := hp

#print axioms Tradeoff.minimum_excess_plus_completion
end Tradeoff
