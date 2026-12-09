module

public import Erdos128.Phase1Wrapper
public import Erdos128.Census

@[expose] public section

namespace Erdos128

/-!
# Phase 2 End-to-End Wrapper: Reduction to the `410` Canonical Hosts

Reduces Anuta's `253/10000` (`506 * n * n`) sparse-half theorem for all finite
triangle-free graphs exclusively to `CertDataValid cert` and strict negativity of
`hostTotal8S8 cert (hostAdj8 (canonHost8 idx))` across the `410` canonical hosts
(`idx : Fin 410`).
-/

def Host410CertNegHyp (cert : CertData8) : Prop :=
  CertDataValid cert ∧
  ∀ idx : Fin 410, hostTotal8S8 cert (hostAdj8 (canonHost8 idx)) < 0

theorem hostTotal8S8_all_neg_of_410 (cert : CertData8)
    (h410 : ∀ idx : Fin 410, hostTotal8S8 cert (hostAdj8 (canonHost8 idx)) < 0) :
    ∀ g8 : Fin 8 → Fin 8 → Bool,
      IsIrrefl 8 g8 → IsSymm 8 g8 → IsTriFree 8 g8 → hostTotal8S8 cert g8 < 0 := by
  intro g8 h_irrefl h_symm h_tf
  obtain ⟨idx, σ, hσ, hiso⟩ := exists_iso_canonHost8 g8 h_irrefl h_symm h_tf
  rw [hostTotal8S8_iso_invariant cert σ hσ g8 (hostAdj8 (canonHost8 idx)) hiso]
  exact h410 idx

/-- Complete Phase 2 theorem (`253/10000` unconditional sparse-half bound modulo `Host410CertNegHyp`):
    reduces the universal quantification over all 8-vertex triangle-free graphs `g8` to the
    explicit `410`-host evaluation (`idx : Fin 410`). -/
theorem erdos_128_sparse_half_253_10000_of_410_hosts
    (cert : CertData8)
    (hcert : Host410CertNegHyp cert)
    (n : Nat)
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ v : Fin n, adj v v = false)
    (h_symm : ∀ u v : Fin n, adj u v = adj v u)
    (h_tf : ∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) :
    ∃ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 ∧
      10000 * ((List.finRange n).foldl (fun acc u =>
        if S u then
          acc + (List.finRange n).countP (fun v => S v && adj u v)
        else acc) 0) ≤ 506 * n * n := by
  by_cases hn1 : n ≤ 1
  · exact erdos_128_base_cases_0_1 n hn1 adj
  · have hn_pos : 0 < n := by omega
    by_cases hbig : ∃ u : Fin n, 2 * (List.finRange n).countP (fun v => adj u v) ≥ n
    · obtain ⟨u, hu⟩ := hbig
      exact erdos_128_large_degree_witness n adj h_tf u hu
    · have hsub_nat : ∀ u : Fin n, 2 * (List.finRange n).countP (fun v => adj u v) < n := by
        intro u
        by_cases hge : 2 * (List.finRange n).countP (fun v => adj u v) ≥ n
        · exact False.elim (hbig ⟨u, hge⟩)
        · omega
      have hsub : ∀ u : Fin n, 2 * deg n adj u < Int.ofNat n := by
        intro u
        have hdeg_eq : deg n adj u = Int.ofNat ((List.finRange n).countP (fun v => adj u v)) := by
          unfold deg
          have hcon : ∀ v ∈ List.finRange n,
              boolToInt (adj u v) = (if adj u v then (1 : Int) else 0) := by
            intro v _; cases adj u v <;> rfl
          rw [sumList_congr hcon, sumList_bool_eq_countP]
        rw [hdeg_eq]
        have hu := hsub_nat u
        simp only [Int.ofNat_eq_natCast]
        omega
      have hfrac : ∃ (M : Int) (y : Fin n → Int),
          IsScaledFractionalHalf n M y ∧
          5000 * orderedEdgeCost n adj y ≤ 253 * (Int.ofNat n * Int.ofNat n) * (M * M) := by
        refine Classical.byContradiction (fun hno => ?_)
        have hnolow : NoLowScaledFractionalHalf n adj 253 5000 := by
          intro M y hy
          refine Classical.byContradiction (fun hle => ?_)
          exact hno ⟨M, y, hy, by omega⟩
        exact with_replacement_contradiction_S8 hcert.1 n hn_pos adj h_irrefl h_symm h_tf hsub hnolow
          (hostTotal8S8_all_neg_of_410 cert hcert.2)
      obtain ⟨M, y, hy, hbound⟩ := hfrac
      exact has_sparse_half_of_scaled_fractional_half_bound n adj h_irrefl h_symm M y hy hbound

end Erdos128

end
