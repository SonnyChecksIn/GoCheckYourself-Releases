module

public import Erdos128.SamplingBridge
public import Erdos128.Pipage

@[expose] public section

namespace Erdos128

/-!
# Phase 1 End-to-End Wrapper & Anuta / Wiseman Signature Alignment

Combines `W1` (`Core.lean`), `W2–W4` (`RoleSums.lean`), `W5 & W8` (`SamplingBridge.lean`),
and `W9` (`Pipage.lean`) to prove Anuta's exact zero-Mathlib statement at `253/10000`
from any valid level-8 certificate whose `8`-vertex host totals are strictly negative.
Also records the arithmetic dominance corollaries (`253/10000 < 1/39` and `< 261/10000`)
and the Phase-4 `SimpleGraph` bridge specification for Wiseman's signature.
-/

/-- Exact Anuta-style zero-Mathlib sparse-half statement parameterized by `twoBetaNum = 20000 * beta`. -/
def Erdos128SparseHalf (twoBetaNum : Nat) (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ S : Fin n → Bool,
    (List.finRange n).countP (fun v => S v) = n / 2 ∧
    10000 * ((List.finRange n).foldl (fun acc u =>
      if S u then
        acc + (List.finRange n).countP (fun v => S v && adj u v)
      else acc) 0) ≤ twoBetaNum * n * n

/-- Phase 2 + Phase 3 certificate interface: a valid level-8 certificate with all 8-vertex
    triangle-free host evaluations strictly negative (`hostTotal8 cert g8 < 0`). -/
def HostCertNegHyp (cert : CertData8) : Prop :=
  CertDataValid cert ∧
  ∀ g8 : Fin 8 → Fin 8 → Bool,
    IsIrrefl 8 g8 → IsSymm 8 g8 → IsTriFree 8 g8 → hostTotal8 cert g8 < 0

/-- Complete Phase 1 theorem (`253/10000` unconditional sparse-half bound modulo `HostCertNegHyp`):
    matches Anuta's `Challenge` signature verbatim with constant `506 = 2 * 253`. -/
theorem erdos_128_sparse_half_253_10000_of_host_cert
    (cert : CertData8)
    (hcert : HostCertNegHyp cert)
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
        exact with_replacement_contradiction hcert.1 n hn_pos adj h_irrefl h_symm h_tf hsub hnolow hcert.2
      obtain ⟨M, y, hy, hbound⟩ := hfrac
      exact has_sparse_half_of_scaled_fractional_half_bound n adj h_irrefl h_symm M y hy hbound

/-- Anuta `261/10000` (`522`) follows immediately from `253/10000` (`506`). -/
theorem anuta_261_of_253 (n : Nat) (adj : Fin n → Fin n → Bool) :
    Erdos128SparseHalf 506 n adj → Erdos128SparseHalf 522 n adj := by
  intro ⟨S, hcard, hle⟩
  refine ⟨S, hcard, ?_⟩
  have h506 : 506 * n * n ≤ 522 * n * n := by
    have : 506 * (n * n) ≤ 522 * (n * n) := Nat.mul_le_mul_right (n * n) (by decide)
    simpa [Nat.mul_assoc] using this
  exact Nat.le_trans hle h506

/-- Exact arithmetic bridge to Wiseman (`1/39`) and `FormalConjectures` cardinality predicate. -/
theorem wiseman_39_arithmetic_dominance (n m e : Nat) :
    (2 * m + 1 ≥ n ↔ m ≥ n / 2) ∧
    (10000 * (2 * e) ≤ 506 * n * n → 39 * e ≤ n * n) := by
  refine ⟨(cardinality_threshold_equiv_floor_half m n).1, ?_⟩
  intro h
  have h1 : 10000 * e ≤ 253 * (n * n) := by
    rw [Nat.mul_assoc 506 n n] at h
    omega
  have h2 : 10000 * (39 * e) ≤ 10000 * (n * n) := by
    have hmul : 39 * (10000 * e) ≤ 39 * (253 * (n * n)) := Nat.mul_le_mul_left 39 h1
    have hgap : 39 * 253 ≤ 10000 := by decide
    have h3 : 39 * (253 * (n * n)) ≤ 10000 * (n * n) := by
      rw [← Nat.mul_assoc 39 253 (n * n)]
      exact Nat.mul_le_mul_right (n * n) hgap
    have hcomm : 39 * (10000 * e) = 10000 * (39 * e) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 39 10000, Nat.mul_assoc]
    rw [← hcomm]
    exact Nat.le_trans hmul h3
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

/-- Phase-4 Mathlib bridge specification: any type-level finite triangle-free graph `G`
    whose `Fin n` isomorphism transfers `orderedAdjPairs` to `2 * (G.induce S).edgeSet.ncard`
    immediately satisfies Wiseman's `253/10000` and `1/39` dense-contrapositive statements. -/
theorem abstract_wiseman_bridge_of_sparse_half
    (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsparse : Erdos128SparseHalf 506 n adj)
    (edgeCountOf : (Fin n → Bool) → Nat)
    (hdouble : ∀ S : Fin n → Bool, 2 * edgeCountOf S = orderedAdjPairs n adj S) :
    ∃ S : Fin n → Bool,
      2 * ((List.finRange n).countP (fun v => S v)) + 1 ≥ n ∧
      10000 * edgeCountOf S ≤ 253 * (n * n) ∧
      39 * edgeCountOf S ≤ n * n := by
  obtain ⟨S, hcard, hle⟩ := hsparse
  have hge : 2 * ((List.finRange n).countP (fun v => S v)) + 1 ≥ n := by
    rw [hcard]
    exact (cardinality_threshold_equiv_floor_half (n / 2) n).2.2
  have he : 10000 * (2 * edgeCountOf S) ≤ 506 * n * n := by
    rw [hdouble S]
    exact hle
  have h10000 : 10000 * edgeCountOf S ≤ 253 * (n * n) := by
    rw [Nat.mul_assoc 506 n n] at he
    omega
  have h39 : 39 * edgeCountOf S ≤ n * n :=
    (wiseman_39_arithmetic_dominance n 0 (edgeCountOf S)).2 he
  exact ⟨S, hge, h10000, h39⟩

end Erdos128

end
