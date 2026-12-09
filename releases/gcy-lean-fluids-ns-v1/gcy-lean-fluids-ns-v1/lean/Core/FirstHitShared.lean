import ScalarBarriers
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

noncomputable section
open Set
namespace ForcedBreakdown

theorem first_hit_barrier (W : ℝ → ℝ) (T R : ℝ) (hT : 0 ≤ T)
    (hW : ContinuousOn W (Icc 0 T)) (hzero : W 0 < R)
    (hstrict : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, W s ≤ R) → W t < R) :
    ∀ t ∈ Icc 0 T, W t < R := by
  intro t ht
  by_contra hbad
  have hRt : R ≤ W t := le_of_not_gt hbad
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
  obtain ⟨r,hr,hrW⟩ := intermediate_value_Icc ht.1 (hW.mono hsub) ⟨hzero.le,hRt⟩
  let S : Set ℝ := Icc 0 T ∩ W ⁻¹' {R}
  have hSclosed : IsClosed S := hW.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hScompact : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed inter_subset_left
  have hSne : S.Nonempty := ⟨r,hsub hr,by simpa using hrW⟩
  obtain ⟨a,haS,hamin⟩ := hScompact.exists_isLeast hSne
  have ha : a ∈ Icc (0:ℝ) T := haS.1
  have haW : W a = R := haS.2
  have hbefore : ∀ s ∈ Icc (0:ℝ) a, W s ≤ R := by
    intro s hs
    by_contra hgt
    have hRs : R < W s := lt_of_not_ge hgt
    have hsT : s ≤ T := hs.2.trans ha.2
    have hsub' : Icc (0:ℝ) s ⊆ Icc 0 T := fun x hx => ⟨hx.1,hx.2.trans hsT⟩
    obtain ⟨b,hb,hbW⟩ := intermediate_value_Icc hs.1 (hW.mono hsub') ⟨hzero.le,hRs.le⟩
    have hbS : b ∈ S := ⟨hsub' hb,by simpa using hbW⟩
    have hab : a ≤ b := hamin hbS
    have hsa : s = a := le_antisymm hs.2 (hab.trans hb.2)
    rw [hsa,haW] at hRs
    exact lt_irrefl _ hRs
  have h := hstrict a ha hbefore
  rw [haW] at h
  exact lt_irrefl _ h

theorem quadratic_bootstrap (W : ℝ → ℝ) (T A K : ℝ) (hT : 0 ≤ T)
    (hA : 0 < A) (hK : 0 ≤ K) (hsmall : K*(2*A) ≤ 1/4)
    (hW : ContinuousOn W (Icc 0 T)) (hzero : W 0 ≤ A)
    (hbound : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, W s ≤ 2*A) →
      W t ≤ A+K*(2*A)^2) :
    ∀ t ∈ Icc 0 T, W t < 2*A := by
  apply first_hit_barrier W T (2*A) hT hW (by linarith)
  intro t ht hprev
  have h := hbound t ht hprev
  have hm := mul_le_mul_of_nonneg_right hsmall (by linarith : 0 ≤ 2*A)
  nlinarith

#print axioms first_hit_barrier
#print axioms quadratic_bootstrap
end ForcedBreakdown
