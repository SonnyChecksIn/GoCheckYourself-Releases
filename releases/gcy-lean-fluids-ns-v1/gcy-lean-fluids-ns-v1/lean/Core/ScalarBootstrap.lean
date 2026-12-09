import FirstHitShared
import BarrierConstants

                                                                                        
noncomputable section
open Set
namespace JustExploringBarriers

theorem small_start_bootstrap (y : ℝ → ℝ) (T b eps H gamma : ℝ)
    (hT : 0 ≤ T) (hb : 0 ≤ b) (he : 0 ≤ eps) (hH : 0 ≤ H) (hg : 0 < gamma)
    (hy : ContinuousOn y (Icc 0 T)) (hy0 : y 0 ≤ eps)
    (henvelope : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, y s ≤ eps+gamma) →
      y t ≤ Real.exp (20*b/smallSpeed b eps H gamma)*(eps+H/smallSpeed b eps H gamma)) :
    ∀ t ∈ Icc 0 T, y t < eps+gamma := by
  apply ForcedBreakdown.first_hit_barrier y T (eps+gamma) hT hy (by linarith)
  intro t ht hprev
  exact lt_of_le_of_lt (henvelope t ht hprev) (small_start_numeric hb he hH hg)

theorem reduction_bootstrap (y : ℝ → ℝ) (T b I H c : ℝ)
    (hT : 0 ≤ T) (hb : 0 ≤ b) (hH : 0 ≤ H) (hc : 0 < c)
    (hy : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = 0)
    (henvelope : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, y s ≤ c/6) →
      y t ≤ Real.exp (20*I+20*b/reductionSpeed b I H c)*H/reductionSpeed b I H c) :
    ∀ t ∈ Icc 0 T, y t < c/12 := by
  have hnum := reduction_numeric (I := I) hb hH hc
  dsimp only at hnum
  have hbound := lt_of_le_of_lt hnum.1 hnum.2
  have hbar : ∀ t ∈ Icc 0 T, y t < c/6 := by
    apply ForcedBreakdown.first_hit_barrier y T (c/6) hT hy (by rw [hy0]; linarith)
    intro t ht hprev
    have h := lt_of_le_of_lt (henvelope t ht hprev) hbound
    linarith
  intro t ht
  have hprev : ∀ s ∈ Icc 0 t, y s ≤ c/6 := by
    intro s hs
    exact (hbar s ⟨hs.1,hs.2.trans ht.2⟩).le
  exact lt_of_le_of_lt (henvelope t ht hprev) hbound

end JustExploringBarriers
#print axioms JustExploringBarriers.small_start_bootstrap
#print axioms JustExploringBarriers.reduction_bootstrap
