import ForceMean
import ExtensionMean

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
namespace TimeMean
open NavierStokes.SpacetimeGluing
open NavierStokesR3.CompactTimeIntegral

def timeJet (G : SpaceTime → Space) (n : ℕ) : SpaceTime → Space :=
  normalIter univ G n

theorem timeJet_smooth {G : SpaceTime → Space} (hG : ContDiff ℝ ∞ G) (n : ℕ) :
    ContDiff ℝ ∞ (timeJet G n) := by
  simpa only [timeJet,contDiffOn_univ] using
    normalIter_contDiffOn hG.contDiffOn uniqueDiffOn_univ n

theorem timeJet_eq (G : SpaceTime → Space) (hG : ContDiff ℝ ∞ G)
    (n : ℕ) (t : ℝ) (x : Space) :
    timeJet G n (t,x) = iteratedDeriv n (fun r => G (r,x)) t := by
  simpa only [timeJet,iteratedDerivWithin_univ,univ_prod_univ] using
    (time_slice_iteratedDerivWithin uniqueDiffOn_univ hG.contDiffOn x n (mem_univ t)).symm

theorem timeJet_hasDerivAt (G : SpaceTime → Space) (hG : ContDiff ℝ ∞ G)
    (n : ℕ) (t : ℝ) (x : Space) :
    HasDerivAt (fun r => timeJet G n (r,x)) (timeJet G (n+1) (t,x)) t := by
  have hd := ((timeJet_smooth hG n).differentiable (by simp) (t,x)).hasFDerivAt
  have he := hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  simpa only [timeJet,normalIter,directional,fderivWithin_univ,timeVector,Function.comp_def,id_eq] using he

theorem timeJet_zero_outside {G : SpaceTime → Space} (hG : ContDiff ℝ ∞ G)
    {K : Set Space} (hs : ∀ t x, x ∉ K → G (t,x) = 0)
    (n : ℕ) (t : ℝ) {x : Space} (hx : x ∉ K) : timeJet G n (t,x) = 0 := by
  rw [timeJet_eq G hG n t x]
  have he : (fun r => G (r,x)) = (fun _ : ℝ => (0 : Space)) := funext (fun r => hs r x hx)
  rw [he]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hz : iteratedDeriv n (fun _ : ℝ => (0 : Space)) = (fun _ => 0) := by
      funext r
      cases n with
      | zero => rfl
      | succ n => simp
    rw [hz]
    simp

/-- An actual compactly supported smooth field with zero past integral has
zero integral for every ordinary temporal jet at the joining time. -/
theorem compact_time_jets_mean_zero {G : SpaceTime → Space}
    (hG : ContDiff ℝ ∞ G) {K : Set Space} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → G (t,x) = 0) (T : ℝ)
    (hM : ∀ t ≤ T, (∫ x : Space, G (t,x)) = 0) (n : ℕ) :
    ∀ t ≤ T, (∫ x : Space, timeJet G n (t,x)) = 0 := by
  induction n with
  | zero => exact hM
  | succ n ih =>
    have hz (t : ℝ) (ht : t < T) :
        (∫ x : Space, timeJet G (n+1) (t,x)) = 0 := by
      have hd := hasDerivAt_integral hK
        (timeJet_smooth hG n).continuous.continuousOn
        (timeJet_smooth hG (n+1)).continuous.continuousOn
        (fun r _ x hx => timeJet_zero_outside hG hs n r hx)
        (fun r _ x => timeJet_hasDerivAt G hG n r x)
        (show t ∈ Ioo (t-1) (t+1) from ⟨by linarith,by linarith⟩)
      have hzero : HasDerivAt (fun r => ∫ x : Space, timeJet G n (r,x)) 0 t := by
        apply (hasDerivAt_const t (0 : Space)).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds ht] with r hr
        exact ih r hr.le
      exact hd.unique hzero
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hz t hlt
    · subst t
      have hc : ContinuousOn (fun r => ∫ x : Space, timeJet G (n+1) (r,x))
          (Icc (T-1) (T+1)) :=
        continuousOn_integral_of_contDiffOn hK
          ((timeJet_smooth hG (n+1)).of_le (by simp)).contDiffOn
          (fun r _ x hx => timeJet_zero_outside hG hs (n+1) r hx)
      have hat := hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have he : (fun r => ∫ x : Space, timeJet G (n+1) (r,x)) =ᶠ[𝓝[<] T]
          (fun _ => (0 : Space)) := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hz r hr
      exact tendsto_nhds_unique (hat.tendsto.mono_left nhdsWithin_le_nhds)
        ((tendsto_congr' he).mpr tendsto_const_nhds)

#print axioms timeJet_smooth
#print axioms timeJet_eq
#print axioms timeJet_hasDerivAt
#print axioms timeJet_zero_outside
#print axioms compact_time_jets_mean_zero
end TimeMean
