import TimeMean

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
namespace GluingMean
open NavierStokes.SpacetimeGluing

def weighted (w : Space → ℝ) (F : SpaceTime → Space) : SpaceTime → Space :=
  fun z => w z.2 • F z

private theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n).le

theorem trace_eq_jet {T : ℝ} {F : SpaceTime → Space}
    (hF : ContDiffOn ℝ ∞ F (past T)) (n : ℕ) (x : Space) :
    normalTrace T F n x = TimeMean.timeJet (smoothExtension T F hF) n (T,x) := by
  let H := smoothExtension T F hF
  have hH : ContDiff ℝ ∞ H := smoothExtension_contDiff hF
  rw [normalTrace_eq_time_jet hF,TimeMean.timeJet_eq H hH n T x]
  have he : EqOn (fun r => F (r,x)) (fun r => H (r,x)) (Iic T) := by
    intro r hr
    exact (smoothExtension_eqOn_past hF (show (r,x) ∈ past T from ⟨hr,mem_univ x⟩)).symm
  rw [iteratedDerivWithin_congr he (le_refl T)]
  have hs : ContDiff ℝ ∞ (fun r => H (r,x)) :=
    hH.comp (contDiff_id.prodMk contDiff_const)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic T)
      ((hs.of_le (nat_le_infty n)).contDiffAt) (le_refl T)]
  rw [iteratedDeriv_eq_iteratedFDeriv]

theorem weighted_trace_eq_jet {T : ℝ} {F : SpaceTime → Space}
    (hF : ContDiffOn ℝ ∞ F (past T)) (w : Space → ℝ)
    (hw : ContDiff ℝ ∞ w) (n : ℕ) (x : Space) :
    w x • normalTrace T F n x =
      TimeMean.timeJet (weighted w (smoothExtension T F hF)) n (T,x) := by
  let H := smoothExtension T F hF
  have hH : ContDiff ℝ ∞ H := smoothExtension_contDiff hF
  have hG : ContDiff ℝ ∞ (weighted w H) :=
    (hw.comp contDiff_snd).smul hH
  rw [trace_eq_jet hF,TimeMean.timeJet_eq H hH n T x,
    TimeMean.timeJet_eq (weighted w H) hG n T x]
  have hs : ContDiff ℝ ∞ (fun r => H (r,x)) :=
    hH.comp (contDiff_id.prodMk contDiff_const)
  exact (iteratedDeriv_const_smul ((hs.of_le (nat_le_infty n)).contDiffAt) (w x)).symm

/-- The original Taylor--Borel gluing preserves a zero weighted integral;
this includes a compact spatial cutoff applied after gluing. -/
theorem weighted_smoothExtension_mean_zero {T : ℝ} {F : SpaceTime → Space}
    (hF : ContDiffOn ℝ ∞ F (past T)) (w : Space → ℝ)
    (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w)
    (hM : ∀ t ≤ T, (∫ x : Space, w x • F (t,x)) = 0) (t : ℝ) :
    (∫ x : Space, w x • smoothExtension T F hF (t,x)) = 0 := by
  let H := smoothExtension T F hF
  have hH : ContDiff ℝ ∞ H := smoothExtension_contDiff hF
  let G := weighted w H
  have hG : ContDiff ℝ ∞ G := (hw.comp contDiff_snd).smul hH
  have hs : ∀ r x, x ∉ tsupport w → G (r,x) = 0 := by
    intro r x hx
    have hz : w x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    simp only [G,weighted,hz,zero_smul]
  have hMG : ∀ r ≤ T, (∫ x : Space, G (r,x)) = 0 := by
    intro r hr
    have he : (fun x => G (r,x)) = (fun x => w x • F (r,x)) := by
      funext x
      change w x • smoothExtension T F hF (r,x) = _
      rw [smoothExtension_eqOn_past hF (show (r,x) ∈ past T from ⟨hr,mem_univ x⟩)]
    rw [he]
    exact hM r hr
  have hI (n : ℕ) : Integrable (fun x => w x • normalTrace T F n x) volume :=
    (hw.continuous.smul (normalTrace_contDiff hF n).continuous).integrable_of_hasCompactSupport
      hcw.smul_right
  have hcoeff (n : ℕ) : (∫ x : Space, w x • normalTrace T F n x) = 0 := by
    have hj := TimeMean.compact_time_jets_mean_zero hG hcw hs T hMG n T (le_refl T)
    have he : (fun x => w x • normalTrace T F n x) =
        (fun x => TimeMean.timeJet G n (T,x)) :=
      funext (weighted_trace_eq_jet hF w hw n)
    rwa [he]
  by_cases ht : t ≤ T
  · have he : (fun x => w x • smoothExtension T F hF (t,x)) =
        (fun x => w x • F (t,x)) := by
      funext x
      rw [smoothExtension_eqOn_past hF (show (t,x) ∈ past T from ⟨ht,mem_univ x⟩)]
    rw [he]
    exact hM t ht
  · have he : (fun x => w x • smoothExtension T F hF (t,x)) =
        (fun x => w x • NavierStokes.SpatialBorelExtension.extension
          (normalTrace T F) (normalTrace_contDiff hF) (t-T,x)) := by
      funext x
      simp only [smoothExtension,glue,ht,ite_false,
        NavierStokes.SpatialBorelExtension.rightExtension]
    rw [he]
    exact ExtensionMean.weighted_borel_integral_zero (normalTrace T F)
      (normalTrace_contDiff hF) w volume hI hcoeff (t-T)

#print axioms trace_eq_jet
#print axioms weighted_trace_eq_jet
#print axioms weighted_smoothExtension_mean_zero

theorem compact_join_mean_zero {G : SpaceTime → Space}
    (hG : ContDiff ℝ ∞ G) {K : Set Space} (hK : IsCompact K)
    (hs : ∀ r x, x ∉ K → G (r,x) = 0) (T : ℝ)
    (hM : ∀ r < T, (∫ x : Space, G (r,x)) = 0) :
    (∫ x : Space, G (T,x)) = 0 := by
  have hc : ContinuousOn (fun r => ∫ x : Space, G (r,x)) (Icc (T-1) (T+1)) :=
    NavierStokesR3.CompactTimeIntegral.continuousOn_integral_of_contDiffOn hK
      (hG.of_le (by simp)).contDiffOn (fun r _ x hx => hs r x hx)
  have hat := hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have he : (fun r => ∫ x : Space, G (r,x)) =ᶠ[𝓝[<] T] (fun _ => (0 : Space)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hM r hr
  exact tendsto_nhds_unique (hat.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_congr' he).mpr tendsto_const_nhds)

/-- For the exact extension formula, the strict past already determines
zero mean in the entire future. No assumption at the join is needed. -/
theorem weighted_smoothExtension_mean_zero_of_lt {T : ℝ} {F : SpaceTime → Space}
    (hF : ContDiffOn ℝ ∞ F (past T)) (w : Space → ℝ)
    (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w)
    (hM : ∀ r < T, (∫ x : Space, w x • smoothExtension T F hF (r,x)) = 0)
    (t : ℝ) : (∫ x : Space, w x • smoothExtension T F hF (t,x)) = 0 := by
  let G := weighted w (smoothExtension T F hF)
  have hG : ContDiff ℝ ∞ G :=
    (hw.comp contDiff_snd).smul (smoothExtension_contDiff hF)
  have hs : ∀ r x, x ∉ tsupport w → G (r,x) = 0 := by
    intro r x hx
    have hz : w x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    simp only [G,weighted,hz,zero_smul]
  have hjoin : (∫ x : Space, G (T,x)) = 0 :=
    compact_join_mean_zero hG hcw hs T hM
  apply weighted_smoothExtension_mean_zero hF w hw hcw _ t
  intro r hr
  have he : (fun x => w x • F (r,x)) = (fun x => G (r,x)) := by
    funext x
    change w x • F (r,x) = w x • smoothExtension T F hF (r,x)
    rw [smoothExtension_eqOn_past hF (show (r,x) ∈ past T from ⟨hr,mem_univ x⟩)]
  rw [he]
  rcases lt_or_eq_of_le hr with hlt | heq
  · exact hM r hlt
  · simpa only [heq] using hjoin

#print axioms compact_join_mean_zero
#print axioms weighted_smoothExtension_mean_zero_of_lt
end GluingMean
