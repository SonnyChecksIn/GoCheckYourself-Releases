                                             
                                                   
                                                              
import JustCheckin.EscapeReplaySmooth
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace JustCheckin.A3
open JustCheckin

theorem stepG_fderiv_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S S' U : Set SpaceTime) (a : SpaceTime) (hU : IsOpen U) (hS' : UniqueDiffOn ℝ S')
    (F G : SpaceTime → E) (hsub : ∀ w ∈ S' ∩ U, w + a ∈ S)
    (heq : ∀ w ∈ S' ∩ U, F w = G (w + a)) (z : SpaceTime) (hz : z ∈ S' ∩ U)
    (hG : DifferentiableWithinAt ℝ G S (z + a)) :
    fderivWithin ℝ F S' z = fderivWithin ℝ G S (z + a) := by
  have h1 := hG.hasFDerivWithinAt
  have ht : HasFDerivWithinAt (fun w : SpaceTime => w + a)
      (ContinuousLinearMap.id ℝ SpaceTime) (S' ∩ U) z :=
    ((hasFDerivAt_id z).add_const a).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun w => G (w + a)) (fderivWithin ℝ G S (z + a)) (S' ∩ U) z := by
    have := h1.comp z ht (fun w hw => hsub w hw)
    simpa [Function.comp_def] using this
  have h3 : HasFDerivWithinAt (fun w => G (w + a)) (fderivWithin ℝ G S (z + a)) S' z :=
    (hasFDerivWithinAt_inter (hU.mem_nhds hz.2)).mp h2
  have h4 : HasFDerivWithinAt F (fderivWithin ℝ G S (z + a)) S' z := by
    apply h3.congr_of_eventuallyEq _ (heq z hz)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz.2)]
      with w hw1 hw2
    exact heq w ⟨hw1, hw2⟩
  exact h4.fderivWithin (hS' z hz.1)

def stepG_res (ν : ℝ) (S : Set SpaceTime) (h u : Velocity) (π : Pressure)
    (z : SpaceTime) : Space :=
  fderivWithin ℝ u S z timeDirection + fderivWithin ℝ u S z (u z, 0) -
    ν • ∑ j : Fin 3, fderivWithin ℝ (fun w => fderivWithin ℝ u S w (spatialDirection j)) S z
      (spatialDirection j) +
    coordinates.symm (fun j => fderivWithin ℝ π S z (spatialDirection j)) - h z

def stepG_div (S : Set SpaceTime) (u : Velocity) (z : SpaceTime) : ℝ :=
  ∑ j : Fin 3, fderivWithin ℝ u S z (spatialDirection j) j

theorem stepG_slabResidual_eq (ν T : ℝ) (h u : Velocity) (π : Pressure) (z : SpaceTime) :
    slabResidual ν T h u π z = stepG_res ν (slab T) h u π z := rfl

theorem stepG_slabDivergence_eq (T : ℝ) (u : Velocity) (z : SpaceTime) :
    slabDivergence T u z = stepG_div (slab T) u z := rfl

theorem stepG_residual_eq (ν : ℝ) (h u : Velocity) (π : Pressure) (z : SpaceTime) :
    Statement.residual ν h u π z = stepG_res ν domain h u π z := rfl

theorem stepG_divergence_eq (u : Velocity) (z : SpaceTime) :
    Statement.divergence u z = stepG_div domain u z := rfl

theorem stepG_res_transfer (ν : ℝ) (S S' U : Set SpaceTime) (a : SpaceTime) (hU : IsOpen U)
    (hS : UniqueDiffOn ℝ S) (hS' : UniqueDiffOn ℝ S')
    (u v h h' : Velocity) (p q : Pressure) (hv : ContDiffOn ℝ ∞ v S) (hq : ContDiffOn ℝ ∞ q S)
    (hsub : ∀ w ∈ S' ∩ U, w + a ∈ S)
    (hu : ∀ w ∈ S' ∩ U, u w = v (w + a)) (hp : ∀ w ∈ S' ∩ U, p w = q (w + a))
    (hh : ∀ w ∈ S' ∩ U, h w = h' (w + a)) (z : SpaceTime) (hz : z ∈ S' ∩ U) :
    stepG_res ν S' h u p z = stepG_res ν S h' v q (z + a) ∧
      stepG_div S' u z = stepG_div S v (z + a) := by
  have hvd : DifferentiableOn ℝ v S := hv.differentiableOn (by simp)
  have hqd : DifferentiableOn ℝ q S := hq.differentiableOn (by simp)
  have hD : ∀ w ∈ S' ∩ U, fderivWithin ℝ u S' w = fderivWithin ℝ v S (w + a) := fun w hw =>
    stepG_fderiv_transfer S S' U a hU hS' u v hsub hu w hw (hvd _ (hsub w hw))
  have hP : fderivWithin ℝ p S' z = fderivWithin ℝ q S (z + a) :=
    stepG_fderiv_transfer S S' U a hU hS' p q hsub hp z hz (hqd _ (hsub z hz))
  have h2 : ∀ j : Fin 3,
      fderivWithin ℝ (fun w => fderivWithin ℝ u S' w (spatialDirection j)) S' z =
        fderivWithin ℝ (fun w => fderivWithin ℝ v S w (spatialDirection j)) S (z + a) := by
    intro j
    have hG : ContDiffOn ℝ ∞ (fun w => fderivWithin ℝ v S w (spatialDirection j)) S :=
      (hv.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const
    exact stepG_fderiv_transfer S S' U a hU hS' _ _ hsub
      (fun w hw => by simp only [hD w hw]) z hz
      ((hG.differentiableOn (by simp)) _ (hsub z hz))
  constructor
  · unfold stepG_res
    rw [hD z hz, hP, hu z hz, hh z hz]
    simp only [h2]
  · unfold stepG_div
    rw [hD z hz]

theorem stepG_smooth_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S S' U : Set SpaceTime) (a : SpaceTime) (F G : SpaceTime → E)
    (hG : ContDiffOn ℝ ∞ G S) (hsub : ∀ w ∈ S' ∩ U, w + a ∈ S)
    (heq : ∀ w ∈ S' ∩ U, F w = G (w + a)) : ContDiffOn ℝ ∞ F (S' ∩ U) := by
  have h1 : ContDiffOn ℝ ∞ (G ∘ fun w : SpaceTime => w + a) (S' ∩ U) :=
    hG.comp (contDiff_id.add contDiff_const).contDiffOn (fun w hw => hsub w hw)
  exact h1.congr (fun w hw => heq w hw)

theorem stepG_tshift_eq {E : Type*} (s : ℝ) (F : SpaceTime → E) (w : SpaceTime) :
    timeShift s F w = F (w + ((0 : Space), s)) := by
  show F (w.1, s + w.2) = F (w + ((0 : Space), s))
  congr 1
  ext <;> simp [add_comm]

theorem stepG_shift_mem (T T' s : ℝ) (hs : 0 ≤ s) (hle : s + T' ≤ T) (w : SpaceTime)
    (hw : w ∈ slab T') : w + ((0 : Space), s) ∈ slab T := by
  obtain ⟨-, h1, h2⟩ := hw
  refine ⟨mem_univ _, ?_, ?_⟩ <;> simp <;> linarith

theorem stepG_shift (ν T T' s : ℝ) (hT : 0 < T) (hT' : 0 < T') (hs : 0 ≤ s) (hle : s + T' ≤ T)
    (h : Velocity) (v0 : Space → Space) (v : Velocity) (q : Pressure)
    (hsol : LocalClassical ν T h v0 v q) :
    LocalClassical ν T' (timeShift s h) (fun x => v (x, s)) (timeShift s v) (timeShift s q) := by
  have hsub : ∀ w ∈ slab T' ∩ univ, w + ((0 : Space), s) ∈ slab T :=
    fun w hw => stepG_shift_mem T T' s hs hle w hw.1
  have hmem : ∀ z ∈ slab T', ((z.1, s + z.2) : SpaceTime) ∈ slab T := by
    intro z hz
    obtain ⟨-, h1, h2⟩ := hz
    exact ⟨mem_univ _, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using stepG_smooth_piece (slab T) (slab T') univ _ _ v hsol.velocity_smooth hsub
      (fun w _ => stepG_tshift_eq s v w)
  · simpa using stepG_smooth_piece (slab T) (slab T') univ _ _ q hsol.pressure_smooth hsub
      (fun w _ => stepG_tshift_eq s q w)
  · intro z hz j
    exact hsol.velocity_periodic (z.1, s + z.2) (hmem z hz) j
  · intro z hz j
    exact hsol.pressure_periodic (z.1, s + z.2) (hmem z hz) j
  · intro t ht
    exact hsol.mean_velocity (s + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    exact hsol.mean_pressure (s + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro x
    simp [timeShift]
  · intro z hz
    have hz' : z ∈ slab T' ∩ univ := ⟨hz, mem_univ _⟩
    have := (stepG_res_transfer ν (slab T) (slab T') univ _ isOpen_univ (slab_unique T hT)
      (slab_unique T' hT') (timeShift s v) v (timeShift s h) h (timeShift s q) q
      hsol.velocity_smooth hsol.pressure_smooth hsub (fun w _ => stepG_tshift_eq s v w)
      (fun w _ => stepG_tshift_eq s q w) (fun w _ => stepG_tshift_eq s h w) z hz').1
    rw [stepG_slabResidual_eq, this, ← stepG_slabResidual_eq]
    exact hsol.momentum _ (hsub z hz')
  · intro z hz
    have hz' : z ∈ slab T' ∩ univ := ⟨hz, mem_univ _⟩
    have := (stepG_res_transfer ν (slab T) (slab T') univ _ isOpen_univ (slab_unique T hT)
      (slab_unique T' hT') (timeShift s v) v (timeShift s h) h (timeShift s q) q
      hsol.velocity_smooth hsol.pressure_smooth hsub (fun w _ => stepG_tshift_eq s v w)
      (fun w _ => stepG_tshift_eq s q w) (fun w _ => stepG_tshift_eq s h w) z hz').2
    rw [stepG_slabDivergence_eq, this, ← stepG_slabDivergence_eq]
    exact hsol.incompressible _ (hsub z hz')

theorem stepG_restrict (ν T T' : ℝ) (hT' : 0 < T') (hle : T' ≤ T)
    (h : Velocity) (v0 : Space → Space) (v : Velocity) (q : Pressure)
    (hsol : LocalClassical ν T h v0 v q) : LocalClassical ν T' h v0 v q := by
  have := stepG_shift ν T T' 0 (lt_of_lt_of_le hT' hle) hT' le_rfl (by linarith) h v0 v q hsol
  have e1 : timeShift 0 h = h := funext fun z => by simp [timeShift]
  have e2 : timeShift 0 v = v := funext fun z => by simp [timeShift]
  have e3 : timeShift 0 q = q := funext fun z => by simp [timeShift]
  have e4 : (fun x => v (x, 0)) = v0 := funext fun x => hsol.initial_trace x
  rwa [e1, e2, e3, e4] at this

theorem stepG_agree (ν T1 T2 : ℝ) (hν : 0 < ν) (hT1 : 0 < T1) (hT2 : 0 < T2)
    (h : Velocity) (v0 : Space → Space) (u v : Velocity) (p q : Pressure)
    (hu : LocalClassical ν T1 h v0 u p) (hv : LocalClassical ν T2 h v0 v q)
    (w : SpaceTime) (hw1 : w ∈ slab T1) (hw2 : w ∈ slab T2) : u w = v w ∧ p w = q w := by
  have hm : 0 < min T1 T2 := lt_min hT1 hT2
  have hu' := stepG_restrict ν T1 _ hm (min_le_left _ _) h v0 u p hu
  have hv' := stepG_restrict ν T2 _ hm (min_le_right _ _) h v0 v q hv
  have hw : w ∈ slab (min T1 T2) := ⟨mem_univ _, hw1.2.1, le_min hw1.2.2 hw2.2.2⟩
  have := stepC_classical_uniqueness ν _ hν hm h v0 u v p q hu' hv'
  exact ⟨this.1 w hw, this.2 w hw⟩

def stepG_glue {E : Type*} (T t0 : ℝ) (u v : SpaceTime → E) : SpaceTime → E :=
  fun z => if z.2 ≤ T then u z else v (z.1, z.2 - t0)

theorem stepG_pair_eq (t0 : ℝ) (w : SpaceTime) :
    w + ((0 : Space), -t0) = (w.1, w.2 - t0) := by
  ext <;> simp [sub_eq_add_neg]

theorem stepG_extend (ν T τ t0 : ℝ) (hν : 0 < ν) (hτ : 0 < τ) (ht0 : 0 ≤ t0) (hlt : t0 < T)
    (hTle : T ≤ t0 + τ) (h : Velocity) (v0 : Space → Space) (u v : Velocity) (π q : Pressure)
    (hu : LocalClassical ν T h v0 u π)
    (hv : LocalClassical ν τ (timeShift t0 h) (fun x => u (x, t0)) v q) :
    LocalClassical ν (t0 + τ) h v0 (stepG_glue T t0 u v) (stepG_glue T t0 π q) := by
  have hT : 0 < T := by linarith
  have hT' : 0 < t0 + τ := by linarith
  have hL : 0 < T - t0 := by linarith
                             
  have hu' := stepG_shift ν T (T - t0) t0 hT hL ht0 (by linarith) h v0 u π hu
  have hv' := stepG_restrict ν τ (T - t0) hL (by linarith) _ _ v q hv
  have hov := stepC_classical_uniqueness ν _ hν hL _ _ _ _ _ _ hu' hv'
  set W := stepG_glue T t0 u v with hW
  set P := stepG_glue T t0 π q with hP
  set a2 : SpaceTime := ((0 : Space), -t0) with ha2
  let U1 : Set SpaceTime := {w | w.2 < T}
  let U2 : Set SpaceTime := {w | t0 < w.2}
  have hU1 : IsOpen U1 := isOpen_lt continuous_snd continuous_const
  have hU2 : IsOpen U2 := isOpen_lt continuous_const continuous_snd
  have hsub1 : ∀ w ∈ slab (t0 + τ) ∩ U1, w + 0 ∈ slab T := by
    intro w hw
    obtain ⟨⟨-, h1, -⟩, h3⟩ := hw
    rw [add_zero]
    exact ⟨mem_univ _, h1, le_of_lt h3⟩
  have hsub2 : ∀ w ∈ slab (t0 + τ) ∩ U2, w + a2 ∈ slab τ := by
    intro w hw
    obtain ⟨⟨-, h1, h2⟩, h3⟩ := hw
    have h3' : t0 < w.2 := h3
    rw [ha2, stepG_pair_eq]
    exact ⟨mem_univ _, by simp only; linarith, by simp only; linarith⟩
  have hovmem : ∀ w : SpaceTime, t0 < w.2 → w.2 ≤ T → (w.1, w.2 - t0) ∈ slab (T - t0) := by
    intro w h1 h2
    exact ⟨mem_univ _, by simp only; linarith, by simp only; linarith⟩
  have hovu : ∀ w : SpaceTime, t0 < w.2 → w.2 ≤ T → u w = v (w.1, w.2 - t0) := by
    intro w h1 h2
    have := hov.1 _ (hovmem w h1 h2)
    simpa [timeShift] using this
  have hovp : ∀ w : SpaceTime, t0 < w.2 → w.2 ≤ T → π w = q (w.1, w.2 - t0) := by
    intro w h1 h2
    have := hov.2 _ (hovmem w h1 h2)
    simpa [timeShift] using this
  have heW1 : ∀ w ∈ slab (t0 + τ) ∩ U1, W w = u (w + 0) := by
    intro w hw
    have : w.2 ≤ T := le_of_lt hw.2
    simp [hW, stepG_glue, this]
  have heP1 : ∀ w ∈ slab (t0 + τ) ∩ U1, P w = π (w + 0) := by
    intro w hw
    have : w.2 ≤ T := le_of_lt hw.2
    simp [hP, stepG_glue, this]
  have heW2 : ∀ w ∈ slab (t0 + τ) ∩ U2, W w = v (w + a2) := by
    intro w hw
    rw [ha2, stepG_pair_eq]
    by_cases hc : w.2 ≤ T
    · simp only [hW, stepG_glue, hc, ↓reduceIte]; exact hovu w hw.2 hc
    · simp only [hW, stepG_glue, hc, ↓reduceIte]
  have heP2 : ∀ w ∈ slab (t0 + τ) ∩ U2, P w = q (w + a2) := by
    intro w hw
    rw [ha2, stepG_pair_eq]
    by_cases hc : w.2 ≤ T
    · simp only [hP, stepG_glue, hc, ↓reduceIte]; exact hovp w hw.2 hc
    · simp only [hP, stepG_glue, hc, ↓reduceIte]
  have heh1 : ∀ w ∈ slab (t0 + τ) ∩ U1, h w = h (w + 0) := by simp
  have heh2 : ∀ w ∈ slab (t0 + τ) ∩ U2, h w = timeShift t0 h (w + a2) := by
    intro w _
    rw [ha2, stepG_pair_eq]
    simp [timeShift]
  have hcover : ∀ z ∈ slab (t0 + τ), z ∈ slab (t0 + τ) ∩ U1 ∨ z ∈ slab (t0 + τ) ∩ U2 := by
    intro z hz
    by_cases hc : z.2 < T
    · exact Or.inl ⟨hz, hc⟩
    · exact Or.inr ⟨hz, show t0 < z.2 by linarith [not_lt.mp hc]⟩
  have hres : ∀ z ∈ slab (t0 + τ),
      slabResidual ν (t0 + τ) h W P z = 0 ∧ slabDivergence (t0 + τ) W z = 0 := by
    intro z hz
    rw [stepG_slabResidual_eq, stepG_slabDivergence_eq]
    rcases hcover z hz with hz1 | hz2
    · have := stepG_res_transfer ν (slab T) (slab (t0 + τ)) U1 0 hU1 (slab_unique T hT)
        (slab_unique _ hT') W u h h P π hu.velocity_smooth hu.pressure_smooth hsub1
        heW1 heP1 heh1 z hz1
      rw [this.1, this.2, ← stepG_slabResidual_eq, ← stepG_slabDivergence_eq]
      exact ⟨hu.momentum _ (hsub1 z hz1), hu.incompressible _ (hsub1 z hz1)⟩
    · have := stepG_res_transfer ν (slab τ) (slab (t0 + τ)) U2 a2 hU2 (slab_unique τ hτ)
        (slab_unique _ hT') W v h (timeShift t0 h) P q hv.velocity_smooth hv.pressure_smooth
        hsub2 heW2 heP2 heh2 z hz2
      rw [this.1, this.2, ← stepG_slabResidual_eq, ← stepG_slabDivergence_eq]
      exact ⟨hv.momentum _ (hsub2 z hz2), hv.incompressible _ (hsub2 z hz2)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro z hz
    rcases hcover z hz with hz1 | hz2
    · exact ⟨U1, hU1, hz1.2,
        stepG_smooth_piece _ _ _ _ W u hu.velocity_smooth hsub1 heW1⟩
    · exact ⟨U2, hU2, hz2.2,
        stepG_smooth_piece _ _ _ _ W v hv.velocity_smooth hsub2 heW2⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro z hz
    rcases hcover z hz with hz1 | hz2
    · exact ⟨U1, hU1, hz1.2,
        stepG_smooth_piece _ _ _ _ P π hu.pressure_smooth hsub1 heP1⟩
    · exact ⟨U2, hU2, hz2.2,
        stepG_smooth_piece _ _ _ _ P q hv.pressure_smooth hsub2 heP2⟩
  · intro z hz j
    obtain ⟨-, h1, h2⟩ := hz
    by_cases hc : z.2 ≤ T
    · simp only [hW, stepG_glue, hc, ↓reduceIte]
      exact hu.velocity_periodic z ⟨mem_univ _, h1, hc⟩ j
    · simp only [hW, stepG_glue, hc, ↓reduceIte]
      exact hv.velocity_periodic (z.1, z.2 - t0)
        ⟨mem_univ _, by simp only; linarith [not_le.mp hc], by simp only; linarith⟩ j
  · intro z hz j
    obtain ⟨-, h1, h2⟩ := hz
    by_cases hc : z.2 ≤ T
    · simp only [hP, stepG_glue, hc, ↓reduceIte]
      exact hu.pressure_periodic z ⟨mem_univ _, h1, hc⟩ j
    · simp only [hP, stepG_glue, hc, ↓reduceIte]
      exact hv.pressure_periodic (z.1, z.2 - t0)
        ⟨mem_univ _, by simp only; linarith [not_le.mp hc], by simp only; linarith⟩ j
  · intro t ht
    by_cases hc : t ≤ T
    · have := hu.mean_velocity t ⟨ht.1, hc⟩
      simpa [spatialMean, hW, stepG_glue, hc] using this
    · have := hv.mean_velocity (t - t0) ⟨by linarith [not_le.mp hc], by linarith [ht.2]⟩
      simpa [spatialMean, hW, stepG_glue, hc] using this
  · intro t ht
    by_cases hc : t ≤ T
    · have := hu.mean_pressure t ⟨ht.1, hc⟩
      simpa [scalarMean, hP, stepG_glue, hc] using this
    · have := hv.mean_pressure (t - t0) ⟨by linarith [not_le.mp hc], by linarith [ht.2]⟩
      simpa [scalarMean, hP, stepG_glue, hc] using this
  · intro x
    have : (0 : ℝ) ≤ T := hT.le
    simp [hW, stepG_glue, this, hu.initial_trace x]
  · exact fun z hz => (hres z hz).1
  · exact fun z hz => (hres z hz).2

theorem stepG_zero_datum : SmoothDatum (fun _ : Space => (0 : Space)) := by
  refine ⟨contDiff_const, fun _ _ => rfl, ?_, ?_⟩
  · simp [Statement.cubeIntegral]
  · intro x; simp

theorem stepG_zero_norm : Statement.sobolevNorm 3 (fun _ : Space => (0 : Space)) = 0 := by
  have hc : ∀ k, Statement.fourierCoefficient (fun _ : Space => (0 : Space)) k = 0 := by
    intro k
    have h0 : Statement.complexify (0 : Space) = 0 := by
      simp only [Statement.complexify]
      simp
      rfl
    simp [Statement.fourierCoefficient, h0]
  simp [Statement.sobolevNorm, Statement.sobolevSquare, hc]

theorem stepG_global_from_apriori (ν M K : ℝ) (hν : 0 < ν) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (h : Velocity) (hh : GlobalForce h) (hb : ∀ t ∈ times, hnorm 3 h t ≤ K)
    (hC02 : ∀ (v0 : Space → Space), SmoothDatum v0 → Statement.sobolevNorm 3 v0 ≤ M →
      ∃ u : Velocity, ∃ π : Pressure,
        LocalClassical ν (A1.restartTau ν M K) h v0 u π ∧
        ∀ t ∈ Icc (0 : ℝ) (A1.restartTau ν M K), hnorm 3 u t ≤ 2 * (M+1))
    (hC03 : ∀ (T : ℝ), 0 < T → ∀ (u : Velocity) (π : Pressure),
      LocalClassical ν T h (fun _ => 0) u π → ∀ t0 ∈ Icc (0 : ℝ) T, hnorm 3 u t0 ≤ M →
      ∃ v : Velocity, ∃ q : Pressure,
        LocalClassical ν (A1.restartTau ν M K) (timeShift t0 h) (fun x => u (x,t0)) v q)
    (hap : ∀ T : ℝ, 0 < T → ∀ u : Velocity, ∀ π : Pressure,
      LocalClassical ν T h (fun _ => 0) u π → ∀ t ∈ Icc (0 : ℝ) T, hnorm 3 u t ≤ M) :
    ∃ u : Velocity, ∃ π : Pressure,
      GlobalClassical ν h (fun _ => 0) u π ∧ ∀ t ∈ times, hnorm 3 u t ≤ M := by
  set τ := A1.restartTau ν M K with hτdef
  have hτ : 0 < τ := A1.restartTau_pos ν M K hν hM hK
  let Tn : ℕ → ℝ := fun n => τ + n * (τ / 2)
  have hTn : ∀ n, 0 < Tn n := fun n => by
    have : (0 : ℝ) ≤ n * (τ / 2) := by positivity
    show 0 < τ + n * (τ / 2); linarith
  have hS : ∀ n : ℕ, ∃ u : Velocity, ∃ π : Pressure,
      LocalClassical ν (Tn n) h (fun _ => 0) u π := by
    intro n
    induction n with
    | zero =>
      obtain ⟨u, π, hu, -⟩ := hC02 _ stepG_zero_datum (by rw [stepG_zero_norm]; exact hM)
      exact ⟨u, π, by simpa [Tn] using hu⟩
    | succ n ih =>
      obtain ⟨u, π, hu⟩ := ih
      have hn : (0 : ℝ) ≤ n * (τ / 2) := by positivity
      set t0 : ℝ := Tn n - τ / 2 with ht0
      have ht0' : t0 = τ / 2 + n * (τ / 2) := by simp only [ht0, Tn]; ring
      have ht0n : 0 ≤ t0 := by rw [ht0']; linarith
      have ht0T : t0 ≤ Tn n := by rw [ht0]; linarith
      obtain ⟨v, q, hv⟩ := hC03 (Tn n) (hTn n) u π hu t0 ⟨ht0n, ht0T⟩
        (hap (Tn n) (hTn n) u π hu t0 ⟨ht0n, ht0T⟩)
      have hext := stepG_extend ν (Tn n) τ t0 hν hτ ht0n (by rw [ht0]; linarith)
        (by rw [ht0]; linarith) h _ u v π q hu hv
      have he : t0 + τ = Tn (n + 1) := by rw [ht0']; simp only [Tn]; push_cast; ring
      rw [he] at hext
      exact ⟨_, _, hext⟩
  choose sol press hsol using hS
  have hagree : ∀ m n w, w ∈ slab (Tn m) → w ∈ slab (Tn n) →
      sol m w = sol n w ∧ press m w = press n w := fun m n w hm hn =>
    stepG_agree ν _ _ hν (hTn m) (hTn n) h _ _ _ _ _ (hsol m) (hsol n) w hm hn
  let N : ℝ → ℕ := fun t => ⌈2 * (t + 1) / τ⌉₊
  have hN : ∀ t : ℝ, 0 ≤ t → t + 1 < Tn (N t) := by
    intro t ht
    have h1 : 2 * (t + 1) / τ ≤ (N t : ℝ) := Nat.le_ceil _
    have h2 : t + 1 ≤ (N t : ℝ) * (τ / 2) := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt (half_pos hτ))
      calc t + 1 = 2 * (t + 1) / τ * (τ / 2) := by field_simp
        _ ≤ _ := this
    show t + 1 < τ + (N t : ℝ) * (τ / 2)
    linarith
  have hNmem : ∀ z ∈ domain, z ∈ slab (Tn (N z.2)) := by
    intro z hz
    have h0 : 0 ≤ z.2 := hz.2
    exact ⟨mem_univ _, h0, by linarith [hN z.2 h0]⟩
  let u : Velocity := fun z => sol (N z.2) z
  let π : Pressure := fun z => press (N z.2) z
                                                  
  have hloc : ∀ n : ℕ, ∀ w ∈ domain ∩ {w : SpaceTime | w.2 < Tn n},
      u w = sol n (w + 0) ∧ π w = press n (w + 0) := by
    intro n w hw
    rw [add_zero]
    exact hagree _ _ w (hNmem w hw.1) ⟨mem_univ _, hw.1.2, le_of_lt hw.2⟩
  have hsubn : ∀ n : ℕ, ∀ w ∈ domain ∩ {w : SpaceTime | w.2 < Tn n}, w + 0 ∈ slab (Tn n) := by
    intro n w hw
    rw [add_zero]
    exact ⟨mem_univ _, hw.1.2, le_of_lt hw.2⟩
  have hopen : ∀ n : ℕ, IsOpen {w : SpaceTime | w.2 < Tn n} := fun n =>
    isOpen_lt continuous_snd continuous_const
  have hzU : ∀ z ∈ domain, z ∈ domain ∩ {w : SpaceTime | w.2 < Tn (N z.2)} := by
    intro z hz
    exact ⟨hz, by have := hN z.2 hz.2; show z.2 < Tn (N z.2); linarith⟩
  have hres : ∀ z ∈ domain,
      Statement.residual ν h u π z = 0 ∧ Statement.divergence u z = 0 := by
    intro z hz
    set n := N z.2
    have := stepG_res_transfer ν (slab (Tn n)) domain {w : SpaceTime | w.2 < Tn n} 0
      (hopen n) (slab_unique _ (hTn n)) domain_unique u (sol n) h h π (press n)
      (hsol n).velocity_smooth (hsol n).pressure_smooth (hsubn n)
      (fun w hw => (hloc n w hw).1) (fun w hw => (hloc n w hw).2) (by simp) z (hzU z hz)
    rw [stepG_residual_eq, stepG_divergence_eq, this.1, this.2, add_zero,
      ← stepG_slabResidual_eq, ← stepG_slabDivergence_eq]
    exact ⟨(hsol n).momentum z (hNmem z hz), (hsol n).incompressible z (hNmem z hz)⟩
  refine ⟨u, π, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro z hz
    exact ⟨_, hopen (N z.2), (hzU z hz).2, stepG_smooth_piece _ _ _ _ u _
      (hsol (N z.2)).velocity_smooth (hsubn _) (fun w hw => (hloc _ w hw).1)⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro z hz
    exact ⟨_, hopen (N z.2), (hzU z hz).2, stepG_smooth_piece _ _ _ _ π _
      (hsol (N z.2)).pressure_smooth (hsubn _) (fun w hw => (hloc _ w hw).2)⟩
  · intro z hz j
    exact (hsol (N z.2)).velocity_periodic z (hNmem z hz) j
  · intro z hz j
    exact (hsol (N z.2)).pressure_periodic z (hNmem z hz) j
  · intro t ht
    exact (hsol (N t)).mean_velocity t ⟨ht, (hNmem (0, t) ⟨mem_univ _, ht⟩).2.2⟩
  · intro t ht
    exact (hsol (N t)).mean_pressure t ⟨ht, (hNmem (0, t) ⟨mem_univ _, ht⟩).2.2⟩
  · intro x
    exact (hsol (N 0)).initial_trace x
  · exact fun z hz => (hres z hz).1
  · exact fun z hz => (hres z hz).2
  · intro t ht
    exact hap _ (hTn (N t)) _ _ (hsol (N t)) t ⟨ht, (hNmem (0, t) ⟨mem_univ _, ht⟩).2.2⟩

end JustCheckin.A3
