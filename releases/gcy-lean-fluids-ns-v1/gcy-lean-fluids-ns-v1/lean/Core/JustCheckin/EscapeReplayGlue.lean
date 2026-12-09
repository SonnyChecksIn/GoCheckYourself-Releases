                                             
                                                   
                                                                                     
import JustCheckin.EscapeReplaySmooth
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace JustCheckin.A3
open JustCheckin

theorem timeShift_globalForce (t0 : ℝ) (ht0 : 0 ≤ t0) (h : Velocity) (hh : GlobalForce h) :
    GlobalForce (timeShift t0 h) := by
  have hmap : ContDiff ℝ ∞ (fun z : SpaceTime => ((z.1, t0 + z.2) : SpaceTime)) :=
    contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  have hmaps : ∀ z ∈ domain, ((z.1, t0 + z.2) : SpaceTime) ∈ domain := fun z hz =>
    ⟨mem_univ _, by have := hz.2; simp only [mem_Ici] at this ⊢; linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (show ContDiffOn ℝ ∞ h domain from hh.smooth).comp hmap.contDiffOn hmaps
  · intro z hz j
    exact hh.periodic (z.1, t0 + z.2) (hmaps z hz) j
  · intro t ht
    exact hh.mean_zero (t0 + t) (by simp only [times, mem_Ici] at ht ⊢; linarith)

theorem slice_smoothDatum (ν T : ℝ) (h : Velocity) (v0 : Space → Space) (u : Velocity) (π : Pressure)
    (hu : LocalClassical ν T h v0 u π) (t0 : ℝ) (ht0 : t0 ∈ Icc (0:ℝ) T) :
    SmoothDatum (fun x => u (x,t0)) := by
  refine ⟨slab_slice_smooth T u hu.velocity_smooth t0 ht0,
    fun x j => hu.velocity_periodic (x,t0) ⟨mem_univ _, ht0⟩ j, hu.mean_velocity t0 ht0, ?_⟩
  intro x
  have h := hu.incompressible (x,t0) ⟨mem_univ _, ht0⟩
  unfold slabDivergence at h
  rw [← h]
  apply Finset.sum_congr rfl; intro j _
  rw [slabPartial_slice T j u hu.velocity_smooth t0 ht0 x]

                                                                          
theorem restart_of_existence
    (hC02 : ∀ (ν M K : ℝ), 0 < ν → 0 ≤ M → 0 ≤ K → ∀ (v0 : Space → Space), SmoothDatum v0 →
      Statement.sobolevNorm 3 v0 ≤ M → ∀ (h : Velocity), GlobalForce h →
      (∀ t ∈ times, hnorm 3 h t ≤ K) →
      ∃ u : Velocity, ∃ π : Pressure,
        LocalClassical ν (A1.restartTau ν M K) h v0 u π ∧
        ∀ t ∈ Icc (0 : ℝ) (A1.restartTau ν M K), hnorm 3 u t ≤ 2 * (M+1))
    (ν T M K : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (h : Velocity) (hh : GlobalForce h)
    (hb : ∀ t ∈ times, hnorm 3 h t ≤ K) (u : Velocity) (π : Pressure)
    (hu : LocalClassical ν T h (fun _ => 0) u π)
    (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) T) (hsize : hnorm 3 u t0 ≤ M) :
    ∃ v : Velocity, ∃ q : Pressure,
      LocalClassical ν (A1.restartTau ν M K) (timeShift t0 h) (fun x => u (x,t0)) v q := by
  obtain ⟨v, q, hv, _⟩ := hC02 ν M K hν hM hK (fun x => u (x,t0))
    (slice_smoothDatum ν T h _ u π hu t0 ht0) hsize (timeShift t0 h)
    (timeShift_globalForce t0 ht0.1 h hh)
    (fun t ht => hb (t0 + t) (by simp only [times, mem_Ici] at ht ⊢; linarith [ht0.1]))
  exact ⟨v, q, hv⟩


theorem h3_norm_eq (u : H3Vec) :
    ‖u‖ = Real.sqrt (∑' k, lambda k ^ (2*3) * ‖physicalCoefficient u k‖^2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have e : ∀ k, ‖u k‖^2 = lambda k ^ (2*3) * ‖physicalCoefficient u k‖^2 := by
    intro k
    have hl : (0:ℝ) < lambda k ^ 3 := pow_pos (lambda_pos k) 3
    unfold physicalCoefficient
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl, mul_pow, ← mul_assoc,
      show 2*3 = 3*2 from rfl, pow_mul, ← mul_pow, mul_inv_cancel₀ hl.ne', one_pow, one_mul]
  simp only [e] at h
  rw [h.tsum_eq, Real.sqrt_sq (norm_nonneg _)]

theorem physicalPath_periodic {T : ℝ} (w : A1.Path T) : ∀ z : SpaceTime, ∀ j : Fin 3,
    physicalPath w (z.1 + EuclideanSpace.single j 1, z.2) = physicalPath w z := by
  intro z j
  unfold physicalPath A2.realField
  have : coordinates (z.1 + EuclideanSpace.single j 1) = coordinates z.1 + Pi.single j 1 := by
    rw [map_add]; congr 1
  simp only [this, A2.reconstruction_periodic]

theorem physicalPath_slice_coef {T : ℝ} (w : A1.Path T) (hw : A1.GoodPath w) (t : ℝ) (k : Frequency) :
    Statement.fourierCoefficient (fun x => physicalPath w (x,t)) k =
      physicalCoefficient (A1.evalPath w t) k := by
  have hs : ∀ k j, (A1.evalPath w t) (-k) j = star ((A1.evalPath w t) k j) := by
    intro k j
    unfold A1.evalPath
    split_ifs with h
    · exact (hw ⟨t, h⟩).2.1 k j
    · simp
  rw [← fourier_realify_reconstruct _ hs k]
  rfl

                                                                                        
theorem existence_of_equation_side
    (hE02 : ∀ (T : ℝ), 0 < T → ∀ (h : Velocity), SlabForce T h → ∀ (K : ℝ), 0 ≤ K →
      (∀ t ∈ Icc (0 : ℝ) T, hnorm 3 h t ≤ K) →
      ∃ H : A1.Path T, A1.GoodPath H ∧ forceMatch h H ∧ ‖H‖ ≤ K)
    (hP02 : ∀ (T : ℝ), 0 < T → ∀ (b : Velocity), ContDiffOn ℝ ∞ b (slab T) → PeriodicOn T b →
      PressurePotential T b (periodicPressure b) ∧
        (∀ t ∈ Icc (0 : ℝ) T, Summable (fun k =>
          ‖poissonMode k (Statement.fourierCoefficient (fun x => b (x,t)) k)‖)) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ k,
          A2.scalarCoefficient (fun x => periodicPressure b (coordinates.symm x,t)) k =
            poissonMode k (Statement.fourierCoefficient (fun x => b (x,t)) k)))
    (hE06 : ∀ (ν T : ℝ), 0 < ν → 0 < T →
      ∀ (v0 : Space → Space), SmoothDatum v0 → ∀ (u0 : H3Vec), dataMatch v0 u0 →
      ∀ (h : Velocity), SlabForce T h → ∀ (H w : A1.Path T),
      A1.GoodPath H → A1.GoodPath w → forceMatch h H →
      Mild ν u0 H w → ContDiffOn ℝ ∞ (physicalPath w) (slab T) →
      ∀ (π : Pressure), PressurePotential T
        (fun z => h z - slabAdvection T (physicalPath w) (physicalPath w) z) π →
      LocalClassical ν T h v0 (physicalPath w) π)
    (ν M K : ℝ) (hν : 0 < ν) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (v0 : Space → Space) (hv0 : SmoothDatum v0) (hv : Statement.sobolevNorm 3 v0 ≤ M)
    (h : Velocity) (hh : GlobalForce h) (hb : ∀ t ∈ times, hnorm 3 h t ≤ K) :
    ∃ u : Velocity, ∃ π : Pressure,
      LocalClassical ν (A1.restartTau ν M K) h v0 u π ∧
      ∀ t ∈ Icc (0 : ℝ) (A1.restartTau ν M K), hnorm 3 u t ≤ 2 * (M+1) := by
  set τ := A1.restartTau ν M K with hτdef
  have hτ : 0 < τ := A1.restartTau_pos ν M K hν hM hK
  obtain ⟨u0, hg, _, hc⟩ := smooth_initial_core v0 hv0
  have hu0 : ‖u0‖ ≤ M := by
    rw [h3_norm_eq]
    refine le_trans (le_of_eq ?_) hv
    unfold Statement.sobolevNorm Statement.sobolevSquare
    congr 1; exact tsum_congr fun k => by rw [hc k]
  have hsub : slab τ ⊆ domain := fun p hp => ⟨mem_univ _, hp.2.1⟩
  have hsf : SlabForce τ h := ⟨(show ContDiffOn ℝ ∞ h domain from hh.smooth).mono hsub,
    fun p hp j => hh.periodic p (hsub hp) j, fun t ht => hh.mean_zero t ht.1⟩
  obtain ⟨H, hH, hfm, hHK⟩ := hE02 τ hτ h hsf K hK (fun t ht => hb t ht.1)
  obtain ⟨w, hw, hwM, hmild, _, _⟩ := A1.local_mild_solution ν M K hν hM hK u0 hg hu0 H hH hHK
  have hm : Mild ν u0 H w := hmild
  have hs := s03_core ν τ hν hτ v0 hv0 u0 hc h hsf H w hH hw hfm hm
  set U := physicalPath w with hUdef
  have hadv : ContDiffOn ℝ ∞ (slabAdvection τ U U) (slab τ) := by
    unfold slabAdvection slabDerivative
    exact (hs.fderivWithin (slab_unique τ hτ) (m := ∞) (by simp)).clm_apply (hs.prodMk contDiffOn_const)
  have hUp : ∀ p ∈ slab τ, ∀ j : Fin 3, U (p.1 + EuclideanSpace.single j 1, p.2) = U p :=
    fun p _ j => physicalPath_periodic w p j
  have hadvp : PeriodicOn τ (slabAdvection τ U U) := by
    intro p hp j
    have hshift : ∀ q : SpaceTime, q + (EuclideanSpace.single j 1, (0:ℝ)) =
        (q.1 + EuclideanSpace.single j 1, q.2) := by intro q; ext <;> simp
    have hfd := fderivWithin_periodic (slab τ) (slab_unique τ hτ) (EuclideanSpace.single j 1, (0:ℝ))
      (fun q hq => by rw [hshift]; exact ⟨mem_univ _, hq.2⟩) U (hs.differentiableOn (by simp))
      (fun q hq => by rw [hshift]; exact hUp q hq j) p hp
    rw [hshift] at hfd
    unfold slabAdvection slabDerivative
    rw [hfd, hUp p hp j]
  set b : Velocity := fun z => h z - slabAdvection τ U U z with hbdef
  have hbs : ContDiffOn ℝ ∞ b (slab τ) := hsf.smooth.sub hadv
  have hbp : PeriodicOn τ b := by
    intro p hp j
    simp only [hbdef]
    rw [hsf.periodic p hp j, hadvp p hp j]
  obtain ⟨hπ, _, _⟩ := hP02 τ hτ b hbs hbp
  have hLC := hE06 ν τ hν hτ v0 hv0 u0 hc h hsf H w hH hw hfm hm hs (periodicPressure b) hπ
  refine ⟨U, periodicPressure b, hLC, fun t ht => ?_⟩
  show Statement.sobolevNorm 3 (fun x => physicalPath w (x,t)) ≤ _
  unfold Statement.sobolevNorm Statement.sobolevSquare
  simp only [physicalPath_slice_coef w hw t]
  rw [← h3_norm_eq]
  exact (stepF_evalPath_norm w t).trans hwM


theorem movedForce_globalForce (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    GlobalForce (movedForce f (chosenDrift ν f)) := by
  obtain ⟨hAG, hBG, hid, _⟩ := drift_response_core ν hν f hf
  obtain ⟨_, _, _, hcG, _⟩ := clay_force_core f hf
  refine ⟨?_, ?_, ?_⟩
  · exact ((timePartial_smooth _ hAG.smooth).add hBG.smooth).congr (fun p hp => hid p hp)
  · intro p hp j
    unfold movedForce
    have e : p.1 + EuclideanSpace.single j 1 + chosenDrift ν f p.2 =
        (p.1 + chosenDrift ν f p.2) + EuclideanSpace.single j 1 := by abel
    simp only
    rw [e]
    exact hcG.periodic (p.1 + chosenDrift ν f p.2, p.2) ⟨mem_univ _, hp.2⟩ j
  · intro t ht
    unfold spatialMean movedForce
    simp only
    rw [cubeIntegral_translate (fun x => Statement.centeredForce f (x,t))
      (fun x j => hcG.periodic (x,t) ⟨mem_univ _, ht⟩ j)]
    exact hcG.mean_zero t ht

theorem movedForce_hnorm_le (ν : ℝ) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    ∀ t ∈ times, hnorm 3 (movedForce f (chosenDrift ν f)) t ≤ Statement.forceSize f := by
  obtain ⟨_, _, _, hcG, hg7⟩ := clay_force_core f hf
  intro t ht
  have hs := stepE_slice_smooth _ hcG.smooth t ht
  have hp : ∀ x j, Statement.centeredForce f (x + EuclideanSpace.single j 1, t) =
      Statement.centeredForce f (x,t) := fun x j => hcG.periodic (x,t) ⟨mem_univ _, ht⟩ j
  show Statement.sobolevNorm 3 (fun x => Statement.centeredForce f (x + chosenDrift ν f t, t)) ≤ _
  rw [(translation_isometry_core (fun x => Statement.centeredForce f (x,t)) hp _ 3).1]
  exact (sobolevNorm_mono _ 3 7 (by norm_num) (smooth_sobolev_summable _ hs hp 7)).trans (hg7 t ht)

end JustCheckin.A3
