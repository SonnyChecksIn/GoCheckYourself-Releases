                                              
                                                                  
                                                                    
                                        
                                                                            
                                                                            
                                                  
import JustCheckin.SlabDefinitions
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff BigOperators Topology
namespace JustCheckin.A3.UniformCoefficientsSupport
open JustCheckin Statement A2
attribute [local instance] Classical.propDecidable

theorem coords_symm_add_single (x : Coords) (j : Fin 3) :
    coordinates.symm (x + Pi.single j 1) = coordinates.symm x + EuclideanSpace.single j 1 := by
  rw [map_add]; congr 1

def dirD (Q : Coords → CSpace) (j : Fin 3) : Coords → CSpace :=
  fun x => fderiv ℝ Q x (Pi.single j 1)

def shiftE (Q : Coords → CSpace) : Coords → CSpace :=
  fun x => Q x - ∑ j : Fin 3, dirD (dirD Q j) j x

theorem dirD_smooth (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q) (j : Fin 3) :
    ContDiff ℝ ∞ (dirD Q j) :=
  (hQ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem dirD_periodic (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
    (hpQ : periodicVector Q) (j : Fin 3) : periodicVector (dirD Q j) := by
  intro x i
  have hq : (fun y : Coords => Q (y + Pi.single i 1)) = Q :=
    funext (fun y => hpQ y i)
  have ht := (hQ.differentiable (by norm_num) (x + Pi.single i 1)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (Pi.single i 1))
  change HasFDerivAt (fun y : Coords => Q (y + Pi.single i 1)) _ x at ht
  rw [hq] at ht
  have he := congrArg (fun L : Coords →L[ℝ] CSpace => L (Pi.single j 1)) ht.fderiv.symm
  simpa only [dirD, ContinuousLinearMap.comp_id] using he

theorem shiftE_smooth (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (shiftE Q) := by
  change ContDiff ℝ ∞ (fun x => Q x - ∑ j : Fin 3, dirD (dirD Q j) j x)
  exact hQ.sub (ContDiff.sum (fun j _ => dirD_smooth (dirD Q j) (dirD_smooth Q hQ j) j))

theorem shiftE_periodic (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
    (hpQ : periodicVector Q) : periodicVector (shiftE Q) := by
  intro x i
  change Q (x + Pi.single i 1) - ∑ j : Fin 3, dirD (dirD Q j) j (x + Pi.single i 1) =
    Q x - ∑ j : Fin 3, dirD (dirD Q j) j x
  rw [hpQ x i]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact dirD_periodic (dirD Q j) (dirD_smooth Q hQ j) (dirD_periodic Q hQ hpQ j) j x i

theorem shiftE_coefficient (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
    (hpQ : periodicVector Q) (k : Frequency) :
    coefficient (shiftE Q) k = (((lambda k^2 : ℝ) : ℂ)) • coefficient Q k := by
  let omega (k : Frequency) (j : Fin 3) : ℂ := (2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)
  have hiQ : IntegrableOn (fun x : Coords => character (-k) x • Q x) A2.cube :=
    ((character_properties (-k)).2.smul hQ.continuous).integrableOn_Icc
  have hiD (j : Fin 3) :
      IntegrableOn (fun x : Coords => character (-k) x • dirD (dirD Q j) j x) A2.cube :=
    ((character_properties (-k)).2.smul
      (dirD_smooth (dirD Q j) (dirD_smooth Q hQ j) j).continuous).integrableOn_Icc
  have hiS : IntegrableOn (fun x : Coords =>
      ∑ j : Fin 3, character (-k) x • dirD (dirD Q j) j x) A2.cube :=
    (continuous_finset_sum Finset.univ (fun j _ =>
      (character_properties (-k)).2.smul
        (dirD_smooth (dirD Q j) (dirD_smooth Q hQ j) j).continuous)).integrableOn_Icc
  have hc1 (j : Fin 3) : coefficient (dirD Q j) k = omega k j • coefficient Q k :=
    physical_coefficient_derivative Q hQ hpQ j k
  have hc2 (j : Fin 3) :
      coefficient (dirD (dirD Q j) j) k = omega k j • coefficient (dirD Q j) k :=
    physical_coefficient_derivative (dirD Q j) (dirD_smooth Q hQ j) (dirD_periodic Q hQ hpQ j) j k
  have heq : coefficient (shiftE Q) k =
      coefficient Q k - ∑ j : Fin 3, coefficient (dirD (dirD Q j) j) k := by
    unfold coefficient
    dsimp only [shiftE]
    simp_rw [smul_sub, Finset.smul_sum]
    rw [integral_sub hiQ hiS, integral_finset_sum Finset.univ (fun j _ => hiD j)]
  rw [heq]
  simp_rw [hc2, hc1, smul_smul]
  calc
    coefficient Q k - ∑ j : Fin 3, (omega k j * omega k j) • coefficient Q k =
        (1 - ∑ j : Fin 3, omega k j * omega k j) • coefficient Q k := by
      rw [sub_smul, one_smul, Finset.sum_smul]
    _ = (((lambda k^2 : ℝ) : ℂ)) • coefficient Q k := by
      congr 1
      have hl := Real.sq_sqrt (show 0 ≤ 1 + 4 * Real.pi^2 * kSq k by
        have := kSq_nonneg k; positivity)
      change lambda k^2 = 1 + 4 * Real.pi^2 * kSq k at hl
      rw [hl]
      simp [omega, kSq, Fin.sum_univ_succ]
      <;> push_cast
      <;> ring_nf
      <;> simp only [Complex.I_sq]
      <;> ring

theorem coefficient_norm_le (Q : Coords → CSpace) (k : Frequency) :
    ‖coefficient Q k‖ ≤ ∫ x in A2.cube, ‖Q x‖ := by
  calc ‖coefficient Q k‖ ≤ ∫ x in A2.cube, ‖character (-k) x • Q x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in A2.cube, ‖Q x‖ := by simp only [norm_smul, (character_properties (-k)).1, one_mul]

theorem one_le_lambda' (k : Frequency) : 1 ≤ lambda k := by
  unfold lambda
  calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by have := kSq_nonneg k; nlinarith [Real.pi_pos])

def complexifyCLM : Space →L[ℝ] CSpace :=
  ((EuclideanSpace.equiv (Fin 3) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (EuclideanSpace.proj j))

theorem fourier_bridge (v : Space → Space) (k : Frequency) :
    Statement.fourierCoefficient v k =
      A2.coefficient (fun x => Statement.complexify (v (coordinates.symm x))) k := by
                                                               
  unfold Statement.fourierCoefficient A2.coefficient Statement.cube A2.cube
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have he : -(2 * (Real.pi : ℂ) * Complex.I) *
      (∑ j : Fin 3, (k j : ℂ) * (x j : ℂ)) =
      (A2.phase (-k) x : ℂ) * Complex.I := by
    simp [A2.phase, Fin.sum_univ_succ]
    <;> push_cast
    <;> ring
  exact congrArg (fun c : ℂ => Complex.exp c • Statement.complexify (v (coordinates.symm x))) he

theorem cube_volume : volume (Statement.cube) = 1 := by
  unfold Statement.cube
  rw [Real.volume_Icc_pi]; simp

theorem fderivWithin_periodic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (hU : UniqueDiffOn ℝ S) (a : E)
    (hSa : ∀ w ∈ S, w + a ∈ S) (H : E → F) (hH : DifferentiableOn ℝ H S)
    (hp : ∀ w ∈ S, H (w + a) = H w) :
    ∀ z ∈ S, fderivWithin ℝ H S (z + a) = fderivWithin ℝ H S z := by
  intro z hz
  have h1 : HasFDerivWithinAt H (fderivWithin ℝ H S (z + a)) S (z + a) :=
    (hH (z + a) (hSa z hz)).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun w => H (w + a)) (fderivWithin ℝ H S (z + a)) S z := by
    have ht : HasFDerivWithinAt (fun w : E => w + a) (ContinuousLinearMap.id ℝ E) S z :=
      (hasFDerivAt_id z).add_const a |>.hasFDerivWithinAt
    have := h1.comp z ht (fun w hw => hSa w hw)
    simpa [Function.comp_def] using this
  have h3 : fderivWithin ℝ (fun w => H (w + a)) S z = fderivWithin ℝ H S z :=
    fderivWithin_congr (fun w hw => hp w hw) (hp z hz)
  rw [← h3, h2.fderivWithin (hU z hz)]

theorem slab_unique (T : ℝ) (hT : 0 < T) : UniqueDiffOn ℝ (slab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

theorem slabTimePartial_smooth (T : ℝ) (hT : 0 < T) (H : Velocity)
    (hH : ContDiffOn ℝ ∞ H (slab T)) : ContDiffOn ℝ ∞ (slabTimePartial T H) (slab T) := by
  have := (hH.fderivWithin (slab_unique T hT) (m := ∞) (by simp))
  exact this.clm_apply contDiffOn_const

theorem slabTimePartial_periodic (T : ℝ) (hT : 0 < T) (H : Velocity)
    (hH : ContDiffOn ℝ ∞ H (slab T)) (hp : PeriodicOn T H) :
    PeriodicOn T (slabTimePartial T H) := by
  intro z hz j
  have hSa : ∀ w ∈ slab T, w + (EuclideanSpace.single j 1, (0:ℝ)) ∈ slab T := by
    intro w hw; exact ⟨mem_univ _, by simpa using hw.2⟩
  have hpp : ∀ w ∈ slab T, H (w + (EuclideanSpace.single j 1, (0:ℝ))) = H w := by
    intro w hw
    have he : w + (EuclideanSpace.single j 1, (0:ℝ)) = (w.1 + EuclideanSpace.single j 1, w.2) := by
      ext <;> simp
    rw [he]; exact hp w hw j
  have := fderivWithin_periodic (slab T) (slab_unique T hT) _ hSa H
    (hH.differentiableOn (by simp)) hpp z hz
  unfold slabTimePartial slabDerivative
  have he : (z.1 + EuclideanSpace.single j 1, z.2) = z + (EuclideanSpace.single j 1, (0:ℝ)) := by
    ext <;> simp
  rw [he, this]

theorem iterate_slab (T : ℝ) (hT : 0 < T) (h : Velocity) (hs : ContDiffOn ℝ ∞ h (slab T))
    (hp : PeriodicOn T h) (n : ℕ) :
    ContDiffOn ℝ ∞ ((slabTimePartial T)^[n] h) (slab T) ∧
      PeriodicOn T ((slabTimePartial T)^[n] h) := by
  induction n with
  | zero => exact ⟨hs, hp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨slabTimePartial_smooth T hT _ ih.1, slabTimePartial_periodic T hT _ ih.1 ih.2⟩


                                                

def cellSlab (T : ℝ) : Set (Coords × ℝ) := univ ×ˢ Icc 0 T

theorem cellSlab_unique (T : ℝ) (hT : 0 < T) : UniqueDiffOn ℝ (cellSlab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

def JD (T : ℝ) (Φ : Coords × ℝ → CSpace) (j : Fin 3) : Coords × ℝ → CSpace :=
  fun p => fderivWithin ℝ Φ (cellSlab T) p (Pi.single j 1, 0)

def JE (T : ℝ) (Φ : Coords × ℝ → CSpace) : Coords × ℝ → CSpace :=
  fun p => Φ p - ∑ j : Fin 3, JD T (JD T Φ j) j p

def cellPeriodic (T : ℝ) (Φ : Coords × ℝ → CSpace) : Prop :=
  ∀ p ∈ cellSlab T, ∀ i : Fin 3, Φ (p + ((Pi.single i 1 : Coords), (0:ℝ))) = Φ p

theorem JD_smooth (T : ℝ) (hT : 0 < T) (Φ : Coords × ℝ → CSpace)
    (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T)) (j : Fin 3) : ContDiffOn ℝ ∞ (JD T Φ j) (cellSlab T) :=
  (hΦ.fderivWithin (cellSlab_unique T hT) (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem JE_smooth (T : ℝ) (hT : 0 < T) (Φ : Coords × ℝ → CSpace)
    (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T)) : ContDiffOn ℝ ∞ (JE T Φ) (cellSlab T) := by
  unfold JE
  exact hΦ.sub (ContDiffOn.sum (fun j _ => JD_smooth T hT _ (JD_smooth T hT Φ hΦ j) j))

theorem slice_fderiv (T : ℝ) (Φ : Coords × ℝ → CSpace) (hΦ : DifferentiableOn ℝ Φ (cellSlab T))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x v : Coords) :
    fderiv ℝ (fun y => Φ (y,t)) x v = fderivWithin ℝ Φ (cellSlab T) (x,t) (v,0) := by
  have h1 : HasFDerivWithinAt Φ (fderivWithin ℝ Φ (cellSlab T) (x,t)) (cellSlab T) (x,t) :=
    (hΦ (x,t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : Coords => (y,t)) (ContinuousLinearMap.inl ℝ Coords ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h3 := h1.comp x (h2.hasFDerivWithinAt (s := univ))
    (fun y _ => (⟨mem_univ _, ht⟩ : (y,t) ∈ cellSlab T))
  rw [hasFDerivWithinAt_univ] at h3
  have h4 : HasFDerivAt (fun y => Φ (y,t))
      (fderivWithin ℝ Φ (cellSlab T) (x, t) ∘SL ContinuousLinearMap.inl ℝ Coords ℝ) x := h3
  rw [h4.fderiv]
  rfl

theorem slice_smooth (T : ℝ) (Φ : Coords × ℝ → CSpace) (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T))
    (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (fun x => Φ (x,t)) :=
  hΦ.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun x => ⟨mem_univ _, ht⟩)

theorem slice_periodic (T : ℝ) (Φ : Coords × ℝ → CSpace) (hp : cellPeriodic T Φ)
    (t : ℝ) (ht : t ∈ Icc 0 T) : A2.periodicVector (fun x => Φ (x,t)) := by
  intro x i
  have := hp (x,t) ⟨mem_univ _, ht⟩ i
  simpa using this

theorem slice_shiftE (T : ℝ) (hT : 0 < T) (Φ : Coords × ℝ → CSpace)
    (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    shiftE (fun x => Φ (x,t)) = fun x => JE T Φ (x,t) := by
  have hd1 : ∀ (Ψ : Coords × ℝ → CSpace), ContDiffOn ℝ ∞ Ψ (cellSlab T) → ∀ j,
      dirD (fun x => Ψ (x,t)) j = fun x => JD T Ψ j (x,t) := by
    intro Ψ hΨ j; funext x
    exact slice_fderiv T Ψ (hΨ.differentiableOn (by simp)) t ht x _
  funext x
  unfold shiftE JE
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hd1 Φ hΦ j, hd1 _ (JD_smooth T hT Φ hΦ j) j]

theorem slice_iterate (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ N : ℕ, ∀ Φ : Coords × ℝ → CSpace, ContDiffOn ℝ ∞ Φ (cellSlab T) →
      shiftE^[N] (fun x => Φ (x,t)) = fun x => (JE T)^[N] Φ (x,t) := by
  intro N
  induction N with
  | zero => intro Φ _; rfl
  | succ N ih =>
    intro Φ hΦ
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, slice_shiftE T hT Φ hΦ t ht]
    exact ih (JE T Φ) (JE_smooth T hT Φ hΦ)

theorem iterate_JE_smooth (T : ℝ) (hT : 0 < T) :
    ∀ N : ℕ, ∀ Φ : Coords × ℝ → CSpace, ContDiffOn ℝ ∞ Φ (cellSlab T) →
      ContDiffOn ℝ ∞ ((JE T)^[N] Φ) (cellSlab T) := by
  intro N
  induction N with
  | zero => intro Φ h; exact h
  | succ N ih => intro Φ hΦ; rw [Function.iterate_succ_apply]; exact ih _ (JE_smooth T hT Φ hΦ)

theorem coefficient_iterate : ∀ N : ℕ, ∀ Q : Coords → CSpace, ContDiff ℝ ∞ Q →
    A2.periodicVector Q → ∀ k, A2.coefficient (shiftE^[N] Q) k =
      (((lambda k ^ (2*N) : ℝ) : ℂ)) • A2.coefficient Q k := by
  intro N
  induction N with
  | zero => intro Q _ _ k; simp
  | succ N ih =>
    intro Q hQ hpQ k
    rw [Function.iterate_succ_apply, ih _ (shiftE_smooth Q hQ) (shiftE_periodic Q hQ hpQ) k,
      shiftE_coefficient Q hQ hpQ k, smul_smul]
    congr 1; push_cast; ring

theorem smooth_force_core (T : ℝ) (hT : 0 < T) (h : Velocity) (hh : SlabForce T h) :
    ∀ n m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Summable (fun k => lambda k^m * ‖projectedCoefficient ((slabTimePartial T)^[n] h) t k‖) ∧
      (∑' k, lambda k^m * ‖projectedCoefficient ((slabTimePartial T)^[n] h) t k‖) ≤ C := by
  intro n m
  obtain ⟨hHs, hHp⟩ := iterate_slab T hT h hh.smooth hh.periodic n
  set H := (slabTimePartial T)^[n] h with hHdef
  set Φ : Coords × ℝ → CSpace := fun p => complexifyCLM (H (coordinates.symm p.1, p.2)) with hΦdef
  have hψ : ContDiff ℝ ∞ (fun p : Coords × ℝ => ((coordinates.symm p.1 : Space), p.2)) :=
    (coordinates.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hΦs : ContDiffOn ℝ ∞ Φ (cellSlab T) :=
    complexifyCLM.contDiff.comp_contDiffOn
      (hHs.comp hψ.contDiffOn (fun p hp => ⟨mem_univ _, hp.2⟩))
  have hΦp : cellPeriodic T Φ := by
    intro p hp i
    simp only [hΦdef, Prod.fst_add, Prod.snd_add, add_zero]
    rw [coords_symm_add_single, hHp (coordinates.symm p.1, p.2) ⟨mem_univ _, hp.2⟩ i]
  set N := m + 3
  set Ψ := (JE T)^[N] Φ
  have hΨ : ContDiffOn ℝ ∞ Ψ (cellSlab T) := iterate_JE_smooth T hT N Φ hΦs
  have hK : IsCompact ((A2.cube : Set Coords) ×ˢ Icc (0:ℝ) T) := by
    unfold A2.cube; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn
    (hΨ.continuousOn.mono (fun p hp => ⟨mem_univ _, hp.2⟩))
  set B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B * (13/12 : ℝ)^3, by positivity, ?_⟩
  intro t ht
  set Q : Coords → CSpace := fun x => Φ (x,t) with hQdef
  have hQs : ContDiff ℝ ∞ Q := slice_smooth T Φ hΦs t ht
  have hQp : A2.periodicVector Q := slice_periodic T Φ hΦp t ht
  have hbr : ∀ k, Statement.fourierCoefficient (fun x => H (x,t)) k = A2.coefficient Q k := by
    intro k; rw [fourier_bridge]; rfl
  have hdec : ∀ k, lambda k ^ (2*N) * ‖A2.coefficient Q k‖ ≤ B := by
    intro k
    have hc := coefficient_iterate N Q hQs hQp k
    have hn : lambda k ^ (2*N) * ‖A2.coefficient Q k‖ = ‖A2.coefficient (shiftE^[N] Q) k‖ := by
      rw [hc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (lambda_pos k).le _)]
    rw [hn]
    refine (coefficient_norm_le _ k).trans ?_
    rw [slice_iterate T hT t ht N Φ hΦs]
    have hcont : Continuous fun x => ‖Ψ (x,t)‖ :=
      ((slice_smooth T Ψ hΨ t ht).continuous).norm
    calc (∫ x in A2.cube, ‖Ψ (x,t)‖) ≤ ∫ x in A2.cube, B := by
          apply setIntegral_mono_on (by unfold A2.cube; exact hcont.integrableOn_Icc)
            (by unfold A2.cube; exact continuous_const.integrableOn_Icc)
            (by unfold A2.cube; exact measurableSet_Icc)
          intro x hx
          exact (hB0 (x,t) ⟨hx, ht⟩).trans (le_max_left _ _)
      _ = B := by
          rw [setIntegral_const]
          have : volume (A2.cube) = 1 := cube_volume
          simp [Measure.real, this]
  have hterm : ∀ k, lambda k^m * ‖projectedCoefficient H t k‖ ≤ B * WeightKernel.B k := by
    intro k
    have hl := one_le_lambda' k
    have hl6 : 0 < lambda k ^ 6 := pow_pos (lambda_pos k) 6
    have hP : ‖projectedCoefficient H t k‖ ≤ ‖A2.coefficient Q k‖ := by
      unfold projectedCoefficient
      rw [hbr]
      exact lerayLinear_norm_le k _
    have hlm : 1 ≤ lambda k ^ m := one_le_pow₀ hl
    have h1 : lambda k ^ m * ‖A2.coefficient Q k‖ ≤ B * (1 / lambda k ^ 6) := by
      rw [mul_one_div, le_div_iff₀ hl6]
      calc lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6
          ≤ lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6 * lambda k ^ m := by
            have : 0 ≤ lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6 := by positivity
            nlinarith
        _ = lambda k ^ (2 * N) * ‖A2.coefficient Q k‖ := by ring
        _ ≤ B := hdec k
    calc lambda k^m * ‖projectedCoefficient H t k‖ ≤ lambda k^m * ‖A2.coefficient Q k‖ :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ B * (1 / lambda k ^ 6) := h1
      _ ≤ B * WeightKernel.B k := mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) hB
  have hsB := WeightKernel.B_hasSum.mul_left B
  have hsum : Summable (fun k => lambda k^m * ‖projectedCoefficient H t k‖) :=
    hsB.summable.of_nonneg_of_le (fun k => by have := (lambda_pos k).le; positivity) hterm
  refine ⟨hsum, ?_⟩
  calc (∑' k, lambda k^m * ‖projectedCoefficient H t k‖) ≤ ∑' k, B * WeightKernel.B k :=
        hsum.tsum_le_tsum hterm hsB.summable
    _ = B * (13/12 : ℝ)^3 := hsB.tsum_eq

theorem h3_eq_lambda_smul (u : H3Vec) (k : Frequency) :
    u k = (((lambda k ^ 3 : ℝ) : ℂ)) • physicalCoefficient u k := by
  unfold physicalCoefficient
  have hn : (((lambda k^3 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 3 (ne_of_gt (lambda_pos k)))
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem coefficient_component (Q : Coords → CSpace) (hQ : Continuous Q) (k : Frequency)
    (j : Fin 3) : coefficient Q k j = ∫ x in A2.cube, character (-k) x * Q x j := by
  unfold coefficient
  have hi : IntegrableOn (fun x : Coords => character (-k) x • Q x) A2.cube :=
    ((character_properties (-k)).2.smul hQ).integrableOn_Icc
  have := (EuclideanSpace.proj j : CSpace →L[ℂ] ℂ).integral_comp_comm hi
  simpa using this.symm

theorem star_character (k : Frequency) (x : Coords) :
    star (character (-k) x) = character k x := by
  unfold character phase
  rw [show star (Complex.exp (((2 * Real.pi * ∑ j, ((-k) j : ℝ) * x j : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (star (((2 * Real.pi * ∑ j, ((-k) j : ℝ) * x j : ℝ) : ℂ) * Complex.I)) from
      (Complex.exp_conj _).symm]
  congr 1
  simp [Complex.conj_ofReal, Fin.sum_univ_succ]
  ring

def rawCoefficient (h : Velocity) (t : ℝ) (k : Frequency) : CSpace :=
  Statement.fourierCoefficient (fun x => h (x,t)) k

theorem raw_smooth_force_core (T : ℝ) (hT : 0 < T) (h : Velocity) (hsmooth : ContDiffOn ℝ ∞ h (slab T)) (hperiodic : PeriodicOn T h) :
    ∀ n m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Summable (fun k => lambda k^m * ‖rawCoefficient ((slabTimePartial T)^[n] h) t k‖) ∧
      (∑' k, lambda k^m * ‖rawCoefficient ((slabTimePartial T)^[n] h) t k‖) ≤ C := by
  intro n m
  obtain ⟨hHs, hHp⟩ := iterate_slab T hT h hsmooth hperiodic n
  set H := (slabTimePartial T)^[n] h with hHdef
  set Φ : Coords × ℝ → CSpace := fun p => complexifyCLM (H (coordinates.symm p.1, p.2)) with hΦdef
  have hψ : ContDiff ℝ ∞ (fun p : Coords × ℝ => ((coordinates.symm p.1 : Space), p.2)) :=
    (coordinates.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hΦs : ContDiffOn ℝ ∞ Φ (cellSlab T) :=
    complexifyCLM.contDiff.comp_contDiffOn
      (hHs.comp hψ.contDiffOn (fun p hp => ⟨mem_univ _, hp.2⟩))
  have hΦp : cellPeriodic T Φ := by
    intro p hp i
    simp only [hΦdef, Prod.fst_add, Prod.snd_add, add_zero]
    rw [coords_symm_add_single, hHp (coordinates.symm p.1, p.2) ⟨mem_univ _, hp.2⟩ i]
  set N := m + 3
  set Ψ := (JE T)^[N] Φ
  have hΨ : ContDiffOn ℝ ∞ Ψ (cellSlab T) := iterate_JE_smooth T hT N Φ hΦs
  have hK : IsCompact ((A2.cube : Set Coords) ×ˢ Icc (0:ℝ) T) := by
    unfold A2.cube; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn
    (hΨ.continuousOn.mono (fun p hp => ⟨mem_univ _, hp.2⟩))
  set B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B * (13/12 : ℝ)^3, by positivity, ?_⟩
  intro t ht
  set Q : Coords → CSpace := fun x => Φ (x,t) with hQdef
  have hQs : ContDiff ℝ ∞ Q := slice_smooth T Φ hΦs t ht
  have hQp : A2.periodicVector Q := slice_periodic T Φ hΦp t ht
  have hbr : ∀ k, Statement.fourierCoefficient (fun x => H (x,t)) k = A2.coefficient Q k := by
    intro k; rw [fourier_bridge]; rfl
  have hdec : ∀ k, lambda k ^ (2*N) * ‖A2.coefficient Q k‖ ≤ B := by
    intro k
    have hc := coefficient_iterate N Q hQs hQp k
    have hn : lambda k ^ (2*N) * ‖A2.coefficient Q k‖ = ‖A2.coefficient (shiftE^[N] Q) k‖ := by
      rw [hc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (lambda_pos k).le _)]
    rw [hn]
    refine (coefficient_norm_le _ k).trans ?_
    rw [slice_iterate T hT t ht N Φ hΦs]
    have hcont : Continuous fun x => ‖Ψ (x,t)‖ :=
      ((slice_smooth T Ψ hΨ t ht).continuous).norm
    calc (∫ x in A2.cube, ‖Ψ (x,t)‖) ≤ ∫ x in A2.cube, B := by
          apply setIntegral_mono_on (by unfold A2.cube; exact hcont.integrableOn_Icc)
            (by unfold A2.cube; exact continuous_const.integrableOn_Icc)
            (by unfold A2.cube; exact measurableSet_Icc)
          intro x hx
          exact (hB0 (x,t) ⟨hx, ht⟩).trans (le_max_left _ _)
      _ = B := by
          rw [setIntegral_const]
          have : volume (A2.cube) = 1 := cube_volume
          simp [Measure.real, this]
  have hterm : ∀ k, lambda k^m * ‖rawCoefficient H t k‖ ≤ B * WeightKernel.B k := by
    intro k
    have hl := one_le_lambda' k
    have hl6 : 0 < lambda k ^ 6 := pow_pos (lambda_pos k) 6
    have hP : ‖rawCoefficient H t k‖ ≤ ‖A2.coefficient Q k‖ := by
      unfold rawCoefficient
      rw [hbr]
    have hlm : 1 ≤ lambda k ^ m := one_le_pow₀ hl
    have h1 : lambda k ^ m * ‖A2.coefficient Q k‖ ≤ B * (1 / lambda k ^ 6) := by
      rw [mul_one_div, le_div_iff₀ hl6]
      calc lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6
          ≤ lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6 * lambda k ^ m := by
            have : 0 ≤ lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6 := by positivity
            nlinarith
        _ = lambda k ^ (2 * N) * ‖A2.coefficient Q k‖ := by ring
        _ ≤ B := hdec k
    calc lambda k^m * ‖rawCoefficient H t k‖ ≤ lambda k^m * ‖A2.coefficient Q k‖ :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ B * (1 / lambda k ^ 6) := h1
      _ ≤ B * WeightKernel.B k := mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) hB
  have hsB := WeightKernel.B_hasSum.mul_left B
  have hsum : Summable (fun k => lambda k^m * ‖rawCoefficient H t k‖) :=
    hsB.summable.of_nonneg_of_le (fun k => by have := (lambda_pos k).le; positivity) hterm
  refine ⟨hsum, ?_⟩
  calc (∑' k, lambda k^m * ‖rawCoefficient H t k‖) ≤ ∑' k, B * WeightKernel.B k :=
        hsum.tsum_le_tsum hterm hsB.summable
    _ = B * (13/12 : ℝ)^3 := hsB.tsum_eq

end JustCheckin.A3.UniformCoefficientsSupport
