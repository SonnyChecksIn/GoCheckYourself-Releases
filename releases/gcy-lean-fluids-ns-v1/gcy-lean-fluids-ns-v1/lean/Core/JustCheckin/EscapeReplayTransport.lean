                                             
                                                   
                                                                                    
import JustCheckin.EscapeReplayQuant
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff BigOperators
namespace JustCheckin.A3
open JustCheckin

                                                                        

def stepD_box (N : ℕ) : Finset Frequency :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N:ℤ)) (N:ℤ))

theorem stepD_mem_box (N : ℕ) (k : Frequency) : k ∈ stepD_box N ↔ ∀ i, |k i| ≤ (N:ℤ) := by
  unfold stepD_box
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le]

theorem stepD_card_box (N : ℕ) : (stepD_box N).card = (2*N+1)^3 := by
  unfold stepD_box
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem stepD_box_mono (N : ℕ) : stepD_box N ⊆ stepD_box (N+1) := by
  intro k hk
  rw [stepD_mem_box] at hk ⊢
  intro i; have := hk i; push_cast; omega

def stepD_w4 (k : Frequency) : ℝ := if k = 0 then 0 else 1 / lambda k ^ 4

theorem stepD_w4_nonneg (k : Frequency) : 0 ≤ stepD_w4 k := by
  unfold stepD_w4; split_ifs
  · exact le_rfl
  · have := lambda_pos k; positivity

theorem stepD_lambda_sq (k : Frequency) : lambda k ^ 2 = 1 + 4 * Real.pi^2 * kSq k :=
  Real.sq_sqrt (by have := kSq_nonneg k; positivity)

theorem stepD_shell_bound (N : ℕ) (k : Frequency)
    (hk : k ∈ stepD_box (N+1) \ stepD_box N) :
    stepD_w4 k ≤ 1 / (256 * ((N:ℝ)+1)^4) := by
  rw [Finset.mem_sdiff, stepD_mem_box, stepD_mem_box] at hk
  obtain ⟨_, hk2⟩ := hk
  push_neg at hk2
  obtain ⟨i, hi⟩ := hk2
  have hk0 : k ≠ 0 := by
    intro h; subst h; simp at hi; omega
  have hi' : ((N:ℝ)+1) ≤ |((k i : ℤ) : ℝ)| := by
    have : (N:ℤ) + 1 ≤ |k i| := by omega
    exact_mod_cast this
  have hsq : ((N:ℝ)+1)^2 ≤ ((k i : ℤ) : ℝ)^2 := by
    have h0 : (0:ℝ) ≤ (N:ℝ)+1 := by positivity
    calc ((N:ℝ)+1)^2 ≤ |((k i : ℤ) : ℝ)|^2 := pow_le_pow_left₀ h0 hi' 2
      _ = _ := sq_abs _
  have hkS : ((k i : ℤ) : ℝ)^2 ≤ kSq k := by
    unfold kSq
    exact Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hpi : (16:ℝ) ≤ 4 * Real.pi^2 := by nlinarith [Real.two_le_pi]
  have hl2 : 16 * ((N:ℝ)+1)^2 ≤ lambda k ^ 2 := by
    rw [stepD_lambda_sq]
    have := kSq_nonneg k
    nlinarith
  have hl4 : 256 * ((N:ℝ)+1)^4 ≤ lambda k ^ 4 := by
    have h0 : 0 ≤ 16 * ((N:ℝ)+1)^2 := by positivity
    have := pow_le_pow_left₀ h0 hl2 2
    calc 256 * ((N:ℝ)+1)^4 = (16 * ((N:ℝ)+1)^2)^2 := by ring
      _ ≤ (lambda k ^ 2)^2 := this
      _ = lambda k ^ 4 := by ring
  unfold stepD_w4
  rw [if_neg hk0]
  exact one_div_le_one_div_of_le (by positivity) hl4

theorem stepD_box_sum (N : ℕ) :
    ∑ k ∈ stepD_box N, stepD_w4 k ≤ 2 * (26/256) * ((N:ℝ) / ((N:ℝ)+1)) := by
  induction N with
  | zero =>
    have : ∑ k ∈ stepD_box 0, stepD_w4 k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [stepD_mem_box] at hk
      have : k = 0 := by
        funext i; have := hk i; simp only [Nat.cast_zero, abs_nonpos_iff] at this; simpa using this
      subst this; simp [stepD_w4]
    rw [this]; simp
  | succ N ih =>
    rw [← Finset.sum_sdiff (stepD_box_mono N)]
    have hcard : ((stepD_box (N+1) \ stepD_box N).card : ℝ) ≤ 26 * ((N:ℝ)+1)^2 := by
      rw [Finset.card_sdiff_of_subset (stepD_box_mono N), stepD_card_box, stepD_card_box]
      have h1 : (2*N+1)^3 ≤ (2*(N+1)+1)^3 := Nat.pow_le_pow_left (by omega) 3
      rw [Nat.cast_sub h1]
      push_cast
      have he : (2*((N:ℝ)+1)+1)^3 - (2*(N:ℝ)+1)^3 = 24*(N:ℝ)^2+48*(N:ℝ)+26 := by ring
      rw [he]; nlinarith [sq_nonneg (N:ℝ), (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have hshell : ∑ k ∈ stepD_box (N+1) \ stepD_box N, stepD_w4 k ≤
        26 / (256 * ((N:ℝ)+1)^2) := by
      calc ∑ k ∈ stepD_box (N+1) \ stepD_box N, stepD_w4 k
          ≤ ∑ k ∈ stepD_box (N+1) \ stepD_box N, 1 / (256 * ((N:ℝ)+1)^4) :=
            Finset.sum_le_sum (fun k hk => stepD_shell_bound N k hk)
        _ = ((stepD_box (N+1) \ stepD_box N).card : ℝ) * (1 / (256 * ((N:ℝ)+1)^4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 26 * ((N:ℝ)+1)^2 * (1 / (256 * ((N:ℝ)+1)^4)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 26 / (256 * ((N:ℝ)+1)^2) := by
            field_simp
    have hfin : 2 * (26/256) * ((N:ℝ) / ((N:ℝ)+1)) + 26 / (256 * ((N:ℝ)+1)^2) ≤
        2 * (26/256) * (((N+1:ℕ):ℝ) / (((N+1:ℕ):ℝ)+1)) := by
      push_cast
      have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
      have key : (N:ℝ) / ((N:ℝ)+1) + 1 / (2 * ((N:ℝ)+1)^2) ≤ ((N:ℝ)+1) / ((N:ℝ)+1+1) := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((N:ℝ)), mul_nonneg hN (sq_nonneg (N:ℝ)), mul_nonneg hN hN,
          pow_nonneg hN 3, pow_nonneg hN 4, pow_nonneg hN 5]
      have he : 26 / (256 * ((N:ℝ)+1)^2) = 2 * (26/256) * (1 / (2 * ((N:ℝ)+1)^2)) := by
        field_simp
      rw [he]; nlinarith
    linarith

theorem stepD_finset_sum_le (s : Finset Frequency) : ∑ k ∈ s, stepD_w4 k ≤ 1 := by
  set N : ℕ := s.sup (fun k => (k 0).natAbs + (k 1).natAbs + (k 2).natAbs) with hN
  have hsub : s ⊆ stepD_box N := by
    intro k hk
    rw [stepD_mem_box]
    have hle : (k 0).natAbs + (k 1).natAbs + (k 2).natAbs ≤ N :=
      Finset.le_sup (f := fun k : Frequency => (k 0).natAbs + (k 1).natAbs + (k 2).natAbs) hk
    intro i
    fin_cases i <;> simp <;> rw [Int.abs_eq_natAbs] <;> omega
  calc ∑ k ∈ s, stepD_w4 k ≤ ∑ k ∈ stepD_box N, stepD_w4 k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => stepD_w4_nonneg k)
    _ ≤ 2 * (26/256) * ((N:ℝ) / ((N:ℝ)+1)) := stepD_box_sum N
    _ ≤ 1 := by
        have h1 : (N:ℝ) / ((N:ℝ)+1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith [div_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (by positivity : (0:ℝ) ≤ (N:ℝ)+1)]

theorem stepD_w4_summable : Summable stepD_w4 :=
  summable_of_sum_le (fun k => stepD_w4_nonneg k) stepD_finset_sum_le

theorem stepD_w4_tsum_le : ∑' k, stepD_w4 k ≤ 1 :=
  tsum_le_of_sum_le' zero_le_one stepD_finset_sum_le


                                                            

theorem stepD_R2_sq (Z : ShiftedProduct.R2) :
    HasSum (fun k => (Z k)^2) (‖Z‖^2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) Z
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

def stepD_mkR2 (g : Frequency → ℝ) (hg : Summable fun p => g p ^ 2) : ShiftedProduct.R2 :=
  ⟨g, by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hg⟩

theorem stepD_mkR2_norm (g : Frequency → ℝ) (hg : Summable fun p => g p ^ 2) :
    ‖stepD_mkR2 g hg‖ = Real.sqrt (∑' p, g p ^ 2) := by
  have h := (stepD_R2_sq (stepD_mkR2 g hg)).tsum_eq
  change ∑' k, g k ^ 2 = _ at h
  rw [h, Real.sqrt_sq (norm_nonneg _)]

theorem stepD_l2_dom (x : Frequency → ℝ) (Z : ShiftedProduct.R2) (hx : ∀ k, 0 ≤ x k)
    (hle : ∀ k, x k ≤ Z k) :
    Summable (fun k => x k ^ 2) ∧ Real.sqrt (∑' k, x k ^ 2) ≤ ‖Z‖ := by
  have hZ := stepD_R2_sq Z
  have hb : ∀ k, x k ^ 2 ≤ (Z k)^2 := fun k => pow_le_pow_left₀ (hx k) (hle k) 2
  have hs : Summable (fun k => x k ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hb hZ.summable
  refine ⟨hs, ?_⟩
  have ht : ∑' k, x k ^ 2 ≤ ‖Z‖^2 := by
    rw [← hZ.tsum_eq]; exact hs.tsum_le_tsum hb hZ.summable
  calc Real.sqrt (∑' k, x k ^ 2) ≤ Real.sqrt (‖Z‖^2) := Real.sqrt_le_sqrt ht
    _ = ‖Z‖ := Real.sqrt_sq (norm_nonneg _)

theorem stepD_young (f g : Frequency → ℝ) (hf0 : ∀ p, 0 ≤ f p) (hf : Summable f)
    (hg : Summable fun p => g p ^ 2) :
    ∃ Y : ShiftedProduct.R2, (∀ k, Summable (fun p => f p * g (k - p)) ∧
      Y k = ∑' p, f p * g (k - p)) ∧
      ‖Y‖ ≤ (∑' p, f p) * Real.sqrt (∑' p, g p ^ 2) := by
  set G := stepD_mkR2 g hg
  refine ⟨ShiftedProduct.young f G, fun k => ⟨?_, ?_⟩, ?_⟩
  · have hs := (lp.evalCLM ℝ (fun _ : Frequency => ℝ) 2 k).summable
      (ShiftedProduct.young_summable f hf hf0 G)
    exact hs
  · exact ShiftedProduct.young_apply f hf hf0 G k
  · rw [← stepD_mkR2_norm g hg]
    exact ShiftedProduct.young_norm f hf hf0 G

def stepD_w2 (k : Frequency) : ℝ := if k = 0 then 0 else 1 / lambda k ^ 2

theorem stepD_l1 (a : Frequency → ℝ) (ha : ∀ p, 0 ≤ a p) (h0 : a 0 = 0)
    (hs : Summable fun p => lambda p ^ 6 * a p ^ 2) :
    Summable (fun p => lambda p * a p) ∧
      ∑' p, lambda p * a p ≤ Real.sqrt (∑' p, lambda p ^ 6 * a p ^ 2) := by
  set f : Frequency → ℝ := fun p => lambda p ^ 3 * a p
  have hf0 : ∀ p, 0 ≤ f p := fun p => mul_nonneg (pow_nonneg (lambda_pos p).le 3) (ha p)
  have hg0 : ∀ p, 0 ≤ stepD_w2 p := by
    intro p; unfold stepD_w2; split_ifs
    · exact le_rfl
    · have := lambda_pos p; positivity
  have hfg : ∀ p, lambda p * a p = f p * stepD_w2 p := by
    intro p; unfold stepD_w2; split_ifs with hp
    · subst hp; simp [f, h0]
    · have := (lambda_pos p).ne'; simp only [f]; field_simp
  have hf2 : ∀ p, f p ^ (2:ℝ) = lambda p ^ 6 * a p ^ 2 := by
    intro p; rw [Real.rpow_two]; simp only [f]; ring
  have hg2 : ∀ p, stepD_w2 p ^ (2:ℝ) = stepD_w4 p := by
    intro p; rw [Real.rpow_two]; unfold stepD_w2 stepD_w4; split_ifs
    · simp
    · have := (lambda_pos p).ne'; field_simp
  have hsf : Summable fun p => f p ^ (2:ℝ) := by simp_rw [hf2]; exact hs
  have hsg : Summable fun p => stepD_w2 p ^ (2:ℝ) := by simp_rw [hg2]; exact stepD_w4_summable
  have hsum : Summable (fun p => lambda p * a p) := by
    simp_rw [hfg]
    apply Summable.of_nonneg_of_le (fun p => mul_nonneg (hf0 p) (hg0 p))
      (fun p => (show f p * stepD_w2 p ≤ (f p ^ (2:ℝ) + stepD_w2 p ^ (2:ℝ)) / 2 by
        rw [Real.rpow_two, Real.rpow_two]; nlinarith [sq_nonneg (f p - stepD_w2 p)]))
    exact (hsf.add hsg).div_const 2
  refine ⟨hsum, ?_⟩
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two hf0 hg0 hsf hsg
  simp_rw [hfg]
  refine h.trans ?_
  simp_rw [hf2, hg2]
  rw [← Real.sqrt_eq_rpow]
  have hw : (∑' p, stepD_w4 p) ^ (1/(2:ℝ)) ≤ 1 :=
    Real.rpow_le_one (tsum_nonneg stepD_w4_nonneg) stepD_w4_tsum_le (by norm_num)
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hw


                                                                           

                                         
def stepD_Per (a : Space → Space) : Prop := ∀ x j, a (x + EuclideanSpace.single j 1) = a x

                                                         
def stepD_cs (a : Space → Space) : Coords → CSpace := fun y => complexifyCLM (a (coordinates.symm y))

                                 
def stepD_adv (a b : Space → Space) : Space → Space := fun x => fderiv ℝ b x (a x)

                                                                               
def stepD_J3 (b : Space → Space) : Space → Space := fun x =>
  realify (∑' k : Frequency, A2.character k (coordinates x) •
    ((lambda k^3 : ℝ) : ℂ) • Statement.fourierCoefficient b k)

theorem stepD_J3_eq (v : Velocity) (x : Space) (t : ℝ) :
    J3 v (x,t) = stepD_J3 (fun y => v (y,t)) x := rfl

theorem stepD_coef_eq (a : Space → Space) (k : Frequency) :
    Statement.fourierCoefficient a k = A2.coefficient (stepD_cs a) k := by
  rw [fourier_bridge]; rfl

theorem stepD_cs_smooth (a : Space → Space) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (stepD_cs a) :=
  complexifyCLM.contDiff.comp (ha.comp coordinates.symm.contDiff)

theorem stepD_cs_periodic (a : Space → Space) (hp : stepD_Per a) :
    A2.periodicVector (stepD_cs a) := by
  intro y j; simp only [stepD_cs]; rw [coords_symm_add_single, hp]

theorem stepD_cs_norm (a : Space → Space) (y : Coords) :
    ‖stepD_cs a y‖ = ‖a (coordinates.symm y)‖ := norm_complexify _

theorem stepD_coords_add (x : Space) (j : Fin 3) :
    coordinates (x + EuclideanSpace.single j 1) = coordinates x + Pi.single j 1 := by
  rw [map_add, coords_single]

theorem stepD_sq_summable (f : Frequency → ℝ) (h0 : ∀ k, 0 ≤ f k) (hf : Summable f) :
    Summable (fun k => f k ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k => sq_nonneg _) _ (hf.mul_left (∑' j, f j))
  intro k
  have h1 : f k ≤ ∑' j, f j := hf.le_tsum k (fun j _ => h0 j)
  nlinarith [h0 k]

theorem stepD_rapid (a : Space → Space) (ha : ContDiff ℝ ∞ a) (hp : stepD_Per a) (m : ℕ) :
    Summable (fun k => lambda k ^ m * ‖Statement.fourierCoefficient a k‖) := by
  simp_rw [stepD_coef_eq]
  exact smooth_rapid _ (stepD_cs_smooth a ha) (stepD_cs_periodic a hp) m

theorem stepD_sob_summable (a : Space → Space) (ha : ContDiff ℝ ∞ a) (hp : stepD_Per a) (r : ℕ) :
    Summable (fun k => lambda k ^ (2*r) * ‖Statement.fourierCoefficient a k‖ ^ 2) := by
  have h := stepD_sq_summable _ (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le r) (norm_nonneg _))
    (stepD_rapid a ha hp r)
  convert h using 2 with k
  ring

theorem stepD_roundtrip (a : Space → Space) (ha : ContDiff ℝ ∞ a) (hp : stepD_Per a) :
    ∃ w : H3Vec, (∀ k, physicalCoefficient w k = Statement.fourierCoefficient a k) ∧
      A2.reconstruct w = stepD_cs a := by
  obtain ⟨w, hw, _⟩ := A2.smooth_physical_roundtrip (stepD_cs a) (stepD_cs_smooth a ha)
    (stepD_cs_periodic a hp)
  exact ⟨w, fun k => by rw [hw.1 k, stepD_coef_eq], hw.2⟩

                                                 
theorem stepD_parseval (a : Space → Space) (ha : ContDiff ℝ ∞ a) (hp : stepD_Per a) :
    Statement.cubeIntegral (fun x => ‖a x‖^2) =
      ∑' k, ‖Statement.fourierCoefficient a k‖^2 := by
  obtain ⟨w, hw1, hw2⟩ := stepD_roundtrip a ha hp
  have h := A2.cell_parseval w
  rw [hw2] at h
  unfold Statement.cubeIntegral
  simp_rw [← stepD_cs_norm, ← hw1]
  exact h

theorem stepD_J3_facts (b : Space → Space) (hb : ContDiff ℝ ∞ b) (hp : stepD_Per b) :
    ∃ W : H3Vec, A2.rapid W ∧
      (∀ k, physicalCoefficient W k = ((lambda k^3 : ℝ) : ℂ) • Statement.fourierCoefficient b k) ∧
      stepD_cs (stepD_J3 b) = A2.reconstruct W ∧
      (∀ x, stepD_J3 b x = realifyCLM (A2.reconstruct W (coordinates x))) := by
  set m : Frequency → CSpace := fun k => ((lambda k^3 : ℝ) : ℂ) • Statement.fourierCoefficient b k
  have hnm : ∀ k, ‖m k‖ = lambda k ^ 3 * ‖Statement.fourierCoefficient b k‖ := by
    intro k
    simp only [m, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (lambda_pos k).le 3)]
  have hm : Summable (fun k => ‖(((lambda k ^ 3 : ℝ)) : ℂ) • m k‖ ^ 2) := by
    have h := stepD_sq_summable _ (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le 6)
      (norm_nonneg _)) (stepD_rapid b hb hp 6)
    convert h using 2 with k
    rw [norm_smul, hnm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (lambda_pos k).le 3)]
    ring
  set W := mkH3 m hm
  have hphys : ∀ k, physicalCoefficient W k = m k := mkH3_phys m hm
  have hrec : ∀ y, A2.reconstruct W y = ∑' k, A2.character k y • m k := mkH3_reconstruct m hm
  have hconj : ∀ k j, W (-k) j = star (W k j) := by
    intro k j
    have hbc : Continuous b := hb.continuous
    show ((((lambda (-k) ^ 3 : ℝ) : ℂ)) • m (-k)) j = star (((((lambda k ^ 3 : ℝ) : ℂ)) • m k) j)
    simp only [m, lambda_neg, PiLp.smul_apply, smul_eq_mul, star_mul', coef_conj b hbc k j,
      Complex.star_def, Complex.conj_ofReal]
  refine ⟨W, ?_, hphys, ?_, ?_⟩
  · intro r
    have h := stepD_rapid b hb hp (r+3)
    convert h using 2 with k
    rw [hphys, hnm]; ring
  · funext y
    simp only [stepD_cs, stepD_J3, ContinuousLinearEquiv.apply_symm_apply]
    rw [← hrec, ← complexify_eq, complexify_realify]
    exact fun j => reconstruction_real' W hconj y j
  · intro x
    rw [hrec]; rfl

theorem stepD_J3_smooth (b : Space → Space) (hb : ContDiff ℝ ∞ b) (hp : stepD_Per b) :
    ContDiff ℝ ∞ (stepD_J3 b) ∧ stepD_Per (stepD_J3 b) := by
  obtain ⟨W, hW, _, _, h4⟩ := stepD_J3_facts b hb hp
  have he : stepD_J3 b = fun x => realifyCLM (A2.reconstruct W (coordinates x)) := funext h4
  refine ⟨?_, ?_⟩
  · rw [he]
    exact realifyCLM.contDiff.comp ((A2.reconstruction_smooth W hW).comp coordinates.contDiff)
  · intro x j
    rw [h4, h4, stepD_coords_add, A2.reconstruction_periodic]

theorem stepD_J3_coef (b : Space → Space) (hb : ContDiff ℝ ∞ b) (hp : stepD_Per b) (k : Frequency) :
    Statement.fourierCoefficient (stepD_J3 b) k =
      ((lambda k^3 : ℝ) : ℂ) • Statement.fourierCoefficient b k := by
  obtain ⟨W, _, h2, h3, _⟩ := stepD_J3_facts b hb hp
  rw [stepD_coef_eq, h3, A2.coefficient_recovery, h2]

theorem stepD_cs_deriv (b : Space → Space) (hb : ContDiff ℝ ∞ b) (j : Fin 3) :
    stepD_cs (fun x => fderiv ℝ b x (EuclideanSpace.single j 1)) = dirD (stepD_cs b) j := by
  funext y
  have h1 : DifferentiableAt ℝ b (coordinates.symm y) := (hb.differentiable (by simp)) _
  have hF : HasFDerivAt (stepD_cs b)
      (complexifyCLM.comp ((fderiv ℝ b (coordinates.symm y)).comp
        (coordinates.symm : Coords ≃L[ℝ] Space).toContinuousLinearMap)) y := by
    have h2 := h1.hasFDerivAt.comp y (coordinates.symm : Coords ≃L[ℝ] Space).hasFDerivAt
    exact complexifyCLM.hasFDerivAt.comp y h2
  simp only [dirD, hF.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    coords_symm_single, stepD_cs]

theorem stepD_deriv_coef (b : Space → Space) (hb : ContDiff ℝ ∞ b) (hp : stepD_Per b)
    (j : Fin 3) (k : Frequency) :
    Statement.fourierCoefficient (fun x => fderiv ℝ b x (EuclideanSpace.single j 1)) k =
      ((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)) • Statement.fourierCoefficient b k := by
  rw [stepD_coef_eq, stepD_coef_eq, stepD_cs_deriv b hb j]
  exact A2.physical_coefficient_derivative _ (stepD_cs_smooth b hb) (stepD_cs_periodic b hp) j k

theorem stepD_basis (v : Space) : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1:ℝ) := by
  ext i
  simp [Pi.single_apply]

theorem stepD_adv_sum (a b : Space → Space) (x : Space) :
    stepD_adv a b x = ∑ j : Fin 3, (a x j) • fderiv ℝ b x (EuclideanSpace.single j 1) := by
  unfold stepD_adv
  conv_lhs => rw [stepD_basis (a x)]
  rw [map_sum]
  simp only [map_smul]

theorem stepD_adv_smooth (a b : Space → Space) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (stepD_adv a b) :=
  (hb.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk ha)

theorem stepD_fderiv_periodic (b : Space → Space) (hp : stepD_Per b) (x : Space) (j : Fin 3) :
    fderiv ℝ b (x + EuclideanSpace.single j 1) = fderiv ℝ b x := by
  have hf : (fun y => b (y + EuclideanSpace.single j 1)) = b := funext (fun y => hp y j)
  rw [← fderiv_comp_add_right, hf]

theorem stepD_adv_periodic (a b : Space → Space) (hpa : stepD_Per a) (hpb : stepD_Per b) :
    stepD_Per (stepD_adv a b) := by
  intro x j
  simp only [stepD_adv]
  rw [stepD_fderiv_periodic b hpb, hpa]

theorem stepD_char_add (p q : Frequency) (x : Coords) :
    A2.character (p+q) x = A2.character p x * A2.character q x := by
  unfold A2.character
  rw [← Complex.exp_add]
  congr 1
  simp [A2.phase, Fin.sum_univ_succ]
  <;> push_cast
  <;> ring

                                                                                         
                                                                 
theorem stepD_prod_coef (c : Frequency → ℂ) (hc : Summable fun p => ‖c p‖)
    (φ : Coords → ℂ) (hφ : ∀ y, φ y = ∑' p, A2.character p y * c p)
    (H : Coords → CSpace) (hH : Continuous H) (k : Frequency) :
    A2.coefficient (fun y => φ y • H y) k = ∑' p, c p • A2.coefficient H (k - p) := by
  let F : Frequency → Coords → CSpace := fun p y => c p • (A2.character (-(k-p)) y • H y)
  have hcF : ∀ p, Continuous (F p) := fun p => by
    simp only [F]; exact (continuous_const (y := c p)).smul (((A2.character_properties (-(k-p))).2).smul hH)
  have hi : ∀ p, Integrable (F p) (volume.restrict A2.cube) := fun p =>
    (hcF p).integrableOn_Icc
  have hnF : ∀ p, (∫ y in A2.cube, ‖F p y‖) = ‖c p‖ * ∫ y in A2.cube, ‖H y‖ := by
    intro p
    simp only [F, norm_smul, (A2.character_properties _).1, one_mul]
    exact integral_const_mul _ _
  have hs : Summable (fun p => ∫ y in A2.cube, ‖F p y‖) := by
    simp_rw [hnF]; exact hc.mul_right _
  have hpt : ∀ y, A2.character (-k) y • (φ y • H y) = ∑' p, F p y := by
    intro y
    have hsum : Summable (fun p => A2.character p y * c p) := by
      refine hc.of_norm_bounded (fun p => ?_)
      rw [norm_mul, (A2.character_properties p).1, one_mul]
    rw [hφ y, ← hsum.tsum_smul_const (a := H y)]
    rw [← (hsum.smul_const (H y)).tsum_const_smul]
    apply tsum_congr; intro p
    simp only [F, smul_smul]
    congr 1
    rw [show -(k-p) = -k + p by abel, stepD_char_add]; ring
  calc A2.coefficient (fun y => φ y • H y) k = ∫ y in A2.cube, ∑' p, F p y := by
        unfold A2.coefficient
        exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∑' p, ∫ y in A2.cube, F p y := (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = ∑' p, c p • A2.coefficient H (k - p) := by
        apply tsum_congr; intro p
        simp only [F, A2.coefficient]
        exact integral_smul _ _


                                                           

                                                                   
def stepD_th (U : CSpace) (m : Frequency) : ℂ :=
  ∑ j : Fin 3, U j * ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ))

theorem stepD_cplx_apply (v : Space) (j : Fin 3) : complexifyCLM v j = (v j : ℂ) := by
  simp [complexifyCLM]

theorem stepD_cplx_smul (r : ℝ) (v : Space) : complexifyCLM (r • v) = (r : ℂ) • complexifyCLM v := by
  ext j; simp [stepD_cplx_apply]

theorem stepD_th_norm (U : CSpace) (m : Frequency) : ‖stepD_th U m‖ ≤ ‖U‖ * lambda m := by
  have h1 : ‖stepD_th U m‖ ≤ 2 * Real.pi * ∑ j : Fin 3, ‖U j‖ * |(m j : ℝ)| := by
    unfold stepD_th
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    have : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [this, show ((m j : ℤ) : ℂ) = (((m j : ℤ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖U j‖) (fun j => |(m j : ℝ)|)
  have hU : ∑ j : Fin 3, ‖U j‖^2 = ‖U‖^2 := (EuclideanSpace.norm_sq_eq U).symm
  have hm : ∑ j : Fin 3, |(m j : ℝ)|^2 = kSq m := by simp [kSq, sq_abs]
  rw [hU, hm] at h2
  have hS0 : 0 ≤ ∑ j : Fin 3, ‖U j‖ * |(m j : ℝ)| :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  have h3 : (2 * Real.pi * ∑ j : Fin 3, ‖U j‖ * |(m j : ℝ)|)^2 ≤ (‖U‖ * lambda m)^2 := by
    rw [mul_pow, mul_pow (‖U‖), stepD_lambda_sq]
    have := kSq_nonneg m
    have hp : 0 ≤ ‖U‖^2 := sq_nonneg _
    nlinarith [mul_nonneg (sq_nonneg (2*Real.pi)) (sub_nonneg.2 h2)]
  have h4 := (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (norm_nonneg U) (lambda_pos m).le)
    two_ne_zero).1 h3
  exact h1.trans h4

theorem stepD_reconstruct_apply (w : H3Vec) (y : Coords) (j : Fin 3) :
    A2.reconstruct w y j = ∑' p, A2.character p y * physicalCoefficient w p j := by
  have h := (EuclideanSpace.proj j : CSpace →L[ℂ] ℂ).map_tsum ((A2.reconstruction_summable w).1 y)
  change (∑' k, A2.term w k y) j = ∑' k, A2.term w k y j at h
  simpa only [A2.reconstruct, A2.term, PiLp.smul_apply, smul_eq_mul] using h

theorem stepD_adv_coef (a G : Space → Space) (ha : ContDiff ℝ ∞ a) (hpa : stepD_Per a)
    (hG : ContDiff ℝ ∞ G) (hpG : stepD_Per G) (k : Frequency) :
    Summable (fun p => stepD_th (Statement.fourierCoefficient a p) (k - p) •
        Statement.fourierCoefficient G (k - p)) ∧
      Statement.fourierCoefficient (stepD_adv a G) k =
        ∑' p, stepD_th (Statement.fourierCoefficient a p) (k - p) •
          Statement.fourierCoefficient G (k - p) := by
  obtain ⟨w, hw1, hw2⟩ := stepD_roundtrip a ha hpa
  set H : Fin 3 → Coords → CSpace := fun j =>
    stepD_cs (fun x => fderiv ℝ G x (EuclideanSpace.single j 1))
  have hHc : ∀ j, Continuous (H j) := fun j =>
    (stepD_cs_smooth _ ((hG.contDiff_fderiv_apply (by simp)).comp
      (contDiff_id.prodMk contDiff_const))).continuous
  set φ : Fin 3 → Coords → ℂ := fun j y => ((a (coordinates.symm y) j : ℝ) : ℂ)
  have hφ : ∀ j y, φ j y = ∑' p, A2.character p y * Statement.fourierCoefficient a p j := by
    intro j y
    have h := stepD_reconstruct_apply w y j
    rw [hw2] at h
    simp only [φ]
    rw [← stepD_cplx_apply, show complexifyCLM (a (coordinates.symm y)) = stepD_cs a y from rfl, h]
    simp_rw [hw1]
  have hφc : ∀ j, Continuous (φ j) := fun j =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
      (ha.continuous.comp coordinates.symm.continuous))
  have hcs : ∀ j, Summable (fun p => ‖Statement.fourierCoefficient a p j‖) := by
    intro j
    refine (ShiftedProduct.all_coefficients_summable w).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro p; rw [hw1]; exact PiLp.norm_apply_le _ j
  have hsplit : stepD_cs (stepD_adv a G) = fun y => ∑ j : Fin 3, φ j y • H j y := by
    funext y
    simp only [stepD_cs, stepD_adv_sum, map_sum, stepD_cplx_smul, H, φ]
  have hHcoef : ∀ j m, A2.coefficient (H j) m =
      ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ)) • Statement.fourierCoefficient G m := by
    intro j m
    rw [← stepD_deriv_coef G hG hpG j m, stepD_coef_eq]
                     
  have hconv : ∀ j, A2.coefficient (fun y => φ j y • H j y) k =
      ∑' p, Statement.fourierCoefficient a p j • A2.coefficient (H j) (k - p) := fun j =>
    stepD_prod_coef _ (hcs j) (φ j) (hφ j) (H j) (hHc j) k
  have hsj : ∀ j, Summable (fun p => Statement.fourierCoefficient a p j • A2.coefficient (H j) (k - p)) := by
    intro j
    refine ((hcs j).mul_right (∫ y in A2.cube, ‖H j y‖)).of_norm_bounded (fun p => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (coefficient_norm_le _ _) (norm_nonneg _)
  have hterm : ∀ p, stepD_th (Statement.fourierCoefficient a p) (k - p) •
      Statement.fourierCoefficient G (k - p) =
      ∑ j : Fin 3, Statement.fourierCoefficient a p j • A2.coefficient (H j) (k - p) := by
    intro p
    simp only [stepD_th, Finset.sum_smul, hHcoef, smul_smul]
  have hcoef_sum : A2.coefficient (fun y => ∑ j : Fin 3, φ j y • H j y) k =
      ∑ j : Fin 3, A2.coefficient (fun y => φ j y • H j y) k := by
    unfold A2.coefficient
    simp_rw [Finset.smul_sum]
    exact integral_finset_sum _ (fun j _ =>
      (((A2.character_properties (-k)).2.smul ((hφc j).smul (hHc j))).integrableOn_Icc))
  refine ⟨?_, ?_⟩
  · simp_rw [hterm]; exact summable_sum (fun j _ => hsj j)
  · rw [stepD_coef_eq, hsplit, hcoef_sum]
    simp_rw [hterm, hconv]
    exact ((Summable.tsum_finsetSum (fun j _ => hsj j))).symm


                                                              

theorem stepD_conv_comm (f g : Frequency → ℝ) (k : Frequency) :
    (Summable (fun p => f p * g (k - p)) → Summable (fun p => g p * f (k - p))) ∧
      ∑' p, f p * g (k - p) = ∑' p, g p * f (k - p) := by
  have hf (p : Frequency) : k - (k - p) = p := by abel
  constructor
  · intro h
    have hh := (ShiftedProduct.flipEquiv k).summable_iff.mpr h
    simpa only [Function.comp_def, ShiftedProduct.flipEquiv, Equiv.coe_fn_mk, hf, mul_comm] using hh
  · have he := (ShiftedProduct.flipEquiv k).tsum_eq (fun p => f p * g (k - p))
    simpa only [ShiftedProduct.flipEquiv, Equiv.coe_fn_mk, hf, mul_comm] using he.symm

theorem stepD_pt_bound (t : Frequency → CSpace) (g : Frequency → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hg : Summable g) (hle : ∀ p, L * ‖t p‖ ≤ g p) :
    Summable t ∧ L * ‖∑' p, t p‖ ≤ ∑' p, g p := by
  have h1 : ∀ p, ‖t p‖ ≤ g p := fun p => le_trans (le_mul_of_one_le_left (norm_nonneg _) hL) (hle p)
  have hn : Summable (fun p => ‖t p‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 hg
  refine ⟨hn.of_norm, ?_⟩
  calc L * ‖∑' p, t p‖ ≤ L * ∑' p, ‖t p‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (by linarith)
    _ = ∑' p, L * ‖t p‖ := (hn.tsum_mul_left L).symm
    _ ≤ ∑' p, g p := (hn.mul_left L).tsum_le_tsum hle hg

theorem stepD_l2_two (x : Frequency → ℝ) (hx : ∀ k, 0 ≤ x k) (c : ℝ) (hc : 0 ≤ c)
    (Y1 Y2 : ShiftedProduct.R2) (hle : ∀ k, x k ≤ c * (Y1 k + Y2 k)) :
    Summable (fun k => x k ^ 2) ∧ Real.sqrt (∑' k, x k ^ 2) ≤ c * (‖Y1‖ + ‖Y2‖) := by
  have h := stepD_l2_dom x (c • (Y1 + Y2)) hx (fun k => by
    have := hle k
    change x k ≤ (c • (Y1 + Y2) : ShiftedProduct.R2) k
    rw [lp.coeFn_smul, lp.coeFn_add]
    simpa [mul_add] using this)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hc

theorem stepD_coef_zero (a : Space → Space) (hc : Continuous a)
    (hm : Statement.cubeIntegral a = 0) : Statement.fourierCoefficient a 0 = 0 := by
  unfold Statement.fourierCoefficient
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    Complex.exp_zero, one_smul]
  have hi : IntegrableOn (fun x : Coords => a (coordinates.symm x)) Statement.cube :=
    (hc.comp coordinates.symm.continuous).integrableOn_Icc
  simp_rw [complexify_eq]
  rw [complexifyCLM.integral_comp_comm hi]
  have : (∫ x in Statement.cube, a (coordinates.symm x)) = 0 := hm
  rw [this, map_zero]

theorem stepD_sob_eq (a : Space → Space) (r : ℕ) :
    Statement.sobolevNorm r a =
      Real.sqrt (∑' k, lambda k ^ (2*r) * ‖Statement.fourierCoefficient a k‖ ^ 2) := rfl

                                           
theorem stepD_l1_pack (a : Space → Space) (ha : ContDiff ℝ ∞ a) (hp : stepD_Per a)
    (hm : Statement.cubeIntegral a = 0) :
    Summable (fun p => lambda p * ‖Statement.fourierCoefficient a p‖) ∧
      ∑' p, lambda p * ‖Statement.fourierCoefficient a p‖ ≤ Statement.sobolevNorm 3 a ∧
      Summable (fun p => ‖Statement.fourierCoefficient a p‖) ∧
      ∑' p, ‖Statement.fourierCoefficient a p‖ ≤ Statement.sobolevNorm 3 a ∧
      Summable (fun p => (lambda p ^ 3 * ‖Statement.fourierCoefficient a p‖) ^ 2) := by
  have hs6 : Summable (fun p => lambda p ^ 6 * ‖Statement.fourierCoefficient a p‖ ^ 2) := by
    have := stepD_sob_summable a ha hp 3; simpa using this
  have h0 : ‖Statement.fourierCoefficient a 0‖ = 0 := by
    rw [stepD_coef_zero a ha.continuous hm, norm_zero]
  obtain ⟨hs, hle⟩ := stepD_l1 (fun p => ‖Statement.fourierCoefficient a p‖) (fun _ => norm_nonneg _)
    h0 hs6
  have hH : Real.sqrt (∑' p, lambda p ^ 6 * ‖Statement.fourierCoefficient a p‖ ^ 2) =
      Statement.sobolevNorm 3 a := by rw [stepD_sob_eq]
  have hb : ∀ p, ‖Statement.fourierCoefficient a p‖ ≤ lambda p * ‖Statement.fourierCoefficient a p‖ :=
    fun p => le_mul_of_one_le_left (norm_nonneg _) (one_le_lambda' p)
  have hs1 : Summable (fun p => ‖Statement.fourierCoefficient a p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  refine ⟨hs, hH ▸ hle, hs1, ?_, ?_⟩
  · exact (hs1.tsum_le_tsum hb hs).trans (hH ▸ hle)
  · convert hs6 using 2 with p; ring

theorem stepD_sob_mono (b : Space → Space) (hb : ContDiff ℝ ∞ b) (hp : stepD_Per b) :
    Statement.sobolevNorm 3 b ≤ Statement.sobolevNorm 4 b := by
  rw [stepD_sob_eq, stepD_sob_eq]
  apply Real.sqrt_le_sqrt
  apply (stepD_sob_summable b hb hp 3).tsum_le_tsum _ (stepD_sob_summable b hb hp 4)
  intro k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_right₀ (one_le_lambda' k) (by norm_num)

theorem stepD_sob_nonneg (b : Space → Space) (r : ℕ) : 0 ≤ Statement.sobolevNorm r b :=
  Real.sqrt_nonneg _

theorem stepD_cube_scalar (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : z ≤ x + y) (h2 : x ≤ z + y) :
    x * |z^3 - x^3| ≤ 6 * (y^3 * x + y * x^3) := by
  have hq : z^2 + z*x + x^2 ≤ 3 * (x + y)^2 := by nlinarith
  have hd : |z - x| ≤ y := abs_le.2 ⟨by linarith, by linarith⟩
  have he : |z^3 - x^3| = |z - x| * (z^2 + z*x + x^2) := by
    rw [show z^3 - x^3 = (z - x) * (z^2 + z*x + x^2) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ z^2 + z*x + x^2 by positivity)]
  rw [he]
  have h3 : |z - x| * (z^2 + z*x + x^2) ≤ y * (3 * (x+y)^2) :=
    mul_le_mul hd hq (by positivity) hy
  have h4 : x * (y * (3 * (x+y)^2)) ≤ 6 * (y^3 * x + y * x^3) := by
    nlinarith [mul_nonneg hx hy, sq_nonneg (x - y), mul_nonneg (mul_nonneg hx hy) (sq_nonneg (x-y))]
  calc x * (|z - x| * (z^2 + z*x + x^2)) ≤ x * (y * (3 * (x+y)^2)) :=
        mul_le_mul_of_nonneg_left h3 hx
    _ ≤ _ := h4

                                                                                                  
theorem stepD_slice_transport (a b : Space → Space) (ha : ContDiff ℝ ∞ a) (hpa : stepD_Per a)
    (hma : Statement.cubeIntegral a = 0) (hb : ContDiff ℝ ∞ b) (hpb : stepD_Per b)
    (hmb : Statement.cubeIntegral b = 0) :
    Statement.sobolevNorm 3 (stepD_adv a b) ≤
      8 * Statement.sobolevNorm 3 a * Statement.sobolevNorm 4 b := by
  set α : Frequency → ℝ := fun p => ‖Statement.fourierCoefficient a p‖
  set β : Frequency → ℝ := fun p => ‖Statement.fourierCoefficient b p‖
  obtain ⟨hla, hla', hsa, hsa', hqa⟩ := stepD_l1_pack a ha hpa hma
  obtain ⟨hlb, hlb', _, _, _⟩ := stepD_l1_pack b hb hpb hmb
  have hq4 : Summable (fun p => (lambda p ^ 4 * β p) ^ 2) := by
    have := stepD_sob_summable b hb hpb 4
    convert this using 2 with p; simp only [β]; ring
  obtain ⟨Y1, hY1, hY1n⟩ := stepD_young (fun p => lambda p * β p) (fun p => lambda p ^ 3 * α p)
    (fun p => mul_nonneg (lambda_pos p).le (norm_nonneg _)) hlb hqa
  obtain ⟨Y2, hY2, hY2n⟩ := stepD_young α (fun p => lambda p ^ 4 * β p)
    (fun p => norm_nonneg _) hsa hq4
  have hpt : ∀ k, lambda k ^ 3 * ‖Statement.fourierCoefficient (stepD_adv a b) k‖ ≤
      4 * (Y1 k + Y2 k) := by
    intro k
    obtain ⟨_, hA⟩ := stepD_adv_coef a b ha hpa hb hpb k
    have hc := stepD_conv_comm (fun p => lambda p * β p) (fun p => lambda p ^ 3 * α p) k
    beta_reduce at hc
    have hY1k := hY1 k
    beta_reduce at hY1k
    have hY2k := hY2 k
    beta_reduce at hY2k
    have hs1 : Summable (fun p => lambda p ^ 3 * α p * (lambda (k-p) * β (k-p))) :=
      hc.1 hY1k.1
    have hs2 := hY2k.1
    set g : Frequency → ℝ := fun p => 4 * (lambda p ^ 3 * α p * (lambda (k-p) * β (k-p))) +
      4 * (α p * (lambda (k-p) ^ 4 * β (k-p)))
    have hg : Summable g := (hs1.mul_left 4).add (hs2.mul_left 4)
    have hle : ∀ p, lambda k ^ 3 * ‖stepD_th (Statement.fourierCoefficient a p) (k - p) •
        Statement.fourierCoefficient b (k - p)‖ ≤ g p := by
      intro p
      rw [norm_smul]
      have ht := stepD_th_norm (Statement.fourierCoefficient a p) (k - p)
      have hcube := A1Symbol.lambda_cube_add p (k - p)
      rw [show p + (k - p) = k by abel] at hcube
      have hlk := (lambda_pos k).le
      have hlm := (lambda_pos (k-p)).le
      have hlp := (lambda_pos p).le
      have hα : 0 ≤ α p := norm_nonneg _
      have hβ : 0 ≤ β (k-p) := norm_nonneg _
      calc lambda k ^ 3 * (‖stepD_th (Statement.fourierCoefficient a p) (k - p)‖ *
            ‖Statement.fourierCoefficient b (k - p)‖)
          ≤ lambda k ^ 3 * (α p * lambda (k-p) * β (k-p)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right ht hβ
        _ ≤ 4 * (lambda p ^ 3 + lambda (k-p) ^ 3) * (α p * lambda (k-p) * β (k-p)) :=
            mul_le_mul_of_nonneg_right hcube (by positivity)
        _ = g p := by simp only [g]; ring
    have hb := stepD_pt_bound _ g (lambda k ^ 3) (one_le_pow₀ (one_le_lambda' k)) hg hle
    rw [hA]
    refine hb.2.trans (le_of_eq ?_)
    simp only [g]
    rw [Summable.tsum_add (hs1.mul_left 4) (hs2.mul_left 4),
      tsum_mul_left, tsum_mul_left, ← hc.2, ← hY1k.2, ← hY2k.2]
    ring
  obtain ⟨_, hfin⟩ := stepD_l2_two (fun k => lambda k ^ 3 *
    ‖Statement.fourierCoefficient (stepD_adv a b) k‖)
    (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le 3) (norm_nonneg _)) 4 (by norm_num) Y1 Y2 hpt
  have hS : Statement.sobolevNorm 3 (stepD_adv a b) = Real.sqrt (∑' k, (lambda k ^ 3 *
      ‖Statement.fourierCoefficient (stepD_adv a b) k‖) ^ 2) := by
    rw [stepD_sob_eq]; congr 1; apply tsum_congr; intro k; ring
  rw [hS]
  refine hfin.trans ?_
  have h3a := stepD_sob_nonneg a 3
  have h3b := stepD_sob_nonneg b 3
  have hmono := stepD_sob_mono b hb hpb
  have hY1' : ‖Y1‖ ≤ Statement.sobolevNorm 3 b * Statement.sobolevNorm 3 a := by
    refine hY1n.trans ?_
    have : Real.sqrt (∑' p, (lambda p ^ 3 * α p) ^ 2) = Statement.sobolevNorm 3 a := by
      rw [stepD_sob_eq]; congr 1; apply tsum_congr; intro p; simp only [α]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hlb' h3a
  have hY2' : ‖Y2‖ ≤ Statement.sobolevNorm 3 a * Statement.sobolevNorm 4 b := by
    refine hY2n.trans ?_
    have : Real.sqrt (∑' p, (lambda p ^ 4 * β p) ^ 2) = Statement.sobolevNorm 4 b := by
      rw [stepD_sob_eq]; congr 1; apply tsum_congr; intro p; simp only [β]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hsa' (stepD_sob_nonneg b 4)
  nlinarith [mul_le_mul_of_nonneg_left hmono h3a]


                                         

theorem stepD_coef_sub (F G : Space → Space) (hF : Continuous F) (hG : Continuous G) (k : Frequency) :
    Statement.fourierCoefficient (fun x => F x - G x) k =
      Statement.fourierCoefficient F k - Statement.fourierCoefficient G k := by
  rw [stepD_coef_eq, stepD_coef_eq, stepD_coef_eq]
  unfold A2.coefficient
  have hcF : Continuous (stepD_cs F) :=
    complexifyCLM.continuous.comp (hF.comp coordinates.symm.continuous)
  have hcG : Continuous (stepD_cs G) :=
    complexifyCLM.continuous.comp (hG.comp coordinates.symm.continuous)
  have h1 : IntegrableOn (fun y => A2.character (-k) y • stepD_cs F y) A2.cube :=
    ((A2.character_properties (-k)).2.smul hcF).integrableOn_Icc
  have h2 : IntegrableOn (fun y => A2.character (-k) y • stepD_cs G y) A2.cube :=
    ((A2.character_properties (-k)).2.smul hcG).integrableOn_Icc
  rw [← integral_sub h1 h2]
  congr 1; funext y
  simp only [stepD_cs, map_sub, smul_sub]

theorem stepD_sub_smooth (F G : Space → Space) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hpF : stepD_Per F) (hpG : stepD_Per G) :
    ContDiff ℝ ∞ (fun x => F x - G x) ∧ stepD_Per (fun x => F x - G x) :=
  ⟨hF.sub hG, fun x j => by simp only [hpF x j, hpG x j]⟩

                                                                               
theorem stepD_slice_commutator (a b : Space → Space) (ha : ContDiff ℝ ∞ a) (hpa : stepD_Per a)
    (hma : Statement.cubeIntegral a = 0) (hb : ContDiff ℝ ∞ b) (hpb : stepD_Per b)
    (hmb : Statement.cubeIntegral b = 0) :
    Real.sqrt (Statement.cubeIntegral (fun x =>
      ‖stepD_J3 (stepD_adv a b) x - stepD_adv a (stepD_J3 b) x‖^2)) ≤
      12 * Statement.sobolevNorm 3 a * Statement.sobolevNorm 3 b := by
  set α : Frequency → ℝ := fun p => ‖Statement.fourierCoefficient a p‖
  set β : Frequency → ℝ := fun p => ‖Statement.fourierCoefficient b p‖
  obtain ⟨hla, hla', hsa, hsa', hqa⟩ := stepD_l1_pack a ha hpa hma
  obtain ⟨hlb, hlb', _, _, hqb⟩ := stepD_l1_pack b hb hpb hmb
  have hA := stepD_adv_smooth a b ha hb
  have hpA := stepD_adv_periodic a b hpa hpb
  obtain ⟨hJA, hpJA⟩ := stepD_J3_smooth _ hA hpA
  obtain ⟨hJb, hpJb⟩ := stepD_J3_smooth b hb hpb
  have hB := stepD_adv_smooth a _ ha hJb
  have hpB := stepD_adv_periodic a _ hpa hpJb
  obtain ⟨hC, hpC⟩ := stepD_sub_smooth _ _ hJA hB hpJA hpB
  rw [stepD_parseval _ hC hpC]
  obtain ⟨Y1, hY1, hY1n⟩ := stepD_young (fun p => lambda p * β p) (fun p => lambda p ^ 3 * α p)
    (fun p => mul_nonneg (lambda_pos p).le (norm_nonneg _)) hlb hqa
  obtain ⟨Y3, hY3, hY3n⟩ := stepD_young (fun p => lambda p * α p) (fun p => lambda p ^ 3 * β p)
    (fun p => mul_nonneg (lambda_pos p).le (norm_nonneg _)) hla hqb
  have hpt : ∀ k, ‖Statement.fourierCoefficient (fun x => stepD_J3 (stepD_adv a b) x -
      stepD_adv a (stepD_J3 b) x) k‖ ≤ 6 * (Y1 k + Y3 k) := by
    intro k
    obtain ⟨hsA, hAk⟩ := stepD_adv_coef a b ha hpa hb hpb k
    obtain ⟨hsB, hBk⟩ := stepD_adv_coef a _ ha hpa hJb hpJb k
    have hc := stepD_conv_comm (fun p => lambda p * β p) (fun p => lambda p ^ 3 * α p) k
    beta_reduce at hc
    have hY1k := hY1 k
    beta_reduce at hY1k
    have hY3k := hY3 k
    beta_reduce at hY3k
    have hs1 : Summable (fun p => lambda p ^ 3 * α p * (lambda (k-p) * β (k-p))) := hc.1 hY1k.1
    have hs3 := hY3k.1
    set t : Frequency → CSpace := fun p =>
      (((lambda k ^ 3 - lambda (k-p) ^ 3 : ℝ)) : ℂ) •
        (stepD_th (Statement.fourierCoefficient a p) (k - p) • Statement.fourierCoefficient b (k - p))
    have hCk : Statement.fourierCoefficient (fun x => stepD_J3 (stepD_adv a b) x -
        stepD_adv a (stepD_J3 b) x) k = ∑' p, t p := by
      rw [stepD_coef_sub _ _ hJA.continuous hB.continuous, stepD_J3_coef _ hA hpA, hAk, hBk,
        ← hsA.tsum_const_smul, ← Summable.tsum_sub (hsA.const_smul _) hsB]
      apply tsum_congr; intro p
      simp only [t, stepD_J3_coef b hb hpb]
      rw [smul_comm (stepD_th _ _) ((((lambda (k - p))^3 : ℝ)) : ℂ), ← sub_smul]
      congr 1; push_cast; ring
    set g : Frequency → ℝ := fun p => 6 * (lambda p ^ 3 * α p * (lambda (k-p) * β (k-p))) +
      6 * (lambda p * α p * (lambda (k-p) ^ 3 * β (k-p)))
    have hg : Summable g := (hs1.mul_left 6).add (hs3.mul_left 6)
    have hle : ∀ p, 1 * ‖t p‖ ≤ g p := by
      intro p
      rw [one_mul]
      simp only [t, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have ht := stepD_th_norm (Statement.fourierCoefficient a p) (k - p)
      have hlk := (lambda_pos k).le
      have hlm := (lambda_pos (k-p)).le
      have hlp := (lambda_pos p).le
      have hα : 0 ≤ α p := norm_nonneg _
      have hβ : 0 ≤ β (k-p) := norm_nonneg _
      have h1 : lambda k ≤ lambda (k-p) + lambda p := by
        have := A1Symbol.lambda_add_le p (k - p)
        rw [show p + (k - p) = k by abel] at this; linarith
      have h2 : lambda (k-p) ≤ lambda k + lambda p := by
        have := A1Symbol.lambda_add_le k (-p)
        rw [lambda_neg, ← sub_eq_add_neg] at this; exact this
      have hsc := stepD_cube_scalar (lambda (k-p)) (lambda p) (lambda k) hlm hlp hlk h1 h2
      calc |lambda k ^ 3 - lambda (k-p) ^ 3| * (‖stepD_th (Statement.fourierCoefficient a p) (k - p)‖ *
            ‖Statement.fourierCoefficient b (k - p)‖)
          ≤ |lambda k ^ 3 - lambda (k-p) ^ 3| * (α p * lambda (k-p) * β (k-p)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right ht hβ
        _ = (lambda (k-p) * |lambda k ^ 3 - lambda (k-p) ^ 3|) * (α p * β (k-p)) := by ring
        _ ≤ (6 * (lambda p ^ 3 * lambda (k-p) + lambda p * lambda (k-p) ^ 3)) * (α p * β (k-p)) :=
            mul_le_mul_of_nonneg_right hsc (by positivity)
        _ = g p := by simp only [g]; ring
    have hb' := stepD_pt_bound t g 1 le_rfl hg hle
    rw [hCk]
    have := hb'.2
    rw [one_mul] at this
    refine this.trans (le_of_eq ?_)
    simp only [g]
    rw [Summable.tsum_add (hs1.mul_left 6) (hs3.mul_left 6),
      tsum_mul_left, tsum_mul_left, ← hc.2, ← hY1k.2, ← hY3k.2]
    ring
  obtain ⟨_, hfin⟩ := stepD_l2_two (fun k => ‖Statement.fourierCoefficient (fun x =>
      stepD_J3 (stepD_adv a b) x - stepD_adv a (stepD_J3 b) x) k‖)
    (fun k => norm_nonneg _) 6 (by norm_num) Y1 Y3 hpt
  refine hfin.trans ?_
  have h3a := stepD_sob_nonneg a 3
  have h3b := stepD_sob_nonneg b 3
  have hY1' : ‖Y1‖ ≤ Statement.sobolevNorm 3 b * Statement.sobolevNorm 3 a := by
    refine hY1n.trans ?_
    have : Real.sqrt (∑' p, (lambda p ^ 3 * α p) ^ 2) = Statement.sobolevNorm 3 a := by
      rw [stepD_sob_eq]; congr 1; apply tsum_congr; intro p; simp only [α]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hlb' h3a
  have hY3' : ‖Y3‖ ≤ Statement.sobolevNorm 3 a * Statement.sobolevNorm 3 b := by
    refine hY3n.trans ?_
    have : Real.sqrt (∑' p, (lambda p ^ 3 * β p) ^ 2) = Statement.sobolevNorm 3 b := by
      rw [stepD_sob_eq]; congr 1; apply tsum_congr; intro p; simp only [β]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hla' h3b
  nlinarith


                                                                                    

theorem stepD_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E)
    (hf : Continuous f) : IntegrableOn (fun y => f (coordinates.symm y)) Statement.cube := by
  unfold Statement.cube
  exact (hf.comp coordinates.symm.continuous).integrableOn_Icc

theorem stepD_coefficient_zero (Q : Coords → CSpace) :
    A2.coefficient Q 0 = ∫ y in A2.cube, Q y := by
  unfold A2.coefficient
  congr 1; funext y
  simp [A2.character, A2.phase]

                                                                                        
theorem stepD_deriv_integral (P : Space → Space) (hP : ContDiff ℝ ∞ P) (hpP : stepD_Per P)
    (j : Fin 3) :
    Statement.cubeIntegral (fun x => fderiv ℝ P x (EuclideanSpace.single j 1)) = 0 := by
  set D : Space → Space := fun x => fderiv ℝ P x (EuclideanSpace.single j 1)
  have hDc : Continuous D := (hP.continuous_fderiv (by simp)).clm_apply continuous_const
  have h0 : (∫ y in A2.cube, stepD_cs D y) = 0 := by
    rw [← stepD_coefficient_zero, stepD_cs_deriv P hP j]
    have hpc := A2.physical_coefficient_derivative _ (stepD_cs_smooth P hP) (stepD_cs_periodic P hpP) j 0
    rw [show dirD (stepD_cs P) j = fun x => fderiv ℝ (stepD_cs P) x (Pi.single j 1) from rfl, hpc]
    simp
  have hi : IntegrableOn (fun y => stepD_cs D y) A2.cube :=
    (complexifyCLM.continuous.comp (hDc.comp coordinates.symm.continuous)).integrableOn_Icc
  have h1 := realifyCLM.integral_comp_comm hi
  rw [h0, map_zero] at h1
  unfold Statement.cubeIntegral
  rw [← h1]
  simp only [stepD_cs, realify_complexify']
  rfl

theorem stepD_ibp (a w : Space → Space) (ha : ContDiff ℝ ∞ a) (hpa : stepD_Per a)
    (hw : ContDiff ℝ ∞ w) (hpw : stepD_Per w)
    (hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ a x (EuclideanSpace.single j 1)) j = 0) :
    Statement.cubeIntegral (fun x => inner ℝ (stepD_adv a w x) (w x)) = 0 := by
  set P : Space → Space := fun x => ‖w x‖^2 • a x
  have hP : ContDiff ℝ ∞ P := (hw.norm_sq ℝ).smul ha
  have hpP : stepD_Per P := fun x j => by simp only [P, hpw x j, hpa x j]
  have hder : ∀ x h, fderiv ℝ P x h =
      ‖w x‖^2 • fderiv ℝ a x h + (2 * inner ℝ (w x) (fderiv ℝ w x h)) • a x := by
    intro x h
    have h1 : HasFDerivAt w (fderiv ℝ w x) x := (hw.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt a (fderiv ℝ a x) x := (ha.differentiable (by simp) x).hasFDerivAt
    have h4 : HasFDerivAt P _ x := (h1.norm_sq).smul h2
    rw [h4.fderiv]
    simp [two_smul, two_mul]
  have hsum : ∀ x, ∑ j : Fin 3, (fderiv ℝ P x (EuclideanSpace.single j 1)) j =
      2 * inner ℝ (stepD_adv a w x) (w x) := by
    intro x
    simp only [hder, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hdiv x, mul_zero, zero_add]
    rw [stepD_adv_sum, sum_inner, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [real_inner_smul_left, real_inner_comm]; ring
  have hDc : ∀ j : Fin 3, Continuous (fun x => fderiv ℝ P x (EuclideanSpace.single j 1)) := fun j =>
    (hP.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcomp : ∀ j : Fin 3, (∫ y in Statement.cube,
      (fderiv ℝ P (coordinates.symm y) (EuclideanSpace.single j 1)) j) = 0 := by
    intro j
    have h := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).integral_comp_comm (stepD_int _ (hDc j))
    have h0 := stepD_deriv_integral P hP hpP j
    unfold Statement.cubeIntegral at h0
    rw [h0, map_zero] at h
    simpa using h
  unfold Statement.cubeIntegral
  have he : (fun y => inner ℝ (stepD_adv a w (coordinates.symm y)) (w (coordinates.symm y))) =
      fun y => (1/2 : ℝ) * ∑ j : Fin 3, (fderiv ℝ P (coordinates.symm y) (EuclideanSpace.single j 1)) j := by
    funext y; rw [hsum]; ring
  rw [he, integral_const_mul, integral_finset_sum]
  · simp [hcomp]
  · intro j _
    exact stepD_int (fun x => (fderiv ℝ P x (EuclideanSpace.single j 1)) j)
      ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp (hDc j))

theorem stepD_cauchy_schwarz (F G : Space → Space) (hF : Continuous F) (hG : Continuous G) :
    |Statement.cubeIntegral (fun x => inner ℝ (F x) (G x))| ≤
      Real.sqrt (Statement.cubeIntegral (fun x => ‖F x‖^2)) *
        Real.sqrt (Statement.cubeIntegral (fun x => ‖G x‖^2)) := by
  set A := Statement.cubeIntegral (fun x => ‖F x‖^2)
  set B := Statement.cubeIntegral (fun x => ‖G x‖^2)
  set I := Statement.cubeIntegral (fun x => inner ℝ (F x) (G x))
  have iA := stepD_int (fun x => ‖F x‖^2) (hF.norm.pow 2)
  have iB := stepD_int (fun x => ‖G x‖^2) (hG.norm.pow 2)
  have iI := stepD_int (fun x => inner ℝ (F x) (G x)) (hF.inner hG)
  have hA : 0 ≤ A := setIntegral_nonneg (by unfold Statement.cube; exact measurableSet_Icc)
    (fun y _ => sq_nonneg _)
  have hq : ∀ s : ℝ, 0 ≤ A * (s * s) + (2 * I) * s + B := by
    intro s
    have hexp : ∀ y : Coords, ‖s • F (coordinates.symm y) + G (coordinates.symm y)‖^2 =
        (s * s) * ‖F (coordinates.symm y)‖^2 +
          (2 * s) * inner ℝ (F (coordinates.symm y)) (G (coordinates.symm y)) +
          ‖G (coordinates.symm y)‖^2 := by
      intro y
      rw [norm_add_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hnn : 0 ≤ ∫ y in Statement.cube,
        ‖s • F (coordinates.symm y) + G (coordinates.symm y)‖^2 :=
      setIntegral_nonneg (by unfold Statement.cube; exact measurableSet_Icc) (fun y _ => sq_nonneg _)
    simp_rw [hexp] at hnn
    have key : (∫ y in Statement.cube, (s * s) * ‖F (coordinates.symm y)‖^2 +
          (2 * s) * inner ℝ (F (coordinates.symm y)) (G (coordinates.symm y)) +
          ‖G (coordinates.symm y)‖^2) = (s * s) * A + (2 * s) * I + B := by
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
      · rfl
      all_goals first | exact iA.const_mul _ | exact iI.const_mul _ | exact iB |
        exact (iA.const_mul _).add (iI.const_mul _)
    rw [key] at hnn
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hI2 : I^2 ≤ A * B := by nlinarith
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt hI2

theorem stepD_J3_l2 (b : Space → Space) (hb : ContDiff ℝ ∞ b) (hp : stepD_Per b) :
    Real.sqrt (Statement.cubeIntegral (fun x => ‖stepD_J3 b x‖^2)) = Statement.sobolevNorm 3 b := by
  obtain ⟨hJ, hpJ⟩ := stepD_J3_smooth b hb hp
  rw [stepD_parseval _ hJ hpJ, stepD_sob_eq]
  congr 1; apply tsum_congr; intro k
  rw [stepD_J3_coef b hb hp, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (lambda_pos k).le 3)]
  ring

                                                                                               
theorem stepD_slice_energy (a b : Space → Space) (ha : ContDiff ℝ ∞ a) (hpa : stepD_Per a)
    (hma : Statement.cubeIntegral a = 0) (hb : ContDiff ℝ ∞ b) (hpb : stepD_Per b)
    (hmb : Statement.cubeIntegral b = 0)
    (hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ a x (EuclideanSpace.single j 1)) j = 0) :
    |Statement.cubeIntegral (fun x => inner ℝ (stepD_J3 (stepD_adv a b) x) (stepD_J3 b x))| ≤
      12 * Statement.sobolevNorm 3 a * (Statement.sobolevNorm 3 b)^2 := by
  have hA := stepD_adv_smooth a b ha hb
  have hpA := stepD_adv_periodic a b hpa hpb
  obtain ⟨hJA, hpJA⟩ := stepD_J3_smooth _ hA hpA
  obtain ⟨hJb, hpJb⟩ := stepD_J3_smooth b hb hpb
  have hB := stepD_adv_smooth a _ ha hJb
  set C : Space → Space := fun x => stepD_J3 (stepD_adv a b) x - stepD_adv a (stepD_J3 b) x
  have hCc : Continuous C := hJA.continuous.sub hB.continuous
  have hsplit : Statement.cubeIntegral (fun x => inner ℝ (stepD_J3 (stepD_adv a b) x) (stepD_J3 b x)) =
      Statement.cubeIntegral (fun x => inner ℝ (C x) (stepD_J3 b x)) +
        Statement.cubeIntegral (fun x => inner ℝ (stepD_adv a (stepD_J3 b) x) (stepD_J3 b x)) := by
    have hi1 := stepD_int (fun x => inner ℝ (C x) (stepD_J3 b x))
      (Continuous.inner (𝕜 := ℝ) hCc hJb.continuous)
    have hi2 := stepD_int (fun x => inner ℝ (stepD_adv a (stepD_J3 b) x) (stepD_J3 b x))
      (Continuous.inner (𝕜 := ℝ) hB.continuous hJb.continuous)
    beta_reduce at hi1 hi2
    unfold Statement.cubeIntegral
    beta_reduce
    rw [← integral_add hi1 hi2]
    congr 1; funext y
    simp only [C, inner_sub_left]; ring
  rw [hsplit, stepD_ibp a _ ha hpa hJb hpJb hdiv, add_zero]
  refine (stepD_cauchy_schwarz C _ hCc hJb.continuous).trans ?_
  rw [stepD_J3_l2 b hb hpb]
  have hc := stepD_slice_commutator a b ha hpa hma hb hpb hmb
  have h3b := stepD_sob_nonneg b 3
  calc Real.sqrt (Statement.cubeIntegral (fun x => ‖C x‖^2)) * Statement.sobolevNorm 3 b
      ≤ (12 * Statement.sobolevNorm 3 a * Statement.sobolevNorm 3 b) * Statement.sobolevNorm 3 b :=
        mul_le_mul_of_nonneg_right hc h3b
    _ = _ := by ring


                                                                                        
                                                                         

section LocalSeries
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

structure stepD_LTower (D : ℕ → Frequency → ℝ → G) : Prop where
  deriv : ∀ j k, ∀ t ∈ times, HasDerivWithinAt (D j k) (D (j+1) k t) times t
  bound : ∀ j p : ℕ, ∀ T : ℝ, ∃ C, ∀ k, ∀ t ∈ Icc (0:ℝ) T, lambda k ^ p * ‖D j k t‖ ≤ C

theorem stepD_LTower.bB {D : ℕ → Frequency → ℝ → G} (hD : stepD_LTower D) (j : ℕ) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ k, ∀ t ∈ Icc (0:ℝ) T, ‖D j k t‖ ≤ C * WeightKernel.B k := by
  obtain ⟨C, hC⟩ := hD.bound j 6 T
  refine ⟨max C 0, le_max_right _ _, fun k t ht => ?_⟩
  have h6 : 0 < lambda k ^ 6 := pow_pos (lambda_pos k) 6
  have h1 : ‖D j k t‖ ≤ max C 0 * (1 / lambda k ^ 6) := by
    rw [mul_one_div, le_div_iff₀ h6]
    have := hC k t ht
    nlinarith [le_max_left C 0]
  exact h1.trans (mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) (le_max_right _ _))

theorem stepD_LTower.contOn {D : ℕ → Frequency → ℝ → G} (hD : stepD_LTower D) (j : ℕ)
    (k : Frequency) : ContinuousOn (D j k) times :=
  fun t ht => (hD.deriv j k t ht).continuousWithinAt

theorem stepD_dTower_ltower {D : ℕ → Frequency → ℝ → G} (hD : stepD_LTower D) :
    stepD_LTower (dTower D) := by
  constructor
  · intro j k t ht
    have h1 := ((ContinuousLinearMap.smulRightL ℝ SpaceTime G
        ((thetaL k).comp (ContinuousLinearMap.fst ℝ Space ℝ))).hasFDerivAt).comp_hasDerivWithinAt t
        ((hD.deriv j k t ht).const_smul Complex.I)
    have h2 := ((ContinuousLinearMap.smulRightL ℝ SpaceTime G
        (ContinuousLinearMap.snd ℝ Space ℝ)).hasFDerivAt).comp_hasDerivWithinAt t
        (hD.deriv (j+1) k t ht)
    exact h1.add h2
  · intro j p T
    obtain ⟨C1, hC1⟩ := hD.bound j (p+1) T
    obtain ⟨C2, hC2⟩ := hD.bound (j+1) p T
    refine ⟨6 * Real.pi * C1 + C2, fun k t ht => ?_⟩
    have hl := (lambda_pos k).le
    have hθ : ‖(thetaL k).comp (ContinuousLinearMap.fst ℝ Space ℝ)‖ ≤ 6 * Real.pi * lambda k :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Space ℝ)).trans
          (norm_thetaL_le k))
    have hs : ‖(ContinuousLinearMap.snd ℝ Space ℝ)‖ ≤ 1 := (ContinuousLinearMap.norm_snd_le ℝ Space ℝ)
    have hn : ‖dTower D j k t‖ ≤ 6 * Real.pi * lambda k * ‖D j k t‖ + ‖D (j+1) k t‖ := by
      unfold dTower
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Complex.norm_I, one_mul]
        exact mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs)
    have h1 := hC1 k t ht
    have h2 := hC2 k t ht
    have hp : 0 ≤ lambda k ^ p := pow_nonneg hl p
    calc lambda k ^ p * ‖dTower D j k t‖
        ≤ lambda k ^ p * (6 * Real.pi * lambda k * ‖D j k t‖ + ‖D (j+1) k t‖) :=
          mul_le_mul_of_nonneg_left hn hp
      _ = 6 * Real.pi * (lambda k ^ (p+1) * ‖D j k t‖) + lambda k ^ p * ‖D (j+1) k t‖ := by ring
      _ ≤ 6 * Real.pi * C1 + C2 := by
          have := Real.pi_pos
          nlinarith

theorem stepD_slab_nhds (z : SpaceTime) (T : ℝ) (hT : z.2 < T) :
    (univ ×ˢ Icc (0:ℝ) T : Set SpaceTime) ∈ 𝓝[domain] z := by
  rw [mem_nhdsWithin]
  refine ⟨univ ×ˢ Iio T, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, hT⟩, ?_⟩
  rintro w ⟨⟨_, hw1⟩, ⟨_, hw2⟩⟩
  exact ⟨mem_univ _, ⟨hw2, le_of_lt hw1⟩⟩

theorem stepD_fseries_continuousOn {D : ℕ → Frequency → ℝ → G} (hD : stepD_LTower D) :
    ContinuousOn (fseries D) domain := by
  intro z hz
  obtain ⟨C, hC0, hC⟩ := hD.bB 0 (z.2 + 1)
  have hS : ContinuousOn (fseries D) (univ ×ˢ Icc (0:ℝ) (z.2+1)) := by
    unfold fseries
    apply continuousOn_tsum (u := fun k => C * WeightKernel.B k)
    · intro k
      have h1 : Continuous fun z : SpaceTime => A2.character k (coordinates z.1) :=
        (A2.character_properties k).2.comp (coordinates.continuous.comp continuous_fst)
      exact h1.continuousOn.smul ((hD.contOn 0 k).comp continuous_snd.continuousOn
        (fun w hw => (mem_Ici.2 hw.2.1)))
    · exact WeightKernel.B_hasSum.summable.mul_left C
    · intro k w hw
      rw [norm_smul, norm_character, one_mul]
      exact hC k w.2 hw.2
  have hzS : z ∈ (univ ×ˢ Icc (0:ℝ) (z.2+1) : Set SpaceTime) :=
    ⟨mem_univ _, ⟨hz.2, by linarith⟩⟩
  exact (hS z hzS).mono_of_mem_nhdsWithin (stepD_slab_nhds z _ (by linarith))

theorem stepD_term_hasFDerivAt {D : ℕ → Frequency → ℝ → G} (hD : stepD_LTower D) (k : Frequency)
    (z : SpaceTime) (hz : 0 < z.2) :
    HasFDerivAt (fun w : SpaceTime => A2.character k (coordinates w.1) • D 0 k w.2)
      (A2.character k (coordinates z.1) • dTower D 0 k z.2) z := by
  have hDt : HasDerivAt (D 0 k) (D 1 k z.2) z.2 :=
    (hD.deriv 0 k z.2 (le_of_lt hz)).hasDerivAt (Ici_mem_nhds hz)
  have hc : HasFDerivAt (fun w : SpaceTime => A2.character k (coordinates w.1))
      ((A2.character k (coordinates z.1) • (Complex.I • (Complex.ofRealCLM.comp (thetaL k)))).comp
        (ContinuousLinearMap.fst ℝ Space ℝ)) z :=
    (character_hasFDerivAt' k z.1).comp z hasFDerivAt_fst
  have hm : HasFDerivAt (fun w : SpaceTime => D 0 k w.2)
      ((ContinuousLinearMap.snd ℝ Space ℝ).smulRight (D 1 k z.2)) z := by
    have := hDt.hasFDerivAt.comp z hasFDerivAt_snd
    convert this using 1
    · ext v; simp
    · ext v <;> simp
  have h := hc.smul hm
  convert h using 1
  ext v
  · simp only [dTower, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply]
    simp only [smul_zero, add_zero, zero_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    rw [← Complex.coe_smul, smul_smul, smul_smul, zero_add]
    congr 1; ring
  · simp [dTower]

theorem stepD_fseries_hasFDerivAt {D : ℕ → Frequency → ℝ → G} (hD : stepD_LTower D)
    (z : SpaceTime) (hz : 0 < z.2) : HasFDerivAt (fseries D) (fseries (dTower D) z) z := by
  set T := z.2 + 1
  obtain ⟨C, hC0, hC⟩ := (stepD_dTower_ltower hD).bB 0 T
  obtain ⟨C', hC0', hC'⟩ := hD.bB 0 T
  set U : Set SpaceTime := univ ×ˢ Ioo (0:ℝ) T
  have hUo : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hUc : Convex ℝ U := convex_univ.prod (convex_Ioo 0 T)
  have hzU : z ∈ U := ⟨mem_univ _, ⟨hz, by simp [T]⟩⟩
  have h := hasFDerivAt_tsum_of_isPreconnected (u := fun k => C * WeightKernel.B k)
    (f := fun k (w : SpaceTime) => A2.character k (coordinates w.1) • D 0 k w.2)
    (f' := fun k (w : SpaceTime) => A2.character k (coordinates w.1) • dTower D 0 k w.2)
    (WeightKernel.B_hasSum.summable.mul_left C) hUo hUc.isPreconnected
    (fun k w hw => stepD_term_hasFDerivAt hD k w hw.2.1)
    (fun k w hw => by
      rw [norm_smul, norm_character, one_mul]
      exact hC k w.2 ⟨le_of_lt hw.2.1, le_of_lt hw.2.2⟩)
    hzU ?_ hzU
  · exact h
  · refine (WeightKernel.B_hasSum.summable.mul_left C').of_norm_bounded ?_
    intro k
    rw [norm_smul, norm_character, one_mul]
    exact hC' k z.2 ⟨le_of_lt hz, by simp [T]⟩

theorem stepD_fseries_hasFDerivWithinAt {D : ℕ → Frequency → ℝ → G} (hD : stepD_LTower D)
    (z : SpaceTime) (hz : z ∈ domain) :
    HasFDerivWithinAt (fseries D) (fseries (dTower D) z) domain z := by
  set T := z.2 + 1
  have hT : 0 < T := by have := hz.2; simp only [mem_Ici] at this; simp only [T]; linarith
  set U : Set SpaceTime := univ ×ˢ Ioo (0:ℝ) T
  have hUo : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hUc : Convex ℝ U := convex_univ.prod (convex_Ioo 0 T)
  have hUd : U ⊆ domain := fun w hw => ⟨mem_univ _, mem_Ici.2 (le_of_lt hw.2.1)⟩
  have hcl : closure U = univ ×ˢ Icc (0:ℝ) T := by
    simp only [U]; rw [closure_prod_eq, closure_univ, closure_Ioo (ne_of_lt hT)]
  have hdiff : DifferentiableOn ℝ (fseries D) U :=
    fun w hw => (stepD_fseries_hasFDerivAt hD w hw.2.1).differentiableAt.differentiableWithinAt
  have hcont : ∀ y ∈ closure U, ContinuousWithinAt (fseries D) U y := by
    intro y hy
    rw [hcl] at hy
    exact ((stepD_fseries_continuousOn hD) y ⟨mem_univ _, mem_Ici.2 hy.2.1⟩).mono hUd
  have hzc : z ∈ closure U := by
    rw [hcl]; exact ⟨mem_univ _, ⟨hz.2, by simp [T]⟩⟩
  have h1 : ContinuousWithinAt (fseries (dTower D)) U z :=
    ((stepD_fseries_continuousOn (stepD_dTower_ltower hD)) z hz).mono hUd
  have htend : Tendsto (fun y => fderiv ℝ (fseries D) y) (𝓝[U] z) (𝓝 (fseries (dTower D) z)) := by
    refine h1.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (stepD_fseries_hasFDerivAt hD w hw.2.1).fderiv.symm
  have h2 := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hUc hUo hcont htend
  rw [hcl] at h2
  exact h2.mono_of_mem_nhdsWithin (stepD_slab_nhds z T (by simp [T]))

theorem stepD_fseries_differentiableOn {D : ℕ → Frequency → ℝ → G} (hD : stepD_LTower D) :
    DifferentiableOn ℝ (fseries D) domain :=
  fun z hz => (stepD_fseries_hasFDerivWithinAt hD z hz).differentiableWithinAt

end LocalSeries


                                                                                       

theorem stepD_partial_periodic (i : Fin 3) (f : Velocity) (hf : ContDiffOn ℝ ∞ f domain)
    (hp : Statement.Periodic f) : Statement.Periodic (Statement.«partial» i f) := by
  intro z hz j
  have hSa : ∀ w ∈ domain, w + (EuclideanSpace.single j 1, (0:ℝ)) ∈ domain := by
    intro w hw; exact ⟨mem_univ _, by simpa using hw.2⟩
  have hpp : ∀ w ∈ domain, f (w + (EuclideanSpace.single j 1, (0:ℝ))) = f w := by
    intro w hw
    have he : w + (EuclideanSpace.single j 1, (0:ℝ)) = (w.1 + EuclideanSpace.single j 1, w.2) := by
      ext <;> simp
    rw [he]; exact hp w hw j
  have := fderivWithin_periodic domain domain_unique _ hSa f (hf.differentiableOn (by simp)) hpp z hz
  unfold Statement.«partial» Statement.derivative
  have he : (z.1 + EuclideanSpace.single j 1, z.2) = z + (EuclideanSpace.single j 1, (0:ℝ)) := by
    ext <;> simp
  rw [he, this]

theorem stepD_iter_partial_periodic (i : Fin 3) : ∀ n : ℕ, ∀ G : SpaceTime → Space,
    ContDiffOn ℝ ∞ G domain → Statement.Periodic G →
      Statement.Periodic ((Statement.«partial» i)^[n] G) := by
  intro n
  induction n with
  | zero => intro G _ h; exact h
  | succ n ih =>
    intro G hG hp
    rw [Function.iterate_succ_apply']
    exact stepD_partial_periodic i _ (iterate_partial_smooth i n G hG) (ih G hG hp)

theorem stepD_sup (F : SpaceTime → Space) (hF : ContinuousOn F domain)
    (hp : Statement.Periodic F) (T : ℝ) :
    ∃ ρ, ∀ x : Space, ∀ t ∈ Icc (0:ℝ) T, ‖F (x,t)‖ ≤ ρ := by
  set K : Set SpaceTime := (coordinates.symm '' Icc (0 : Coords) 1) ×ˢ Icc (0:ℝ) T
  have hK : IsCompact K := (isCompact_Icc.image coordinates.symm.continuous).prod isCompact_Icc
  have hKd : K ⊆ domain := fun w hw => ⟨mem_univ _, mem_Ici.2 hw.2.1⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.mono hKd)
  refine ⟨C, fun x t ht => ?_⟩
  set y := coordinates x
  set n : Fin 3 → ℤ := fun j => ⌊y j⌋
  set y' : Coords := fun j => y j - (n j : ℝ)
  have hy' : y' ∈ Icc (0 : Coords) 1 := by
    constructor
    · intro j; simp only [y', n, Pi.zero_apply]; linarith [Int.floor_le (y j)]
    · intro j; simp only [y', n, Pi.one_apply]; linarith [Int.lt_floor_add_one (y j)]
  set G' : Coords → Space := fun q => F (coordinates.symm q, t)
  have hG' : ∀ q j, G' (q + Pi.single j 1) = G' q := by
    intro q j
    simp only [G']
    rw [coords_symm_add_single]
    exact hp (coordinates.symm q, t) ⟨mem_univ _, mem_Ici.2 ht.1⟩ j
  have he := int_periodic G' hG' y' n
  have hyy : (y' + fun j => (n j : ℝ)) = y := by funext j; simp [y']
  rw [hyy] at he
  have hx : F (x,t) = G' y' := by
    rw [← he]; simp only [G', y, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx]
  exact hC _ ⟨⟨y', hy', rfl⟩, ht⟩

                                       
def stepD_vT (v : Velocity) : ℕ → Frequency → ℝ → CSpace := fun j k t =>
  ((lambda k ^ 3 : ℝ) : ℂ) • Statement.fourierCoefficient (fun x => Gj v j (x,t)) k

theorem stepD_vT_ltower (v : Velocity) (hs : ContDiffOn ℝ ∞ v domain)
    (hp : Statement.Periodic v) : stepD_LTower (stepD_vT v) := by
  constructor
  · intro j k t ht
    have h := coef_hasDerivWithinAt (Gj v j) (Gj_smooth v hs j) k t ht
    have he : Statement.timePartial (Gj v j) = Gj v (j+1) := by
      unfold Gj; rw [Function.iterate_succ_apply']
    rw [he] at h
    exact h.const_smul (((lambda k ^ 3 : ℝ) : ℂ))
  · intro j p T
    set G := Gj v j
    have hG := Gj_smooth v hs j
    have hpG := Gj_periodic v hs hp j
    set N := p + 1
    obtain ⟨ρ0, hρ0⟩ := stepD_sup G (hG.continuousOn) hpG T
    choose ρ hρ using fun i : Fin 3 => stepD_sup ((Statement.«partial» i)^[2*N+2] G)
      ((iterate_partial_smooth i _ G hG).continuousOn)
      (stepD_iter_partial_periodic i _ G hG hpG) T
    set K := |ρ0| + ∑ i, |ρ i|
    have hsK : ∀ i, |ρ i| ≤ ∑ l, |ρ l| := fun i =>
      Finset.single_le_sum (f := fun l => |ρ l|) (fun l _ => abs_nonneg _) (Finset.mem_univ i)
    have hs0 : 0 ≤ ∑ l, |ρ l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
    refine ⟨4^(N+1) * (4 * K), fun k t ht => ?_⟩
    have htt : t ∈ times := mem_Ici.2 ht.1
    have h0 : ∀ x, ‖G (x,t) - 0‖ ≤ K := by
      intro x; rw [sub_zero]
      have := hρ0 x t ht; have := le_abs_self ρ0; linarith
    have hN : ∀ i x, ‖(Statement.«partial» i)^[2*N+2] G (x,t)‖ ≤ K := by
      intro i x
      have := hρ i x t ht; have := le_abs_self (ρ i); have := hsK i; linarith [abs_nonneg ρ0]
    have hdec := slice_coeff_decay G hG hpG N t htt 0 K h0 hN k
    simp only [sub_zero] at hdec
    have hl := one_le_lambda' k
    have hlp : lambda k ^ (p+3) ≤ lambda k ^ (2*(N+1)) := pow_le_pow_right₀ hl (by omega)
    calc lambda k ^ p * ‖stepD_vT v j k t‖
        = lambda k ^ (p+3) * ‖Statement.fourierCoefficient (fun x => G (x,t)) k‖ := by
          simp only [stepD_vT, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (lambda_pos k).le 3), G]
          ring
      _ ≤ lambda k ^ (2*(N+1)) * ‖Statement.fourierCoefficient (fun x => G (x,t)) k‖ :=
          mul_le_mul_of_nonneg_right hlp (norm_nonneg _)
      _ ≤ _ := hdec

theorem stepD_J3_differentiableOn (v : Velocity) (hs : ContDiffOn ℝ ∞ v domain)
    (hp : Statement.Periodic v) : DifferentiableOn ℝ (J3 v) domain := by
  have heq : J3 v = fun z => realifyCLM (fseries (stepD_vT v) z) := funext (fun z => rfl)
  rw [heq]
  exact realifyCLM.differentiable.comp_differentiableOn
    (stepD_fseries_differentiableOn (stepD_vT_ltower v hs hp))

                                                                                             
theorem stepD_physical_transport_estimates (u v : Velocity) (hu : GlobalForce u) (hv : GlobalForce v)
    (hd : ∀ z ∈ domain, Statement.divergence u z = 0) : ∀ t ∈ times,
    l2norm (commutator u v) t ≤ 12 * hnorm 3 u t * hnorm 3 v t ∧
      hnorm 3 (advection u v) t ≤ 8 * hnorm 3 u t * hnorm 4 v t ∧
      |Statement.cubeIntegral (fun x => inner ℝ (J3 (advection u v) (x,t)) (J3 v (x,t)))| ≤
        12 * hnorm 3 u t * (hnorm 3 v t)^2 := by
  intro t ht
  set a : Space → Space := fun y => u (y,t)
  set b : Space → Space := fun y => v (y,t)
  have hmem : ∀ y : Space, (y,t) ∈ domain := fun y => ⟨mem_univ _, ht⟩
  have hus : ContDiffOn ℝ ∞ u domain := hu.smooth
  have hvs : ContDiffOn ℝ ∞ v domain := hv.smooth
  have ha : ContDiff ℝ ∞ a := hus.comp_contDiff (contDiff_id.prodMk contDiff_const) hmem
  have hb : ContDiff ℝ ∞ b := hvs.comp_contDiff (contDiff_id.prodMk contDiff_const) hmem
  have hpa : stepD_Per a := fun x j => hu.periodic (x,t) (hmem x) j
  have hpb : stepD_Per b := fun x j => hv.periodic (x,t) (hmem x) j
  have hma : Statement.cubeIntegral a = 0 := hu.mean_zero t ht
  have hmb : Statement.cubeIntegral b = 0 := hv.mean_zero t ht
  have hud : DifferentiableOn ℝ u domain := hus.differentiableOn (by simp)
  have hvd : DifferentiableOn ℝ v domain := hvs.differentiableOn (by simp)
  have hJd := stepD_J3_differentiableOn v hvs hv.periodic
  have hadv : ∀ x, advection u v (x,t) = stepD_adv a b x := by
    intro x
    unfold advection Statement.derivative stepD_adv
    rw [domain_slice_fderiv v hvd t ht x]
  have hadvJ : ∀ x, advection u (J3 v) (x,t) = stepD_adv a (stepD_J3 b) x := by
    intro x
    unfold advection Statement.derivative stepD_adv
    have hJe : stepD_J3 b = fun y => J3 v (y,t) := rfl
    rw [hJe, domain_slice_fderiv (J3 v) hJd t ht x]
  have hJadv : ∀ x, J3 (advection u v) (x,t) = stepD_J3 (stepD_adv a b) x := by
    intro x
    rw [stepD_J3_eq]
    congr 1
    funext y; exact hadv y
  have hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ a x (EuclideanSpace.single j 1)) j = 0 := by
    intro x
    have h := hd (x,t) (hmem x)
    unfold Statement.divergence Statement.«partial» Statement.derivative at h
    rw [← h]
    apply Finset.sum_congr rfl; intro j _
    rw [domain_slice_fderiv u hud t ht x]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hC : (fun x => ‖commutator u v (x,t)‖^2) =
        fun x => ‖stepD_J3 (stepD_adv a b) x - stepD_adv a (stepD_J3 b) x‖^2 := by
      funext x; simp only [commutator]; rw [hJadv x, hadvJ x]
    unfold l2norm
    rw [hC]
    exact stepD_slice_commutator a b ha hpa hma hb hpb hmb
  · have hA : (fun x => advection u v (x,t)) = stepD_adv a b := funext hadv
    unfold hnorm
    rw [hA]
    exact stepD_slice_transport a b ha hpa hma hb hpb hmb
  · have hI : (fun x => inner ℝ (J3 (advection u v) (x,t)) (J3 v (x,t))) =
        fun x => inner ℝ (stepD_J3 (stepD_adv a b) x) (stepD_J3 b x) := by
      funext x; rw [hJadv x]; rfl
    rw [hI]
    exact stepD_slice_energy a b ha hpa hma hb hpb hmb hdiv

end JustCheckin.A3
