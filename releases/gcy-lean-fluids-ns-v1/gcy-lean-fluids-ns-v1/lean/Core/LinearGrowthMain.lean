import LinearGrowthStep

/- Linear-growth part (28 Oct 2026). GCY.
   The steps cover the slab [0, T]; and the book's class (iii-a), read through
   `NSClose.defect_system`, gives the defect system in ordinary derivatives. Result: a class
   (iii-a) solution with at most linear growth on [0, T] repeats on [0, T]. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace OriginalWording.LinearGrowth
open JustCheckin

/-- The defect stays zero on the whole slab. -/
theorem defect_zero_slab {ν M T : ℝ} {δ a b : SpaceTime → Space} (hν : 0 < ν) (hM : 0 ≤ M)
    (h : DefectData ν δ a b) (hδc : ContinuousOn δ domain) (hg : Growth M T δ a b)
    (hinit : ∀ x : Space, δ (x, 0) = 0) :
    ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x : Space, δ (x, t) = 0 := by
  set K := Kc M ν
  have hK : 0 < K := Kc_pos hM hν
  have hn : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ T → t ≤ n / K → ∀ x : Space, δ (x, t) = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht0 _ htn x
      have : t = 0 := le_antisymm (by simpa using htn) ht0
      rw [this]; exact hinit x
    | succ n ih =>
      intro t ht0 htT htn x
      by_cases hle : t ≤ n / K
      · exact ih t ht0 htT hle x
      · push_neg at hle
        have hn0 : (0 : ℝ) ≤ n / K := by positivity
        refine defect_step hν hM h hδc hg hn0
          (ih (n / K) hn0 (le_trans hle.le htT) le_rfl) hle.le ?_ htT x
        have : ((n + 1 : ℕ) : ℝ) / K = n / K + 1 / K := by push_cast; ring
        linarith [this ▸ htn]
  intro t ht0 htT x
  refine hn ⌈t * K⌉₊ t ht0 htT ?_ x
  rw [le_div_iff₀ hK]
  exact Nat.le_ceil _

/-- The book's class (iii-a) gives the defect system in ordinary derivatives. -/
theorem defectData_of_literal (ν : ℝ) (f u : Velocity) (p : Pressure)
    (hf : Statement.Periodic f) (h : NSClose.LiteralSolution ν f u p) (j : Fin 3) :
    DefectData ν (NSClose.defect j u) (NSClose.shift j u) u := by
  have hS := NSClose.smooth_shift j u h.velocity_smooth
  have hU := h.velocity_smooth
  obtain ⟨heqn, hdiv, -⟩ := NSClose.defect_system ν f u p hf h j
  have hsl := NSClose.shift_literal ν f u p hf h j
  refine ⟨(hS.sub hU).mono P_subset, hS.mono P_subset, hU.mono P_subset, ?_, ?_, ?_⟩
  · intro z hz
    have := heqn z (P_subset hz)
    rw [timePartial_eq _ hz, derivative_eq _ hz, derivative_eq _ hz, laplacian_eq _ hz,
      fderiv_spatial, fderiv_spatial] at this
    exact this
  · intro z hz
    have := hdiv z (P_subset hz)
    rw [divergence_eq _ hz] at this
    exact this
  · intro z hz
    have := hsl.incompressible z (P_subset hz)
    rw [divergence_eq _ hz] at this
    exact this

/-- THE LINEAR-GROWTH REPETITION THEOREM, in the book's own definitions. -/
theorem repetition (ν : ℝ) (f u : Velocity) (p : Pressure) (hν : 0 < ν)
    (hf : Statement.Periodic f) (h : NSClose.LiteralSolution ν f u p) (M T : ℝ) (_hT : 0 ≤ T)
    (hb : ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ T → ‖u z‖ ≤ M * (1 + ‖z.1‖)) :
    ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ T → ∀ j : Fin 3,
      u (z.1 + EuclideanSpace.single j 1, z.2) = u z := by
  intro z hz0 hzT j
  have hM : 0 ≤ M := by
    have := hb (0, 0) le_rfl (le_trans hz0 hzT)
    simp only [norm_zero, add_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hshift : ∀ w : SpaceTime, NSClose.shift j u w = u (w.1 + EuclideanSpace.single j 1, w.2) :=
    fun w => by simp only [NSClose.shift, NSClose.add_dir]
  have hga : ∀ w : SpaceTime, 0 ≤ w.2 → w.2 ≤ T → ‖NSClose.shift j u w‖ ≤ M * (2 + ‖w.1‖) := by
    intro w h0 h1
    rw [hshift]
    have h2 := hb (w.1 + EuclideanSpace.single j 1, w.2) h0 h1
    have h3 : ‖w.1 + EuclideanSpace.single j (1 : ℝ)‖ ≤ ‖w.1‖ + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [EuclideanSpace.norm_single, norm_one]
    have h4 : M * (1 + ‖w.1 + EuclideanSpace.single j (1 : ℝ)‖) ≤ M * (2 + ‖w.1‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hM
    exact h2.trans h4
  have hgb : ∀ w : SpaceTime, 0 ≤ w.2 → w.2 ≤ T → ‖u w‖ ≤ M * (2 + ‖w.1‖) := by
    intro w h0 h1
    have h4 : M * (1 + ‖w.1‖) ≤ M * (2 + ‖w.1‖) := mul_le_mul_of_nonneg_left (by linarith) hM
    exact (hb w h0 h1).trans h4
  have hg : Growth M T (NSClose.defect j u) (NSClose.shift j u) u := by
    refine ⟨hga, hgb, ?_⟩
    intro w h0 h1
    simp only [NSClose.defect]
    refine (norm_sub_le _ _).trans ?_
    linarith [hga w h0 h1, hgb w h0 h1]
  have hδc : ContinuousOn (NSClose.defect j u) domain :=
    ((NSClose.smooth_shift j u h.velocity_smooth).sub h.velocity_smooth).continuousOn
  have hinit : ∀ x : Space, NSClose.defect j u (x, 0) = 0 :=
    (NSClose.defect_system ν f u p hf h j).2.2
  have hz := defect_zero_slab hν hM (defectData_of_literal ν f u p hf h j) hδc hg hinit
    z.2 hz0 hzT z.1
  simp only [NSClose.defect, sub_eq_zero] at hz
  rw [hshift] at hz
  exact hz

end OriginalWording.LinearGrowth

#print axioms OriginalWording.LinearGrowth.repetition
