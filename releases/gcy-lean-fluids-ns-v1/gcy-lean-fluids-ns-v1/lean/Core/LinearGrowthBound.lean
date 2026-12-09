import LinearGrowthInequality

/- Linear-growth part (28 Oct 2026). GCY.
   The weight's bracket: with psi = c^2 w, w = exp(-lambda(1+r^2)), lambda in [1,2] and
   K = 24M + 8M^2/nu + 96nu, the bound of the source is at most zero away from the cutoff
   zone and at most A R^3 exp(-R^2) inside it. Pure real-number algebra. -/
set_option autoImplicit false
noncomputable section

namespace OriginalWording.LinearGrowth

/-- The step constant. -/
def Kc (M ν : ℝ) : ℝ := 24 * M + 8 * M ^ 2 / ν + 96 * ν

theorem Kc_pos {M ν : ℝ} (hM : 0 ≤ M) (hν : 0 < ν) : 0 < Kc M ν := by
  unfold Kc; positivity

/-- The zone constant. -/
def Ac (M ν C : ℝ) : ℝ := 64 * M ^ 2 * C * (24 * M + 24 * ν * C)

theorem bracket_nonpos {M ν r l : ℝ} (hM : 0 ≤ M) (hν : 0 < ν) (hr : 0 ≤ r)
    (hl1 : 1 ≤ l) (hl2 : l ≤ 2) :
    -(Kc M ν * (1 + r ^ 2)) + 6 * l * r * (M * (2 + r)) + (M * (2 + r)) ^ 2 / ν +
      24 * ν * l ^ 2 * r ^ 2 ≤ 0 := by
  have e1 : 6 * l * r * (M * (2 + r)) ≤ 24 * M * (1 + r ^ 2) := by
    have h1 : l * r * (2 + r) ≤ 2 * r * (2 + r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 hr) (by positivity)
    have h2 : 2 * r * (2 + r) ≤ 4 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
    nlinarith
  have e2 : (M * (2 + r)) ^ 2 / ν ≤ 8 * M ^ 2 / ν * (1 + r ^ 2) := by
    have h : (2 + r) ^ 2 ≤ 8 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hν, mul_pow]
    nlinarith [sq_nonneg M]
  have e3 : 24 * ν * l ^ 2 * r ^ 2 ≤ 96 * ν * (1 + r ^ 2) := by
    have : l ^ 2 ≤ 4 := by nlinarith
    have : l ^ 2 * r ^ 2 ≤ 4 * (1 + r ^ 2) := by nlinarith [sq_nonneg r]
    nlinarith
  unfold Kc
  nlinarith [e1, e2, e3]

/-- THE WEIGHT BOUND (real numbers). `nd`, `na`, `nb` are the sizes of the defect, `a`, `b`;
`c` the cutoff, `w` the Gaussian factor, `g` the size of the cutoff's gradient, `nG` the size
of the weight's gradient. -/
theorem weight_bound {M ν r l c w g C R na nb nd nG : ℝ} (hM : 0 ≤ M) (hν : 0 < ν) (hr : 0 ≤ r)
    (hl1 : 1 ≤ l) (hl2 : l ≤ 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw0 : 0 ≤ w)
    (hwR : R ≤ r → w ≤ Real.exp (-(R ^ 2))) (hg0 : 0 ≤ g) (hgC : g ≤ C)
    (hgz : g ≠ 0 → R ≤ r ∧ r ≤ 2 * R) (hR : 1 ≤ R)
    (hna : na ≤ M * (2 + r)) (hnb0 : 0 ≤ nb) (hnb : nb ≤ M * (2 + r)) (hnd0 : 0 ≤ nd)
    (hnd : nd ≤ 2 * (M * (2 + r))) (hnG : nG ≤ 2 * c * w * g + 2 * l * c ^ 2 * w * r)
    (hna0 : 0 ≤ na) :
    nd ^ 2 * (-(Kc M ν * (1 + r ^ 2)) * (c ^ 2 * w) + nG * (na + 2 * nb) +
        c ^ 2 * w * nb ^ 2 / ν + 3 * ν * (8 * w * (g ^ 2 + l ^ 2 * c ^ 2 * r ^ 2))) ≤
      if r ≤ 2 * R then Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) else 0 := by
  obtain ⟨L, hL⟩ : ∃ L, L = M * (2 + r) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hB := bracket_nonpos hM hν hr hl1 hl2
  rw [← hL] at hB hna hnb hnd
  -- the source bracket splits into the Gaussian part and the zone part
  have hsplit : -(Kc M ν * (1 + r ^ 2)) * (c ^ 2 * w) + nG * (na + 2 * nb) +
        c ^ 2 * w * nb ^ 2 / ν + 3 * ν * (8 * w * (g ^ 2 + l ^ 2 * c ^ 2 * r ^ 2)) ≤
      c ^ 2 * w * (-(Kc M ν * (1 + r ^ 2)) + 6 * l * r * L + L ^ 2 / ν +
        24 * ν * l ^ 2 * r ^ 2) + w * g * (6 * c * L + 24 * ν * g) := by
    have h1 : nG * (na + 2 * nb) ≤ (2 * c * w * g + 2 * l * c ^ 2 * w * r) * (3 * L) := by
      have hn : 0 ≤ na + 2 * nb := by positivity
      have hn3 : na + 2 * nb ≤ 3 * L := by linarith
      have hS : 0 ≤ 2 * c * w * g + 2 * l * c ^ 2 * w * r := by positivity
      calc nG * (na + 2 * nb) ≤ (2 * c * w * g + 2 * l * c ^ 2 * w * r) * (na + 2 * nb) :=
            mul_le_mul_of_nonneg_right hnG hn
        _ ≤ _ := mul_le_mul_of_nonneg_left hn3 hS
    have h2 : c ^ 2 * w * nb ^ 2 / ν ≤ c ^ 2 * w * L ^ 2 / ν := by
      have : nb ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hnb0 hnb 2
      have hcw : 0 ≤ c ^ 2 * w := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hcw) hν.le
    have h3 : c ^ 2 * w * L ^ 2 / ν = c ^ 2 * w * (L ^ 2 / ν) := by ring
    rw [h3] at h2
    nlinarith [h1, h2]
  have hzone : 0 ≤ w * g * (6 * c * L + 24 * ν * g) := by positivity
  have hgauss : c ^ 2 * w * (-(Kc M ν * (1 + r ^ 2)) + 6 * l * r * L + L ^ 2 / ν +
        24 * ν * l ^ 2 * r ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hB
  have hnd2 : 0 ≤ nd ^ 2 := sq_nonneg _
  have step1 : nd ^ 2 * (-(Kc M ν * (1 + r ^ 2)) * (c ^ 2 * w) + nG * (na + 2 * nb) +
        c ^ 2 * w * nb ^ 2 / ν + 3 * ν * (8 * w * (g ^ 2 + l ^ 2 * c ^ 2 * r ^ 2))) ≤
      nd ^ 2 * (w * g * (6 * c * L + 24 * ν * g)) := by
    apply mul_le_mul_of_nonneg_left _ hnd2
    linarith
  by_cases hg : g = 0
  · have : nd ^ 2 * (w * g * (6 * c * L + 24 * ν * g)) = 0 := by rw [hg]; ring
    rw [this] at step1
    split_ifs
    · have : 0 ≤ Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) := by
        unfold Ac
        have hC : 0 ≤ C := hg0.trans hgC
        positivity
      linarith
    · exact step1
  · obtain ⟨hRr, hr2R⟩ := hgz hg
    rw [if_pos hr2R]
    have hwe := hwR hRr
    have hC : 0 ≤ C := hg0.trans hgC
    have hL4 : L ≤ 4 * M * R := by
      have h2 : 2 + r ≤ 4 * R := by linarith
      have := mul_le_mul_of_nonneg_left h2 hM
      rw [hL]; linarith
    have hnd4 : nd ^ 2 ≤ 64 * M ^ 2 * R ^ 2 := by
      have : nd ≤ 8 * M * R := by linarith
      have := pow_le_pow_left₀ hnd0 this 2
      have e : (8 * M * R) ^ 2 = 64 * M ^ 2 * R ^ 2 := by ring
      linarith
    have hz : w * g * (6 * c * L + 24 * ν * g) ≤
        Real.exp (-(R ^ 2)) * C * (24 * M * R + 24 * ν * C) := by
      have i1 : 6 * c * L + 24 * ν * g ≤ 24 * M * R + 24 * ν * C := by
        have h1 : c * L ≤ L := mul_le_of_le_one_left hL0 hc1
        have h2 : ν * g ≤ ν * C := mul_le_mul_of_nonneg_left hgC hν.le
        linarith
      have i2 : w * g ≤ Real.exp (-(R ^ 2)) * C := mul_le_mul hwe hgC hg0 (by positivity)
      have i3 : 0 ≤ 6 * c * L + 24 * ν * g := by positivity
      calc w * g * (6 * c * L + 24 * ν * g) ≤ Real.exp (-(R ^ 2)) * C * (6 * c * L + 24 * ν * g) :=
            mul_le_mul_of_nonneg_right i2 i3
        _ ≤ _ := mul_le_mul_of_nonneg_left i1 (by positivity)
    have hfin : nd ^ 2 * (w * g * (6 * c * L + 24 * ν * g)) ≤
        64 * M ^ 2 * R ^ 2 * (Real.exp (-(R ^ 2)) * C * (24 * M * R + 24 * ν * C)) :=
      mul_le_mul hnd4 hz hzone (by positivity)
    have hR3 : 64 * M ^ 2 * R ^ 2 * (Real.exp (-(R ^ 2)) * C * (24 * M * R + 24 * ν * C)) ≤
        Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) := by
      unfold Ac
      have hE : 0 ≤ Real.exp (-(R ^ 2)) := (Real.exp_pos _).le
      have hR2 : R ^ 2 ≤ R ^ 3 := by nlinarith
      have : 64 * M ^ 2 * R ^ 2 * (Real.exp (-(R ^ 2)) * C * (24 * M * R + 24 * ν * C)) =
          (64 * M ^ 2 * C * Real.exp (-(R ^ 2))) * (24 * M * R ^ 3 + 24 * ν * C * R ^ 2) := by ring
      rw [this]
      have : (64 * M ^ 2 * C * (24 * M + 24 * ν * C)) * R ^ 3 * Real.exp (-(R ^ 2)) =
          (64 * M ^ 2 * C * Real.exp (-(R ^ 2))) * (24 * M * R ^ 3 + 24 * ν * C * R ^ 3) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 24 * ν * C * R ^ 2 ≤ 24 * ν * C * R ^ 3 :=
        mul_le_mul_of_nonneg_left hR2 (by positivity)
      linarith
    linarith

/-- The gradient-square bound `‖G‖² ≤ ψ Θ` from the gradient-size bound. -/
theorem grad_sq_le {c w g l r nG : ℝ} (hc0 : 0 ≤ c) (hw0 : 0 ≤ w) (hg0 : 0 ≤ g) (hl : 0 ≤ l)
    (hr : 0 ≤ r) (hnG0 : 0 ≤ nG) (hnG : nG ≤ 2 * c * w * g + 2 * l * c ^ 2 * w * r) :
    nG ^ 2 ≤ c ^ 2 * w * (8 * w * (g ^ 2 + l ^ 2 * c ^ 2 * r ^ 2)) := by
  have h1 : nG ^ 2 ≤ (2 * c * w * g + 2 * l * c ^ 2 * w * r) ^ 2 := pow_le_pow_left₀ hnG0 hnG 2
  have h2 : (2 * c * w * g + 2 * l * c ^ 2 * w * r) ^ 2 ≤
      c ^ 2 * w * (8 * w * (g ^ 2 + l ^ 2 * c ^ 2 * r ^ 2)) := by
    have : 0 ≤ (2 * c * w * g - 2 * l * c ^ 2 * w * r) ^ 2 := sq_nonneg _
    nlinarith
  linarith

end OriginalWording.LinearGrowth
