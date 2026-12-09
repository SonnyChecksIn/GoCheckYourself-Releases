import LinearGrowthIdentity

/- Linear-growth part (28 Oct 2026). GCY.
   The pointwise bound on the source: Young's inequality per direction, so that the viscous
   term absorbs every derivative of the defect, and only the sizes of `a`, `b`, the defect and
   the weight's derivatives remain. Pure algebra on vectors of `R^3`. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace

namespace OriginalWording.LinearGrowth
open JustCheckin

theorem young_one {g d f ψ Θ : ℝ} (hψ : 0 ≤ ψ) (hΘ : 0 ≤ Θ) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hg : g ^ 2 ≤ ψ * Θ) : 2 * |g| * d * f ≤ ψ * f ^ 2 + Θ * d ^ 2 := by
  rcases hψ.eq_or_lt with h0 | hpos
  · subst h0
    have hg0 : g = 0 := by nlinarith [sq_nonneg g]
    simp only [hg0, abs_zero, mul_zero, zero_mul, zero_add]
    positivity
  · have hgg : |g| ^ 2 = g ^ 2 := sq_abs g
    have key : ψ * (ψ * f ^ 2 + Θ * d ^ 2 - 2 * |g| * d * f) =
        (ψ * f - |g| * d) ^ 2 + (ψ * Θ - |g| ^ 2) * d ^ 2 := by ring
    have h1 : 0 ≤ ψ * (ψ * f ^ 2 + Θ * d ^ 2 - 2 * |g| * d * f) := by
      rw [key, hgg]
      have : 0 ≤ ψ * Θ - g ^ 2 := by linarith
      positivity
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hpos (by linarith : ψ * f ^ 2 + Θ * d ^ 2 - 2 * |g| * d * f < 0)
    linarith

theorem young_two {ν ψ c f B : ℝ} (hν : 0 < ν) (hψ : 0 ≤ ψ) :
    2 * ψ * |c| * f * B ≤ ν * ψ * f ^ 2 + ψ * c ^ 2 * B ^ 2 / ν := by
  have h1 : 0 ≤ (ν * f - |c| * B) ^ 2 / ν := by positivity
  have h2 : (ν * f - |c| * B) ^ 2 / ν = ν * f ^ 2 + c ^ 2 * B ^ 2 / ν - 2 * |c| * f * B := by
    have hcc : |c| ^ 2 = c ^ 2 := sq_abs c
    field_simp
    rw [← hcc]
    ring
  rw [h2] at h1
  have h3 := mul_nonneg hψ h1
  have h4 : ψ * (ν * f ^ 2 + c ^ 2 * B ^ 2 / ν - 2 * |c| * f * B) =
      ν * ψ * f ^ 2 + ψ * c ^ 2 * B ^ 2 / ν - 2 * ψ * |c| * f * B := by ring
  linarith

theorem inner_eq_sum3 (x y : Space) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem norm_sq_eq_sum3 (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem coord_sq_le (x : Space) (k : Fin 3) : x k ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := PiLp.norm_apply_le x k
  rw [Real.norm_eq_abs] at h
  have := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs] at this

/-- Per direction: the viscous term absorbs the two terms that carry a derivative of the
defect. -/
theorem per_direction {ν ψ Θ : ℝ} (hν : 0 < ν) (hψ : 0 ≤ ψ) (hΘ : 0 ≤ Θ)
    (G δ b Dk : Space) (k : Fin 3) (hG : ‖G‖ ^ 2 ≤ ψ * Θ) :
    -(2 * ν * (G k * ⟪δ, Dk⟫_ℝ)) + (2 * ψ * (δ k * ⟪Dk, b⟫_ℝ) - 2 * ν * ψ * ⟪Dk, Dk⟫_ℝ) ≤
      ν * Θ * ‖δ‖ ^ 2 + ψ * δ k ^ 2 * ‖b‖ ^ 2 / ν := by
  have hGk : G k ^ 2 ≤ ψ * Θ := (coord_sq_le G k).trans hG
  have hY1 := young_one hψ hΘ (norm_nonneg δ) (norm_nonneg Dk) hGk
  have hY2 := young_two (c := δ k) (f := ‖Dk‖) (B := ‖b‖) hν hψ
  have hDD : ⟪Dk, Dk⟫_ℝ = ‖Dk‖ ^ 2 := real_inner_self_eq_norm_sq Dk
  have hi1 : -(G k * ⟪δ, Dk⟫_ℝ) ≤ |G k| * (‖δ‖ * ‖Dk‖) := by
    have := abs_real_inner_le_norm δ Dk
    have h2 : |G k * ⟪δ, Dk⟫_ℝ| ≤ |G k| * (‖δ‖ * ‖Dk‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    linarith [neg_abs_le (G k * ⟪δ, Dk⟫_ℝ), le_abs_self (-(G k * ⟪δ, Dk⟫_ℝ)), abs_neg (G k * ⟪δ, Dk⟫_ℝ)]
  have hi2 : δ k * ⟪Dk, b⟫_ℝ ≤ |δ k| * (‖Dk‖ * ‖b‖) := by
    have := abs_real_inner_le_norm Dk b
    have h2 : |δ k * ⟪Dk, b⟫_ℝ| ≤ |δ k| * (‖Dk‖ * ‖b‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    linarith [le_abs_self (δ k * ⟪Dk, b⟫_ℝ)]
  have hψi2 : 2 * ψ * (δ k * ⟪Dk, b⟫_ℝ) ≤ 2 * ψ * (|δ k| * (‖Dk‖ * ‖b‖)) :=
    mul_le_mul_of_nonneg_left hi2 (by positivity)
  have hνi1 : 2 * ν * -(G k * ⟪δ, Dk⟫_ℝ) ≤ 2 * ν * (|G k| * (‖δ‖ * ‖Dk‖)) :=
    mul_le_mul_of_nonneg_left hi1 (by positivity)
  rw [hDD]
  nlinarith [hY1, hY2, hψi2, hνi1, hν]

/-- THE POINTWISE BOUND ON THE SOURCE. With `G` the spatial gradient of the weight `ψ`,
`Tψ` its time derivative, and `‖G‖² ≤ ψ Θ`:
`source ≤ |d|² (Tψ + |G| (|a| + 2|b|) + ψ |b|²/ν + 3νΘ)`. -/
theorem source_bound {ν ψ Tψ Θ : ℝ} (hν : 0 < ν) (hψ : 0 ≤ ψ) (hΘ : 0 ≤ Θ)
    (G δ a b : Space) (Dδ : Fin 3 → Space) (hG : ‖G‖ ^ 2 ≤ ψ * Θ) :
    Tψ * ⟪δ, δ⟫_ℝ +
      ∑ k : Fin 3, G k * (a k * ⟪δ, δ⟫_ℝ + 2 * (δ k * ⟪δ, b⟫_ℝ) - 2 * ν * ⟪δ, Dδ k⟫_ℝ) +
      ∑ k : Fin 3, (2 * ψ * (δ k * ⟪Dδ k, b⟫_ℝ) - 2 * ν * ψ * ⟪Dδ k, Dδ k⟫_ℝ) ≤
    ‖δ‖ ^ 2 * (Tψ + ‖G‖ * (‖a‖ + 2 * ‖b‖) + ψ * ‖b‖ ^ 2 / ν + 3 * ν * Θ) := by
  have hX : ⟪δ, δ⟫_ℝ = ‖δ‖ ^ 2 := real_inner_self_eq_norm_sq δ
  have hGa : ⟪G, a⟫_ℝ = G 0 * a 0 + G 1 * a 1 + G 2 * a 2 := inner_eq_sum3 G a
  have hGd : ⟪G, δ⟫_ℝ = G 0 * δ 0 + G 1 * δ 1 + G 2 * δ 2 := inner_eq_sum3 G δ
  have hnd := norm_sq_eq_sum3 δ
  have p0 := per_direction hν hψ hΘ G δ b (Dδ 0) 0 hG
  have p1 := per_direction hν hψ hΘ G δ b (Dδ 1) 1 hG
  have p2 := per_direction hν hψ hΘ G δ b (Dδ 2) 2 hG
  have hb1 : ⟪G, a⟫_ℝ ≤ ‖G‖ * ‖a‖ := real_inner_le_norm G a
  have hb2 : |⟪G, δ⟫_ℝ| ≤ ‖G‖ * ‖δ‖ := abs_real_inner_le_norm G δ
  have hb3 : |⟪δ, b⟫_ℝ| ≤ ‖δ‖ * ‖b‖ := abs_real_inner_le_norm δ b
  have hX0 : 0 ≤ ‖δ‖ ^ 2 := sq_nonneg _
  have t1 : ‖δ‖ ^ 2 * ⟪G, a⟫_ℝ ≤ ‖δ‖ ^ 2 * (‖G‖ * ‖a‖) := mul_le_mul_of_nonneg_left hb1 hX0
  have t2 : 2 * (⟪δ, b⟫_ℝ * ⟪G, δ⟫_ℝ) ≤ 2 * (‖δ‖ ^ 2 * (‖G‖ * ‖b‖)) := by
    have : ⟪δ, b⟫_ℝ * ⟪G, δ⟫_ℝ ≤ (‖δ‖ * ‖b‖) * (‖G‖ * ‖δ‖) := by
      have h := abs_mul ⟪δ, b⟫_ℝ ⟪G, δ⟫_ℝ
      have h' : |⟪δ, b⟫_ℝ| * |⟪G, δ⟫_ℝ| ≤ (‖δ‖ * ‖b‖) * (‖G‖ * ‖δ‖) :=
        mul_le_mul hb3 hb2 (abs_nonneg _) (by positivity)
      linarith [le_abs_self (⟪δ, b⟫_ℝ * ⟪G, δ⟫_ℝ)]
    nlinarith
  have hψ3 : ψ * δ 0 ^ 2 * ‖b‖ ^ 2 / ν + ψ * δ 1 ^ 2 * ‖b‖ ^ 2 / ν + ψ * δ 2 ^ 2 * ‖b‖ ^ 2 / ν =
      ψ * ‖δ‖ ^ 2 * ‖b‖ ^ 2 / ν := by rw [hnd]; ring
  simp only [Fin.sum_univ_three]
  rw [hX]
  have hL : Tψ * ‖δ‖ ^ 2 +
      (G 0 * (a 0 * ‖δ‖ ^ 2 + 2 * (δ 0 * ⟪δ, b⟫_ℝ) - 2 * ν * ⟪δ, Dδ 0⟫_ℝ) +
        G 1 * (a 1 * ‖δ‖ ^ 2 + 2 * (δ 1 * ⟪δ, b⟫_ℝ) - 2 * ν * ⟪δ, Dδ 1⟫_ℝ) +
        G 2 * (a 2 * ‖δ‖ ^ 2 + 2 * (δ 2 * ⟪δ, b⟫_ℝ) - 2 * ν * ⟪δ, Dδ 2⟫_ℝ)) +
      (2 * ψ * (δ 0 * ⟪Dδ 0, b⟫_ℝ) - 2 * ν * ψ * ⟪Dδ 0, Dδ 0⟫_ℝ +
        (2 * ψ * (δ 1 * ⟪Dδ 1, b⟫_ℝ) - 2 * ν * ψ * ⟪Dδ 1, Dδ 1⟫_ℝ) +
        (2 * ψ * (δ 2 * ⟪Dδ 2, b⟫_ℝ) - 2 * ν * ψ * ⟪Dδ 2, Dδ 2⟫_ℝ)) =
      Tψ * ‖δ‖ ^ 2 + ‖δ‖ ^ 2 * ⟪G, a⟫_ℝ + 2 * (⟪δ, b⟫_ℝ * ⟪G, δ⟫_ℝ) +
      ((-(2 * ν * (G 0 * ⟪δ, Dδ 0⟫_ℝ)) +
          (2 * ψ * (δ 0 * ⟪Dδ 0, b⟫_ℝ) - 2 * ν * ψ * ⟪Dδ 0, Dδ 0⟫_ℝ)) +
        (-(2 * ν * (G 1 * ⟪δ, Dδ 1⟫_ℝ)) +
          (2 * ψ * (δ 1 * ⟪Dδ 1, b⟫_ℝ) - 2 * ν * ψ * ⟪Dδ 1, Dδ 1⟫_ℝ)) +
        (-(2 * ν * (G 2 * ⟪δ, Dδ 2⟫_ℝ)) +
          (2 * ψ * (δ 2 * ⟪Dδ 2, b⟫_ℝ) - 2 * ν * ψ * ⟪Dδ 2, Dδ 2⟫_ℝ))) := by
    rw [hGa, hGd]; ring
  have hR : ‖δ‖ ^ 2 * (Tψ + ‖G‖ * (‖a‖ + 2 * ‖b‖) + ψ * ‖b‖ ^ 2 / ν + 3 * ν * Θ) =
      Tψ * ‖δ‖ ^ 2 + ‖δ‖ ^ 2 * (‖G‖ * ‖a‖) + 2 * (‖δ‖ ^ 2 * (‖G‖ * ‖b‖)) +
      ((ν * Θ * ‖δ‖ ^ 2 + ψ * δ 0 ^ 2 * ‖b‖ ^ 2 / ν) + (ν * Θ * ‖δ‖ ^ 2 + ψ * δ 1 ^ 2 * ‖b‖ ^ 2 / ν) +
        (ν * Θ * ‖δ‖ ^ 2 + ψ * δ 2 ^ 2 * ‖b‖ ^ 2 / ν)) := by
    have : ψ * δ 0 ^ 2 * ‖b‖ ^ 2 / ν + ψ * δ 1 ^ 2 * ‖b‖ ^ 2 / ν + ψ * δ 2 ^ 2 * ‖b‖ ^ 2 / ν =
      ψ * ‖δ‖ ^ 2 * ‖b‖ ^ 2 / ν := hψ3
    linear_combination (-1 : ℝ) * this
  rw [hL, hR]
  have t1' : ‖δ‖ ^ 2 * ⟪G, a⟫_ℝ ≤ ‖δ‖ ^ 2 * (‖G‖ * ‖a‖) := mul_le_mul_of_nonneg_left hb1 hX0
  have t2' : 2 * (⟪δ, b⟫_ℝ * ⟪G, δ⟫_ℝ) ≤ 2 * (‖δ‖ ^ 2 * (‖G‖ * ‖b‖)) := t2
  linarith [t1', t2', p0, p1, p2]

end OriginalWording.LinearGrowth
