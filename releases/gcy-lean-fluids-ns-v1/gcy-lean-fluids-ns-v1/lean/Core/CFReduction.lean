/-
common-force, part A, 28 Oct 2026. GCY.
The smallness size of the data (Fourier side, L¹ plus L² of each component), the named viscosity-one
small-data statement, and the reduction

  small-data global existence at viscosity one  ⟹  large-viscosity existence  ⟹  meaning 1 is false,

given the time-decay bound for the force's slices (proved in `CFForceFourier`).

The force enters the named statement through an integrable majorant `m` of its slice sizes, so no
measurability of the slice size in time is needed, and a small hypothesis really means small data.
-/
import CFClasses

noncomputable section
open NavierStokes.Comparator Set MeasureTheory
open scoped ContDiff FourierTransform

namespace CommonForceLVE
open CClosures

/-- The `i`-th component of a field, as a complex function. -/
def cpt (g : R3 → R3) (i : Fin 3) : R3 → ℂ := fun x => ((g x i : ℝ) : ℂ)

/-- L¹ plus L² size of the Fourier transform, summed over components. -/
def fsize (g : R3 → R3) : ℝ :=
  ∑ i : Fin 3, ((∫ ξ, ‖𝓕 (cpt g i) ξ‖) + Real.sqrt (∫ ξ, ‖𝓕 (cpt g i) ξ‖ ^ 2))

theorem fsize_nonneg (g : R3 → R3) : 0 ≤ fsize g :=
  Finset.sum_nonneg (fun i _ => add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (Real.sqrt_nonneg _))

theorem cpt_smul (c : ℝ) (g : R3 → R3) (i : Fin 3) :
    cpt (fun x => c • g x) i = (c : ℂ) • cpt g i := by
  funext x
  simp [cpt]

theorem fourier_cpt_smul (c : ℝ) (g : R3 → R3) (i : Fin 3) (ξ : R3) :
    ‖𝓕 (cpt (fun x => c • g x) i) ξ‖ = |c| * ‖𝓕 (cpt g i) ξ‖ := by
  rw [cpt_smul]
  have : 𝓕 ((c : ℂ) • cpt g i) ξ = (c : ℂ) • 𝓕 (cpt g i) ξ := by
    have h := VectorFourier.fourierIntegral_const_smul (V := R3) (W := R3) 𝐞 volume
      (innerₗ R3) (cpt g i) (c : ℂ)
    exact congrFun h ξ
  rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem fsize_smul (c : ℝ) (g : R3 → R3) : fsize (fun x => c • g x) = |c| * fsize g := by
  unfold fsize
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [fourier_cpt_smul, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), mul_add]

/-- Small-data global existence at viscosity one. There is a threshold `ε > 0` such that every
start `w₀` of class (4) and force `F` of class (5) has a global smooth solution with bounded energy
(the comparator's whole-space solution at viscosity one) as soon as the start's size plus the
time integral of an integrable majorant `m` of the force's slice sizes is below `ε`.
This is the classical small-data theorem. It is NOT proved in this folder. -/
def SmallDataGlobalOne : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (w₀ : R3 → R3) (F : R3 → ℝ → R3) (m : ℝ → ℝ),
    InitialVelocityConditionDecay w₀ → ForceConditionDecay F →
    IntegrableOn m (Ioi 0) → (∀ s : ℝ, 0 < s → fsize (fun x => F x s) ≤ m s) →
    fsize w₀ + (∫ s in Ioi (0 : ℝ), m s) < ε → Sol 1 w₀ F

/-- The time profile `(1 + t)⁻²` is integrable on `(0, ∞)`. -/
theorem integrableOn_profile : IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi 0) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  refine (h.integrableOn (s := Ioi 0)).congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : 0 < t := ht
  show (1 + ‖t‖) ^ (-(2 : ℝ)) = 1 / (1 + t) ^ 2
  rw [Real.norm_eq_abs, abs_of_pos ht', Real.rpow_neg (by linarith), Real.rpow_two, one_div]

/-- The reduction: small-data global existence at viscosity one, together with a slice bound
`fsize (f · t) ≤ M / (1 + t)²` for the force, gives a global solution at some viscosity. -/
theorem sol_at_some_viscosity (h : SmallDataGlobalOne) {u₀ : R3 → R3} {f : R3 → ℝ → R3}
    (h0 : InitialVelocityConditionDecay u₀) (hf : ForceConditionDecay f) {M : ℝ}
    (hM : ∀ t : ℝ, 0 < t → fsize (fun x => f x t) ≤ M / (1 + t) ^ 2) :
    ∃ ν : ℝ, 0 < ν ∧ Sol ν u₀ f := by
  obtain ⟨ε, hε, hsol⟩ := h
  set I : ℝ := ∫ t in Ioi (0 : ℝ), 1 / (1 + t) ^ 2 with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi (fun t ht => by
    have : (0 : ℝ) < t := ht
    positivity)
  have hM0 : 0 ≤ M := by
    have := (fsize_nonneg _).trans (hM 1 one_pos)
    have h4 : (0 : ℝ) < (1 + 1) ^ 2 := by norm_num
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 h4))
  set D : ℝ := fsize u₀ + M * I with hD
  have hD0 : 0 ≤ D := add_nonneg (fsize_nonneg _) (mul_nonneg hM0 hI0)
  set ν : ℝ := D / ε + 1 with hνdef
  have hν1 : 1 ≤ ν := by
    have : 0 ≤ D / ε := div_nonneg hD0 hε.le
    linarith
  have hν : 0 < ν := by linarith
  refine ⟨ν, hν, sol_of_sol_one hν ?_⟩
  -- the majorant for the viscosity-one force
  set m : ℝ → ℝ := fun s => (ν ^ 2)⁻¹ * (M * (1 / (1 + ν⁻¹ * s) ^ 2)) with hm
  have hmInt : IntegrableOn m (Ioi 0) := by
    have h1 : IntegrableOn (fun s : ℝ => 1 / (1 + ν⁻¹ * s) ^ 2) (Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => 1 / (1 + t) ^ 2) 0
        (inv_pos.2 hν)).2 (by simpa using integrableOn_profile)
      simpa using this
    exact (h1.const_mul M).const_mul _
  have hmInt' : (∫ s in Ioi (0 : ℝ), m s) = ν⁻¹ * (M * I) := by
    rw [hm, integral_const_mul, integral_const_mul,
      integral_comp_mul_left_Ioi (fun t : ℝ => 1 / (1 + t) ^ 2) 0 (inv_pos.2 hν), mul_zero,
      inv_inv, smul_eq_mul, ← hI]
    field_simp
  have hbound : ∀ s : ℝ, 0 < s → fsize (fun x => forceOne ν f x s) ≤ m s := by
    intro s hs
    have e : (fun x => forceOne ν f x s) = fun x => (ν ^ 2)⁻¹ • f x (ν⁻¹ * s) := rfl
    rw [e, fsize_smul, abs_of_pos (by positivity), hm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hM (ν⁻¹ * s) (mul_pos (inv_pos.2 hν) hs)
    rw [mul_one_div]
    exact this
  apply hsol _ _ m (startOne_class h0) (forceOne_class hν1 hf) hmInt hbound
  have hs0 : fsize (startOne ν u₀) = ν⁻¹ * fsize u₀ := by
    rw [show startOne ν u₀ = fun x => ν⁻¹ • u₀ x from rfl, fsize_smul,
      abs_of_pos (inv_pos.2 hν)]
  rw [hs0, hmInt', ← mul_add, ← hD, inv_mul_lt_iff₀ hν, hνdef, add_mul, one_mul,
    div_mul_cancel₀ _ hε.ne']
  linarith

end CommonForceLVE

#print axioms CommonForceLVE.integrableOn_profile
#print axioms CommonForceLVE.sol_at_some_viscosity
