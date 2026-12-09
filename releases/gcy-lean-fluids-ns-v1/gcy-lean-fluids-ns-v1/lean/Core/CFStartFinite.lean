/-
common-force, part A, 28 Oct 2026. GCY.
Honesty of the size: for a start of the printed class (4), each complex component is a Schwartz
function, so its Fourier transform is integrable and square integrable, and the start's size is the
genuine L¹ plus L² size (no junk value of the Bochner integral). Also Plancherel for the L² part.
-/
import CFReduction

noncomputable section
open NavierStokes.Comparator Set MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap

namespace CommonForceLVE
open CClosures

/-- The `i`-th complex coordinate as a continuous real-linear map. -/
def cptL (i : Fin 3) : R3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)

theorem cpt_eq_comp (g : R3 → R3) (i : Fin 3) : cpt g i = cptL i ∘ g := by
  funext x
  simp [cpt, cptL]

/-- A smooth field whose derivatives decay at every polynomial rate has Schwartz components. -/
def schwartzCpt (g : R3 → R3) (hs : ContDiff ℝ ∞ g)
    (hd : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C / (1 + ‖x‖) ^ K)
    (i : Fin 3) : 𝓢(R3, ℂ) where
  toFun := cpt g i
  smooth' := by
    rw [cpt_eq_comp]
    exact (cptL i).contDiff.comp hs
  decay' := by
    intro k n
    obtain ⟨C, hC⟩ := hd n k
    refine ⟨‖cptL i‖ * C, fun x => ?_⟩
    have h1 : ‖iteratedFDeriv ℝ n (cpt g i) x‖ ≤ ‖cptL i‖ * ‖iteratedFDeriv ℝ n g x‖ := by
      rw [cpt_eq_comp]
      exact (cptL i).norm_iteratedFDeriv_comp_left hs.contDiffAt (by exact_mod_cast le_top)
    have hb : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hpow : (1 + ‖x‖) ^ (k : ℝ) = (1 + ‖x‖) ^ k := Real.rpow_natCast _ _
    have hC' := hC x
    rw [hpow] at hC'
    have hxk : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans hC'
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 (by positivity)))
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (cpt g i) x‖
        ≤ (1 + ‖x‖) ^ k * (‖cptL i‖ * (C / (1 + ‖x‖) ^ k)) := by
          apply mul_le_mul hxk (h1.trans (mul_le_mul_of_nonneg_left hC' (norm_nonneg _)))
            (norm_nonneg _) (by positivity)
      _ = ‖cptL i‖ * C := by
          field_simp

theorem schwartzCpt_apply (g : R3 → R3) (hs) (hd) (i : Fin 3) (x : R3) :
    schwartzCpt g hs hd i x = cpt g i x := rfl

theorem fourier_eq_clm (φ : 𝓢(R3, ℂ)) :
    𝓕 (⇑φ) = ⇑(SchwartzMap.fourierTransformCLM ℂ φ) := by
  rfl

theorem plancherel_clm (φ : 𝓢(R3, ℂ)) :
    ∫ ξ, ‖(SchwartzMap.fourierTransformCLM ℂ φ) ξ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 :=
  SchwartzMap.integral_norm_sq_fourier φ

/-- For a start of class (4), the Fourier transform of each component is integrable. -/
theorem start_fourier_integrable {u₀ : R3 → R3} (h : InitialVelocityConditionDecay u₀)
    (i : Fin 3) : Integrable (fun ξ => ‖𝓕 (cpt u₀ i) ξ‖) := by
  have e : 𝓕 (cpt u₀ i) = ⇑(SchwartzMap.fourierTransformCLM ℂ (schwartzCpt u₀ h.smooth h.decay i)) :=
    fourier_eq_clm (schwartzCpt u₀ h.smooth h.decay i)
  rw [e]
  exact (SchwartzMap.integrable _).norm

/-- For a start of class (4), the Fourier transform of each component is square integrable, and
Plancherel holds. -/
theorem start_fourier_sq_integrable {u₀ : R3 → R3} (h : InitialVelocityConditionDecay u₀)
    (i : Fin 3) : Integrable (fun ξ => ‖𝓕 (cpt u₀ i) ξ‖ ^ 2) ∧
      ∫ ξ, ‖𝓕 (cpt u₀ i) ξ‖ ^ 2 = ∫ x, ‖cpt u₀ i x‖ ^ 2 := by
  set φ := schwartzCpt u₀ h.smooth h.decay i
  have e : 𝓕 (cpt u₀ i) = ⇑(SchwartzMap.fourierTransformCLM ℂ φ) := fourier_eq_clm φ
  rw [e]
  exact ⟨(SchwartzMap.memLp (SchwartzMap.fourierTransformCLM ℂ φ) 2).integrable_norm_pow
    (by norm_num), plancherel_clm φ⟩

end CommonForceLVE

#print axioms CommonForceLVE.start_fourier_integrable
#print axioms CommonForceLVE.start_fourier_sq_integrable
