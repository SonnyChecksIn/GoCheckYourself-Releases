import NavierStokes.CandidateFromLimits
import NavierStokes.PeriodicIntegration

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
namespace ExtensionMean
open NavierStokes.ProblemStatement
open NavierStokes.SpatialBorelExtension

/-- The actual Borel extension preserves every weighted spatial integral
whose coefficient integrals vanish. The spatial weight may be a cutoff. -/
theorem weighted_borel_integral_zero (a : ℕ → Space → Space)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (w : Space → ℝ) (μ : Measure Space)
    (hI : ∀ j, Integrable (fun x => w x • a j x) μ)
    (hM : ∀ j, (∫ x, w x • a j x ∂μ) = 0) (s : ℝ) :
    (∫ x, w x • extension a ha (s,x) ∂μ) = 0 := by
  by_cases hs : s = 0
  · subst s
    have he (x : Space) : extension a ha (0,x) = a 0 x := by
      simpa only [iteratedDeriv_zero] using extension_time_jets a ha 0 x
    simpa only [he] using hM 0
  · have hspos : 0 < |s| := abs_pos.mpr hs
    obtain ⟨N,hN⟩ := exists_nat_gt (|s|⁻¹)
    let c : ℕ → ℝ := fun j => NavierStokes.SmoothCutoffs.cutoff
      ((scale a ha j : ℝ) * s) * (s ^ j / (j.factorial : ℝ))
    have hzero (j : ℕ) (hj : N ≤ j) : c j = 0 := by
      have hjs : j ≤ scale a ha j := (scale_strictMono a ha).id_le j
      have hscale : |s|⁻¹ ≤ (scale a ha j : ℝ) :=
        hN.le.trans ((by exact_mod_cast hj : (N : ℝ) ≤ j).trans
          (by exact_mod_cast hjs))
      have harg : 1 ≤ |(scale a ha j : ℝ) * s| := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        simpa only [inv_mul_cancel₀ hspos.ne'] using
          mul_le_mul_of_nonneg_right hscale hspos.le
      simp only [c,NavierStokes.SmoothCutoffs.cutoff_zero_of_one_le_abs harg,zero_mul]
    have he (x : Space) : extension a ha (s,x) =
        ∑ j ∈ Finset.range N, c j • a j x := by
      rw [extension_eq_series]
      apply tsum_eq_sum
      intro j hj
      have hj' : N ≤ j := Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hj)
      change c j • a j x = 0
      rw [hzero j hj',zero_smul]
    have hew : (fun x => w x • extension a ha (s,x)) =
        (fun x => ∑ j ∈ Finset.range N, c j • (w x • a j x)) := by
      funext x
      rw [he,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact smul_comm (w x) (c j) (a j x)
    rw [hew,integral_finsetSum (Finset.range N) (f := fun j x => c j • (w x • a j x))
      (fun j _ => (hI j).smul (c j))]
    simp only [integral_smul,hM,smul_zero,Finset.sum_const_zero]

#print axioms weighted_borel_integral_zero
end ExtensionMean
