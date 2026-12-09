import NSContinuation.CrossedShear
import Mathlib.Tactic.Positivity

/- GCY. The analytic cutoff interface is an unproved
proposition, not an axiom. The conditional theorem below names that interface.
Using R=n^2 makes the chapter's powers integral: R^3=n^6, R^2=n^4, R^(3/2)=n^3.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

def E_cutoff_estimates : Prop :=
  ∀ (ν : ℝ) (f u : Velocity) (p : Pressure), 0 < ν → Smooth f → Periodic f →
    (∃ z ∈ domain, curlField f z ≠ 0) → FiniteWholeEnergy u →
    CorrectedIdentity ν f u p →
    ∃ (θ : ℕ → Velocity) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧
      ∀ n : ℕ, 0 < n → TextTest (θ n) ∧
        (∀ z ∈ positiveDomain, divergence (θ n) z = 0) ∧
        |A u (θ n)| + |L ν u (θ n)| ≤ C * (n : ℝ)^3 ∧
        |B u (θ n)| ≤ C ∧
        |F f (θ n) - c*(n : ℝ)^6| ≤ C*(n : ℝ)^4

theorem pressure_test_zero {p : Pressure} {θ : Velocity}
    (hdiv : ∀ z ∈ positiveDomain, divergence θ z = 0) : P p θ = 0 := by
  unfold P
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  rw [hdiv z hz,mul_zero]

theorem E_growth_contradiction {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, 0 < n → c*(n : ℝ)^6 ≤ C*(n : ℝ)^4+C*(n : ℝ)^3+C) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (3*C/c) 1)
  have hn1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
  have hnat : 0 < n := by exact_mod_cast hn0
  have hp4 : 0 < (n : ℝ)^4 := pow_pos hn0 _
  have hp3 : (n : ℝ)^3 ≤ (n : ℝ)^4 := by
    nlinarith [pow_nonneg hn0.le 3]
  have h1p4 : (1 : ℝ) ≤ (n : ℝ)^4 := one_le_pow₀ hn1.le
  have h := hbound n hnat
  have htop : c*(n : ℝ)^6 ≤ (3*C)*(n : ℝ)^4 := by
    nlinarith [mul_le_mul_of_nonneg_left hp3 hC,mul_le_mul_of_nonneg_left h1p4 hC]
  have hfact : (c*(n : ℝ)^2)*(n : ℝ)^4 ≤ (3*C)*(n : ℝ)^4 := by
    convert htop using 1 <;> ring
  have hsmall : c*(n : ℝ)^2 ≤ 3*C := (mul_le_mul_iff_left₀ hp4).mp hfact
  have hlarge : 3*C < c*(n : ℝ) := by
    have hgt : 3*C/c < (n : ℝ) := (le_max_left _ _).trans_lt hn
    exact (div_lt_iff₀ hc).mp hgt |>.trans_eq (mul_comm _ _)
  have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hsq hc.le).trans hsmall)) hlarge

theorem E_conditional_on_cutoff_estimates (hest : E_cutoff_estimates) : NSLemmas.Targets.E := by
  intro ν f u p hν hf hper hcurl henergy hid
  obtain ⟨θ,c,C,hc,hC,hθ⟩ := hest ν f u p hν hf hper hcurl henergy hid
  apply E_growth_contradiction hc hC
  intro n hn
  obtain ⟨htest,hdiv,hAL,hB,hF⟩ := hθ n hn
  have he := (hid (θ n) htest).2
  rw [pressure_test_zero hdiv,add_zero] at he
  have hsum : |F f (θ n)| ≤ |A u (θ n)| + |L ν u (θ n)| + |B u (θ n)| := by
    have heq : F f (θ n) = -A u (θ n) - B u (θ n) - L ν u (θ n) := by linarith
    rw [heq]
    calc
      _ ≤ |-A u (θ n) - B u (θ n)| + |L ν u (θ n)| := abs_sub _ _
      _ ≤ (|A u (θ n)| + |B u (θ n)|) + |L ν u (θ n)| := by
        gcongr
        simpa only [abs_neg] using abs_sub (-A u (θ n)) (B u (θ n))
      _ = _ := by ring
  have htri : |c*(n : ℝ)^6| ≤ |F f (θ n) - c*(n : ℝ)^6| + |F f (θ n)| := by
    have h := abs_sub (F f (θ n)) (F f (θ n) - c*(n : ℝ)^6)
    have heq : F f (θ n) - (F f (θ n) - c*(n : ℝ)^6) = c*(n : ℝ)^6 := by ring
    rw [heq] at h
    linarith
  rw [abs_of_nonneg (mul_nonneg hc.le (pow_nonneg (Nat.cast_nonneg n) _))] at htri
  linarith

end NSContinuation
