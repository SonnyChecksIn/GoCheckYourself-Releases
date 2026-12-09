import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
GCY.
Exact algebra and scalar pairing reductions for the written distributional proofs.
Analytic PDE-to-pairing implications are stated in the written proof, not hidden
as axioms or represented here as proved distribution theory.
-/

namespace CloseReadings

open Filter Topology

theorem printed_identity_iff (A B L F P : ℝ)
    (h : -A - B = L + F + P) :
    (A - B = L + F - P) ↔ A + P = 0 := by
  constructor <;> intro h' <;> linarith

theorem time_sign_identity_iff (A B L F P : ℝ)
    (h : -A - B = L + F + P) :
    (-A - B = L + F - P) ↔ P = 0 := by
  constructor <;> intro h' <;> linarith

theorem pressure_sign_identity_iff (A B L F P : ℝ)
    (h : -A - B = L + F + P) :
    (A - B = L + F + P) ↔ A = 0 := by
  constructor <;> intro h' <;> linarith

/-- A periodic translated test pairing whose limit at spatial infinity is zero. -/
theorem periodic_pairing_vanishing (q : ℝ) (v : ℕ → ℝ)
    (hp : ∀ n, v n = q) (hv : Tendsto v atTop (𝓝 0)) : q = 0 := by
  have he : v = fun _ => q := funext hp
  rw [he] at hv
  exact tendsto_nhds_unique tendsto_const_nhds hv

/-- Passing the elliptic identity to the initial trace along positive times. -/
theorem trace_constraint (P Q F : ℕ → ℝ) (p₀ q₀ f₀ : ℝ)
    (hp : Tendsto P atTop (𝓝 p₀)) (hq : Tendsto Q atTop (𝓝 q₀))
    (hf : Tendsto F atTop (𝓝 f₀)) (he : ∀ n, P n + Q n = F n) :
    p₀ + q₀ = f₀ := by
  have hPQ : Tendsto (fun n => P n + Q n) atTop (𝓝 (p₀ + q₀)) := hp.add hq
  have heq : (fun n => P n + Q n) = F := funext he
  rw [heq] at hPQ
  exact tendsto_nhds_unique hPQ hf

/-- Nonzero initial nonlinear divergence cannot have a zero pressure Laplacian. -/
theorem pressure_free_initial_obstruction (P Q : ℕ → ℝ) (q₀ : ℝ)
    (hp : ∀ n, P n = 0) (hq : Tendsto Q atTop (𝓝 q₀))
    (he : ∀ n, P n + Q n = 0) (hne : q₀ ≠ 0) : False := by
  apply hne
  have hqzero : ∀ n, Q n = 0 := by intro n; simpa [hp n] using he n
  have hv : Q = fun _ => 0 := funext hqzero
  rw [hv] at hq
  exact (tendsto_nhds_unique tendsto_const_nhds hq).symm

/-- Abstract form of the initial curl compatibility contradiction. -/
theorem frozen_curl_initial_obstruction (N : ℕ → ℝ) (n₀ diffusion force : ℝ)
    (hN : Tendsto N atTop (𝓝 n₀))
    (he : ∀ n, N n - diffusion = force)
    (hne : n₀ - diffusion ≠ force) : False := by
  apply hne
  have hl : Tendsto (fun n => N n - diffusion) atTop (𝓝 (n₀ - diffusion)) :=
    hN.sub tendsto_const_nhds
  have hv : (fun n => N n - diffusion) = fun _ => force := funext he
  rw [hv] at hl
  exact (tendsto_nhds_unique tendsto_const_nhds hl).symm

/-- Necessary nonzero mean forcing is incompatible with identically zero mean. -/
theorem zero_mean_compatibility {ι : Type*} (meanForce : ι → ℝ)
    (balance : ∀ t, (0 : ℝ) = meanForce t) : ∀ t, meanForce t = 0 := by
  intro t
  exact (balance t).symm

/-- Splitting a group into a proved obstruction and its precisely residual class. -/
theorem exists_iff_residual {α : Type*} (C D : α → Prop)
    (excluded : ∀ x, C x → D x → False) :
    (∃ x, C x) ↔ ∃ x, C x ∧ ¬ D x := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,hx,fun hd => excluded x hx hd⟩
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx⟩

/-- Rest is inadmissible for a strictly positive least coordinate period. -/
def HasLeastPositivePeriod (v : ℝ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ Function.Periodic v p ∧ ∀ q : ℝ, 0 < q → Function.Periodic v q → p ≤ q

theorem constant_no_least_positive_period (c p : ℝ) :
    ¬ HasLeastPositivePeriod (fun _ => c) p := by
  rintro ⟨hp,_,hmin⟩
  have hhalf : Function.Periodic (fun _ : ℝ => c) (p/2) := fun _ => rfl
  have hle := hmin (p/2) (by linarith) hhalf
  linarith

#print axioms printed_identity_iff
#print axioms time_sign_identity_iff
#print axioms pressure_sign_identity_iff
#print axioms periodic_pairing_vanishing
#print axioms trace_constraint
#print axioms pressure_free_initial_obstruction
#print axioms frozen_curl_initial_obstruction
#print axioms zero_mean_compatibility
#print axioms exists_iff_residual
#print axioms constant_no_least_positive_period

end CloseReadings
