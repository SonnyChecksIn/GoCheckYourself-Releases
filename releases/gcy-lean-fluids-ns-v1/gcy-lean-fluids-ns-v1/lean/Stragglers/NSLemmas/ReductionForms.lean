import WRPositive

/- GCY. Result 31, two of the four reduction forms. (1) With divergence-free
tests the pressure term drops out of the corrected identity. (3) A solution
smooth for t > 0 and continuous up to t = 0 reaches t = 0 through the strong
initial trace, with the corrected identity, and its divergence-free form. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace NSLemmas.ReductionForms
open JustCheckin JustCheckin.Statement NSLemmas.Targets NSContinuation WrittenRows WeakClass

/-- Form (1): the identity against divergence-free tests, with no pressure term. -/
theorem reduction_divFreeTest {ν : ℝ} {f u : Velocity} {p : Pressure}
    (h : CorrectedIdentity ν f u p) (θ : Velocity) (hθ : TextTest θ)
    (hdiv : ∀ z ∈ positiveDomain, divergence θ z = 0) :
    TestTermsIntegrable f u p θ ∧ -A u θ - B u θ = L ν u θ + F f θ := by
  obtain ⟨hi, he⟩ := h θ hθ
  exact ⟨hi, by rw [he, pressure_test_zero hdiv, add_zero]⟩

/-- Form (1) for every solution smooth up to t = 0. -/
theorem smooth_divFreeTest {ν : ℝ} {f : Velocity} (hf : ContinuousOn f positiveDomain)
    {u0 : Space → Space} {u : Velocity} {p : Pressure} (hs : SmoothSolution ν f u0 u p)
    (θ : Velocity) (hθ : TextTest θ) (hdiv : ∀ z ∈ positiveDomain, divergence θ z = 0) :
    -A u θ - B u θ = L ν u θ + F f θ :=
  (reduction_divFreeTest (positive_identity hf (WrittenRows.SmoothSolution.toPositive hs))
    θ hθ hdiv).2

/-- Form (3): smoothness for t > 0 and continuity up to t = 0 give the corrected identity,
the weak divergence condition and the strong initial trace, so the solution is in the
trace weak class; the divergence-free form (1) holds too. -/
theorem reduction_initialTrace {ν : ℝ} {f : Velocity} (hf : ContinuousOn f positiveDomain)
    {u0 : Space → Space} {u : Velocity} {p : Pressure} (hsol : PositiveSolution ν f u0 u p) :
    TraceWeakSolution ν f u0 u p ∧ StrongInitialTrace u u0 ∧
      ∀ θ : Velocity, TextTest θ → (∀ z ∈ positiveDomain, divergence θ z = 0) →
        -A u θ - B u θ = L ν u θ + F f θ := by
  have hw := traceWeak_of_positive hf hsol
  exact ⟨hw, hw.initial_trace, fun θ hθ hdiv =>
    (reduction_divFreeTest hw.momentum θ hθ hdiv).2⟩

end NSLemmas.ReductionForms

#print axioms NSLemmas.ReductionForms.reduction_divFreeTest
#print axioms NSLemmas.ReductionForms.smooth_divFreeTest
#print axioms NSLemmas.ReductionForms.reduction_initialTrace
