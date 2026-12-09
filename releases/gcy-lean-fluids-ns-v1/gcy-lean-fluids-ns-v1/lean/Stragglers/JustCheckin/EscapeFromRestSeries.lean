import JustCheckin.SlabStatements

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff
namespace JustCheckin.A3
open JustCheckin

/-- The slide-through conclusion together with convergence of the series that
defines the base flow's H³ norm: the bound `response_bound` is on a sum that
converges at every time. -/
def EscapeConclusionWithSeries (ν : ℝ) (f u w : Velocity) (p π : Pressure)
    (Y : ℝ → Space) : Prop :=
  Statement.EscapeConclusion ν f u w p π Y ∧
    ∀ t ∈ times, Summable (fun k : Frequency => lambda k ^ (2 * 3) *
      ‖Statement.fourierCoefficient (fun x => w (x, t)) k‖ ^ 2)

/-- Any slide-through conclusion already carries the series clause: the base
flow is smooth and periodic, so its H³ series converges at every time. -/
theorem escape_series_of_conclusion {ν : ℝ} {f u w : Velocity} {p π : Pressure}
    {Y : ℝ → Space} (h : Statement.EscapeConclusion ν f u w p π Y) :
    EscapeConclusionWithSeries ν f u w p π Y :=
  ⟨h, fun t ht => smooth_sobolev_summable (fun x => w (x, t))
    (stepE_slice_smooth w h.base_velocity_smooth t ht)
    (fun x j => h.base_velocity_periodic (x, t) ⟨mem_univ _, ht⟩ j) 3⟩

/-- Result 3 with the series clause in its statement. -/
theorem escape_from_rest_with_series :
    ∀ ν : ℝ, 0 < ν → ∀ f : Velocity, Statement.ForceAdmissible f →
      ∃ (u w : Velocity) (p π : Pressure) (Y : ℝ → Space),
        EscapeConclusionWithSeries ν f u w p π Y := by
  intro ν hν f hf
  obtain ⟨u, w, p, π, Y, h⟩ := escape_from_rest ν hν f hf
  exact ⟨u, w, p, π, Y, escape_series_of_conclusion h⟩

end JustCheckin.A3

#print axioms JustCheckin.A3.escape_series_of_conclusion
#print axioms JustCheckin.A3.escape_from_rest_with_series
