import CubeComplete

noncomputable section
open Set
open scoped ContDiff Topology
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicPaper

theorem one_analytic_slice : OneSliceAttempt.PeriodicOneAnalyticSlice :=
  ReconstructionAttempt.gevrey_input_implies_one_slice nonzero_gevrey_slice

theorem essential_force_obstruction
    {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}
    (hν : 0 < ν)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain)
    (hup : UnitSpatialPeriodsOn (Ico 0 1) u)
    (hpp : UnitSpatialPeriodsOn (Ico 0 1) p)
    (hdiv : ∀ t ∈ Ico (0:ℝ) 1, ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t,x))
    (hK : K ⊆ fundamentalInterior)
    (hsupport : ∀ t ∈ Ico (0:ℝ) 1,
      tsupport (fun x => u (t,x)) ∩ fundamentalCube ⊆ K)
    (hblow : SpeedUnboundedAtOne u) :
    ¬ ∃ (τ : ℝ) (φ : PressureField), 0 ≤ τ ∧ τ < 1 ∧
      ContDiffOn ℝ ∞ φ (Ioo τ 1 ×ˢ univ) ∧
      UnitSpatialPeriodsOn (Ioo τ 1) φ ∧
      ∀ t ∈ Ioo τ 1, ∀ x, f (t,x) = pressureGradient φ t x :=
  OneSliceAttempt.essential_force_obstruction one_analytic_slice
    hν hu hp hup hpp hdiv hNS hK hsupport hblow

#print axioms one_analytic_slice
#print axioms essential_force_obstruction
end ForcedBreakdownCube
