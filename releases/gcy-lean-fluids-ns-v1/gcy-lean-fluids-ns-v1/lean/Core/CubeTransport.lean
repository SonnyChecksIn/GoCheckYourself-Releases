import CubeBridge
import Mathlib.Topology.Algebra.Group.Quotient

noncomputable section
open Set Function MeasureTheory
open scoped ContDiff BigOperators
namespace ReconstructionAttempt
open ZeroModeAttempt SmoothingTargetsAttempt NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration

def coordsToTorus (x : Coords) : Torus := fun i => (x i : UnitAddCircle)

theorem coords_quotient_open : IsOpenQuotientMap coordsToTorus :=
  IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

theorem update_period (x : Coords) (i : Fin 3) (t : ℝ) :
    toSpace (update x i (t+1)) = toSpace (update x i t) + coordinateVector i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [toSpace_apply, coordinateVector]
  · simp [toSpace_apply, coordinateVector, h]

theorem periodic_fiber_constant (v : Space → Space) (hp : UnitPeriods v)
    (j : Fin 3) {x y : Coords} (h : coordsToTorus x = coordsToTorus y) :
    (v (toSpace x) j : ℂ) = (v (toSpace y) j : ℂ) := by
  classical
  let g : Coords → ℂ := fun z => (v (toSpace z) j : ℂ)
  have hstep (z : Coords) (i : Fin 3) (a b : ℝ)
      (hab : (a : UnitAddCircle) = (b : UnitAddCircle)) :
      g (update z i a) = g (update z i b) := by
    have hper : Periodic (fun t => g (update z i t)) 1 := by
      intro t
      dsimp [g]
      rw [update_period, hp]
    simpa only [Periodic.lift_coe] using congrArg hper.lift hab
  have hm (s : Finset (Fin 3)) : g (fun i => if i ∈ s then y i else x i) = g x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let z : Coords := fun a => if a ∈ s then y a else x a
      have hz : (fun a => if a ∈ insert i s then y a else x a) = update z i (y i) := by
        ext a
        by_cases ha : a = i
        · subst a; simp
        · simp [ha,z]
      rw [hz]
      have he : (y i : UnitAddCircle) = (z i : UnitAddCircle) := by
        simpa [z, hi, coordsToTorus] using (congrFun h i).symm
      rw [hstep z i (y i) (z i) he, update_eq_self]
      exact ih
  simpa [g] using (hm Finset.univ).symm

theorem periodic_continuous_descent (v : Space → Space) (hv : Continuous v)
    (hp : UnitPeriods v) (j : Fin 3) :
    ∃ w : C(Torus,ℂ), ∀ x : Coords, w (coordsToTorus x) = (v (toSpace x) j : ℂ) := by
  obtain ⟨s, hs⟩ := coords_quotient_open.surjective.hasRightInverse
  let w : Torus → ℂ := fun z => (v (toSpace (s z)) j : ℂ)
  have hw (x : Coords) : w (coordsToTorus x) = (v (toSpace x) j : ℂ) :=
    periodic_fiber_constant v hp j (hs (coordsToTorus x))
  have hc : Continuous w := by
    apply coords_quotient_open.continuous_comp_iff.mp
    have he : w ∘ coordsToTorus = fun x => (v (toSpace x) j : ℂ) := funext hw
    rw [he]
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp (hv.comp toSpace.continuous)))
  exact ⟨⟨w,hc⟩,hw⟩

theorem cube_boundary_ae :
    {x : Coords | ∀ i, x i ∈ Ioc (0 : ℝ) 1} =ᵐ[volume] cube := by
  have h := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (f := (0 : Coords)) (g := (1 : Coords)))
  simpa [cube, Set.pi, volume_pi] using h

end ReconstructionAttempt
