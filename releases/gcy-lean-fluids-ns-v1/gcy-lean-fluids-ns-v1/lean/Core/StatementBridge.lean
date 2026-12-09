                                                       
                                                                             
                                                                    
                                                             
import JustCheckin.SlabPressureBoundary
import NavierStokes.ComparatorBridge

noncomputable section
open Set
open scoped ContDiff Laplacian
namespace JustCheckin.StatementBridge
open JustCheckin Statement

def curryField {E : Type*} (F : SpaceTime → E) : Space → ℝ → E := fun x t => F (x,t)
def swapField {E : Type*} (F : SpaceTime → E) : ℝ × Space → E := fun z => F (z.2,z.1)

theorem periodic_iff {E : Type*} (F : SpaceTime → E) :
    Statement.Periodic F ↔ ∀ t ≥ 0, NavierStokes.Comparator.IsOnePeriodic (curryField F · t) := by
  constructor
  · intro h t ht x j; exact h (x,t) ⟨mem_univ _,ht⟩ j
  · intro h z hz j; exact h z.2 hz.2 z.1 j

theorem smooth_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) :
    Smooth F ↔ ContDiffOn ℝ ∞ (Function.uncurry (curryField F)) (univ ×ˢ Ici 0) := Iff.rfl

theorem spatial_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (hF : Smooth F) (x v : Space) (t : ℝ) (ht : 0 ≤ t) :
    fderiv ℝ (fun y => F (y,t)) x v = Statement.derivative F (x,t) (v,0) := by
  have h1 := ((hF (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : Space => (y,t)) (ContinuousLinearMap.inl ℝ Space ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h3 := h1.comp x (h2.hasFDerivWithinAt (s := univ))
    (fun y _ => (⟨mem_univ _,ht⟩ : (y,t) ∈ domain))
  rw [hasFDerivWithinAt_univ] at h3
  simp only [Function.comp_def] at h3
  rw [h3.fderiv]; rfl

theorem time_slice (u : Velocity) (hu : Smooth u) (x : Space) (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (curryField u x) (Ici 0) t = Statement.timePartial u (x,t) := by
  have h1 := ((hu (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun s : ℝ => (x,s)) (ContinuousLinearMap.inr ℝ Space ℝ) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have h3 := h1.comp t (h2.hasFDerivWithinAt (s := Ici 0))
    (fun s hs => (⟨mem_univ _,hs⟩ : (x,s) ∈ domain))
  have he := h3.fderivWithin (uniqueDiffOn_Ici 0 t ht)
  simp only [Function.comp_def] at he
  change (fderivWithin ℝ (fun s => u (x,s)) (Ici 0) t) 1 = _
  rw [he]; rfl

theorem divergence_eq (u : Velocity) (hu : Smooth u) (x : Space) (t : ℝ) (ht : 0 ≤ t) :
    Statement.divergence u (x,t) = NavierStokes.Comparator.divergence (curryField u · t) x := by
  change Statement.divergence u (x,t) = NavierStokes.Comparator.divergence
    (fun y => swapField u (t,y)) x
  rw [← NavierStokes.ComparatorBridge.divergence_eq (swapField u) t x]
  unfold Statement.divergence Statement.partial NavierStokes.ProblemStatement.spatialDivergence
    NavierStokes.ProblemStatement.spatialDerivative NavierStokes.ProblemStatement.coordinateVector
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [swapField]
  rw [spatial_slice u hu x _ t ht]; rfl

theorem gradient_eq (p : Pressure) (hp : Smooth p) (x : Space) (t : ℝ) (ht : 0 ≤ t) :
    Statement.gradient p (x,t) = gradient (curryField p · t) x := by
  change Statement.gradient p (x,t) = _root_.gradient (fun y => swapField p (t,y)) x
  rw [← NavierStokes.ComparatorBridge.gradient_eq (swapField p) t x]
  ext j
  simp [Statement.gradient, coordinates, NavierStokes.ProblemStatement.pressureGradient,
    NavierStokes.ProblemStatement.coordinateVector, swapField,
    spatial_slice p hp x _ t ht, Statement.partial, spatialDirection, Pi.single_apply]

theorem laplacian_eq (u : Velocity) (hu : Smooth u) (x : Space) (t : ℝ) (ht : 0 ≤ t) :
    Statement.laplacian u (x,t) = Δ (curryField u · t) x := by
  have hs : ContDiff ℝ ∞ (fun y : Space => u (y,t)) :=
    hu.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun y => ⟨mem_univ _,ht⟩)
  change Statement.laplacian u (x,t) = Δ (fun y => swapField u (t,y)) x
  rw [← NavierStokes.ComparatorBridge.laplacian_eq (swapField u) t x (hs.of_le (by simp))]
  exact A3.laplacian_slice u hu t ht x

theorem momentum_iff (ν : ℝ) (f u : Velocity) (p : Pressure)
    (hu : Smooth u) (hp : Smooth p) (x : Space) (t : ℝ) (ht : 0 ≤ t) :
    Statement.residual ν f u p (x,t) = 0 ↔
      derivWithin (curryField u x) (Ici 0) t +
        fderiv ℝ (curryField u · t) x (curryField u x t) =
      ν • Δ (curryField u · t) x - gradient (curryField p · t) x + curryField f x t := by
  have he : Statement.residual ν f u p (x,t) =
      (derivWithin (curryField u x) (Ici 0) t +
        fderiv ℝ (curryField u · t) x (curryField u x t)) -
      (ν • Δ (curryField u · t) x - gradient (curryField p · t) x + curryField f x t) := by
    unfold Statement.residual
    rw [← time_slice u hu x t ht, ← spatial_slice u hu x (u (x,t)) t ht,
      laplacian_eq u hu x t ht, gradient_eq p hp x t ht]
    change _ = _; dsimp only [curryField]; abel
  rw [he, sub_eq_zero]

theorem printed_solution_iff (ν : ℝ) (f u : Velocity) (p : Pressure) :
    Statement.PrintedSolution ν f u p ↔
      NavierStokes.Comparator.NavierStokesExistenceAndSmoothness ν (fun _ => 0)
        (curryField f) (curryField u) (curryField p) ∧ Statement.Periodic u := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, h.initial_rest, h.velocity_smooth, h.pressure_smooth⟩, h.velocity_periodic⟩
    · intro x t ht
      exact (momentum_iff ν f u p h.velocity_smooth h.pressure_smooth x t ht).mp
        (h.momentum (x,t) ⟨mem_univ _,ht⟩)
    · intro x t ht
      rw [← divergence_eq u h.velocity_smooth x t ht]
      exact h.incompressible (x,t) ⟨mem_univ _,ht⟩
  · rintro ⟨h, hper⟩
    refine ⟨h.velocity_smooth, h.pressure_smooth, ?_, ?_, h.initial_condition, hper⟩
    · intro z hz
      exact (momentum_iff ν f u p h.velocity_smooth h.pressure_smooth z.1 z.2 hz.2).mpr
        (h.navier_stokes z.1 z.2 hz.2)
    · intro z hz
      rw [divergence_eq u h.velocity_smooth z.1 z.2 hz.2]
      exact h.div_free z.1 z.2 hz.2

theorem periodic_solution_iff (ν : ℝ) (f u : Velocity) (p : Pressure) :
    (Statement.PrintedSolution ν f u p ∧ Statement.Periodic p) ↔
      NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν (fun _ => 0)
        (curryField f) (curryField u) (curryField p) := by
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨((printed_solution_iff ν f u p).mp h).1,
      (periodic_iff u).mp h.velocity_periodic, (periodic_iff p).mp hp⟩
  · intro h
    exact ⟨(printed_solution_iff ν f u p).mpr
      ⟨h.toNavierStokesExistenceAndSmoothness,(periodic_iff u).mpr h.isOnePeriodic_velocity⟩,
      (periodic_iff p).mpr h.isOnePeriodic_pressure⟩

end JustCheckin.StatementBridge

#print axioms JustCheckin.StatementBridge.periodic_solution_iff
#print axioms JustCheckin.StatementBridge.printed_solution_iff
