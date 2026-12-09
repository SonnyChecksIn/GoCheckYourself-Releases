import PressureTransform

                                                                                           
noncomputable section
open Set
open scoped ContDiff
namespace JustExploringFlow
open JustExploringPressure JustExploringTime

def dot (a b : Space) : ℝ := ∑ j, a j * b j

theorem D_fst {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D Prod.fst z v = v.1 := by
  exact congrArg (fun L => L v)
    (hasFDerivWithinAt_fst.fderivWithin (unique_domain z hz))

theorem D_dot {a b : Velocity} (ha : Smooth a) (hb : Smooth b)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (fun q => dot (a q) (b q)) z v =
      ∑ j, ((D a z v) j * b z j + a z j * (D b z v) j) := by
  have hA := ha.differentiableOn (by simp) z hz
  have hB := hb.differentiableOn (by simp) z hz
  have hAi := fun j => (contDiffOn_pi.mp ha j).differentiableOn (by simp) z hz
  have hBi := fun j => (contDiffOn_pi.mp hb j).differentiableOn (by simp) z hz
  unfold dot D
  rw [fderivWithin_fun_sum (A := fun j q => a q j * b q j) (u := Finset.univ)
    (unique_domain z hz) (fun j _ => (hAi j).mul (hBi j))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderivWithin_fun_mul (unique_domain z hz) (hAi j) (hBi j)]
  rw [fderivWithin_apply hA (unique_domain z hz) j,
    fderivWithin_apply hB (unique_domain z hz) j]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  ring

theorem gradient_tilt {a : ℝ → Space} (ha : ContDiffOn ℝ ∞ a times)
    {z : SpaceTime} (hz : z ∈ domain) : gradient (tilt a) z = a z.2 := by
  funext j
  change D (fun q => dot (a q.2) q.1) z (basis j,0) = a z.2 j
  rw [D_dot (smooth_time ha) contDiffOn_fst hz,D_time ha hz,D_fst hz]
  simp [basis,Pi.single_apply]

theorem gradient_remainder {p : Pressure} (hp : Smooth p)
    {z : SpaceTime} (hz : z ∈ domain) :
    gradient (remainder p) z = gradient p z - slope p z.2 := by
  funext j
  have h := congrFun (gradient_tilt (smooth_slope hp) hz) j
  change D (fun q => p q - tilt (slope p) q) z (basis j,0) = _
  rw [D_sub hp (smooth_tilt (smooth_slope hp)) hz]
  exact congrArg (fun r => D p z (basis j,0) - r) h

theorem gradient_normalizedPressure {p : Pressure} (hp : Smooth p)
    {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) :
    gradient (normalizedPressure Y p) z = gradient p (shift Y z) - slope p z.2 := by
  have he : gradient (normalizedPressure Y p) z = gradient (remainder p) (shift Y z) := by
    funext j
    exact partial_pull (smooth_remainder hp) hY hz j
  rw [he,gradient_remainder hp (shift_mem Y hz)]
  rfl

theorem residual_normalized {u : Velocity} {p : Pressure} (nu : ℝ)
    (hu : Smooth u) (hp : Smooth p) {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) :
    residual nu (normalizedVelocity Y u) (normalizedPressure Y p) z =
      residual nu u p (shift Y z) - acceleration Y z.2 - slope p z.2 := by
  unfold residual
  rw [material_normalizedVelocity hu hY hz,laplacian_normalizedVelocity hu hY hz,
    gradient_normalizedPressure hp hY hz]
  abel

theorem divergence_normalized {u : Velocity} (hu : Smooth u)
    {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) :
    divergence (normalizedVelocity Y u) z = divergence u (shift Y z) := by
  simp only [divergence,partial_normalizedVelocity hu hY hz]

theorem periodic_pull {E : Type*} {f : SpaceTime → E} (hf : Periodic f) (Y : ℝ → Space) :
    Periodic (fun z => f (shift Y z)) := by
  intro z hz j
  simpa [shift,add_assoc,add_comm,add_left_comm] using hf (shift Y z) (shift_mem Y hz) j

theorem periodic_normalizedVelocity {u : Velocity} (hu : Periodic u) (Y : ℝ → Space) :
    Periodic (normalizedVelocity Y u) := by
  intro z hz j
  exact congrArg (fun v => v - speed Y z.2) (periodic_pull hu Y z hz j)

theorem periodic_remainder {u : Velocity} {p : Pressure} (nu : ℝ)
    (hu : Smooth u) (hp : Smooth p) (hperiod : Periodic u)
    (hmomentum : ∀ z ∈ domain, residual nu u p z = 0) : Periodic (remainder p) := by
  have h := (unforced_pressure_decomposition nu hu hp hperiod hmomentum).1
  intro z hz j
  simpa [remainder,tilt,JustExploringTime.slope,periodicPart,affinePart] using h z.2 hz.2 j z.1

structure PrintedUnforced (nu : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure) : Prop where
  velocity_smooth : Smooth u
  pressure_smooth : Smooth p
  momentum : ∀ z ∈ domain, residual nu u p z = 0
  incompressible : ∀ z ∈ domain, divergence u z = 0
  initial : ∀ x, u (x,0) = u0 x
  velocity_periodic : Periodic u

structure PeriodicPressureUnforced (nu : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure) : Prop
    extends PrintedUnforced nu u0 u p where
  pressure_periodic : Periodic p

theorem normalize_unforced (nu : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure)
    (h : PrintedUnforced nu u0 u p) :
    ∃ w q, PeriodicPressureUnforced nu u0 w q := by
  obtain ⟨Y,hY,hY0,hv0,hacc⟩ := path_for_pressure h.pressure_smooth
  refine ⟨normalizedVelocity Y u,normalizedPressure Y p,?_⟩
  refine ⟨⟨(smooth_pull h.velocity_smooth hY).sub (smooth_time (smooth_speed hY)),
    smooth_pull (smooth_remainder h.pressure_smooth) hY,?_,?_,?_,
    periodic_normalizedVelocity h.velocity_periodic Y⟩,?_⟩
  · intro z hz
    rw [residual_normalized nu h.velocity_smooth h.pressure_smooth hY hz,
      h.momentum _ (shift_mem Y hz)]
    change (0 : Space) - derivWithin (derivWithin Y times) times z.2 - slope p z.2 = 0
    rw [hacc z.2 hz.2]
    abel
  · intro z hz
    rw [divergence_normalized h.velocity_smooth hY hz]
    exact h.incompressible _ (shift_mem Y hz)
  · intro x
    simpa [normalizedVelocity,shift,speed,hY0,hv0] using h.initial x
  · exact periodic_pull (periodic_remainder nu h.velocity_smooth h.pressure_smooth
      h.velocity_periodic h.momentum) Y

theorem unforced_existence_iff (nu : ℝ) (u0 : Space → Space) :
    (∃ u p, PrintedUnforced nu u0 u p) ↔ (∃ u p, PeriodicPressureUnforced nu u0 u p) := by
  constructor
  · rintro ⟨u,p,h⟩
    exact normalize_unforced nu u0 u p h
  · rintro ⟨u,p,h⟩
    exact ⟨u,p,h.toPrintedUnforced⟩

end JustExploringFlow

#print axioms JustExploringFlow.D_fst
#print axioms JustExploringFlow.D_dot
#print axioms JustExploringFlow.gradient_tilt
#print axioms JustExploringFlow.gradient_remainder
#print axioms JustExploringFlow.gradient_normalizedPressure
#print axioms JustExploringFlow.residual_normalized
#print axioms JustExploringFlow.divergence_normalized
#print axioms JustExploringFlow.periodic_pull
#print axioms JustExploringFlow.periodic_normalizedVelocity
#print axioms JustExploringFlow.periodic_remainder
#print axioms JustExploringFlow.normalize_unforced
#print axioms JustExploringFlow.unforced_existence_iff
