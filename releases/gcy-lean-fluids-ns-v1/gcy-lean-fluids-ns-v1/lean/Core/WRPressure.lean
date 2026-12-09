import OWA2

/- Written-rows part (28 Oct 2026). GCY.
   The pressure-on-all-of-space lemma (chapter 8, section 5; before this file, a written proof with a named gap),
   for solutions smooth up to t = 0, stated against the comparator definitions of Clay's (A) and (C).

   Route (no Newtonian potential, no Liouville theorem): take the divergence of the momentum
   equation at t = 0 (zero force). It gives  div(grad p)(., 0) = - div((u0 . grad) u0).
   Each pressure reading (periodic at every time, periodic up to a constant in x at every time,
   gradient periodic, or periodic at t = 0 only) makes the left side periodic in x. For the start
   `startCross` (compactly supported, equal to the crossed shear on the unit ball) the right side
   vanishes far from the origin, so periodicity forces it to vanish at the origin, where it is
   -2 kappa^2 (the book's crossed-shear computation). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace WrittenRows
open NavierStokes.Comparator
open JustCheckin JustCheckin.Statement NSLemmas.Targets NSContinuation OriginalWording

abbrev e (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-! ### 1. The pressure readings (the erratum's pressure sentence applied on all of space) -/

/-- The pressure repeats under the unit shifts at every time t ≥ 0. -/
def PressurePeriodicAllTimes (p : R3 → ℝ → ℝ) : Prop := ∀ t ≥ 0, IsOnePeriodic (p · t)

/-- The pressure repeats up to a constant (depending on t and the direction) at every time. -/
def PressurePeriodicModuloTime (p : R3 → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin 3, ∃ c : ℝ, ∀ x, p (x + e i) t = p x t + c

/-- The pressure modulo affine functions: its spatial gradient repeats at every time. -/
def PressureGradientPeriodic (p : R3 → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, IsOnePeriodic (fun x => fderiv ℝ (p · t) x)

/-- The pressure repeats at t = 0 only. -/
def PressurePeriodicAtZero (p : R3 → ℝ → ℝ) : Prop := IsOnePeriodic (p · 0)

/-- The weakest of these: the spatial gradient of the pressure repeats at t = 0. -/
def GradPeriodicAtZero (p : R3 → ℝ → ℝ) : Prop :=
  ∀ x : R3, ∀ i : Fin 3, fderiv ℝ (p · 0) (x + e i) = fderiv ℝ (p · 0) x

theorem grad_of_atZero {p : R3 → ℝ → ℝ} (h : PressurePeriodicAtZero p) : GradPeriodicAtZero p := by
  intro x i
  have he : (fun y => p (y + e i) 0) = (p · 0) := funext fun y => h y i
  calc fderiv ℝ (p · 0) (x + e i) = fderiv ℝ (fun y => p (y + e i) 0) x :=
        (fderiv_comp_add_right (f := fun y => p y 0) (x := x) (e i)).symm
    _ = fderiv ℝ (p · 0) x := by rw [he]

theorem atZero_of_allTimes {p : R3 → ℝ → ℝ} (h : PressurePeriodicAllTimes p) :
    PressurePeriodicAtZero p := h 0 le_rfl

theorem grad_of_moduloTime {p : R3 → ℝ → ℝ} (h : PressurePeriodicModuloTime p) :
    GradPeriodicAtZero p := by
  intro x i
  obtain ⟨c, hc⟩ := h 0 le_rfl i
  have he : (fun y => p (y + e i) 0) = (fun y => p y 0 + c) := funext hc
  calc fderiv ℝ (p · 0) (x + e i) = fderiv ℝ (fun y => p (y + e i) 0) x :=
        (fderiv_comp_add_right (f := fun y => p y 0) (x := x) (e i)).symm
    _ = fderiv ℝ (fun y => p y 0 + c) x := by rw [he]
    _ = fderiv ℝ (p · 0) x := fderiv_add_const c

theorem grad_of_gradientPeriodic {p : R3 → ℝ → ℝ} (h : PressureGradientPeriodic p) :
    GradPeriodicAtZero p := fun x i => h 0 le_rfl x i

/-! ### 2. The pressure Laplacian at t = 0 repeats -/

theorem gradient_at_zero {p : R3 → ℝ → ℝ} (hP : Smooth (Function.uncurry p)) (y : Space) :
    Statement.gradient (Function.uncurry p) (y, 0) =
      coordinates.symm (fun j => fderiv ℝ (p · 0) y (e j)) := by
  unfold Statement.gradient
  congr 1
  funext j
  exact spatial_slice hP le_rfl y j

theorem lap_periodic {p : R3 → ℝ → ℝ} (hP : Smooth (Function.uncurry p))
    (hper : GradPeriodicAtZero p) (x : Space) (k : Fin 3) :
    Statement.divergence (Statement.gradient (Function.uncurry p)) (x + e k, 0) =
      Statement.divergence (Statement.gradient (Function.uncurry p)) (x, 0) := by
  set G := Statement.gradient (Function.uncurry p) with hG
  have hGs : Smooth G := smooth_gradient hP
  have hg : (fun y => G (y + e k, 0)) = (fun y => G (y, 0)) := by
    funext y
    rw [hG, gradient_at_zero hP, gradient_at_zero hP, hper y k]
  have hfd : fderiv ℝ (fun y => G (y, 0)) (x + e k) = fderiv ℝ (fun y => G (y, 0)) x := by
    rw [← fderiv_comp_add_right (f := fun y => G (y, 0)) (x := x) (e k)]
    exact congrArg (fun F => fderiv ℝ F x) hg
  unfold Statement.divergence
  apply Finset.sum_congr rfl
  intro i _
  change (D (spatialDirection i) G (x + e k, 0)) i = (D (spatialDirection i) G (x, 0)) i
  rw [spatial_slice hGs le_rfl, spatial_slice hGs le_rfl, hfd]

/-! ### 3. The divergence of the momentum equation (zero force) -/

theorem div_advection_eq_neg_lap {ν : ℝ} {u0 : Space → Space} {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν (fun _ => 0) u0 u p) :
    ∀ z ∈ domain, divergence (advection u) z = - divergence (gradient p) z := by
  obtain ⟨hu, hp, hmom, hdiv, _⟩ := hsol
  have htu : Smooth (timePartial u) := smooth_D hu timeDirection
  have hg : Smooth (gradient p) := smooth_gradient hp
  have hL : Smooth (ν • laplacian u) := (smooth_laplacian hu).const_smul ν
  have hLt : Smooth (ν • laplacian u - timePartial u) := hL.sub htu
  have he : EqOn (advection u) ((ν • laplacian u - timePartial u) - gradient p) domain := by
    intro z hz
    have h := hmom z hz
    unfold JustCheckin.Statement.residual at h
    change derivative u z (u z, 0) = (ν • laplacian u z - timePartial u z) - gradient p z
    apply sub_eq_zero.mp
    calc
      _ = timePartial u z + derivative u z (u z, 0) - ν • laplacian u z + gradient p z - 0 := by abel
      _ = 0 := h
  intro z hz
  have hdt : divergence (timePartial u) z = 0 := divergence_D_zero hu hdiv timeDirection z hz
  rw [divergence_congr he hz, divergence_sub hLt hg hz, divergence_sub hL htu hz,
    divergence_smul (smooth_laplacian hu) hz, divergence_laplacian_zero hu hdiv z hz, hdt]
  ring

/-! ### 4. Far from the origin the start vanishes, and so does div((u0 . grad) u0) -/

def Odom (R : ℝ) : Set SpaceTime := domain ∩ {z | R < ‖z.1‖}

theorem Odom_mem {R : ℝ} {w : SpaceTime} (hw : w ∈ Odom R) : Odom R ∈ nhdsWithin w domain :=
  inter_mem_nhdsWithin domain
    ((isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hw.2)

theorem div_advection_zero_far {u : Velocity} {R : ℝ} (h : EqOn u (fun _ => 0) (Odom R))
    {w : SpaceTime} (hw : w ∈ Odom R) : divergence (advection u) w = 0 := by
  have hadv : EqOn (advection u) (fun _ => (0 : Space)) (Odom R) := by
    intro w' hw'
    have hd : derivative u w' = derivative (fun _ : SpaceTime => (0 : Space)) w' :=
      (h.eventuallyEq_of_mem (Odom_mem hw')).fderivWithin_eq (h hw')
    simp only [advection, hd]
    simp [derivative]
  rw [divergence_eq_map]
  have hd : derivative (advection u) w = derivative (fun _ : SpaceTime => (0 : Space)) w :=
    (hadv.eventuallyEq_of_mem (Odom_mem hw)).fderivWithin_eq (hadv hw)
  rw [hd]
  simp [derivative]

theorem startCross_far : ∃ R : ℝ, ∀ x : R3, R < ‖x‖ → startCross x = 0 := by
  have hc : HasCompactSupport startCross := rotField_compact phi_compact.mul_right
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun x hx => ?_⟩
  by_contra hne
  have hm := hR (subset_tsupport startCross (show x ∈ Function.support startCross from hne))
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  linarith

/-! ### 5. The core obstruction -/

theorem norm_nat_e0 (n : ℕ) : ‖((n : ℝ) • e 0)‖ = n := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_natCast]

/-- No smooth solution from the start `startCross` with zero force has a pressure Laplacian at
t = 0 that repeats under the unit shifts. -/
theorem no_solution_cross_lap_periodic {ν : ℝ} {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν (fun _ => 0) startCross u p)
    (hper : ∀ x : Space, ∀ k : Fin 3,
      divergence (gradient p) (x + e k, 0) = divergence (gradient p) (x, 0)) : False := by
  have hu := hsol.1
  have hW : Smooth (stat startCross) := stat_smooth startCross_smooth
  have htrace : ∀ x, u (x, 0) = stat startCross (x, 0) := fun x => hsol.2.2.2.2 x
  have hAtrace : ∀ x, advection u (x, 0) = advection (stat startCross) (x, 0) := by
    intro x
    unfold advection
    rw [htrace x, spatial_argument (stat startCross (x, 0)), map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul]
    exact congrArg (fun a => (stat startCross (x, 0) i) • a)
      (spatial_trace_D hu hW (le_refl (0 : ℝ)) htrace x i)
  have hd : ∀ x, divergence (advection u) (x, 0) =
      divergence (advection (stat startCross)) (x, 0) := by
    intro x
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun v : Space => v i) (spatial_trace_D (smooth_advection hu)
      (smooth_advection hW) (le_refl (0 : ℝ)) hAtrace x i)
  have hdiv := div_advection_eq_neg_lap hsol
  have hh : ∀ x, divergence (gradient p) (x, 0) =
      - divergence (advection (stat startCross)) (x, 0) := by
    intro x
    have h1 := hdiv (x, 0) ⟨mem_univ _, (Set.mem_Ici.mpr (le_refl (0:ℝ)))⟩
    rw [hd x] at h1
    linarith
  obtain ⟨R, hR⟩ := startCross_far
  have hfar : ∀ x : Space, R < ‖x‖ → divergence (gradient p) (x, 0) = 0 := by
    intro x hx
    rw [hh, neg_eq_zero]
    exact div_advection_zero_far (R := R) (fun z hz => hR z.1 hz.2) ⟨⟨mem_univ _, (Set.mem_Ici.mpr (le_refl (0:ℝ)))⟩, hx⟩
  have hiter : ∀ n : ℕ, divergence (gradient p) (((n : ℝ) • e 0), 0) =
      divergence (gradient p) ((0 : Space), 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← hper ((n : ℝ) • e 0) 0]
      congr 2
      push_cast
      rw [add_smul, one_smul]
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have h0 : divergence (gradient p) ((0 : Space), 0) = 0 := by
    rw [← hiter n]
    apply hfar
    rw [norm_nat_e0]
    exact hn
  have hz : ((0 : Space), (0 : ℝ)) ∈ domain := by simp [domain]
  have hEq : EqOn (stat startCross) crossed Bdom := by
    intro z hz'
    show startCross z.1 = crossed z
    rw [startCross_local z.1 hz'.2]
    exact crossed_eq_start z.1 z.2
  have hB : ((0 : Space), (0 : ℝ)) ∈ Bdom := ⟨hz, by simp⟩
  rw [hh, div_advection_congr_local hEq hB, divergence_advection_crossed_origin] at h0
  have hk : 0 < kappa := mul_pos (by norm_num) Real.pi_pos
  nlinarith [sq_pos_of_pos hk]

/-! ### 6. Clay's (A) and (C), original wording, with the erratum's pressure sentence on R^3 -/

/-- Clay's statement (C) (all of space, with a force): some decaying start (4) and force (5)
for which no solution of (1), (2), (3), (6), (7) satisfies the extra condition `X`. -/
def ClayCWith (ν : ℝ) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionDecay u0 ∧
    ForceConditionDecay f ∧
    ¬ ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ), NavierStokesExistenceAndSmoothnessRn ν u0 f v p ∧ X v p

/-- The zero force meets (5). -/
theorem zero_force_decay : ForceConditionDecay (fun (_ : R3) (_ : ℝ) => (0 : R3)) where
  smooth := contDiffOn_const
  decay := by
    intro m K
    refine ⟨0, fun x t _ => ?_⟩
    change ‖iteratedFDerivWithin ℝ m (fun _ : R3 × ℝ => (0 : R3))
      ((Set.univ : Set R3) ×ˢ Set.Ici (0 : ℝ)) (x, t)‖ ≤ 0 / (1 + ‖x‖ + t) ^ K
    rw [iteratedFDerivWithin_fun_zero]
    simp

/-- The start-level statement: with `startCross` and zero force, no solution of Clay's whole-space
class has a pressure whose spatial gradient repeats at t = 0, whatever else is asked. -/
theorem cross_no_solution (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ¬ ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ),
        NavierStokesExistenceAndSmoothnessRn ν startCross (fun _ _ => 0) v p ∧
          GradPeriodicAtZero p ∧ Q v p := by
  rintro ⟨v, p, hs, hg, -⟩
  have hb := hs.toNavierStokesExistenceAndSmoothness
  exact no_solution_cross_lap_periodic (smoothSolution_of_ns hb)
    (lap_periodic hb.pressure_smooth hg)

/-- (A), the erratum's pressure sentence applied on all of space in its weakest form (the pressure
gradient repeats at t = 0), together with any further condition `Q`: NOT MET, at every viscosity. -/
theorem A_grad_periodic_at_zero_not_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ¬ ClayAWith ν (fun v p => GradPeriodicAtZero p ∧ Q v p) := by
  intro h
  obtain ⟨v, p, hs, hg, hq⟩ := h startCross startCross_condition
  exact cross_no_solution ν Q ⟨v, p, hs, hg, hq⟩

/-- (C), the same reading: MET (start `startCross`, zero force), at every viscosity. -/
theorem C_grad_periodic_at_zero_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ClayCWith ν (fun v p => GradPeriodicAtZero p ∧ Q v p) :=
  ⟨startCross, fun _ _ => 0, startCross_condition, zero_force_decay, cross_no_solution ν Q⟩

/-- The four pressure readings of the reduced table, each with any further condition `Q`. -/
theorem A_pressure_all_times_not_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ¬ ClayAWith ν (fun v p => PressurePeriodicAllTimes p ∧ Q v p) := fun h =>
  A_grad_periodic_at_zero_not_met ν Q fun u0 hu0 => by
    obtain ⟨v, p, hs, hp, hq⟩ := h u0 hu0
    exact ⟨v, p, hs, grad_of_atZero (atZero_of_allTimes hp), hq⟩

theorem A_pressure_modulo_time_not_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ¬ ClayAWith ν (fun v p => PressurePeriodicModuloTime p ∧ Q v p) := fun h =>
  A_grad_periodic_at_zero_not_met ν Q fun u0 hu0 => by
    obtain ⟨v, p, hs, hp, hq⟩ := h u0 hu0
    exact ⟨v, p, hs, grad_of_moduloTime hp, hq⟩

theorem A_pressure_gradient_periodic_not_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ¬ ClayAWith ν (fun v p => PressureGradientPeriodic p ∧ Q v p) := fun h =>
  A_grad_periodic_at_zero_not_met ν Q fun u0 hu0 => by
    obtain ⟨v, p, hs, hp, hq⟩ := h u0 hu0
    exact ⟨v, p, hs, grad_of_gradientPeriodic hp, hq⟩

theorem A_pressure_at_zero_not_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ¬ ClayAWith ν (fun v p => PressurePeriodicAtZero p ∧ Q v p) := fun h =>
  A_grad_periodic_at_zero_not_met ν Q fun u0 hu0 => by
    obtain ⟨v, p, hs, hp, hq⟩ := h u0 hu0
    exact ⟨v, p, hs, grad_of_atZero hp, hq⟩

theorem C_mono {ν : ℝ} {X Y : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop}
    (hXY : ∀ v p, X v p → Y v p) (h : ClayCWith ν Y) : ClayCWith ν X := by
  obtain ⟨u0, f, h0, hf, hno⟩ := h
  exact ⟨u0, f, h0, hf, fun ⟨v, p, hs, hx⟩ => hno ⟨v, p, hs, hXY v p hx⟩⟩

theorem C_pressure_all_times_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ClayCWith ν (fun v p => PressurePeriodicAllTimes p ∧ Q v p) :=
  C_mono (fun _ _ h => ⟨grad_of_atZero (atZero_of_allTimes h.1), h.2⟩) (C_grad_periodic_at_zero_met ν Q)

theorem C_pressure_modulo_time_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ClayCWith ν (fun v p => PressurePeriodicModuloTime p ∧ Q v p) :=
  C_mono (fun _ _ h => ⟨grad_of_moduloTime h.1, h.2⟩) (C_grad_periodic_at_zero_met ν Q)

theorem C_pressure_gradient_periodic_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ClayCWith ν (fun v p => PressureGradientPeriodic p ∧ Q v p) :=
  C_mono (fun _ _ h => ⟨grad_of_gradientPeriodic h.1, h.2⟩) (C_grad_periodic_at_zero_met ν Q)

theorem C_pressure_at_zero_met (ν : ℝ) (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ClayCWith ν (fun v p => PressurePeriodicAtZero p ∧ Q v p) :=
  C_mono (fun _ _ h => ⟨grad_of_atZero h.1, h.2⟩) (C_grad_periodic_at_zero_met ν Q)

end WrittenRows

#print axioms WrittenRows.no_solution_cross_lap_periodic
#print axioms WrittenRows.A_grad_periodic_at_zero_not_met
#print axioms WrittenRows.C_grad_periodic_at_zero_met
#print axioms WrittenRows.A_pressure_all_times_not_met
#print axioms WrittenRows.A_pressure_modulo_time_not_met
#print axioms WrittenRows.A_pressure_gradient_periodic_not_met
#print axioms WrittenRows.A_pressure_at_zero_not_met
#print axioms WrittenRows.C_pressure_all_times_met
#print axioms WrittenRows.C_pressure_modulo_time_met
#print axioms WrittenRows.C_pressure_gradient_periodic_met
#print axioms WrittenRows.C_pressure_at_zero_met
