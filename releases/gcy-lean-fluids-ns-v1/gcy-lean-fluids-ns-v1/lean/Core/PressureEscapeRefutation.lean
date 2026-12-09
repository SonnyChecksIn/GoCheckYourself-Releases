import JustCheckin.SlabPressureBoundary

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff Topology
namespace JustCheckin.A3.PressureBoundary
open JustCheckin Statement A3

theorem escape_pressure_periodic_iff (ν : ℝ) (f u w : Velocity) (p π : Pressure)
    (Y : ℝ → Space) (h : Statement.EscapeConclusion ν f u w p π Y) :
    Statement.Periodic p ↔ ∀ t ∈ times, Statement.acceleration Y t = Statement.meanForce f t := by
  have he : EqOn p (pullPressure π Y (pressureSlope f Y)) domain := h.pressure_formula
  have hper : Statement.Periodic p ↔ Statement.Periodic (pullPressure π Y (pressureSlope f Y)) := by
    constructor
    · intro hp z hz j
      have hz' : (z.1 + EuclideanSpace.single j 1,z.2) ∈ domain := ⟨mem_univ _,hz.2⟩
      rw [← he hz', ← he hz]
      exact hp z hz j
    · intro hp z hz j
      have hz' : (z.1 + EuclideanSpace.single j 1,z.2) ∈ domain := ⟨mem_univ _,hz.2⟩
      rw [he hz', he hz]
      exact hp z hz j
  exact hper.trans (periodic_pressure_iff_acceleration f π Y h.base_pressure_periodic)

theorem speed_zero_of_acceleration_zero (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (hV0 : Statement.speed Y 0 = 0)
    (ha : ∀ t ∈ times, Statement.acceleration Y t = 0) :
    ∀ t ∈ times, Statement.speed Y t = 0 := by
  have hfd : ∀ t ∈ times, fderivWithin ℝ (Statement.speed Y) times t = 0 := by
    intro t ht
    apply ContinuousLinearMap.ext
    intro v
    change (fderivWithin ℝ (Statement.speed Y) times t) v = 0
    have h1 : (fderivWithin ℝ (Statement.speed Y) times t) 1 = 0 := ha t ht
    have hv : (fderivWithin ℝ (Statement.speed Y) times t) v =
        v • (fderivWithin ℝ (Statement.speed Y) times t) 1 := by
      conv_lhs => rw [show v = v • (1 : ℝ) by simp]
      rw [map_smul]
    rw [hv, h1, smul_zero]
  intro t ht
  have hc : Statement.speed Y t = Statement.speed Y 0 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    ((DriftSupport.speed_smooth Y hY).differentiableOn (by simp)) hfd ht (by simp [times])
  exact hc.trans hV0

                                                                                               
                                                                                         
theorem zero_force_escape_pressure_not_periodic (ν : ℝ) (u w : Velocity) (p π : Pressure)
    (Y : ℝ → Space) (h : Statement.EscapeConclusion ν (fun _ => 0) u w p π Y) :
    ¬ Statement.Periodic p := by
  intro hp
  have ha := (escape_pressure_periodic_iff ν (fun _ => 0) u w p π Y h).1 hp
  have ha0 : ∀ t ∈ times, Statement.acceleration Y t = 0 := by
    intro t ht
    simpa [Statement.meanForce, Statement.cubeIntegral] using ha t ht
  have hv0 := speed_zero_of_acceleration_zero Y h.drift_smooth h.drift_initial_speed ha0
  let W := Statement.escapeSpeed ν (fun _ => 0)
  have hW : 1 ≤ W := h.speed_ge_one
  have hWp : 0 < W := by linarith
  let t : ℝ := 1 / (2 * W)
  have ht : t ∈ times := by
    change (0 : ℝ) ≤ 1 / (2 * W)
    exact le_of_lt (one_div_pos.mpr (mul_pos (by norm_num) hWp))
  have he : W • Statement.driftDirection = 0 :=
    (h.speed_tail t (by exact le_rfl)).symm.trans (hv0 t ht)
  have hn := congrArg norm he
  rw [norm_smul, drift_direction_unit.1, norm_zero, mul_one] at hn
  rw [Real.norm_eq_abs, abs_of_pos hWp] at hn
  linarith

theorem zero_force_admissible : Statement.ForceAdmissible (fun _ => 0) := by
  let Z : Velocity := fun _ => 0
  have htime : Statement.timePartial Z = Z := by
    funext z
    simp [Z, Statement.timePartial, Statement.derivative]
  have hspace (j : Fin 3) : Statement.partial j Z = Z := by
    funext z
    simp [Z, Statement.partial, Statement.derivative]
  have hit (D : Velocity → Velocity) (hD : D Z = Z) (n : ℕ) : D^[n] Z = Z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hD, ih]
  have hmixed (α : Fin 3 → ℕ) (m : ℕ) : Statement.mixedPartial α m Z = Z := by
    unfold Statement.mixedPartial
    rw [hit _ htime, hit _ (hspace 2), hit _ (hspace 1), hit _ (hspace 0)]
  refine ⟨contDiffOn_const, (by intro z hz j; rfl), ?_⟩
  intro α m N hN
  refine ⟨1, by norm_num, ?_⟩
  intro z hz
  change ‖Statement.mixedPartial α m Z z‖ ≤ _
  rw [hmixed]
  simp only [Z, norm_zero, one_mul]
  exact Real.rpow_nonneg (by positivity) _

theorem no_periodic_pressure_escape_statement :
    ¬ (∀ ν : ℝ, 0 < ν → ∀ f : Velocity, Statement.ForceAdmissible f →
      ∃ (u w : Velocity) (p π : Pressure) (Y : ℝ → Space),
        Statement.EscapeConclusion ν f u w p π Y ∧ Statement.Periodic p) := by
  intro hall
  obtain ⟨u,w,p,π,Y,he,hp⟩ := hall 1 (by norm_num) (fun _ => 0) zero_force_admissible
  exact zero_force_escape_pressure_not_periodic 1 u w p π Y he hp

end JustCheckin.A3.PressureBoundary

#print axioms JustCheckin.A3.PressureBoundary.escape_pressure_periodic_iff
#print axioms JustCheckin.A3.PressureBoundary.speed_zero_of_acceleration_zero
#print axioms JustCheckin.A3.PressureBoundary.zero_force_escape_pressure_not_periodic
#print axioms JustCheckin.A3.PressureBoundary.zero_force_admissible
#print axioms JustCheckin.A3.PressureBoundary.no_periodic_pressure_escape_statement
