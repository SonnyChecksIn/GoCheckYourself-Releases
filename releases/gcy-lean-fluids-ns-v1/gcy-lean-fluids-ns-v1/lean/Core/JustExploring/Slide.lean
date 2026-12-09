                                         
import JustExploring.Calculus

open Set
open scoped ContDiff BigOperators

namespace ClayWording

theorem smooth_slideVelocity {w : Velocity} (hw : Smooth w)
    {Y : ℝ → Vec} (hY : SmoothPath Y) : Smooth (slideVelocity Y w) :=
  (smooth_pull hw hY).add (smooth_time (smooth_speed hY))

theorem smooth_slidePressure {π : Pressure} (hπ : Smooth π)
    {Y c : ℝ → Vec} (hY : SmoothPath Y) (hc : SmoothPath c) :
    Smooth (slidePressure Y c π) :=
  (smooth_pull hπ hY).add (smooth_tilt (hc.sub (smooth_acceleration hY)))

theorem D_slideVelocity {w : Velocity} (hw : Smooth w)
    {Y : ℝ → Vec} (hY : SmoothPath Y) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) :
    D (slideVelocity Y w) z v =
      D w (shift Y z) (v.1 - v.2 • speed Y z.2, v.2) +
        v.2 • acceleration Y z.2 := by
  exact (D_add (smooth_pull hw hY) (smooth_time (smooth_speed hY)) hz v).trans
    (by rw [D_pull hw hY hz, D_time (smooth_speed hY) hz]; rfl)

theorem laplacian_slideVelocity {w : Velocity} (hw : Smooth w)
    {Y : ℝ → Vec} (hY : SmoothPath Y) {z : SpaceTime} (hz : z ∈ domain) :
    laplacian (slideVelocity Y w) z = laplacian w (shift Y z) := by
  unfold laplacian
  apply Finset.sum_congr rfl
  intro j _
  have he : EqOn (spacePartial (slideVelocity Y w) j)
      (fun q => spacePartial w j (shift Y q)) domain :=
    fun _ hq => partial_slideVelocity hw hY hq j
  change (fderivWithin ℝ (spacePartial (slideVelocity Y w) j) domain z)
      (spatial (unit j)) = _
  rw [fderivWithin_congr' he hz]
  exact partial_pull (smooth_partial hw j) hY hz j

theorem divergence_slideVelocity {w : Velocity} (hw : Smooth w)
    {Y : ℝ → Vec} (hY : SmoothPath Y) {z : SpaceTime} (hz : z ∈ domain) :
    divergence (slideVelocity Y w) z = divergence w (shift Y z) := by
  simp only [divergence, partial_slideVelocity hw hY hz]

theorem gradient_slidePressure {π : Pressure} (hπ : Smooth π)
    {Y c : ℝ → Vec} (hY : SmoothPath Y) (hc : SmoothPath c)
    {z : SpaceTime} (hz : z ∈ domain) :
    gradient (slidePressure Y c π) z =
      gradient π (shift Y z) + c z.2 - acceleration Y z.2 := by
  have hb : SmoothPath (fun t => c t - acceleration Y t) := hc.sub (smooth_acceleration hY)
  funext j
  change D (fun q => π (shift Y q) + dot (c q.2 - acceleration Y q.2) q.1)
      z (spatial (unit j)) = _
  rw [D_add (smooth_pull hπ hY) (smooth_tilt hb) hz]
  rw [D_pull hπ hY hz]
  have ht := congrFun (gradient_tilt hb hz) j
  change D (fun q => dot (c q.2 - acceleration Y q.2) q.1) z (spatial (unit j)) = _ at ht
  rw [ht]
  simp [spatial, gradient, spacePartial]
  ring

theorem material_slideVelocity {w : Velocity} (hw : Smooth w)
    {Y : ℝ → Vec} (hY : SmoothPath Y) {z : SpaceTime} (hz : z ∈ domain) :
    D (slideVelocity Y w) z temporal +
      D (slideVelocity Y w) z (spatial (slideVelocity Y w z)) =
    D w (shift Y z) temporal + D w (shift Y z) (spatial (w (shift Y z))) +
      acceleration Y z.2 := by
  rw [D_slideVelocity hw hY hz, D_slideVelocity hw hY hz]
  simp only [temporal, spatial, one_smul, zero_smul, sub_zero, zero_sub, add_zero]
  have hv : (-speed Y z.2, (1 : ℝ)) + (slideVelocity Y w z, 0) =
      (0, (1 : ℝ)) + (w (shift Y z), 0) := by
    simp [slideVelocity, Prod.mk_add_mk, add_comm, add_assoc]
  calc
    D w (shift Y z) (-speed Y z.2, 1) + acceleration Y z.2 +
        D w (shift Y z) (slideVelocity Y w z, 0) =
        D w (shift Y z) ((-speed Y z.2, 1) + (slideVelocity Y w z, 0)) +
          acceleration Y z.2 := by rw [map_add]; abel
    _ = _ := by rw [hv, map_add]

theorem slide_residual {w f : Velocity} {π : Pressure} (hw : Smooth w) (hπ : Smooth π)
    {Y c : ℝ → Vec} (hY : SmoothPath Y) (hc : SmoothPath c)
    (ν : ℝ) {z : SpaceTime} (hz : z ∈ domain) :
    residual ν (slideVelocity Y w) (slidePressure Y c π) f z =
      residual ν w π (slideForce Y c f) (shift Y z) := by
  unfold residual
  rw [material_slideVelocity hw hY hz, laplacian_slideVelocity hw hY hz,
    gradient_slidePressure hπ hY hc hz]
  have hf : slideForce Y c f (shift Y z) = f z - c z.2 := by
    simp [slideForce, shift]
  rw [hf]
  abel

theorem periodic_slideVelocity {w : Velocity} (hw : Periodic w) (Y : ℝ → Vec) :
    Periodic (slideVelocity Y w) := by
  intro z hz j
  have h := hw (shift Y z) (shift_mem Y hz) j
  simpa [slideVelocity, shift, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
    congrArg (fun v => v + speed Y z.2) h

theorem periodic_of_slideVelocity {w : Velocity} {Y : ℝ → Vec}
    (hu : Periodic (slideVelocity Y w)) : Periodic w := by
  intro z hz j
  have h := hu (z.1 + Y z.2, z.2) ⟨mem_univ _, hz.2⟩ j
  change w ((z.1 + Y z.2 + unit j) - Y z.2, z.2) + speed Y z.2 =
    w ((z.1 + Y z.2) - Y z.2, z.2) + speed Y z.2 at h
  have he : z.1 + Y z.2 + unit j - Y z.2 = z.1 + unit j := by abel
  rw [he, add_sub_cancel_right] at h
  exact add_right_cancel h

theorem slide_solution_iff {w f : Velocity} {π : Pressure} {u0 : Vec → Vec}
    {Y c : ℝ → Vec} (ν : ℝ) (_hν : 0 < ν)
    (hw : Smooth w) (hπ : Smooth π) (hperiod : Periodic π)
    (hY : SmoothPath Y) (hc : SmoothPath c) (hY0 : Y 0 = 0) (hv0 : speed Y 0 = 0) :
    CorrectedSolution ν u0 (slideForce Y c f) w π ↔
      PrintedSolution ν u0 f (slideVelocity Y w) (slidePressure Y c π) := by
  constructor
  · intro h
    refine ⟨smooth_slideVelocity hw hY, smooth_slidePressure hπ hY hc, ?_, ?_, ?_,
      periodic_slideVelocity h.velocity_periodic Y⟩
    · intro z hz
      rw [slide_residual hw hπ hY hc ν hz]
      exact h.momentum _ (shift_mem Y hz)
    · intro z hz
      rw [divergence_slideVelocity hw hY hz]
      exact h.incompressible _ (shift_mem Y hz)
    · intro x
      simpa [slideVelocity, shift, hY0, hv0] using h.initial x
  · intro h
    refine ⟨⟨hw, hπ, ?_, ?_, ?_, periodic_of_slideVelocity h.velocity_periodic⟩, hperiod⟩
    · intro z hz
      let q : SpaceTime := (z.1 + Y z.2, z.2)
      have hq : q ∈ domain := ⟨mem_univ _, hz.2⟩
      have he := (slide_residual hw hπ hY hc ν hq).symm.trans (h.momentum q hq)
      simpa [q, shift] using he
    · intro z hz
      let q : SpaceTime := (z.1 + Y z.2, z.2)
      have hq : q ∈ domain := ⟨mem_univ _, hz.2⟩
      have he := (divergence_slideVelocity hw hY hq).symm.trans (h.incompressible q hq)
      simpa [q, shift] using he
    · intro x
      simpa [slideVelocity, shift, hY0, hv0] using h.initial x

theorem slide_zero_push_iff {w f : Velocity} {π : Pressure} {u0 : Vec → Vec}
    {Y : ℝ → Vec} (ν : ℝ) (hν : 0 < ν)
    (hw : Smooth w) (hπ : Smooth π) (hperiod : Periodic π)
    (hY : SmoothPath Y) (hY0 : Y 0 = 0) (hv0 : speed Y 0 = 0) :
    CorrectedSolution ν u0 (slideForce Y (fun _ => 0) f) w π ↔
      PrintedSolution ν u0 f (slideVelocity Y w) (slidePressure Y (fun _ => 0) π) :=
  slide_solution_iff ν hν hw hπ hperiod hY contDiffOn_const hY0 hv0

theorem dot_add_right (a b d : Vec) : dot a (b + d) = dot a b + dot a d := by
  simp [dot, mul_add, Finset.sum_add_distrib]

@[simp] theorem dot_unit_right (a : Vec) (j : Fin 3) : dot a (unit j) = a j := by
  simp [dot, unit, Pi.single_apply]

theorem slide_pressure_jump {π : Pressure} (hπ : Periodic π) (Y c : ℝ → Vec)
    {z : SpaceTime} (hz : z ∈ domain) (j : Fin 3) :
    slidePressure Y c π (z.1 + unit j, z.2) - slidePressure Y c π z =
      (c z.2 - acceleration Y z.2) j := by
  have hs : shift Y (z.1 + unit j, z.2) =
      ((shift Y z).1 + unit j, (shift Y z).2) := by
    apply Prod.ext
    · change z.1 + unit j - Y z.2 = z.1 - Y z.2 + unit j
      abel
    · rfl
  unfold slidePressure
  rw [hs, hπ (shift Y z) (shift_mem Y hz) j]
  simp only [dot_add_right, dot_unit_right]
  abel

theorem slide_zero_pressure_push {π : Pressure} (hπ : Periodic π) (Y : ℝ → Vec)
    {z : SpaceTime} (hz : z ∈ domain) (j : Fin 3) :
    slidePressure Y (fun _ => 0) π (z.1 + unit j, z.2) -
      slidePressure Y (fun _ => 0) π z = -acceleration Y z.2 j := by
  simpa using slide_pressure_jump hπ Y (fun _ => 0) hz j

theorem periodic_slideForce {f : Velocity} (hf : Periodic f) (Y c : ℝ → Vec) :
    Periodic (slideForce Y c f) := by
  intro z hz j
  have h := hf (z.1 + Y z.2, z.2) ⟨mem_univ _, hz.2⟩ j
  have hs : z.1 + unit j + Y z.2 = z.1 + Y z.2 + unit j := by abel
  change f (z.1 + unit j + Y z.2, z.2) - c z.2 = _
  rw [hs, h]
  rfl

end ClayWording
