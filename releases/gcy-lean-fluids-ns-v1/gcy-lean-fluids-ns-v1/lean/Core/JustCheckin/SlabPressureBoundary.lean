                                              
                                                                     
                                                                       
import JustCheckin.SlabGate

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff Topology
namespace JustCheckin.A3.PressureBoundary
open JustCheckin Statement A3

                                                                   
theorem printed_escape_from_rest :
    ∀ ν : ℝ, 0 < ν → ∀ f : Velocity, Statement.ForceAdmissible f →
    ∃ (u w : Velocity) (p π : Pressure) (Y : ℝ → Space),
      Statement.EscapeConclusion ν f u w p π Y := escape_from_rest

                                                                                        
theorem residual_with_arbitrary_slope (ν : ℝ) (f w : Velocity) (π : Pressure)
    (Y a : ℝ → Space) (hw : Smooth w) (hp : Smooth π)
    (hY : ContDiffOn ℝ ∞ Y times) (ha : ContDiffOn ℝ ∞ a times)
    (z : SpaceTime) (hz : z ∈ domain) :
    Statement.residual ν f (pullVelocity w Y) (pullPressure π Y a) z =
      Statement.residual ν (movedForce f Y) w π (z.1 - Y z.2,z.2) +
        a z.2 - pressureSlope f Y z.2 := by
  let q : SpaceTime := DriftSupport.shift Y z
  let V : Space := Statement.speed Y z.2
  have htime : Statement.timePartial (pullVelocity w Y) z =
      Statement.timePartial w q - Statement.derivative w q (V,0) + Statement.acceleration Y z.2 := by
    have he := DriftSupport.velocity_derivative w hw Y hY z hz 0 1
    change Statement.timePartial (pullVelocity w Y) z = _ at he
    rw [he]
    simp only [one_smul, zero_sub]
    have harg : (-Statement.speed Y z.2,(1 : ℝ)) =
        ((0 : Space),1) - (V,0) := by dsimp only [V]; simp
    rw [harg, map_sub]
    rfl
  have hadv : Statement.derivative (pullVelocity w Y) z (pullVelocity w Y z,0) =
      Statement.derivative w q (w q,0) + Statement.derivative w q (V,0) := by
    rw [DriftSupport.velocity_derivative w hw Y hY z hz]
    simp only [zero_smul, sub_zero, add_zero]
    change Statement.derivative w q (w q + V,0) = _
    have harg : (w q + V,(0 : ℝ)) = (w q,0) + (V,0) := by simp
    rw [harg, map_add]
  have hgrad := DriftSupport.pressure_gradient π hp Y a hY ha
    (fun r hr => affine_pressure_gradient _ ha r hr) z hz
  have hforce : movedForce f Y q = f z - Statement.meanForce f z.2 := by
    simp [movedForce, q, DriftSupport.shift, Statement.centeredForce]
  unfold Statement.residual
  rw [htime, hadv, DriftSupport.velocity_laplacian w hw Y hY z hz, hgrad]
  change Statement.timePartial w q - Statement.derivative w q (V,0) + Statement.acceleration Y z.2 +
    (Statement.derivative w q (w q,0) + Statement.derivative w q (V,0)) -
      ν • Statement.laplacian w q + (Statement.gradient π q + a z.2) - f z =
      Statement.timePartial w q + Statement.derivative w q (w q,0) - ν • Statement.laplacian w q +
        Statement.gradient π q - movedForce f Y q + a z.2 - pressureSlope f Y z.2
  rw [hforce]
  unfold pressureSlope
  abel

                                                                    
theorem zero_slope_residual (ν : ℝ) (f w : Velocity) (π : Pressure)
    (Y : ℝ → Space) (hw : Smooth w) (hp : Smooth π)
    (hY : ContDiffOn ℝ ∞ Y times) (z : SpaceTime) (hz : z ∈ domain) :
    Statement.residual ν f (pullVelocity w Y) (pullPressure π Y (fun _ => 0)) z =
      Statement.residual ν (movedForce f Y) w π (z.1 - Y z.2,z.2) - pressureSlope f Y z.2 := by
  simpa using residual_with_arbitrary_slope ν f w π Y (fun _ => 0) hw hp hY contDiffOn_const z hz

theorem periodic_pressure_iff_acceleration (f : Velocity) (π : Pressure)
    (Y : ℝ → Space) (hp : Statement.Periodic π) :
    Statement.Periodic (pullPressure π Y (pressureSlope f Y)) ↔
      ∀ t ∈ times, Statement.acceleration Y t = Statement.meanForce f t := by
  rw [pull_pressure_periodic_iff π Y (pressureSlope f Y) hp]
  simp only [pressureSlope, sub_eq_zero, eq_comm]

theorem zero_slope_pressure_periodic (π : Pressure) (Y : ℝ → Space)
    (hp : Statement.Periodic π) :
    Statement.Periodic (pullPressure π Y (fun _ => 0)) := by
  exact (pull_pressure_periodic_iff π Y (fun _ => 0) hp).2 (by simp)

theorem zero_slope_momentum_iff (ν : ℝ) (f w : Velocity) (π : Pressure)
    (Y : ℝ → Space) (hY : ContDiffOn ℝ ∞ Y times)
    (hb : GlobalClassical ν (movedForce f Y) (fun _ => 0) w π)
    (z : SpaceTime) (hz : z ∈ domain) :
    Statement.residual ν f (pullVelocity w Y) (pullPressure π Y (fun _ => 0)) z = 0 ↔
      pressureSlope f Y z.2 = 0 := by
  rw [zero_slope_residual ν f w π Y hb.velocity_smooth hb.pressure_smooth hY z hz,
    hb.momentum (z.1 - Y z.2,z.2) ⟨Set.mem_univ _,hz.2⟩]
  simp

                                                                                    
theorem zero_slope_printed_iff (ν : ℝ) (f w : Velocity) (π : Pressure)
    (Y : ℝ → Space) (hY : ContDiffOn ℝ ∞ Y times)
    (hY0 : Y 0 = 0) (hV0 : Statement.speed Y 0 = 0)
    (hb : GlobalClassical ν (movedForce f Y) (fun _ => 0) w π) :
    Statement.PrintedSolution ν f (pullVelocity w Y) (pullPressure π Y (fun _ => 0)) ↔
      ∀ t ∈ times, pressureSlope f Y t = 0 := by
  constructor
  · intro hs t ht
    exact (zero_slope_momentum_iff ν f w π Y hY hb (0,t) ⟨mem_univ _,ht⟩).1
      (hs.momentum (0,t) ⟨mem_univ _,ht⟩)
  · intro hc
    refine {
      velocity_smooth := DriftSupport.velocity_smooth w hb.velocity_smooth Y hY
      pressure_smooth := DriftSupport.pressure_smooth π hb.pressure_smooth Y (fun _ => 0) hY contDiffOn_const
      momentum := ?_
      incompressible := ?_
      initial_rest := ?_
      velocity_periodic := ?_ }
    · intro z hz
      exact (zero_slope_momentum_iff ν f w π Y hY hb z hz).2 (hc z.2 hz.2)
    · intro z hz
      rw [DriftSupport.velocity_divergence w hb.velocity_smooth Y hY z hz]
      exact hb.incompressible _ ⟨mem_univ _,hz.2⟩
    · intro x
      simp [pullVelocity, hb.initial_trace, hV0]
    · intro z hz j
      have hpw := hb.velocity_periodic (z.1 - Y z.2,z.2) ⟨mem_univ _,hz.2⟩ j
      unfold pullVelocity
      rw [show z.1 + EuclideanSpace.single j 1 - Y z.2 =
        (z.1 - Y z.2) + EuclideanSpace.single j 1 by abel, hpw]

end JustCheckin.A3.PressureBoundary
