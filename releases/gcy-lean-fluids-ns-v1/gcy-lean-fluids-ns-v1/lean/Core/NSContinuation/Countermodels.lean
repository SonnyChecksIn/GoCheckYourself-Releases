import NSContinuation.Witnesses
import NSContinuation.WPrimeTests

/- GCY. Concrete controls and assembled smooth D2. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

theorem shear_time_zero : ∀ z ∈ domain, timePartial (wave 1 0) z = 0 := by
  intro z hz
  change D timeDirection (wave 1 0) z = 0
  rw [D_wave 1 0 hz]
  simp [coordL,timeDirection]

theorem shear_divergence_zero : ∀ z ∈ domain, divergence (wave 1 0) z = 0 := by
  intro z hz
  simp [divergence,partial_wave 1 0 _ hz,Fin.sum_univ_three,coordL,spatialDirection]

theorem Euler_shear_solution :
    SmoothSolution 0 (fun _ => 0) shearStart (wave 1 0) (fun _ => 0) := by
  refine ⟨smooth_wave 1 0,contDiffOn_const,?_,shear_divergence_zero,?_⟩
  · intro z hz
    have hg : gradient (fun _ : SpaceTime => (0 : ℝ)) z = 0 := by
      ext i
      simp [gradient,coordinates,«partial»,derivative]
    change timePartial (wave 1 0) z + advection (wave 1 0) z - 0 • laplacian (wave 1 0) z +
      gradient (fun _ => 0) z - 0 = 0
    rw [shear_time_zero z hz,advection_wave 1 0 (by decide) hz,hg]
    simp
  · intro x
    exact (shear_eq_wave x 0).symm

theorem D2_three_shear_conditions {ν : ℝ} (hν : 0 < ν) {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν (fun _ => 0) shearStart u p)
    (hdeg : (∀ z ∈ domain, timePartial u z = 0) ∨
      (∀ z ∈ domain, timePartial u z + gradient p z = 0) ∨
      (∀ z ∈ domain, curlField (timePartial u) z = 0)) : False := by
  rcases hdeg with h | h | h
  · exact D2_shear_stationary hν hsol h
  · exact D2_shear_cancel hν hsol h
  · exact D2_shear_curl_time hν hsol h

theorem zero_corrected_identity (ν : ℝ) :
    CorrectedIdentity ν (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  intro θ ht
  constructor
  · simp [TestTermsIntegrable]
  · simp [A,B,L,F,P]

theorem zero_whole_energy : FiniteWholeEnergy (fun _ : SpaceTime => (0 : Space)) := by
  refine ⟨0,?_⟩
  intro t ht
  simp

theorem E_without_nonzero_curl_countermodel :
    Smooth (fun _ : SpaceTime => (0 : Space)) ∧ Periodic (fun _ : SpaceTime => (0 : Space)) ∧
      FiniteWholeEnergy (fun _ : SpaceTime => (0 : Space)) ∧
      CorrectedIdentity 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  ⟨contDiffOn_const,fun _ _ _ => rfl,zero_whole_energy,zero_corrected_identity 1⟩

end NSContinuation
