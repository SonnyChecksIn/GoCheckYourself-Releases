import NavierStokes.PeriodicUniqueness
import NavierStokes.R3.ProblemStatement

/- Derived from NavierStokes.PeriodicUniqueness in the copied
OpenAI-based tree, Apache-2.0 (LICENSE and NOTICE in b).
Changes by GCY, 2026: add an explicit viscosity parameter and retain
the exact spatial integration proof. No energy estimate is an axiom or hypothesis.
-/
noncomputable section
open Set
open scoped Topology BigOperators ContDiff InnerProductSpace
namespace NSLemmas.PositiveTime
open NavierStokes NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration NavierStokes.PeriodicUniqueness

theorem viscous_difference_equation {ν : ℝ} {u v : VelocityField} {p q : PressureField} {t : ℝ} {x : Space}
    (hu : ContDiff ℝ ∞ (fun y : Space => u (t, y)))
    (hv : ContDiff ℝ ∞ (fun y : Space => v (t, y)))
    (hp : ContDiff ℝ ∞ (fun y : Space => p (t, y)))
    (hq : ContDiff ℝ ∞ (fun y : Space => q (t, y)))
    (htu : DifferentiableAt ℝ (fun s : ℝ => u (s, x)) t)
    (htv : DifferentiableAt ℝ (fun s : ℝ => v (s, x)) t)
    (hNS : NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x) :
    temporalDerivative (u - v) t x = ν • spatialLaplacian (u - v) t x -
      spatialDerivative u t x ((u - v) (t, x)) -
      spatialDerivative (u - v) t x (v (t, x)) - pressureGradient (p - q) t x := by
  have ha := advection_difference hu hv x
  rw [temporalDerivative_sub htu htv, spatialLaplacian_sub hu hv,
    pressureGradient_sub hp hq, smul_sub]
  unfold NavierStokesR3.ProblemStatement.navierStokesResidual at hNS
  have heq := sub_eq_zero.mpr hNS
  rw [show temporalDerivative u t x + advection u t x - ν • spatialLaplacian u t x +
      pressureGradient p t x -
      (temporalDerivative v t x + advection v t x - ν • spatialLaplacian v t x +
        pressureGradient q t x) =
      temporalDerivative u t x - temporalDerivative v t x +
        (advection u t x - advection v t x) -
        (ν • spatialLaplacian u t x - ν • spatialLaplacian v t x) +
        (pressureGradient p t x - pressureGradient q t x) by abel, ha] at heq
  apply sub_eq_zero.mp
  convert! heq using 1
  abel

theorem viscous_energy_balance {ν : ℝ} {u v : VelocityField} {p q : PressureField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : Space => u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : Space => v (t, x)))
    (hp : ContDiff ℝ ∞ (fun x : Space => p (t, x)))
    (hq : ContDiff ℝ ∞ (fun x : Space => q (t, x)))
    (hpu : UnitPeriods (fun x : Space => u (t, x)))
    (hpv : UnitPeriods (fun x : Space => v (t, x)))
    (hpp : UnitPeriods (fun x : Space => p (t, x)))
    (hpq : UnitPeriods (fun x : Space => q (t, x)))
    (hdu : ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ x, spatialDivergence v t x = 0)
    (htu : ∀ x, DifferentiableAt ℝ (fun s : ℝ => u (s, x)) t)
    (htv : ∀ x, DifferentiableAt ℝ (fun s : ℝ => v (s, x)) t)
    (hNS : ∀ x, NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x) :
    energyRate u v t = -2 * ν * dissipation (u - v) t - 2 * coupling u (u - v) t := by
  have hw : ContDiff ℝ ∞ (fun x : Space => (u - v) (t, x)) := hu.sub hv
  have hpw : UnitPeriods (fun x : Space => (u - v) (t, x)) := unitPeriods_sub hpu hpv
  have hdw : ∀ x, spatialDivergence (u - v) t x = 0 := by
    intro x
    rw [spatialDivergence_sub hu hv, hdu x, hdv x, sub_self]
  have hL := (hw.inner ℝ (spatialLaplacian_contDiff hw)).continuous
  have hLN : Continuous (fun x : Space => ν * ⟪(u - v) (t,x), spatialLaplacian (u - v) t x⟫_ℝ) := continuous_const.mul hL
  have hN := (hw.inner ℝ ((hu.fderiv_right (by simp [ENat.coe_top_add_one])).clm_apply hw)).continuous
  have hT := (hw.inner ℝ ((hw.fderiv_right (by simp [ENat.coe_top_add_one])).clm_apply hv)).continuous
  have hP := (hw.inner ℝ (pressureGradient_contDiff (p := p - q) (t := t) (hp.sub hq))).continuous
  have hEq : (fun x => ⟪(u - v) (t, x), temporalDerivative (u - v) t x⟫_ℝ) =
      (fun x => ν * ⟪(u - v) (t, x), spatialLaplacian (u - v) t x⟫_ℝ -
        ⟪(u - v) (t, x), spatialDerivative u t x ((u - v) (t, x))⟫_ℝ -
        ⟪(u - v) (t, x), spatialDerivative (u - v) t x (v (t, x))⟫_ℝ -
        ⟪(u - v) (t, x), pressureGradient (p - q) t x⟫_ℝ) := by
    funext x
    rw [viscous_difference_equation hu hv hp hq (htu x) (htv x) (hNS x)]
    simp only [inner_sub_right, real_inner_smul_right]
  unfold energyRate
  rw [cubeIntegral_const_mul, hEq]
  change 2 * cubeIntegral (fun x =>
    ν * ⟪(u - v) (t, x), spatialLaplacian (u - v) t x⟫_ℝ -
    ⟪(u - v) (t, x), fderiv ℝ (fun y => u (t, y)) x ((u - v) (t, x))⟫_ℝ -
    ⟪(u - v) (t, x), fderiv ℝ (fun y => (u - v) (t, y)) x (v (t, x))⟫_ℝ -
    ⟪(u - v) (t, x), pressureGradient (p - q) t x⟫_ℝ) = _
  rw [cubeIntegral_sub ((hLN.fun_sub hN).fun_sub hT) hP, cubeIntegral_sub (hLN.fun_sub hN) hT,
    cubeIntegral_sub hLN hN, cubeIntegral_const_mul, cubeIntegral_laplacian_energy hw hpw,
    cubeIntegral_transport_energy_zero hw hv hpw hpv hdv,
    cubeIntegral_pressure_energy_zero hw (hp.sub hq) hpw (unitPeriods_sub hpp hpq) hdw]
  simp only [sub_zero, dissipation, coupling, spatialDerivative]
  ring

theorem viscous_energy_rate_le {ν : ℝ} (hν : 0 ≤ ν) {u v : VelocityField} {p q : PressureField} {t B : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : Space => u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : Space => v (t, x)))
    (hp : ContDiff ℝ ∞ (fun x : Space => p (t, x)))
    (hq : ContDiff ℝ ∞ (fun x : Space => q (t, x)))
    (hpu : UnitPeriods (fun x : Space => u (t, x)))
    (hpv : UnitPeriods (fun x : Space => v (t, x)))
    (hpp : UnitPeriods (fun x : Space => p (t, x)))
    (hpq : UnitPeriods (fun x : Space => q (t, x)))
    (hdu : ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ x, spatialDivergence v t x = 0)
    (htu : ∀ x, DifferentiableAt ℝ (fun s : ℝ => u (s, x)) t)
    (htv : ∀ x, DifferentiableAt ℝ (fun s : ℝ => v (s, x)) t)
    (hNS : ∀ x, NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x)
    (hB : ∀ y ∈ cube, ‖spatialDerivative u t (toSpace y)‖ ≤ B) :
    energyRate u v t ≤ (2 * B) * energy u v t := by
  rw [viscous_energy_balance hu hv hp hq hpu hpv hpp hpq hdu hdv htu htv hNS]
  have hc := neg_coupling_le_energy hu hv hB
  have hd := dissipation_nonneg (u - v) t
  nlinarith [mul_nonneg hν hd]

end NSLemmas.PositiveTime
