import NavierStokes.PeriodicPaperTheorem
import CubeFourierOperators

/-!
# OpenAI's periodic theorem refutes Tao's Conjecture 1.8

Source: T. Tao, "Localisation and compactness properties of the Navier-Stokes
global regularity problem", arXiv:1108.1165v4 (31 May 2012), Conjecture 1.8, p. 5:
global regularity for periodic data with normalised pressure.

We prove that the Lean reading of Conjecture 1.8 is false, from OpenAI's periodic
corollary (`NavierStokes.PeriodicPaper.periodic_corollary`, already in the book).

## Why the Lean statement implies Tao's (direction of fidelity)

We prove a negation, so we need
* (D) every Lean data set is a Tao data set (Lean data may ask MORE than Tao), and
* (S) every Tao solution is a Lean solution (Lean solutions may ask LESS than Tao).

Data (Tao, Definition 1.1 p. 2 and the periodic clause pp. 2-3):
* `0 < T`: Tao's `0 < T < ∞` (a real number is finite).
* `u0` smooth (`ContDiff ℝ ∞`, all finite orders), divergence free, 1-periodic: as Tao,
  with period L = 1 (a special case of Tao's L; Remark 1.2 allows normalising L = 1).
* `f` smooth on all of `ℝ × ℝ³` (STRONGER than Tao's smoothness on `[0,T] × ℝ³`) and
  1-periodic for `t ∈ [0,T]` (as Tao). No condition on `div f` or on the mean of `f`, as Tao.
  Restricting `f` to `[0,T] × ℝ³` gives Tao's data, so (D) holds.

Solution (Tao p. 3, viscosity 1 by footnote 3 p. 4):
* `u`, `p` are total functions on `ℝ × ℝ³`; every clause below only reads their values on
  `[0,T] × ℝ³`, so any extension of a Tao solution can be used.
* smooth on the closed slab, `ContDiffOn ℝ ∞ _ (Icc 0 T ×ˢ univ)`: implied by Tao's smoothness
  on `[0,T] × ℝ³` (standard fact, not formalised here).
* Navier-Stokes with viscosity 1 only for `0 < t < T` (Tao asks `[0,T]`: WEAKER, so (S) holds).
* `div u = 0` on `[0,T] × ℝ³`, `u(0) = u0`, `u` 1-periodic on `[0,T]`: as Tao. The period of
  the solution is the period of the data, as in Tao.
* Pressure, three readings, from weakest to literal:
  - `PeriodicPressure`: `p` 1-periodic on `[0,T]` (no normalisation at all);
  - `NormalisedA`: periodic and of mean zero at each time;
  - `NormalisedB`: Tao's equation (9) p. 5, coefficient by coefficient, in the convention
    `f̂(k) = ∫_{[0,1]³} e^{-2πi k·x} f(x) dx` (`ForcedBreakdownCube.cubeTransform`; the sign is fixed by
    `ForcedBreakdownCube.cubeTransform_partial`: the transform of `∂ᵢf` is `2πi kᵢ f̂`).
  Tao's (9) gives a periodic, mean-zero pressure (the definition of `Δ⁻¹` alone), so a Tao
  solution meets all three; B implies A implies periodic. Refuting the periodic reading
  therefore refutes all three.

The proof only uses periodicity of the competitor's pressure. Its content is OpenAI's
corollary plus classical uniqueness on the torus (both already in the book).
-/

noncomputable section

open Set NavierStokes.ProblemStatement
open scoped ContDiff

namespace TaoConjecture18

/-- Tao, arXiv:1108.1165v4, Definition 1.1 (p. 2) with the periodicity clause (pp. 2-3),
period 1 (Remark 1.2). The force is asked to be smooth on all of space-time. -/
structure PeriodicData (u0 : Space → Space) (f : VelocityField) (T : ℝ) : Prop where
  time_pos : 0 < T
  u0_smooth : ContDiff ℝ ∞ u0
  u0_divfree : ∀ x : Space,
    (∑ i : Fin 3, (fderiv ℝ u0 x (coordinateVector i)) i) = 0
  u0_periodic : ∀ x : Space, ∀ i : Fin 3, u0 (x + coordinateVector i) = u0 x
  f_smooth : ContDiff ℝ ∞ f
  f_periodic : UnitSpatialPeriodsOn (Icc 0 T) f

/-- Weakest pressure reading: periodic with the period of the data, no normalisation. -/
def PeriodicPressure (T : ℝ) (p : PressureField) : Prop :=
  UnitSpatialPeriodsOn (Icc 0 T) p

/-- Pressure reading A: periodic and of mean zero over the unit cube at every time. -/
def NormalisedA (T : ℝ) (p : PressureField) : Prop :=
  UnitSpatialPeriodsOn (Icc 0 T) p ∧
  ∀ t ∈ Icc 0 T, ForcedBreakdownCube.cubeTransform (fun x => ((p (t, x) : ℝ) : ℂ)) 0 = 0

/-- Pressure reading B: Tao's (9), p = -Δ⁻¹∂ᵢ∂ⱼ(uᵢuⱼ) + Δ⁻¹∇·f, on Fourier coefficients:
for k ≠ 0, p̂ = (-Σᵢⱼ kᵢkⱼ (uᵢuⱼ)^ - (i/2π) Σᵢ kᵢ f̂ᵢ) / |k|², and p̂(0) = 0. -/
def NormalisedB (T : ℝ) (u f : VelocityField) (p : PressureField) : Prop :=
  UnitSpatialPeriodsOn (Icc 0 T) p ∧
  ∀ t ∈ Icc 0 T, ∀ k : ZeroModeAttempt.Frequency,
    ForcedBreakdownCube.cubeTransform (fun x => ((p (t, x) : ℝ) : ℂ)) k =
      if k = 0 then 0 else
        (-(∑ i : Fin 3, ∑ j : Fin 3, ((k i : ℂ) * (k j : ℂ)) *
              ForcedBreakdownCube.cubeTransform
                (fun x => (((u (t, x)) i * (u (t, x)) j : ℝ) : ℂ)) k)
          - (Complex.I / (2 * (Real.pi : ℂ))) * ∑ i : Fin 3, (k i : ℂ) *
              ForcedBreakdownCube.cubeTransform (fun x => (((f (t, x)) i : ℝ) : ℂ)) k)
        / ((∑ i : Fin 3, ((k i : ℝ)) ^ 2 : ℝ) : ℂ)

/-- Tao p. 3: a smooth periodic solution on [0, T] at viscosity 1, with pressure
condition `N`. The equation is asked only for 0 < t < T. -/
structure SmoothPeriodicSolution (N : PressureField → Prop) (u0 : Space → Space)
    (f : VelocityField) (T : ℝ) (u : VelocityField) (p : PressureField) : Prop where
  u_smooth : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ univ)
  p_smooth : ContDiffOn ℝ ∞ p (Icc 0 T ×ˢ univ)
  navier_stokes : ∀ t ∈ Ioo 0 T, ∀ x : Space,
    NavierStokesR3.ProblemStatement.navierStokesResidual 1 u p t x = f (t, x)
  divergence_free : ∀ t ∈ Icc 0 T, ∀ x : Space, spatialDivergence u t x = 0
  initial : ∀ x : Space, u (0, x) = u0 x
  u_periodic : UnitSpatialPeriodsOn (Icc 0 T) u
  p_normalised : N p

/-- Conjecture 1.8 with the weakest pressure reading (periodic only). -/
def Conjecture18P : Prop :=
  ∀ (u0 : Space → Space) (f : VelocityField) (T : ℝ), PeriodicData u0 f T →
    ∃ u p, SmoothPeriodicSolution (PeriodicPressure T) u0 f T u p

/-- Tao's Conjecture 1.8 (p. 5), reading A. -/
def Conjecture18A : Prop :=
  ∀ (u0 : Space → Space) (f : VelocityField) (T : ℝ), PeriodicData u0 f T →
    ∃ u p, SmoothPeriodicSolution (NormalisedA T) u0 f T u p

/-- Tao's Conjecture 1.8 (p. 5), reading B (literal (9)). -/
def Conjecture18B : Prop :=
  ∀ (u0 : Space → Space) (f : VelocityField) (T : ℝ), PeriodicData u0 f T →
    ∃ u p, SmoothPeriodicSolution (fun p => NormalisedB T u f p) u0 f T u p

/-! ### The readings are ordered: B ⇒ A ⇒ periodic -/

theorem NormalisedB.toA {T : ℝ} {u f : VelocityField} {p : PressureField}
    (h : NormalisedB T u f p) : NormalisedA T p :=
  ⟨h.1, fun t ht => by simpa using h.2 t ht 0⟩

theorem NormalisedA.toPeriodic {T : ℝ} {p : PressureField}
    (h : NormalisedA T p) : PeriodicPressure T p := h.1

/-! ### The definitions are not vacuous: zero data has the zero solution -/

theorem zero_data {T : ℝ} (hT : 0 < T) :
    PeriodicData (fun _ => 0) (fun _ => 0) T where
  time_pos := hT
  u0_smooth := contDiff_const
  u0_divfree := by intro x; simp
  u0_periodic := fun _ _ => rfl
  f_smooth := contDiff_const
  f_periodic := fun _ _ _ _ => rfl

theorem zero_solution_B {T : ℝ} :
    SmoothPeriodicSolution (fun p => NormalisedB T (fun _ => 0) (fun _ => 0) p)
      (fun _ => 0) (fun _ => 0) T (fun _ => 0) (fun _ => 0) where
  u_smooth := contDiffOn_const
  p_smooth := contDiffOn_const
  navier_stokes := by
    intro t _ x
    simp [NavierStokesR3.ProblemStatement.navierStokesResidual, temporalDerivative,
      advection, spatialLaplacian, spatialDerivative, pressureGradient]
  divergence_free := by
    intro t _ x
    simp [spatialDivergence, spatialDerivative]
  initial := fun _ => rfl
  u_periodic := fun _ _ _ _ => rfl
  p_normalised := by
    refine ⟨fun _ _ _ _ => rfl, ?_⟩
    intro t _ k
    simp [ForcedBreakdownCube.cubeTransform, NavierStokes.PeriodicIntegration.cubeIntegral]

theorem zero_solution_A {T : ℝ} :
    SmoothPeriodicSolution (NormalisedA T)
      (fun _ => 0) (fun _ => 0) T (fun _ => 0) (fun _ => 0) :=
  { zero_solution_B (T := T) with p_normalised := zero_solution_B.p_normalised.toA }

/-! ### The bridge -/

/-- OpenAI's data at viscosity 1 (zero start, force `F`) form a Tao periodic data set
for every positive time `T`. -/
theorem candidate_data {U F : VelocityField} {P : PressureField} {K : Set Space}
    (h : NavierStokes.PeriodicPaper.CandidateProperties 1 U P F K) {T : ℝ} (hT : 0 < T) :
    PeriodicData (fun _ => 0) F T where
  time_pos := hT
  u0_smooth := contDiff_const
  u0_divfree := by intro x; simp
  u0_periodic := fun _ _ => rfl
  f_smooth := h.force_smooth
  f_periodic := fun t ht x i => h.force_periodic t ht.1 x i

/-- Core: no smooth periodic competitor (velocity and pressure periodic) for OpenAI's force
and zero start exists on `[0, T]` once `T ≥ 1`. Mirrors
`NavierStokes.PeriodicViscosity.excludes_global_solution` on the closed slab. -/
theorem no_solution_of_candidate {U F : VelocityField} {P : PressureField} {K : Set Space}
    (h : NavierStokes.PeriodicPaper.CandidateProperties 1 U P F K)
    {T : ℝ} (hT : 1 ≤ T) {v : VelocityField} {q : PressureField}
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ univ))
    (hq : ContDiffOn ℝ ∞ q (Icc 0 T ×ˢ univ))
    (hpv : UnitSpatialPeriodsOn (Icc 0 T) v)
    (hpq : UnitSpatialPeriodsOn (Icc 0 T) q)
    (hvzero : ∀ x : Space, v (0, x) = 0)
    (hdv : ∀ t ∈ Icc 0 T, ∀ x : Space, spatialDivergence v t x = 0)
    (hNSv : ∀ t ∈ Ioo 0 T, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual 1 v q t x = F (t, x)) :
    False := by
  have hsub1 : Icc (0 : ℝ) 1 ×ˢ (univ : Set Space) ⊆ Icc 0 T ×ˢ univ :=
    fun z hz => ⟨⟨hz.1.1, hz.1.2.trans hT⟩, hz.2⟩
  apply NavierStokes.MaximalLifespan.unbounded_excludes_continuous_extension
    h.speed_unbounded (hv.continuousOn.mono hsub1)
  · intro t ht x i
    exact hpv t ⟨ht.1, ht.2.trans hT⟩ x i
  · intro t ht x
    have htT : t < T := lt_of_lt_of_le ht.2 hT
    have hsubu : NavierStokes.PeriodicUniqueness.slab 0 t ⊆ preSingularDomain :=
      fun z hz => ⟨⟨hz.1.1, hz.1.2.trans_lt ht.2⟩, hz.2⟩
    have hsubv : NavierStokes.PeriodicUniqueness.slab 0 t ⊆ Icc 0 T ×ˢ univ :=
      fun z hz => ⟨⟨hz.1.1, hz.1.2.trans htT.le⟩, hz.2⟩
    have hagree : ∀ r ∈ Icc (0 : ℝ) t, ∀ y : Space, U (r, y) = v (r, y) := by
      apply NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc one_pos
        (h.velocity_smooth.mono hsubu) (hv.mono hsubv)
        (h.pressure_smooth.mono hsubu) (hq.mono hsubv)
      · intro r hr y i
        exact h.velocity_periodic r ⟨hr.1, hr.2.trans_lt ht.2⟩ y i
      · intro r hr y i
        exact hpv r ⟨hr.1, hr.2.trans htT.le⟩ y i
      · intro r hr y i
        exact h.pressure_periodic r ⟨hr.1, hr.2.trans_lt ht.2⟩ y i
      · intro r hr y i
        exact hpq r ⟨hr.1, hr.2.trans htT.le⟩ y i
      · intro r hr y
        exact h.divergence_free r ⟨hr.1.le, hr.2.trans ht.2⟩ y
      · intro r hr y
        exact hdv r ⟨hr.1.le, hr.2.le.trans htT.le⟩ y
      · intro r hr y
        exact h.navier_stokes r ⟨hr.1, hr.2.trans ht.2⟩ y
      · intro r hr y
        exact hNSv r ⟨hr.1, hr.2.trans htT⟩ y
      · intro y
        exact (h.zero_initial_velocity y).trans (hvzero y).symm
    exact hagree t ⟨ht.1, le_rfl⟩ x

/-- The witness, in the strongest form proved here: one force `F`, smooth and 1-periodic,
such that for every `T > 0` the data (0, F, T) are Tao periodic data, and for every
`T ≥ 1` there is no smooth periodic solution, even with the pressure only asked to be
periodic (no normalisation). -/
theorem conjecture18_counterexample :
    ∃ F : VelocityField,
      (∀ T : ℝ, 0 < T → PeriodicData (fun _ => 0) F T) ∧
      ∀ T : ℝ, 1 ≤ T → ¬ ∃ u p,
        SmoothPeriodicSolution (PeriodicPressure T) (fun _ => 0) F T u p := by
  obtain ⟨U, P, F, K, h, -⟩ := NavierStokes.PeriodicPaper.periodic_corollary 1 one_pos
  refine ⟨F, fun T hT => candidate_data h hT, ?_⟩
  rintro T hT ⟨v, q, hs⟩
  exact no_solution_of_candidate h hT hs.u_smooth hs.p_smooth hs.u_periodic
    hs.p_normalised hs.initial hs.divergence_free hs.navier_stokes

/-- The plan's witness form, reading A, with T = 2. -/
theorem conjecture18_witness :
    ∃ (u0 : Space → Space) (f : VelocityField) (T : ℝ), PeriodicData u0 f T ∧
      ¬ ∃ u p, SmoothPeriodicSolution (NormalisedA T) u0 f T u p := by
  obtain ⟨F, hdata, hno⟩ := conjecture18_counterexample
  refine ⟨fun _ => 0, F, 2, hdata 2 two_pos, ?_⟩
  rintro ⟨v, q, hs⟩
  exact hno 2 one_le_two ⟨v, q, { hs with p_normalised := hs.p_normalised.toPeriodic }⟩

/-- Conjecture 1.8 is false with the pressure only asked to be periodic. -/
theorem not_conjecture18P : ¬ Conjecture18P := by
  intro hconj
  obtain ⟨F, hdata, hno⟩ := conjecture18_counterexample
  exact hno 2 one_le_two (hconj _ F 2 (hdata 2 two_pos))

/-- Conjecture 1.8 is false, reading A (periodic, mean-zero pressure). -/
theorem not_conjecture18A : ¬ Conjecture18A := by
  intro hconj
  obtain ⟨F, hdata, hno⟩ := conjecture18_counterexample
  obtain ⟨v, q, hs⟩ := hconj _ F 2 (hdata 2 two_pos)
  exact hno 2 one_le_two ⟨v, q, { hs with p_normalised := hs.p_normalised.toPeriodic }⟩

/-- Conjecture 1.8 is false, reading B (Tao's equation (9) literally). -/
theorem not_conjecture18B : ¬ Conjecture18B := by
  intro hconj
  obtain ⟨F, hdata, hno⟩ := conjecture18_counterexample
  obtain ⟨v, q, hs⟩ := hconj _ F 2 (hdata 2 two_pos)
  exact hno 2 one_le_two
    ⟨v, q, { hs with p_normalised := hs.p_normalised.toA.toPeriodic }⟩

end TaoConjecture18

#print axioms TaoConjecture18.conjecture18_counterexample
#print axioms TaoConjecture18.conjecture18_witness
#print axioms TaoConjecture18.not_conjecture18P
#print axioms TaoConjecture18.not_conjecture18A
#print axioms TaoConjecture18.not_conjecture18B
#print axioms TaoConjecture18.zero_solution_A
#print axioms TaoConjecture18.zero_solution_B
#print axioms NavierStokes.PeriodicPaper.periodic_corollary
