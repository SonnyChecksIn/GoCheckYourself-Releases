                                                                                      
                                                                              
                                                                     
                                                            
                                                                 
  
import RoadBProbe
import JustCheckin.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic

noncomputable section
open scoped BigOperators ContDiff
namespace JustCheckinRoadB0
open JustCheckin

                                                                                   
                                                                       
                                                                    
  
def axialFrequency : Frequency := Pi.single 0 1
def axialA : ℝ := (2 * Real.pi)^2
def derivativeSymbol (a : ℝ) : ℝ := 1 + a + a^2 + a^3
def fourierSymbol (a : ℝ) : ℝ := (1+a)^3
def oneMode : Frequency →₀ ℂ := Finsupp.single axialFrequency 1
def finiteModeEnergy (symbol : ℝ) (c : Frequency →₀ ℂ) : ℝ :=
  c.sum (fun _ z => symbol * ‖z‖^2)
def derivativeModeH3 : ℝ := Real.sqrt (finiteModeEnergy (derivativeSymbol axialA) oneMode)
def fourierModeH3 : ℝ := Real.sqrt (finiteModeEnergy (fourierSymbol axialA) oneMode)

theorem axialA_pos : 0 < axialA := by
  unfold axialA
  positivity

theorem oneMode_nonzero : oneMode ≠ 0 := by
  intro h
  have := congrArg (fun c : Frequency →₀ ℂ => c axialFrequency) h
  simp [oneMode] at this

theorem oneMode_energy (s : ℝ) : finiteModeEnergy s oneMode = s := by
  classical
  simp [finiteModeEnergy, oneMode]

theorem symbol_difference (a : ℝ) :
    fourierSymbol a - derivativeSymbol a = 2*a + 2*a^2 := by
  unfold fourierSymbol derivativeSymbol
  ring

theorem axial_symbol_strict : derivativeSymbol axialA < fourierSymbol axialA := by
  have hp := axialA_pos
  have hd := symbol_difference axialA
  nlinarith [sq_nonneg axialA]

theorem oneMode_norm_distinction : derivativeModeH3 < fourierModeH3 := by
  unfold derivativeModeH3 fourierModeH3
  rw [oneMode_energy, oneMode_energy]
  apply Real.sqrt_lt_sqrt
  · have ha : 0 ≤ axialA := le_of_lt axialA_pos
    unfold derivativeSymbol
    positivity
  · exact axial_symbol_strict

theorem oneMode_not_isometry : derivativeModeH3 ≠ fourierModeH3 :=
  ne_of_lt oneMode_norm_distinction

                                                                                        
def exampleU (_ : Coords) : Coords := Pi.single 0 1
def exampleV (y : Coords) : Coords := Pi.single 1 (Real.cos (2 * Real.pi * y 0))

theorem exampleU_smooth : ContDiff ℝ ∞ exampleU := by
  exact contDiff_const

theorem exampleV_smooth : ContDiff ℝ ∞ exampleV := by
  apply contDiff_pi.2
  intro j
  fin_cases j <;> simp [exampleV, Pi.single_apply] <;> fun_prop

theorem exampleU_periodic : ∀ y i, exampleU (y + Pi.single i 1) = exampleU y := by
  intros
  rfl

theorem exampleV_periodic : ∀ y i, exampleV (y + Pi.single i 1) = exampleV y := by
  intro y i
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [exampleV, Pi.single_apply, mul_add, Real.cos_add_two_pi]

theorem exampleU_divergence : ∀ y, ∑ i : Fin 3,
    (fderiv ℝ exampleU y (Pi.single i 1)) i = 0 := by
  intro y
  have hz : fderiv ℝ exampleU y = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (Pi.single 0 (1 : ℝ) : Coords) y).fderiv
  simp only [hz, ContinuousLinearMap.zero_apply, Pi.zero_apply, Finset.sum_const_zero]

theorem exampleU_nonzero : exampleU 0 ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [exampleU] at this

theorem exampleV_nonzero : exampleV 0 ≠ 0 := by
  intro h
  have := congrFun h 1
  norm_num [exampleV] at this

theorem exampleV_half : exampleV (Pi.single 0 (1/2)) 1 = -1 := by
  change Real.cos (2 * Real.pi * (1/2)) = -1
  convert Real.cos_pi using 1 <;> congr 1 <;> ring

theorem exampleV_nonconstant : exampleV (Pi.single 0 (1/2)) ≠ exampleV 0 := by
  intro h
  have hh := congrFun h 1
  rw [exampleV_half] at hh
  norm_num [exampleV] at hh

theorem nonzero_periodic_transport :
    JustCheckinRoadBProbe.coordinateTransportPairing exampleU exampleV = 0 := by
  exact JustCheckinRoadBProbe.transplanted_transport_cancellation _ _
    exampleU_smooth exampleV_smooth exampleU_periodic exampleV_periodic exampleU_divergence

                                                                                  
structure IntermediatePeriodic (w : Velocity) (π : Pressure) : Prop where
  velocity_smooth : Smooth w
  pressure_smooth : Smooth π
  velocity_periodic : JustCheckin.Statement.Periodic w
  pressure_periodic : JustCheckin.Statement.Periodic π

theorem intermediate_pressure {w : Velocity} {π : Pressure}
    (h : IntermediatePeriodic w π) : JustCheckin.Statement.Periodic π :=
  h.pressure_periodic

theorem escape_intermediate_pressure {ν : ℝ} {f u w : Velocity} {p π : Pressure}
    {Y : ℝ → Space} (h : JustCheckin.Statement.EscapeConclusion ν f u w p π Y) :
    JustCheckin.Statement.Periodic π :=
  h.base_pressure_periodic

theorem public_intermediate_pressure
    {u f : NavierStokes.ProblemStatement.VelocityField}
    {p : NavierStokes.ProblemStatement.PressureField}
    (h : NavierStokes.ProblemStatement.CandidateProperties u p f) :
    NavierStokes.ProblemStatement.UnitSpatialPeriodsOn (Set.Ico 0 1) p :=
  h.pressure_periodic

theorem constant_pressure_periodic :
    JustCheckin.Statement.Periodic (fun _ : SpaceTime => (1 : ℝ)) := by
  intro z hz j
  rfl

def affinePressure (z : SpaceTime) : ℝ := z.1 0

theorem affine_pressure_not_periodic : ¬ JustCheckin.Statement.Periodic affinePressure := by
  intro h
  have hh := h (0,0) (by simp [domain]) 0
  norm_num [affinePressure] at hh

theorem affine_pressure_rejected :
    ¬ IntermediatePeriodic (fun _ => 0) affinePressure := by
  intro h
  exact affine_pressure_not_periodic h.pressure_periodic

theorem nonzero_pressure_interface :
    IntermediatePeriodic (fun _ => 0) (fun _ => 1) := by
  constructor
  · exact contDiff_const.contDiffOn
  · exact contDiff_const.contDiffOn
  · intro z hz j; rfl
  · exact constant_pressure_periodic


                                                                                
                                                                            
                                                                                  
                                                                               
  
def qSquare (k : Frequency) (j : Fin 3) : ℝ := (2 * Real.pi * (k j : ℝ))^2
def radialSquare (k : Frequency) : ℝ := qSquare k 0 + qSquare k 1 + qSquare k 2
def publicDerivativeWeight (k : Frequency) : ℝ :=
  1 + radialSquare k +
  (qSquare k 0 * qSquare k 1 + qSquare k 0 * qSquare k 2 + qSquare k 1 * qSquare k 2) +
  qSquare k 0 * qSquare k 1 * qSquare k 2 + (radialSquare k)^2 + (radialSquare k)^3
def writtenFourierWeight (k : Frequency) : ℝ := (1 + radialSquare k)^3
def finiteSpectralEnergy (weight : Frequency → ℝ) (c : Frequency →₀ ℂ) : ℝ :=
  c.sum (fun k z => weight k * ‖z‖^2)

theorem axial_frequency_nonzero : axialFrequency ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [axialFrequency] at this

theorem axial_weights :
    publicDerivativeWeight axialFrequency = derivativeSymbol axialA ∧
      writtenFourierWeight axialFrequency = fourierSymbol axialA := by
  constructor <;> simp [publicDerivativeWeight, writtenFourierWeight, radialSquare,
    qSquare, axialFrequency, derivativeSymbol, fourierSymbol, axialA]

theorem finiteSpectral_oneMode (weight : Frequency → ℝ) :
    finiteSpectralEnergy weight oneMode = weight axialFrequency := by
  classical
  simp [finiteSpectralEnergy, oneMode]

theorem oneMode_weighted_norm_distinction :
    Real.sqrt (finiteSpectralEnergy publicDerivativeWeight oneMode) <
      Real.sqrt (finiteSpectralEnergy writtenFourierWeight oneMode) := by
  rw [finiteSpectral_oneMode, finiteSpectral_oneMode, axial_weights.1, axial_weights.2]
  simpa [derivativeModeH3, fourierModeH3, oneMode_energy] using oneMode_norm_distinction


                                                                            
theorem coordinate_integration_by_parts (a b : Coords → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : ∀ y i, a (y + Pi.single i 1) = a y)
    (hpb : ∀ y i, b (y + Pi.single i 1) = b y) (i : Fin 3) :
    (∫ y : Coords in Set.Icc 0 1, a y * fderiv ℝ b y (Pi.single i 1)) =
      -(∫ y : Coords in Set.Icc 0 1, b y * fderiv ℝ a y (Pi.single i 1)) := by
  let A : NavierStokes.ProblemStatement.Space → ℝ := fun x => a (coordinates x)
  let B : NavierStokes.ProblemStatement.Space → ℝ := fun x => b (coordinates x)
  have hA : ContDiff ℝ 1 A :=
    (ha.of_le (by norm_num)).comp coordinates.contDiff
  have hB : ContDiff ℝ 1 B :=
    (hb.of_le (by norm_num)).comp coordinates.contDiff
  have hpA : NavierStokes.PeriodicIntegration.UnitPeriods A := by
    intro x j
    change a (coordinates (x + NavierStokes.ProblemStatement.coordinateVector j)) = a (coordinates x)
    rw [map_add]
    exact hpa _ j
  have hpB : NavierStokes.PeriodicIntegration.UnitPeriods B := by
    intro x j
    change b (coordinates (x + NavierStokes.ProblemStatement.coordinateVector j)) = b (coordinates x)
    rw [map_add]
    exact hpb _ j
  have hd (c : Coords → ℝ) (hc : ContDiff ℝ ∞ c) (y : Coords) :
      NavierStokes.PeriodicIntegration.spatialPartial i (fun x => c (coordinates x))
        (NavierStokes.PeriodicIntegration.toSpace y) =
      fderiv ℝ c y (Pi.single i 1) := by
    have hh := ((hc.differentiable (by norm_num)) y).hasFDerivAt.comp
      (NavierStokes.PeriodicIntegration.toSpace y) coordinates.hasFDerivAt
    change fderiv ℝ (c ∘ coordinates) (NavierStokes.PeriodicIntegration.toSpace y)
      (NavierStokes.ProblemStatement.coordinateVector i) = _
    rw [hh.fderiv]
    rfl
  have h := NavierStokes.PeriodicIntegration.cubeIntegral_mul_partial hA hB hpA hpB i
  change (∫ y : Coords in Set.Icc 0 1,
      a y * NavierStokes.PeriodicIntegration.spatialPartial i B
        (NavierStokes.PeriodicIntegration.toSpace y)) =
    -(∫ y : Coords in Set.Icc 0 1,
      b y * NavierStokes.PeriodicIntegration.spatialPartial i A
        (NavierStokes.PeriodicIntegration.toSpace y)) at h
  simpa only [A, B, hd b hb, hd a ha] using h

theorem transport_cancellation_from_ibp (u v : JustCheckin.Coords → JustCheckin.Coords)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hpu : ∀ y i, u (y + Pi.single i 1) = u y)
    (hpv : ∀ y i, v (y + Pi.single i 1) = v y)
    (hdiv : ∀ y, ∑ i : Fin 3, (fderiv ℝ u y (Pi.single i 1)) i = 0) :
    JustCheckinRoadBProbe.coordinateTransportPairing u v = 0 := by
  classical
  let D (i : Fin 3) (a : JustCheckin.Coords → ℝ) (y : JustCheckin.Coords) :=
    fderiv ℝ a y (Pi.single i 1)
  have hscalar (a : JustCheckin.Coords → ℝ) (ha : ContDiff ℝ ∞ a)
      (hp : ∀ y i, a (y + Pi.single i 1) = a y) (i : Fin 3) :
      (∫ y : JustCheckin.Coords in Set.Icc 0 1, D i a y) = 0 := by
    have h := coordinate_integration_by_parts (fun _ => 1) a
      contDiff_const ha (fun _ _ => rfl) hp i
    simpa [D] using h
  have hui (i : Fin 3) : ContDiff ℝ ∞ (fun y => u y i) := contDiff_pi.mp hu i
  have hvj (j : Fin 3) : ContDiff ℝ ∞ (fun y => v y j) := contDiff_pi.mp hv j
  let flux (i j : Fin 3) (y : JustCheckin.Coords) := u y i * (v y j * v y j)
  have hf (i j : Fin 3) : ContDiff ℝ ∞ (flux i j) := (hui i).mul ((hvj j).mul (hvj j))
  have hfp (i j : Fin 3) : ∀ y k, flux i j (y + Pi.single k 1) = flux i j y := by
    intro y k
    simp only [flux, hpu y k, hpv y k]
  have hflux (i j : Fin 3) :
      (∫ y : JustCheckin.Coords in Set.Icc 0 1, D i (flux i j) y) = 0 :=
    hscalar _ (hf i j) (hfp i j) i
  have hi (i j : Fin 3) : MeasureTheory.IntegrableOn (D i (flux i j)) (Set.Icc 0 1) := by
    have hfc : ContDiff ℝ 1 (flux i j) := (hf i j).of_le (by norm_num)
    exact (hfc.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.integrableOn_Icc
  have hsum :
      (∫ y : JustCheckin.Coords in Set.Icc 0 1, ∑ j : Fin 3, ∑ i : Fin 3, D i (flux i j) y) = 0 := by
    calc
      _ = ∑ j : Fin 3, ∑ i : Fin 3,
          ∫ y : JustCheckin.Coords in Set.Icc 0 1, D i (flux i j) y := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ =>
          MeasureTheory.integrable_finsetSum Finset.univ (fun i _ => hi i j))]
        apply Finset.sum_congr rfl
        intro j _
        exact MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hi i j)
      _ = 0 := by simp only [hflux, Finset.sum_const_zero]
  have hdflux (y : JustCheckin.Coords) (i j : Fin 3) :
      D i (flux i j) y =
        (fderiv ℝ u y (Pi.single i 1)) i * (v y j * v y j) +
          2 * (u y i * fderiv ℝ (fun z => v z j) y (Pi.single i 1) * v y j) := by
    have hui' := (hui i).differentiable (by norm_num) y
    have hvj' := (hvj j).differentiable (by norm_num) y
    have hd := hui'.hasFDerivAt.mul (hvj'.hasFDerivAt.mul hvj'.hasFDerivAt)
    change HasFDerivAt (flux i j) _ y at hd
    dsimp only [D]
    rw [hd.fderiv, fderiv_apply (hu.differentiable (by norm_num) y) i]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hpoint (y : JustCheckin.Coords) :
      (∑ j : Fin 3, ∑ i : Fin 3, D i (flux i j) y) =
        2 * (∑ j : Fin 3, ∑ i : Fin 3,
          u y i * fderiv ℝ (fun z => v z j) y (Pi.single i 1) * v y j) := by
    simp_rw [hdflux, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hdiv y]
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    simp only [Finset.sum_mul]
  simp_rw [hpoint] at hsum
  rw [MeasureTheory.integral_const_mul] at hsum
  unfold JustCheckinRoadBProbe.coordinateTransportPairing
  linarith



theorem nonzero_periodic_transport_from_ibp :
    JustCheckinRoadBProbe.coordinateTransportPairing exampleU exampleV = 0 := by
  exact transport_cancellation_from_ibp _ _ exampleU_smooth exampleV_smooth
    exampleU_periodic exampleV_periodic exampleU_divergence

end JustCheckinRoadB0
