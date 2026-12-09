                                             
                                                      
                                                         
                                                             
                                                              
                                                                
import JustCheckin.FieldReconstruction
import JustCheckin.Statement
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff Topology
namespace JustCheckin.A3
open JustCheckin Statement
attribute [local instance] Classical.propDecidable

def slab (T : ℝ) : Set SpaceTime := univ ×ˢ Icc (0 : ℝ) T
def slabDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : SpaceTime → E) (z : SpaceTime) : SpaceTime →L[ℝ] E :=
  fderivWithin ℝ F (slab T) z
def slabPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (j : Fin 3) (F : SpaceTime → E) (z : SpaceTime) : E :=
  slabDerivative T F z (spatialDirection j)
def slabTimePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : SpaceTime → E) (z : SpaceTime) : E :=
  slabDerivative T F z timeDirection
def slabLaplacian (T : ℝ) (u : Velocity) (z : SpaceTime) : Space :=
  ∑ j : Fin 3, slabPartial T j (slabPartial T j u) z
def slabGradient (T : ℝ) (p : Pressure) (z : SpaceTime) : Space :=
  coordinates.symm (fun j => slabPartial T j p z)
def slabDivergence (T : ℝ) (u : Velocity) (z : SpaceTime) : ℝ :=
  ∑ j : Fin 3, slabPartial T j u z j
def slabAdvection (T : ℝ) (u v : Velocity) (z : SpaceTime) : Space :=
  slabDerivative T v z (u z, 0)
def slabResidual (ν T : ℝ) (h u : Velocity) (π : Pressure) (z : SpaceTime) : Space :=
  slabTimePartial T u z + slabAdvection T u u z -
    ν • slabLaplacian T u z + slabGradient T π z - h z
def PeriodicOn {E : Type*} (T : ℝ) (F : SpaceTime → E) : Prop :=
  ∀ z ∈ slab T, ∀ j : Fin 3, F (z.1 + EuclideanSpace.single j 1, z.2) = F z
def spatialMean (u : Velocity) (t : ℝ) : Space := cubeIntegral (fun x => u (x,t))
def scalarMean (π : Pressure) (t : ℝ) : ℝ := cubeIntegral (fun x => π (x,t))

structure SmoothDatum (v : Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ v
  periodic : ∀ x j, v (x + EuclideanSpace.single j 1) = v x
  mean_zero : cubeIntegral v = 0
  divergence_zero : ∀ x, ∑ j : Fin 3, (fderiv ℝ v x (EuclideanSpace.single j 1)) j = 0

structure SlabForce (T : ℝ) (h : Velocity) : Prop where
  smooth : ContDiffOn ℝ ∞ h (slab T)
  periodic : PeriodicOn T h
  mean_zero : ∀ t ∈ Icc (0 : ℝ) T, spatialMean h t = 0

structure GlobalForce (h : Velocity) : Prop where
  smooth : Smooth h
  periodic : Statement.Periodic h
  mean_zero : ∀ t ∈ times, spatialMean h t = 0

structure LocalClassical (ν T : ℝ) (h : Velocity) (v0 : Space → Space)
    (u : Velocity) (π : Pressure) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u (slab T)
  pressure_smooth : ContDiffOn ℝ ∞ π (slab T)
  velocity_periodic : PeriodicOn T u
  pressure_periodic : PeriodicOn T π
  mean_velocity : ∀ t ∈ Icc (0 : ℝ) T, spatialMean u t = 0
  mean_pressure : ∀ t ∈ Icc (0 : ℝ) T, scalarMean π t = 0
  initial_trace : ∀ x, u (x,0) = v0 x
  momentum : ∀ z ∈ slab T, slabResidual ν T h u π z = 0
  incompressible : ∀ z ∈ slab T, slabDivergence T u z = 0

structure GlobalClassical (ν : ℝ) (h : Velocity) (v0 : Space → Space)
    (u : Velocity) (π : Pressure) : Prop where
  velocity_smooth : Smooth u
  pressure_smooth : Smooth π
  velocity_periodic : Statement.Periodic u
  pressure_periodic : Statement.Periodic π
  mean_velocity : ∀ t ∈ times, spatialMean u t = 0
  mean_pressure : ∀ t ∈ times, scalarMean π t = 0
  initial_trace : ∀ x, u (x,0) = v0 x
  momentum : ∀ z ∈ domain, Statement.residual ν h u π z = 0
  incompressible : ∀ z ∈ domain, Statement.divergence u z = 0

def dataMatch (v0 : Space → Space) (u0 : H3Vec) : Prop :=
  ∀ k, physicalCoefficient u0 k = Statement.fourierCoefficient v0 k
def projectedCoefficient (h : Velocity) (t : ℝ) (k : Frequency) : CSpace :=
  lerayMode k (Statement.fourierCoefficient (fun x => h (x,t)) k)
def forceMatch {T : ℝ} (h : Velocity) (H : A1.Path T) : Prop :=
  ∀ t : Icc (0 : ℝ) T, ∀ k, physicalCoefficient (H t) k = projectedCoefficient h t k
def Mild {T : ℝ} (ν : ℝ) (u0 : H3Vec) (H w : A1.Path T) : Prop :=
  ∀ t, w t = A1.linear ν u0 H t - A1.nonlinear ν w w t
def physicalPath {T : ℝ} (w : A1.Path T) : Velocity :=
  fun z => A2.realField (A1.evalPath w z.2) (coordinates z.1)
def tensorCoefficient (F : Coords → CTensor) (k : Frequency) : CTensor :=
  ∫ x in A2.cube, A2.character (-k) x • F x
def modeRHS {T : ℝ} (ν : ℝ) (H w : A1.Path T) (t : Icc (0 : ℝ) T)
    (k : Frequency) : CSpace :=
  (-(ν * 4 * Real.pi^2 * kSq k : ℝ) : ℂ) • physicalCoefficient (w t) k +
    physicalCoefficient (H t) k -
    lerayMode k (divergenceLinear k (physicalTensorCoefficient (A1.tensorProduct (w t) (w t)) k))

def poissonMode (k : Frequency) (v : CSpace) : ℂ :=
  if k = 0 then 0 else -(Complex.I / (2 * (Real.pi : ℂ) * (kSq k : ℂ))) * frequencyDot k v
def periodicPressure (b : Velocity) : Pressure := fun z =>
  (∑' k : Frequency, A2.character k (coordinates z.1) *
    poissonMode k (Statement.fourierCoefficient (fun x => b (x,z.2)) k)).re
structure PressurePotential (T : ℝ) (b : Velocity) (π : Pressure) : Prop where
  smooth : ContDiffOn ℝ ∞ π (slab T)
  periodic : PeriodicOn T π
  mean_zero : ∀ t ∈ Icc (0 : ℝ) T, scalarMean π t = 0
  gradient_coefficients : ∀ t ∈ Icc (0 : ℝ) T, ∀ k,
    Statement.fourierCoefficient (fun x => slabGradient T π (x,t)) k =
      Statement.fourierCoefficient (fun x => b (x,t)) k - projectedCoefficient b t k

def pressureSlope (f : Velocity) (Y : ℝ → Space) (t : ℝ) : Space :=
  Statement.meanForce f t - Statement.acceleration Y t
def affinePressure (a : ℝ → Space) : Pressure := fun z => inner ℝ (a z.2) z.1
def pullPressure (π : Pressure) (Y a : ℝ → Space) : Pressure :=
  fun z => π (z.1 - Y z.2,z.2) + inner ℝ (a z.2) z.1
def pullVelocity (w : Velocity) (Y : ℝ → Space) : Velocity :=
  fun z => w (z.1 - Y z.2,z.2) + Statement.speed Y z.2
def movedForce (f : Velocity) (Y : ℝ → Space) : Velocity :=
  fun z => Statement.centeredForce f (z.1 + Y z.2,z.2)
def timeShift {E : Type*} (t0 : ℝ) (F : SpaceTime → E) : SpaceTime → E :=
  fun z => F (z.1,t0 + z.2)

def scalarH (ν D K : ℝ) : ℝ := (1 + (ν + 2) * D) * K + 8 * D^2 * K^2
def scalarW (ν D K : ℝ) : ℝ := 1 + 40 * D * K + 24 * scalarH ν D K / (ν * Real.pi^2)
def flat (s : ℝ) : ℝ := if 0 < s then Real.exp (-1/s) else 0
def step (s : ℝ) : ℝ := flat s / (flat s + flat (1-s))
def rho (s : ℝ) : ℝ := step (2*s)
def chi (s : ℝ) : ℝ := step (2*s-1)
def driftPathWith (W : ℝ) (t : ℝ) : Space :=
  (W * ∫ s in Icc (0 : ℝ) t, rho (W*s)) • Statement.driftDirection
def chosenDrift (ν : ℝ) (f : Velocity) : ℝ → Space := driftPathWith (Statement.escapeSpeed ν f)
def realify (v : CSpace) : Space := coordinates.symm (fun j => (v j).re)
def primitiveMode (f : Velocity) (t : ℝ) (k : Frequency) : CSpace :=
  if k = 0 then 0 else
    ((2 * (Real.pi : ℂ) * Complex.I *
      (inner ℝ (frequencyReal k) Statement.driftDirection : ℝ))⁻¹) •
        Statement.fourierCoefficient (fun x => Statement.centeredForce f (x,t)) k
def primitive (f : Velocity) : Velocity := fun z =>
  realify (∑' k : Frequency, A2.character k (coordinates z.1) • primitiveMode f z.2 k)
def projectField (F : Velocity) : Velocity := fun z =>
  realify (∑' k : Frequency, A2.character k (coordinates z.1) • projectedCoefficient F z.2 k)
def responseA (ν : ℝ) (f : Velocity) : Velocity := fun z =>
  (chi (Statement.escapeSpeed ν f * z.2) / Statement.escapeSpeed ν f) •
    primitive f (z.1 + chosenDrift ν f z.2,z.2)
def responseB (ν : ℝ) (f : Velocity) : Velocity := fun z =>
  (1 - chi (Statement.escapeSpeed ν f * z.2)) • movedForce f (chosenDrift ν f) z -
    deriv chi (Statement.escapeSpeed ν f * z.2) • primitive f (z.1 + chosenDrift ν f z.2,z.2) -
    (chi (Statement.escapeSpeed ν f * z.2) / Statement.escapeSpeed ν f) •
      Statement.timePartial (primitive f) (z.1 + chosenDrift ν f z.2,z.2)
def corrector (ν : ℝ) (f : Velocity) : Velocity := projectField (responseA ν f)
def advection (u v : Velocity) (z : SpaceTime) : Space := Statement.derivative v z (u z,0)
def responseForce (ν : ℝ) (f : Velocity) : Velocity := fun z =>
  ν • Statement.laplacian (corrector ν f) z + projectField (responseB ν f) z -
    projectField (advection (corrector ν f) (corrector ν f)) z
def hnorm (r : ℕ) (u : Velocity) (t : ℝ) : ℝ :=
  Statement.sobolevNorm r (fun x => u (x,t))
def beta (ν : ℝ) (f : Velocity) (t : ℝ) : ℝ := 20 * hnorm 4 (corrector ν f) t
def qForce (ν : ℝ) (f : Velocity) (t : ℝ) : ℝ := hnorm 3 (responseForce ν f) t
def dissipation (u : Velocity) (t : ℝ) : ℝ :=
  ∑' k : Frequency, 4 * Real.pi^2 * kSq k * lambda k^6 *
    ‖Statement.fourierCoefficient (fun x => u (x,t)) k‖^2
def J3 (u : Velocity) : Velocity := fun z =>
  realify (∑' k : Frequency, A2.character k (coordinates z.1) •
    ((lambda k^3 : ℝ) : ℂ) • Statement.fourierCoefficient (fun x => u (x,z.2)) k)
def l2norm (u : Velocity) (t : ℝ) : ℝ :=
  Real.sqrt (Statement.cubeIntegral (fun x => ‖u (x,t)‖^2))
def commutator (u v : Velocity) : Velocity := fun z =>
  J3 (advection u v) z - advection u (J3 v) z

end JustCheckin.A3
