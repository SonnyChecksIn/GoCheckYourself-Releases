                                                 
                                                             
                                                                                   
                                                                            
                                                              
                                                         
  
import JustCheckin.Geometry
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Exponential

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff

namespace JustCheckin.Statement
open JustCheckin

def derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (z : SpaceTime) : SpaceTime →L[ℝ] E :=
  fderivWithin ℝ F domain z

def «partial» {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (F : SpaceTime → E) (z : SpaceTime) : E :=
  derivative F z (spatialDirection j)

def timePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (z : SpaceTime) : E := derivative F z timeDirection

def mixedPartial (α : Fin 3 → ℕ) (m : ℕ) (f : Velocity) : Velocity :=
  ((«partial» 0)^[α 0]) (((«partial» 1)^[α 1])
    (((«partial» 2)^[α 2]) ((timePartial^[m]) f)))

def Periodic {E : Type*} (F : SpaceTime → E) : Prop :=
  ∀ z ∈ domain, ∀ j : Fin 3, F (z.1 + EuclideanSpace.single j 1, z.2) = F z

structure ForceAdmissible (f : Velocity) : Prop where
  force_smooth : Smooth f
  force_periodic : Periodic f
  force_decay : ∀ (α : Fin 3 → ℕ) (m : ℕ) (N : ℝ), 0 ≤ N →
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ domain,
      ‖mixedPartial α m f z‖ ≤ C * (1 + |z.2|) ^ (-N)

def laplacian (u : Velocity) (z : SpaceTime) : Space :=
  ∑ j : Fin 3, «partial» j («partial» j u) z

def gradient (p : Pressure) (z : SpaceTime) : Space :=
  coordinates.symm (fun j => «partial» j p z)

def divergence (u : Velocity) (z : SpaceTime) : ℝ :=
  ∑ j : Fin 3, «partial» j u z j

def residual (ν : ℝ) (f u : Velocity) (p : Pressure) (z : SpaceTime) : Space :=
  timePartial u z + derivative u z (u z, 0) - ν • laplacian u z + gradient p z - f z

structure PrintedSolution (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop where
  velocity_smooth : Smooth u
  pressure_smooth : Smooth p
  momentum : ∀ z ∈ domain, residual ν f u p z = 0
  incompressible : ∀ z ∈ domain, divergence u z = 0
  initial_rest : ∀ x : Space, u (x, 0) = 0
  velocity_periodic : Periodic u

def cube : Set Coords := Icc 0 1

def cubeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space → E) : E := ∫ x in cube, F (coordinates.symm x)

def meanForce (f : Velocity) (t : ℝ) : Space := cubeIntegral (fun x => f (x, t))

def centeredForce (f : Velocity) : Velocity := fun z => f z - meanForce f z.2

def complexify (v : Space) : CSpace :=
  (EuclideanSpace.equiv (Fin 3) ℂ).symm (fun j => (v j : ℂ))

def fourierCoefficient (v : Space → Space) (k : Frequency) : CSpace :=
  ∫ x : Coords in cube,
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
      (∑ j : Fin 3, (k j : ℂ) * (x j : ℂ))) • complexify (v (coordinates.symm x))

def sobolevSquare (r : ℕ) (v : Space → Space) : ℝ :=
  ∑' k : Frequency, lambda k ^ (2 * r) * ‖fourierCoefficient v k‖ ^ 2

def sobolevNorm (r : ℕ) (v : Space → Space) : ℝ := Real.sqrt (sobolevSquare r v)

def gNorm (f : Velocity) (r : ℕ) (t : ℝ) : ℝ :=
  sobolevNorm r (fun x => centeredForce f (x, t))

def gtNorm (f : Velocity) (r : ℕ) (t : ℝ) : ℝ :=
  sobolevNorm r (fun x => timePartial (centeredForce f) (x, t))

                                                                        
                                                                                       
def BudgetWellDefined (f : Velocity) : Prop :=
  (∀ t ∈ times, ∀ (r : ℕ), r ≤ 7 →
    Summable (fun k : Frequency => lambda k ^ (2 * r) *
      ‖fourierCoefficient (fun x => centeredForce f (x, t)) k‖ ^ 2)) ∧
  (∀ t ∈ times, Summable (fun k : Frequency => lambda k ^ 10 *
    ‖fourierCoefficient (fun x => timePartial (centeredForce f) (x, t)) k‖ ^ 2)) ∧
  BddAbove ((gNorm f 7) '' times) ∧
  IntegrableOn (gNorm f 7) times ∧ IntegrableOn (gtNorm f 5) times

def forceSize (f : Velocity) : ℝ :=
  sSup ((gNorm f 7) '' times) +
    (∫ t in times, gNorm f 7 t) + (∫ t in times, gtNorm f 5 t)

def theta : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
def directionLength : ℝ := Real.sqrt (1 + theta ^ 2 + theta ^ 4)
def driftDirection : Space := directionLength⁻¹ • coordinates.symm ![1, theta, theta ^ 2]
def primitiveConstant : ℝ := directionLength ^ 3 / (8 * Real.pi ^ 3)
def responseBudget (ν : ℝ) (f : Velocity) : ℝ :=
  (1 + (ν + 2) * primitiveConstant) * forceSize f +
    8 * primitiveConstant ^ 2 * forceSize f ^ 2
def escapeSpeed (ν : ℝ) (f : Velocity) : ℝ :=
  1 + 40 * primitiveConstant * forceSize f + 24 * responseBudget ν f / (ν * Real.pi ^ 2)
def delta (ν : ℝ) : ℝ := ν * Real.pi ^ 2 / 6
def responseCap (ν : ℝ) (f : Velocity) : ℝ := primitiveConstant * forceSize f + delta ν / 2

def speed (Y : ℝ → Space) : ℝ → Space := derivWithin Y times
def acceleration (Y : ℝ → Space) : ℝ → Space := derivWithin (speed Y) times

structure EscapeConclusion (ν : ℝ) (f u w : Velocity) (p π : Pressure)
    (Y : ℝ → Space) : Prop where
  budget_valid : BudgetWellDefined f
  printed : PrintedSolution ν f u p
  speed_ge_one : 1 ≤ escapeSpeed ν f
  base_velocity_smooth : Smooth w
  base_pressure_smooth : Smooth π
  base_velocity_periodic : Periodic w
  base_pressure_periodic : Periodic π
  drift_smooth : ContDiffOn ℝ ∞ Y times
  drift_initial : Y 0 = 0
  drift_initial_speed : speed Y 0 = 0
  speed_bound : ∀ t ∈ times, ‖speed Y t‖ ≤ escapeSpeed ν f
  speed_tail : ∀ t : ℝ, 1 / (2 * escapeSpeed ν f) ≤ t →
    speed Y t = escapeSpeed ν f • driftDirection
  velocity_formula : ∀ z ∈ domain, u z = w (z.1 - Y z.2, z.2) + speed Y z.2
  pressure_formula : ∀ z ∈ domain,
    p z = π (z.1 - Y z.2, z.2) +
      inner ℝ (meanForce f z.2 - acceleration Y z.2) z.1
  response_bound : ∀ t ∈ times, sobolevNorm 3 (fun x => w (x, t)) ≤ responseCap ν f
  cell_energy_bound : ∀ t ∈ times,
    Real.sqrt (cubeIntegral (fun x => ‖u (x, t)‖ ^ 2)) ≤ escapeSpeed ν f + responseCap ν f

                                                                                           
def CorrectedTheorem3Statement : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ f : Velocity, ForceAdmissible f →
    ∃ (u w : Velocity) (p π : Pressure) (Y : ℝ → Space), EscapeConclusion ν f u w p π Y

end JustCheckin.Statement
