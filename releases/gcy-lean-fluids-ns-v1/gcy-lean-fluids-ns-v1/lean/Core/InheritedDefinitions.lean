                                                                              

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

open Set
open scoped ContDiff BigOperators

namespace InheritedPressure

abbrev Vec := Fin 3 → ℝ
abbrev SpaceTime := Vec × ℝ
abbrev Velocity := SpaceTime → Vec
abbrev Pressure := SpaceTime → ℝ

def times : Set ℝ := Ici 0
def domain : Set SpaceTime := univ ×ˢ times
def Smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) : Prop := ContDiffOn ℝ ∞ F domain
def SmoothPath (Y : ℝ → Vec) : Prop := ContDiffOn ℝ ∞ Y times

def unit (j : Fin 3) : Vec := Pi.single j 1
def spatial (v : Vec) : SpaceTime := (v, 0)
def temporal : SpaceTime := (0, 1)
def dot (a b : Vec) : ℝ := ∑ j, a j * b j

noncomputable def D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (z : SpaceTime) : SpaceTime →L[ℝ] E :=
  fderivWithin ℝ F domain z

noncomputable def spacePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (j : Fin 3) (z : SpaceTime) : E := D F z (spatial (unit j))
noncomputable def gradient (p : Pressure) (z : SpaceTime) : Vec := fun j => spacePartial p j z
noncomputable def divergence (u : Velocity) (z : SpaceTime) : ℝ :=
  ∑ j, spacePartial u j z j
noncomputable def laplacian (u : Velocity) (z : SpaceTime) : Vec :=
  ∑ j, spacePartial (spacePartial u j) j z
noncomputable def residual (ν : ℝ) (u : Velocity) (p : Pressure) (f : Velocity)
    (z : SpaceTime) : Vec :=
  D u z temporal + D u z (spatial (u z)) - ν • laplacian u z + gradient p z - f z

def Periodic {E : Type*} (F : SpaceTime → E) : Prop :=
  ∀ (z : SpaceTime), z ∈ domain → ∀ j, F (z.1 + unit j, z.2) = F z

structure PrintedSolution (ν : ℝ) (u0 : Vec → Vec) (f u : Velocity) (p : Pressure) : Prop where
  velocity_smooth : Smooth u
  pressure_smooth : Smooth p
  momentum : ∀ z ∈ domain, residual ν u p f z = 0
  incompressible : ∀ z ∈ domain, divergence u z = 0
  initial : ∀ x, u (x, 0) = u0 x
  velocity_periodic : Periodic u

structure CorrectedSolution (ν : ℝ) (u0 : Vec → Vec) (f w : Velocity) (π : Pressure) : Prop
    extends PrintedSolution ν u0 f w π where
  pressure_periodic : Periodic π

noncomputable def speed (Y : ℝ → Vec) : ℝ → Vec := derivWithin Y times
noncomputable def acceleration (Y : ℝ → Vec) : ℝ → Vec := derivWithin (speed Y) times
def shift (Y : ℝ → Vec) (z : SpaceTime) : SpaceTime := (z.1 - Y z.2, z.2)
def slideForce (Y c : ℝ → Vec) (f : Velocity) (z : SpaceTime) : Vec :=
  f (z.1 + Y z.2, z.2) - c z.2
noncomputable def slideVelocity (Y : ℝ → Vec) (w : Velocity) (z : SpaceTime) : Vec :=
  w (shift Y z) + speed Y z.2
noncomputable def slidePressure (Y c : ℝ → Vec) (π : Pressure) (z : SpaceTime) : ℝ :=
  π (shift Y z) + dot (c z.2 - acceleration Y z.2) z.1

def cube : Set Vec := Icc 0 1
def squaredSpeed (v : Vec) : ℝ := ∑ j, (v j) ^ 2
def FiniteCellEnergy (u : Velocity) : Prop :=
  ∀ t ∈ times, MeasureTheory.IntegrableOn (fun x => squaredSpeed (u (x, t))) cube

end InheritedPressure
