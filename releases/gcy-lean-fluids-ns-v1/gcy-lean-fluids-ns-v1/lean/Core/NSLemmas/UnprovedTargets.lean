import NSLemmas.Pressure
import NavierStokes.SpatialCurl
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/- GCY.
These are propositions for unfinished targets. Defining a proposition does not
prove it. No declaration in this file is an axiom or a theorem.
The weak targets below use the text's arbitrary compact vector tests, supported
away from time zero. Other test conventions and weak trace classes remain separate.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff
namespace NSLemmas.Targets
open JustCheckin JustCheckin.Statement

def positiveDomain : Set SpaceTime := univ ×ˢ Ioi (0 : ℝ)

def TextTest (θ : Velocity) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ positiveDomain

def A (u θ : Velocity) : ℝ := ∫ z in positiveDomain, ⟪u z, timePartial θ z⟫_ℝ
def B (u θ : Velocity) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ∫ z in positiveDomain, (u z i) * (u z j) * («partial» j θ z i)
def L (ν : ℝ) (u θ : Velocity) : ℝ :=
  ν * ∫ z in positiveDomain, ⟪u z, laplacian θ z⟫_ℝ
def F (f θ : Velocity) : ℝ := ∫ z in positiveDomain, ⟪f z, θ z⟫_ℝ
def P (p : Pressure) (θ : Velocity) : ℝ :=
  ∫ z in positiveDomain, p z * divergence θ z

def TestTermsIntegrable (f u : Velocity) (p : Pressure) (θ : Velocity) : Prop :=
  IntegrableOn (fun z => ⟪u z, timePartial θ z⟫_ℝ) positiveDomain ∧
  (∀ i j : Fin 3, IntegrableOn (fun z => (u z i) * (u z j) * («partial» j θ z i)) positiveDomain) ∧
  IntegrableOn (fun z => ⟪u z, laplacian θ z⟫_ℝ) positiveDomain ∧
  IntegrableOn (fun z => ⟪f z, θ z⟫_ℝ) positiveDomain ∧
  IntegrableOn (fun z => p z * divergence θ z) positiveDomain

def CorrectedIdentity (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, TextTest θ → TestTermsIntegrable f u p θ ∧
    -A u θ - B u θ = L ν u θ + F f θ + P p θ

def PrintedIdentity (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, TextTest θ → TestTermsIntegrable f u p θ ∧
    A u θ - B u θ = L ν u θ + F f θ - P p θ

def SmoothSolution (ν : ℝ) (f : Velocity) (u0 : Space → Space)
    (u : Velocity) (p : Pressure) : Prop :=
  Smooth u ∧ Smooth p ∧
    (∀ z ∈ domain, JustCheckin.Statement.residual ν f u p z = 0) ∧
    (∀ z ∈ domain, divergence u z = 0) ∧ (∀ x, u (x,0) = u0 x)

def curlField (f : Velocity) (z : SpaceTime) : Space :=
  NavierStokes.SpatialCurl.curl (fun x => f (x,z.2)) z.1

def W : Prop :=
  ∀ (ν : ℝ) (f u : Velocity) (p : Pressure),
    ContDiffOn ℝ ∞ u positiveDomain → ContDiffOn ℝ ∞ p positiveDomain →
    ContDiffOn ℝ ∞ f positiveDomain →
    (∀ z ∈ positiveDomain, JustCheckin.Statement.residual ν f u p z = 0) →
    (∀ z ∈ positiveDomain, divergence u z = 0) → CorrectedIdentity ν f u p

def H : Prop :=
  ∀ (ν : ℝ) (f : Velocity), 0 < ν → ForceAdmissible f →
    (¬ ∃ u p, PrintedSolution ν f u p ∧ Periodic p) →
    ∃ z ∈ domain, curlField f z ≠ 0

def D1Smooth : Prop :=
  ∀ (ν : ℝ) (f u : Velocity) (p : Pressure), 0 < ν → Smooth f →
    (∃ z ∈ domain, curlField f z ≠ 0) →
    SmoothSolution ν f (fun _ => 0) u p →
    ((∀ z ∈ domain, timePartial u z = 0) ∨
      (∀ z ∈ domain, timePartial u z + gradient p z = 0) ∨
      (∀ z ∈ domain, curlField (timePartial u) z = 0)) → False

def FiniteWholeEnergy (u : Velocity) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    Integrable (fun x : Space => ‖u (x,t)‖ ^ 2) ∧
      (∫ x : Space, ‖u (x,t)‖ ^ 2) ≤ C

def E : Prop :=
  ∀ (ν : ℝ) (f u : Velocity) (p : Pressure), 0 < ν → Smooth f → Periodic f →
    (∃ z ∈ domain, curlField f z ≠ 0) →
    FiniteWholeEnergy u → CorrectedIdentity ν f u p → False

def G : Prop :=
  ∀ (ν : ℝ) (f : Velocity), 0 < ν → ForceAdmissible f →
    (∃ t0 : ℝ, 0 < t0 ∧ ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ t0 → f z = 0) →
    ∃ u p, PrintedSolution ν f u p ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ ε → u z = 0 ∧ p z = 0

def PeriodN {V : Type*} (N : ℕ) (g : SpaceTime → V) : Prop :=
  ∀ z ∈ domain, ∀ j : Fin 3,
    g (z.1 + (N : ℝ) • EuclideanSpace.single j 1,z.2) = g z

def N : Prop :=
  ∀ (ν : ℝ) (f u : Velocity) (p : Pressure) (n : ℕ),
    0 < ν → 0 < n → ForceAdmissible f → SmoothSolution ν f (fun _ => 0) u p →
    PeriodN n u → PeriodN n p → Periodic u ∧ Periodic p

def shearStart (x : Space) : Space :=
  coordinates.symm ![Real.sin (2*Real.pi*x 1), 0, 0]

def crossedShearStart (x : Space) : Space :=
  coordinates.symm ![Real.sin (2*Real.pi*x 1), Real.sin (2*Real.pi*x 0), 0]

def swirlStart (x : Space) : Space :=
  Real.exp (-‖x‖^2) • coordinates.symm ![-x 1, x 0, 0]

end NSLemmas.Targets
