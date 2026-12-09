import PressureNormalization
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FinCases

                                                                           
namespace JustExploringPressure

abbrev Space := Fin 3 → ℝ

def basis (j : Fin 3) : Space := Pi.single j 1

def pressureSlope (p : Space → ℝ) (j : Fin 3) : ℝ := p (basis j) - p 0

def affinePart (p : Space → ℝ) (x : Space) : ℝ :=
  ∑ j, pressureSlope p j * x j

def periodicPart (p : Space → ℝ) (x : Space) : ℝ := p x - affinePart p x

theorem affinePart_add (p : Space → ℝ) (x y : Space) :
    affinePart p (x + y) = affinePart p x + affinePart p y := by
  simp [affinePart, mul_add, Finset.sum_add_distrib]

theorem affinePart_basis (p : Space → ℝ) (j : Fin 3) :
    affinePart p (basis j) = pressureSlope p j := by
  simp [affinePart, basis, Pi.single_apply]

theorem canonical_decomposition (p : Space → ℝ) (hp : Differentiable ℝ p)
    (hperiod : ∀ j x, fderiv ℝ p (x + basis j) = fderiv ℝ p x) :
    Differentiable ℝ (periodicPart p) ∧
      (∀ x, p x = periodicPart p x + affinePart p x) ∧
      (∀ j, Function.Periodic (periodicPart p) (basis j)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold periodicPart affinePart
    fun_prop
  · intro x
    simp [periodicPart]
  · intro j x
    have h := increment_constant p (basis j) hp (hperiod j) x 0
    simp only [zero_add] at h
    change p (x + basis j) - affinePart p (x + basis j) = p x - affinePart p x
    rw [affinePart_add, affinePart_basis]
    unfold pressureSlope
    linarith

theorem slope_unique (p : Space → ℝ) (a : Space) (q : Space → ℝ)
    (hdecomp : ∀ x, p x = q x + ∑ j, a j * x j)
    (hperiod : ∀ j, Function.Periodic q (basis j)) : a = pressureSlope p := by
  funext j
  have h0 := hdecomp 0
  have hj := hdecomp (basis j)
  have hq := hperiod j 0
  simp only [zero_add] at hq
  simp [basis, Pi.single_apply] at hj
  change p (basis j) = q (basis j) + a j at hj
  simp at h0
  unfold pressureSlope
  rw [hj, h0, hq]
  ring

end JustExploringPressure

#print axioms JustExploringPressure.affinePart_add
#print axioms JustExploringPressure.affinePart_basis
#print axioms JustExploringPressure.canonical_decomposition
#print axioms JustExploringPressure.slope_unique
