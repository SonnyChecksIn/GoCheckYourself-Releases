import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OAI.Analysis.Sard.CriticalValues

/-!
Attribution: `LeanEval.Geometry.SardTheoremProblem` boilerplate is adapted with whitespace-normalized parity from `leanprover/lean-eval`
(commit `063acb7e9c63ae1c1a6b40fcecd58c5406796994`, `generated/sard_theorem/`,
submitted by Kim Morrison after A. P. Morse 1939, A. Sard 1942, and O. Knill §125),
weakened to `Continuous f` as a planted negative control rejecting the supplied formal construction.
-/

namespace LeanEval.Geometry.SardTheoremProblemNeg

open MeasureTheory Module
open scoped ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def fderivRank {m n : ℕ} (f : E m → E n) (x : E m) : ℕ :=
  finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)

def IsCriticalPoint {m n : ℕ} (f : E m → E n) (x : E m) : Prop :=
  fderivRank f x < m ∧ fderivRank f x < n

def criticalValues {m n : ℕ} (f : E m → E n) : Set (E n) :=
  f '' {x | IsCriticalPoint f x}

-- Planted negative control (COMPUTED): weakening ContDiff ℝ ∞ f to Continuous f rejects this formal construction.
theorem sard {m n : ℕ} (f : E m → E n) (_hf : Continuous f) :
    volume (criticalValues f) = 0 := by
  refine measure_mono_null ?_
    (OAI.Analysis.Sard.measure_criticalValues (volume : Measure (E n)) f Set.univ
      isOpen_univ (fun x _ => _hf.contDiffAt))
  rintro y ⟨x, hx, rfl⟩
  refine ⟨x, ⟨Set.mem_univ x, ?_⟩, rfl⟩
  intro hsurj
  have hrange : LinearMap.range (fderiv ℝ f x).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank : fderivRank f x = n := by
    dsimp [fderivRank]
    rw [hrange, finrank_top]
    simp [E]
  exact Nat.ne_of_lt hx.2 hrank

end LeanEval.Geometry.SardTheoremProblemNeg
