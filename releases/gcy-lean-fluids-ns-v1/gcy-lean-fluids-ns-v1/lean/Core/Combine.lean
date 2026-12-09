/-
Combining step for OpenAI's construction, weak solutions, zero mean velocity (core Lean only, no imports).
This file checks the logical step only. The two earlier results are hypotheses, not proved here:
  `closeout`  : (written, cited Leray-Hopf) for a fixed force, the reading has no competitor
                exactly when the force has a nonzero cell mean at some time.
  `forcemean` : (Lean, in the force-mean collection) the construction's force has zero cell mean at every time.
Build: from this folder, `lean Combine.lean` (Lean 4.34.1; Mathlib is not needed).
-/
namespace NSRemaining

/-- `NoCompetitor ν f`: the weak zero-mean-velocity reading has no competitor for the force `f` at viscosity `ν`.
    `MeanZeroAllTimes f`: the force has cell mean zero at every time. `Construction ν f`: `f` is the construction's force for `ν`. -/
theorem combine {Visc Force : Type}
    (NoCompetitor : Visc → Force → Prop) (MeanZeroAllTimes : Force → Prop)
    (Construction : Visc → Force → Prop)
    (closeout : ∀ (ν : Visc) (f : Force), NoCompetitor ν f ↔ ¬ MeanZeroAllTimes f)
    (forcemean : ∀ (ν : Visc) (f : Force), Construction ν f → MeanZeroAllTimes f) :
    -- (1) at its own viscosity the construction's force has a competitor (NOT MET)
    (∀ (ν : Visc) (f : Force), Construction ν f → ¬ NoCompetitor ν f) ∧
    -- (2) and at every other viscosity too, so no member of the construction is a single force for all viscosities
    (∀ (ν : Visc) (f : Force), Construction ν f → ∀ (ν' : Visc), ¬ NoCompetitor ν' f) := by
  refine ⟨?_, ?_⟩
  · intro ν f h hno
    exact ((closeout ν f).1 hno) (forcemean ν f h)
  · intro ν f h ν' hno
    exact ((closeout ν' f).1 hno) (forcemean ν f h)

#print axioms combine
end NSRemaining
