import Mathlib.LinearAlgebra.Dual.Lemmas

/- Author: Sonny. -/
set_option autoImplicit false
namespace UnitalTransport
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem excludes_constant (T : V →ₗ[K] W) (E : Submodule K V)
    (S : Submodule K W) (e : V) (s : W)
    (hunit : T e = s) (hwhole : E.map T ≤ S) (hsource : s ∉ S) : e ∉ E := by
  intro he
  apply hsource
  rw [← hunit]
  exact hwhole ⟨e,he,rfl⟩

theorem excludes_at_budget (T : V →ₗ[K] W)
    (extendedRows : ℕ → Submodule K V) (sourceRows : ℕ → Submodule K W)
    (extendedOne : V) (sourceOne : W) (d D t : ℕ)
    (hbelow : t < d) (hdegree : ∀ a < d, sourceOne ∉ sourceRows a)
    (hunit : T extendedOne = sourceOne)
    (hwhole : (extendedRows D).map T ≤ sourceRows t) :
    extendedOne ∉ extendedRows D :=
  excludes_constant T (extendedRows D) (sourceRows t)
    extendedOne sourceOne hunit hwhole (hdegree t hbelow)

#print axioms UnitalTransport.excludes_constant
#print axioms UnitalTransport.excludes_at_budget
end UnitalTransport
