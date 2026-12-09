import Mathlib.LinearAlgebra.Dual.Lemmas
import Lean.Elab.Tactic.Omega
/- Author: Sonny. -/
set_option autoImplicit false
namespace BlockObserver
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
def block (M : V →ₗ[K] W) (T : W →ₗ[K] V) (p : V×W) : V×W :=
  (T p.2,M p.1)

theorem stationary (M : V →ₗ[K] W) (T : W →ₗ[K] V) (z : V)
    (hz : M z=0) : block M T (z,0) = 0 := by
  simp [block,hz]

theorem history_of_kernel (M : V →ₗ[K] W) (T : W →ₗ[K] V) (p : V×W)
    (hp : p.2=0) (hm : M p.1=0) : ∀ k, ((block M T)^[k] p).2=0 := by
  intro k
  cases k with
  | zero => exact hp
  | succ k =>
    have hb : block M T p=0 := by ext <;> simp [block,hp,hm]
    have hz : ∀ j, (block M T)^[j] (0:V×W)=0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',ih]; simp [block]
    rw [Function.iterate_succ_apply,hb,hz]
    rfl

theorem finite_history (M : V →ₗ[K] W) (T : W →ₗ[K] V) (n : ℕ)
    (hn : 2 ≤ n) (p : V×W) :
    (∀ k<n, ((block M T)^[k] p).2=0) ↔ p.2=0 ∧ M p.1=0 := by
  constructor
  · intro h
    exact ⟨h 0 (by omega),h 1 (by omega)⟩
  · rintro ⟨hp,hm⟩ k hk
    exact history_of_kernel M T p hp hm k

#print axioms BlockObserver.stationary
#print axioms BlockObserver.history_of_kernel
#print axioms BlockObserver.finite_history
end BlockObserver
