import P03Extensions

/- Sonny. Failure witnesses for the sixth-point classification. -/
namespace P03
open scoped BigOperators Matrix

structure FailureWitness where
  point : Point
  support : Support5
  coefficients : Fin 5 → ℤ
  pivot : Fin 5

def FailureValid (p : ℕ) (w : FailureWitness) : Prop :=
  Function.Injective w.support ∧ ¬ (p : ℤ) ∣ w.coefficients w.pivot ∧
  ∀ r : Fin 6, (p : ℤ) ∣ ∑ j, w.coefficients j * entry (extended w.point r) (w.support j)

instance (p : ℕ) (w : FailureWitness) : Decidable (FailureValid p w) := by
  unfold FailureValid
  infer_instance

theorem failure_sound {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (w : FailureWitness) (hw : FailureValid p w) : ¬ Hits (extended w.point) K := by
  intro hh
  have hz : ∀ r, ∑ i, (w.coefficients i : K) * ((extended w.point r).1 : K) ^
      (monomials (w.support i)).1 * ((extended w.point r).2 : K) ^
      (monomials (w.support i)).2 = 0 := by
    intro r
    have h := (CharP.intCast_eq_zero_iff K p _).mpr (hw.2.2 r)
    simpa [entry_cast, mul_assoc] using h
  have he := congrFun (selected_kernel_zero (extended w.point) hh w.support hw.1
    (by decide) (fun i => (w.coefficients i : K)) hz) w.pivot
  have hne : (w.coefficients w.pivot : K) ≠ 0 := (CharP.intCast_eq_zero_iff K p _).not.mpr hw.2.1
  exact hne he

#print axioms failure_sound
end P03
