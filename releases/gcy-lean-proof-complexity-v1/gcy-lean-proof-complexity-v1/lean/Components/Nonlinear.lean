import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Author: Sonny. -/
set_option autoImplicit false
namespace Nonlinear
noncomputable section

def Collision {X Y : Type*} (f : X → Y) (r : X) : Prop :=
  ∃ x, x ≠ r ∧ f x = f r

theorem no_collision_iff {X Y : Type*} (f : X → Y) (r : X) :
    ¬ Collision f r ↔ ∀ x, f x = f r → x = r := by
  constructor
  · intro h x hx
    by_contra hn
    exact h ⟨x, hn, hx⟩
  · intro h ⟨x, hx, he⟩
    exact hx (h x he)

theorem certificate_map {R S I : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (s : Finset I) (q f : I → R)
    (h : ∑ i ∈ s, q i * f i = 1) :
    ∑ i ∈ s, φ (q i) * φ (f i) = 1 := by
  simpa using congrArg φ h

theorem triangle_certificate {R : Type*} [CommRing R] (a b c : R) :
    ((a+b-1)-(b+c-1)+(c+a-1))*(a+b-1)
    - ((a+b-1)-(b+c-1)+(c+a-1))*(b+c-1)
    + ((a+b-1)-(b+c-1)+(c+a-1))*(c+a-1)
    - 4*(a^2-a) = 1 := by ring

theorem square_triangle_certificate {R : Type*} [CommRing R] (a b c : R) :
    ((a^2+b^2-1)-(b^2+c^2-1)+(c^2+a^2-1))*(a^2+b^2-1)
    - ((a^2+b^2-1)-(b^2+c^2-1)+(c^2+a^2-1))*(b^2+c^2-1)
    + ((a^2+b^2-1)-(b^2+c^2-1)+(c^2+a^2-1))*(c^2+a^2-1)
    - 4*(a^4-a^2) = 1 := by ring

theorem boolean_square_section {R : Type*} [CommRing R] (x : R)
    (hx : x^2 = x) : (x^2)^2 - x^2 = 0 := by rw [hx, hx]; exact sub_self x

theorem square_collision_five : Collision (fun x : ZMod 5 => x^2) 1 := by
  refine ⟨4, ?_, ?_⟩ <;> decide

theorem square_tangent_at_one_injective :
    Function.Injective (fun v : ZMod 5 => 2*v) := by decide

theorem cube_injective_five : Function.Injective (fun x : ZMod 5 => x^3) := by decide

theorem cube_tangent_at_zero_zero (v : ZMod 5) : 3*(0 : ZMod 5)^2*v = 0 := by ring

def fieldAlias : Polynomial (ZMod 5) := Polynomial.X^5 - Polynomial.X

theorem field_alias_eval (a : ZMod 5) : Polynomial.eval a fieldAlias = 0 := by
  have h : ∀ x : ZMod 5, x^5 = x := by decide
  simp [fieldAlias, h a]

theorem field_alias_derivative : Polynomial.derivative fieldAlias = -1 := by
  norm_num [fieldAlias, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
  simp [show (5 : ZMod 5) = 0 by decide]

def fieldShift (f : Polynomial (ZMod 5)) (c : ZMod 5) : Polynomial (ZMod 5) :=
  f + Polynomial.C c * fieldAlias

theorem alias_same_function (f : Polynomial (ZMod 5)) (c a : ZMod 5) :
    Polynomial.eval a (fieldShift f c) = Polynomial.eval a f := by
  simp [fieldShift, field_alias_eval]

theorem alias_derivative_shift (f : Polynomial (ZMod 5)) (c a : ZMod 5) :
    Polynomial.eval a (Polynomial.derivative (fieldShift f c)) =
      Polynomial.eval a (Polynomial.derivative f) - c := by
  simp [fieldShift, Polynomial.derivative_add, Polynomial.derivative_mul, field_alias_derivative]
  ring

theorem coordinate_fiber_singleton {I X K V : Type*} [DecidableEq I]
    (e : X ≃ (I → K)) (g : I → K → V) (r : X) :
    (∀ x, (∀ i, g i (e x i) = g i (e r i)) → x = r) ↔
    (∀ i v, g i v = g i (e r i) → v = e r i) := by
  constructor
  · intro h i v hv
    let w := Function.update (e r) i v
    have he : ∀ j, g j (e (e.symm w) j) = g j (e r j) := by
      intro j
      simp only [Equiv.apply_symm_apply]
      by_cases hj : j = i
      · subst j
        simpa [w] using hv
      · simp [w, hj]
    have hx := h (e.symm w) he
    have hh := congrArg (fun x => e x i) hx
    simpa [w] using hh
  · intro h x hx
    apply e.injective
    funext i
    exact h i (e x i) (hx i)

#print axioms no_collision_iff
#print axioms certificate_map
#print axioms triangle_certificate
#print axioms square_triangle_certificate
#print axioms boolean_square_section
#print axioms square_collision_five
#print axioms square_tangent_at_one_injective
#print axioms cube_injective_five
#print axioms cube_tangent_at_zero_zero
#print axioms field_alias_eval
#print axioms field_alias_derivative
#print axioms alias_same_function
#print axioms alias_derivative_shift
#print axioms coordinate_fiber_singleton
end
end Nonlinear
