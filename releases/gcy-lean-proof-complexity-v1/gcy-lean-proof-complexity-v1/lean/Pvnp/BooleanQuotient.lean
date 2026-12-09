import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- The actual polynomial quotient by the Boolean variable relations. -/
namespace Pvnp
noncomputable section
open scoped Classical
open MvPolynomial

def booleanIdeal (σ : Type*) : Ideal (MvPolynomial σ (ZMod 2)) :=
  Ideal.span (Set.range (fun i : σ => (X i ^ 2 - X i : MvPolynomial σ (ZMod 2))))
abbrev BoolQ (σ : Type*) := (MvPolynomial σ (ZMod 2)) ⧸ booleanIdeal σ
abbrev qmk (σ : Type*) := Ideal.Quotient.mk (booleanIdeal σ)
def qvar {σ : Type*} (i : σ) : BoolQ σ := qmk σ (X i)

theorem quotient_add_self {σ : Type*} (x : BoolQ σ) : x + x = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp : p + p = 0 := by
    apply MvPolynomial.ext
    intro e
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero]
    exact CharTwo.add_self_eq_zero _
  rw [← map_add, hp, map_zero]

theorem quotient_variable_square {σ : Type*} (i : σ) : qvar i * qvar i = qvar i := by
  have hm : (X i ^ 2 - X i : MvPolynomial σ (ZMod 2)) ∈ booleanIdeal σ :=
    Ideal.subset_span ⟨i,rfl⟩
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  simpa only [map_sub, map_pow, pow_two, map_mul, sub_eq_zero, qvar, qmk] using hz

theorem quotient_square {σ : Type*} (x : BoolQ σ) : x * x = x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : a * a = a := by fin_cases a <;> rfl
    have hm : (MvPolynomial.C a : MvPolynomial σ (ZMod 2)) * MvPolynomial.C a = MvPolynomial.C a := by
      rw [← MvPolynomial.C_mul, ha]
    rw [← map_mul, hm]
  | add p q hp hq =>
    rw [map_add]
    calc
      (qmk σ p + qmk σ q) * (qmk σ p + qmk σ q) =
          qmk σ p * qmk σ p + qmk σ q * qmk σ q +
            (qmk σ p * qmk σ q + qmk σ p * qmk σ q) := by ring
      _ = qmk σ p + qmk σ q := by rw [hp,hq,quotient_add_self,add_zero]
  | mul_X p i hp =>
    rw [map_mul]
    change (qmk σ p * qvar i) * (qmk σ p * qvar i) = qmk σ p * qvar i
    rw [mul_mul_mul_comm, hp, quotient_variable_square]

def quotientEval {σ τ : Type*} (v : σ → BoolQ τ) : BoolQ σ →+* BoolQ τ :=
  let H : MvPolynomial σ (ZMod 2) →+* BoolQ τ :=
    MvPolynomial.eval₂Hom ((qmk τ).comp MvPolynomial.C) v
  have h : booleanIdeal σ ≤ RingHom.ker H := by
    apply Ideal.span_le.mpr
    rintro a ⟨i,rfl⟩
    change H (X i ^ 2 - X i) = 0
    simp only [H, map_sub, map_pow, map_mul, MvPolynomial.eval₂Hom_X', pow_two,
      quotient_square, sub_self]
  Ideal.Quotient.lift (booleanIdeal σ) H (fun a ha => h ha)

theorem quotient_eval_variable {σ τ : Type*} (v : σ → BoolQ τ) (i : σ) :
    quotientEval v (qvar i) = v i := by
  change MvPolynomial.eval₂Hom ((qmk τ).comp MvPolynomial.C) v (X i) = v i
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem quotient_eval_coefficient {σ τ : Type*} (v : σ → BoolQ τ) (a : ZMod 2) :
    quotientEval v (qmk σ (MvPolynomial.C a)) = qmk τ (MvPolynomial.C a) := by
  change MvPolynomial.eval₂Hom ((qmk τ).comp MvPolynomial.C) v (MvPolynomial.C a) = _
  exact MvPolynomial.eval₂Hom_C _ _ _

def quotientEvalAlg {σ τ : Type*} (v : σ → BoolQ τ) : BoolQ σ →ₐ[ZMod 2] BoolQ τ where
  __ := quotientEval v
  commutes' a := quotient_eval_coefficient v a

theorem quotient_hom_ext {σ τ : Type*} (f g : BoolQ σ →+* BoolQ τ)
    (hc : ∀ a : ZMod 2, f (qmk σ (MvPolynomial.C a)) = g (qmk σ (MvPolynomial.C a)))
    (hv : ∀ i, f (qvar i) = g (qvar i)) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : f.comp (qmk σ) = g.comp (qmk σ) :=
    MvPolynomial.ringHom_ext hc hv
  exact RingHom.congr_fun he p

end
end Pvnp
