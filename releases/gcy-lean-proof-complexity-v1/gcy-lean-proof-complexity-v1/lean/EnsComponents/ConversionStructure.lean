import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/- Author: Sonny. Structural algebra, not a Frege simulation. -/
set_option autoImplicit false
namespace RungFour

inductive Expr (V K : Type) where
  | c : K → Expr V K
  | x : V → Expr V K
  | add : Expr V K → Expr V K → Expr V K
  | mul : Expr V K → Expr V K → Expr V K

namespace Expr
variable {V W K : Type}

def weight (w : V → Nat) : Expr V K → Nat
  | .c _ => 0
  | .x v => w v
  | .add a b => max (weight w a) (weight w b)
  | .mul a b => weight w a + weight w b

def subst (σ : V → Expr W K) : Expr V K → Expr W K
  | .c k => .c k
  | .x v => σ v
  | .add a b => .add (subst σ a) (subst σ b)
  | .mul a b => .mul (subst σ a) (subst σ b)

def mdepth : Expr V K → Nat
  | .c _ => 0
  | .x _ => 0
  | .add a b => max (mdepth a) (mdepth b)
  | .mul a b => max (mdepth a) (mdepth b) + 1

noncomputable def eval [CommSemiring K] (σ : V → MvPolynomial W K) : Expr V K → MvPolynomial W K
  | .c k => MvPolynomial.C k
  | .x v => σ v
  | .add a b => eval σ a + eval σ b
  | .mul a b => eval σ a * eval σ b

theorem weight_subst (w : W → Nat) (σ : V → Expr W K) (e : Expr V K) :
    weight w (subst σ e) = weight (fun v => weight w (σ v)) e := by
  induction e with
  | c k => rfl
  | x v => rfl
  | add a b ha hb => simp only [subst, weight, ha, hb]
  | mul a b ha hb => simp only [subst, weight, ha, hb]

theorem weight_mono (w w' : V → Nat) (h : ∀ v, w v ≤ w' v) (e : Expr V K) :
    weight w e ≤ weight w' e := by
  induction e with
  | c k => exact Nat.le_refl _
  | x v => exact h v
  | add a b ha hb => exact max_le_max ha hb
  | mul a b ha hb => exact Nat.add_le_add ha hb

theorem weight_const (D : Nat) (e : Expr V K) :
    weight (fun _ => D) e = D * weight (fun _ => 1) e := by
  induction e with
  | c k => simp [weight]
  | x v => simp [weight]
  | add a b ha hb => simp only [weight, ha, hb, mul_max]
  | mul a b ha hb => simp only [weight, ha, hb, Nat.mul_add]

theorem substitution_bound (D : Nat) (σ : V → Expr W K) (e : Expr V K)
    (h : ∀ v, weight (fun _ => 1) (σ v) ≤ D) :
    weight (fun _ => 1) (subst σ e) ≤ D * weight (fun _ => 1) e := by
  rw [weight_subst]
  calc
    weight (fun v => weight (fun _ => 1) (σ v)) e ≤ weight (fun _ => D) e :=
      weight_mono _ _ h e
    _ = D * weight (fun _ => 1) e := weight_const D e

theorem totalDegree_eval [CommSemiring K] (σ : V → MvPolynomial W K)
    (w : V → Nat) (h : ∀ v, (σ v).totalDegree ≤ w v) (e : Expr V K) :
    (eval σ e).totalDegree ≤ weight w e := by
  induction e with
  | c k => simp [eval, weight]
  | x v => exact h v
  | add a b ha hb =>
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max ha hb)
  | mul a b ha hb =>
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add ha hb)

theorem degree_le_pow_mdepth (e : Expr V K) :
    weight (fun _ => 1) e ≤ 2 ^ mdepth e := by
  induction e with
  | c k => simp [weight]
  | x v => simp [weight, mdepth]
  | add a b ha hb =>
    simp only [weight, mdepth]
    apply max_le
    · exact ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    · exact hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  | mul a b ha hb =>
    have ha' : weight (fun _ => 1) a ≤ 2 ^ max (mdepth a) (mdepth b) :=
      ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hb' : weight (fun _ => 1) b ≤ 2 ^ max (mdepth a) (mdepth b) :=
      hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    simp only [weight, mdepth, pow_succ]
    omega

theorem substitution_depth_bound (σ : V → Expr W K) (e : Expr V K) (r : Nat)
    (h : ∀ v, mdepth (σ v) ≤ r) :
    weight (fun _ => 1) (subst σ e) ≤ 2 ^ r * weight (fun _ => 1) e := by
  apply substitution_bound
  intro v
  exact (degree_le_pow_mdepth (σ v)).trans (Nat.pow_le_pow_right (by decide) (h v))

end Expr

/-- The actual conversion is a premise. Every eligible package must be obstructed. -/
theorem quantified_lower_bound_transfer
    {HiddenProof Package SourceProof : Type}
    (validH : HiddenProof → Prop) (allowed : Package → Prop)
    (validS : Package → SourceProof → Prop)
    (size : HiddenProof → Nat) (degree : SourceProof → Nat)
    (g : Nat → Nat) (L : Nat)
    (conversion : ∀ h, validH h → ∃ E q, allowed E ∧ validS E q ∧ degree q ≤ g (size h))
    (obstruction : ∀ E q, allowed E → validS E q → L ≤ degree q) :
    ∀ h, validH h → L ≤ g (size h) := by
  intro h hv
  obtain ⟨E, q, hE, hq, hbound⟩ := conversion h hv
  exact (obstruction E q hE hq).trans hbound

theorem no_short_proof
    {HiddenProof Package SourceProof : Type}
    (validH : HiddenProof → Prop) (allowed : Package → Prop)
    (validS : Package → SourceProof → Prop)
    (size : HiddenProof → Nat) (degree : SourceProof → Nat)
    (g : Nat → Nat) (L s : Nat)
    (conversion : ∀ h, validH h → ∃ E q, allowed E ∧ validS E q ∧ degree q ≤ g (size h))
    (obstruction : ∀ E q, allowed E → validS E q → L ≤ degree q)
    (small : ∀ n, n ≤ s → g n < L) :
    ¬ ∃ h, validH h ∧ size h ≤ s := by
  rintro ⟨h, hv, hs⟩
  have hlow := quantified_lower_bound_transfer validH allowed validS size degree g L conversion obstruction h hv
  exact (Nat.not_lt_of_ge hlow) (small _ hs)

/-- One proof each, costs 100 and 1: a forward cost-preserving simulation cannot transfer 100. -/
theorem reverse_direction_counterexample :
    (∀ _ : Unit, (100 : Nat) ≤ 100) ∧
    (∃ f : Unit → Unit, ∀ u, (fun _ : Unit => 1) (f u) ≤ (fun _ : Unit => 100) u) ∧
    ¬ (∀ _ : Unit, (100 : Nat) ≤ 1) := by
  exact ⟨fun _ => by decide, ⟨id, fun _ => by norm_num⟩, fun h => by have := h (); omega⟩

/-- A preserved numerator does not improve a denominator-normalized lower-bound rate. -/
theorem preserved_bound_not_amplification (L N N' : ℚ)
    (hL : 0 ≤ L) (hN : 0 < N) (hNN : N ≤ N') :
    L / N' ≤ L / N := div_le_div_of_nonneg_left hL hN hNN

#print axioms Expr.weight_subst
#print axioms Expr.weight_mono
#print axioms Expr.weight_const
#print axioms Expr.substitution_bound
#print axioms Expr.totalDegree_eval
#print axioms Expr.degree_le_pow_mdepth
#print axioms Expr.substitution_depth_bound
#print axioms quantified_lower_bound_transfer
#print axioms no_short_proof
#print axioms reverse_direction_counterexample
#print axioms preserved_bound_not_amplification
end RungFour



