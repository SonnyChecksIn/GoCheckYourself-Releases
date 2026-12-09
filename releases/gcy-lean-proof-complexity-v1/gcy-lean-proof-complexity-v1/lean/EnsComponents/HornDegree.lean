import HornCertificate
import Mathlib.Algebra.MvPolynomial.CommRing

/- Author: Sonny. Each source and companion multiplier product of the explicit certificate
   is charged before any Boolean reduction. No semantic proof search is assumed. -/
set_option autoImplicit false
namespace HornENS
open MvPolynomial

abbrev Poly := MvPolynomial (Sum Nat (Nat × Nat)) (ZMod 2)
noncomputable def xv (i : Nat) : Poly := X (Sum.inl i)
noncomputable def rv (k j : Nat) : Poly := X (Sum.inr (k,j))

theorem mul_degree_bound (p q : Poly) (d e : Nat)
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
    (p*q).totalDegree ≤ d+e :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem one_sub_degree_bound (p : Poly) (d : Nat) (hp : p.totalDegree ≤ d) :
    (1-p).totalDegree ≤ d := by
  apply (totalDegree_sub _ _).trans
  simp only [totalDegree_one, Nat.zero_max]
  exact hp

theorem xv_degree (i : Nat) : (xv i).totalDegree ≤ 1 := by simp [xv]
theorem rv_degree (k j : Nat) : (rv k j).totalDegree ≤ 1 := by simp [rv]
theorem g_degree (i : Nat) : (g xv i).totalDegree ≤ 1 :=
  one_sub_degree_bound _ _ (xv_degree i)

theorem Q_degree (k : Nat) : (Q xv rv k).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro j hj
  exact mul_degree_bound _ _ 1 1 (rv_degree k j) (g_degree j)

theorem E_degree (k j : Nat) : (E xv rv k j).totalDegree ≤ 3 :=
  mul_degree_bound _ _ 1 2 (g_degree j) (one_sub_degree_bound _ _ (Q_degree k))

theorem source_degree (gate : (i : Nat) → Gate i) (i : Nat) :
    (sourceRow xv gate i).totalDegree ≤ 3 := by
  cases h : gate i with
  | source => simpa [sourceRow, h] using (g_degree i).trans (by decide : 1 ≤ 3)
  | andGate a b =>
    simp only [sourceRow, h]
    exact mul_degree_bound _ _ 2 1
      (mul_degree_bound _ _ 1 1 (xv_degree a) (xv_degree b)) (g_degree i)

/-- These are the two individual companion-row families in the prefix increment. -/
theorem cross_rows_degree (i j : Nat) :
    (rv (i+1) j * E xv rv i j).totalDegree ≤ 6 ∧
    (-(rv i j * E xv rv (i+1) j)).totalDegree ≤ 6 := by
  constructor
  · exact (mul_degree_bound _ _ 1 3 (rv_degree _ _) (E_degree _ _)).trans (by decide)
  · rw [totalDegree_neg]
    exact (mul_degree_bound _ _ 1 3 (rv_degree _ _) (E_degree _ _)).trans (by decide)

theorem source_multiple_degree (gate : (i : Nat) → Gate i) (i : Nat) :
    (rv (i+1) i * (1-Q xv rv i) * sourceRow xv gate i).totalDegree ≤ 6 :=
  mul_degree_bound _ _ 3 3
    (mul_degree_bound _ _ 1 2 (rv_degree _ _) (one_sub_degree_bound _ _ (Q_degree i)))
    (source_degree gate i)

/-- The repair expression is split into its actual two companion multiples. -/
theorem repair_rows_degree (i : Nat) (a b : Fin i) :
    (rv (i+1) i * g xv i * xv b * E xv rv i a).totalDegree ≤ 6 ∧
    (rv (i+1) i * g xv i * E xv rv i b).totalDegree ≤ 6 := by
  have hpair := mul_degree_bound _ _ 1 1 (rv_degree (i+1) i) (g_degree i)
  constructor
  · exact mul_degree_bound _ _ 3 3
      (mul_degree_bound _ _ 2 1 hpair (xv_degree b)) (E_degree i a)
  · exact (mul_degree_bound _ _ 2 3 hpair (E_degree i b)).trans (by decide)

theorem final_rows_degree (n : Nat) :
    (E xv rv (n+1) n).totalDegree ≤ 6 ∧
    (xv n * (1-Q xv rv (n+1))).totalDegree ≤ 6 := by
  constructor
  · exact (E_degree _ _).trans (by decide)
  · exact (mul_degree_bound _ _ 1 2 (xv_degree n)
      (one_sub_degree_bound _ _ (Q_degree (n+1)))).trans (by decide)

#print axioms mul_degree_bound
#print axioms one_sub_degree_bound
#print axioms xv_degree
#print axioms rv_degree
#print axioms g_degree
#print axioms Q_degree
#print axioms E_degree
#print axioms source_degree
#print axioms cross_rows_degree
#print axioms source_multiple_degree
#print axioms repair_rows_degree
#print axioms final_rows_degree
/-- Expand the internal repair into the two companion rows whose degrees are checked. -/
theorem repair_expansion (i : Nat) (gate : (i : Nat) → Gate i) (a b : Fin i)
    (h : gate i = Gate.andGate a b) :
    repair xv rv gate i = rv (i+1) i * g xv i * xv b * E xv rv i a +
      rv (i+1) i * g xv i * E xv rv i b := by
  simp only [repair, h]
  ring

#print axioms repair_expansion
end HornENS

