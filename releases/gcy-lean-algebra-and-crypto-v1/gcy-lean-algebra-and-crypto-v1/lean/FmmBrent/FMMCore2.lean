import FMMCore

/-!
Sonny
Faster encoding for the coefficient check. Coefficients are stored by column: for each input or
output position, a string with one digit per product (0 -> 0, 1 -> 1, 2 -> -1, 3 -> 2, 4 -> -2).
A rule built this way is an ordinary `GCY.FMM.Scheme`, so the reviewed theorem
`Scheme.eval_eq_mul` applies. The check `ColOK` sums three aligned lists for each coefficient,
which costs about R steps instead of about R^2 for indexed sums over `Fin R`.
-/

namespace GCY.FMM

open BigOperators

/-- Digit code for one coefficient. -/
def dec (c : Char) : ℤ :=
  if c = '1' then 1 else if c = '2' then -1 else if c = '3' then 2 else if c = '4' then -2 else 0

/-- Decode one column string. -/
def decRow (s : String) : List ℤ := s.toList.map dec

/-- Sum over aligned positions of x_r * y_r * z_r. -/
def sum3 : List ℤ → List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys, z :: zs => x * y * z + sum3 xs ys zs
  | _, _, _ => 0

theorem sum3_eq : ∀ (R : ℕ) (x y z : List ℤ), x.length = R → y.length = R → z.length = R →
    (∑ r : Fin R, x.getD r.val 0 * y.getD r.val 0 * z.getD r.val 0) = sum3 x y z := by
  intro R
  induction R with
  | zero =>
    intro x y z hx hy hz
    rw [List.length_eq_zero_iff] at hx
    subst hx
    simp [sum3]
  | succ R ih =>
    intro x y z hx hy hz
    match x, y, z, hx, hy, hz with
    | a :: xs, b :: ys, c :: zs, hx, hy, hz =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy hz
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, sum3]
      rw [ih xs ys zs hx hy hz]

/-- A rule stored by columns. -/
def colScheme (m k n R : ℕ) (uc vc wc : List String) : Scheme m k n R where
  U r a l := (decRow (uc.getD (a.val * k + l.val) "")).getD r.val 0
  V r l b := (decRow (vc.getD (l.val * n + b.val) "")).getD r.val 0
  W r i j := (decRow (wc.getD (i.val * n + j.val) "")).getD r.val 0

/-- The column-form check: every column has length R, and every coefficient sum is right. -/
def ColOK (m k n R : ℕ) (uc vc wc : List String) : Prop :=
  (∀ (a : Fin m) (l : Fin k), (decRow (uc.getD (a.val * k + l.val) "")).length = R) ∧
  (∀ (l : Fin k) (b : Fin n), (decRow (vc.getD (l.val * n + b.val) "")).length = R) ∧
  (∀ (i : Fin m) (j : Fin n), (decRow (wc.getD (i.val * n + j.val) "")).length = R) ∧
  ∀ (a : Fin m) (l : Fin k) (l' : Fin k) (b : Fin n) (i : Fin m) (j : Fin n),
    sum3 (decRow (uc.getD (a.val * k + l.val) "")) (decRow (vc.getD (l'.val * n + b.val) ""))
      (decRow (wc.getD (i.val * n + j.val) "")) = if l = l' ∧ a = i ∧ b = j then 1 else 0

instance (m k n R : ℕ) (uc vc wc : List String) : Decidable (ColOK m k n R uc vc wc) := by
  unfold ColOK; infer_instance

theorem colScheme_brent {m k n R : ℕ} {uc vc wc : List String} (h : ColOK m k n R uc vc wc) :
    (colScheme m k n R uc vc wc).Brent := by
  obtain ⟨hu, hv, hw, hs⟩ := h
  intro a l l' b i j
  have e := sum3_eq R _ _ _ (hu a l) (hv l' b) (hw i j)
  simp only [colScheme]
  rw [e]
  exact hs a l l' b i j

end GCY.FMM

#print axioms GCY.FMM.colScheme_brent
