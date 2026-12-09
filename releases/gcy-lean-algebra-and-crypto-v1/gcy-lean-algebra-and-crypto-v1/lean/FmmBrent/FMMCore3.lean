import FMMCore2

/-!
Sonny
Column encoding with base-5 numbers. Each column is one natural number whose base-5 digits, least
significant first, are the coefficients of products 0..R-1 (digit 0 -> 0, 1 -> 1, 2 -> -1, 3 -> 2,
4 -> -2). The kernel decodes with Nat division and remainder, which it computes with fast big-number
arithmetic. A rule built this way is an ordinary `GCY.FMM.Scheme`, so `Scheme.eval_eq_mul` applies.
-/

namespace GCY.FMM

open BigOperators

def decDigit (d : ℕ) : ℤ :=
  if d = 1 then 1 else if d = 2 then -1 else if d = 3 then 2 else if d = 4 then -2 else 0

/-- The first `R` base-5 digits of `x`, decoded. -/
def decN : ℕ → ℕ → List ℤ
  | 0, _ => []
  | R + 1, x => decDigit (x % 5) :: decN R (x / 5)

theorem length_decN : ∀ (R x : ℕ), (decN R x).length = R
  | 0, _ => rfl
  | R + 1, x => by simp [decN, length_decN R (x / 5)]

def colScheme5 (m k n R : ℕ) (uc vc wc : List ℕ) : Scheme m k n R where
  U r a l := (decN R (uc.getD (a.val * k + l.val) 0)).getD r.val 0
  V r l b := (decN R (vc.getD (l.val * n + b.val) 0)).getD r.val 0
  W r i j := (decN R (wc.getD (i.val * n + j.val) 0)).getD r.val 0

def ColOK5 (m k n R : ℕ) (uc vc wc : List ℕ) : Prop :=
  ∀ (a : Fin m) (l : Fin k) (l' : Fin k) (b : Fin n) (i : Fin m) (j : Fin n),
    sum3 (decN R (uc.getD (a.val * k + l.val) 0)) (decN R (vc.getD (l'.val * n + b.val) 0))
      (decN R (wc.getD (i.val * n + j.val) 0)) = if l = l' ∧ a = i ∧ b = j then 1 else 0

instance (m k n R : ℕ) (uc vc wc : List ℕ) : Decidable (ColOK5 m k n R uc vc wc) := by
  unfold ColOK5; infer_instance

theorem colScheme5_brent {m k n R : ℕ} {uc vc wc : List ℕ} (h : ColOK5 m k n R uc vc wc) :
    (colScheme5 m k n R uc vc wc).Brent := by
  intro a l l' b i j
  have e := sum3_eq R _ _ _ (length_decN R (uc.getD (a.val * k + l.val) 0))
    (length_decN R (vc.getD (l'.val * n + b.val) 0)) (length_decN R (wc.getD (i.val * n + j.val) 0))
  simp only [colScheme5]
  rw [e]
  exact h a l l' b i j

end GCY.FMM

#print axioms GCY.FMM.colScheme5_brent
