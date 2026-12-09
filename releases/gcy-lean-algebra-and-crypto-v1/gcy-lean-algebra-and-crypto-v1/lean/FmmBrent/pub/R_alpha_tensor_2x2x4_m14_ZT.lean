import FMMCore

/-!
Sonny
Rule R_alpha_tensor_2x2x4_m14_ZT: 2 x 2 times 2 x 4, 14 products.
Source file sha256: e697570a2ec6d5f88878a529a2496027e023e174d4a96f1333195993b39ab358
Row-major coefficients: u index i*2+l, v index l*4+j, w index i*4+j.
-/

namespace GCY.FMM.R_alpha_tensor_2x2x4_m14_ZT

open GCY.FMM

def uL : List (List ℤ) := [[1, 0, 0, 0],
    [1, -1, 0, 0],
    [1, 0, 0, 1],
    [0, 0, 0, 1],
    [1, 0, 0, 0],
    [1, -1, 0, 0],
    [1, -1, 0, -1],
    [0, 1, 0, 1],
    [1, -1, 1, -1],
    [0, 0, 0, 1],
    [1, 0, 1, 0],
    [0, 0, 1, -1],
    [0, 0, 1, 0],
    [0, 1, 0, 1]]
def vL : List (List ℤ) := [[0, 0, 0, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, 0, 0, -1],
    [1, 0, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 1, 1, 0, 0, 0, 1, 0],
    [0, 1, 1, 0, 0, 1, 1, 0],
    [0, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 1, 1, 1, 1]]
def wL : List (List ℤ) := [[0, 0, 0, 1, 0, 0, 0, -1],
    [1, 0, 0, -1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, -1],
    [-1, 0, 0, 0, 1, 0, 0, 0],
    [0, -1, 1, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 1, 0],
    [0, 1, 0, 0, 0, 0, -1, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [-1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, -1],
    [0, 0, 0, 0, 0, 1, -1, 0],
    [1, 0, 0, 0, 0, 0, 0, 0]]

def S : Scheme 2 2 4 14 where
  U r a l := (uL.getD r.val []).getD (a.val * 2 + l.val) 0
  V r l b := (vL.getD r.val []).getD (l.val * 4 + b.val) 0
  W r i j := (wL.getD r.val []).getD (i.val * 4 + j.val) 0

theorem brent : S.Brent := by decide +kernel

theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 4) ℚ) :
    S.eval A B = A * B :=
  S.eval_eq_mul brent A B

end GCY.FMM.R_alpha_tensor_2x2x4_m14_ZT

#print axioms GCY.FMM.R_alpha_tensor_2x2x4_m14_ZT.scheme_eq_mul
