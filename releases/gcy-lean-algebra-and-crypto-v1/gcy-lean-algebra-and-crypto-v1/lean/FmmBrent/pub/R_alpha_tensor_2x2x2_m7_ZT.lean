import FMMCore

/-!
Sonny
Rule R_alpha_tensor_2x2x2_m7_ZT: 2 x 2 times 2 x 2, 7 products.
Source file sha256: 2aaea925d80f5996ab61183310c95e31f57d559e069c7dbce325abfd4db0eb07
Row-major coefficients: u index i*2+l, v index l*2+j, w index i*2+j.
-/

namespace GCY.FMM.R_alpha_tensor_2x2x2_m7_ZT

open GCY.FMM

def uL : List (List ℤ) := [[0, 0, 1, -1],
    [1, 0, 1, -1],
    [1, -1, 1, -1],
    [0, 1, 0, 0],
    [1, 0, 1, 0],
    [1, 0, 0, 0],
    [0, 0, 0, 1]]
def vL : List (List ℤ) := [[0, 1, 0, 0],
    [0, 1, 1, 1],
    [0, 0, 1, 1],
    [0, 0, 1, 0],
    [1, 1, 1, 1],
    [1, 0, 0, 0],
    [0, 1, 0, 1]]
def wL : List (List ℤ) := [[0, -1, 0, 1],
    [0, 1, -1, 0],
    [0, -1, 0, 0],
    [1, -1, 0, 0],
    [0, 0, 1, 0],
    [1, 0, -1, 0],
    [0, 0, -1, 1]]

def S : Scheme 2 2 2 7 where
  U r a l := (uL.getD r.val []).getD (a.val * 2 + l.val) 0
  V r l b := (vL.getD r.val []).getD (l.val * 2 + b.val) 0
  W r i j := (wL.getD r.val []).getD (i.val * 2 + j.val) 0

theorem brent : S.Brent := by decide +kernel

theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    S.eval A B = A * B :=
  S.eval_eq_mul brent A B

end GCY.FMM.R_alpha_tensor_2x2x2_m7_ZT

#print axioms GCY.FMM.R_alpha_tensor_2x2x2_m7_ZT.scheme_eq_mul
