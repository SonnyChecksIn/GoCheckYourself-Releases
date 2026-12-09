import FMMCore

/-!
Sonny
Rule R_alpha_tensor_2x3x3_m15_ZT: 2 x 3 times 3 x 3, 15 products.
Source file sha256: e79a7424720363b29dc0685e00af4efdda73fbfc35281da13ee2d3fdc0b1ed70
Row-major coefficients: u index i*3+l, v index l*3+j, w index i*3+j.
-/

namespace GCY.FMM.R_alpha_tensor_2x3x3_m15_ZT

open GCY.FMM

def uL : List (List ℤ) := [[0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, -1],
    [1, 0, 0, 0, 0, 0],
    [1, 0, -1, 0, 0, 0],
    [0, 0, 1, 0, 0, -1],
    [0, 1, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, 1],
    [1, 0, 0, -1, 1, 0],
    [0, 0, 0, 1, -1, 0],
    [0, 1, -1, 0, -1, 1],
    [0, 1, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0],
    [1, -1, 0, -1, 1, 0],
    [0, 0, 0, 1, 0, -1],
    [1, 0, 0, -1, 0, 0]]
def vL : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 1, 1, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 1, -1, 0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 1, 0, 0, 1, 0, -1],
    [0, 0, 0, 0, 1, -1, 0, 1, 0],
    [0, 0, 0, 1, 0, 0, 0, -1, 0],
    [0, 1, 0, 0, 0, 1, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 1, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, -1, 0, 0, -1, 0, 0, 0]]
def wL : List (List ℤ) := [[1, 0, 0, 1, 0, 0],
    [1, 0, 0, 0, 0, -1],
    [0, 0, -1, 0, 0, -1],
    [-1, 0, -1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [1, 0, 0, 1, -1, 0],
    [0, 1, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 1],
    [0, 0, 0, -1, 1, 0],
    [1, -1, 0, 1, -1, 0],
    [0, 0, 0, 0, 1, 0],
    [0, -1, -1, 0, 0, 0],
    [0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 1]]

def S : Scheme 2 3 3 15 where
  U r a l := (uL.getD r.val []).getD (a.val * 3 + l.val) 0
  V r l b := (vL.getD r.val []).getD (l.val * 3 + b.val) 0
  W r i j := (wL.getD r.val []).getD (i.val * 3 + j.val) 0

theorem brent : S.Brent := by decide +kernel

theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 3) ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ) :
    S.eval A B = A * B :=
  S.eval_eq_mul brent A B

end GCY.FMM.R_alpha_tensor_2x3x3_m15_ZT

#print axioms GCY.FMM.R_alpha_tensor_2x3x3_m15_ZT.scheme_eq_mul
