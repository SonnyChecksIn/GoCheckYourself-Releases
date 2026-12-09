import FMMCore

/-!
Sonny
Rule R_alpha_tensor_2x2x3_m11_ZT: 2 x 2 times 2 x 3, 11 products.
Source file sha256: c1de45edb2b033f2ebe2a91e16e5fc367f767069b4324bc19c397bb782861d76
Row-major coefficients: u index i*2+l, v index l*3+j, w index i*3+j.
-/

namespace GCY.FMM.R_alpha_tensor_2x2x3_m11_ZT

open GCY.FMM

def uL : List (List ℤ) := [[0, 0, 1, 0],
    [0, 0, 1, 1],
    [0, 1, 1, 0],
    [0, 1, 0, 0],
    [1, 1, 0, 0],
    [1, 0, -1, 0],
    [1, 0, 0, 0],
    [0, 1, 0, -1],
    [0, 0, 1, -1],
    [0, 1, 0, 0],
    [0, 0, 0, 1]]
def vL : List (List ℤ) := [[0, 1, 0, 0, -1, 0],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 1, 0, 1, 0],
    [0, 0, 1, 0, 0, -1],
    [0, 0, 1, 0, 0, 0],
    [0, 1, 1, 0, 0, 0],
    [1, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 1],
    [1, 0, 0, 0, 0, 0],
    [0, 0, 1, -1, 0, 0],
    [1, 0, 0, 1, 0, 0]]
def wL : List (List ℤ) := [[0, 1, 0, 0, 1, 0],
    [0, 0, 0, 0, 1, -1],
    [0, 1, 0, 0, 0, 1],
    [0, 0, -1, 0, 0, -1],
    [1, -1, 1, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -1],
    [0, 0, 0, 1, 0, 0],
    [-1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0]]

def S : Scheme 2 2 3 11 where
  U r a l := (uL.getD r.val []).getD (a.val * 2 + l.val) 0
  V r l b := (vL.getD r.val []).getD (l.val * 3 + b.val) 0
  W r i j := (wL.getD r.val []).getD (i.val * 3 + j.val) 0

theorem brent : S.Brent := by decide +kernel

theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 3) ℚ) :
    S.eval A B = A * B :=
  S.eval_eq_mul brent A B

end GCY.FMM.R_alpha_tensor_2x2x3_m11_ZT

#print axioms GCY.FMM.R_alpha_tensor_2x2x3_m11_ZT.scheme_eq_mul
