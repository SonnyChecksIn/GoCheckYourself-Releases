import FMMCore

/-!
Sonny
Rule Strassen: 2 x 2 times 2 x 2, 7 products.
Source file sha256: d6dba92d859ed22cb57f56962ae269a93fb08d37afc21f375689bff6c06432f6
Row-major coefficients: u index i*2+l, v index l*2+j, w index i*2+j.
-/

namespace GCY.FMM.Strassen

open GCY.FMM

def uL : List (List ℤ) := [[1, 0, 0, 1],
    [0, 0, 1, 1],
    [1, 0, 0, 0],
    [0, 0, 0, 1],
    [1, 1, 0, 0],
    [-1, 0, 1, 0],
    [0, 1, 0, -1]]
def vL : List (List ℤ) := [[1, 0, 0, 1],
    [1, 0, 0, 0],
    [0, 1, 0, -1],
    [-1, 0, 1, 0],
    [0, 0, 0, 1],
    [1, 1, 0, 0],
    [0, 0, 1, 1]]
def wL : List (List ℤ) := [[1, 0, 0, 1],
    [0, 0, 1, -1],
    [0, 1, 0, 1],
    [1, 0, 1, 0],
    [-1, 1, 0, 0],
    [0, 0, 0, 1],
    [1, 0, 0, 0]]

def S : Scheme 2 2 2 7 where
  U r a l := (uL.getD r.val []).getD (a.val * 2 + l.val) 0
  V r l b := (vL.getD r.val []).getD (l.val * 2 + b.val) 0
  W r i j := (wL.getD r.val []).getD (i.val * 2 + j.val) 0

theorem brent : S.Brent := by decide +kernel

theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    S.eval A B = A * B :=
  S.eval_eq_mul brent A B

end GCY.FMM.Strassen

#print axioms GCY.FMM.Strassen.scheme_eq_mul
