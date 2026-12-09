import FMMCore2

/-!
Sonny
Rule C2Strassen: 2 x 2 times 2 x 2, 7 products (column encoding).
Source file sha256: d6dba92d859ed22cb57f56962ae269a93fb08d37afc21f375689bff6c06432f6
Column p of uc is u[r][p] for r = 0..6, with u row-major (i*2+l); likewise vc (l*2+j) and wc (i*2+j).
Digits: 0 -> 0, 1 -> 1, 2 -> -1, 3 -> 2, 4 -> -2.
-/

namespace GCY.FMM.C2Strassen

open GCY.FMM

def uc : List String := ["1010120",
    "0000101",
    "0100010",
    "1101002"]
def vc : List String := ["1102010",
    "0010010",
    "0001001",
    "1020101"]
def wc : List String := ["1001201",
    "0010100",
    "0101000",
    "1210010"]

theorem ok : ColOK 2 2 2 7 uc vc wc := by decide +kernel

theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    (colScheme 2 2 2 7 uc vc wc).eval A B = A * B :=
  (colScheme 2 2 2 7 uc vc wc).eval_eq_mul (colScheme_brent ok) A B

end GCY.FMM.C2Strassen

#print axioms GCY.FMM.C2Strassen.scheme_eq_mul
