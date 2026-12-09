import FMMCore3

/-!
Sonny
Rule C3Strassen: 2 x 2 times 2 x 2, 7 products (base-5 column encoding).
Source file sha256: d6dba92d859ed22cb57f56962ae269a93fb08d37afc21f375689bff6c06432f6
Column p of uc encodes u[r][p] for r = 0..6, with u row-major (i*2+l); likewise vc (l*2+j) and wc (i*2+j).
Each column is a natural number whose base-5 digits, least significant first, are the coefficients
(0 -> 0, 1 -> 1, 2 -> -1, 3 -> 2, 4 -> -2).
-/

namespace GCY.FMM.C3Strassen

open GCY.FMM

def uc : List ℕ := [6901,
    16250,
    3130,
    31381]
def vc : List ℕ := [3381,
    3150,
    15750,
    16301]
def wc : List ℕ := [17001,
    650,
    130,
    3161]

theorem ok : ColOK5 2 2 2 7 uc vc wc := by decide +kernel

theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    (colScheme5 2 2 2 7 uc vc wc).eval A B = A * B :=
  (colScheme5 2 2 2 7 uc vc wc).eval_eq_mul (colScheme5_brent ok) A B

end GCY.FMM.C3Strassen

#print axioms GCY.FMM.C3Strassen.scheme_eq_mul
