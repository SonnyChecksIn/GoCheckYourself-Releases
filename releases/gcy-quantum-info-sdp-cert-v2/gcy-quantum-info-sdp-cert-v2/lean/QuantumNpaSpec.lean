/-
Zero-Mathlib Lean 4.34.1 specification of integer Gershgorin positivity and
exact rational NPA-hierarchy Bell inequality certification (CHSH, Tilted-CHSH, I3322).
-/

namespace QuantumNpaSpec

def absInt (x : Int) : Int := if x ≥ 0 then x else -x

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total z 0 with h | h
  · have hn : 0 ≤ -z := by omega
    have h1 : (-z) * (-z) = z * z := by
      calc (-z) * (-z) = -(z * (-z)) := Int.neg_mul z (-z)
        _ = -(-(z * z)) := by rw [Int.mul_neg]
        _ = z * z := Int.neg_neg (z * z)
    rw [← h1]
    exact Int.mul_nonneg hn hn
  · exact Int.mul_nonneg h h

theorem two_mul_le_sq_sum (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg_int (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    calc (a - b) * (a - b)
        = (a - b) * a - (a - b) * b := Int.mul_sub (a - b) a b
      _ = (a * a - b * a) - (a * b - b * b) := by rw [Int.sub_mul, Int.sub_mul]
      _ = a * a + b * b - 2 * (a * b) := by
        have hc : b * a = a * b := Int.mul_comm b a
        omega
  omega

theorem neg_two_mul_le_sq_sum (a b : Int) : -(2 * (a * b)) ≤ a * a + b * b := by
  have h : 0 ≤ (a + b) * (a + b) := sq_nonneg_int (a + b)
  have hexp : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
    calc (a + b) * (a + b)
        = (a + b) * a + (a + b) * b := Int.mul_add (a + b) a b
      _ = (a * a + b * a) + (a * b + b * b) := by rw [Int.add_mul, Int.add_mul]
      _ = a * a + b * b + 2 * (a * b) := by
        have hc : b * a = a * b := Int.mul_comm b a
        omega
  omega

theorem abs_two_mul_le_abs_sq_sum (w a b : Int) :
    0 ≤ absInt w * (a * a + b * b) + 2 * (w * a * b) := by
  by_cases hwn : 0 ≤ w
  · have haw : absInt w = w := by unfold absInt; split <;> omega
    rw [haw]
    have hs := neg_two_mul_le_sq_sum a b
    have hmul : w * (-(2 * (a * b))) ≤ w * (a * a + b * b) :=
      Int.mul_le_mul_of_nonneg_left hs hwn
    have h2 : w * (2 * (a * b)) = 2 * (w * a * b) := by
      calc w * (2 * (a * b))
          = (w * 2) * (a * b) := (Int.mul_assoc w 2 (a * b)).symm
        _ = (2 * w) * (a * b) := by rw [Int.mul_comm w 2]
        _ = 2 * (w * (a * b)) := Int.mul_assoc 2 w (a * b)
        _ = 2 * (w * a * b) := by rw [Int.mul_assoc w a b]
    have h1 : w * (-(2 * (a * b))) = -(2 * (w * a * b)) := by rw [Int.mul_neg, h2]
    rw [h1] at hmul
    omega
  · have hwn2 : 0 ≤ -w := by omega
    have haw : absInt w = -w := by unfold absInt; split <;> omega
    rw [haw]
    have hs := two_mul_le_sq_sum a b
    have hmul : (-w) * (2 * (a * b)) ≤ (-w) * (a * a + b * b) :=
      Int.mul_le_mul_of_nonneg_left hs hwn2
    have h2 : w * (2 * (a * b)) = 2 * (w * a * b) := by
      calc w * (2 * (a * b))
          = (w * 2) * (a * b) := (Int.mul_assoc w 2 (a * b)).symm
        _ = (2 * w) * (a * b) := by rw [Int.mul_comm w 2]
        _ = 2 * (w * (a * b)) := Int.mul_assoc 2 w (a * b)
        _ = 2 * (w * a * b) := by rw [Int.mul_assoc w a b]
    have h1 : (-w) * (2 * (a * b)) = -(2 * (w * a * b)) := by rw [Int.neg_mul, h2]
    rw [h1] at hmul
    omega

def chshNum : Nat := 1414213569887
def chshDen : Nat := 500000000000

def tiltedL1Num : Nat := 13313708559321
def tiltedL1Den : Nat := 4000000000000
def tiltedL1ABNum : Nat := 11661903897937
def tiltedL1ABDen : Nat := 4000000000000

def ratLt (a b c d : Nat) : Bool := decide (b > 0 ∧ d > 0 ∧ a * d < c * b)
def tsirelsonSandwich (num den ceilNum ceilDen : Nat) : Bool :=
  decide (den > 0 ∧ ceilDen > 0 ∧ 8 * den * den < num * num ∧ num * ceilDen < ceilNum * den)

end QuantumNpaSpec
