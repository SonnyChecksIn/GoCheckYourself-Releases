/-
Zero-Mathlib Lean 4.34.1 specification of S-box bijection certificates
and arithmetic round-degree lower bounds for Poseidon2 ZK permutations.
-/

namespace Poseidon2Spec

def pBabyBear : Nat := 2013265921
def pKoalaBear : Nat := 2130706433
def pGoldilocks : Nat := 18446744069414584321
def pBN254 : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

def sboxBijectionValid (p d dInv : Nat) : Bool :=
  decide (p > 2 ∧ d > 1 ∧ dInv > 0 ∧ dInv < p - 1 ∧ (d * dInv) % (p - 1) = 1 ∧ Nat.gcd d (p - 1) = 1)

def cicoDegreeAtLeast (d rounds threshold : Nat) : Bool :=
  decide (d > 1 ∧ rounds > 0 ∧ d ^ rounds ≥ threshold)

theorem mod_inv_implies_coprime (d dInv m : Nat) (_hm : m > 1) (h : (d * dInv) % m = 1) :
    Nat.gcd d m = 1 := by
  obtain ⟨ka, hka⟩ := Nat.dvd_trans (Nat.gcd_dvd_left d m) (Nat.dvd_mul_right d dInv)
  obtain ⟨kb, hkb⟩ := Nat.gcd_dvd_right d m
  have hq := Nat.div_add_mod (d * dInv) m
  have hrem : (d * dInv) % m = d * dInv - m * (d * dInv / m) := by omega
  have hsub : Nat.gcd d m * (ka - kb * (d * dInv / m)) = 1 := by
    rw [Nat.mul_sub, ← hka]
    have hmul : Nat.gcd d m * (kb * (d * dInv / m)) = m * (d * dInv / m) := by
      rw [← Nat.mul_assoc, ← hkb]
    rw [hmul, ← hrem, h]
  exact Nat.eq_one_of_dvd_one ⟨ka - kb * (d * dInv / m), hsub.symm⟩

end Poseidon2Spec
