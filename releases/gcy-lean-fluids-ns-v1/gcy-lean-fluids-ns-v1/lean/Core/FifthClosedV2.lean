import FifthCountV3
import CountCorollaries
import Mathlib.Data.Nat.Choose.Factorization

                                                                                  
set_option autoImplicit false
namespace FifthClosedV2
open CenteredBridge FifthCountV3

theorem choose_four_shift (n : Nat) :
    (24:Nat)*Nat.choose (n+4) 4=(n+1)*(n+2)*(n+3)*(n+4) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n+4) 4
  norm_num [Nat.descFactorial,Nat.factorial] at h
  nlinarith

theorem fifth_count_cross (M : Nat) :
    12*Fintype.card (CenteredTuple 5 M)=
      115*M^4+230*M^3+185*M^2+70*M+12 := by
  have hc := fifth_centered_inclusion M
  by_cases hM : M=0
  · subst M
    norm_num [Nat.choose] at hc
    omega
  · by_cases hM1 : M=1
    · subst M
      norm_num [Nat.choose] at hc
      omega
    · have hM2 : 2≤M := by omega
      have h0 := choose_four_shift (5*M)
      have h1 := choose_four_shift (3*M-1)
      have h2 := choose_four_shift (M-2)
      have he1 : 3*M-1+4=3*M+3 := by omega
      have he2 : M-2+4=M+2 := by omega
      rw [he1] at h1
      rw [he2] at h2
      have h0z := congrArg (fun n : Nat => (n:Int)) h0
      have h1z := congrArg (fun n : Nat => (n:Int)) h1
      have h2z := congrArg (fun n : Nat => (n:Int)) h2
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h0z h1z h2z
      rw [Nat.cast_sub (by omega : 1≤3*M)] at h1z
      rw [Nat.cast_sub hM2] at h2z
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h1z h2z
      have hz : (12:Int)*(Fintype.card (CenteredTuple 5 M):Int)=
          115*(M:Int)^4+230*(M:Int)^3+185*(M:Int)^2+70*(M:Int)+12 := by
        nlinarith
      exact_mod_cast hz

theorem fifth_count (M : Nat) :
    Fintype.card (CenteredTuple 5 M)=
      (115*M^4+230*M^3+185*M^2+70*M+12)/12 := by
  rw [← fifth_count_cross]
  omega

theorem fifth_array_count (d M : Nat) :
    Fintype.card (CenteredArray 5 d M)=
      ((115*M^4+230*M^3+185*M^2+70*M+12)/12)^d := by
  rw [centered_array_card,← centered_card 5 M,fifth_count]

#print axioms choose_four_shift
#print axioms fifth_count_cross
#print axioms fifth_count
#print axioms fifth_array_count
end FifthClosedV2
