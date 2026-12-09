import GeneratingCountsV3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

                                                                                        
set_option autoImplicit false
open scoped BigOperators
namespace FifthCountV3
open PowerSeries GeneratingCountsV3

noncomputable def chooseSeries : PowerSeries Int :=
  mk fun n => (Nat.choose (4+n) 4 : Int)

theorem shifted_choose (t n : Nat) :
    coeff t ((X : PowerSeries Int)^n*chooseSeries)=
      if n≤t then (Nat.choose (4+(t-n)) 4 : Int) else 0 := by
  rw [coeff_X_pow_mul']
  simp [chooseSeries]

theorem fifth_expansion (L : Nat) :
    intervalSeries L ^ 5 =
      chooseSeries - (5:Nat) • (X^L*chooseSeries) +
      (10:Nat) • (X^(L*2)*chooseSeries) -
      (10:Nat) • (X^(L*3)*chooseSeries) +
      (5:Nat) • (X^(L*4)*chooseSeries) - X^(L*5)*chooseSeries := by
  rw [interval_fifth]
  change (1-X^L)^5*chooseSeries=_
  simp only [pow_mul,nsmul_eq_mul]
  ring

theorem bounded_fifth_count (L t : Nat) :
    (Fintype.card (BoundedTuple 5 L t) : Int)=
      (Nat.choose (4+t) 4 : Int) -
      5*(if L≤t then (Nat.choose (4+(t-L)) 4 : Int) else 0) +
      10*(if L*2≤t then (Nat.choose (4+(t-L*2)) 4 : Int) else 0) -
      10*(if L*3≤t then (Nat.choose (4+(t-L*3)) 4 : Int) else 0) +
      5*(if L*4≤t then (Nat.choose (4+(t-L*4)) 4 : Int) else 0) -
      (if L*5≤t then (Nat.choose (4+(t-L*5)) 4 : Int) else 0) := by
  rw [← coeff_interval_power,fifth_expansion]
  simp only [map_sub,map_add,map_nsmul,shifted_choose]
  simp only [chooseSeries,coeff_mk]
  simp only [nsmul_eq_mul]
  norm_num

theorem fifth_centered_inclusion (M : Nat) :
    (Fintype.card (CenteredBridge.CenteredTuple 5 M) : Int)=
      (Nat.choose (5*M+4) 4 : Int)-5*(Nat.choose (3*M+3) 4 : Int)+
        10*(Nat.choose (M+2) 4 : Int) := by
  rw [CenteredBridge.centered_card]
  change (Fintype.card (BoundedTuple 5 (2*M+1) (5*M)) : Int)=_
  rw [bounded_fifth_count]
  have h3 : ¬ (2*M+1)*3≤5*M := by omega
  have h4 : ¬ (2*M+1)*4≤5*M := by omega
  have h5 : ¬ (2*M+1)*5≤5*M := by omega
  simp only [h3,h4,h5,ite_false,mul_zero,sub_zero,add_zero]
  by_cases hM : M=0
  · subst M; norm_num [Nat.choose]
  · have h1 : 2*M+1≤5*M := by omega
    have he1 : 4+(5*M-(2*M+1))=3*M+3 := by omega
    have he0 : 4+5*M=5*M+4 := by omega
    rw [if_pos h1,he1,he0]
    by_cases hM1 : M=1
    · subst M; norm_num [Nat.choose]
    · have h2 : (2*M+1)*2≤5*M := by omega
      have he2 : 4+(5*M-(2*M+1)*2)=M+2 := by omega
      rw [if_pos h2,he2]

#print axioms shifted_choose
#print axioms fifth_expansion
#print axioms bounded_fifth_count
#print axioms fifth_centered_inclusion
end FifthCountV3
