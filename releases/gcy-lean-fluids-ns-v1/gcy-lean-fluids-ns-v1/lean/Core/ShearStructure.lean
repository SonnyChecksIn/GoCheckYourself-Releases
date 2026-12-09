import ShearRecurrenceV2

                                                                                       
set_option autoImplicit false
namespace ShearStructure
open ShearRecurrenceV2

theorem degree_support (k a b : Nat) (j l : Int) (h : a+b≠k) : coeff k a b j l=0 := by
  induction k generalizing a b j l with
  | zero =>
    unfold coeff
    split_ifs with hc
    · rcases hc with ⟨ha,hb,hjl,hj⟩
      omega
    · rfl
  | succ k ih =>
    have hA : (if a=0 then 0 else coeff k (a-1) b j (l-1)-coeff k (a-1) b (j+1) l)=0 := by
      split_ifs with ha
      · rfl
      · have hn : a-1+b≠k := by omega
        rw [ih _ _ _ _ hn,ih _ _ _ _ hn,sub_self]
    have hB : (if b=0 then 0 else coeff k a (b-1) j (l+1)-coeff k a (b-1) (j-1) l)=0 := by
      split_ifs with hb
      · rfl
      · have hn : a+(b-1)≠k := by omega
        rw [ih _ _ _ _ hn,ih _ _ _ _ hn,sub_self]
    simp only [coeff,hA,hB,zero_add,zero_div]

theorem momentum_support (k a b : Nat) (j l : Int)
    (h : (a:Int)-(b:Int)+j-l≠0) : coeff k a b j l=0 := by
  induction k generalizing a b j l with
  | zero =>
    unfold coeff
    split_ifs with hc
    · rcases hc with ⟨ha,hb,hjl,hj⟩
      omega
    · rfl
  | succ k ih =>
    have hA : (if a=0 then 0 else coeff k (a-1) b j (l-1)-coeff k (a-1) b (j+1) l)=0 := by
      split_ifs with ha
      · rfl
      · have h1 : ((a-1:Nat):Int)-(b:Int)+j-(l-1)≠0 := by omega
        have h2 : ((a-1:Nat):Int)-(b:Int)+(j+1)-l≠0 := by omega
        rw [ih _ _ _ _ h1,ih _ _ _ _ h2,sub_self]
    have hB : (if b=0 then 0 else coeff k a (b-1) j (l+1)-coeff k a (b-1) (j-1) l)=0 := by
      split_ifs with hb
      · rfl
      · have h1 : (a:Int)-((b-1:Nat):Int)+j-(l+1)≠0 := by omega
        have h2 : (a:Int)-((b-1:Nat):Int)+(j-1)-l≠0 := by omega
        rw [ih _ _ _ _ h1,ih _ _ _ _ h2,sub_self]
    simp only [coeff,hA,hB,zero_add,zero_div]

theorem top_only (k a b : Nat) (h : a≠k ∨ b≠0) :
    coeff k a b 2 (2+(k:Int))=0 := by
  by_cases hd : a+b=k
  · have hm : (a:Int)-(b:Int)+2-(2+(k:Int))≠0 := by omega
    exact momentum_support _ _ _ _ _ hm
  · exact degree_support _ _ _ _ _ hd

theorem odd_diagonal_zero (k a b : Nat) (j : Int) (hk : Odd k) :
    coeff k a b j j=0 := by
  by_cases hd : a+b=k
  · have hm : (a:Int)-(b:Int)+j-j≠0 := by
      rcases hk with ⟨t,ht⟩
      omega
    exact momentum_support _ _ _ _ _ hm
  · exact degree_support _ _ _ _ _ hd

#print axioms degree_support
#print axioms momentum_support
#print axioms top_only
#print axioms odd_diagonal_zero
end ShearStructure
