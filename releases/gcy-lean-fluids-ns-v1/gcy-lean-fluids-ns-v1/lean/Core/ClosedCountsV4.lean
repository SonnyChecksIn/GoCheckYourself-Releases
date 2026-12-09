import TupleDecompositionV3
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

                                                                                  
set_option autoImplicit false
open scoped BigOperators
open Finset
namespace ClosedCountsV4
open CenteredBridge LeafCountsV3 TupleDecompositionV3

theorem sum_successors (n : Nat) :
    2*(∑ i ∈ range n, (i+1))=n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; nlinarith

theorem sum_successor_squares (n : Nat) :
    6*(∑ i ∈ range n, (i+1)^2)=n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; nlinarith

theorem triple_pair_first (M i : Nat) (hi : i<M+1) :
    Fintype.card (PairSum (2*M+1) (3*M-i))=M+1+i := by
  rw [pair_card _ _ (by omega)]
  omega

theorem triple_pair_second (M i : Nat) (hi : i<M) :
    Fintype.card (PairSum (2*M+1) (3*M-(M+1+i)))=2*M-i := by
  rw [pair_card _ _ (by omega)]
  omega

theorem triple_count (M : Nat) :
    Fintype.card (IndexTuple 3 M)=3*M^2+3*M+1 := by
  rw [triple_card_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i : Nat => Fintype.card (PairSum (2*M+1) (3*M-i)))]
  have hn : 2*M+1=(M+1)+M := by omega
  conv_lhs => arg 1; rw [hn]
  rw [sum_range_add]
  have hfirst :
      (∑ i ∈ range (M+1), Fintype.card (PairSum (2*M+1) (3*M-i)))=
      ∑ i ∈ range (M+1), (M+1+i) := by
    apply sum_congr rfl
    intro i hi
    exact triple_pair_first M i (mem_range.mp hi)
  have hsecond :
      (∑ i ∈ range M, Fintype.card (PairSum (2*M+1) (3*M-(M+1+i))))=
      ∑ i ∈ range M, (2*M-i) := by
    apply sum_congr rfl
    intro i hi
    exact triple_pair_second M i (mem_range.mp hi)
  rw [hfirst,hsecond]
  have ha : (∑ i ∈ range (M+1), (M+1+i))=
      (M+1)*(M+1)+(∑ i ∈ range (M+1), i) := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hb : (∑ i ∈ range M, (2*M-i))=
      (∑ i ∈ range M, (M+(i+1))) := by
    rw [← sum_range_reflect (fun i => M+(i+1)) M]
    apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    congr 1
    omega
  rw [ha,hb,sum_add_distrib]
  simp only [sum_const,card_range,smul_eq_mul]
  have hsum := sum_successors M
  have hsum' := sum_range_id_mul_two (M+1)
  simp only [Nat.add_sub_cancel] at hsum'
  nlinarith

theorem quartet_pair_first (M t : Nat) (ht : t<2*M+1) :
    Fintype.card (PairSum (2*M+1) t)=t+1 ∧
    Fintype.card (PairSum (2*M+1) (4*M-t))=t+1 := by
  constructor <;> rw [pair_card _ _ (by omega)] <;> omega

theorem quartet_pair_second (M t : Nat) (ht : t<2*M) :
    Fintype.card (PairSum (2*M+1) (2*M+1+t))=2*M-t ∧
    Fintype.card (PairSum (2*M+1) (4*M-(2*M+1+t)))=2*M-t := by
  constructor <;> rw [pair_card _ _ (by omega)] <;> omega

theorem quartet_count (M : Nat) :
    3*Fintype.card (IndexTuple 4 M)=(2*M+1)*(8*M^2+8*M+3) := by
  rw [quartet_card_sum]
  rw [Fin.sum_univ_eq_sum_range (fun t : Nat =>
    Fintype.card (PairSum (2*M+1) t)*Fintype.card (PairSum (2*M+1) (4*M-t)))]
  have hn : 4*M+1=(2*M+1)+2*M := by omega
  rw [hn,sum_range_add]
  have ha :
      (∑ t ∈ range (2*M+1),
        Fintype.card (PairSum (2*M+1) t)*Fintype.card (PairSum (2*M+1) (4*M-t)))=
      ∑ t ∈ range (2*M+1), (t+1)^2 := by
    apply sum_congr rfl
    intro t ht
    rw [(quartet_pair_first M t (mem_range.mp ht)).1,
        (quartet_pair_first M t (mem_range.mp ht)).2,pow_two]
  have hb :
      (∑ t ∈ range (2*M),
        Fintype.card (PairSum (2*M+1) (2*M+1+t))*
        Fintype.card (PairSum (2*M+1) (4*M-(2*M+1+t))))=
      ∑ t ∈ range (2*M), (t+1)^2 := by
    calc
      _ = ∑ t ∈ range (2*M), (2*M-t)^2 := by
        apply sum_congr rfl
        intro t ht
        rw [(quartet_pair_second M t (mem_range.mp ht)).1,
            (quartet_pair_second M t (mem_range.mp ht)).2,pow_two]
      _ = _ := by
        rw [← sum_range_reflect (fun t => (t+1)^2) (2*M)]
        apply sum_congr rfl
        intro t ht
        have hlt := mem_range.mp ht
        have he : 2*M-t=(2*M-1-t)+1 := by omega
        rw [he]
  rw [ha,hb,sum_range_succ]
  have hs := sum_successor_squares (2*M)
  nlinarith

theorem centered_triple_count (M : Nat) :
    Fintype.card (CenteredTuple 3 M)=3*M^2+3*M+1 := by
  rw [centered_card,triple_count]

theorem centered_quartet_count (M : Nat) :
    Fintype.card (CenteredTuple 4 M)=(2*M+1)*(8*M^2+8*M+3)/3 := by
  rw [centered_card,← quartet_count]
  omega

#print axioms sum_successors
#print axioms sum_successor_squares
#print axioms triple_pair_first
#print axioms triple_pair_second
#print axioms triple_count
#print axioms quartet_pair_first
#print axioms quartet_pair_second
#print axioms quartet_count
#print axioms centered_triple_count
#print axioms centered_quartet_count
end ClosedCountsV4
