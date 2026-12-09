import InitialDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/- Author: Sonny.
   Small algebraic obligations for source normalisation and companion completion.
   Initial-degree row extraction is credited to the preceding separate reading. -/
set_option autoImplicit false

namespace ProtocolBridge

variable {K : Type*} [CommRing K]

theorem negative_factor_normalisation (a q : K) (ha : a*a=a) :
    a*(a*q)=a*q := by
  linear_combination q*ha

theorem positive_factor_annihilation (a q : K) (ha : a*a=a) :
    (1-a)*(a*q)=0 := by
  linear_combination -q*ha

theorem pair_companion_section (a b : K) (ha : a*a=a) (hb : b*b=b) :
    a*(1-(a+(1-a)*b))=0 ∧ b*(1-(a+(1-a)*b))=0 := by
  constructor
  · linear_combination -(1-b)*ha
  · linear_combination -(1-a)*hb

theorem triple_companion_section (a b c : K)
    (ha : a*a=a) (hb : b*b=b) (hc : c*c=c) :
    a*(1-(a+(1-a)*b+(1-a)*(1-b)*c))=0 ∧
    b*(1-(a+(1-a)*b+(1-a)*(1-b)*c))=0 ∧
    c*(1-(a+(1-a)*b+(1-a)*(1-b)*c))=0 := by
  constructor
  · linear_combination -(1-b)*(1-c)*ha
  constructor
  · linear_combination -(1-a)*(1-c)*hb
  · linear_combination -(1-a)*(1-b)*hc

theorem selector_dot_identity (a b c : K) :
    1-(a+(1-a)*b+(1-a)*(1-b)*c)=(1-a)*(1-b)*(1-c) := by
  ring

theorem weighted_source_budget (u w D t Kbound : Nat)
    (hu : u+w≤D) (hbound : w+t*(D-w)≤Kbound) :
    w+t*u≤Kbound := by
  have hsub : u≤D-w := by omega
  have hm := Nat.mul_le_mul_left t hsub
  omega

theorem initial_degree_multiplier_empty (u w : Nat) (h : u+w≤w) : u=0 := by
  omega

#print axioms ProtocolBridge.negative_factor_normalisation
#print axioms ProtocolBridge.positive_factor_annihilation
#print axioms ProtocolBridge.pair_companion_section
#print axioms ProtocolBridge.triple_companion_section
#print axioms ProtocolBridge.selector_dot_identity
#print axioms ProtocolBridge.weighted_source_budget
#print axioms ProtocolBridge.initial_degree_multiplier_empty
#print axioms BulkDischarge.InitialDegree.completion_constant_identity
#print axioms BulkDischarge.InitialDegree.initial_degree_transport
#print axioms BulkDischarge.InitialDegree.initial_degree_no_new_refutation

end ProtocolBridge
