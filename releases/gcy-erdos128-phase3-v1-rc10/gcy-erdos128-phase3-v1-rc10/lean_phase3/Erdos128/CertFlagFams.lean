module

public import Erdos128.FastEvalCore

@[expose] public section

namespace Erdos128

/-!
# Flag Family Lookup Tables & Prefix Trees (`CertFlagFams`)
-/

def k4CodesTree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) (NatTree.node NatTree.empty (NatTree.leaf 1))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf
  1)))) (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) NatTree.empty))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1)
  NatTree.empty))))) NatTree.empty)

def k4P3Tree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) (NatTree.node NatTree.empty (NatTree.leaf 1))) NatTree.empty)

def k6CodesTree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1)
  (NatTree.leaf 1)) (NatTree.node NatTree.empty (NatTree.leaf 1))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1)))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf
  1))))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1)))))) (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.leaf
  1) (NatTree.leaf 1)) NatTree.empty)) NatTree.empty) NatTree.empty)) (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty)))
  (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty)) NatTree.empty)) (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) NatTree.empty)
  NatTree.empty))))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty))) (NatTree.node NatTree.empty
  (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty)))) (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty))) NatTree.empty))))) (NatTree.node
  (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty)))) NatTree.empty)) NatTree.empty) (NatTree.node
  NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty
  (NatTree.node (NatTree.leaf 1) NatTree.empty)))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty))))))))) (NatTree.node (NatTree.node NatTree.empty
  (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node NatTree.empty
  (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty) NatTree.empty))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty)
  NatTree.empty))))) NatTree.empty)) NatTree.empty)) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty)) NatTree.empty)))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty
  (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty) NatTree.empty)))) NatTree.empty))))))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1))) (NatTree.node NatTree.empty
  (NatTree.node NatTree.empty (NatTree.leaf 1)))) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty
  (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty))) NatTree.empty)))) NatTree.empty)) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1)))) NatTree.empty) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty (NatTree.leaf 1)) NatTree.empty)) NatTree.empty) NatTree.empty)) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node
  NatTree.empty (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.leaf 1)) NatTree.empty) NatTree.empty))))) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node
  (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty (NatTree.leaf 1)) NatTree.empty)) NatTree.empty) NatTree.empty)) NatTree.empty) NatTree.empty) NatTree.empty)) NatTree.empty))) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty
  (NatTree.leaf 1)))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1))))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty
  (NatTree.leaf 1)) NatTree.empty)) NatTree.empty) NatTree.empty)) (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty)))
  NatTree.empty) NatTree.empty))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty))) (NatTree.node
  NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty)))) (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1) NatTree.empty))) NatTree.empty)))))
  NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty))

def k6P3Tree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty) NatTree.empty))

def k6P4Tree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) (NatTree.node NatTree.empty (NatTree.leaf 1))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf
  1)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty) (NatTree.node (NatTree.leaf 1) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) NatTree.empty))) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty))

def k6P5Tree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) (NatTree.node NatTree.empty (NatTree.leaf 1))) (NatTree.node
  NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1)))) (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.leaf 1)) NatTree.empty) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1)))))
  (NatTree.node (NatTree.node NatTree.empty (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) NatTree.empty)) NatTree.empty)) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.node NatTree.empty
  (NatTree.node (NatTree.leaf 1) NatTree.empty)) NatTree.empty)))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.node (NatTree.leaf 1)
  NatTree.empty))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node
  NatTree.empty (NatTree.node (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1))) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1)
  (NatTree.leaf 1)) (NatTree.node NatTree.empty (NatTree.leaf 1))) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node NatTree.empty (NatTree.leaf 1)) NatTree.empty) NatTree.empty) NatTree.empty))
  NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 1)) (NatTree.node NatTree.empty (NatTree.leaf
  1))) (NatTree.node NatTree.empty (NatTree.node NatTree.empty (NatTree.leaf 1)))) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty))

def famTree_0_4_0 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2))
  (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  (NatTree.node (NatTree.leaf 5) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2)) (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))) (NatTree.node (NatTree.node (NatTree.leaf 2)
  NatTree.empty) (NatTree.node (NatTree.leaf 5) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 5) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 5)
  NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 4)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 5))) (NatTree.node
  (NatTree.node (NatTree.leaf 2) (NatTree.leaf 5)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 3) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 5)
  (NatTree.leaf 6)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  NatTree.empty)) NatTree.empty)))

theorem famTree_0_4_0_lt (idx : Nat) : famTree_0_4_0.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_0_4_0 (by decide) idx

theorem famTree_0_4_0_perm_inv : FamPermInv 0 4 0 (fun cy => famTree_0_4_0.getD 0 (cy >>> 0)) :=
  famPermInv_of_tree 0 4 0 6 famTree_0_4_0 (by rfl) (by decide)

def famTree_1_2_0 : NatTree :=
  (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1))

theorem famTree_1_2_0_lt (idx : Nat) : famTree_1_2_0.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_1_2_0 (by decide) idx

def famTree_1_4_0 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7))
  (NatTree.node (NatTree.leaf 7) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7))) (NatTree.node (NatTree.node (NatTree.leaf 8)
  NatTree.empty) (NatTree.node (NatTree.leaf 9) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 7) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9)
  NatTree.empty) (NatTree.node (NatTree.leaf 10) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 4) (NatTree.leaf 7))) (NatTree.node
  (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 7)) (NatTree.node (NatTree.leaf 5) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9)
  (NatTree.leaf 10)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty)
  NatTree.empty)) NatTree.empty)))

theorem famTree_1_4_0_lt (idx : Nat) : famTree_1_4_0.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_1_4_0 (by decide) idx

theorem famTree_1_4_0_perm_inv : FamPermInv 1 3 0 (fun cy => famTree_1_4_0.getD 0 (cy >>> 0)) :=
  famPermInv_of_tree 1 3 0 6 famTree_1_4_0 (by rfl) (by decide)

def famTree_2_3_0 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)))

theorem famTree_2_3_0_lt (idx : Nat) : famTree_2_3_0.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_2_3_0 (by decide) idx

def famTree_2_3_1 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty))

theorem famTree_2_3_1_lt (idx : Nat) : famTree_2_3_1.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_2_3_1 (by decide) idx

def famTree_2_4_0 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node
  (NatTree.leaf 11) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty)
  (NatTree.node (NatTree.leaf 13) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) (NatTree.node (NatTree.leaf 11) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty)
  (NatTree.node (NatTree.leaf 14) NatTree.empty)))))

theorem famTree_2_4_0_lt (idx : Nat) : famTree_2_4_0.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_2_4_0 (by decide) idx

theorem famTree_2_4_0_perm_inv : FamPermInv 2 2 0 (fun cy => famTree_2_4_0.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 2 0 5 famTree_2_4_0 (by rfl) (by decide)

def famTree_2_4_1 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8))) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) NatTree.empty))

theorem famTree_2_4_1_lt (idx : Nat) : famTree_2_4_1.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_2_4_1 (by decide) idx

theorem famTree_2_4_1_perm_inv : FamPermInv 2 2 1 (fun cy => famTree_2_4_1.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 2 1 5 famTree_2_4_1 (by rfl) (by decide)

def famTree_2_5_0 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2))) (NatTree.node (NatTree.node
  (NatTree.leaf 3) (NatTree.leaf 4)) (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14))) (NatTree.node
  (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2)) (NatTree.node (NatTree.leaf 2)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7)) (NatTree.node (NatTree.leaf 7) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 16)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 20) (NatTree.leaf 21)) (NatTree.node (NatTree.leaf 21) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7))) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) (NatTree.node (NatTree.leaf 9) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 23))
  (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25))) (NatTree.node (NatTree.node (NatTree.leaf 29) NatTree.empty) (NatTree.node (NatTree.leaf 30) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4)
  (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 7) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) (NatTree.node (NatTree.leaf 10) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26)
  (NatTree.leaf 27)) (NatTree.node (NatTree.leaf 28) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 31) NatTree.empty) (NatTree.node (NatTree.leaf 32) NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16))) (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 37) NatTree.empty) (NatTree.node (NatTree.leaf 38) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 40) NatTree.empty) (NatTree.node (NatTree.leaf 41) NatTree.empty))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14)) (NatTree.node (NatTree.leaf 16) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 28)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38) NatTree.empty) (NatTree.node (NatTree.leaf 39) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 42) NatTree.empty) (NatTree.node (NatTree.leaf 43)
  NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 20) (NatTree.leaf 21))) (NatTree.node (NatTree.node (NatTree.leaf 29) NatTree.empty)
  (NatTree.node (NatTree.leaf 31) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40) NatTree.empty) (NatTree.node (NatTree.leaf 42) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 44) NatTree.empty)
  (NatTree.node (NatTree.leaf 45) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 21) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 30)
  NatTree.empty) (NatTree.node (NatTree.leaf 32) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 41) NatTree.empty) (NatTree.node (NatTree.leaf 43) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 45)
  NatTree.empty) (NatTree.node (NatTree.leaf 46) NatTree.empty))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 4)
  (NatTree.leaf 7))) (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 24)) (NatTree.node (NatTree.leaf 23) (NatTree.leaf 25)))
  (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 30)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 7)) (NatTree.node (NatTree.leaf 5) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 27) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 31)
  (NatTree.leaf 32)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 11)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 33) (NatTree.leaf 34)) (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35))) (NatTree.node (NatTree.node (NatTree.leaf 36) NatTree.empty)
  NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 24)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 28))) (NatTree.node (NatTree.node
  (NatTree.leaf 33) (NatTree.leaf 34)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 47) NatTree.empty) (NatTree.node (NatTree.leaf 48) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 50) NatTree.empty)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 23) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 27) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35)) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 48) NatTree.empty) (NatTree.node (NatTree.leaf 49) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 51) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 30)) (NatTree.node (NatTree.leaf 31) (NatTree.leaf 32))) (NatTree.node (NatTree.node (NatTree.leaf 36) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 50) NatTree.empty) (NatTree.node (NatTree.leaf 51) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 52) NatTree.empty) NatTree.empty))) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 13) (NatTree.leaf 16))) (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 26)) (NatTree.node
  (NatTree.leaf 23) (NatTree.leaf 27)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 37) (NatTree.leaf 38)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 41)) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 14) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 25)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38) (NatTree.leaf 39)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 42) (NatTree.leaf 43)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 26)) (NatTree.node (NatTree.leaf 24) (NatTree.leaf 28))) (NatTree.node (NatTree.node (NatTree.leaf 33) NatTree.empty) (NatTree.node (NatTree.leaf 34) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 47) (NatTree.leaf 48)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 50) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 23) (NatTree.leaf 27)) (NatTree.node (NatTree.leaf 25) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 34) NatTree.empty) (NatTree.node (NatTree.leaf 35) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 48) (NatTree.leaf 49)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 51) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 37)
  (NatTree.leaf 38)) (NatTree.node (NatTree.leaf 38) (NatTree.leaf 39))) (NatTree.node (NatTree.node (NatTree.leaf 47) (NatTree.leaf 48)) (NatTree.node (NatTree.leaf 48) (NatTree.leaf 49)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 53) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 54) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40)
  (NatTree.leaf 41)) (NatTree.node (NatTree.leaf 42) (NatTree.leaf 43))) (NatTree.node (NatTree.node (NatTree.leaf 50) NatTree.empty) (NatTree.node (NatTree.leaf 51) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  54) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 55) NatTree.empty) NatTree.empty))) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 17) (NatTree.leaf 20)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 21))) (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 31)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40)
  (NatTree.leaf 42)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 44) (NatTree.leaf 45)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 21)) (NatTree.node (NatTree.leaf
  19) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 30) (NatTree.leaf 32)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 41) (NatTree.leaf 43)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf
  45) (NatTree.leaf 46)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 31)) (NatTree.node (NatTree.leaf 30) (NatTree.leaf 32))) (NatTree.node (NatTree.node
  (NatTree.leaf 36) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 52) NatTree.empty) NatTree.empty))) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 42)) (NatTree.node (NatTree.leaf 41) (NatTree.leaf 43))) (NatTree.node (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 54) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 55) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 44) (NatTree.leaf 45)) (NatTree.node (NatTree.leaf 45) (NatTree.leaf 46))) (NatTree.node (NatTree.node (NatTree.leaf 52) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 55) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 56) NatTree.empty) NatTree.empty))) NatTree.empty)))))

theorem famTree_2_5_0_lt (idx : Nat) : famTree_2_5_0.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_2_5_0 (by decide) idx

theorem famTree_2_5_0_perm_inv : FamPermInv 2 3 0 (fun cy => famTree_2_5_0.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 3 0 9 famTree_2_5_0 (by rfl) (by decide)

def famTree_2_5_1 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2))) (NatTree.node (NatTree.node
  (NatTree.leaf 3) (NatTree.leaf 4)) (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14))) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7)) (NatTree.node (NatTree.leaf 7)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 16) NatTree.empty)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 3) (NatTree.leaf 4)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7))) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) (NatTree.node (NatTree.leaf 9) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 7)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) (NatTree.node (NatTree.leaf 10) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) (NatTree.leaf 22)) (NatTree.node (NatTree.leaf 23)
  NatTree.empty)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16))) (NatTree.node (NatTree.node
  (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 21) (NatTree.leaf 22)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 27) NatTree.empty) (NatTree.node (NatTree.leaf 28) NatTree.empty)) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14)) (NatTree.node (NatTree.leaf 16) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20)) (NatTree.node (NatTree.leaf 23)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 28) NatTree.empty) (NatTree.node (NatTree.leaf 29) NatTree.empty)) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 4) (NatTree.leaf 7))) (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 17) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 20))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 7)) (NatTree.node (NatTree.leaf
  5) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 22) NatTree.empty))
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 25) (NatTree.leaf 26))) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 21) (NatTree.leaf 23))) (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 30) NatTree.empty) (NatTree.node (NatTree.leaf 31) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 20)) (NatTree.node (NatTree.leaf 22)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25) (NatTree.leaf 26)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 31) NatTree.empty) (NatTree.node (NatTree.leaf 32) NatTree.empty)) NatTree.empty)))
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 13) (NatTree.leaf 16))) (NatTree.node
  (NatTree.node (NatTree.leaf 17) (NatTree.leaf 21)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 22)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 27) (NatTree.leaf 28)) NatTree.empty) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 14) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 20)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 21))
  (NatTree.node (NatTree.leaf 19) (NatTree.leaf 23))) (NatTree.node (NatTree.node (NatTree.leaf 24) NatTree.empty) (NatTree.node (NatTree.leaf 25) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 30) (NatTree.leaf
  31)) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 22)) (NatTree.node (NatTree.leaf 20) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25) NatTree.empty)
  (NatTree.node (NatTree.leaf 26) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 31) (NatTree.leaf 32)) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 27) (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29))) (NatTree.node (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31)) (NatTree.node (NatTree.leaf 31) (NatTree.leaf 32)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 33) NatTree.empty) NatTree.empty) NatTree.empty)) NatTree.empty) NatTree.empty)) NatTree.empty))

theorem famTree_2_5_1_lt (idx : Nat) : famTree_2_5_1.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_2_5_1 (by decide) idx

theorem famTree_2_5_1_perm_inv : FamPermInv 2 3 1 (fun cy => famTree_2_5_1.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 3 1 9 famTree_2_5_1 (by rfl) (by decide)

def famTree_4_6_0 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node
  (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18))) (NatTree.node
  (NatTree.node (NatTree.leaf 22) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51)) (NatTree.node (NatTree.leaf 52)
  (NatTree.leaf 53))) (NatTree.node (NatTree.node (NatTree.leaf 57) (NatTree.leaf 58)) (NatTree.node (NatTree.leaf 59) (NatTree.leaf 60)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 75) (NatTree.leaf 76)) (NatTree.node
  (NatTree.leaf 77) (NatTree.leaf 78))) (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 83)) (NatTree.node (NatTree.leaf 84) (NatTree.leaf 85)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 19) (NatTree.leaf 20)) (NatTree.node (NatTree.leaf 21) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)) (NatTree.node (NatTree.leaf 28) NatTree.empty)))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 54) (NatTree.leaf 55)) (NatTree.node (NatTree.leaf 56) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 61) (NatTree.leaf 62)) (NatTree.node (NatTree.leaf 63) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 79) (NatTree.leaf 80)) (NatTree.node (NatTree.leaf 81) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 86) (NatTree.leaf 87)) (NatTree.node (NatTree.leaf 88)
  NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 12)
  NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 30)) (NatTree.node (NatTree.leaf 31) (NatTree.leaf 32))) (NatTree.node (NatTree.node (NatTree.leaf
  36) NatTree.empty) (NatTree.node (NatTree.leaf 37) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 67))) (NatTree.node
  (NatTree.node (NatTree.leaf 71) NatTree.empty) (NatTree.node (NatTree.leaf 72) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 89) (NatTree.leaf 90)) (NatTree.node (NatTree.leaf 91) (NatTree.leaf 92)))
  (NatTree.node (NatTree.node (NatTree.leaf 96) NatTree.empty) (NatTree.node (NatTree.leaf 97) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) (NatTree.node
  (NatTree.leaf 11) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 33) (NatTree.leaf 34)) (NatTree.node
  (NatTree.leaf 35) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 38) NatTree.empty) (NatTree.node (NatTree.leaf 39) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 69))
  (NatTree.node (NatTree.leaf 70) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 73) NatTree.empty) (NatTree.node (NatTree.leaf 74) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 93) (NatTree.leaf 94))
  (NatTree.node (NatTree.leaf 95) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 98) NatTree.empty) (NatTree.node (NatTree.leaf 99) NatTree.empty))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20))) (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 30)) (NatTree.node (NatTree.leaf 33) (NatTree.leaf 34))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40) NatTree.empty) (NatTree.node (NatTree.leaf 41) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 43) NatTree.empty) (NatTree.node (NatTree.leaf 44) NatTree.empty))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 100) (NatTree.leaf 101)) (NatTree.node (NatTree.leaf 102) (NatTree.leaf 103))) (NatTree.node (NatTree.node (NatTree.leaf 107) (NatTree.leaf 108)) (NatTree.node
  (NatTree.leaf 109) (NatTree.leaf 110)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 125) NatTree.empty) (NatTree.node (NatTree.leaf 126) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 129) NatTree.empty)
  (NatTree.node (NatTree.leaf 130) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 21) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 31) (NatTree.leaf 32)) (NatTree.node (NatTree.leaf 35) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 41) NatTree.empty) (NatTree.node (NatTree.leaf 42) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 45) NatTree.empty) (NatTree.node (NatTree.leaf 46) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 104) (NatTree.leaf 105)) (NatTree.node (NatTree.leaf 106) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 111) (NatTree.leaf 112)) (NatTree.node (NatTree.leaf 113) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 127) NatTree.empty) (NatTree.node (NatTree.leaf 128)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 131) NatTree.empty) (NatTree.node (NatTree.leaf 132) NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22)
  (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27))) (NatTree.node (NatTree.node (NatTree.leaf 36) NatTree.empty) (NatTree.node (NatTree.leaf 38) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  43) NatTree.empty) (NatTree.node (NatTree.leaf 45) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 47) NatTree.empty) (NatTree.node (NatTree.leaf 48) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 114) (NatTree.leaf 115)) (NatTree.node (NatTree.leaf 116) (NatTree.leaf 117))) (NatTree.node (NatTree.node (NatTree.leaf 121) NatTree.empty) (NatTree.node (NatTree.leaf 122) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 133) NatTree.empty) (NatTree.node (NatTree.leaf 134) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 137) NatTree.empty) (NatTree.node (NatTree.leaf 138) NatTree.empty))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 28) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 37) NatTree.empty) (NatTree.node (NatTree.leaf 39) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 44) NatTree.empty) (NatTree.node (NatTree.leaf 46) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 48) NatTree.empty) (NatTree.node (NatTree.leaf 49) NatTree.empty))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 118) (NatTree.leaf 119)) (NatTree.node (NatTree.leaf 120) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 123) NatTree.empty) (NatTree.node (NatTree.leaf 124)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 135) NatTree.empty) (NatTree.node (NatTree.leaf 136) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 139) NatTree.empty) (NatTree.node (NatTree.leaf 140)
  NatTree.empty)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51)) (NatTree.node (NatTree.leaf 54) (NatTree.leaf 55))) (NatTree.node
  (NatTree.node (NatTree.leaf 64) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 69)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 100) (NatTree.leaf 101)) (NatTree.node (NatTree.leaf 104) (NatTree.leaf 105)))
  (NatTree.node (NatTree.node (NatTree.leaf 114) (NatTree.leaf 115)) (NatTree.node (NatTree.leaf 118) (NatTree.leaf 119))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 141) NatTree.empty) (NatTree.node
  (NatTree.leaf 142) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 144) NatTree.empty) (NatTree.node (NatTree.leaf 145) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 151) NatTree.empty) (NatTree.node
  (NatTree.leaf 152) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 155) NatTree.empty) (NatTree.node (NatTree.leaf 156) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 52)
  (NatTree.leaf 53)) (NatTree.node (NatTree.leaf 56) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 70) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  102) (NatTree.leaf 103)) (NatTree.node (NatTree.leaf 106) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 116) (NatTree.leaf 117)) (NatTree.node (NatTree.leaf 120) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 142) NatTree.empty) (NatTree.node (NatTree.leaf 143) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 146) NatTree.empty) (NatTree.node (NatTree.leaf 147) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 153) NatTree.empty) (NatTree.node (NatTree.leaf 154) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 157) NatTree.empty) (NatTree.node (NatTree.leaf 158) NatTree.empty)))))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 57) (NatTree.leaf 58)) (NatTree.node (NatTree.leaf 61) (NatTree.leaf 62))) (NatTree.node (NatTree.node (NatTree.leaf 71) NatTree.empty) (NatTree.node
  (NatTree.leaf 73) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 107) (NatTree.leaf 108)) (NatTree.node (NatTree.leaf 111) (NatTree.leaf 112))) (NatTree.node (NatTree.node (NatTree.leaf 121) NatTree.empty)
  (NatTree.node (NatTree.leaf 123) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 144) NatTree.empty) (NatTree.node (NatTree.leaf 146) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 148)
  NatTree.empty) (NatTree.node (NatTree.leaf 149) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 159) NatTree.empty) (NatTree.node (NatTree.leaf 160) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 163)
  NatTree.empty) (NatTree.node (NatTree.leaf 164) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 59) (NatTree.leaf 60)) (NatTree.node (NatTree.leaf 63) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 72) NatTree.empty) (NatTree.node (NatTree.leaf 74) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 109) (NatTree.leaf 110)) (NatTree.node (NatTree.leaf 113) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 122) NatTree.empty) (NatTree.node (NatTree.leaf 124) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 145) NatTree.empty) (NatTree.node (NatTree.leaf 147)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 149) NatTree.empty) (NatTree.node (NatTree.leaf 150) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 161) NatTree.empty) (NatTree.node (NatTree.leaf 162)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 165) NatTree.empty) (NatTree.node (NatTree.leaf 166) NatTree.empty))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 75) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 79) (NatTree.leaf 80))) (NatTree.node (NatTree.node (NatTree.leaf 89) (NatTree.leaf 90)) (NatTree.node (NatTree.leaf 93) (NatTree.leaf 94)))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 125) NatTree.empty) (NatTree.node (NatTree.leaf 127) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 133) NatTree.empty) (NatTree.node (NatTree.leaf 135) NatTree.empty)))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 151) NatTree.empty) (NatTree.node (NatTree.leaf 153) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 159) NatTree.empty) (NatTree.node (NatTree.leaf 161) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 167) NatTree.empty) (NatTree.node (NatTree.leaf 168) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 170) NatTree.empty) (NatTree.node (NatTree.leaf 171) NatTree.empty))))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 77) (NatTree.leaf 78)) (NatTree.node (NatTree.leaf 81) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 91) (NatTree.leaf 92)) (NatTree.node (NatTree.leaf 95)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 126) NatTree.empty) (NatTree.node (NatTree.leaf 128) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 134) NatTree.empty) (NatTree.node (NatTree.leaf 136)
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 152) NatTree.empty) (NatTree.node (NatTree.leaf 154) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 160) NatTree.empty) (NatTree.node
  (NatTree.leaf 162) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 168) NatTree.empty) (NatTree.node (NatTree.leaf 169) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 172) NatTree.empty) (NatTree.node
  (NatTree.leaf 173) NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 83)) (NatTree.node (NatTree.leaf 86) (NatTree.leaf 87))) (NatTree.node
  (NatTree.node (NatTree.leaf 96) NatTree.empty) (NatTree.node (NatTree.leaf 98) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 129) NatTree.empty) (NatTree.node (NatTree.leaf 131) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 137) NatTree.empty) (NatTree.node (NatTree.leaf 139) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 155) NatTree.empty) (NatTree.node (NatTree.leaf 157) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 163) NatTree.empty) (NatTree.node (NatTree.leaf 165) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 170) NatTree.empty) (NatTree.node (NatTree.leaf 172) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 174) NatTree.empty) (NatTree.node (NatTree.leaf 175) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 84) (NatTree.leaf 85)) (NatTree.node
  (NatTree.leaf 88) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 97) NatTree.empty) (NatTree.node (NatTree.leaf 99) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 130) NatTree.empty) (NatTree.node
  (NatTree.leaf 132) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 138) NatTree.empty) (NatTree.node (NatTree.leaf 140) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 156) NatTree.empty)
  (NatTree.node (NatTree.leaf 158) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 164) NatTree.empty) (NatTree.node (NatTree.leaf 166) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 171) NatTree.empty)
  (NatTree.node (NatTree.leaf 173) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 175) NatTree.empty) (NatTree.node (NatTree.leaf 176) NatTree.empty)))))))))

theorem famTree_4_6_0_lt (idx : Nat) : famTree_4_6_0.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_4_6_0 (by decide) idx

theorem famTree_4_6_0_perm_inv : FamPermInv 4 2 0 (fun cy => famTree_4_6_0.getD 0 (cy >>> 6)) :=
  famPermInv_of_tree 4 2 0 9 famTree_4_6_0 (by rfl) (by decide)

def famTree_4_6_12 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node
  (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18))) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 33)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 46) (NatTree.leaf 47)) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20)) (NatTree.node (NatTree.leaf 21) NatTree.empty))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 38) (NatTree.leaf 39)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 48) (NatTree.leaf 49)) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 9)
  (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf
  24) (NatTree.leaf 25))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 41)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 44) NatTree.empty) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51)) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) (NatTree.node (NatTree.leaf 11)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)) (NatTree.node (NatTree.leaf 28)
  NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 42) (NatTree.leaf 43)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 45) NatTree.empty) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 52) (NatTree.leaf 53)) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16))
  (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20))) (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29)
  NatTree.empty) (NatTree.node (NatTree.leaf 30) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 54) (NatTree.leaf 55)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 58)
  (NatTree.leaf 59)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 62) NatTree.empty) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17)
  (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 21) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 28) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  30) NatTree.empty) (NatTree.node (NatTree.leaf 31) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 56) (NatTree.leaf 57)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 60)
  (NatTree.leaf 61)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 63) NatTree.empty) NatTree.empty) NatTree.empty)))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 33)) (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35))) (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 41)) (NatTree.node (NatTree.leaf 42)
  (NatTree.leaf 43)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 54) (NatTree.leaf 55)) (NatTree.node (NatTree.leaf 56) (NatTree.leaf 57))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  64) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 65) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37)) (NatTree.node (NatTree.leaf 38) (NatTree.leaf 39))) (NatTree.node (NatTree.node (NatTree.leaf 44) NatTree.empty)
  (NatTree.node (NatTree.leaf 45) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 58) (NatTree.leaf 59)) (NatTree.node (NatTree.leaf 60) (NatTree.leaf 61))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 65) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 66) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 68) NatTree.empty) NatTree.empty)
  NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 46) (NatTree.leaf 47)) (NatTree.node (NatTree.leaf 48) (NatTree.leaf 49))) (NatTree.node
  (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51)) (NatTree.node (NatTree.leaf 52) (NatTree.leaf 53)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 62) NatTree.empty) (NatTree.node (NatTree.leaf 63) NatTree.empty))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 68) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 69) NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty) NatTree.empty)))

theorem famTree_4_6_12_lt (idx : Nat) : famTree_4_6_12.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_4_6_12 (by decide) idx

theorem famTree_4_6_12_perm_inv : FamPermInv 4 2 12 (fun cy => famTree_4_6_12.getD 0 (cy >>> 6)) :=
  famPermInv_of_tree 4 2 12 9 famTree_4_6_12 (by rfl) (by decide)

def famTree_4_6_30 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node
  (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 33)) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35)) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node
  (NatTree.leaf 9) (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20))
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37))
  NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) (NatTree.node (NatTree.leaf 11) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 13)
  NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) (NatTree.leaf 22)) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 30) (NatTree.leaf 31)) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38) (NatTree.leaf 39)) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18))) (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20)) (NatTree.node (NatTree.leaf 21)
  (NatTree.leaf 22)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 41)) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 42) NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27))) (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 41)) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 43) NatTree.empty) NatTree.empty) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 44) NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 32) (NatTree.leaf 33)) (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35))) (NatTree.node (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37)) (NatTree.node (NatTree.leaf 38) (NatTree.leaf 39)))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 42) NatTree.empty) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 44) NatTree.empty) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 45) NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty) NatTree.empty)))

theorem famTree_4_6_30_lt (idx : Nat) : famTree_4_6_30.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_4_6_30 (by decide) idx

theorem famTree_4_6_30_perm_inv : FamPermInv 4 2 30 (fun cy => famTree_4_6_30.getD 0 (cy >>> 6)) :=
  famPermInv_of_tree 4 2 30 9 famTree_4_6_30 (by rfl) (by decide)

def famTree_4_6_32 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node
  (NatTree.leaf 5) (NatTree.leaf 6)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13))) (NatTree.node (NatTree.node (NatTree.leaf 17)
  (NatTree.leaf 18)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 33)) (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35))) (NatTree.node (NatTree.node (NatTree.leaf 39)
  (NatTree.leaf 40)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 48) (NatTree.leaf 49)) (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51))) (NatTree.node (NatTree.node (NatTree.leaf 55) (NatTree.leaf 56))
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20)) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37)) (NatTree.node (NatTree.leaf 38) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 41) (NatTree.leaf 42)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 52) (NatTree.leaf 53)) (NatTree.node (NatTree.leaf 54) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 57) (NatTree.leaf 58)) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8))) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 21) (NatTree.leaf 22)) (NatTree.node (NatTree.leaf 23) (NatTree.leaf 24))) (NatTree.node (NatTree.node (NatTree.leaf 25) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  43) (NatTree.leaf 44)) (NatTree.node (NatTree.leaf 45) (NatTree.leaf 46))) (NatTree.node (NatTree.node (NatTree.leaf 47) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 59) (NatTree.leaf 60))
  (NatTree.node (NatTree.leaf 61) (NatTree.leaf 62))) (NatTree.node (NatTree.node (NatTree.leaf 63) NatTree.empty) NatTree.empty)))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15))) (NatTree.node (NatTree.node (NatTree.leaf 21) (NatTree.leaf 22)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 26) NatTree.empty) (NatTree.node (NatTree.leaf 27) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 29) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64)
  (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 67))) (NatTree.node (NatTree.node (NatTree.leaf 71) (NatTree.leaf 72)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 80) NatTree.empty)
  (NatTree.node (NatTree.leaf 81) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 84) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13))
  (NatTree.node (NatTree.leaf 16) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 23) (NatTree.leaf 24)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 27) NatTree.empty) (NatTree.node (NatTree.leaf 28)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 30) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 70) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 73) (NatTree.leaf 74)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) NatTree.empty) (NatTree.node (NatTree.leaf 83) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 85) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20))) (NatTree.node
  (NatTree.node (NatTree.leaf 25) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29) NatTree.empty) (NatTree.node (NatTree.leaf 30) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 31)
  NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 75) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 77) (NatTree.leaf 78))) (NatTree.node (NatTree.node (NatTree.leaf 79) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 86) NatTree.empty) (NatTree.node (NatTree.leaf 87) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 88) NatTree.empty) NatTree.empty)))) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 33)) (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37))) (NatTree.node (NatTree.node
  (NatTree.leaf 43) (NatTree.leaf 44)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 69))) (NatTree.node (NatTree.node (NatTree.leaf 75)
  (NatTree.leaf 76)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 89) NatTree.empty) (NatTree.node (NatTree.leaf 90) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 92) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 95) NatTree.empty) (NatTree.node (NatTree.leaf 96) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 99) NatTree.empty) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35)) (NatTree.node (NatTree.leaf 38) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 45) (NatTree.leaf 46)) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 70) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 77) (NatTree.leaf 78)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 90) NatTree.empty) (NatTree.node (NatTree.leaf 91) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 93) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 97)
  NatTree.empty) (NatTree.node (NatTree.leaf 98) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 100) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 39) (NatTree.leaf 40)) (NatTree.node (NatTree.leaf 41) (NatTree.leaf 42))) (NatTree.node (NatTree.node (NatTree.leaf 47) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 71)
  (NatTree.leaf 72)) (NatTree.node (NatTree.leaf 73) (NatTree.leaf 74))) (NatTree.node (NatTree.node (NatTree.leaf 79) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 92) NatTree.empty)
  (NatTree.node (NatTree.leaf 93) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 94) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 101) NatTree.empty) (NatTree.node (NatTree.leaf 102)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 103) NatTree.empty) NatTree.empty)))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 48)
  (NatTree.leaf 49)) (NatTree.node (NatTree.leaf 52) (NatTree.leaf 53))) (NatTree.node (NatTree.node (NatTree.leaf 59) (NatTree.leaf 60)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 80) NatTree.empty)
  (NatTree.node (NatTree.leaf 82) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 86) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 95) NatTree.empty) (NatTree.node
  (NatTree.leaf 97) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 101) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 104) NatTree.empty) (NatTree.node (NatTree.leaf 105) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 107) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51)) (NatTree.node (NatTree.leaf 54) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 61) (NatTree.leaf 62)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 81) NatTree.empty) (NatTree.node (NatTree.leaf 83) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 87) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) NatTree.empty) (NatTree.node (NatTree.leaf 98) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 102)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 105) NatTree.empty) (NatTree.node (NatTree.leaf 106) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 108) NatTree.empty) NatTree.empty)))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 55) (NatTree.leaf 56)) (NatTree.node (NatTree.leaf 57) (NatTree.leaf 58))) (NatTree.node (NatTree.node (NatTree.leaf 63) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 84) NatTree.empty) (NatTree.node (NatTree.leaf 85) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 88) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 99) NatTree.empty) (NatTree.node (NatTree.leaf 100) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 103) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 107) NatTree.empty) (NatTree.node (NatTree.leaf 108) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 109) NatTree.empty) NatTree.empty)))) NatTree.empty))))

theorem famTree_4_6_32_lt (idx : Nat) : famTree_4_6_32.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_4_6_32 (by decide) idx

theorem famTree_4_6_32_perm_inv : FamPermInv 4 2 32 (fun cy => famTree_4_6_32.getD 0 (cy >>> 6)) :=
  famPermInv_of_tree 4 2 32 9 famTree_4_6_32 (by rfl) (by decide)

def famTree_4_6_44 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node
  (NatTree.leaf 5) (NatTree.leaf 6)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13))) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 35) (NatTree.leaf
  36)) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7)
  (NatTree.leaf 8)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 26) (NatTree.leaf 27)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 37) (NatTree.leaf 38)) NatTree.empty)
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8))) (NatTree.node (NatTree.node (NatTree.leaf 9)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 32) (NatTree.leaf 33)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 34) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 39) (NatTree.leaf 40)) NatTree.empty)
  NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15))) (NatTree.node
  (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) (NatTree.node (NatTree.leaf 22) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 41) (NatTree.leaf 42)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 45) (NatTree.leaf 46)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 49) NatTree.empty)
  NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 16) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 19)
  (NatTree.leaf 20)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) NatTree.empty) (NatTree.node (NatTree.leaf 23) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 43) (NatTree.leaf 44)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 47) (NatTree.leaf 48)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 50) NatTree.empty) NatTree.empty)
  NatTree.empty)))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)))
  (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 33)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 41) (NatTree.leaf 42)) (NatTree.node (NatTree.leaf 43) (NatTree.leaf 44))) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 51) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 52) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  54) NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31)))
  (NatTree.node (NatTree.node (NatTree.leaf 34) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 45) (NatTree.leaf 46)) (NatTree.node (NatTree.leaf 47) (NatTree.leaf 48))) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 52) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 53) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 55)
  NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 35) (NatTree.leaf 36)) (NatTree.node (NatTree.leaf 37)
  (NatTree.leaf 38))) (NatTree.node (NatTree.node (NatTree.leaf 39) (NatTree.leaf 40)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 49) NatTree.empty) (NatTree.node (NatTree.leaf 50) NatTree.empty))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 54) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 55) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 56) NatTree.empty) NatTree.empty) NatTree.empty))) NatTree.empty) NatTree.empty)))

theorem famTree_4_6_44_lt (idx : Nat) : famTree_4_6_44.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_4_6_44 (by decide) idx

theorem famTree_4_6_44_perm_inv : FamPermInv 4 2 44 (fun cy => famTree_4_6_44.getD 0 (cy >>> 6)) :=
  famPermInv_of_tree 4 2 44 9 famTree_4_6_44 (by rfl) (by decide)

def famTree_4_6_48 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node
  (NatTree.leaf 5) (NatTree.leaf 6)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27))) (NatTree.node (NatTree.node (NatTree.leaf 31) (NatTree.leaf 32)) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 41)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 44) (NatTree.leaf 45)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12)
  (NatTree.leaf 13)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) (NatTree.node (NatTree.leaf
  30) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 33) (NatTree.leaf 34)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 42) (NatTree.leaf 43)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf
  46) (NatTree.leaf 47)) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8))) (NatTree.node (NatTree.node
  (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 20) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 35) (NatTree.leaf 36)) (NatTree.node (NatTree.leaf 37) (NatTree.leaf 38))) (NatTree.node (NatTree.node (NatTree.leaf 39) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 48) (NatTree.leaf 49)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 50) NatTree.empty) NatTree.empty)))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13))) (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 21) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 22) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 51) (NatTree.leaf 52))
  (NatTree.node (NatTree.leaf 53) (NatTree.leaf 54))) (NatTree.node (NatTree.node (NatTree.leaf 55) (NatTree.leaf 56)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 62) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 63) NatTree.empty) NatTree.empty)))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16)
  (NatTree.leaf 17))) (NatTree.node (NatTree.node (NatTree.leaf 20) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 23)
  NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 57) (NatTree.leaf 58)) (NatTree.node (NatTree.leaf 59) (NatTree.leaf 60))) (NatTree.node (NatTree.node (NatTree.leaf 61) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 65) NatTree.empty) NatTree.empty)))) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29))) (NatTree.node (NatTree.node (NatTree.leaf 35) (NatTree.leaf 36))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 51) (NatTree.leaf 52)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 57) (NatTree.leaf 58)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 66) NatTree.empty) (NatTree.node (NatTree.leaf 67) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 69) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 72)
  NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 74) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)) (NatTree.node
  (NatTree.leaf 30) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 37) (NatTree.leaf 38)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 53) (NatTree.leaf 54)) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.leaf 59) (NatTree.leaf 60)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) NatTree.empty) (NatTree.node (NatTree.leaf 68) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 70)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 73) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 75) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 31) (NatTree.leaf 32)) (NatTree.node (NatTree.leaf 33) (NatTree.leaf 34))) (NatTree.node (NatTree.node (NatTree.leaf 39) NatTree.empty) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 55) (NatTree.leaf 56)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 61) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 69)
  NatTree.empty) (NatTree.node (NatTree.leaf 70) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 71) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 76) NatTree.empty) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 77) NatTree.empty) NatTree.empty)))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 41))
  (NatTree.node (NatTree.leaf 42) (NatTree.leaf 43))) (NatTree.node (NatTree.node (NatTree.leaf 48) (NatTree.leaf 49)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 62) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 64) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 72) NatTree.empty) (NatTree.node (NatTree.leaf 73) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 76) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 78) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 79) NatTree.empty) NatTree.empty)))) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 44) (NatTree.leaf 45)) (NatTree.node (NatTree.leaf 46) (NatTree.leaf 47))) (NatTree.node (NatTree.node (NatTree.leaf 50) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 63) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 65) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 74) NatTree.empty) (NatTree.node (NatTree.leaf 75) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 77) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 79)
  NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 80) NatTree.empty) NatTree.empty)))) NatTree.empty))))

theorem famTree_4_6_48_lt (idx : Nat) : famTree_4_6_48.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_4_6_48 (by decide) idx

theorem famTree_4_6_48_perm_inv : FamPermInv 4 2 48 (fun cy => famTree_4_6_48.getD 0 (cy >>> 6)) :=
  famPermInv_of_tree 4 2 48 9 famTree_4_6_48 (by rfl) (by decide)

def famTree_4_6_56 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node
  (NatTree.leaf 5) (NatTree.leaf 6)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 35) (NatTree.leaf 36)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 39) (NatTree.leaf 40)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2) (NatTree.leaf
  3)) (NatTree.node (NatTree.leaf 4) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 30) (NatTree.leaf
  31)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 37) (NatTree.leaf 38)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 41) (NatTree.leaf 42)) NatTree.empty))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8))) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 20) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 32)
  (NatTree.leaf 33)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 34) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 43) (NatTree.leaf 44)) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.leaf 45) NatTree.empty) NatTree.empty)))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 12)
  (NatTree.leaf 13))) (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 22)
  NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 46) (NatTree.leaf 47)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 48) (NatTree.leaf 49)) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 53) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 54) NatTree.empty) NatTree.empty)))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17))) (NatTree.node (NatTree.node (NatTree.leaf 20) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 22) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51)) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 52) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 55) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 56) NatTree.empty)
  NatTree.empty)))) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)))
  (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 33)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 46) (NatTree.leaf 47)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 50) (NatTree.leaf
  51)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 57) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 58) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 60) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 61) NatTree.empty) NatTree.empty)))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31))) (NatTree.node (NatTree.node (NatTree.leaf 34) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  48) (NatTree.leaf 49)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 52) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 58) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 59) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 62) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 63) NatTree.empty) NatTree.empty))))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 35) (NatTree.leaf 36)) (NatTree.node (NatTree.leaf 37) (NatTree.leaf 38))) (NatTree.node (NatTree.node
  (NatTree.leaf 43) (NatTree.leaf 44)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 53) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 55) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 60) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 62) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64)
  NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 65) NatTree.empty) NatTree.empty)))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 39)
  (NatTree.leaf 40)) (NatTree.node (NatTree.leaf 41) (NatTree.leaf 42))) (NatTree.node (NatTree.node (NatTree.leaf 45) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 54) NatTree.empty) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 56) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 61) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 63)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 65) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 66) NatTree.empty) NatTree.empty)))) NatTree.empty))))

theorem famTree_4_6_56_lt (idx : Nat) : famTree_4_6_56.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_4_6_56 (by decide) idx

theorem famTree_4_6_56_perm_inv : FamPermInv 4 2 56 (fun cy => famTree_4_6_56.getD 0 (cy >>> 6)) :=
  famPermInv_of_tree 4 2 56 9 famTree_4_6_56 (by rfl) (by decide)

def famTree_6_7_0 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11))) (NatTree.node (NatTree.node (NatTree.leaf 12)
  (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19))) (NatTree.node
  (NatTree.node (NatTree.leaf 20) (NatTree.leaf 21)) (NatTree.node (NatTree.leaf 22) (NatTree.leaf 23)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 27)))
  (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 29)) (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 33))
  (NatTree.node (NatTree.leaf 34) (NatTree.leaf 35))) (NatTree.node (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37)) (NatTree.node (NatTree.leaf 38) (NatTree.leaf 39)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 40)
  (NatTree.leaf 41)) (NatTree.node (NatTree.leaf 42) (NatTree.leaf 43))) (NatTree.node (NatTree.node (NatTree.leaf 44) (NatTree.leaf 45)) (NatTree.node (NatTree.leaf 46) (NatTree.leaf 47))))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 48) (NatTree.leaf 49)) (NatTree.node (NatTree.leaf 50) (NatTree.leaf 51))) (NatTree.node (NatTree.node (NatTree.leaf 52) (NatTree.leaf 53)) (NatTree.node (NatTree.leaf 54) (NatTree.leaf 55)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 56) (NatTree.leaf 57)) (NatTree.node (NatTree.leaf 58) (NatTree.leaf 59))) (NatTree.node (NatTree.node (NatTree.leaf 60) (NatTree.leaf 61)) (NatTree.node (NatTree.leaf 62) (NatTree.leaf 63)))))))

theorem famTree_6_7_0_lt (idx : Nat) : famTree_6_7_0.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_0 (by decide) idx

def famTree_6_7_1184 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17))
  NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) (NatTree.node (NatTree.leaf 19) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 20)
  NatTree.empty) (NatTree.node (NatTree.leaf 21) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) NatTree.empty) (NatTree.node (NatTree.leaf 23) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 24) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 25) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) NatTree.empty)
  NatTree.empty) NatTree.empty))))

theorem famTree_6_7_1184_lt (idx : Nat) : famTree_6_7_1184.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_1184 (by decide) idx

def famTree_6_7_3440 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10)
  NatTree.empty) (NatTree.node (NatTree.leaf 11) NatTree.empty)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty)
  NatTree.empty) NatTree.empty))))

theorem famTree_6_7_3440_lt (idx : Nat) : famTree_6_7_3440.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_3440 (by decide) idx

def famTree_6_7_3840 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 10) NatTree.empty) (NatTree.node (NatTree.leaf 11) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13)
  NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) (NatTree.node
  (NatTree.leaf 16) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.leaf 19) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 20) NatTree.empty) (NatTree.node (NatTree.leaf 21) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 22)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 24) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_3840_lt (idx : Nat) : famTree_6_7_3840.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_3840 (by decide) idx

def famTree_6_7_4608 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) (NatTree.node (NatTree.leaf 7) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) (NatTree.leaf 12))) (NatTree.node (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 15) NatTree.empty) (NatTree.node (NatTree.leaf 16) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 20) (NatTree.leaf 21))) (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 23)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 24) NatTree.empty) (NatTree.node (NatTree.leaf 25) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 26) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 27)
  (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 29) (NatTree.leaf 30))) (NatTree.node (NatTree.node (NatTree.leaf 31) (NatTree.leaf 32)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 33) NatTree.empty)
  (NatTree.node (NatTree.leaf 34) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 35) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_4608_lt (idx : Nat) : famTree_6_7_4608.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_4608 (by decide) idx

def famTree_6_7_6816 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) (NatTree.node (NatTree.leaf 7) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8)
  NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11) (NatTree.leaf 12)) (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14))) (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) (NatTree.node (NatTree.leaf 18) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 20) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) NatTree.empty) NatTree.empty))))

theorem famTree_6_7_6816_lt (idx : Nat) : famTree_6_7_6816.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_6816 (by decide) idx

def famTree_6_7_7672 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9)
  NatTree.empty) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  11) NatTree.empty) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13)
  NatTree.empty) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) NatTree.empty) NatTree.empty))))

theorem famTree_6_7_7672_lt (idx : Nat) : famTree_6_7_7672.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_7672 (by decide) idx

def famTree_6_7_7840 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) (NatTree.leaf 5))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) (NatTree.node (NatTree.leaf 7) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8)
  NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty) (NatTree.node (NatTree.leaf 12) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) (NatTree.node (NatTree.leaf 15) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty) NatTree.empty))))

theorem famTree_6_7_7840_lt (idx : Nat) : famTree_6_7_7840.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_7840 (by decide) idx

def famTree_6_7_11008 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 8) NatTree.empty) (NatTree.node (NatTree.leaf 9) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11)
  NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14)) (NatTree.node
  (NatTree.leaf 15) (NatTree.leaf 16))) (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.leaf 20) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) (NatTree.node (NatTree.leaf 22) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 23)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 25) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_11008_lt (idx : Nat) : famTree_6_7_11008.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_11008 (by decide) idx

def famTree_6_7_13056 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)) (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16)
  (NatTree.leaf 17))) (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 20)
  NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) (NatTree.leaf 22)) (NatTree.node (NatTree.leaf 23) (NatTree.leaf 24))) (NatTree.node (NatTree.node (NatTree.leaf 25) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 27) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_13056_lt (idx : Nat) : famTree_6_7_13056.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_13056 (by decide) idx

def famTree_6_7_13057 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)) (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))) (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16)
  (NatTree.leaf 17))) (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 20)
  NatTree.empty) NatTree.empty))) NatTree.empty))

theorem famTree_6_7_13057_lt (idx : Nat) : famTree_6_7_13057.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_13057 (by decide) idx

def famTree_6_7_13184 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15))) (NatTree.node
  (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 22) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_13184_lt (idx : Nat) : famTree_6_7_13184.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_13184 (by decide) idx

def famTree_6_7_13185 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15))) (NatTree.node
  (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty)))
  NatTree.empty))

theorem famTree_6_7_13185_lt (idx : Nat) : famTree_6_7_13185.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_13185 (by decide) idx

def famTree_6_7_13248 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 14)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 20) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_13248_lt (idx : Nat) : famTree_6_7_13248.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_13248 (by decide) idx

def famTree_6_7_14164 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)) (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty) NatTree.empty) NatTree.empty)))

theorem famTree_6_7_14164_lt (idx : Nat) : famTree_6_7_14164.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_14164 (by decide) idx

def famTree_6_7_14208 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 14) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  19) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 20) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_14208_lt (idx : Nat) : famTree_6_7_14208.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_14208 (by decide) idx

def famTree_6_7_14209 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 14) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty)))
  NatTree.empty))

theorem famTree_6_7_14209_lt (idx : Nat) : famTree_6_7_14209.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_14209 (by decide) idx

def famTree_6_7_14912 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) (NatTree.node (NatTree.leaf 9) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 11) NatTree.empty) (NatTree.node (NatTree.leaf 12) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 20)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 22) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_14912_lt (idx : Nat) : famTree_6_7_14912.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_14912 (by decide) idx

def famTree_6_7_15232 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11) (NatTree.leaf 12)) (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14))) (NatTree.node
  (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  20) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_15232_lt (idx : Nat) : famTree_6_7_15232.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_15232 (by decide) idx

def famTree_6_7_15233 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11) (NatTree.leaf 12)) (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14))) (NatTree.node
  (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty)))
  NatTree.empty))

theorem famTree_6_7_15233_lt (idx : Nat) : famTree_6_7_15233.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_15233 (by decide) idx

def famTree_6_7_15296 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11) (NatTree.leaf 12)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 13)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_15296_lt (idx : Nat) : famTree_6_7_15296.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_15296 (by decide) idx

def famTree_6_7_16320 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 4) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 6) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 7) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 10) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 12)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_16320_lt (idx : Nat) : famTree_6_7_16320.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_16320 (by decide) idx

def famTree_6_7_16384 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  (NatTree.node (NatTree.leaf 5) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6) (NatTree.leaf 7)) (NatTree.node (NatTree.leaf 8) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10))
  (NatTree.node (NatTree.leaf 11) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 14) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 15)
  (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 17) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 20) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  21) (NatTree.leaf 22)) (NatTree.node (NatTree.leaf 23) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 26) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 27) (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 29) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31)) (NatTree.node (NatTree.leaf 32)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 33) (NatTree.leaf 34)) (NatTree.node (NatTree.leaf 35) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37)) (NatTree.node
  (NatTree.leaf 38) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 39) (NatTree.leaf 40)) (NatTree.node (NatTree.leaf 41) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 42) (NatTree.leaf 43))
  (NatTree.node (NatTree.leaf 44) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 45) (NatTree.leaf 46)) (NatTree.node (NatTree.leaf 47) NatTree.empty))))))

theorem famTree_6_7_16384_lt (idx : Nat) : famTree_6_7_16384.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_16384 (by decide) idx

def famTree_6_7_20224 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 9) NatTree.empty) (NatTree.node (NatTree.leaf 10) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12)
  NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) (NatTree.node
  (NatTree.leaf 15) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.leaf 18) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty) (NatTree.node (NatTree.leaf 20) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 21)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_20224_lt (idx : Nat) : famTree_6_7_20224.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_20224 (by decide) idx

def famTree_6_7_20236 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 7) (NatTree.leaf 8)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 9) NatTree.empty) (NatTree.node (NatTree.leaf 10) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11) NatTree.empty) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 12) NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) NatTree.empty) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) (NatTree.node (NatTree.leaf 16) NatTree.empty)) NatTree.empty) NatTree.empty)))

theorem famTree_6_7_20236_lt (idx : Nat) : famTree_6_7_20236.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_20236 (by decide) idx

def famTree_6_7_20992 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 10) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11) (NatTree.leaf 12)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 13) NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17)) (NatTree.node (NatTree.leaf 18) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  21) NatTree.empty) (NatTree.node (NatTree.leaf 22) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 24) (NatTree.leaf 25))
  (NatTree.node (NatTree.leaf 26) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 27) (NatTree.leaf 28)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29) NatTree.empty) (NatTree.node (NatTree.leaf 30)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 31) NatTree.empty) NatTree.empty)))))

theorem famTree_6_7_20992_lt (idx : Nat) : famTree_6_7_20992.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_20992 (by decide) idx

def famTree_6_7_20993 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 10) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11) (NatTree.leaf 12)) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 13) NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17)) (NatTree.node (NatTree.leaf 18) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 19) (NatTree.leaf 20)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  21) NatTree.empty) (NatTree.node (NatTree.leaf 22) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) NatTree.empty))) NatTree.empty))

theorem famTree_6_7_20993_lt (idx : Nat) : famTree_6_7_20993.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_20993 (by decide) idx

def famTree_6_7_21004 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 10) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11) (NatTree.leaf 12)) NatTree.empty)) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) (NatTree.leaf 14)) (NatTree.node (NatTree.leaf 15) NatTree.empty)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16) NatTree.empty)
  (NatTree.node (NatTree.leaf 17) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 20) NatTree.empty)) NatTree.empty) NatTree.empty)))

theorem famTree_6_7_21004_lt (idx : Nat) : famTree_6_7_21004.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_21004 (by decide) idx

def famTree_6_7_21036 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 7)
  (NatTree.leaf 8)) (NatTree.node (NatTree.leaf 9) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 14) NatTree.empty)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) NatTree.empty) (NatTree.node (NatTree.leaf 16) NatTree.empty)) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 19) NatTree.empty)) NatTree.empty) NatTree.empty)))

theorem famTree_6_7_21036_lt (idx : Nat) : famTree_6_7_21036.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_21036 (by decide) idx

def famTree_6_7_24576 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty)
  (NatTree.node (NatTree.leaf 9) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 12) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 13)
  NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 17) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 18)
  NatTree.empty) (NatTree.node (NatTree.leaf 19) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 20) (NatTree.leaf 21)) (NatTree.node (NatTree.leaf 22) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 23) NatTree.empty) (NatTree.node (NatTree.leaf 24) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 25) (NatTree.leaf 26)) (NatTree.node (NatTree.leaf 27) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 28) NatTree.empty) (NatTree.node (NatTree.leaf 29) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31)) (NatTree.node (NatTree.leaf 32) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 33) NatTree.empty) (NatTree.node (NatTree.leaf 34) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 35) (NatTree.leaf 36)) (NatTree.node (NatTree.leaf 37) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 38) NatTree.empty) (NatTree.node (NatTree.leaf 39) NatTree.empty))))))

theorem famTree_6_7_24576_lt (idx : Nat) : famTree_6_7_24576.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_24576 (by decide) idx

def famTree_6_7_24580 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 7) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 8) NatTree.empty)
  (NatTree.node (NatTree.leaf 9) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 12) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 13)
  NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 15) (NatTree.leaf 16)) (NatTree.node (NatTree.leaf 17) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 18) NatTree.empty) (NatTree.node (NatTree.leaf 19) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 20) (NatTree.leaf 21)) (NatTree.node (NatTree.leaf 22) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) (NatTree.node (NatTree.leaf 24) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 25) (NatTree.leaf 26)) (NatTree.node (NatTree.leaf 27)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 28) NatTree.empty) (NatTree.node (NatTree.leaf 29) NatTree.empty))) NatTree.empty)))

theorem famTree_6_7_24580_lt (idx : Nat) : famTree_6_7_24580.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_24580 (by decide) idx

def famTree_6_7_28672 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty)
  (NatTree.node (NatTree.leaf 8) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 12)
  NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) (NatTree.node (NatTree.leaf 15) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 16)
  NatTree.empty) (NatTree.node (NatTree.leaf 17) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 20) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 21) NatTree.empty) (NatTree.node (NatTree.leaf 22) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) (NatTree.node (NatTree.leaf 24) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25) NatTree.empty) (NatTree.node (NatTree.leaf 26) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 27) (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 29) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 30) NatTree.empty) (NatTree.node (NatTree.leaf 31) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 32) NatTree.empty) (NatTree.node (NatTree.leaf 33) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 34) NatTree.empty) (NatTree.node (NatTree.leaf 35) NatTree.empty))))))

theorem famTree_6_7_28672_lt (idx : Nat) : famTree_6_7_28672.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_28672 (by decide) idx

def famTree_6_7_28673 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty)
  (NatTree.node (NatTree.leaf 8) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 12)
  NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) NatTree.empty) (NatTree.node (NatTree.leaf 15) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 16)
  NatTree.empty) (NatTree.node (NatTree.leaf 17) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 20) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 21) NatTree.empty) (NatTree.node (NatTree.leaf 22) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 23) NatTree.empty) (NatTree.node (NatTree.leaf 24) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25) NatTree.empty) (NatTree.node (NatTree.leaf 26) NatTree.empty)))) NatTree.empty))

theorem famTree_6_7_28673_lt (idx : Nat) : famTree_6_7_28673.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_28673 (by decide) idx

def famTree_6_7_28676 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty)
  (NatTree.node (NatTree.leaf 8) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 12)
  NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) (NatTree.node (NatTree.leaf 18) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19) NatTree.empty) (NatTree.node (NatTree.leaf 20) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) (NatTree.node (NatTree.leaf 22) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 23) (NatTree.leaf 24)) (NatTree.node (NatTree.leaf 25)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 26) NatTree.empty) (NatTree.node (NatTree.leaf 27) NatTree.empty))) NatTree.empty)))

theorem famTree_6_7_28676_lt (idx : Nat) : famTree_6_7_28676.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_28676 (by decide) idx

def famTree_6_7_28684 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty)
  (NatTree.node (NatTree.leaf 8) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 12)
  NatTree.empty) (NatTree.node (NatTree.leaf 13) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16) NatTree.empty))
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) (NatTree.node (NatTree.leaf 18) NatTree.empty)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19)
  (NatTree.leaf 20)) (NatTree.node (NatTree.leaf 21) NatTree.empty)) NatTree.empty) NatTree.empty)))

theorem famTree_6_7_28684_lt (idx : Nat) : famTree_6_7_28684.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_28684 (by decide) idx

def famTree_6_7_30720 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty)
  (NatTree.node (NatTree.leaf 8) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) (NatTree.node (NatTree.leaf 10) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11)
  NatTree.empty) (NatTree.node (NatTree.leaf 12) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 15)
  NatTree.empty) (NatTree.node (NatTree.leaf 16) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 19) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 20) NatTree.empty) (NatTree.node (NatTree.leaf 21) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) NatTree.empty) (NatTree.node (NatTree.leaf 23) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 24) NatTree.empty) (NatTree.node (NatTree.leaf 25) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) NatTree.empty) (NatTree.node (NatTree.leaf 27) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 28) NatTree.empty) (NatTree.node (NatTree.leaf 29) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 30) NatTree.empty) (NatTree.node (NatTree.leaf 31) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 32) NatTree.empty) (NatTree.node (NatTree.leaf 33) NatTree.empty))))))

theorem famTree_6_7_30720_lt (idx : Nat) : famTree_6_7_30720.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_30720 (by decide) idx

def famTree_6_7_30721 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty)
  (NatTree.node (NatTree.leaf 8) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) (NatTree.node (NatTree.leaf 10) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11)
  NatTree.empty) (NatTree.node (NatTree.leaf 12) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 15)
  NatTree.empty) (NatTree.node (NatTree.leaf 16) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 19) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 20) NatTree.empty) (NatTree.node (NatTree.leaf 21) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) NatTree.empty) (NatTree.node (NatTree.leaf 23) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 24) NatTree.empty) (NatTree.node (NatTree.leaf 25) NatTree.empty)))) NatTree.empty))

theorem famTree_6_7_30721_lt (idx : Nat) : famTree_6_7_30721.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_30721 (by decide) idx

def famTree_6_7_31744 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 2) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3) NatTree.empty)
  (NatTree.node (NatTree.leaf 4) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) NatTree.empty) (NatTree.node (NatTree.leaf 6) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7) NatTree.empty)
  (NatTree.node (NatTree.leaf 8) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) NatTree.empty) (NatTree.node (NatTree.leaf 10) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11)
  NatTree.empty) (NatTree.node (NatTree.leaf 12) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13) NatTree.empty) (NatTree.node (NatTree.leaf 14) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 15)
  NatTree.empty) (NatTree.node (NatTree.leaf 16) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17) NatTree.empty) (NatTree.node (NatTree.leaf 18) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 19) NatTree.empty) (NatTree.node (NatTree.leaf 20) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 21) NatTree.empty) (NatTree.node (NatTree.leaf 22) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 23) NatTree.empty) (NatTree.node (NatTree.leaf 24) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 25) NatTree.empty) (NatTree.node (NatTree.leaf 26) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 27) NatTree.empty) (NatTree.node (NatTree.leaf 28) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29) NatTree.empty) (NatTree.node (NatTree.leaf 30) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 31) NatTree.empty) (NatTree.node (NatTree.leaf 32) NatTree.empty))))))

theorem famTree_6_7_31744_lt (idx : Nat) : famTree_6_7_31744.getD 0 idx < 256 :=
  NatTree.allLt_sound 256 famTree_6_7_31744 (by decide) idx

def consLamBST_1_7 : NatBST Nat :=
  (NatBST.node 661171664710151297304160 764 (NatBST.node 117834433837694456880 1605 (NatBST.node 39204046154568324128 937 (NatBST.node 2467601066759728 284 (NatBST.node 2322310300718096 284 (NatBST.node 146037802016 89 (NatBST.node 8934416
  190 (NatBST.node 4608 350 (NatBST.node 0 218 NatBST.empty NatBST.empty) (NatBST.node 8651280 135 NatBST.empty NatBST.empty)) (NatBST.node 141742576128 266 (NatBST.node 75502080 381 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node
  292679062560 327 (NatBST.node 146372826128 262 (NatBST.node 146046473248 262 NatBST.empty NatBST.empty) (NatBST.node 150601487904 191 NatBST.empty NatBST.empty)) (NatBST.node 2322310300434960 342 (NatBST.node 1237026083328 575
  NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 2397081730028560 498 (NatBST.node 2392687912179248 147 (NatBST.node 2392683348234752 271 (NatBST.node 2322310367285760 567 NatBST.empty NatBST.empty) (NatBST.node 2392683348493360
  158 NatBST.empty NatBST.empty)) (NatBST.node 2392825408787488 249 (NatBST.node 2392825082696736 249 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 2463056396309552 294 (NatBST.node 2463056379250224 175 (NatBST.node
  2398172374635536 295 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2467454760523296 295 (NatBST.node 2463340459463728 567 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 38048732113262875680 1190 (NatBST.node
  7192193404769328 755 (NatBST.node 4789765061219360 795 (NatBST.node 4785366679684160 400 (NatBST.node 2537827733624880 264 NatBST.empty NatBST.empty) (NatBST.node 4785371243370048 565 NatBST.empty NatBST.empty)) (NatBST.node
  4934909463369280 502 (NatBST.node 4795107732100128 568 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 38048731966630286368 1083 (NatBST.node 38048731962326389248 891 (NatBST.node 20267435349250560 1062 NatBST.empty NatBST.empty)
  (NatBST.node 38048731966621615136 269 NatBST.empty NatBST.empty)) (NatBST.node 38048731971185301024 730 (NatBST.node 38048731966956639248 1084 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 39201728380096746528 944 (NatBST.node
  39201723981715211328 222 (NatBST.node 39201723840249467920 514 (NatBST.node 38048733057609896448 2196 NatBST.empty NatBST.empty) (NatBST.node 39201723977478181376 1029 NatBST.empty NatBST.empty)) (NatBST.node 39201723986278897216 489
  (NatBST.node 39201723981715214848 930 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 39201798748506445360 274 (NatBST.node 39201794354763289648 244 (NatBST.node 39201794213020698176 129 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39201868984375072832 146 (NatBST.node 39201798753127241264 245 NatBST.empty NatBST.empty) NatBST.empty))))) (NatBST.node 41507708016784315456 600 (NatBST.node 40357038032214558288 250 (NatBST.node 39276184000136746016 769
  (NatBST.node 39204120926257419840 383 (NatBST.node 39204051497565295648 548 (NatBST.node 39204046154894414880 941 NatBST.empty NatBST.empty) (NatBST.node 39204116669945091120 769 NatBST.empty NatBST.empty)) (NatBST.node
  39273856205439899168 548 (NatBST.node 39273786923054011408 491 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 40354715863933260832 547 (NatBST.node 40354715717635674624 985 (NatBST.node 39291656186019976208 440 NatBST.empty
  NatBST.empty) (NatBST.node 40354715717904651840 174 NatBST.empty NatBST.empty)) (NatBST.node 40354720404040586816 515 (NatBST.node 40354715997126530096 547 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 40426778796396385824 349
  (NatBST.node 40357187712437196368 415 (NatBST.node 40357112936778961968 319 (NatBST.node 40357108401235842640 514 NatBST.empty NatBST.empty) (NatBST.node 40357183172321220160 603 NatBST.empty NatBST.empty)) (NatBST.node
  40426777860647949872 604 (NatBST.node 40359369937529869360 604 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 40431572817426519616 415 (NatBST.node 40429175731753850416 515 (NatBST.node 40429100024633759280 320 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 41507707595290596416 439 (NatBST.node 41507707595265148992 468 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 78563044936699614240 601 (NatBST.node 78403447679945278528 1671 (NatBST.node
  41582017135423019088 300 (NatBST.node 41579769587684087856 439 (NatBST.node 41514688532104352832 1601 NatBST.empty NatBST.empty) (NatBST.node 41579769733990324288 300 NatBST.empty NatBST.empty)) (NatBST.node 42732761465264298560 394
  (NatBST.node 41582237042386933840 533 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 78403518052993356848 768 (NatBST.node 78403447684508964416 637 (NatBST.node 78403447679945282048 2165 NatBST.empty NatBST.empty) (NatBST.node
  78403452078326813728 858 NatBST.empty NatBST.empty)) (NatBST.node 78475510616989111328 639 (NatBST.node 78403522451357046336 767 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 80711832915274110560 1480 (NatBST.node
  79700564628453463616 2506 (NatBST.node 79628501554583049792 621 (NatBST.node 79556444102270391888 1247 NatBST.empty NatBST.empty) (NatBST.node 79630829202973660208 622 NatBST.empty NatBST.empty)) (NatBST.node 80709431577248814688 827
  (NatBST.node 80709431435246175840 668 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 80855953441457182288 741 (NatBST.node 80853556355784513088 831 (NatBST.node 80781493565095941696 621 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 83159539175319410784 888 (NatBST.node 81934485305245046880 1591 NatBST.empty NatBST.empty) NatBST.empty)))))) (NatBST.node 642282268448119235024416 5124 (NatBST.node 642281043394111730091040 2011 (NatBST.node
  623390424611501573408304 2111 (NatBST.node 623390424541128542392832 1362 (NatBST.node 623390424470755494593040 5067 (NatBST.node 157108355867450807360 1794 (NatBST.node 121280334215803049568 1742 NatBST.empty NatBST.empty) (NatBST.node
  332061660762121179648 1993 NatBST.empty NatBST.empty)) (NatBST.node 623390424470755561443840 5577 (NatBST.node 623390424470755494876176 2775 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 623390424541270602945568 3099 (NatBST.node
  623390424541133106337328 1727 (NatBST.node 623390424541128542651440 2087 NatBST.empty NatBST.empty) (NatBST.node 623390424541270276854816 3112 NatBST.empty NatBST.empty)) (NatBST.node 623390424546617568793616 3420 (NatBST.node
  623390424545526924186640 6199 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 623390426933816437528128 7748 (NatBST.node 623390424616046260917808 3874 (NatBST.node 623390424611785653621808 7741 (NatBST.node
  623390424611501590467632 3454 NatBST.empty NatBST.empty) (NatBST.node 623390424615899954681376 3440 NatBST.empty NatBST.empty)) (NatBST.node 623390426933811873842240 4545 (NatBST.node 623390424686272927782960 3076 NatBST.empty
  NatBST.empty) NatBST.empty)) (NatBST.node 623390427083354657527360 6454 (NatBST.node 623390426943552926258208 7791 (NatBST.node 623390426938210255377440 9884 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 623390442415880543408640
  12492 (NatBST.node 623390429340638598927408 9789 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 642281045786795070477360 974 (NatBST.node 642281045646058176648224 4785 (NatBST.node 642281043464626503681616 413 (NatBST.node
  642281043398647273755664 5019 (NatBST.node 642281043394249169327136 5020 NatBST.empty NatBST.empty) (NatBST.node 642281043398651510789136 4401 NatBST.empty NatBST.empty)) (NatBST.node 642281043539397858056272 424 (NatBST.node
  642281043468883084187168 2767 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 642281045716422080074240 8707 (NatBST.node 642281045716422022399040 1778 (NatBST.node 642281045647002523668992 8416 NatBST.empty NatBST.empty)
  (NatBST.node 642281045716422022402560 2497 NatBST.empty NatBST.empty)) (NatBST.node 642281045720820403934240 11485 (NatBST.node 642281045716426586084928 1837 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 642282196386131387635280
  756 (NatBST.node 642281117779363360936992 1835 (NatBST.node 642281115526618922882608 1835 (NatBST.node 642281045791193434166848 978 NatBST.empty NatBST.empty) (NatBST.node 642281117774020690056224 5668 NatBST.empty NatBST.empty))
  (NatBST.node 642282196386131118920192 1274 (NatBST.node 642282196386126815823424 491 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 642282198708304240448544 1795 (NatBST.node 642282198637935227851824 1833 (NatBST.node
  642282196390529165973056 377 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 642282198712844347512400 2165 (NatBST.node 642282198708441728422960 1818 NatBST.empty NatBST.empty) NatBST.empty))))) (NatBST.node 642320317179948408772160
  2336 (NatBST.node 642319092196447413605408 5655 (NatBST.node 642283349378008773841984 422 (NatBST.node 642282270770300954875456 2080 (NatBST.node 642282270695529583220272 1827 (NatBST.node 642282270695524962424368 2582 NatBST.empty
  NatBST.empty) (NatBST.node 642282270766044633896512 2149 NatBST.empty NatBST.empty)) (NatBST.node 642283349377867022862416 362 (NatBST.node 642282270771236703311408 757 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node
  642283423762174297249872 452 (NatBST.node 642283421439992251570240 838 (NatBST.node 642283351700461386208320 904 NatBST.empty NatBST.empty) (NatBST.node 642283421440001167071296 424 NatBST.empty NatBST.empty)) (NatBST.node
  642319092196447087514656 5696 (NatBST.node 642284574431737022011984 243 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 642320245188325011117648 2149 (NatBST.node 642319164263928206726176 8861 (NatBST.node 642319092266962464281648
  8836 (NatBST.node 642319092201790084486176 5166 NatBST.empty NatBST.empty) (NatBST.node 642319092271218776610368 4528 NatBST.empty NatBST.empty)) (NatBST.node 642320245117955989571168 676 (NatBST.node 642319179736109794989088 2527
  NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 642320245263096096495168 4143 (NatBST.node 642320245192864848942128 2324 (NatBST.node 642320245192727343945824 905 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  642320247520230049059888 4111 (NatBST.node 642320245267640507176528 1817 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 643500836813440526063168 8947 (NatBST.node 643462788006706796041232 3868 (NatBST.node
  642321470316966161946720 1611 (NatBST.node 642320319652741201532496 1824 (NatBST.node 642320317255655528863296 2154 NatBST.empty NatBST.empty) (NatBST.node 642321402838824623543360 4867 NatBST.empty NatBST.empty)) (NatBST.node
  643461724947175188993040 849 (NatBST.node 643461707078053948298256 2938 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 643462862466862648137264 2158 (NatBST.node 643462792661068424156208 4099 (NatBST.node 643462788006986295546928
  5214 NatBST.empty NatBST.empty) (NatBST.node 643462860069785565402656 756 NatBST.empty NatBST.empty)) (NatBST.node 643500836738669105648656 8946 (NatBST.node 643464013060576853104688 2508 NatBST.empty NatBST.empty) NatBST.empty)))
  (NatBST.node 661171662317742893044224 7800 (NatBST.node 643540270046995412685872 4865 (NatBST.node 643500996336067593901088 906 (NatBST.node 643500908801747883398176 4668 NatBST.empty NatBST.empty) (NatBST.node 643503286847486678799936
  3626 NatBST.empty NatBST.empty)) (NatBST.node 661171662317467966113360 584 (NatBST.node 643754494951751281546256 980 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 661171662322149797926464 755 (NatBST.node 661171662322016604657200
  1312 (NatBST.node 661171662317751434236976 751 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 661171664644180599116832 5201 (NatBST.node 661171662392239320488016 279 NatBST.empty NatBST.empty) NatBST.empty))))))) (NatBST.node
  700133563847036539247184 431 (NatBST.node 662390302674550363002416 2499 (NatBST.node 661210938356040483738672 1322 (NatBST.node 661172887371626054424656 507 (NatBST.node 661171666962097734685744 3177 (NatBST.node 661171664780662043858528
  958 (NatBST.node 661171664719085155391056 1581 (NatBST.node 661171664714682536563744 5128 NatBST.empty NatBST.empty) (NatBST.node 661171664780524336186960 1004 NatBST.empty NatBST.empty)) (NatBST.node 661171666896921059922992 2650
  (NatBST.node 661171664785059822196304 479 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 661171736772285441775168 482 (NatBST.node 661171667111631325238880 2156 (NatBST.node 661171667036859961971760 962 NatBST.empty NatBST.empty)
  (NatBST.node 661171734379752712050240 959 NatBST.empty NatBST.empty)) (NatBST.node 661171739099650641892928 480 (NatBST.node 661171736842649891247664 1323 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 661209783177535126246448
  2488 (NatBST.node 661209711049434570425936 524 (NatBST.node 661172889834394335058000 739 (NatBST.node 661172889689254505764960 253 NatBST.empty NatBST.empty) (NatBST.node 661172889838934451034208 505 NatBST.empty NatBST.empty))
  (NatBST.node 661209711119803591710288 481 (NatBST.node 661209711119803322995200 2620 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 661210864045848027731536 2144 (NatBST.node 661210864045710539757120 1312 (NatBST.node
  661210864041449664304176 2144 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 661210936103446647150160 1143 (NatBST.node 661210936103437511169056 4991 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 661248984910978368672816
  1086 (NatBST.node 661212089099713481021008 542 (NatBST.node 661212019289525765019232 2761 (NatBST.node 661212017033318720099376 4083 (NatBST.node 661211010488547341506128 2757 NatBST.empty NatBST.empty) (NatBST.node
  661212017033327310276208 674 NatBST.empty NatBST.empty)) (NatBST.node 661212089095310853281344 4147 (NatBST.node 661212019355500431824480 1072 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 661213242087192746023024 1007
  (NatBST.node 661212091417488278689360 572 (NatBST.node 661212091342726051403344 2727 NatBST.empty NatBST.empty) (NatBST.node 661212163480274672555600 1078 NatBST.empty NatBST.empty)) (NatBST.node 661247917056339055744048 1483 (NatBST.node
  661214467141067383511152 632 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 662352330865653920568896 1077 (NatBST.node 662352328327976779781664 3178 (NatBST.node 661250209964843813312096 1254 (NatBST.node 661250065914690669123168
  2514 NatBST.empty NatBST.empty) (NatBST.node 662352326000177796617760 5250 NatBST.empty NatBST.empty)) (NatBST.node 662352328468568247899696 960 (NatBST.node 662352328392861127808560 2629 NatBST.empty NatBST.empty) NatBST.empty))
  (NatBST.node 662353406930488820504144 507 (NatBST.node 662353406930063032079952 418 (NatBST.node 662352343800158368044576 841 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 662353478992206035163200 740 (NatBST.node
  662353413981368589751888 1013 NatBST.empty NatBST.empty) NatBST.empty))))) (NatBST.node 680102638287790525912688 1218 (NatBST.node 680062281241241122247744 2517 (NatBST.node 662392680716037140780608 1084 (NatBST.node
  662391530122039459059264 572 (NatBST.node 662390374803453474510384 482 (NatBST.node 662390302740520734840384 1585 NatBST.empty NatBST.empty) (NatBST.node 662391455666574315230800 2745 NatBST.empty NatBST.empty)) (NatBST.node
  662391615188909047682608 507 (NatBST.node 662391599857464947512896 2732 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 662470160499839798875728 952 (NatBST.node 662392755246419676501584 1255 (NatBST.node 662392682973179616695856
  1084 NatBST.empty NatBST.empty) (NatBST.node 662430886577810042525248 1013 NatBST.empty NatBST.empty)) (NatBST.node 680062281240970498675744 2494 (NatBST.node 680062281240824201089536 4639 NatBST.empty NatBST.empty) NatBST.empty)))
  (NatBST.node 680099177121654951924800 900 (NatBST.node 680062283642587688998496 614 (NatBST.node 680062283567536835155552 505 (NatBST.node 680062283492770027407456 473 NatBST.empty NatBST.empty) (NatBST.node 680062283638180774679616 798
  NatBST.empty NatBST.empty)) (NatBST.node 680062288146839605613632 1482 (NatBST.node 680062283708278886635072 1474 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 680101631808843221046880 1220 (NatBST.node 680101559606105049404480
  609 (NatBST.node 680100402101037650941536 572 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 680102635956679519262320 1009 (NatBST.node 680102635956541802940528 1232 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node
  681282074585527866120304 613 (NatBST.node 681242947321551426951232 507 (NatBST.node 680176654376722926408768 1731 (NatBST.node 680103861010411810461792 1724 (NatBST.node 680102708018809091921472 609 NatBST.empty NatBST.empty) (NatBST.node
  680142056189617566914160 1813 NatBST.empty NatBST.empty)) (NatBST.node 681242947175479857649728 798 (NatBST.node 681242944924616069486640 839 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 681279768746770718267472 904 (NatBST.node
  681242949718637099620432 614 (NatBST.node 681242947461361756805200 1150 NatBST.empty NatBST.empty) (NatBST.node 681279768601635126270032 795 NatBST.empty NatBST.empty)) (NatBST.node 681280993725873944270928 304 (NatBST.node
  681280921668421631613024 573 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 698952900164180403030608 1569 (NatBST.node 681283371702175457613904 1010 (NatBST.node 681282218710448126564432 1145 (NatBST.node 681282077057234635331696
  1217 NatBST.empty NatBST.empty) (NatBST.node 681283299639384769042512 608 NatBST.empty NatBST.empty)) (NatBST.node 681323798480035476150384 1210 (NatBST.node 681283374099261130283104 611 NatBST.empty NatBST.empty) NatBST.empty))
  (NatBST.node 698952909396917055919184 1470 (NatBST.node 698952900164739361150032 862 (NatBST.node 698952900164180436866128 973 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 700133563846890233010752 974 (NatBST.node
  699105394300600007791696 4313 NatBST.empty NatBST.empty) NatBST.empty)))))) (NatBST.node 1322343399019243180922464 670 (NatBST.node 1303452705781952718308960 923 (NatBST.node 1284563239780101366748192 8915 (NatBST.node
  1284562086788223443407360 15084 (NatBST.node 700175143616477868333680 1072 (NatBST.node 700133566314344935856736 489 (NatBST.node 700133566024069228026464 287 NatBST.empty NatBST.empty) (NatBST.node 700173918562607793969776 733
  NatBST.empty NatBST.empty)) (NatBST.node 1284562086788223443403840 4449 (NatBST.node 719024182770246394338384 655 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 1284562086858596491482160 4606 (NatBST.node 1284562086788228007089728
  4945 (NatBST.node 1284562086788223501079040 18079 NatBST.empty NatBST.empty) (NatBST.node 1284562086792621824939040 21328 NatBST.empty NatBST.empty)) (NatBST.node 1284562158851160487236640 4997 (NatBST.node 1284562086862994855171648 4625
  NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 1285742765948603571115040 1603 (NatBST.node 1284563311843033829348928 3173 (NatBST.node 1284563239784645768517200 2853 (NatBST.node 1284563239780243149427760 9084 NatBST.empty
  NatBST.empty) (NatBST.node 1284563311842098081175104 2082 NatBST.empty NatBST.empty)) (NatBST.node 1284564464833971423287392 1856 (NatBST.node 1284564392772262807213120 3714 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node
  1286923432019598351275040 7443 (NatBST.node 1285743903468295324964416 2849 (NatBST.node 1285743833732869845161008 2096 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 1303452705711579679426160 3593 (NatBST.node
  1287176928242740450825248 866 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 1304633371867082302690896 1286 (NatBST.node 1303452777844082568074816 591 (NatBST.node 1303452708108661382976560 5725 (NatBST.node
  1303452705786351033800816 1145 (NatBST.node 1303452705782094720947808 1140 NatBST.empty NatBST.empty) (NatBST.node 1303452705786492499285584 2737 NatBST.empty NatBST.empty)) (NatBST.node 1303452777773718118602320 2864 (NatBST.node
  1303452708183432746243680 2565 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 1304633369394289509930560 2371 (NatBST.node 1303453930835822717180000 607 (NatBST.node 1303452780171447767930448 2745 NatBST.empty NatBST.empty)
  (NatBST.node 1303453930840367127861360 1100 NatBST.empty NatBST.empty)) (NatBST.node 1304633371717544417170480 1186 (NatBST.node 1304633369469996630021696 1144 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node
  1322343324635073344967168 7358 (NatBST.node 1304671503268978851845168 610 (NatBST.node 1304634522386304317527616 2085 (NatBST.node 1304634455053165715789408 2203 NatBST.empty NatBST.empty) (NatBST.node 1304634596841778605987408 1284
  NatBST.empty NatBST.empty)) (NatBST.node 1305853322261336504931920 2203 (NatBST.node 1305814048480044236936768 1145 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 1322343326957246198338608 3602 (NatBST.node
  1322343326891271531533360 4177 (NatBST.node 1322343324639471391757904 1079 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 1322343327027619237463680 2282 (NatBST.node 1322343326961644561503840 3634 NatBST.empty NatBST.empty)
  NatBST.empty))))) (NatBST.node 1342452584060514637191296 2490 (NatBST.node 1323600242981753995662400 1282 (NatBST.node 1323523988462790138927200 851 (NatBST.node 1322382526358780433946208 2514 (NatBST.node 1322345777135359310698624 1024
  (NatBST.node 1322344552006722445924480 1217 NatBST.empty NatBST.empty) (NatBST.node 1322381517491827343365728 2507 NatBST.empty NatBST.empty)) (NatBST.node 1322382670483550379710048 2508 (NatBST.node 1322382598420768280548960 1283
  NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 1323524062702892737369680 671 (NatBST.node 1323523990635566840682064 2510 (NatBST.node 1323523990570381576246848 1085 NatBST.empty NatBST.empty) (NatBST.node 1323523990710329067968080
  1340 NatBST.empty NatBST.empty)) (NatBST.node 1323563262179330934445664 637 (NatBST.node 1323562037125319460918864 671 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 1341233945814774055966320 2196 (NatBST.node
  1324743938721782399506000 1221 (NatBST.node 1324704667332881404663360 1230 (NatBST.node 1324704652001583324730944 7565 NatBST.empty NatBST.empty) (NatBST.node 1324705804993310646868064 2202 NatBST.empty NatBST.empty)) (NatBST.node
  1341233943558425285776448 4859 (NatBST.node 1324783212643812155856480 1027 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 1342414607245537449351264 434 (NatBST.node 1342414607241134821349472 4833 (NatBST.node
  1341272138812118928201328 2504 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 1342414611820454731585088 869 (NatBST.node 1342414609488550019471472 2205 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node
  1965806256766563214956128 1275 (NatBST.node 1362485889847995139627104 1897 (NatBST.node 1360124567135065640801920 2046 (NatBST.node 1360124562481648368617600 2750 (NatBST.node 1343595273392243644569712 2495 NatBST.empty NatBST.empty)
  (NatBST.node 1360124562481927810209408 1888 NatBST.empty NatBST.empty)) (NatBST.node 1361305226164633059989600 1277 (NatBST.node 1360202029124376149890688 4544 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node
  1400267127693780426168960 1627 (NatBST.node 1362526316625855158163584 1515 (NatBST.node 1362485892245080812296304 1024 NatBST.empty NatBST.empty) (NatBST.node 1380195845087714359646848 4261 NatBST.empty NatBST.empty)) (NatBST.node
  1948095091944382960243760 1740 (NatBST.node 1930599361533879935308848 1473 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 1987096264787934828041840 2282 (NatBST.node 1983517437060143919667344 4521 (NatBST.node
  1983514986952403846432400 7780 (NatBST.node 1968166374475677606352480 5006 NatBST.empty NatBST.empty) (NatBST.node 1983514987027175200807056 3591 NatBST.empty NatBST.empty)) (NatBST.node 1987056990865905071691360 3627 (NatBST.node
  1984695650635113676936800 2546 NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node 2649409319465186261735040 5684 (NatBST.node 2574021797358148181300288 4318 (NatBST.node 2043728834771825155381392 4174 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 5440498249926593407357440 4002 (NatBST.node 3217486888815180834411600 4193 NatBST.empty NatBST.empty) NatBST.empty))))))))

def consLamBST_2_7_C : NatBST Nat :=
  (NatBST.node 40498907198415464017 221741 (NatBST.node 39201723991111039040 913437 (NatBST.node 2542226124089409 143629 (NatBST.node 2392825082696736 241462 (NatBST.node 292947502112 133132 (NatBST.node 146037802016 133940 (NatBST.node
  75506176 129985 (NatBST.node 8651280 111303 (NatBST.node 8704 93188 (NatBST.node 4608 93188 (NatBST.node 0 104733 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 13312 858233 NatBST.empty NatBST.empty)) (NatBST.node 9238032 536049
  (NatBST.node 8954896 63824 (NatBST.node 8934416 63824 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 75502080 81114 NatBST.empty NatBST.empty))) (NatBST.node 218117120 7309115 (NatBST.node 142615040 81114 (NatBST.node 84452385
  169572 (NatBST.node 75510784 791128 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 142619648 791128 NatBST.empty NatBST.empty)) (NatBST.node 141742580224 287637 (NatBST.node 141742576128 287637 NatBST.empty NatBST.empty)
  (NatBST.node 141742584832 24389235 NatBST.empty NatBST.empty)))) (NatBST.node 150601487904 128877 (NatBST.node 146381480448 201194 (NatBST.node 146046776864 880555 (NatBST.node 146046493728 101298 (NatBST.node 146046473248 101298
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 146372826128 153464 NatBST.empty NatBST.empty)) (NatBST.node 146708374544 153464 (NatBST.node 146641265680 201194 (NatBST.node 146381485056 1052620 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 146717029376 1052620 NatBST.empty NatBST.empty))) (NatBST.node 151271781904 420806 (NatBST.node 150945441329 152386 (NatBST.node 150869943840 128877 (NatBST.node 150685393969 152386 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 151204673040 420806 NatBST.empty NatBST.empty)) (NatBST.node 155433629728 333596 (NatBST.node 151347279376 5329914 NatBST.empty NatBST.empty) (NatBST.node 292679062560 132291 NatBST.empty NatBST.empty)))))
  (NatBST.node 3573630907392 8512038 (NatBST.node 1237093200896 540250 (NatBST.node 1237026083328 123961 (NatBST.node 297846453792 514756 (NatBST.node 297510909472 514756 (NatBST.node 293283046432 132291 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 302485354016 1823111 NatBST.empty NatBST.empty)) (NatBST.node 1237035033633 185836 (NatBST.node 1237026092032 375040 (NatBST.node 1237026087424 192851 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  1237093196288 192851 NatBST.empty NatBST.empty))) (NatBST.node 1530233906225 305231 (NatBST.node 1383667889152 624246 (NatBST.node 1383658955809 185836 (NatBST.node 1237168698368 1286410 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 1387896022594 305231 NatBST.empty NatBST.empty)) (NatBST.node 2336604828672 375040 (NatBST.node 2336604824064 123961 NatBST.empty NatBST.empty) (NatBST.node 2336680326144 1286410 NatBST.empty NatBST.empty)))) (NatBST.node
  2322310434403328 14038615 (NatBST.node 2322310367285760 319817 (NatBST.node 2322310300738576 255385 (NatBST.node 2322310300718096 255385 (NatBST.node 2322310300434960 253460 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  2322310301021712 31062207 NatBST.empty NatBST.empty)) (NatBST.node 2322310376236065 497763 (NatBST.node 2322310367294464 14038615 (NatBST.node 2322310367289856 746968 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2322310434398720
  319817 NatBST.empty NatBST.empty))) (NatBST.node 2392683348493360 469544 (NatBST.node 2392683348238848 445666 (NatBST.node 2392683348234752 445666 (NatBST.node 2322310509900800 15235855 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 2392683348243456 51331303 NatBST.empty NatBST.empty)) (NatBST.node 2392688180635184 178094 (NatBST.node 2392687912179248 178094 NatBST.empty NatBST.empty) (NatBST.node 2392692744321072 343509 NatBST.empty NatBST.empty))))))
  (NatBST.node 2463340727903280 231815 (NatBST.node 2398172383294464 794941 (NatBST.node 2392829981402689 329835 (NatBST.node 2392825417708544 11073634 (NatBST.node 2392825408787488 287333 (NatBST.node 2392825083000352 21582674 (NatBST.node
  2392825082717216 241462 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2392825417703936 407038 NatBST.empty NatBST.empty)) (NatBST.node 2392825753252864 11073634 (NatBST.node 2392825744335904 287333 (NatBST.node 2392825677227040
  407038 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2392829721617457 329835 NatBST.empty NatBST.empty))) (NatBST.node 2397081998468112 359872 (NatBST.node 2392830383240736 9245359 (NatBST.node 2392830307743264 571986 (NatBST.node
  2392830240634400 571986 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2397081730028560 232978 NatBST.empty NatBST.empty)) (NatBST.node 2398172374635536 143130 (NatBST.node 2397086561875472 869120 NatBST.empty NatBST.empty)
  (NatBST.node 2398172383289856 565404 NatBST.empty NatBST.empty)))) (NatBST.node 2402717062669345 422652 (NatBST.node 2401480112088080 232978 (NatBST.node 2398314175673344 1397407 (NatBST.node 2398314175668736 388042 (NatBST.node
  2398314117506081 422652 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2398314251170816 2580236 NatBST.empty NatBST.empty)) (NatBST.node 2402570488259600 565404 (NatBST.node 2402570421150736 388042 (NatBST.node 2401484675495440
  869120 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2402570496914432 1397407 NatBST.empty NatBST.empty))) (NatBST.node 2463056396309552 230430 (NatBST.node 2403811809309696 2580236 (NatBST.node 2403670008542208 794941
  (NatBST.node 2403669999887376 143130 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2463056379250224 256635 NatBST.empty NatBST.empty)) (NatBST.node 2463056396613168 1454812 (NatBST.node 2463056396330032 230430 NatBST.empty
  NatBST.empty) (NatBST.node 2463340459463728 174323 NatBST.empty NatBST.empty))))) (NatBST.node 2471999381710384 294794 (NatBST.node 2467601343849504 294794 (NatBST.node 2467454760523296 140164 (NatBST.node 2463345626854960 674696
  (NatBST.node 2463345291310640 674696 (NatBST.node 2463341063447600 174323 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2463350265755184 2610170 NatBST.empty NatBST.empty)) (NatBST.node 2467455046821441 107726 (NatBST.node
  2467454777832448 1686282 (NatBST.node 2467454777827840 557493 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2467601066759728 210766 NatBST.empty NatBST.empty))) (NatBST.node 2468829494801408 662458 (NatBST.node 2468691997402706
  314330 (NatBST.node 2468541136413745 220118 (NatBST.node 2467605907256864 937729 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2468829485605937 217447 NatBST.empty NatBST.empty)) (NatBST.node 2471853142582816 140164 (NatBST.node
  2471853075473952 557493 NatBST.empty NatBST.empty) (NatBST.node 2471853159887872 1686282 NatBST.empty NatBST.empty)))) (NatBST.node 2477337354450448 1589388 (NatBST.node 2473090110747648 662458 (NatBST.node 2472939174536753 217447
  (NatBST.node 2472004289312288 937729 (NatBST.node 2471999717254704 210766 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2473090093164081 220118 NatBST.empty NatBST.empty)) (NatBST.node 2477337211844112 273342 (NatBST.node
  2476251541681680 5801465 (NatBST.node 2473236668114497 314330 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2477337278952976 492826 NatBST.empty NatBST.empty))) (NatBST.node 2537827733624880 157302 (NatBST.node 2478436866078224
  1589388 (NatBST.node 2478436790580752 273342 (NatBST.node 2477483853641232 526938 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2479673816659472 7225594 NatBST.empty NatBST.empty)) (NatBST.node 2539344804996161 178313 (NatBST.node
  2537827825919041 143629 NatBST.empty NatBST.empty) (NatBST.node 2542226048591920 157302 NatBST.empty NatBST.empty))))))) (NatBST.node 20269771954074624 2045140 (NatBST.node 4879916290029088 2516148 (NatBST.node 4795253760991744 840394
  (NatBST.node 4785371243370048 310793 (NatBST.node 2546770735806512 396784 (NatBST.node 2546624496678944 293068 (NatBST.node 2546624429570080 293068 (NatBST.node 2543463074670674 178313 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  2546624572176416 4441705 NatBST.empty NatBST.empty)) (NatBST.node 2616997402966576 242748 (NatBST.node 2546775710251056 2659989 (NatBST.node 2546771071350832 396784 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4785366679684160
  887578 NatBST.empty NatBST.empty))) (NatBST.node 4789769893066272 800419 (NatBST.node 4789765061219360 479953 (NatBST.node 4785376075511872 528540 (NatBST.node 4785371511825984 310793 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  4789765329658912 371022 NatBST.empty NatBST.empty)) (NatBST.node 4794168006686240 800419 (NatBST.node 4794163443278880 479953 NatBST.empty NatBST.empty) (NatBST.node 4795107732100128 216839 NatBST.empty NatBST.empty)))) (NatBST.node
  4868934872872480 8217961 (NatBST.node 4803903892235296 840394 (NatBST.node 4799651865699360 360599 (NatBST.node 4799505778615328 360599 (NatBST.node 4795253760996352 1032603 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  4799651874616320 1834395 NatBST.empty NatBST.empty)) (NatBST.node 4860138378012241 187275 (NatBST.node 4805149432755200 1032603 (NatBST.node 4805003403863072 216839 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4865622514115633
  333995 NatBST.empty NatBST.empty))) (NatBST.node 4874418731890208 2516148 (NatBST.node 4874272569308704 464026 (NatBST.node 4870167184548913 235443 (NatBST.node 4870020551976513 235443 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  4874418656392736 892955 NatBST.empty NatBST.empty)) (NatBST.node 4878670682928672 892955 (NatBST.node 4874423497139777 333995 NatBST.empty NatBST.empty) (NatBST.node 4879770194556448 464026 NatBST.empty NatBST.empty))))) (NatBST.node
  7275756355597872 820129 (NatBST.node 4955774011323936 5355157 (NatBST.node 4944933975520800 364606 (NatBST.node 4939307778319936 323896 (NatBST.node 4936142119282274 238039 (NatBST.node 4934909463369280 255833 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 4943706160375360 255833 NatBST.empty NatBST.empty)) (NatBST.node 4953437549114912 1037919 (NatBST.node 4949190296761888 364606 (NatBST.node 4944943111235153 238039 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 4954537060742688 1037919 NatBST.empty NatBST.empty))) (NatBST.node 7196591451284528 288034 (NatBST.node 5093248944060480 591350 (NatBST.node 5018477514471488 578849 (NatBST.node 5014079132416064 578849 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 7192193404769328 309315 NatBST.empty NatBST.empty)) (NatBST.node 7206487123043376 309315 (NatBST.node 7200989564904496 288034 NatBST.empty NatBST.empty) (NatBST.node 7271358241977904 549045
  NatBST.empty NatBST.empty)))) (NatBST.node 20267435416368128 570598 (NatBST.node 20267435349250560 239822 (NatBST.node 7356020779922992 1308058 (NatBST.node 7350523221784112 1308058 (NatBST.node 7281253913736752 549045 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 7432024521193008 3797026 NatBST.empty NatBST.empty)) (NatBST.node 20267435358200865 297518 (NatBST.node 20267435349259264 360270 (NatBST.node 20267435349254656 400475 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 20267435416363520 412195 NatBST.empty NatBST.empty))) (NatBST.node 20267728557073457 400093 (NatBST.node 20267581991056384 379504 (NatBST.node 20267581982123041 477633 (NatBST.node 20267435491865600 898930
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 20267586219189826 339842 NatBST.empty NatBST.empty)) (NatBST.node 20268534927995904 570598 (NatBST.node 20268534927991296 400475 NatBST.empty NatBST.empty) (NatBST.node
  20268535003493376 1431905 NatBST.empty NatBST.empty)))))) (NatBST.node 38048731976017442848 31864816 (NatBST.node 38048731962326393344 823815 (NatBST.node 25071352319603712 497501 (NatBST.node 22739288416331330 400093 (NatBST.node
  22669868331987968 379504 (NatBST.node 22669868323054625 297518 (NatBST.node 22668915386115105 670840 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 22670014695879680 1144974 NatBST.empty NatBST.empty)) (NatBST.node
  22809661397837923 454079 (NatBST.node 22739434991281746 486444 (NatBST.node 22739288434193408 497501 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 25071201727308849 339842 NatBST.empty NatBST.empty))) (NatBST.node
  38282933512975360 898930 (NatBST.node 38282933437473280 239822 (NatBST.node 27472690009891905 454079 (NatBST.node 25211141434680930 508745 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38282933437477888 360270 NatBST.empty
  NatBST.empty)) (NatBST.node 58550368786723840 13909132 (NatBST.node 38284170463556608 2045140 NatBST.empty NatBST.empty) (NatBST.node 38048731962326389248 823815 NatBST.empty NatBST.empty)))) (NatBST.node 38048731967292187664 403547
  (NatBST.node 38048731966630589984 6258848 (NatBST.node 38048731966630286368 603757 (NatBST.node 38048731966621615136 634983 (NatBST.node 38048731962326397952 10875473 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  38048731966630306848 603757 NatBST.empty NatBST.empty)) (NatBST.node 38048731966965298176 6655755 (NatBST.node 38048731966965293568 882967 (NatBST.node 38048731966956639248 403547 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  38048731967225078800 882967 NatBST.empty NatBST.empty))) (NatBST.node 38048731971529254449 569788 (NatBST.node 38048731971269207089 569788 (NatBST.node 38048731971185301024 445470 (NatBST.node 38048731967300842496 6655755 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 38048731971453756960 445470 NatBST.empty NatBST.empty)) (NatBST.node 38048731971855595024 12677999 (NatBST.node 38048731971788486160 12677999 NatBST.empty NatBST.empty) (NatBST.node
  38048731971931092496 10765033 NatBST.empty NatBST.empty))))) (NatBST.node 38048734157188641792 19829137 (NatBST.node 38048733057618846753 1016024 (NatBST.node 38048732118430266912 6951949 (NatBST.node 38048732113866859552 742508
  (NatBST.node 38048732113531315232 704896 (NatBST.node 38048732113262875680 742508 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38048732118094722592 6951949 NatBST.empty NatBST.empty)) (NatBST.node 38048733057609900544 1368207
  (NatBST.node 38048733057609896448 632472 (NatBST.node 38048732123069167136 9033841 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38048733057609905152 19829137 NatBST.empty NatBST.empty))) (NatBST.node 38048733204251702272
  102181969 (NatBST.node 38048733057752511488 491168791 (NatBST.node 38048733057677014016 32058718 (NatBST.node 38048733057677009408 1368207 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38048733204242768929 1016024 NatBST.empty
  NatBST.empty)) (NatBST.node 38048733350817719345 1026123 (NatBST.node 38048733208479835714 1026123 NatBST.empty NatBST.empty) (NatBST.node 38048734157188637184 632472 NatBST.empty NatBST.empty)))) (NatBST.node 39201723977545294336 586401
  (NatBST.node 39201723845081314832 59111985 (NatBST.node 39201723840249467920 457497 (NatBST.node 38048735394214720512 7611655 (NatBST.node 38048734157264139264 491168791 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  39201723840517907472 457497 NatBST.empty NatBST.empty)) (NatBST.node 39201723977478190080 22593499 (NatBST.node 39201723977478185472 1342803 (NatBST.node 39201723977478181376 586401 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  39201723977487131681 989499 NatBST.empty NatBST.empty))) (NatBST.node 39201723981715218944 1284995 (NatBST.node 39201723981715211328 866798 (NatBST.node 39201723977620796416 15372952 (NatBST.node 39201723977545298944 22593499 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 39201723981715214848 1284995 NatBST.empty NatBST.empty)) (NatBST.node 39201723986278897216 405092 (NatBST.node 39201723981715223552 20398251 NatBST.empty NatBST.empty) (NatBST.node
  39201723986547353152 405092 NatBST.empty NatBST.empty)))))))) (NatBST.node 39366116213040358433 658181 (NatBST.node 39204125329480234528 5559210 (NatBST.node 39204046154903335936 12498641 (NatBST.node 39201803151509300784 322326
  (NatBST.node 39201794354763593264 5589961 (NatBST.node 39201732778478806048 408427 (NatBST.node 39201728384928593440 1278718 (NatBST.node 39201728380365186080 766978 (NatBST.node 39201728380096746528 408427 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 39201732778143523856 766978 NatBST.empty NatBST.empty)) (NatBST.node 39201794354763289648 815776 (NatBST.node 39201794213020698176 747224 (NatBST.node 39201732783042213408 1278718 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 39201794354763310128 815776 NatBST.empty NatBST.empty))) (NatBST.node 39201798753413539409 352730 (NatBST.node 39201798753144807936 998450 (NatBST.node 39201798753127241264 322326 (NatBST.node
  39201798748506445360 568107 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201798753144812544 6844477 NatBST.empty NatBST.empty)) (NatBST.node 39201803151191877185 352730 (NatBST.node 39201803146552976944 568107 NatBST.empty
  NatBST.empty) (NatBST.node 39201803151442191920 998450 NatBST.empty NatBST.empty)))) (NatBST.node 39201877922796288048 453827 (NatBST.node 39201868984375072832 298698 (NatBST.node 39201807545269761552 14403928 (NatBST.node
  39201807544934217232 14403928 (NatBST.node 39201803151526867968 6844477 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201807549908399648 7535447 NatBST.empty NatBST.empty)) (NatBST.node 39201873524490807377 376673 (NatBST.node
  39201873382690039872 298698 (NatBST.node 39201869126192899137 376673 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201877913343948848 26695327 NatBST.empty NatBST.empty))) (NatBST.node 39204046154568344608 927039 (NatBST.node
  39201948154044414528 322609 (NatBST.node 39201877922938894384 8097743 (NatBST.node 39201877922863396912 453827 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204046154568324128 927039 NatBST.empty NatBST.empty)) (NatBST.node
  39204046154894414880 697939 (NatBST.node 39204046154568627744 20920893 NatBST.empty NatBST.empty) (NatBST.node 39204046154903331328 957125 NatBST.empty NatBST.empty))))) (NatBST.node 39204056042253591585 985297 (NatBST.node
  39204051497574212096 1412037 (NatBST.node 39204046159467030081 858980 (NatBST.node 39204046155238880256 12498641 (NatBST.node 39204046155229963296 697939 (NatBST.node 39204046155162854432 957125 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39204046159207244849 858980 NatBST.empty NatBST.empty)) (NatBST.node 39204046159868868128 38944674 (NatBST.node 39204046159793370656 10888688 (NatBST.node 39204046159726261792 10888688 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39204051497565295648 562486 NatBST.empty NatBST.empty))) (NatBST.node 39204051643736798208 486569340 (NatBST.node 39204051643661296128 973993 (NatBST.node 39204051643603133473 985297 (NatBST.node 39204051497574216704 18965897
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204051643661300736 27561808 NatBST.empty NatBST.empty)) (NatBST.node 39204055895678919712 1412037 (NatBST.node 39204055895611810848 973993 NatBST.empty NatBST.empty) (NatBST.node
  39204055895687836672 27561808 NatBST.empty NatBST.empty)))) (NatBST.node 39204120926257419840 717545 (NatBST.node 39204116670213530672 852771 (NatBST.node 39204057141294937088 486569340 (NatBST.node 39204056995199464448 18965897
  (NatBST.node 39204056995190547488 562486 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204116669945091120 860916 NatBST.empty NatBST.empty)) (NatBST.node 39204116675112482352 6095131 (NatBST.node 39204116674776938032 6095131
  (NatBST.node 39204116670549074992 860916 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204116679751382576 7332490 NatBST.empty NatBST.empty))) (NatBST.node 39204122158971233329 749274 (NatBST.node 39204121866327335985 790207
  (NatBST.node 39204120931098179104 5559210 (NatBST.node 39204120926534771744 627714 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204122017188324946 865142 NatBST.empty NatBST.empty)) (NatBST.node 39204125324572370496 627714
  (NatBST.node 39204122158980428800 91980104 NatBST.empty NatBST.empty) (NatBST.node 39204125324907914816 717545 NatBST.empty NatBST.empty)))))) (NatBST.node 39291656186028630528 898745 (NatBST.node 39273787064787940352 1490829 (NatBST.node
  39204131762056738336 252616998 (NatBST.node 39204130662402504224 893967 (NatBST.node 39204126415301669888 91980104 (NatBST.node 39204126415283824193 790207 (NatBST.node 39204126264365196865 749274 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39204126561858774609 865142 NatBST.empty NatBST.empty)) (NatBST.node 39204130809044301344 1399535 (NatBST.node 39204130662545110560 252616998 (NatBST.node 39204130662469613088 1294672 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39204131761981240864 893967 NatBST.empty NatBST.empty))) (NatBST.node 39204200096262010944 753093 (NatBST.node 39204196788265330786 687049 (NatBST.node 39204192674290623553 687049 (NatBST.node 39204132999007319584 5821255
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204200095926466624 753093 NatBST.empty NatBST.empty)) (NatBST.node 39273786923054011408 278737 (NatBST.node 39204200100900911168 9603890 NatBST.empty NatBST.empty) (NatBST.node
  39273787064787935744 1051288 NatBST.empty NatBST.empty)))) (NatBST.node 39273866229759096336 4049874 (NatBST.node 39273857433541059633 534720 (NatBST.node 39273791462901560320 3521226 (NatBST.node 39273791462892905488 1034872 (NatBST.node
  39273791321100526608 1034872 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39273856205439899168 322749 NatBST.empty NatBST.empty)) (NatBST.node 39273866087891219984 789961 (NatBST.node 39273861831579182641 514585 (NatBST.node
  39273860603754849824 651712 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39273866229683598864 1044348 NatBST.empty NatBST.empty))) (NatBST.node 39276263164973954592 1199372 (NatBST.node 39276188398183261216 758799 (NatBST.node
  39276184000136746016 318118 (NatBST.node 39273935375108945952 639157 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39276192796296881184 1182999 NatBST.empty NatBST.empty)) (NatBST.node 39276342329953760800 2193938 (NatBST.node
  39276267563087574560 2017334 NatBST.empty NatBST.empty) (NatBST.node 39291656186019976208 237565 NatBST.empty NatBST.empty))))) (NatBST.node 39345918197859886624 322749 (NatBST.node 39293979454156579328 899094 (NatBST.node
  39291656327896511488 2410619 (NatBST.node 39291656327821009408 1045512 (NatBST.node 39291656327762846753 658181 (NatBST.node 39291656186028635136 678311 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39291656327821014016 1813655
  NatBST.empty NatBST.empty)) (NatBST.node 39293978505447777858 625296 (NatBST.node 39293978501219644416 1714772 (NatBST.node 39293978501210711073 1054717 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39293978647785661489 1013179
  NatBST.empty NatBST.empty))) (NatBST.node 39345850014717191184 278737 (NatBST.node 39293980691182662656 4842779 (NatBST.node 39293979454232081408 4122197 (NatBST.node 39293979454156583936 1830884 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39345848915205563408 1051288 NatBST.empty NatBST.empty)) (NatBST.node 39345913799486481424 651712 (NatBST.node 39345850156451116032 1490829 NatBST.empty NatBST.empty) (NatBST.node 39345915174202909745 514585 NatBST.empty
  NatBST.empty)))) (NatBST.node 39348326256637130272 1199372 (NatBST.node 39345992969213982752 639157 (NatBST.node 39345924781507884560 789961 (NatBST.node 39345923681996256784 1044348 (NatBST.node 39345919434810467889 534720 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 39345924923308652048 4049874 NatBST.empty NatBST.empty)) (NatBST.node 39348251489846436896 318118 (NatBST.node 39348245996583003168 758799 (NatBST.node 39348241598469645328 1182999 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 39348320763373696544 2017334 NatBST.empty NatBST.empty))) (NatBST.node 39363713926699426849 1054717 (NatBST.node 39363713780125017104 1045512 (NatBST.node 39363713780057908240 899094 (NatBST.node
  39348401023503316512 2193938 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39363713780133671936 1830884 NatBST.empty NatBST.empty)) (NatBST.node 39363714879645299712 1813655 (NatBST.node 39363714879636644880 898745 NatBST.empty
  NatBST.empty) (NatBST.node 39363715021446067200 4122197 NatBST.empty NatBST.empty))))))) (NatBST.node 40359449253294909009 767540 (NatBST.node 40357108401235842640 806274 (NatBST.node 40354715997135713280 19284887 (NatBST.node
  40354715717635683328 59432041 (NatBST.node 39381729278154781696 678311 (NatBST.node 39368517688169882673 625296 (NatBST.node 39366185633133635138 1013179 (NatBST.node 39366116354774561792 1714772 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39381729278146126864 237565 NatBST.empty NatBST.empty)) (NatBST.node 40354715717635674624 699458 (NatBST.node 39384052683730072576 4842779 (NatBST.node 39381729419955549184 2410619 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40354715717635678720 699458 NatBST.empty NatBST.empty))) (NatBST.node 40354715864201700384 597609 (NatBST.node 40354715722736793664 782009 (NatBST.node 40354715718173107776 358112 (NatBST.node 40354715717904651840 358112
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40354715863933260832 597609 NatBST.empty NatBST.empty)) (NatBST.node 40354715997126530096 510866 (NatBST.node 40354715868765107744 45309225 NatBST.empty NatBST.empty) (NatBST.node
  40354715997135708672 1012795 NatBST.empty NatBST.empty)))) (NatBST.node 40354720404317676592 617136 (NatBST.node 40354716001699145297 768693 (NatBST.node 40354715997471257600 19284887 (NatBST.node 40354715997462078512 510866 (NatBST.node
  40354715997394969648 1012795 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40354716001439622193 768693 NatBST.empty NatBST.empty)) (NatBST.node 40354716002100983344 12513403 (NatBST.node 40354716002025485872 826793 (NatBST.node
  40354716001958377008 826793 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40354720404040586816 311750 NatBST.empty NatBST.empty))) (NatBST.node 40354799573709633600 523974 (NatBST.node 40354724802691081792 311750 (NatBST.node
  40354724802355537472 617136 (NatBST.node 40354720408881083952 1113842 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40354724807263139376 1113842 NatBST.empty NatBST.empty)) (NatBST.node 40354799578684078144 852184 (NatBST.node
  40354799574045177920 523974 NatBST.empty NatBST.empty) (NatBST.node 40357038032214558288 1478667 NatBST.empty NatBST.empty))))) (NatBST.node 40357262341990266944 22320465 (NatBST.node 40357183310095754849 637263 (NatBST.node
  40357112941610808880 1219901 (NatBST.node 40357112936778961968 690384 (NatBST.node 40357108406067984464 1023377 (NatBST.node 40357108401504298576 806274 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40357112937047401520 841800
  NatBST.empty NatBST.empty)) (NatBST.node 40357117339724428848 1219901 (NatBST.node 40357117335161021488 690384 (NatBST.node 40357117334825739296 841800 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40357183172321220160 719797
  NatBST.empty NatBST.empty))) (NatBST.node 40357192101951976992 12490030 (NatBST.node 40357187712437196368 581831 (NatBST.node 40357187707874092625 637263 (NatBST.node 40357187570636170816 719797 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40357192101616432672 12490030 NatBST.empty NatBST.empty)) (NatBST.node 40357192110752147024 727864 (NatBST.node 40357192106590615088 8383992 NatBST.empty NatBST.empty) (NatBST.node 40357196509134202448 581831 NatBST.empty
  NatBST.empty)))) (NatBST.node 40359378733690004528 1316437 (NatBST.node 40359370087853728256 1316437 (NatBST.node 40357346051917887568 1675304 (NatBST.node 40357271280488298576 776504 (NatBST.node 40357266882106243152 776504 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 40359369937529869360 496344 NatBST.empty NatBST.empty)) (NatBST.node 40359374485958173744 867879 (NatBST.node 40359374335576384560 867879 (NatBST.node 40359370087853732864 17098644 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 40359374485967352832 42329510 NatBST.empty NatBST.empty))) (NatBST.node 40359445001277285425 628711 (NatBST.node 40359440456606852145 767540 (NatBST.node 40359379983525491712 17098644 (NatBST.node
  40359379833201632304 496344 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40359444854644450897 628711 NatBST.empty NatBST.empty)) (NatBST.node 40359449252748867120 1293766 (NatBST.node 40359449102367077936 831644 NatBST.empty
  NatBST.empty) (NatBST.node 40359449252824364592 252661639 NatBST.empty NatBST.empty)))))) (NatBST.node 40429180417630286848 2281638 (NatBST.node 40426779080006841344 4309051 (NatBST.node 40359530603809093168 7208415 (NatBST.node
  40359519768067995184 735340 (NatBST.node 40359454750382503472 252661639 (NatBST.node 40359454599992325680 831644 (NatBST.node 40359453500480697904 1293766 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40359510976212018786 709404
  NatBST.empty NatBST.empty)) (NatBST.node 40359528267346884144 1309205 (NatBST.node 40359524020094531120 735340 (NatBST.node 40359519772909004385 709404 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40359529366858511920 1309205
  NatBST.empty NatBST.empty))) (NatBST.node 40426778796413694976 1258121 (NatBST.node 40426778796396385824 168363 (NatBST.node 40426777860647949872 379926 (NatBST.node 40426777710592275984 1339592 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40426778796413690368 715069 NatBST.empty NatBST.empty)) (NatBST.node 40426779079931339264 851365 (NatBST.node 40426778942979449889 625263 NatBST.empty NatBST.empty) (NatBST.node 40426779079931343872 2150116 NatBST.empty
  NatBST.empty)))) (NatBST.node 40429100024633759280 491223 (NatBST.node 40426783487122502656 1090302 (NatBST.node 40426783194460759617 358816 (NatBST.node 40426782258962900528 642843 (NatBST.node 40426779089008895586 344433 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 40426783487104656961 358816 NatBST.empty NatBST.empty)) (NatBST.node 40426853718360893538 221741 (NatBST.node 40426852481410312273 174366 (NatBST.node 40426787880865396240 704213 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 40426857030316996656 782783 NatBST.empty NatBST.empty))) (NatBST.node 40429175877791396864 1853261 (NatBST.node 40429175731753850416 384670 (NatBST.node 40429170393923466784 1798927 (NatBST.node
  40429104422688924704 796520 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40429175877791392256 1434424 NatBST.empty NatBST.empty)) (NatBST.node 40429180275838199377 322127 (NatBST.node 40429180129809015840 703089 NatBST.empty
  NatBST.empty) (NatBST.node 40429180417621369888 879267 NatBST.empty NatBST.empty))))) (NatBST.node 40447049685427824210 665729 (NatBST.node 40431581755320575024 879859 (NatBST.node 40429255184412063264 1448549 (NatBST.node
  40429250649413920321 467194 (NatBST.node 40429246388269786161 697578 (NatBST.node 40429184820508632657 558634 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40429254896599709216 848874 NatBST.empty NatBST.empty)) (NatBST.node
  40431572817426519616 465796 (NatBST.node 40429259587308516896 568038 (NatBST.node 40429255184487560736 4299122 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40431577215481685040 656682 NatBST.empty NatBST.empty))) (NatBST.node
  40444577841505412690 321943 (NatBST.node 40431731288977454640 2331014 (NatBST.node 40431656522111268400 1522865 (NatBST.node 40431651982272378416 1363709 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40444577690644423729 309750
  NatBST.empty NatBST.empty)) (NatBST.node 40444577979002811392 739943 (NatBST.node 40444577978993615921 733123 NatBST.empty NatBST.empty) (NatBST.node 40446979312397607985 775153 NatBST.empty NatBST.empty)))) (NatBST.node
  40498840788547937824 715069 (NatBST.node 40449302442826281984 1948257 (NatBST.node 40449302292158489649 582100 (NatBST.node 40447119916684060787 459941 (NatBST.node 40447049685445948416 844382 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40449302292167685120 861370 NatBST.empty NatBST.empty)) (NatBST.node 40498839853336372784 379926 (NatBST.node 40498839702743823888 1339592 (NatBST.node 40449371858826716770 733000 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40498840788480828960 851365 NatBST.empty NatBST.empty))) (NatBST.node 40498841888076870656 1258121 (NatBST.node 40498841090287232577 344433 (NatBST.node 40498840935122626080 625263 (NatBST.node 40498840788565242880 2150116
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40498841888059565600 168363 NatBST.empty NatBST.empty)) (NatBST.node 40498845337472759312 704213 (NatBST.node 40498842171602908160 4309051 NatBST.empty NatBST.empty) (NatBST.node
  40498905677141681745 174366 NatBST.empty NatBST.empty))))))))) (NatBST.node 79792819151649403904 1029698 (NatBST.node 41726371853765195824 1198470 (NatBST.node 41514767696941561408 612522 (NatBST.node 40570903880228156944 1934263
  (NatBST.node 40503634809510962752 879859 (NatBST.node 40501242121951913520 1434424 (NatBST.node 40501233471829878337 558634 (NatBST.node 40501162017053746736 491223 (NatBST.node 40501157618940126768 796520 (NatBST.node
  40498914624690468912 782783 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40501232386075014688 1798927 NatBST.empty NatBST.empty)) (NatBST.node 40501237869942944768 2281638 (NatBST.node 40501237869925377584 703089 (NatBST.node
  40501237723838293552 879267 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40501238020795016769 322127 NatBST.empty NatBST.empty))) (NatBST.node 40501312787594638880 568038 (NatBST.node 40501308385244505648 467194 (NatBST.node
  40501243367501083648 1853261 (NatBST.node 40501243221463541296 384670 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40501312641565468225 697578 NatBST.empty NatBST.empty)) (NatBST.node 40501317988262884896 848874 (NatBST.node
  40501316888751257120 1448549 NatBST.empty NatBST.empty) (NatBST.node 40501318276083627552 4299122 NatBST.empty NatBST.empty)))) (NatBST.node 40519036768996582961 775153 (NatBST.node 40503794380573521456 2331014 (NatBST.node
  40503713974423926320 1522865 (NatBST.node 40503644705182721600 465796 (NatBST.node 40503639207624582720 656682 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40503719471982065200 1363709 NatBST.empty NatBST.empty)) (NatBST.node
  40516635435610174464 861370 (NatBST.node 40516635435592590897 733123 (NatBST.node 40516635284673963569 582100 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40516635582167541313 665729 NatBST.empty NatBST.empty))) (NatBST.node
  40521509419786987073 321943 (NatBST.node 40519108086400316416 739943 (NatBST.node 40519108086382732849 309750 (NatBST.node 40519107288610399826 733000 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40519108374489478144 1948257
  NatBST.empty NatBST.empty)) (NatBST.node 40523910908069570129 459941 (NatBST.node 40521509570387932160 844382 NatBST.empty NatBST.empty) (NatBST.node 40570902780716529168 1934263 NatBST.empty NatBST.empty))))) (NatBST.node
  40593496795673032208 705653 (NatBST.node 40588692878769796624 662754 (NatBST.node 40573230592786183696 811144 (NatBST.node 40573220697114424848 811144 (NatBST.node 40570972067934255136 6958613 (NatBST.node 40570905117178738192 9942872
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40573225095228044816 1466562 NatBST.empty NatBST.empty)) (NatBST.node 40573381359098672672 5085959 (NatBST.node 40573305359652107808 3928387 (NatBST.node 40573299862093968928 3928387
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40588692878702687760 358995 NatBST.empty NatBST.empty))) (NatBST.node 40588695215307503120 4522885 (NatBST.node 40588693978281424400 662754 (NatBST.node 40588693025344484880 475873
  (NatBST.node 40588692878845294096 1058743 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40588693978356921872 1012782 NatBST.empty NatBST.empty)) (NatBST.node 40591095458049308176 1317635 (NatBST.node 40591095311685416464 475873
  NatBST.empty NatBST.empty) (NatBST.node 40591164731787621904 705653 NatBST.empty NatBST.empty)))) (NatBST.node 41507708017052755008 513065 (NatBST.node 41507707595265148992 364125 (NatBST.node 40606709613816985104 4522885 (NatBST.node
  40606708376866403856 1058743 (NatBST.node 40606708376790906384 358995 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40626975812140152336 10961885 NatBST.empty NatBST.empty)) (NatBST.node 41507707595290900032 2309572 (NatBST.node
  41507707595290616896 391178 (NatBST.node 41507707595290596416 391178 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41507708016784315456 411490 NatBST.empty NatBST.empty))) (NatBST.node 41514688532104352832 398003 (NatBST.node
  41507708021951706688 1061740 (NatBST.node 41507708021616162368 1061740 (NatBST.node 41507708017388299328 411490 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41507708026590606912 2837129 NatBST.empty NatBST.empty)) (NatBST.node
  41514697328264488000 497808 (NatBST.node 41514692930150868032 497808 NatBST.empty NatBST.empty) (NatBST.node 41514702825822626880 398003 NatBST.empty NatBST.empty)))))) (NatBST.node 41651832817054656577 228484 (NatBST.node
  41582172437547066433 439164 (NatBST.node 41579769734276064288 459902 (NatBST.node 41514928363220776512 5463342 (NatBST.node 41514846861921367616 1076904 (NatBST.node 41514777592613320256 612522 (NatBST.node 41514772095055181376 866618
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41514852359479506496 1076904 NatBST.empty NatBST.empty)) (NatBST.node 41579769587710047232 1975329 (NatBST.node 41579769587710042624 868738 (NatBST.node 41579769587684087856 223999
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41579769733990324288 339406 NatBST.empty NatBST.empty))) (NatBST.node 41579771099857581056 1002531 (NatBST.node 41579770820634650210 310932 (NatBST.node 41579770669773661249 228484
  (NatBST.node 41579769738839471648 1842313 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41579771099848123457 477754 NatBST.empty NatBST.empty)) (NatBST.node 41582096300344125025 280369 (NatBST.node 41582017135423019088 589564
  NatBST.empty NatBST.empty) (NatBST.node 41582167751151363137 479138 NatBST.empty NatBST.empty)))) (NatBST.node 41604625130169852993 349522 (NatBST.node 41582247204338300448 612662 (NatBST.node 41582238270756529778 333654 (NatBST.node
  41582237042386933840 505918 (NatBST.node 41582176844729837153 192199 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41582241440710534720 502802 NatBST.empty NatBST.empty)) (NatBST.node 41599971336609883746 327021 (NatBST.node
  41597499630175675457 326505 (NatBST.node 41582316212064630848 1080772 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41602443043053282930 413398 NatBST.empty NatBST.empty))) (NatBST.node 41651831726343202880 459902 (NatBST.node
  41651831580104075312 223999 (NatBST.node 41651831580036966448 868738 (NatBST.node 41604625285057115136 462515 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41651831580130030592 1975329 NatBST.empty NatBST.empty)) (NatBST.node
  41651831731259455008 1842313 (NatBST.node 41651831726678747200 339406 NatBST.empty NatBST.empty) (NatBST.node 41651832661841324097 477754 NatBST.empty NatBST.empty))))) (NatBST.node 41723894653916297248 225346 (NatBST.node
  41654304670072727649 333654 (NatBST.node 41654225500336859250 192199 (NatBST.node 41654074729729402960 589564 (NatBST.node 41651832963629606993 310932 (NatBST.node 41651832817080890368 1002531 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 41654149496595589217 280369 NatBST.empty NatBST.empty)) (NatBST.node 41654299034739812432 502802 (NatBST.node 41654234150458632273 479138 (NatBST.node 41654229743218763857 439164 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 41654303433121867856 505918 NatBST.empty NatBST.empty))) (NatBST.node 41672099015404336128 462515 (NatBST.node 41669556944436766802 349522 (NatBST.node 41654378204484614208 1080772 (NatBST.node 41654308917266904608 612662
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41672099015377823826 326505 NatBST.empty NatBST.empty)) (NatBST.node 41674570868396173426 413398 (NatBST.node 41672099161952774242 327021 NatBST.empty NatBST.empty) (NatBST.node
  41723893727974144048 3779139 NatBST.empty NatBST.empty)))) (NatBST.node 41726291589273761840 405187 (NatBST.node 41723895753570531360 1006550 (NatBST.node 41723894800558094368 602614 (NatBST.node 41723894654058903584 1006550 (NatBST.node
  41723894653983406112 330592 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41723895753495033888 225346 NatBST.empty NatBST.empty)) (NatBST.node 41726141120261929008 717951 (NatBST.node 41726136722148309040 717951 (NatBST.node
  41723896990521112608 6755205 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41726215887128115248 6391238 NatBST.empty NatBST.empty))) (NatBST.node 41726297232994482224 1940280 (NatBST.node 41726295987387381808 698949 (NatBST.node
  41726291735436343344 1940280 (NatBST.node 41726291735360845872 698949 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41726297086899009584 405187 NatBST.empty NatBST.empty)) (NatBST.node 41726366507001215024 379219 (NatBST.node
  41726362250679973936 379219 NatBST.empty NatBST.empty) (NatBST.node 41726370754253568048 1198470 NatBST.empty NatBST.empty))))))) (NatBST.node 78563045082728510464 1024751 (NatBST.node 78403456481272280608 11408739 (NatBST.node
  42876885596342073920 210255 (NatBST.node 42732763119774622801 147006 (NatBST.node 41728767839926237248 2037260 (NatBST.node 41728693073060051008 495166 (NatBST.node 41728688674946431040 293918 (NatBST.node 41726373090715777072 6221493
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41728698570618189888 293918 NatBST.empty NatBST.empty)) (NatBST.node 42732761465264298560 260970 (NatBST.node 41728849341225646144 5394145 (NatBST.node 41728773337484376128 2037260
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 42732761465364980817 147453 NatBST.empty NatBST.empty))) (NatBST.node 42825090892966439539 278620 (NatBST.node 42804823457692691025 147453 (NatBST.node 42804823457617193536 260970
  (NatBST.node 42759948127354250321 278620 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 42804824694643272290 147006 NatBST.empty NatBST.empty)) (NatBST.node 42876885450102946352 259164 (NatBST.node 42876885450035837488 259164
  NatBST.empty NatBST.empty) (NatBST.node 42876885450178443824 2461604 NatBST.empty NatBST.empty)))) (NatBST.node 78403447679945286144 2139879 (NatBST.node 42879357303120738896 322356 (NatBST.node 42879053832937863760 451606 (NatBST.node
  42876885601316518464 2339876 (NatBST.node 42876885596677618240 210255 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 42879352904738683472 322356 NatBST.empty NatBST.empty)) (NatBST.node 78403447679945278528 2246151 (NatBST.node
  44029877327616343104 189788 (NatBST.node 42879432074550327888 2004531 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78403447679945282048 2139879 NatBST.empty NatBST.empty))) (NatBST.node 78403452078326813728 685262 (NatBST.node
  78403447684777420352 1026792 (NatBST.node 78403447684508964416 1026792 (NatBST.node 78403447679945290752 14139163 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78403447689341106240 22572415 NatBST.empty NatBST.empty)) (NatBST.node
  78403452083158660640 11408739 (NatBST.node 78403452078595253280 1534102 NatBST.empty NatBST.empty) (NatBST.node 78403456476708873248 685262 NatBST.empty NatBST.empty))))) (NatBST.node 78475510763018007552 16096427 (NatBST.node
  78403526849756935168 11360010 (NatBST.node 78403522451374875136 1555924 (NatBST.node 78403518052993660464 10660467 (NatBST.node 78403518052993377328 1427091 (NatBST.node 78403518052993356848 1427091 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 78403522451357046336 705052 NatBST.empty NatBST.empty)) (NatBST.node 78403526849671996992 1555924 (NatBST.node 78403522451643606609 676198 (NatBST.node 78403522451374879744 11360010 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 78403526849739105856 705052 NatBST.empty NatBST.empty))) (NatBST.node 78403601621093201984 752757 (NatBST.node 78403597222720612449 695019 (NatBST.node 78403592824422966337 695019 (NatBST.node
  78403531248138466848 10076737 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78403601621026093120 752757 NatBST.empty NatBST.empty)) (NatBST.node 78475510616989111328 710933 (NatBST.node 78403601621168699456 11427143 NatBST.empty
  NatBST.empty) (NatBST.node 78475510763018002944 1966547 NatBST.empty NatBST.empty)))) (NatBST.node 78547573708652291104 710933 (NatBST.node 78475585529808987713 819866 (NatBST.node 78475515161131627520 37526353 (NatBST.node
  78475515161122710560 1096876 (NatBST.node 78475515015035626528 1096876 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78475581131771126833 938885 NatBST.empty NatBST.empty)) (NatBST.node 78475589927988901408 252616095 (NatBST.node
  78475589927913403936 1419684 (NatBST.node 78475589781826319904 975540 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78547572609140663328 1966547 NatBST.empty NatBST.empty))) (NatBST.node 78547648475442984480 975540 (NatBST.node
  78547643128745567809 938885 (NatBST.node 78547638872432976945 819866 (NatBST.node 78547573854681183232 16096427 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78547647375931356704 1419684 NatBST.empty NatBST.empty)) (NatBST.node
  78563044936699614240 335666 (NatBST.node 78547648621538457120 252616095 NatBST.empty NatBST.empty) (NatBST.node 78563045082728505856 1575499 NatBST.empty NatBST.empty)))))) (NatBST.node 79630833601020175408 947886 (NatBST.node
  79556444102270391888 1016181 (NatBST.node 78637496167618327552 2202564 (NatBST.node 78635102530737546272 740421 (NatBST.node 78565437620088747008 2278196 (NatBST.node 78565437620088742400 1935185 (NatBST.node 78565437620030579745 839144
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78565437620164244480 3056979 NatBST.empty NatBST.empty)) (NatBST.node 78637495214672454689 1040270 (NatBST.node 78635102676833547264 2202564 (NatBST.node 78635102676824630304 1082082
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78637496167609410592 740421 NatBST.empty NatBST.empty))) (NatBST.node 78709562703778161697 839144 (NatBST.node 78707161224354210848 1575499 (NatBST.node 78707160124842583072 1935185
  (NatBST.node 78637496313713800192 4707685 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78707161370383102976 2278196 NatBST.empty NatBST.empty)) (NatBST.node 78725175768892584960 1024751 (NatBST.node 78725175622863692832 335666
  NatBST.empty NatBST.empty) (NatBST.node 78727568306261210112 3056979 NatBST.empty NatBST.empty)))) (NatBST.node 79628502787238962786 860318 (NatBST.node 79556448505493206576 6369030 (NatBST.node 79556448500585342544 1071115 (NatBST.node
  79556444107111151152 6369030 (NatBST.node 79556444102547743792 1071115 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79556448500920886864 1016181 NatBST.empty NatBST.empty)) (NatBST.node 79556523276913883216 6249000 (NatBST.node
  79556523272274982992 737043 (NatBST.node 79556523271939438672 737043 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79628501554583049792 901867 NatBST.empty NatBST.empty))) (NatBST.node 79628511579095201312 1079022 (NatBST.node
  79628507185334462033 670838 (NatBST.node 79628506888395859537 670838 (NatBST.node 79628505952898000448 920675 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79628507185352569856 87430680 NatBST.empty NatBST.empty)) (NatBST.node
  79628580724252096576 1002799 (NatBST.node 79628577412295993458 561853 NatBST.empty NatBST.empty) (NatBST.node 79630829202973660208 661692 NatBST.empty NatBST.empty))))) (NatBST.node 79715966587344299057 775018 (NatBST.node
  79700630896645269089 561853 (NatBST.node 79700563547271472704 901867 (NatBST.node 79630912765924488752 1807196 (NatBST.node 79630908367810868784 1127712 (NatBST.node 79630837999133795376 1002028 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 79630987532790674992 1835969 NatBST.empty NatBST.empty)) (NatBST.node 79700569026508891168 1148910 (NatBST.node 79700564784222332497 860318 (NatBST.node 79700564628453463616 557050 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 79700569031407859232 1079022 NatBST.empty NatBST.empty))) (NatBST.node 79702896692683351088 661692 (NatBST.node 79702886801306559520 1002028 (NatBST.node 79700643793299584544 1204340 (NatBST.node 79700638318625568832 1002799
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79702891199419917360 947886 NatBST.empty NatBST.empty)) (NatBST.node 79702971459474044464 1127712 (NatBST.node 79702965966210610736 1807196 NatBST.empty NatBST.empty) (NatBST.node
  79703046226340230704 1835969 NatBST.empty NatBST.empty)))) (NatBST.node 79772701533424596512 1719160 (NatBST.node 79772626620537906752 808351 (NatBST.node 79718359271270544384 1467988 (NatBST.node 79718359271261348913 1596090 (NatBST.node
  79718359129478440530 717687 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79772626474651629088 2859950 NatBST.empty NatBST.empty)) (NatBST.node 79772628811113838112 9029470 (NatBST.node 79772627574163256864 2859950 (NatBST.node
  79772626766633903136 808351 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79772631018651526720 1148910 NatBST.empty NatBST.empty))) (NatBST.node 79790416723583202304 1029698 (NatBST.node 79788024328006149169 910582 (NatBST.node
  79788024181373576769 508753 (NatBST.node 79772705785451132448 1719160 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79790416723565356609 910582 NatBST.empty NatBST.empty)) (NatBST.node 79790496034440357458 746288 (NatBST.node
  79790416870140307025 746288 NatBST.empty NatBST.empty) (NatBST.node 79792819005620233265 508753 NatBST.empty NatBST.empty)))))))) (NatBST.node 83450185156639602768 464307 (NatBST.node 80997680632144868896 4439513 (NatBST.node
  80853555557515929152 748448 (NatBST.node 79950154867603944992 2131521 (NatBST.node 79862476503280268832 5668914 (NatBST.node 79860081775544907296 2131521 (NatBST.node 79860081629382325792 438189 (NatBST.node 79844764479000688160 1204340
  (NatBST.node 79844689712201082432 557050 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79860081775469409824 1498611 NatBST.empty NatBST.empty)) (NatBST.node 79862475266254190112 1572285 (NatBST.node 79862474313317250592 1284189
  (NatBST.node 79860081780310156865 1596090 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79862475266329687584 2383582 NatBST.empty NatBST.empty))) (NatBST.node 79932140322998990368 1498611 (NatBST.node 79864955910524528209 717687
  (NatBST.node 79862554577138119680 1467988 (NatBST.node 79862554431100298817 775018 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79932139223487362592 1572285 NatBST.empty NatBST.empty)) (NatBST.node 79934541802422957600 1284189
  (NatBST.node 79932140469094463008 2383582 NatBST.empty NatBST.empty) (NatBST.node 79950154721508472352 438189 NatBST.empty NatBST.empty)))) (NatBST.node 80711916483325212768 1138059 (NatBST.node 80709431582080956512 1823200 (NatBST.node
  80709431577248814688 1318880 (NatBST.node 80709431435246175840 2138142 (NatBST.node 79952548495827678752 5668914 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80709431577517270624 1318880 NatBST.empty NatBST.empty)) (NatBST.node
  80711841711971116640 1186148 (NatBST.node 80711837313589061216 1205509 (NatBST.node 80711832915274110560 1186148 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80711912084943157344 1138059 NatBST.empty NatBST.empty))) (NatBST.node
  80783825478675113569 597598 (NatBST.node 80781493565373031472 1233544 (NatBST.node 80781493565095941696 748448 (NatBST.node 80711991254754801760 2272946 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80781493569936438832 1988429
  NatBST.empty NatBST.empty)) (NatBST.node 80783904790145431088 643084 (NatBST.node 80783830023345546849 692382 NatBST.empty NatBST.empty) (NatBST.node 80853555557180384832 1233544 NatBST.empty NatBST.empty))))) (NatBST.node
  80925618347868956224 871994 (NatBST.node 80855957990431553072 643084 (NatBST.node 80853561045889099345 541219 (NatBST.node 80853556647842292224 1693770 (NatBST.node 80853556355784513088 582082 (NatBST.node 80853555562087986736 1988429
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80853556647842296832 2343105 NatBST.empty NatBST.empty)) (NatBST.node 80855953441457182288 645109 (NatBST.node 80855883223631930961 597598 (NatBST.node 80855878674666792529 692382
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80855957985532585008 881630 NatBST.empty NatBST.empty))) (NatBST.node 80873682109272450097 860591 (NatBST.node 80871280922443408449 1152883 (NatBST.node 80868888242812135010 382946
  (NatBST.node 80856032752323278384 1332921 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80871430317990783107 490071 NatBST.empty NatBST.empty)) (NatBST.node 80873752482320790528 703175 (NatBST.node 80873752482302404194 982753
  NatBST.empty NatBST.empty) (NatBST.node 80925617421909243968 6975321 NatBST.empty NatBST.empty)))) (NatBST.node 80928019977675220560 949417 (NatBST.node 80927870298064959008 1040087 (NatBST.node 80925623042872190545 541219 (NatBST.node
  80925618639993844736 3830436 (NatBST.node 80925618639976015424 871994 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80927865899951339040 929726 NatBST.empty NatBST.empty)) (NatBST.node 80927950562489022000 3803824 (NatBST.node
  80927945064930883120 3803824 (NatBST.node 80927875795623097888 929726 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80928015433541625424 949417 NatBST.empty NatBST.empty))) (NatBST.node 80945810081190274658 500899 (NatBST.node
  80943338232409532514 326610 (NatBST.node 80928094744474826288 2138164 (NatBST.node 80928026561935586864 10471494 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80943417534752515649 526409 NatBST.empty NatBST.empty)) (NatBST.node
  80997680340020504128 1693770 (NatBST.node 80948141989651571777 326610 NatBST.empty NatBST.empty) (NatBST.node 80997680485973375040 792871 NatBST.empty NatBST.empty)))))) (NatBST.node 82008870703173773442 408869 (NatBST.node
  81069743723740935712 4439513 (NatBST.node 81015474987065173569 860591 (NatBST.node 81000077425693173328 881630 (NatBST.node 80997684884086995008 1421186 (NatBST.node 80997681731589911552 2343105 (NatBST.node 80997681439532131904 582082
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80997759650953181248 1835988 NatBST.empty NatBST.empty)) (NatBST.node 81013003426651207200 429048 (NatBST.node 81000157836070893104 1332921 (NatBST.node 81000082923251312208 645109
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81013003435786921553 982753 NatBST.empty NatBST.empty))) (NatBST.node 81017947637855577681 382946 (NatBST.node 81017798104265291296 636248 (NatBST.node 81015545360095389794 1152883
  (NatBST.node 81015475133094344224 681784 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81017798254923888160 1249404 NatBST.empty NatBST.empty)) (NatBST.node 81020349126138160737 490071 (NatBST.node 81017947934476760064 703175
  NatBST.empty NatBST.empty) (NatBST.node 81069743577636550720 792871 NatBST.empty NatBST.empty)))) (NatBST.node 81175133820228744736 496361 (NatBST.node 81089935013741622816 681784 (NatBST.node 81087533529754007072 429048 (NatBST.node
  81085060878963865120 636248 (NatBST.node 81069818344502736960 1835988 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81087533822137873952 1249404 NatBST.empty NatBST.empty)) (NatBST.node 81157120658669844000 4101335 (NatBST.node
  81157119421719262752 756909 (NatBST.node 81157118322207634976 496361 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81159520901411649056 1205128 NatBST.empty NatBST.empty))) (NatBST.node 81936822047566751345 408869 (NatBST.node
  81934485305245046880 960955 (NatBST.node 81195401255502493216 10052841 (NatBST.node 81175135057179325984 4101335 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81934485443028231793 664811 NatBST.empty NatBST.empty)) (NatBST.node
  82006547434835847281 664811 (NatBST.node 82006547297597925472 960955 NatBST.empty NatBST.empty) (NatBST.node 82006548521202263105 863855 NatBST.empty NatBST.empty))))) (NatBST.node 82222735597083048000 3357403 (NatBST.node
  82150672505486981184 3357403 (NatBST.node 82078610376375674977 331121 (NatBST.node 82078609422951397440 873179 (NatBST.node 82078609422615853120 873179 (NatBST.node 82026674133484463730 683980 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 82078609427590297664 3285674 NatBST.empty NatBST.empty)) (NatBST.node 82150672368527222881 863855 (NatBST.node 82150672213304424512 495365 (NatBST.node 82078610659902252608 331121 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 82150672505411483712 1275263 NatBST.empty NatBST.empty))) (NatBST.node 82168467015572154482 683980 (NatBST.node 82153073843110688848 943601 (NatBST.node 82153069298977093712 664386 (NatBST.node 82150676908307937344 217279
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 82153148609976875088 2461853 NatBST.empty NatBST.empty)) (NatBST.node 82222734205455972416 1275263 (NatBST.node 82173121097154721312 322244 NatBST.empty NatBST.empty) (NatBST.node
  82222735304967600192 495365 NatBST.empty NatBST.empty)))) (NatBST.node 83231601167672289376 565298 (NatBST.node 82294798680098093120 5876203 (NatBST.node 82225211701572941904 2461853 (NatBST.node 82225136788686780496 664386 (NatBST.node
  82225131291128641616 943601 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 82240524458758026784 322244 NatBST.empty NatBST.empty)) (NatBST.node 83182067344534972034 362705 (NatBST.node 83159540545414276738 343818 (NatBST.node
  83159539175319410784 557103 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 83231601167596796512 764784 NatBST.empty NatBST.empty))) (NatBST.node 83375726233971619904 283172 (NatBST.node 83303664525337720896 283172 (NatBST.node
  83303664397043132529 343818 (NatBST.node 83303663160092272736 557103 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 83323930595366578306 362705 NatBST.empty NatBST.empty)) (NatBST.node 83447789170478561344 512835 (NatBST.node
  83447788070966933568 512835 NatBST.empty NatBST.empty) (NatBST.node 83447790407429142592 9036600 NatBST.empty NatBST.empty))))))) (NatBST.node 159774487946508383808 1108417 (NatBST.node 120361314968041977392 382703 (NatBST.node
  119061875842385487441 521828 (NatBST.node 117908954337836540976 1147278 (NatBST.node 85753770900165507680 354486 (NatBST.node 84456655037671160416 479943 (NatBST.node 83450266657939011664 3641303 (NatBST.node 83450190654197741648 464307
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 84528717030091143776 479943 NatBST.empty NatBST.empty)) (NatBST.node 117836896743740683264 1272449 (NatBST.node 117836896743740678656 2177414 (NatBST.node 117834433837694456880 541808
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 117906491431732388912 826575 NatBST.empty NatBST.empty))) (NatBST.node 118050607719386981424 2177414 (NatBST.node 117981012881071416368 826575 (NatBST.node 117978549025837425712
  1147278 (NatBST.node 117908954337845720064 1893351 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 117981013031395275776 1893351 NatBST.empty NatBST.empty)) (NatBST.node 118071085023942685696 1272449 (NatBST.node
  118068622117896463408 541808 NatBST.empty NatBST.empty) (NatBST.node 118989818248356471857 1220756 NatBST.empty NatBST.empty)))) (NatBST.node 119206000926133069393 1220756 (NatBST.node 119133933437027362385 885249 (NatBST.node
  119133933436481320496 1724143 (NatBST.node 119131470530377168432 551013 (NatBST.node 119061875989018321969 885249 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 119133933436556817968 2504859 NatBST.empty NatBST.empty)) (NatBST.node
  119205991979716195888 1370399 (NatBST.node 119203528124482205232 1370399 (NatBST.node 119136335869397181489 521828 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 119205992130106373680 2494909 NatBST.empty NatBST.empty)))
  (NatBST.node 120217269200059377250 468893 (NatBST.node 119296064122653783600 2504859 (NatBST.node 119293601216541242928 551013 (NatBST.node 119275586818031760944 1724143 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  120142739903824307810 801483 NatBST.empty NatBST.empty)) (NatBST.node 120286855092504127073 468893 (NatBST.node 120286855087663117872 913586 NatBST.empty NatBST.empty) (NatBST.node 120358912535681070640 382703 NatBST.empty
  NatBST.empty))))) (NatBST.node 121725546252347389488 1493513 (NatBST.node 121298203483609802899 646516 (NatBST.node 120430980024786777648 913586 (NatBST.node 120430971078436468272 2005604 (NatBST.node 120428507223202477616 983756
  (NatBST.node 120361394132888348257 801483 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 120430972315387049520 4927006 NatBST.empty NatBST.empty)) (NatBST.node 120521044307934459440 4927006 (NatBST.node 120518580315261515312 983756
  (NatBST.node 120500565916752033328 2005604 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 121280334215803049568 700848 NatBST.empty NatBST.empty))) (NatBST.node 121516787494521955953 646516 (NatBST.node 121442248298713364016 367105
  (NatBST.node 121424458200039040608 986581 (NatBST.node 121352396207887492704 986581 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 121496521291635107424 700848 NatBST.empty NatBST.empty)) (NatBST.node 121586373382125418032 367105
  (NatBST.node 121586294067030668848 513233 NatBST.empty NatBST.empty) (NatBST.node 121655959269795444272 513233 NatBST.empty NatBST.empty)))) (NatBST.node 157180413461488739392 963175 (NatBST.node 122721575157070575712 635346 (NatBST.node
  122577450073322960992 635346 (NatBST.node 121763826849180038704 5548412 (NatBST.node 121743560650856871472 1493513 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 122649512065474508896 928895 NatBST.empty NatBST.empty)) (NatBST.node
  125171684124967581792 974805 (NatBST.node 123946629022581536864 713325 (NatBST.node 123874565930985470048 713325 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 157108355867450807360 801484 NatBST.empty NatBST.empty))) (NatBST.node
  158477450154238555712 887213 (NatBST.node 157414601741690741824 801484 (NatBST.node 157324529749143331904 963175 (NatBST.node 157252471055593776192 1021837 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 158405392560133518912 657725
  NatBST.empty NatBST.empty)) (NatBST.node 158639580840335521344 657725 (NatBST.node 158549508847788111424 887213 NatBST.empty NatBST.empty) (NatBST.node 159702429252958828096 705265 NatBST.empty NatBST.empty)))))) (NatBST.node
  371407509686109893632 934324 (NatBST.node 332061663098726003712 1453209 (NatBST.node 332061660762188297216 1079617 (NatBST.node 332061660762121179648 565809 (NatBST.node 161089540274651149888 1300818 (NatBST.node 160999468282103739968
  1300818 (NatBST.node 159864559939055793728 705265 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 162334785571619092032 4219115 NatBST.empty NatBST.empty)) (NatBST.node 332061660762130129953 602720 (NatBST.node 332061660762121188352
  587568 (NatBST.node 332061660762121183744 1107861 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332061660762188292608 1038878 NatBST.empty NatBST.empty))) (NatBST.node 332061661055329002545 820352 (NatBST.node
  332061660908762985472 566815 (NatBST.node 332061660908754052129 962311 (NatBST.node 332061660762263794688 708675 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332061660912991118914 504447 NatBST.empty NatBST.empty)) (NatBST.node
  332061661861699924992 1048012 (NatBST.node 332061661861699920384 1038878 NatBST.empty NatBST.empty) (NatBST.node 332061661861775422464 1445630 NatBST.empty NatBST.empty)))) (NatBST.node 332066464679091532800 639478 (NatBST.node
  332064132615188260418 1074853 (NatBST.node 332064063195103917056 830050 (NatBST.node 332064063195094983713 962311 (NatBST.node 332064062242158044193 1014564 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332064063341467808768
  625119 NatBST.empty NatBST.empty)) (NatBST.node 332064202988169767011 534614 (NatBST.node 332064132761763210834 872434 (NatBST.node 332064132615206122496 421368 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332066464528499237937
  1074853 NatBST.empty NatBST.empty))) (NatBST.node 332079676260284904448 1445630 (NatBST.node 332079676260209402368 1107861 (NatBST.node 332068866016781820993 967285 (NatBST.node 332066604468206610018 789683 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 332079676260209406976 1079617 NatBST.empty NatBST.empty)) (NatBST.node 332099943695558652928 6701166 (NatBST.node 332079677497235485696 1602057 NatBST.empty NatBST.empty) (NatBST.node 371407509539812566049
  1014564 NatBST.empty NatBST.empty))))) (NatBST.node 410766568949635900465 504447 (NatBST.node 372560501705824809984 625843 (NatBST.node 371423122751290881024 625119 (NatBST.node 371423122604918055969 602720 (NatBST.node
  371409911019505214513 887572 (NatBST.node 371407578959905842754 887572 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 371423122604926989312 566815 NatBST.empty NatBST.empty)) (NatBST.node 372560501413154661954 820352 (NatBST.node
  372560500615382607442 695867 (NatBST.node 371425520777292690432 1641647 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 372560501413172524032 639478 NatBST.empty NatBST.empty))) (NatBST.node 373713492342176543744 706487 (NatBST.node
  372565304234841499234 884259 (NatBST.node 372562902897160139776 608323 (NatBST.node 372562902746558916178 872434 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 373713492342149752931 967285 NatBST.empty NatBST.empty)) (NatBST.node
  373715964195168102531 642832 (NatBST.node 373713492488724703347 884259 NatBST.empty NatBST.empty) (NatBST.node 374866484219738368644 635324 NatBST.empty NatBST.empty)))) (NatBST.node 450112553122068984832 706487 (NatBST.node
  413059341265812370432 603415 (NatBST.node 411906349241859860066 695867 (NatBST.node 410769036404387230720 625843 (NatBST.node 410766569100228195328 421368 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 413059340964627785314 789683
  NatBST.empty NatBST.empty)) (NatBST.node 415365323922138785939 509018 (NatBST.node 413061742452910368370 642832 NatBST.empty NatBST.empty) (NatBST.node 450110015449232073793 534614 NatBST.empty NatBST.empty))) (NatBST.node
  627227581439637730304 708675 (NatBST.node 627227581439562228224 565809 (NatBST.node 489456069839817040977 635324 (NatBST.node 453558180825857566338 509018 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 627227581439562232832 587568
  NatBST.empty NatBST.empty)) (NatBST.node 627247848874911478784 6701166 (NatBST.node 627227582676588311552 1453209 NatBST.empty NatBST.empty) (NatBST.node 959289242201683407872 6507971 NatBST.empty NatBST.empty))))))))))

def consLamBST_2_7_N : NatBST Nat :=
  (NatBST.node 40498907198415464017 8066 (NatBST.node 39201723991111039040 5479 (NatBST.node 2542226124089409 4561 (NatBST.node 2392825082696736 2773 (NatBST.node 292947502112 7462 (NatBST.node 146037802016 449 (NatBST.node 75506176 3448
  (NatBST.node 8651280 524 (NatBST.node 8704 1686 (NatBST.node 4608 1686 (NatBST.node 0 603 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 13312 2079 NatBST.empty NatBST.empty)) (NatBST.node 9238032 1181 (NatBST.node 8954896 1150
  (NatBST.node 8934416 1150 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 75502080 2383 NatBST.empty NatBST.empty))) (NatBST.node 218117120 2981 (NatBST.node 142615040 2383 (NatBST.node 84452385 8471 (NatBST.node 75510784 7105
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 142619648 7105 NatBST.empty NatBST.empty)) (NatBST.node 141742580224 2068 (NatBST.node 141742576128 2068 NatBST.empty NatBST.empty) (NatBST.node 141742584832 2454 NatBST.empty
  NatBST.empty)))) (NatBST.node 150601487904 1519 (NatBST.node 146381480448 3714 (NatBST.node 146046776864 1683 (NatBST.node 146046493728 1997 (NatBST.node 146046473248 1997 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 146372826128
  2113 NatBST.empty NatBST.empty)) (NatBST.node 146708374544 2113 (NatBST.node 146641265680 3714 (NatBST.node 146381485056 6925 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 146717029376 6925 NatBST.empty NatBST.empty)))
  (NatBST.node 151271781904 4228 (NatBST.node 150945441329 4619 (NatBST.node 150869943840 1519 (NatBST.node 150685393969 4619 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 151204673040 4228 NatBST.empty NatBST.empty)) (NatBST.node
  155433629728 1234 (NatBST.node 151347279376 2099 NatBST.empty NatBST.empty) (NatBST.node 292679062560 2678 NatBST.empty NatBST.empty))))) (NatBST.node 3573630907392 5781 (NatBST.node 1237093200896 7552 (NatBST.node 1237026083328 4794
  (NatBST.node 297846453792 7800 (NatBST.node 297510909472 7800 (NatBST.node 293283046432 2678 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 302485354016 2825 NatBST.empty NatBST.empty)) (NatBST.node 1237035033633 7963 (NatBST.node
  1237026092032 8818 (NatBST.node 1237026087424 7435 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 1237093196288 7435 NatBST.empty NatBST.empty))) (NatBST.node 1530233906225 19253 (NatBST.node 1383667889152 12105 (NatBST.node
  1383658955809 7963 (NatBST.node 1237168698368 14567 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 1387896022594 19253 NatBST.empty NatBST.empty)) (NatBST.node 2336604828672 8818 (NatBST.node 2336604824064 4794 NatBST.empty
  NatBST.empty) (NatBST.node 2336680326144 14567 NatBST.empty NatBST.empty)))) (NatBST.node 2322310434403328 25723 (NatBST.node 2322310367285760 7184 (NatBST.node 2322310300738576 3437 (NatBST.node 2322310300718096 3437 (NatBST.node
  2322310300434960 2463 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2322310301021712 3678 NatBST.empty NatBST.empty)) (NatBST.node 2322310376236065 35043 (NatBST.node 2322310367294464 25723 (NatBST.node 2322310367289856 5822
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2322310434398720 7184 NatBST.empty NatBST.empty))) (NatBST.node 2392683348493360 1048 (NatBST.node 2392683348238848 3142 (NatBST.node 2392683348234752 3142 (NatBST.node
  2322310509900800 9083 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2392683348243456 4212 NatBST.empty NatBST.empty)) (NatBST.node 2392688180635184 1571 (NatBST.node 2392687912179248 1571 NatBST.empty NatBST.empty) (NatBST.node
  2392692744321072 986 NatBST.empty NatBST.empty)))))) (NatBST.node 2463340727903280 7565 (NatBST.node 2398172383294464 7517 (NatBST.node 2392829981402689 7774 (NatBST.node 2392825417708544 22304 (NatBST.node 2392825408787488 2921
  (NatBST.node 2392825083000352 2508 (NatBST.node 2392825082717216 2773 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2392825417703936 11130 NatBST.empty NatBST.empty)) (NatBST.node 2392825753252864 22304 (NatBST.node
  2392825744335904 2921 (NatBST.node 2392825677227040 11130 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2392829721617457 7774 NatBST.empty NatBST.empty))) (NatBST.node 2397081998468112 7187 (NatBST.node 2392830383240736 2794
  (NatBST.node 2392830307743264 6906 (NatBST.node 2392830240634400 6906 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2397081730028560 5742 NatBST.empty NatBST.empty)) (NatBST.node 2398172374635536 3358 (NatBST.node 2397086561875472
  7661 NatBST.empty NatBST.empty) (NatBST.node 2398172383289856 11908 NatBST.empty NatBST.empty)))) (NatBST.node 2402717062669345 31616 (NatBST.node 2401480112088080 5742 (NatBST.node 2398314175673344 28161 (NatBST.node 2398314175668736
  14734 (NatBST.node 2398314117506081 31616 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2398314251170816 20222 NatBST.empty NatBST.empty)) (NatBST.node 2402570488259600 11908 (NatBST.node 2402570421150736 14734 (NatBST.node
  2401484675495440 7661 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2402570496914432 28161 NatBST.empty NatBST.empty))) (NatBST.node 2463056396309552 3140 (NatBST.node 2403811809309696 20222 (NatBST.node 2403670008542208 7517
  (NatBST.node 2403669999887376 3358 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2463056379250224 1262 NatBST.empty NatBST.empty)) (NatBST.node 2463056396613168 2144 (NatBST.node 2463056396330032 3140 NatBST.empty NatBST.empty)
  (NatBST.node 2463340459463728 6219 NatBST.empty NatBST.empty))))) (NatBST.node 2471999381710384 8651 (NatBST.node 2467601343849504 8651 (NatBST.node 2467454760523296 3291 (NatBST.node 2463345626854960 13806 (NatBST.node 2463345291310640
  13806 (NatBST.node 2463341063447600 6219 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2463350265755184 4743 NatBST.empty NatBST.empty)) (NatBST.node 2467455046821441 2701 (NatBST.node 2467454777832448 14680 (NatBST.node
  2467454777827840 8564 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2467601066759728 3164 NatBST.empty NatBST.empty))) (NatBST.node 2468829494801408 9728 (NatBST.node 2468691997402706 18414 (NatBST.node 2468541136413745 7685
  (NatBST.node 2467605907256864 8590 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2468829485605937 8822 NatBST.empty NatBST.empty)) (NatBST.node 2471853142582816 3291 (NatBST.node 2471853075473952 8564 NatBST.empty NatBST.empty)
  (NatBST.node 2471853159887872 14680 NatBST.empty NatBST.empty)))) (NatBST.node 2477337354450448 12031 (NatBST.node 2473090110747648 9728 (NatBST.node 2472939174536753 8822 (NatBST.node 2472004289312288 8590 (NatBST.node 2471999717254704
  3164 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2473090093164081 7685 NatBST.empty NatBST.empty)) (NatBST.node 2477337211844112 5392 (NatBST.node 2476251541681680 5165 (NatBST.node 2473236668114497 18414 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 2477337278952976 7489 NatBST.empty NatBST.empty))) (NatBST.node 2537827733624880 2894 (NatBST.node 2478436866078224 12031 (NatBST.node 2478436790580752 5392 (NatBST.node 2477483853641232 9937
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2479673816659472 2942 NatBST.empty NatBST.empty)) (NatBST.node 2539344804996161 9537 (NatBST.node 2537827825919041 4561 NatBST.empty NatBST.empty) (NatBST.node 2542226048591920 2894
  NatBST.empty NatBST.empty))))))) (NatBST.node 20269771954074624 37204 (NatBST.node 4879916290029088 28848 (NatBST.node 4795253760991744 14578 (NatBST.node 4785371243370048 6100 (NatBST.node 2546770735806512 4443 (NatBST.node
  2546624496678944 4310 (NatBST.node 2546624429570080 4310 (NatBST.node 2543463074670674 9537 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 2546624572176416 2614 NatBST.empty NatBST.empty)) (NatBST.node 2616997402966576 1601
  (NatBST.node 2546775710251056 2489 (NatBST.node 2546771071350832 4443 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4785366679684160 2966 NatBST.empty NatBST.empty))) (NatBST.node 4789769893066272 9180 (NatBST.node
  4789765061219360 7993 (NatBST.node 4785376075511872 4019 (NatBST.node 4785371511825984 6100 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4789765329658912 29496 NatBST.empty NatBST.empty)) (NatBST.node 4794168006686240 9180
  (NatBST.node 4794163443278880 7993 NatBST.empty NatBST.empty) (NatBST.node 4795107732100128 6516 NatBST.empty NatBST.empty)))) (NatBST.node 4868934872872480 5472 (NatBST.node 4803903892235296 14578 (NatBST.node 4799651865699360 30604
  (NatBST.node 4799505778615328 30604 (NatBST.node 4795253760996352 23064 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4799651874616320 13397 NatBST.empty NatBST.empty)) (NatBST.node 4860138378012241 15156 (NatBST.node
  4805149432755200 23064 (NatBST.node 4805003403863072 6516 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4865622514115633 12023 NatBST.empty NatBST.empty))) (NatBST.node 4874418731890208 28848 (NatBST.node 4874272569308704 15232
  (NatBST.node 4870167184548913 10177 (NatBST.node 4870020551976513 10177 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4874418656392736 11893 NatBST.empty NatBST.empty)) (NatBST.node 4878670682928672 11893 (NatBST.node
  4874423497139777 12023 NatBST.empty NatBST.empty) (NatBST.node 4879770194556448 15232 NatBST.empty NatBST.empty))))) (NatBST.node 7275756355597872 34557 (NatBST.node 4955774011323936 5684 (NatBST.node 4944933975520800 9573 (NatBST.node
  4939307778319936 18111 (NatBST.node 4936142119282274 12935 (NatBST.node 4934909463369280 5799 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4943706160375360 5799 NatBST.empty NatBST.empty)) (NatBST.node 4953437549114912 12333
  (NatBST.node 4949190296761888 9573 (NatBST.node 4944943111235153 12935 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 4954537060742688 12333 NatBST.empty NatBST.empty))) (NatBST.node 7196591451284528 23883 (NatBST.node
  5093248944060480 4224 (NatBST.node 5018477514471488 14684 (NatBST.node 5014079132416064 14684 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 7192193404769328 8802 NatBST.empty NatBST.empty)) (NatBST.node 7206487123043376 8802
  (NatBST.node 7200989564904496 23883 NatBST.empty NatBST.empty) (NatBST.node 7271358241977904 12674 NatBST.empty NatBST.empty)))) (NatBST.node 20267435416368128 16854 (NatBST.node 20267435349250560 12651 (NatBST.node 7356020779922992 20612
  (NatBST.node 7350523221784112 20612 (NatBST.node 7281253913736752 12674 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 7432024521193008 8453 NatBST.empty NatBST.empty)) (NatBST.node 20267435358200865 18298 (NatBST.node
  20267435349259264 13545 (NatBST.node 20267435349254656 26535 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 20267435416363520 31000 NatBST.empty NatBST.empty))) (NatBST.node 20267728557073457 25530 (NatBST.node 20267581991056384
  9914 (NatBST.node 20267581982123041 31062 (NatBST.node 20267435491865600 17915 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 20267586219189826 19801 NatBST.empty NatBST.empty)) (NatBST.node 20268534927995904 16854 (NatBST.node
  20268534927991296 26535 NatBST.empty NatBST.empty) (NatBST.node 20268535003493376 18219 NatBST.empty NatBST.empty)))))) (NatBST.node 38048731976017442848 13722 (NatBST.node 38048731962326393344 19660 (NatBST.node 25071352319603712 19481
  (NatBST.node 22739288416331330 25530 (NatBST.node 22669868331987968 9914 (NatBST.node 22669868323054625 18298 (NatBST.node 22668915386115105 27159 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 22670014695879680 18889 NatBST.empty
  NatBST.empty)) (NatBST.node 22809661397837923 56507 (NatBST.node 22739434991281746 46044 (NatBST.node 22739288434193408 19481 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 25071201727308849 19801 NatBST.empty NatBST.empty)))
  (NatBST.node 38282933512975360 17915 (NatBST.node 38282933437473280 12651 (NatBST.node 27472690009891905 56507 (NatBST.node 25211141434680930 51055 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38282933437477888 13545 NatBST.empty
  NatBST.empty)) (NatBST.node 58550368786723840 12468 (NatBST.node 38284170463556608 37204 NatBST.empty NatBST.empty) (NatBST.node 38048731962326389248 19660 NatBST.empty NatBST.empty)))) (NatBST.node 38048731967292187664 28216 (NatBST.node
  38048731966630589984 19970 (NatBST.node 38048731966630286368 26968 (NatBST.node 38048731966621615136 4003 (NatBST.node 38048731962326397952 21897 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38048731966630306848 26968
  NatBST.empty NatBST.empty)) (NatBST.node 38048731966965298176 80391 (NatBST.node 38048731966965293568 19173 (NatBST.node 38048731966956639248 28216 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38048731967225078800 19173
  NatBST.empty NatBST.empty))) (NatBST.node 38048731971529254449 52759 (NatBST.node 38048731971269207089 52759 (NatBST.node 38048731971185301024 18477 (NatBST.node 38048731967300842496 80391 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 38048731971453756960 18477 NatBST.empty NatBST.empty)) (NatBST.node 38048731971855595024 49871 (NatBST.node 38048731971788486160 49871 NatBST.empty NatBST.empty) (NatBST.node 38048731971931092496 27665 NatBST.empty
  NatBST.empty))))) (NatBST.node 38048734157188641792 100074 (NatBST.node 38048733057618846753 96923 (NatBST.node 38048732118430266912 105601 (NatBST.node 38048732113866859552 30960 (NatBST.node 38048732113531315232 83564 (NatBST.node
  38048732113262875680 30960 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38048732118094722592 105601 NatBST.empty NatBST.empty)) (NatBST.node 38048733057609900544 39809 (NatBST.node 38048733057609896448 59669 (NatBST.node
  38048732123069167136 32500 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38048733057609905152 100074 NatBST.empty NatBST.empty))) (NatBST.node 38048733204251702272 161387 (NatBST.node 38048733057752511488 200850 (NatBST.node
  38048733057677014016 87893 (NatBST.node 38048733057677009408 39809 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 38048733204242768929 96923 NatBST.empty NatBST.empty)) (NatBST.node 38048733350817719345 231399 (NatBST.node
  38048733208479835714 231399 NatBST.empty NatBST.empty) (NatBST.node 38048734157188637184 59669 NatBST.empty NatBST.empty)))) (NatBST.node 39201723977545294336 26460 (NatBST.node 39201723845081314832 14081 (NatBST.node 39201723840249467920
  12599 (NatBST.node 38048735394214720512 72014 (NatBST.node 38048734157264139264 200850 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201723840517907472 12599 NatBST.empty NatBST.empty)) (NatBST.node 39201723977478190080 120405
  (NatBST.node 39201723977478185472 18094 (NatBST.node 39201723977478181376 26460 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201723977487131681 166589 NatBST.empty NatBST.empty))) (NatBST.node 39201723981715218944 19362
  (NatBST.node 39201723981715211328 2840 (NatBST.node 39201723977620796416 37998 (NatBST.node 39201723977545298944 120405 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201723981715214848 19362 NatBST.empty NatBST.empty))
  (NatBST.node 39201723986278897216 9448 (NatBST.node 39201723981715223552 28988 NatBST.empty NatBST.empty) (NatBST.node 39201723986547353152 9448 NatBST.empty NatBST.empty)))))))) (NatBST.node 39366116213040358433 65340 (NatBST.node
  39204125329480234528 50900 (NatBST.node 39204046154903335936 115923 (NatBST.node 39201803151509300784 4997 (NatBST.node 39201794354763593264 3427 (NatBST.node 39201732778478806048 23662 (NatBST.node 39201728384928593440 45480 (NatBST.node
  39201728380365186080 53975 (NatBST.node 39201728380096746528 23662 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201732778143523856 53975 NatBST.empty NatBST.empty)) (NatBST.node 39201794354763289648 4726 (NatBST.node
  39201794213020698176 1546 (NatBST.node 39201732783042213408 45480 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201794354763310128 4726 NatBST.empty NatBST.empty))) (NatBST.node 39201798753413539409 11454 (NatBST.node
  39201798753144807936 13480 (NatBST.node 39201798753127241264 4997 (NatBST.node 39201798748506445360 6064 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201798753144812544 38770 NatBST.empty NatBST.empty)) (NatBST.node
  39201803151191877185 11454 (NatBST.node 39201803146552976944 6064 NatBST.empty NatBST.empty) (NatBST.node 39201803151442191920 13480 NatBST.empty NatBST.empty)))) (NatBST.node 39201877922796288048 6132 (NatBST.node 39201868984375072832
  2714 (NatBST.node 39201807545269761552 67383 (NatBST.node 39201807544934217232 67383 (NatBST.node 39201803151526867968 38770 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201807549908399648 18483 NatBST.empty NatBST.empty))
  (NatBST.node 39201873524490807377 6663 (NatBST.node 39201873382690039872 2714 (NatBST.node 39201869126192899137 6663 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39201877913343948848 4582 NatBST.empty NatBST.empty))) (NatBST.node
  39204046154568344608 22059 (NatBST.node 39201948154044414528 1266 (NatBST.node 39201877922938894384 3627 (NatBST.node 39201877922863396912 6132 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204046154568324128 22059 NatBST.empty
  NatBST.empty)) (NatBST.node 39204046154894414880 24957 (NatBST.node 39204046154568627744 22063 NatBST.empty NatBST.empty) (NatBST.node 39204046154903331328 28459 NatBST.empty NatBST.empty))))) (NatBST.node 39204056042253591585 178645
  (NatBST.node 39204051497574212096 28998 (NatBST.node 39204046159467030081 57240 (NatBST.node 39204046155238880256 115923 (NatBST.node 39204046155229963296 24957 (NatBST.node 39204046155162854432 28459 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 39204046159207244849 57240 NatBST.empty NatBST.empty)) (NatBST.node 39204046159868868128 27215 (NatBST.node 39204046159793370656 44528 (NatBST.node 39204046159726261792 44528 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 39204051497565295648 13198 NatBST.empty NatBST.empty))) (NatBST.node 39204051643736798208 174608 (NatBST.node 39204051643661296128 108799 (NatBST.node 39204051643603133473 178645 (NatBST.node
  39204051497574216704 52423 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204051643661300736 169911 NatBST.empty NatBST.empty)) (NatBST.node 39204055895678919712 28998 (NatBST.node 39204055895611810848 108799 NatBST.empty
  NatBST.empty) (NatBST.node 39204055895687836672 169911 NatBST.empty NatBST.empty)))) (NatBST.node 39204120926257419840 8538 (NatBST.node 39204116670213530672 15286 (NatBST.node 39204057141294937088 174608 (NatBST.node 39204056995199464448
  52423 (NatBST.node 39204056995190547488 13198 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204116669945091120 17162 NatBST.empty NatBST.empty)) (NatBST.node 39204116675112482352 51548 (NatBST.node 39204116674776938032 51548
  (NatBST.node 39204116670549074992 17162 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204116679751382576 15346 NatBST.empty NatBST.empty))) (NatBST.node 39204122158971233329 59669 (NatBST.node 39204121866327335985 15686
  (NatBST.node 39204120931098179104 50900 (NatBST.node 39204120926534771744 52573 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204122017188324946 78753 NatBST.empty NatBST.empty)) (NatBST.node 39204125324572370496 52573
  (NatBST.node 39204122158980428800 65944 NatBST.empty NatBST.empty) (NatBST.node 39204125324907914816 8538 NatBST.empty NatBST.empty)))))) (NatBST.node 39291656186028630528 28194 (NatBST.node 39273787064787940352 29839 (NatBST.node
  39204131762056738336 45633 (NatBST.node 39204130662402504224 23088 (NatBST.node 39204126415301669888 65944 (NatBST.node 39204126415283824193 15686 (NatBST.node 39204126264365196865 59669 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39204126561858774609 78753 NatBST.empty NatBST.empty)) (NatBST.node 39204130809044301344 70477 (NatBST.node 39204130662545110560 45633 (NatBST.node 39204130662469613088 15413 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39204131761981240864 23088 NatBST.empty NatBST.empty))) (NatBST.node 39204200096262010944 13027 (NatBST.node 39204196788265330786 29327 (NatBST.node 39204192674290623553 29327 (NatBST.node 39204132999007319584 12485
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39204200095926466624 13027 NatBST.empty NatBST.empty)) (NatBST.node 39273786923054011408 10038 (NatBST.node 39204200100900911168 6978 NatBST.empty NatBST.empty) (NatBST.node
  39273787064787935744 59343 NatBST.empty NatBST.empty)))) (NatBST.node 39273866229759096336 43715 (NatBST.node 39273857433541059633 56394 (NatBST.node 39273791462901560320 151084 (NatBST.node 39273791462892905488 56873 (NatBST.node
  39273791321100526608 56873 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39273856205439899168 12489 NatBST.empty NatBST.empty)) (NatBST.node 39273866087891219984 11464 (NatBST.node 39273861831579182641 81499 (NatBST.node
  39273860603754849824 33831 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39273866229683598864 53574 NatBST.empty NatBST.empty))) (NatBST.node 39276263164973954592 59362 (NatBST.node 39276188398183261216 170211 (NatBST.node
  39276184000136746016 17051 (NatBST.node 39273935375108945952 22390 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39276192796296881184 61099 NatBST.empty NatBST.empty)) (NatBST.node 39276342329953760800 50742 (NatBST.node
  39276267563087574560 129951 NatBST.empty NatBST.empty) (NatBST.node 39291656186019976208 8797 NatBST.empty NatBST.empty))))) (NatBST.node 39345918197859886624 12489 (NatBST.node 39293979454156579328 106909 (NatBST.node
  39291656327896511488 26817 (NatBST.node 39291656327821009408 125576 (NatBST.node 39291656327762846753 65340 (NatBST.node 39291656186028635136 13128 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39291656327821014016 55728
  NatBST.empty NatBST.empty)) (NatBST.node 39293978505447777858 124283 (NatBST.node 39293978501219644416 70048 (NatBST.node 39293978501210711073 183623 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39293978647785661489 277408
  NatBST.empty NatBST.empty))) (NatBST.node 39345850014717191184 10038 (NatBST.node 39293980691182662656 104435 (NatBST.node 39293979454232081408 111712 (NatBST.node 39293979454156583936 159014 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39345848915205563408 59343 NatBST.empty NatBST.empty)) (NatBST.node 39345913799486481424 33831 (NatBST.node 39345850156451116032 29839 NatBST.empty NatBST.empty) (NatBST.node 39345915174202909745 81499 NatBST.empty
  NatBST.empty)))) (NatBST.node 39348326256637130272 59362 (NatBST.node 39345992969213982752 22390 (NatBST.node 39345924781507884560 11464 (NatBST.node 39345923681996256784 53574 (NatBST.node 39345919434810467889 56394 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 39345924923308652048 43715 NatBST.empty NatBST.empty)) (NatBST.node 39348251489846436896 17051 (NatBST.node 39348245996583003168 170211 (NatBST.node 39348241598469645328 61099 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 39348320763373696544 129951 NatBST.empty NatBST.empty))) (NatBST.node 39363713926699426849 183623 (NatBST.node 39363713780125017104 125576 (NatBST.node 39363713780057908240 106909 (NatBST.node
  39348401023503316512 50742 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 39363713780133671936 159014 NatBST.empty NatBST.empty)) (NatBST.node 39363714879645299712 55728 (NatBST.node 39363714879636644880 28194 NatBST.empty
  NatBST.empty) (NatBST.node 39363715021446067200 111712 NatBST.empty NatBST.empty))))))) (NatBST.node 40359449253294909009 68361 (NatBST.node 40357108401235842640 7506 (NatBST.node 40354715997135713280 116951 (NatBST.node
  40354715717635683328 30962 (NatBST.node 39381729278154781696 13128 (NatBST.node 39368517688169882673 124283 (NatBST.node 39366185633133635138 277408 (NatBST.node 39366116354774561792 70048 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 39381729278146126864 8797 NatBST.empty NatBST.empty)) (NatBST.node 40354715717635674624 22059 (NatBST.node 39384052683730072576 104435 (NatBST.node 39381729419955549184 26817 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40354715717635678720 22059 NatBST.empty NatBST.empty))) (NatBST.node 40354715864201700384 12021 (NatBST.node 40354715722736793664 1919 (NatBST.node 40354715718173107776 3355 (NatBST.node 40354715717904651840 3355 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 40354715863933260832 12021 NatBST.empty NatBST.empty)) (NatBST.node 40354715997126530096 12748 (NatBST.node 40354715868765107744 11185 NatBST.empty NatBST.empty) (NatBST.node 40354715997135708672
  26680 NatBST.empty NatBST.empty)))) (NatBST.node 40354720404317676592 11897 (NatBST.node 40354716001699145297 23564 (NatBST.node 40354715997471257600 116951 (NatBST.node 40354715997462078512 12748 (NatBST.node 40354715997394969648 26680
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40354716001439622193 23564 NatBST.empty NatBST.empty)) (NatBST.node 40354716002100983344 11629 (NatBST.node 40354716002025485872 20965 (NatBST.node 40354716001958377008 20965
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40354720404040586816 7944 NatBST.empty NatBST.empty))) (NatBST.node 40354799573709633600 7428 (NatBST.node 40354724802691081792 7944 (NatBST.node 40354724802355537472 11897
  (NatBST.node 40354720408881083952 13646 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40354724807263139376 13646 NatBST.empty NatBST.empty)) (NatBST.node 40354799578684078144 4154 (NatBST.node 40354799574045177920 7428
  NatBST.empty NatBST.empty) (NatBST.node 40357038032214558288 3097 NatBST.empty NatBST.empty))))) (NatBST.node 40357262341990266944 7478 (NatBST.node 40357183310095754849 15083 (NatBST.node 40357112941610808880 13778 (NatBST.node
  40357112936778961968 6106 (NatBST.node 40357108406067984464 3261 (NatBST.node 40357108401504298576 7506 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40357112937047401520 54423 NatBST.empty NatBST.empty)) (NatBST.node
  40357117339724428848 13778 (NatBST.node 40357117335161021488 6106 (NatBST.node 40357117334825739296 54423 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40357183172321220160 11288 NatBST.empty NatBST.empty))) (NatBST.node
  40357192101951976992 31680 (NatBST.node 40357187712437196368 7745 (NatBST.node 40357187707874092625 15083 (NatBST.node 40357187570636170816 11288 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40357192101616432672 31680
  NatBST.empty NatBST.empty)) (NatBST.node 40357192110752147024 15329 (NatBST.node 40357192106590615088 4308 NatBST.empty NatBST.empty) (NatBST.node 40357196509134202448 7745 NatBST.empty NatBST.empty)))) (NatBST.node 40359378733690004528
  51225 (NatBST.node 40359370087853728256 51225 (NatBST.node 40357346051917887568 4316 (NatBST.node 40357271280488298576 13829 (NatBST.node 40357266882106243152 13829 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  40359369937529869360 12181 NatBST.empty NatBST.empty)) (NatBST.node 40359374485958173744 60123 (NatBST.node 40359374335576384560 60123 (NatBST.node 40359370087853732864 110882 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  40359374485967352832 69219 NatBST.empty NatBST.empty))) (NatBST.node 40359445001277285425 15919 (NatBST.node 40359440456606852145 68361 (NatBST.node 40359379983525491712 110882 (NatBST.node 40359379833201632304 12181 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 40359444854644450897 15919 NatBST.empty NatBST.empty)) (NatBST.node 40359449252748867120 62555 (NatBST.node 40359449102367077936 14859 NatBST.empty NatBST.empty) (NatBST.node 40359449252824364592
  57038 NatBST.empty NatBST.empty)))))) (NatBST.node 40429180417630286848 73943 (NatBST.node 40426779080006841344 76464 (NatBST.node 40359530603809093168 8974 (NatBST.node 40359519768067995184 17451 (NatBST.node 40359454750382503472 57038
  (NatBST.node 40359454599992325680 14859 (NatBST.node 40359453500480697904 62555 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40359510976212018786 34669 NatBST.empty NatBST.empty)) (NatBST.node 40359528267346884144 29447
  (NatBST.node 40359524020094531120 17451 (NatBST.node 40359519772909004385 34669 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40359529366858511920 29447 NatBST.empty NatBST.empty))) (NatBST.node 40426778796413694976 22212
  (NatBST.node 40426778796396385824 7021 (NatBST.node 40426777860647949872 11672 (NatBST.node 40426777710592275984 34700 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40426778796413690368 27337 NatBST.empty NatBST.empty))
  (NatBST.node 40426779079931339264 70158 (NatBST.node 40426778942979449889 164537 NatBST.empty NatBST.empty) (NatBST.node 40426779079931343872 134256 NatBST.empty NatBST.empty)))) (NatBST.node 40429100024633759280 6131 (NatBST.node
  40426783487122502656 14559 (NatBST.node 40426783194460759617 12152 (NatBST.node 40426782258962900528 20326 (NatBST.node 40426779089008895586 29921 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40426783487104656961 12152
  NatBST.empty NatBST.empty)) (NatBST.node 40426853718360893538 8066 (NatBST.node 40426852481410312273 4348 (NatBST.node 40426787880865396240 36153 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40426857030316996656 10436
  NatBST.empty NatBST.empty))) (NatBST.node 40429175877791396864 60655 (NatBST.node 40429175731753850416 8268 (NatBST.node 40429170393923466784 31413 (NatBST.node 40429104422688924704 78931 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40429175877791392256 25600 NatBST.empty NatBST.empty)) (NatBST.node 40429180275838199377 15304 (NatBST.node 40429180129809015840 60362 NatBST.empty NatBST.empty) (NatBST.node 40429180417621369888 82728 NatBST.empty
  NatBST.empty))))) (NatBST.node 40447049685427824210 75756 (NatBST.node 40431581755320575024 52970 (NatBST.node 40429255184412063264 63929 (NatBST.node 40429250649413920321 43406 (NatBST.node 40429246388269786161 61581 (NatBST.node
  40429184820508632657 25360 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40429254896599709216 14894 NatBST.empty NatBST.empty)) (NatBST.node 40431572817426519616 7797 (NatBST.node 40429259587308516896 16209 (NatBST.node
  40429255184487560736 52560 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40431577215481685040 71083 NatBST.empty NatBST.empty))) (NatBST.node 40444577841505412690 15683 (NatBST.node 40431731288977454640 35301 (NatBST.node
  40431656522111268400 75110 (NatBST.node 40431651982272378416 16332 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40444577690644423729 24339 NatBST.empty NatBST.empty)) (NatBST.node 40444577979002811392 14971 (NatBST.node
  40444577978993615921 66532 NatBST.empty NatBST.empty) (NatBST.node 40446979312397607985 76755 NatBST.empty NatBST.empty)))) (NatBST.node 40498840788547937824 27337 (NatBST.node 40449302442826281984 31765 (NatBST.node 40449302292158489649
  46438 (NatBST.node 40447119916684060787 37226 (NatBST.node 40447049685445948416 17958 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40449302292167685120 40124 NatBST.empty NatBST.empty)) (NatBST.node 40498839853336372784 11672
  (NatBST.node 40498839702743823888 34700 (NatBST.node 40449371858826716770 107059 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40498840788480828960 70158 NatBST.empty NatBST.empty))) (NatBST.node 40498841888076870656 22212
  (NatBST.node 40498841090287232577 29921 (NatBST.node 40498840935122626080 164537 (NatBST.node 40498840788565242880 134256 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40498841888059565600 7021 NatBST.empty NatBST.empty))
  (NatBST.node 40498845337472759312 36153 (NatBST.node 40498842171602908160 76464 NatBST.empty NatBST.empty) (NatBST.node 40498905677141681745 4348 NatBST.empty NatBST.empty))))))))) (NatBST.node 79792819151649403904 18766 (NatBST.node
  41726371853765195824 13669 (NatBST.node 41514767696941561408 29853 (NatBST.node 40570903880228156944 26267 (NatBST.node 40503634809510962752 52970 (NatBST.node 40501242121951913520 25600 (NatBST.node 40501233471829878337 25360
  (NatBST.node 40501162017053746736 6131 (NatBST.node 40501157618940126768 78931 (NatBST.node 40498914624690468912 10436 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40501232386075014688 31413 NatBST.empty NatBST.empty))
  (NatBST.node 40501237869942944768 73943 (NatBST.node 40501237869925377584 60362 (NatBST.node 40501237723838293552 82728 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40501238020795016769 15304 NatBST.empty NatBST.empty)))
  (NatBST.node 40501312787594638880 16209 (NatBST.node 40501308385244505648 43406 (NatBST.node 40501243367501083648 60655 (NatBST.node 40501243221463541296 8268 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40501312641565468225
  61581 NatBST.empty NatBST.empty)) (NatBST.node 40501317988262884896 14894 (NatBST.node 40501316888751257120 63929 NatBST.empty NatBST.empty) (NatBST.node 40501318276083627552 52560 NatBST.empty NatBST.empty)))) (NatBST.node
  40519036768996582961 76755 (NatBST.node 40503794380573521456 35301 (NatBST.node 40503713974423926320 75110 (NatBST.node 40503644705182721600 7797 (NatBST.node 40503639207624582720 71083 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40503719471982065200 16332 NatBST.empty NatBST.empty)) (NatBST.node 40516635435610174464 40124 (NatBST.node 40516635435592590897 66532 (NatBST.node 40516635284673963569 46438 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 40516635582167541313 75756 NatBST.empty NatBST.empty))) (NatBST.node 40521509419786987073 15683 (NatBST.node 40519108086400316416 14971 (NatBST.node 40519108086382732849 24339 (NatBST.node 40519107288610399826 107059
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40519108374489478144 31765 NatBST.empty NatBST.empty)) (NatBST.node 40523910908069570129 37226 (NatBST.node 40521509570387932160 17958 NatBST.empty NatBST.empty) (NatBST.node
  40570902780716529168 26267 NatBST.empty NatBST.empty))))) (NatBST.node 40593496795673032208 33497 (NatBST.node 40588692878769796624 23695 (NatBST.node 40573230592786183696 45980 (NatBST.node 40573220697114424848 45980 (NatBST.node
  40570972067934255136 8614 (NatBST.node 40570905117178738192 7611 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40573225095228044816 68685 NatBST.empty NatBST.empty)) (NatBST.node 40573381359098672672 13156 (NatBST.node
  40573305359652107808 60356 (NatBST.node 40573299862093968928 60356 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40588692878702687760 13254 NatBST.empty NatBST.empty))) (NatBST.node 40588695215307503120 23066 (NatBST.node
  40588693978281424400 23695 (NatBST.node 40588693025344484880 15068 (NatBST.node 40588692878845294096 15229 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40588693978356921872 14559 NatBST.empty NatBST.empty)) (NatBST.node
  40591095458049308176 17274 (NatBST.node 40591095311685416464 15068 NatBST.empty NatBST.empty) (NatBST.node 40591164731787621904 33497 NatBST.empty NatBST.empty)))) (NatBST.node 41507708017052755008 13148 (NatBST.node 41507707595265148992
  5902 (NatBST.node 40606709613816985104 23066 (NatBST.node 40606708376866403856 15229 (NatBST.node 40606708376790906384 13254 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 40626975812140152336 6641 NatBST.empty NatBST.empty))
  (NatBST.node 41507707595290900032 4960 (NatBST.node 41507707595290616896 8011 (NatBST.node 41507707595290596416 8011 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41507708016784315456 10419 NatBST.empty NatBST.empty)))
  (NatBST.node 41514688532104352832 26073 (NatBST.node 41507708021951706688 14187 (NatBST.node 41507708021616162368 14187 (NatBST.node 41507708017388299328 10419 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41507708026590606912
  6308 NatBST.empty NatBST.empty)) (NatBST.node 41514697328264488000 29217 (NatBST.node 41514692930150868032 29217 NatBST.empty NatBST.empty) (NatBST.node 41514702825822626880 26073 NatBST.empty NatBST.empty)))))) (NatBST.node
  41651832817054656577 13224 (NatBST.node 41582172437547066433 13259 (NatBST.node 41579769734276064288 25481 (NatBST.node 41514928363220776512 16820 (NatBST.node 41514846861921367616 32704 (NatBST.node 41514777592613320256 29853
  (NatBST.node 41514772095055181376 17747 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41514852359479506496 32704 NatBST.empty NatBST.empty)) (NatBST.node 41579769587710047232 58474 (NatBST.node 41579769587710042624 24344
  (NatBST.node 41579769587684087856 8388 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41579769733990324288 5267 NatBST.empty NatBST.empty))) (NatBST.node 41579771099857581056 23368 (NatBST.node 41579770820634650210 16861
  (NatBST.node 41579770669773661249 13224 (NatBST.node 41579769738839471648 19757 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41579771099848123457 27892 NatBST.empty NatBST.empty)) (NatBST.node 41582096300344125025 7864
  (NatBST.node 41582017135423019088 5083 NatBST.empty NatBST.empty) (NatBST.node 41582167751151363137 14415 NatBST.empty NatBST.empty)))) (NatBST.node 41604625130169852993 24462 (NatBST.node 41582247204338300448 9421 (NatBST.node
  41582238270756529778 16247 (NatBST.node 41582237042386933840 8870 (NatBST.node 41582176844729837153 9645 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41582241440710534720 23404 NatBST.empty NatBST.empty)) (NatBST.node
  41599971336609883746 18989 (NatBST.node 41597499630175675457 28178 (NatBST.node 41582316212064630848 16553 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41602443043053282930 40070 NatBST.empty NatBST.empty))) (NatBST.node
  41651831726343202880 25481 (NatBST.node 41651831580104075312 8388 (NatBST.node 41651831580036966448 24344 (NatBST.node 41604625285057115136 18459 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41651831580130030592 58474
  NatBST.empty NatBST.empty)) (NatBST.node 41651831731259455008 19757 (NatBST.node 41651831726678747200 5267 NatBST.empty NatBST.empty) (NatBST.node 41651832661841324097 27892 NatBST.empty NatBST.empty))))) (NatBST.node 41723894653916297248
  8555 (NatBST.node 41654304670072727649 16247 (NatBST.node 41654225500336859250 9645 (NatBST.node 41654074729729402960 5083 (NatBST.node 41651832963629606993 16861 (NatBST.node 41651832817080890368 23368 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 41654149496595589217 7864 NatBST.empty NatBST.empty)) (NatBST.node 41654299034739812432 23404 (NatBST.node 41654234150458632273 14415 (NatBST.node 41654229743218763857 13259 NatBST.empty NatBST.empty)
  NatBST.empty) (NatBST.node 41654303433121867856 8870 NatBST.empty NatBST.empty))) (NatBST.node 41672099015404336128 18459 (NatBST.node 41669556944436766802 24462 (NatBST.node 41654378204484614208 16553 (NatBST.node 41654308917266904608
  9421 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41672099015377823826 28178 NatBST.empty NatBST.empty)) (NatBST.node 41674570868396173426 40070 (NatBST.node 41672099161952774242 18989 NatBST.empty NatBST.empty) (NatBST.node
  41723893727974144048 6723 NatBST.empty NatBST.empty)))) (NatBST.node 41726291589273761840 7921 (NatBST.node 41723895753570531360 13684 (NatBST.node 41723894800558094368 23993 (NatBST.node 41723894654058903584 13684 (NatBST.node
  41723894653983406112 12766 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41723895753495033888 8555 NatBST.empty NatBST.empty)) (NatBST.node 41726141120261929008 11177 (NatBST.node 41726136722148309040 11177 (NatBST.node
  41723896990521112608 5288 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41726215887128115248 3530 NatBST.empty NatBST.empty))) (NatBST.node 41726297232994482224 15826 (NatBST.node 41726295987387381808 14070 (NatBST.node
  41726291735436343344 15826 (NatBST.node 41726291735360845872 14070 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 41726297086899009584 7921 NatBST.empty NatBST.empty)) (NatBST.node 41726366507001215024 9405 (NatBST.node
  41726362250679973936 9405 NatBST.empty NatBST.empty) (NatBST.node 41726370754253568048 13669 NatBST.empty NatBST.empty))))))) (NatBST.node 78563045082728510464 27883 (NatBST.node 78403456481272280608 58693 (NatBST.node
  42876885596342073920 4322 (NatBST.node 42732763119774622801 8995 (NatBST.node 41728767839926237248 16544 (NatBST.node 41728693073060051008 17474 (NatBST.node 41728688674946431040 9618 (NatBST.node 41726373090715777072 4411 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 41728698570618189888 9618 NatBST.empty NatBST.empty)) (NatBST.node 42732761465264298560 6802 (NatBST.node 41728849341225646144 5533 (NatBST.node 41728773337484376128 16544 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 42732761465364980817 7520 NatBST.empty NatBST.empty))) (NatBST.node 42825090892966439539 23859 (NatBST.node 42804823457692691025 7520 (NatBST.node 42804823457617193536 6802 (NatBST.node
  42759948127354250321 23859 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 42804824694643272290 8995 NatBST.empty NatBST.empty)) (NatBST.node 42876885450102946352 7175 (NatBST.node 42876885450035837488 7175 NatBST.empty
  NatBST.empty) (NatBST.node 42876885450178443824 4986 NatBST.empty NatBST.empty)))) (NatBST.node 78403447679945286144 49650 (NatBST.node 42879357303120738896 7359 (NatBST.node 42879053832937863760 2231 (NatBST.node 42876885601316518464
  2844 (NatBST.node 42876885596677618240 4322 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 42879352904738683472 7359 NatBST.empty NatBST.empty)) (NatBST.node 78403447679945278528 17471 (NatBST.node 44029877327616343104 2420
  (NatBST.node 42879432074550327888 4347 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78403447679945282048 49650 NatBST.empty NatBST.empty))) (NatBST.node 78403452078326813728 18190 (NatBST.node 78403447684777420352 11660
  (NatBST.node 78403447684508964416 11660 (NatBST.node 78403447679945290752 70733 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78403447689341106240 7779 NatBST.empty NatBST.empty)) (NatBST.node 78403452083158660640 58693
  (NatBST.node 78403452078595253280 161631 NatBST.empty NatBST.empty) (NatBST.node 78403456476708873248 18190 NatBST.empty NatBST.empty))))) (NatBST.node 78475510763018007552 130457 (NatBST.node 78403526849756935168 202488 (NatBST.node
  78403522451374875136 50692 (NatBST.node 78403518052993660464 14315 (NatBST.node 78403518052993377328 16630 (NatBST.node 78403518052993356848 16630 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78403522451357046336 17200
  NatBST.empty NatBST.empty)) (NatBST.node 78403526849671996992 50692 (NatBST.node 78403522451643606609 15060 (NatBST.node 78403522451374879744 202488 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78403526849739105856 17200
  NatBST.empty NatBST.empty))) (NatBST.node 78403601621093201984 25884 (NatBST.node 78403597222720612449 27991 (NatBST.node 78403592824422966337 27991 (NatBST.node 78403531248138466848 16102 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 78403601621026093120 25884 NatBST.empty NatBST.empty)) (NatBST.node 78475510616989111328 12408 (NatBST.node 78403601621168699456 14834 NatBST.empty NatBST.empty) (NatBST.node 78475510763018002944 55349 NatBST.empty
  NatBST.empty)))) (NatBST.node 78547573708652291104 12408 (NatBST.node 78475585529808987713 79392 (NatBST.node 78475515161131627520 360808 (NatBST.node 78475515161122710560 178828 (NatBST.node 78475515015035626528 178828 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 78475581131771126833 73009 NatBST.empty NatBST.empty)) (NatBST.node 78475589927988901408 56829 (NatBST.node 78475589927913403936 68097 (NatBST.node 78475589781826319904 15011 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 78547572609140663328 55349 NatBST.empty NatBST.empty))) (NatBST.node 78547648475442984480 15011 (NatBST.node 78547643128745567809 73009 (NatBST.node 78547638872432976945 79392 (NatBST.node
  78547573854681183232 130457 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78547647375931356704 68097 NatBST.empty NatBST.empty)) (NatBST.node 78563044936699614240 10989 (NatBST.node 78547648621538457120 56829 NatBST.empty
  NatBST.empty) (NatBST.node 78563045082728505856 54700 NatBST.empty NatBST.empty)))))) (NatBST.node 79630833601020175408 79268 (NatBST.node 79556444102270391888 18060 (NatBST.node 78637496167618327552 73997 (NatBST.node
  78635102530737546272 190530 (NatBST.node 78565437620088747008 258465 (NatBST.node 78565437620088742400 132920 (NatBST.node 78565437620030579745 276531 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78565437620164244480 107507
  NatBST.empty NatBST.empty)) (NatBST.node 78637495214672454689 383717 (NatBST.node 78635102676833547264 73997 (NatBST.node 78635102676824630304 270060 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 78637496167609410592 190530
  NatBST.empty NatBST.empty))) (NatBST.node 78709562703778161697 276531 (NatBST.node 78707161224354210848 54700 (NatBST.node 78707160124842583072 132920 (NatBST.node 78637496313713800192 64989 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 78707161370383102976 258465 NatBST.empty NatBST.empty)) (NatBST.node 78725175768892584960 27883 (NatBST.node 78725175622863692832 10989 NatBST.empty NatBST.empty) (NatBST.node 78727568306261210112 107507 NatBST.empty
  NatBST.empty)))) (NatBST.node 79628502787238962786 37133 (NatBST.node 79556448505493206576 65642 (NatBST.node 79556448500585342544 66445 (NatBST.node 79556444107111151152 65642 (NatBST.node 79556444102547743792 66445 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 79556448500920886864 18060 NatBST.empty NatBST.empty)) (NatBST.node 79556523276913883216 9087 (NatBST.node 79556523272274982992 16907 (NatBST.node 79556523271939438672 16907 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 79628501554583049792 9703 NatBST.empty NatBST.empty))) (NatBST.node 79628511579095201312 18408 (NatBST.node 79628507185334462033 64983 (NatBST.node 79628506888395859537 64983 (NatBST.node
  79628505952898000448 42042 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79628507185352569856 80141 NatBST.empty NatBST.empty)) (NatBST.node 79628580724252096576 8944 (NatBST.node 79628577412295993458 18837 NatBST.empty
  NatBST.empty) (NatBST.node 79630829202973660208 9907 NatBST.empty NatBST.empty))))) (NatBST.node 79715966587344299057 77490 (NatBST.node 79700630896645269089 18837 (NatBST.node 79700563547271472704 9703 (NatBST.node 79630912765924488752
  81453 (NatBST.node 79630908367810868784 17577 (NatBST.node 79630837999133795376 250684 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79630987532790674992 35610 NatBST.empty NatBST.empty)) (NatBST.node 79700569026508891168 140541
  (NatBST.node 79700564784222332497 37133 (NatBST.node 79700564628453463616 36226 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79700569031407859232 18408 NatBST.empty NatBST.empty))) (NatBST.node 79702896692683351088 9907
  (NatBST.node 79702886801306559520 250684 (NatBST.node 79700643793299584544 74367 (NatBST.node 79700638318625568832 8944 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79702891199419917360 79268 NatBST.empty NatBST.empty))
  (NatBST.node 79702971459474044464 17577 (NatBST.node 79702965966210610736 81453 NatBST.empty NatBST.empty) (NatBST.node 79703046226340230704 35610 NatBST.empty NatBST.empty)))) (NatBST.node 79772701533424596512 32394 (NatBST.node
  79772626620537906752 150029 (NatBST.node 79718359271270544384 82560 (NatBST.node 79718359271261348913 161604 (NatBST.node 79718359129478440530 89847 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79772626474651629088 31587
  NatBST.empty NatBST.empty)) (NatBST.node 79772628811113838112 9071 (NatBST.node 79772627574163256864 31587 (NatBST.node 79772626766633903136 150029 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79772631018651526720 140541
  NatBST.empty NatBST.empty))) (NatBST.node 79790416723583202304 18766 (NatBST.node 79788024328006149169 80683 (NatBST.node 79788024181373576769 48712 (NatBST.node 79772705785451132448 32394 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 79790416723565356609 80683 NatBST.empty NatBST.empty)) (NatBST.node 79790496034440357458 101335 (NatBST.node 79790416870140307025 101335 NatBST.empty NatBST.empty) (NatBST.node 79792819005620233265 48712 NatBST.empty
  NatBST.empty)))))))) (NatBST.node 83450185156639602768 15453 (NatBST.node 80997680632144868896 70426 (NatBST.node 80853555557515929152 9711 (NatBST.node 79950154867603944992 17528 (NatBST.node 79862476503280268832 48817 (NatBST.node
  79860081775544907296 17528 (NatBST.node 79860081629382325792 15667 (NatBST.node 79844764479000688160 74367 (NatBST.node 79844689712201082432 36226 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79860081775469409824 63527
  NatBST.empty NatBST.empty)) (NatBST.node 79862475266254190112 49857 (NatBST.node 79862474313317250592 81121 (NatBST.node 79860081780310156865 161604 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 79862475266329687584 78560
  NatBST.empty NatBST.empty))) (NatBST.node 79932140322998990368 63527 (NatBST.node 79864955910524528209 89847 (NatBST.node 79862554577138119680 82560 (NatBST.node 79862554431100298817 77490 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 79932139223487362592 49857 NatBST.empty NatBST.empty)) (NatBST.node 79934541802422957600 81121 (NatBST.node 79932140469094463008 78560 NatBST.empty NatBST.empty) (NatBST.node 79950154721508472352 15667 NatBST.empty
  NatBST.empty)))) (NatBST.node 80711916483325212768 34323 (NatBST.node 80709431582080956512 8474 (NatBST.node 80709431577248814688 15042 (NatBST.node 80709431435246175840 8957 (NatBST.node 79952548495827678752 48817 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 80709431577517270624 15042 NatBST.empty NatBST.empty)) (NatBST.node 80711841711971116640 24864 (NatBST.node 80711837313589061216 33526 (NatBST.node 80711832915274110560 24864 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 80711912084943157344 34323 NatBST.empty NatBST.empty))) (NatBST.node 80783825478675113569 18522 (NatBST.node 80781493565373031472 124582 (NatBST.node 80781493565095941696 9711 (NatBST.node
  80711991254754801760 13308 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80781493569936438832 30030 NatBST.empty NatBST.empty)) (NatBST.node 80783904790145431088 20384 (NatBST.node 80783830023345546849 88011 NatBST.empty
  NatBST.empty) (NatBST.node 80853555557180384832 124582 NatBST.empty NatBST.empty))))) (NatBST.node 80925618347868956224 137402 (NatBST.node 80855957990431553072 20384 (NatBST.node 80853561045889099345 17403 (NatBST.node
  80853556647842292224 53305 (NatBST.node 80853556355784513088 15909 (NatBST.node 80853555562087986736 30030 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80853556647842296832 101557 NatBST.empty NatBST.empty)) (NatBST.node
  80855953441457182288 12617 (NatBST.node 80855883223631930961 18522 (NatBST.node 80855878674666792529 88011 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80855957985532585008 58453 NatBST.empty NatBST.empty))) (NatBST.node
  80873682109272450097 66426 (NatBST.node 80871280922443408449 61181 (NatBST.node 80868888242812135010 33394 (NatBST.node 80856032752323278384 38613 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80871430317990783107 41442
  NatBST.empty NatBST.empty)) (NatBST.node 80873752482320790528 38367 (NatBST.node 80873752482302404194 62118 NatBST.empty NatBST.empty) (NatBST.node 80925617421909243968 4939 NatBST.empty NatBST.empty)))) (NatBST.node 80928019977675220560
  92196 (NatBST.node 80927870298064959008 18417 (NatBST.node 80925623042872190545 17403 (NatBST.node 80925618639993844736 62481 (NatBST.node 80925618639976015424 137402 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  80927865899951339040 32266 NatBST.empty NatBST.empty)) (NatBST.node 80927950562489022000 18713 (NatBST.node 80927945064930883120 18713 (NatBST.node 80927875795623097888 32266 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node
  80928015433541625424 92196 NatBST.empty NatBST.empty))) (NatBST.node 80945810081190274658 23318 (NatBST.node 80943338232409532514 19865 (NatBST.node 80928094744474826288 38849 (NatBST.node 80928026561935586864 5770 NatBST.empty
  NatBST.empty) NatBST.empty) (NatBST.node 80943417534752515649 19388 NatBST.empty NatBST.empty)) (NatBST.node 80997680340020504128 53305 (NatBST.node 80948141989651571777 19865 NatBST.empty NatBST.empty) (NatBST.node 80997680485973375040
  34789 NatBST.empty NatBST.empty)))))) (NatBST.node 82008870703173773442 36233 (NatBST.node 81069743723740935712 70426 (NatBST.node 81015474987065173569 66426 (NatBST.node 81000077425693173328 58453 (NatBST.node 80997684884086995008 29560
  (NatBST.node 80997681731589911552 101557 (NatBST.node 80997681439532131904 15909 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 80997759650953181248 30033 NatBST.empty NatBST.empty)) (NatBST.node 81013003426651207200 17600
  (NatBST.node 81000157836070893104 38613 (NatBST.node 81000082923251312208 12617 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81013003435786921553 62118 NatBST.empty NatBST.empty))) (NatBST.node 81017947637855577681 33394
  (NatBST.node 81017798104265291296 17178 (NatBST.node 81015545360095389794 61181 (NatBST.node 81015475133094344224 21238 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81017798254923888160 20277 NatBST.empty NatBST.empty))
  (NatBST.node 81020349126138160737 41442 (NatBST.node 81017947934476760064 38367 NatBST.empty NatBST.empty) (NatBST.node 81069743577636550720 34789 NatBST.empty NatBST.empty)))) (NatBST.node 81175133820228744736 19139 (NatBST.node
  81089935013741622816 21238 (NatBST.node 81087533529754007072 17600 (NatBST.node 81085060878963865120 17178 (NatBST.node 81069818344502736960 30033 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81087533822137873952 20277
  NatBST.empty NatBST.empty)) (NatBST.node 81157120658669844000 30410 (NatBST.node 81157119421719262752 32367 (NatBST.node 81157118322207634976 19139 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 81159520901411649056 38980
  NatBST.empty NatBST.empty))) (NatBST.node 81936822047566751345 36233 (NatBST.node 81934485305245046880 25450 (NatBST.node 81195401255502493216 7464 (NatBST.node 81175135057179325984 30410 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 81934485443028231793 30684 NatBST.empty NatBST.empty)) (NatBST.node 82006547434835847281 30684 (NatBST.node 82006547297597925472 25450 NatBST.empty NatBST.empty) (NatBST.node 82006548521202263105 51724 NatBST.empty
  NatBST.empty))))) (NatBST.node 82222735597083048000 56345 (NatBST.node 82150672505486981184 56345 (NatBST.node 82078610376375674977 19734 (NatBST.node 82078609422951397440 17700 (NatBST.node 82078609422615853120 17700 (NatBST.node
  82026674133484463730 36023 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 82078609427590297664 5007 NatBST.empty NatBST.empty)) (NatBST.node 82150672368527222881 51724 (NatBST.node 82150672213304424512 29132 (NatBST.node
  82078610659902252608 19734 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 82150672505411483712 48930 NatBST.empty NatBST.empty))) (NatBST.node 82168467015572154482 36023 (NatBST.node 82153073843110688848 33492 (NatBST.node
  82153069298977093712 18546 (NatBST.node 82150676908307937344 6841 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 82153148609976875088 32292 NatBST.empty NatBST.empty)) (NatBST.node 82222734205455972416 48930 (NatBST.node
  82173121097154721312 13747 NatBST.empty NatBST.empty) (NatBST.node 82222735304967600192 29132 NatBST.empty NatBST.empty)))) (NatBST.node 83231601167672289376 50578 (NatBST.node 82294798680098093120 18453 (NatBST.node 82225211701572941904
  32292 (NatBST.node 82225136788686780496 18546 (NatBST.node 82225131291128641616 33492 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 82240524458758026784 13747 NatBST.empty NatBST.empty)) (NatBST.node 83182067344534972034 33155
  (NatBST.node 83159540545414276738 20001 (NatBST.node 83159539175319410784 16152 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 83231601167596796512 11213 NatBST.empty NatBST.empty))) (NatBST.node 83375726233971619904 13095
  (NatBST.node 83303664525337720896 13095 (NatBST.node 83303664397043132529 20001 (NatBST.node 83303663160092272736 16152 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 83323930595366578306 33155 NatBST.empty NatBST.empty))
  (NatBST.node 83447789170478561344 18822 (NatBST.node 83447788070966933568 18822 NatBST.empty NatBST.empty) (NatBST.node 83447790407429142592 10504 NatBST.empty NatBST.empty))))))) (NatBST.node 159774487946508383808 70524 (NatBST.node
  120361314968041977392 20727 (NatBST.node 119061875842385487441 36629 (NatBST.node 117908954337836540976 338893 (NatBST.node 85753770900165507680 6837 (NatBST.node 84456655037671160416 29090 (NatBST.node 83450266657939011664 7627
  (NatBST.node 83450190654197741648 15453 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 84528717030091143776 29090 NatBST.empty NatBST.empty)) (NatBST.node 117836896743740683264 137064 (NatBST.node 117836896743740678656 82148
  (NatBST.node 117834433837694456880 27545 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 117906491431732388912 142921 NatBST.empty NatBST.empty))) (NatBST.node 118050607719386981424 82148 (NatBST.node 117981012881071416368 142921
  (NatBST.node 117978549025837425712 338893 (NatBST.node 117908954337845720064 66698 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 117981013031395275776 66698 NatBST.empty NatBST.empty)) (NatBST.node 118071085023942685696 137064
  (NatBST.node 118068622117896463408 27545 NatBST.empty NatBST.empty) (NatBST.node 118989818248356471857 59221 NatBST.empty NatBST.empty)))) (NatBST.node 119206000926133069393 59221 (NatBST.node 119133933437027362385 98544 (NatBST.node
  119133933436481320496 58830 (NatBST.node 119131470530377168432 30770 (NatBST.node 119061875989018321969 98544 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 119133933436556817968 63288 NatBST.empty NatBST.empty)) (NatBST.node
  119205991979716195888 81572 (NatBST.node 119203528124482205232 81572 (NatBST.node 119136335869397181489 36629 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 119205992130106373680 37831 NatBST.empty NatBST.empty))) (NatBST.node
  120217269200059377250 41726 (NatBST.node 119296064122653783600 63288 (NatBST.node 119293601216541242928 30770 (NatBST.node 119275586818031760944 58830 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 120142739903824307810 40506
  NatBST.empty NatBST.empty)) (NatBST.node 120286855092504127073 41726 (NatBST.node 120286855087663117872 20532 NatBST.empty NatBST.empty) (NatBST.node 120358912535681070640 20727 NatBST.empty NatBST.empty))))) (NatBST.node
  121725546252347389488 52465 (NatBST.node 121298203483609802899 59506 (NatBST.node 120430980024786777648 20532 (NatBST.node 120430971078436468272 39548 (NatBST.node 120428507223202477616 36204 (NatBST.node 120361394132888348257 40506
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 120430972315387049520 60568 NatBST.empty NatBST.empty)) (NatBST.node 120521044307934459440 60568 (NatBST.node 120518580315261515312 36204 (NatBST.node 120500565916752033328 39548
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 121280334215803049568 31841 NatBST.empty NatBST.empty))) (NatBST.node 121516787494521955953 59506 (NatBST.node 121442248298713364016 20125 (NatBST.node 121424458200039040608 81477
  (NatBST.node 121352396207887492704 81477 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 121496521291635107424 31841 NatBST.empty NatBST.empty)) (NatBST.node 121586373382125418032 20125 (NatBST.node 121586294067030668848 19945
  NatBST.empty NatBST.empty) (NatBST.node 121655959269795444272 19945 NatBST.empty NatBST.empty)))) (NatBST.node 157180413461488739392 157841 (NatBST.node 122721575157070575712 37314 (NatBST.node 122577450073322960992 37314 (NatBST.node
  121763826849180038704 17681 (NatBST.node 121743560650856871472 52465 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 122649512065474508896 68359 NatBST.empty NatBST.empty)) (NatBST.node 125171684124967581792 17716 (NatBST.node
  123946629022581536864 42962 (NatBST.node 123874565930985470048 42962 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 157108355867450807360 33273 NatBST.empty NatBST.empty))) (NatBST.node 158477450154238555712 64855 (NatBST.node
  157414601741690741824 33273 (NatBST.node 157324529749143331904 157841 (NatBST.node 157252471055593776192 128153 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 158405392560133518912 30115 NatBST.empty NatBST.empty)) (NatBST.node
  158639580840335521344 30115 (NatBST.node 158549508847788111424 64855 NatBST.empty NatBST.empty) (NatBST.node 159702429252958828096 31962 NatBST.empty NatBST.empty)))))) (NatBST.node 371407509686109893632 37192 (NatBST.node
  332061663098726003712 43646 (NatBST.node 332061660762188297216 77517 (NatBST.node 332061660762121179648 38605 (NatBST.node 161089540274651149888 61382 (NatBST.node 160999468282103739968 61382 (NatBST.node 159864559939055793728 31962
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 162334785571619092032 24485 NatBST.empty NatBST.empty)) (NatBST.node 332061660762130129953 96816 (NatBST.node 332061660762121188352 30681 (NatBST.node 332061660762121183744 107731
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332061660762188292608 263130 NatBST.empty NatBST.empty))) (NatBST.node 332061661055329002545 121841 (NatBST.node 332061660908762985472 25348 (NatBST.node 332061660908754052129 249201
  (NatBST.node 332061660762263794688 27072 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332061660912991118914 51644 NatBST.empty NatBST.empty)) (NatBST.node 332061661861699924992 84809 (NatBST.node 332061661861699920384 263130
  NatBST.empty NatBST.empty) (NatBST.node 332061661861775422464 46134 NatBST.empty NatBST.empty)))) (NatBST.node 332066464679091532800 34077 (NatBST.node 332064132615188260418 139283 (NatBST.node 332064063195103917056 39949 (NatBST.node
  332064063195094983713 249201 (NatBST.node 332064062242158044193 174995 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332064063341467808768 19130 NatBST.empty NatBST.empty)) (NatBST.node 332064202988169767011 57680 (NatBST.node
  332064132761763210834 100837 (NatBST.node 332064132615206122496 19013 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332066464528499237937 139283 NatBST.empty NatBST.empty))) (NatBST.node 332079676260284904448 46134 (NatBST.node
  332079676260209402368 107731 (NatBST.node 332068866016781820993 174000 (NatBST.node 332066604468206610018 82464 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 332079676260209406976 77517 NatBST.empty NatBST.empty)) (NatBST.node
  332099943695558652928 92643 (NatBST.node 332079677497235485696 50767 NatBST.empty NatBST.empty) (NatBST.node 371407509539812566049 174995 NatBST.empty NatBST.empty))))) (NatBST.node 410766568949635900465 51644 (NatBST.node
  372560501705824809984 27262 (NatBST.node 371423122751290881024 19130 (NatBST.node 371423122604918055969 96816 (NatBST.node 371409911019505214513 69399 (NatBST.node 371407578959905842754 69399 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 371423122604926989312 25348 NatBST.empty NatBST.empty)) (NatBST.node 372560501413154661954 121841 (NatBST.node 372560500615382607442 79963 (NatBST.node 371425520777292690432 38558 NatBST.empty NatBST.empty) NatBST.empty)
  (NatBST.node 372560501413172524032 34077 NatBST.empty NatBST.empty))) (NatBST.node 373713492342176543744 41486 (NatBST.node 372565304234841499234 85294 (NatBST.node 372562902897160139776 21531 (NatBST.node 372562902746558916178 100837
  NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 373713492342149752931 174000 NatBST.empty NatBST.empty)) (NatBST.node 373715964195168102531 95015 (NatBST.node 373713492488724703347 85294 NatBST.empty NatBST.empty) (NatBST.node
  374866484219738368644 172244 NatBST.empty NatBST.empty)))) (NatBST.node 450112553122068984832 41486 (NatBST.node 413059341265812370432 40761 (NatBST.node 411906349241859860066 79963 (NatBST.node 410769036404387230720 27262 (NatBST.node
  410766569100228195328 19013 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 413059340964627785314 82464 NatBST.empty NatBST.empty)) (NatBST.node 415365323922138785939 166439 (NatBST.node 413061742452910368370 95015 NatBST.empty
  NatBST.empty) (NatBST.node 450110015449232073793 57680 NatBST.empty NatBST.empty))) (NatBST.node 627227581439637730304 27072 (NatBST.node 627227581439562228224 38605 (NatBST.node 489456069839817040977 172244 (NatBST.node
  453558180825857566338 166439 NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node 627227581439562232832 30681 NatBST.empty NatBST.empty)) (NatBST.node 627247848874911478784 92643 (NatBST.node 627227582676588311552 43646 NatBST.empty
  NatBST.empty) (NatBST.node 959289242201683407872 28366 NatBST.empty NatBST.empty))))))))))

def consLamBST_2_6 : NatBST Nat :=
  (NatBST.node 2467601066759728 3586125 (NatBST.node 2322310367285760 2006962 (NatBST.node 150869943840 1093419 (NatBST.node 141742576128 1428873 (NatBST.node 9238032 3464997 (NatBST.node 13312 5068882 (NatBST.node 4608 442129 (NatBST.node
  0 371108 NatBST.empty NatBST.empty) (NatBST.node 8704 442129 NatBST.empty NatBST.empty)) (NatBST.node 8934416 410207 (NatBST.node 8651280 1213863 NatBST.empty NatBST.empty) (NatBST.node 8954896 410207 NatBST.empty NatBST.empty)))
  (NatBST.node 84452385 451694 (NatBST.node 75506176 645983 (NatBST.node 75502080 377972 NatBST.empty NatBST.empty) (NatBST.node 75510784 2561433 NatBST.empty NatBST.empty)) (NatBST.node 142619648 2561433 (NatBST.node 142615040 377972
  NatBST.empty NatBST.empty) (NatBST.node 218117120 2960740 NatBST.empty NatBST.empty)))) (NatBST.node 146381480448 3722866 (NatBST.node 146046473248 930409 (NatBST.node 141742584832 112056172 (NatBST.node 141742580224 1428873 NatBST.empty
  NatBST.empty) (NatBST.node 146037802016 2486459 NatBST.empty NatBST.empty)) (NatBST.node 146046776864 1681803 (NatBST.node 146046493728 930409 NatBST.empty NatBST.empty) (NatBST.node 146372826128 2586624 NatBST.empty NatBST.empty)))
  (NatBST.node 146717029376 17734023 (NatBST.node 146641265680 3722866 (NatBST.node 146381485056 17734023 NatBST.empty NatBST.empty) (NatBST.node 146708374544 2586624 NatBST.empty NatBST.empty)) (NatBST.node 150685393969 989396 (NatBST.node
  150601487904 1093419 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 1237093196288 3676219 (NatBST.node 293283046432 2280496 (NatBST.node 151347279376 76050330 (NatBST.node 151204673040 891946 (NatBST.node 150945441329 989396
  NatBST.empty NatBST.empty) (NatBST.node 151271781904 891946 NatBST.empty NatBST.empty)) (NatBST.node 292679062560 2280496 (NatBST.node 155433629728 1779855 NatBST.empty NatBST.empty) (NatBST.node 292947502112 2761710 NatBST.empty
  NatBST.empty))) (NatBST.node 1237026083328 1188740 (NatBST.node 297846453792 5116703 (NatBST.node 297510909472 5116703 NatBST.empty NatBST.empty) (NatBST.node 302485354016 27076050 NatBST.empty NatBST.empty)) (NatBST.node 1237026092032
  1663512 (NatBST.node 1237026087424 3676219 NatBST.empty NatBST.empty) (NatBST.node 1237035033633 4354823 NatBST.empty NatBST.empty)))) (NatBST.node 2336604828672 1663512 (NatBST.node 1383667889152 757119 (NatBST.node 1237168698368
  20017564 (NatBST.node 1237093200896 186988731 NatBST.empty NatBST.empty) (NatBST.node 1383658955809 4354823 NatBST.empty NatBST.empty)) (NatBST.node 1530233906225 532050 (NatBST.node 1387896022594 532050 NatBST.empty NatBST.empty)
  (NatBST.node 2336604824064 1188740 NatBST.empty NatBST.empty))) (NatBST.node 2322310300718096 1904671 (NatBST.node 3573630907392 9247602 (NatBST.node 2336680326144 20017564 NatBST.empty NatBST.empty) (NatBST.node 2322310300434960 1563118
  NatBST.empty NatBST.empty)) (NatBST.node 2322310301021712 128326748 (NatBST.node 2322310300738576 1904671 NatBST.empty NatBST.empty) NatBST.empty))))) (NatBST.node 2398172374635536 832193 (NatBST.node 2392825083000352 120352906
  (NatBST.node 2392683348238848 3841431 (NatBST.node 2322310434398720 2006962 (NatBST.node 2322310367294464 181735716 (NatBST.node 2322310367289856 6824252 NatBST.empty NatBST.empty) (NatBST.node 2322310376236065 1884374 NatBST.empty
  NatBST.empty)) (NatBST.node 2322310509900800 19261884 (NatBST.node 2322310434403328 181735716 NatBST.empty NatBST.empty) (NatBST.node 2392683348234752 3841431 NatBST.empty NatBST.empty))) (NatBST.node 2392688180635184 1995170 (NatBST.node
  2392683348493360 2814600 (NatBST.node 2392683348243456 144055914 NatBST.empty NatBST.empty) (NatBST.node 2392687912179248 1995170 NatBST.empty NatBST.empty)) (NatBST.node 2392825082696736 3556378 (NatBST.node 2392692744321072 2469238
  NatBST.empty NatBST.empty) (NatBST.node 2392825082717216 3556378 NatBST.empty NatBST.empty)))) (NatBST.node 2392829981402689 2103038 (NatBST.node 2392825677227040 9733268 (NatBST.node 2392825417703936 9733268 (NatBST.node 2392825408787488
  3991325 NatBST.empty NatBST.empty) (NatBST.node 2392825417708544 177182712 NatBST.empty NatBST.empty)) (NatBST.node 2392825753252864 177182712 (NatBST.node 2392825744335904 3991325 NatBST.empty NatBST.empty) (NatBST.node 2392829721617457
  2103038 NatBST.empty NatBST.empty))) (NatBST.node 2397081730028560 671996 (NatBST.node 2392830307743264 2959470 (NatBST.node 2392830240634400 2959470 NatBST.empty NatBST.empty) (NatBST.node 2392830383240736 50024566 NatBST.empty
  NatBST.empty)) (NatBST.node 2397086561875472 6556013 (NatBST.node 2397081998468112 5590912 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 2403811809309696 14557104 (NatBST.node 2401484675495440 6556013 (NatBST.node
  2398314175668736 80987687 (NatBST.node 2398172383294464 3499805 (NatBST.node 2398172383289856 10436748 NatBST.empty NatBST.empty) (NatBST.node 2398314117506081 16575745 NatBST.empty NatBST.empty)) (NatBST.node 2398314251170816 14557104
  (NatBST.node 2398314175673344 277063991 NatBST.empty NatBST.empty) (NatBST.node 2401480112088080 671996 NatBST.empty NatBST.empty))) (NatBST.node 2402717062669345 16575745 (NatBST.node 2402570488259600 10436748 (NatBST.node
  2402570421150736 80987687 NatBST.empty NatBST.empty) (NatBST.node 2402570496914432 277063991 NatBST.empty NatBST.empty)) (NatBST.node 2403670008542208 3499805 (NatBST.node 2403669999887376 832193 NatBST.empty NatBST.empty) NatBST.empty)))
  (NatBST.node 2463345291310640 3391886 (NatBST.node 2463056396613168 2609856 (NatBST.node 2463056396309552 2939124 (NatBST.node 2463056379250224 4060731 NatBST.empty NatBST.empty) (NatBST.node 2463056396330032 2939124 NatBST.empty
  NatBST.empty)) (NatBST.node 2463340727903280 8178910 (NatBST.node 2463340459463728 3765446 NatBST.empty NatBST.empty) (NatBST.node 2463341063447600 3765446 NatBST.empty NatBST.empty))) (NatBST.node 2467454777827840 6995561 (NatBST.node
  2463350265755184 32940775 (NatBST.node 2463345626854960 3391886 NatBST.empty NatBST.empty) (NatBST.node 2467454760523296 8348018 NatBST.empty NatBST.empty)) (NatBST.node 2467455046821441 387702 (NatBST.node 2467454777832448 51203058
  NatBST.empty NatBST.empty) NatBST.empty)))))) (NatBST.node 4874418656392736 7861552 (NatBST.node 2546624429570080 6813902 (NatBST.node 2473236668114497 1862454 (NatBST.node 2471853142582816 8348018 (NatBST.node 2468691997402706 1862454
  (NatBST.node 2467605907256864 29336603 (NatBST.node 2467601343849504 4696484 NatBST.empty NatBST.empty) (NatBST.node 2468541136413745 495490 NatBST.empty NatBST.empty)) (NatBST.node 2468829494801408 2721619 (NatBST.node 2468829485605937
  43137634 NatBST.empty NatBST.empty) (NatBST.node 2471853075473952 6995561 NatBST.empty NatBST.empty))) (NatBST.node 2472004289312288 29336603 (NatBST.node 2471999381710384 4696484 (NatBST.node 2471853159887872 51203058 NatBST.empty
  NatBST.empty) (NatBST.node 2471999717254704 3586125 NatBST.empty NatBST.empty)) (NatBST.node 2473090093164081 495490 (NatBST.node 2472939174536753 43137634 NatBST.empty NatBST.empty) (NatBST.node 2473090110747648 2721619 NatBST.empty
  NatBST.empty)))) (NatBST.node 2479673816659472 7428245 (NatBST.node 2477337354450448 2365431 (NatBST.node 2477337211844112 3198521 (NatBST.node 2476251541681680 3633464 NatBST.empty NatBST.empty) (NatBST.node 2477337278952976 1561169
  NatBST.empty NatBST.empty)) (NatBST.node 2478436790580752 3198521 (NatBST.node 2477483853641232 83763798 NatBST.empty NatBST.empty) (NatBST.node 2478436866078224 2365431 NatBST.empty NatBST.empty))) (NatBST.node 2542226048591920 2589253
  (NatBST.node 2537827825919041 1452964 (NatBST.node 2537827733624880 2589253 NatBST.empty NatBST.empty) (NatBST.node 2539344804996161 687158 NatBST.empty NatBST.empty)) (NatBST.node 2543463074670674 687158 (NatBST.node 2542226124089409
  1452964 NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node 4795107732100128 4183470 (NatBST.node 4785371243370048 4274224 (NatBST.node 2546771071350832 1088591 (NatBST.node 2546624572176416 276304367 (NatBST.node 2546624496678944
  6813902 NatBST.empty NatBST.empty) (NatBST.node 2546770735806512 1088591 NatBST.empty NatBST.empty)) (NatBST.node 2616997402966576 1179676 (NatBST.node 2546775710251056 77197203 NatBST.empty NatBST.empty) (NatBST.node 4785366679684160
  3667945 NatBST.empty NatBST.empty))) (NatBST.node 4789765329658912 10210175 (NatBST.node 4785376075511872 5981608 (NatBST.node 4785371511825984 4274224 NatBST.empty NatBST.empty) (NatBST.node 4789765061219360 1892688 NatBST.empty
  NatBST.empty)) (NatBST.node 4794163443278880 1892688 (NatBST.node 4789769893066272 3680618 NatBST.empty NatBST.empty) (NatBST.node 4794168006686240 3680618 NatBST.empty NatBST.empty)))) (NatBST.node 4805149432755200 21862767 (NatBST.node
  4799651865699360 41169327 (NatBST.node 4795253760996352 21862767 (NatBST.node 4795253760991744 18721403 NatBST.empty NatBST.empty) (NatBST.node 4799505778615328 41169327 NatBST.empty NatBST.empty)) (NatBST.node 4803903892235296 18721403
  (NatBST.node 4799651874616320 355335173 NatBST.empty NatBST.empty) (NatBST.node 4805003403863072 4183470 NatBST.empty NatBST.empty))) (NatBST.node 4870020551976513 8742605 (NatBST.node 4865622514115633 13590767 (NatBST.node
  4860138378012241 1310357 NatBST.empty NatBST.empty) (NatBST.node 4868934872872480 2466198 NatBST.empty NatBST.empty)) (NatBST.node 4874272569308704 2098251 (NatBST.node 4870167184548913 8742605 NatBST.empty NatBST.empty) NatBST.empty)))))
  (NatBST.node 20267435349259264 5801705 (NatBST.node 5014079132416064 13763399 (NatBST.node 4939307778319936 2496748 (NatBST.node 4879770194556448 2098251 (NatBST.node 4874423497139777 13590767 (NatBST.node 4874418731890208 15111230
  NatBST.empty NatBST.empty) (NatBST.node 4878670682928672 7861552 NatBST.empty NatBST.empty)) (NatBST.node 4934909463369280 2231394 (NatBST.node 4879916290029088 15111230 NatBST.empty NatBST.empty) (NatBST.node 4936142119282274 4715047
  NatBST.empty NatBST.empty))) (NatBST.node 4949190296761888 2695940 (NatBST.node 4944933975520800 2695940 (NatBST.node 4943706160375360 2231394 NatBST.empty NatBST.empty) (NatBST.node 4944943111235153 4715047 NatBST.empty NatBST.empty))
  (NatBST.node 4954537060742688 11098943 (NatBST.node 4953437549114912 11098943 NatBST.empty NatBST.empty) (NatBST.node 4955774011323936 13072671 NatBST.empty NatBST.empty)))) (NatBST.node 7275756355597872 3640728 (NatBST.node
  7196591451284528 2592041 (NatBST.node 5093248944060480 2960317 (NatBST.node 5018477514471488 13763399 NatBST.empty NatBST.empty) (NatBST.node 7192193404769328 11398162 NatBST.empty NatBST.empty)) (NatBST.node 7206487123043376 11398162
  (NatBST.node 7200989564904496 2592041 NatBST.empty NatBST.empty) (NatBST.node 7271358241977904 17070881 NatBST.empty NatBST.empty))) (NatBST.node 7432024521193008 26495865 (NatBST.node 7350523221784112 42133805 (NatBST.node
  7281253913736752 17070881 NatBST.empty NatBST.empty) (NatBST.node 7356020779922992 42133805 NatBST.empty NatBST.empty)) (NatBST.node 20267435349254656 122784623 (NatBST.node 20267435349250560 2310045 NatBST.empty NatBST.empty)
  NatBST.empty)))) (NatBST.node 22669868331987968 4825887 (NatBST.node 20267728557073457 540665763 (NatBST.node 20267435491865600 7682573 (NatBST.node 20267435416363520 13289162 (NatBST.node 20267435358200865 41995946 NatBST.empty
  NatBST.empty) (NatBST.node 20267435416368128 14158519 NatBST.empty NatBST.empty)) (NatBST.node 20267581991056384 4825887 (NatBST.node 20267581982123041 275855177 NatBST.empty NatBST.empty) (NatBST.node 20267586219189826 1394008
  NatBST.empty NatBST.empty))) (NatBST.node 20269771954074624 7936705 (NatBST.node 20268534927995904 14158519 (NatBST.node 20268534927991296 122784623 NatBST.empty NatBST.empty) (NatBST.node 20268535003493376 40210069 NatBST.empty
  NatBST.empty)) (NatBST.node 22669868323054625 41995946 (NatBST.node 22668915386115105 1125773 NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node 25211141434680930 492035 (NatBST.node 22739434991281746 268605454 (NatBST.node
  22739288416331330 540665763 (NatBST.node 22670014695879680 2945871 NatBST.empty NatBST.empty) (NatBST.node 22739288434193408 3147641 NatBST.empty NatBST.empty)) (NatBST.node 25071201727308849 1394008 (NatBST.node 22809661397837923 907360
  NatBST.empty NatBST.empty) (NatBST.node 25071352319603712 3147641 NatBST.empty NatBST.empty))) (NatBST.node 38282933512975360 7682573 (NatBST.node 38282933437473280 2310045 (NatBST.node 27472690009891905 907360 NatBST.empty NatBST.empty)
  (NatBST.node 38282933437477888 5801705 NatBST.empty NatBST.empty)) (NatBST.node 58550368786723840 34038156 (NatBST.node 38284170463556608 7936705 NatBST.empty NatBST.empty) NatBST.empty)))))))

def consLamTree_0 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10) (NatTree.leaf 14)) (NatTree.node (NatTree.leaf 14) (NatTree.leaf 27))) (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 14))
  (NatTree.node (NatTree.leaf 14) (NatTree.leaf 30)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 27)) (NatTree.node (NatTree.leaf 27) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 67)
  (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 28) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 14)) (NatTree.node (NatTree.leaf 67) (NatTree.leaf 28))) (NatTree.node
  (NatTree.node (NatTree.leaf 29) NatTree.empty) (NatTree.node (NatTree.leaf 28) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 30)) (NatTree.node (NatTree.leaf 28) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 28) NatTree.empty) (NatTree.node (NatTree.leaf 64) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 14)
  (NatTree.leaf 28))) (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 28)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 30) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 28) (NatTree.leaf 64)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 28)) (NatTree.node (NatTree.leaf 28) (NatTree.leaf 64)))
  (NatTree.node (NatTree.node (NatTree.leaf 89) NatTree.empty) NatTree.empty)) NatTree.empty)))

theorem consLamTree_0_perm_inv : FamPermInv 1 3 0 (fun cy => consLamTree_0.getD 0 (cy >>> 0)) :=
  famPermInv_of_tree 1 3 0 6 consLamTree_0 (by rfl) (by decide)

def consLamTree_1 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 488) (NatTree.leaf 665)) (NatTree.node (NatTree.leaf 665) (NatTree.leaf 1261))) (NatTree.node (NatTree.node (NatTree.leaf 725) (NatTree.leaf
  727)) (NatTree.node (NatTree.leaf 727) (NatTree.leaf 1490)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 665) (NatTree.leaf 1261)) (NatTree.node (NatTree.leaf 1261) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  3339) (NatTree.leaf 1390)) (NatTree.node (NatTree.leaf 1390) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 725) (NatTree.leaf 727)) (NatTree.node (NatTree.leaf 3339) (NatTree.leaf 1390)))
  (NatTree.node (NatTree.node (NatTree.leaf 1465) NatTree.empty) (NatTree.node (NatTree.leaf 1397) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 727) (NatTree.leaf 1490)) (NatTree.node (NatTree.leaf 1390)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1397) NatTree.empty) (NatTree.node (NatTree.leaf 3276) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 725) (NatTree.leaf
  3339)) (NatTree.node (NatTree.leaf 727) (NatTree.leaf 1390))) (NatTree.node (NatTree.node (NatTree.leaf 1465) (NatTree.leaf 1397)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 727) (NatTree.leaf 1390))
  (NatTree.node (NatTree.leaf 1490) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1397) (NatTree.leaf 3276)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1465) (NatTree.leaf 1397))
  (NatTree.node (NatTree.leaf 1397) (NatTree.leaf 3276))) (NatTree.node (NatTree.node (NatTree.leaf 4566) NatTree.empty) NatTree.empty)) NatTree.empty)))

theorem consLamTree_1_perm_inv : FamPermInv 1 3 0 (fun cy => consLamTree_1.getD 0 (cy >>> 0)) :=
  famPermInv_of_tree 1 3 0 6 consLamTree_1 (by rfl) (by decide)

def consLamTree_2 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70889) (NatTree.leaf 151097)) (NatTree.node (NatTree.leaf 240434) (NatTree.leaf 554780))) (NatTree.node (NatTree.node (NatTree.leaf 282526) (NatTree.leaf
  541983)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 240434) (NatTree.leaf 554780)) (NatTree.node (NatTree.leaf 883246) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 634533) (NatTree.leaf
  13306192277)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 282526) (NatTree.leaf 541983)) (NatTree.node (NatTree.leaf 634533) (NatTree.leaf 13306192277))) (NatTree.node (NatTree.node (NatTree.leaf
  2039619) NatTree.empty) NatTree.empty)) NatTree.empty))

theorem consLamTree_2_perm_inv : FamPermInv 2 2 1 (fun cy => consLamTree_2.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 2 1 5 consLamTree_2 (by rfl) (by decide)

def consLamTree_3 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70889) (NatTree.leaf 151097)) (NatTree.node (NatTree.leaf 282526) (NatTree.leaf 541983))) (NatTree.node (NatTree.node (NatTree.leaf 240434) (NatTree.leaf
  554780)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 282526) (NatTree.leaf 541983)) (NatTree.node (NatTree.leaf 2039619) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 634533) (NatTree.leaf
  13306192277)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 240434) (NatTree.leaf 554780)) (NatTree.node (NatTree.leaf 634533) (NatTree.leaf 13306192277))) (NatTree.node (NatTree.node (NatTree.leaf
  883246) NatTree.empty) NatTree.empty)) NatTree.empty))

theorem consLamTree_3_perm_inv : FamPermInv 2 2 1 (fun cy => consLamTree_3.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 2 1 5 consLamTree_3 (by rfl) (by decide)

def consLamTree_5 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8430) (NatTree.leaf 16999)) (NatTree.node (NatTree.leaf 16999) (NatTree.leaf 35958)))
  (NatTree.node (NatTree.node (NatTree.leaf 9005) (NatTree.leaf 10306)) (NatTree.node (NatTree.leaf 10306) (NatTree.leaf 24950)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9005) (NatTree.leaf 10306)) (NatTree.node
  (NatTree.leaf 10306) (NatTree.leaf 24950))) (NatTree.node (NatTree.node (NatTree.leaf 79586) (NatTree.leaf 38930)) (NatTree.node (NatTree.leaf 38930) (NatTree.leaf 30671))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 16999) (NatTree.leaf 35958)) (NatTree.node (NatTree.leaf 35958) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 47242) (NatTree.leaf 27841)) (NatTree.node (NatTree.leaf 27841) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 47242) (NatTree.leaf 27841)) (NatTree.node (NatTree.leaf 27841) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 819081933) (NatTree.leaf 73135)) (NatTree.node (NatTree.leaf 73135)
  NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9005) (NatTree.leaf 10306)) (NatTree.node (NatTree.leaf 47242) (NatTree.leaf 27841))) (NatTree.node (NatTree.node (NatTree.leaf 13911)
  NatTree.empty) (NatTree.node (NatTree.leaf 18549) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16224) (NatTree.leaf 17276)) (NatTree.node (NatTree.leaf 38644) (NatTree.leaf 19286))) (NatTree.node (NatTree.node
  (NatTree.leaf 45445) NatTree.empty) (NatTree.node (NatTree.leaf 33544) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10306) (NatTree.leaf 24950)) (NatTree.node (NatTree.leaf 27841) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 18549) NatTree.empty) (NatTree.node (NatTree.leaf 38273) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38644) (NatTree.leaf 19286)) (NatTree.node (NatTree.leaf 36674)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 103954) NatTree.empty) (NatTree.node (NatTree.leaf 50571) NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  9005) (NatTree.leaf 10306)) (NatTree.node (NatTree.leaf 47242) (NatTree.leaf 27841))) (NatTree.node (NatTree.node (NatTree.leaf 16224) (NatTree.leaf 17276)) (NatTree.node (NatTree.leaf 38644) (NatTree.leaf 19286)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 13911) NatTree.empty) (NatTree.node (NatTree.leaf 18549) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 45445) NatTree.empty) (NatTree.node (NatTree.leaf 33544) NatTree.empty))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10306) (NatTree.leaf 24950)) (NatTree.node (NatTree.leaf 27841) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 38644) (NatTree.leaf 19286)) (NatTree.node
  (NatTree.leaf 36674) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18549) NatTree.empty) (NatTree.node (NatTree.leaf 38273) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 103954) NatTree.empty)
  (NatTree.node (NatTree.leaf 50571) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 79586) (NatTree.leaf 38930)) (NatTree.node (NatTree.leaf 819081933) (NatTree.leaf 73135)))
  (NatTree.node (NatTree.node (NatTree.leaf 45445) NatTree.empty) (NatTree.node (NatTree.leaf 103954) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 45445) NatTree.empty) (NatTree.node (NatTree.leaf 103954)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 280884) NatTree.empty) (NatTree.node (NatTree.leaf 271017) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38930) (NatTree.leaf 30671))
  (NatTree.node (NatTree.leaf 73135) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 33544) NatTree.empty) (NatTree.node (NatTree.leaf 50571) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 33544)
  NatTree.empty) (NatTree.node (NatTree.leaf 50571) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 271017) NatTree.empty) (NatTree.node (NatTree.leaf 116448) NatTree.empty))))))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9005) (NatTree.leaf 47242)) (NatTree.node (NatTree.leaf 10306) (NatTree.leaf 27841))) (NatTree.node (NatTree.node (NatTree.leaf 13911) (NatTree.leaf 18549))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16224) (NatTree.leaf 38644)) (NatTree.node (NatTree.leaf 17276) (NatTree.leaf 19286))) (NatTree.node (NatTree.node (NatTree.leaf 45445) (NatTree.leaf 33544))
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10306) (NatTree.leaf 27841)) (NatTree.node (NatTree.leaf 24950) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 18549) (NatTree.leaf 38273))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38644) (NatTree.leaf 36674)) (NatTree.node (NatTree.leaf 19286) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 103954) (NatTree.leaf 50571))
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13911) (NatTree.leaf 18549)) (NatTree.node (NatTree.leaf 18549) (NatTree.leaf 38273))) (NatTree.node (NatTree.node (NatTree.leaf 38502)
  NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 51941) (NatTree.leaf 31673)) (NatTree.node (NatTree.leaf 31673) (NatTree.leaf 39608))) (NatTree.node (NatTree.node (NatTree.leaf 51314) NatTree.empty)
  NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16224) (NatTree.leaf 38644)) (NatTree.node (NatTree.leaf 38644) (NatTree.leaf 36674))) (NatTree.node
  (NatTree.node (NatTree.leaf 51941) (NatTree.leaf 31673)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 51941) NatTree.empty) (NatTree.node (NatTree.leaf 31673) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 61450) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17276) (NatTree.leaf 19286)) (NatTree.node (NatTree.leaf 19286) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 31673) (NatTree.leaf 39608)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 31673) NatTree.empty) (NatTree.node (NatTree.leaf 39608) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 45375)
  NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 45445) (NatTree.leaf 33544)) (NatTree.node (NatTree.leaf 103954) (NatTree.leaf 50571))) (NatTree.node (NatTree.node
  (NatTree.leaf 51314) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 61450) NatTree.empty) (NatTree.node (NatTree.leaf 45375) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 132493)
  NatTree.empty) NatTree.empty))) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9005) (NatTree.leaf 47242)) (NatTree.node (NatTree.leaf 10306)
  (NatTree.leaf 27841))) (NatTree.node (NatTree.node (NatTree.leaf 16224) (NatTree.leaf 38644)) (NatTree.node (NatTree.leaf 17276) (NatTree.leaf 19286)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13911) (NatTree.leaf 18549))
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 45445) (NatTree.leaf 33544)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10306) (NatTree.leaf 27841)) (NatTree.node (NatTree.leaf 24950)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 38644) (NatTree.leaf 36674)) (NatTree.node (NatTree.leaf 19286) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 18549) (NatTree.leaf 38273)) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 103954) (NatTree.leaf 50571)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16224) (NatTree.leaf 38644)) (NatTree.node (NatTree.leaf 38644)
  (NatTree.leaf 36674))) (NatTree.node (NatTree.node (NatTree.leaf 51941) NatTree.empty) (NatTree.node (NatTree.leaf 31673) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 51941) (NatTree.leaf 31673)) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 61450) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 17276) (NatTree.leaf 19286)) (NatTree.node (NatTree.leaf 19286) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 31673) NatTree.empty) (NatTree.node (NatTree.leaf 39608) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 31673) (NatTree.leaf 39608)) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 45375) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 13911) (NatTree.leaf 18549)) (NatTree.node (NatTree.leaf 18549)
  (NatTree.leaf 38273))) (NatTree.node (NatTree.node (NatTree.leaf 51941) (NatTree.leaf 31673)) (NatTree.node (NatTree.leaf 31673) (NatTree.leaf 39608)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38502) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 51314) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 45445) (NatTree.leaf 33544)) (NatTree.node
  (NatTree.leaf 103954) (NatTree.leaf 50571))) (NatTree.node (NatTree.node (NatTree.leaf 61450) NatTree.empty) (NatTree.node (NatTree.leaf 45375) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 51314) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 132493) NatTree.empty) NatTree.empty))) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 79586)
  (NatTree.leaf 819081933)) (NatTree.node (NatTree.leaf 38930) (NatTree.leaf 73135))) (NatTree.node (NatTree.node (NatTree.leaf 45445) (NatTree.leaf 103954)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 45445)
  (NatTree.leaf 103954)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 280884) (NatTree.leaf 271017)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38930) (NatTree.leaf 73135))
  (NatTree.node (NatTree.leaf 30671) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 33544) (NatTree.leaf 50571)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 33544) (NatTree.leaf 50571)) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 271017) (NatTree.leaf 116448)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 45445) (NatTree.leaf 103954)) (NatTree.node (NatTree.leaf
  33544) (NatTree.leaf 50571))) (NatTree.node (NatTree.node (NatTree.leaf 51314) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 61450) (NatTree.leaf 45375)) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.leaf 132493) NatTree.empty) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 45445) (NatTree.leaf 103954)) (NatTree.node (NatTree.leaf 33544)
  (NatTree.leaf 50571))) (NatTree.node (NatTree.node (NatTree.leaf 61450) (NatTree.leaf 45375)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 51314) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.leaf 132493) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 280884) (NatTree.leaf 271017)) (NatTree.node (NatTree.leaf 271017) (NatTree.leaf
  116448))) (NatTree.node (NatTree.node (NatTree.leaf 132493) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 132493) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 785469)
  NatTree.empty) NatTree.empty))) NatTree.empty)))))

theorem consLamTree_5_perm_inv : FamPermInv 2 3 0 (fun cy => consLamTree_5.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 3 0 9 consLamTree_5 (by rfl) (by decide)

def consLamTree_6 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 78) (NatTree.leaf 127)) (NatTree.node (NatTree.leaf 127) (NatTree.leaf 272))) (NatTree.node
  (NatTree.node (NatTree.leaf 197) (NatTree.leaf 226)) (NatTree.node (NatTree.leaf 226) (NatTree.leaf 581)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 197) (NatTree.leaf 226)) (NatTree.node (NatTree.leaf 226) (NatTree.leaf
  581))) (NatTree.node (NatTree.node (NatTree.leaf 245) (NatTree.leaf 204)) (NatTree.node (NatTree.leaf 204) (NatTree.leaf 329))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 127) (NatTree.leaf 272)) (NatTree.node
  (NatTree.leaf 272) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1014) (NatTree.leaf 561)) (NatTree.node (NatTree.leaf 561) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1014) (NatTree.leaf 561))
  (NatTree.node (NatTree.leaf 561) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1406) (NatTree.leaf 406)) (NatTree.node (NatTree.leaf 406) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 197) (NatTree.leaf 226)) (NatTree.node (NatTree.leaf 1014) (NatTree.leaf 561))) (NatTree.node (NatTree.node (NatTree.leaf 469) NatTree.empty) (NatTree.node (NatTree.leaf 584) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 578) (NatTree.leaf 789)) (NatTree.node (NatTree.leaf 1782) (NatTree.leaf 823))) (NatTree.node (NatTree.node (NatTree.leaf 712) NatTree.empty) (NatTree.node (NatTree.leaf 776) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 226) (NatTree.leaf 581)) (NatTree.node (NatTree.leaf 561) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 584) NatTree.empty) (NatTree.node (NatTree.leaf 1270)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1782) (NatTree.leaf 823)) (NatTree.node (NatTree.leaf 1910) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1707) NatTree.empty) (NatTree.node
  (NatTree.leaf 1305) NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 197) (NatTree.leaf 226)) (NatTree.node (NatTree.leaf 1014) (NatTree.leaf 561))) (NatTree.node
  (NatTree.node (NatTree.leaf 578) (NatTree.leaf 789)) (NatTree.node (NatTree.leaf 1782) (NatTree.leaf 823)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 469) NatTree.empty) (NatTree.node (NatTree.leaf 584) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 712) NatTree.empty) (NatTree.node (NatTree.leaf 776) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 226) (NatTree.leaf 581)) (NatTree.node (NatTree.leaf
  561) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1782) (NatTree.leaf 823)) (NatTree.node (NatTree.leaf 1910) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 584) NatTree.empty) (NatTree.node
  (NatTree.leaf 1270) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1707) NatTree.empty) (NatTree.node (NatTree.leaf 1305) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  245) (NatTree.leaf 204)) (NatTree.node (NatTree.leaf 1406) (NatTree.leaf 406))) (NatTree.node (NatTree.node (NatTree.leaf 712) NatTree.empty) (NatTree.node (NatTree.leaf 1707) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 712) NatTree.empty) (NatTree.node (NatTree.leaf 1707) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 588) NatTree.empty) (NatTree.node (NatTree.leaf 518) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 204) (NatTree.leaf 329)) (NatTree.node (NatTree.leaf 406) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 776) NatTree.empty) (NatTree.node (NatTree.leaf 1305) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 776) NatTree.empty) (NatTree.node (NatTree.leaf 1305) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 518) NatTree.empty) (NatTree.node (NatTree.leaf 980) NatTree.empty)))))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 197) (NatTree.leaf 1014)) (NatTree.node (NatTree.leaf 226) (NatTree.leaf 561))) (NatTree.node (NatTree.node (NatTree.leaf 469)
  (NatTree.leaf 584)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 578) (NatTree.leaf 1782)) (NatTree.node (NatTree.leaf 789) (NatTree.leaf 823))) (NatTree.node (NatTree.node (NatTree.leaf 712) (NatTree.leaf 776))
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 226) (NatTree.leaf 561)) (NatTree.node (NatTree.leaf 581) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 584) (NatTree.leaf 1270))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1782) (NatTree.leaf 1910)) (NatTree.node (NatTree.leaf 823) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1707) (NatTree.leaf 1305)) NatTree.empty))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 469) (NatTree.leaf 584)) (NatTree.node (NatTree.leaf 584) (NatTree.leaf 1270))) (NatTree.node (NatTree.node (NatTree.leaf 1860) NatTree.empty)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3730) (NatTree.leaf 1967)) (NatTree.node (NatTree.leaf 1967) (NatTree.leaf 2916))) (NatTree.node (NatTree.node (NatTree.leaf 1608) NatTree.empty) NatTree.empty)))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 578) (NatTree.leaf 1782)) (NatTree.node (NatTree.leaf 1782) (NatTree.leaf 1910))) (NatTree.node (NatTree.node (NatTree.leaf
  3730) (NatTree.leaf 1967)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3730) NatTree.empty) (NatTree.node (NatTree.leaf 1967) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1848) NatTree.empty)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 789) (NatTree.leaf 823)) (NatTree.node (NatTree.leaf 823) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1967) (NatTree.leaf 2916))
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1967) NatTree.empty) (NatTree.node (NatTree.leaf 2916) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1431) NatTree.empty) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 712) (NatTree.leaf 776)) (NatTree.node (NatTree.leaf 1707) (NatTree.leaf 1305))) (NatTree.node (NatTree.node (NatTree.leaf 1608) NatTree.empty) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1848) NatTree.empty) (NatTree.node (NatTree.leaf 1431) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 2493) NatTree.empty) NatTree.empty))) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 197) (NatTree.leaf 1014)) (NatTree.node (NatTree.leaf 226) (NatTree.leaf 561))) (NatTree.node (NatTree.node (NatTree.leaf 578)
  (NatTree.leaf 1782)) (NatTree.node (NatTree.leaf 789) (NatTree.leaf 823)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 469) (NatTree.leaf 584)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 712) (NatTree.leaf 776))
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 226) (NatTree.leaf 561)) (NatTree.node (NatTree.leaf 581) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1782) (NatTree.leaf 1910))
  (NatTree.node (NatTree.leaf 823) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 584) (NatTree.leaf 1270)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 1707) (NatTree.leaf 1305)) NatTree.empty))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 578) (NatTree.leaf 1782)) (NatTree.node (NatTree.leaf 1782) (NatTree.leaf 1910))) (NatTree.node (NatTree.node (NatTree.leaf 3730) NatTree.empty)
  (NatTree.node (NatTree.leaf 1967) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3730) (NatTree.leaf 1967)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 1848) NatTree.empty) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 789) (NatTree.leaf 823)) (NatTree.node (NatTree.leaf 823) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1967) NatTree.empty) (NatTree.node (NatTree.leaf
  2916) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1967) (NatTree.leaf 2916)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 1431) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 469) (NatTree.leaf 584)) (NatTree.node (NatTree.leaf 584) (NatTree.leaf 1270))) (NatTree.node (NatTree.node (NatTree.leaf 3730) (NatTree.leaf 1967)) (NatTree.node
  (NatTree.leaf 1967) (NatTree.leaf 2916)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1860) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 1608) NatTree.empty) NatTree.empty))) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 712) (NatTree.leaf 776)) (NatTree.node (NatTree.leaf 1707) (NatTree.leaf 1305))) (NatTree.node (NatTree.node (NatTree.leaf 1848) NatTree.empty)
  (NatTree.node (NatTree.leaf 1431) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1608) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 2493) NatTree.empty) NatTree.empty)))
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 245) (NatTree.leaf 1406)) (NatTree.node (NatTree.leaf 204) (NatTree.leaf 406))) (NatTree.node (NatTree.node
  (NatTree.leaf 712) (NatTree.leaf 1707)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 712) (NatTree.leaf 1707)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 588) (NatTree.leaf 518)) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 204) (NatTree.leaf 406)) (NatTree.node (NatTree.leaf 329) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 776) (NatTree.leaf 1305)) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 776) (NatTree.leaf 1305)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 518) (NatTree.leaf 980)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 712) (NatTree.leaf 1707)) (NatTree.node (NatTree.leaf 776) (NatTree.leaf 1305))) (NatTree.node (NatTree.node (NatTree.leaf 1608) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 1848) (NatTree.leaf 1431)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 2493) NatTree.empty) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 712) (NatTree.leaf 1707)) (NatTree.node (NatTree.leaf 776) (NatTree.leaf 1305))) (NatTree.node (NatTree.node (NatTree.leaf 1848) (NatTree.leaf 1431)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  1608) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 2493) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 588) (NatTree.leaf
  518)) (NatTree.node (NatTree.leaf 518) (NatTree.leaf 980))) (NatTree.node (NatTree.node (NatTree.leaf 2493) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2493) NatTree.empty) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 1908) NatTree.empty) NatTree.empty))) NatTree.empty)))))

theorem consLamTree_6_perm_inv : FamPermInv 2 3 0 (fun cy => consLamTree_6.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 3 0 9 consLamTree_6 (by rfl) (by decide)

def consLamTree_7 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2140590) (NatTree.leaf 6141508)) (NatTree.node (NatTree.leaf 6141508) (NatTree.leaf 11330194)))
  (NatTree.node (NatTree.node (NatTree.leaf 2380628) (NatTree.leaf 5447153)) (NatTree.node (NatTree.leaf 5447153) (NatTree.leaf 32691288)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2857182) (NatTree.leaf 6340195))
  (NatTree.node (NatTree.leaf 6340195) (NatTree.leaf 204324248))) (NatTree.node (NatTree.node (NatTree.leaf 38101623) (NatTree.leaf 155506676)) (NatTree.node (NatTree.leaf 155506676) (NatTree.leaf 108673933))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 6141508) (NatTree.leaf 11330194)) (NatTree.node (NatTree.leaf 11330194) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7947516) (NatTree.leaf 10709640)) (NatTree.node (NatTree.leaf
  10709640) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6757456) (NatTree.leaf 21808601)) (NatTree.node (NatTree.leaf 21808601) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 17958547) (NatTree.leaf
  10518951)) (NatTree.node (NatTree.leaf 10518951) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2380628) (NatTree.leaf 5447153)) (NatTree.node (NatTree.leaf 7947516) (NatTree.leaf
  10709640))) (NatTree.node (NatTree.node (NatTree.leaf 3428624) NatTree.empty) (NatTree.node (NatTree.leaf 4227971) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf 2030514)) (NatTree.node
  (NatTree.leaf 744479257) (NatTree.leaf 3562667))) (NatTree.node (NatTree.node (NatTree.leaf 19309622) NatTree.empty) (NatTree.node (NatTree.leaf 14977135) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 5447153) (NatTree.leaf 32691288)) (NatTree.node (NatTree.leaf 10709640) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 4227971) NatTree.empty) (NatTree.node (NatTree.leaf 24238863) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 1318886211) (NatTree.leaf 3680446)) (NatTree.node (NatTree.leaf 929512642) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 2124608622) NatTree.empty) (NatTree.node (NatTree.leaf
  497312890) NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2857182) (NatTree.leaf 6340195)) (NatTree.node (NatTree.leaf 6757456) (NatTree.leaf 21808601))) (NatTree.node
  (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf 2030514)) (NatTree.node (NatTree.leaf 1318886211) (NatTree.leaf 3680446)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3547899) NatTree.empty) (NatTree.node (NatTree.leaf
  4368030) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11267422) NatTree.empty) (NatTree.node (NatTree.leaf 22497947) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6340195)
  (NatTree.leaf 204324248)) (NatTree.node (NatTree.leaf 21808601) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 744479257) (NatTree.leaf 3562667)) (NatTree.node (NatTree.leaf 929512642) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 4368030) NatTree.empty) (NatTree.node (NatTree.leaf 133696680) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 471208398) NatTree.empty) (NatTree.node (NatTree.leaf 171937719)
  NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38101623) (NatTree.leaf 155506676)) (NatTree.node (NatTree.leaf 17958547) (NatTree.leaf 10518951))) (NatTree.node (NatTree.node
  (NatTree.leaf 19309622) NatTree.empty) (NatTree.node (NatTree.leaf 2124608622) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11267422) NatTree.empty) (NatTree.node (NatTree.leaf 471208398) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 16333430) NatTree.empty) (NatTree.node (NatTree.leaf 7455474) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 155506676) (NatTree.leaf 108673933))
  (NatTree.node (NatTree.leaf 10518951) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 14977135) NatTree.empty) (NatTree.node (NatTree.leaf 497312890) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  22497947) NatTree.empty) (NatTree.node (NatTree.leaf 171937719) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7455474) NatTree.empty) (NatTree.node (NatTree.leaf 48579977) NatTree.empty))))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2380628) (NatTree.leaf 7947516)) (NatTree.node (NatTree.leaf 5447153) (NatTree.leaf 10709640))) (NatTree.node (NatTree.node (NatTree.leaf 3428624)
  (NatTree.leaf 4227971)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf 744479257)) (NatTree.node (NatTree.leaf 2030514) (NatTree.leaf 3562667))) (NatTree.node (NatTree.node (NatTree.leaf
  19309622) (NatTree.leaf 14977135)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5447153) (NatTree.leaf 10709640)) (NatTree.node (NatTree.leaf 32691288) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 4227971) (NatTree.leaf 24238863)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1318886211) (NatTree.leaf 929512642)) (NatTree.node (NatTree.leaf 3680446) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 2124608622) (NatTree.leaf 497312890)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3428624) (NatTree.leaf 4227971)) (NatTree.node (NatTree.leaf 4227971) (NatTree.leaf
  24238863))) (NatTree.node (NatTree.node (NatTree.leaf 8326603) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1481990012) (NatTree.leaf 14549584)) (NatTree.node (NatTree.leaf 14549584) (NatTree.leaf
  3583003))) (NatTree.node (NatTree.node (NatTree.leaf 34804161) NatTree.empty) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf
  744479257)) (NatTree.node (NatTree.leaf 1318886211) (NatTree.leaf 929512642))) (NatTree.node (NatTree.node (NatTree.leaf 1481990012) (NatTree.leaf 14549584)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  1500023276) NatTree.empty) (NatTree.node (NatTree.leaf 9653538) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 8778670990) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  2030514) (NatTree.leaf 3562667)) (NatTree.node (NatTree.leaf 3680446) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 14549584) (NatTree.leaf 3583003)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  9653538) NatTree.empty) (NatTree.node (NatTree.leaf 3623181) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 12459650) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 19309622) (NatTree.leaf 14977135)) (NatTree.node (NatTree.leaf 2124608622) (NatTree.leaf 497312890))) (NatTree.node (NatTree.node (NatTree.leaf 34804161) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 8778670990) NatTree.empty) (NatTree.node (NatTree.leaf 12459650) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 113234972) NatTree.empty) NatTree.empty))) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2857182) (NatTree.leaf 6757456)) (NatTree.node (NatTree.leaf 6340195) (NatTree.leaf 21808601))) (NatTree.node (NatTree.node
  (NatTree.leaf 194726396) (NatTree.leaf 1318886211)) (NatTree.node (NatTree.leaf 2030514) (NatTree.leaf 3680446)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3547899) (NatTree.leaf 4368030)) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 11267422) (NatTree.leaf 22497947)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6340195) (NatTree.leaf 21808601)) (NatTree.node (NatTree.leaf 204324248) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 744479257) (NatTree.leaf 929512642)) (NatTree.node (NatTree.leaf 3562667) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4368030) (NatTree.leaf 133696680)) NatTree.empty)
  (NatTree.node (NatTree.node (NatTree.leaf 471208398) (NatTree.leaf 171937719)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf 1318886211)) (NatTree.node
  (NatTree.leaf 744479257) (NatTree.leaf 929512642))) (NatTree.node (NatTree.node (NatTree.leaf 1481990012) NatTree.empty) (NatTree.node (NatTree.leaf 14549584) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  1500023276) (NatTree.leaf 9653538)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 8778670990) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2030514) (NatTree.leaf
  3680446)) (NatTree.node (NatTree.leaf 3562667) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 14549584) NatTree.empty) (NatTree.node (NatTree.leaf 3583003) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 9653538) (NatTree.leaf 3623181)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 12459650) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 3547899) (NatTree.leaf 4368030)) (NatTree.node (NatTree.leaf 4368030) (NatTree.leaf 133696680))) (NatTree.node (NatTree.node (NatTree.leaf 1500023276) (NatTree.leaf 9653538)) (NatTree.node (NatTree.leaf 9653538)
  (NatTree.leaf 3623181)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11375708) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 66900008) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11267422) (NatTree.leaf 22497947)) (NatTree.node (NatTree.leaf 471208398) (NatTree.leaf 171937719))) (NatTree.node (NatTree.node (NatTree.leaf 8778670990)
  NatTree.empty) (NatTree.node (NatTree.leaf 12459650) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66900008) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 65901490) NatTree.empty)
  NatTree.empty))) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38101623) (NatTree.leaf 17958547)) (NatTree.node (NatTree.leaf 155506676) (NatTree.leaf
  10518951))) (NatTree.node (NatTree.node (NatTree.leaf 19309622) (NatTree.leaf 2124608622)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11267422) (NatTree.leaf 471208398)) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 16333430) (NatTree.leaf 7455474)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 155506676) (NatTree.leaf 10518951)) (NatTree.node (NatTree.leaf 108673933)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 14977135) (NatTree.leaf 497312890)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22497947) (NatTree.leaf 171937719)) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 7455474) (NatTree.leaf 48579977)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19309622) (NatTree.leaf 2124608622)) (NatTree.node (NatTree.leaf 14977135)
  (NatTree.leaf 497312890))) (NatTree.node (NatTree.node (NatTree.leaf 34804161) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8778670990) (NatTree.leaf 12459650)) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 113234972) NatTree.empty) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11267422) (NatTree.leaf 471208398)) (NatTree.node
  (NatTree.leaf 22497947) (NatTree.leaf 171937719))) (NatTree.node (NatTree.node (NatTree.leaf 8778670990) (NatTree.leaf 12459650)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66900008) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 65901490) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16333430) (NatTree.leaf 7455474))
  (NatTree.node (NatTree.leaf 7455474) (NatTree.leaf 48579977))) (NatTree.node (NatTree.node (NatTree.leaf 113234972) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 65901490) NatTree.empty)
  NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 11179647) NatTree.empty) NatTree.empty))) NatTree.empty)))))

theorem consLamTree_7_perm_inv : FamPermInv 2 3 0 (fun cy => consLamTree_7.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 3 0 9 consLamTree_7 (by rfl) (by decide)

def consLamTree_8 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2140590) (NatTree.leaf 6141508)) (NatTree.node (NatTree.leaf 6141508) (NatTree.leaf 11330194)))
  (NatTree.node (NatTree.node (NatTree.leaf 2857182) (NatTree.leaf 6340195)) (NatTree.node (NatTree.leaf 6340195) (NatTree.leaf 204324248)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2380628) (NatTree.leaf 5447153))
  (NatTree.node (NatTree.leaf 5447153) (NatTree.leaf 32691288))) (NatTree.node (NatTree.node (NatTree.leaf 38101623) (NatTree.leaf 155506676)) (NatTree.node (NatTree.leaf 155506676) (NatTree.leaf 108673933))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 6141508) (NatTree.leaf 11330194)) (NatTree.node (NatTree.leaf 11330194) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 6757456) (NatTree.leaf 21808601)) (NatTree.node (NatTree.leaf
  21808601) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 7947516) (NatTree.leaf 10709640)) (NatTree.node (NatTree.leaf 10709640) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 17958547) (NatTree.leaf
  10518951)) (NatTree.node (NatTree.leaf 10518951) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2857182) (NatTree.leaf 6340195)) (NatTree.node (NatTree.leaf 6757456) (NatTree.leaf
  21808601))) (NatTree.node (NatTree.node (NatTree.leaf 3547899) NatTree.empty) (NatTree.node (NatTree.leaf 4368030) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf 2030514)) (NatTree.node
  (NatTree.leaf 1318886211) (NatTree.leaf 3680446))) (NatTree.node (NatTree.node (NatTree.leaf 11267422) NatTree.empty) (NatTree.node (NatTree.leaf 22497947) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 6340195) (NatTree.leaf 204324248)) (NatTree.node (NatTree.leaf 21808601) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 4368030) NatTree.empty) (NatTree.node (NatTree.leaf 133696680) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 744479257) (NatTree.leaf 3562667)) (NatTree.node (NatTree.leaf 929512642) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 471208398) NatTree.empty) (NatTree.node (NatTree.leaf 171937719)
  NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2380628) (NatTree.leaf 5447153)) (NatTree.node (NatTree.leaf 7947516) (NatTree.leaf 10709640))) (NatTree.node
  (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf 2030514)) (NatTree.node (NatTree.leaf 744479257) (NatTree.leaf 3562667)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3428624) NatTree.empty) (NatTree.node (NatTree.leaf
  4227971) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 19309622) NatTree.empty) (NatTree.node (NatTree.leaf 14977135) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5447153)
  (NatTree.leaf 32691288)) (NatTree.node (NatTree.leaf 10709640) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 1318886211) (NatTree.leaf 3680446)) (NatTree.node (NatTree.leaf 929512642) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 4227971) NatTree.empty) (NatTree.node (NatTree.leaf 24238863) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 2124608622) NatTree.empty) (NatTree.node (NatTree.leaf 497312890)
  NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38101623) (NatTree.leaf 155506676)) (NatTree.node (NatTree.leaf 17958547) (NatTree.leaf 10518951))) (NatTree.node (NatTree.node
  (NatTree.leaf 11267422) NatTree.empty) (NatTree.node (NatTree.leaf 471208398) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19309622) NatTree.empty) (NatTree.node (NatTree.leaf 2124608622) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 16333430) NatTree.empty) (NatTree.node (NatTree.leaf 7455474) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 155506676) (NatTree.leaf 108673933))
  (NatTree.node (NatTree.leaf 10518951) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 22497947) NatTree.empty) (NatTree.node (NatTree.leaf 171937719) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  14977135) NatTree.empty) (NatTree.node (NatTree.leaf 497312890) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 7455474) NatTree.empty) (NatTree.node (NatTree.leaf 48579977) NatTree.empty))))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2857182) (NatTree.leaf 6757456)) (NatTree.node (NatTree.leaf 6340195) (NatTree.leaf 21808601))) (NatTree.node (NatTree.node (NatTree.leaf 3547899)
  (NatTree.leaf 4368030)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf 1318886211)) (NatTree.node (NatTree.leaf 2030514) (NatTree.leaf 3680446))) (NatTree.node (NatTree.node (NatTree.leaf
  11267422) (NatTree.leaf 22497947)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6340195) (NatTree.leaf 21808601)) (NatTree.node (NatTree.leaf 204324248) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 4368030) (NatTree.leaf 133696680)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 744479257) (NatTree.leaf 929512642)) (NatTree.node (NatTree.leaf 3562667) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 471208398) (NatTree.leaf 171937719)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3547899) (NatTree.leaf 4368030)) (NatTree.node (NatTree.leaf 4368030) (NatTree.leaf
  133696680))) (NatTree.node (NatTree.node (NatTree.leaf 11375708) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1500023276) (NatTree.leaf 9653538)) (NatTree.node (NatTree.leaf 9653538) (NatTree.leaf
  3623181))) (NatTree.node (NatTree.node (NatTree.leaf 66900008) NatTree.empty) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf
  1318886211)) (NatTree.node (NatTree.leaf 744479257) (NatTree.leaf 929512642))) (NatTree.node (NatTree.node (NatTree.leaf 1500023276) (NatTree.leaf 9653538)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  1481990012) NatTree.empty) (NatTree.node (NatTree.leaf 14549584) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 8778670990) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  2030514) (NatTree.leaf 3680446)) (NatTree.node (NatTree.leaf 3562667) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9653538) (NatTree.leaf 3623181)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  14549584) NatTree.empty) (NatTree.node (NatTree.leaf 3583003) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 12459650) NatTree.empty) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 11267422) (NatTree.leaf 22497947)) (NatTree.node (NatTree.leaf 471208398) (NatTree.leaf 171937719))) (NatTree.node (NatTree.node (NatTree.leaf 66900008) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 8778670990) NatTree.empty) (NatTree.node (NatTree.leaf 12459650) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 65901490) NatTree.empty) NatTree.empty))) NatTree.empty)))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2380628) (NatTree.leaf 7947516)) (NatTree.node (NatTree.leaf 5447153) (NatTree.leaf 10709640))) (NatTree.node (NatTree.node (NatTree.leaf
  194726396) (NatTree.leaf 744479257)) (NatTree.node (NatTree.leaf 2030514) (NatTree.leaf 3562667)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3428624) (NatTree.leaf 4227971)) NatTree.empty) (NatTree.node (NatTree.node
  (NatTree.leaf 19309622) (NatTree.leaf 14977135)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5447153) (NatTree.leaf 10709640)) (NatTree.node (NatTree.leaf 32691288) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 1318886211) (NatTree.leaf 929512642)) (NatTree.node (NatTree.leaf 3680446) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4227971) (NatTree.leaf 24238863)) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 2124608622) (NatTree.leaf 497312890)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 194726396) (NatTree.leaf 744479257)) (NatTree.node (NatTree.leaf
  1318886211) (NatTree.leaf 929512642))) (NatTree.node (NatTree.node (NatTree.leaf 1500023276) NatTree.empty) (NatTree.node (NatTree.leaf 9653538) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1481990012)
  (NatTree.leaf 14549584)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 8778670990) NatTree.empty) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2030514) (NatTree.leaf 3562667))
  (NatTree.node (NatTree.leaf 3680446) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 9653538) NatTree.empty) (NatTree.node (NatTree.leaf 3623181) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14549584)
  (NatTree.leaf 3583003)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 12459650) NatTree.empty) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3428624)
  (NatTree.leaf 4227971)) (NatTree.node (NatTree.leaf 4227971) (NatTree.leaf 24238863))) (NatTree.node (NatTree.node (NatTree.leaf 1481990012) (NatTree.leaf 14549584)) (NatTree.node (NatTree.leaf 14549584) (NatTree.leaf 3583003))))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8326603) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 34804161) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 19309622) (NatTree.leaf 14977135)) (NatTree.node (NatTree.leaf 2124608622) (NatTree.leaf 497312890))) (NatTree.node (NatTree.node (NatTree.leaf 8778670990) NatTree.empty) (NatTree.node
  (NatTree.leaf 12459650) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 34804161) NatTree.empty) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 113234972) NatTree.empty) NatTree.empty))) NatTree.empty)))
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 38101623) (NatTree.leaf 17958547)) (NatTree.node (NatTree.leaf 155506676) (NatTree.leaf 10518951))) (NatTree.node
  (NatTree.node (NatTree.leaf 11267422) (NatTree.leaf 471208398)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19309622) (NatTree.leaf 2124608622)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf
  16333430) (NatTree.leaf 7455474)) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 155506676) (NatTree.leaf 10518951)) (NatTree.node (NatTree.leaf 108673933) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 22497947) (NatTree.leaf 171937719)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14977135) (NatTree.leaf 497312890)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf 7455474)
  (NatTree.leaf 48579977)) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11267422) (NatTree.leaf 471208398)) (NatTree.node (NatTree.leaf 22497947) (NatTree.leaf 171937719)))
  (NatTree.node (NatTree.node (NatTree.leaf 66900008) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8778670990) (NatTree.leaf 12459650)) NatTree.empty) (NatTree.node (NatTree.node (NatTree.leaf
  65901490) NatTree.empty) NatTree.empty))) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 19309622) (NatTree.leaf 2124608622)) (NatTree.node (NatTree.leaf 14977135)
  (NatTree.leaf 497312890))) (NatTree.node (NatTree.node (NatTree.leaf 8778670990) (NatTree.leaf 12459650)) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 34804161) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 113234972) NatTree.empty) NatTree.empty))) NatTree.empty) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 16333430) (NatTree.leaf 7455474)) (NatTree.node (NatTree.leaf
  7455474) (NatTree.leaf 48579977))) (NatTree.node (NatTree.node (NatTree.leaf 65901490) NatTree.empty) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 113234972) NatTree.empty) NatTree.empty) (NatTree.node
  (NatTree.node (NatTree.leaf 11179647) NatTree.empty) NatTree.empty))) NatTree.empty)))))

theorem consLamTree_8_perm_inv : FamPermInv 2 3 0 (fun cy => consLamTree_8.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 3 0 9 consLamTree_8 (by rfl) (by decide)

def consLamTree_9 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 745283) (NatTree.leaf 3246479)) (NatTree.node (NatTree.leaf 785263) (NatTree.leaf 2925167))) (NatTree.node (NatTree.node (NatTree.leaf 785263)
  (NatTree.leaf 2925167)) (NatTree.node (NatTree.leaf 11509055) (NatTree.leaf 58362932)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 785263) (NatTree.leaf 2925167)) (NatTree.node (NatTree.leaf 1619131) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 210998002) (NatTree.leaf 801386)) (NatTree.node (NatTree.leaf 4309168933) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 785263) (NatTree.leaf 2925167))
  (NatTree.node (NatTree.leaf 210998002) (NatTree.leaf 801386))) (NatTree.node (NatTree.node (NatTree.leaf 1619131) NatTree.empty) (NatTree.node (NatTree.leaf 4309168933) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 11509055) (NatTree.leaf 58362932)) (NatTree.node (NatTree.leaf 4309168933) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 4309168933) NatTree.empty) (NatTree.node (NatTree.leaf 33138008) NatTree.empty)))))

theorem consLamTree_9_perm_inv : FamPermInv 2 2 0 (fun cy => consLamTree_9.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 2 0 5 consLamTree_9 (by rfl) (by decide)

def consLamTree_10 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 57568) (NatTree.leaf 294206)) (NatTree.node (NatTree.leaf 70535) (NatTree.leaf 183424))) (NatTree.node (NatTree.node (NatTree.leaf 70535) (NatTree.leaf
  183424)) (NatTree.node (NatTree.leaf 469271) (NatTree.leaf 328689)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70535) (NatTree.leaf 183424)) (NatTree.node (NatTree.leaf 192474) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 481668) (NatTree.leaf 117124)) (NatTree.node (NatTree.leaf 504031) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70535) (NatTree.leaf 183424)) (NatTree.node (NatTree.leaf 481668)
  (NatTree.leaf 117124))) (NatTree.node (NatTree.node (NatTree.leaf 192474) NatTree.empty) (NatTree.node (NatTree.leaf 504031) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 469271) (NatTree.leaf 328689))
  (NatTree.node (NatTree.leaf 504031) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 504031) NatTree.empty) (NatTree.node (NatTree.leaf 2414659) NatTree.empty)))))

theorem consLamTree_10_perm_inv : FamPermInv 2 2 0 (fun cy => consLamTree_10.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 2 0 5 consLamTree_10 (by rfl) (by decide)

def consLamTree_11 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5285) (NatTree.leaf 17870)) (NatTree.node (NatTree.leaf 97382) (NatTree.leaf 137553))) (NatTree.node (NatTree.node (NatTree.leaf 97382) (NatTree.leaf
  137553)) (NatTree.node (NatTree.leaf 11023) (NatTree.leaf 17108)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 97382) (NatTree.leaf 137553)) (NatTree.node (NatTree.leaf 282935) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 10350327908) (NatTree.leaf 3436485)) (NatTree.node (NatTree.leaf 11147314197) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 97382) (NatTree.leaf 137553)) (NatTree.node (NatTree.leaf
  10350327908) (NatTree.leaf 3436485))) (NatTree.node (NatTree.node (NatTree.leaf 282935) NatTree.empty) (NatTree.node (NatTree.leaf 11147314197) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 11023) (NatTree.leaf
  17108)) (NatTree.node (NatTree.leaf 11147314197) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 11147314197) NatTree.empty) (NatTree.node (NatTree.leaf 35950) NatTree.empty)))))

theorem consLamTree_11_perm_inv : FamPermInv 2 2 0 (fun cy => consLamTree_11.getD 0 (cy >>> 1)) :=
  famPermInv_of_tree 2 2 0 5 consLamTree_11 (by rfl) (by decide)

end Erdos128

end