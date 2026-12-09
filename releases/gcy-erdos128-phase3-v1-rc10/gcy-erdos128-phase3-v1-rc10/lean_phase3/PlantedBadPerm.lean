module

public import Erdos128.CensusStep7a

@[expose] public section

namespace PlantedBadPerm

open Erdos128

def flipMask1Perm (mt : MaskTree) (depth : Nat) : MaskTree :=
  match depth, mt with
  | 0, .leaf v => .leaf (v ^^^ (1 <<< 9))
  | d + 1, .node lo hi =>
    if d == 6 then .node lo (flipMask1Perm hi d)
    else .node (flipMask1Perm lo d) hi
  | _, other => other

def flipI0Mask1 (st : StepTree) (depth : Nat) : StepTree :=
  match depth, st with
  | 0, .leaf mt => .leaf (flipMask1Perm mt 7)
  | d + 1, .node lo hi => .node (flipI0Mask1 lo d) hi
  | _, other => other

/-- Planted negative control (`PF3` variant): flip 1 vertex in a `k = 7 -> 8` extension
    permutation (`i = 0, mask = 1`). Must fail closed (`EXIT=1`) inside kernel `decide`. -/
theorem planted_bad_perm :
    checkStepRange 7 0 5 410 canonCodes7 canonCodes8 (flipI0Mask1 stepTree7a 7) = true := by
  decide

end PlantedBadPerm

end
