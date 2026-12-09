module

public import Erdos128.CensusStep7d

@[expose] public section

namespace PlantedDropHost409

open Erdos128

/-- Planted negative control (`PF3` variant): drop canonical host #409 (`nNext = 409` instead
    of `410`) in `k = 7 -> 8`. Must fail closed (`EXIT=1`) inside kernel `decide`. -/
theorem planted_drop_host_409 :
    checkStepRange 7 81 107 409 canonCodes7 canonCodes8 stepTree7d = true := by
  decide

end PlantedDropHost409

end
