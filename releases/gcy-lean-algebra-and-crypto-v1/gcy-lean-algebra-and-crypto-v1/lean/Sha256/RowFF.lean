/- Author: Sonny. The exact 256-bit digest, proved by ordinary decide. -/
import ShaReference
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
namespace GCY.Sha256Reference
open GCY.ShaReference
theorem row_ff : referenceH (asciiPair false false) = observedQ false false := by decide
#print axioms row_ff
end GCY.Sha256Reference
