/- Author: Sonny. Ordinary decide. Two padded blocks. -/
import NistVectors
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
namespace GCY.Sha256Reference
theorem nist_two_correct : hashNat nistTwo = nistTwoExpected := by decide
#print axioms nist_two_correct
end GCY.Sha256Reference
