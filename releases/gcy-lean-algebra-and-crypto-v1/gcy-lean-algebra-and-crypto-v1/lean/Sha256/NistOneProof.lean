/- Author: Sonny. Ordinary decide. No native evaluation proof bridge. -/
import NistVectors
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
namespace GCY.Sha256Reference
theorem nist_one_correct : hashNat nistOne = nistOneExpected := by decide
#print axioms nist_one_correct
end GCY.Sha256Reference
