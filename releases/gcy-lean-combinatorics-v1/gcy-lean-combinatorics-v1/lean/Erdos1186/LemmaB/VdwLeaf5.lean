/- Subtrees of the W(2;4) = 35 search at depth 6. Generated. -/
import VdwDefs

namespace Erdos1186.LemmaB

-- Local heartbeat raise: each lemma is a kernel evaluation of one part of the finite search or grid;
-- the default 200000 is too low, so the work is split and each part gets this local allowance.
set_option maxHeartbeats 4000000 in
theorem vdw_node_010111 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 false) 1 true) 2 false) 3 true) 4 true) 5 true) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_010110 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 false) 1 true) 2 false) 3 true) 4 true) 5 false) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_010101 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 false) 1 true) 2 false) 3 true) 4 false) 5 true) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_010100 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 false) 1 true) 2 false) 3 true) 4 false) 5 false) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_010011 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 false) 1 true) 2 false) 3 false) 4 true) 5 true) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_010010 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 false) 1 true) 2 false) 3 false) 4 true) 5 false) = true := by decide +kernel

end Erdos1186.LemmaB
