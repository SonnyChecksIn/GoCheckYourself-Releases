/- Subtrees of the W(2;4) = 35 search at depth 6. Generated. -/
import VdwDefs

namespace Erdos1186.LemmaB

-- Local heartbeat raise: each lemma is a kernel evaluation of one part of the finite search or grid;
-- the default 200000 is too low, so the work is split and each part gets this local allowance.
set_option maxHeartbeats 4000000 in
theorem vdw_node_100111 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 true) 1 false) 2 false) 3 true) 4 true) 5 true) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_100110 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 true) 1 false) 2 false) 3 true) 4 true) 5 false) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_100101 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 true) 1 false) 2 false) 3 true) 4 false) 5 true) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_100100 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 true) 1 false) 2 false) 3 true) 4 false) 5 false) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_100011 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 true) 1 false) 2 false) 3 false) 4 true) 5 true) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem vdw_node_100010 : search 11 29 6 (setAt (setAt (setAt (setAt (setAt (setAt (fun _ => false) 0 true) 1 false) 2 false) 3 false) 4 true) 5 false) = true := by decide +kernel

end Erdos1186.LemmaB
