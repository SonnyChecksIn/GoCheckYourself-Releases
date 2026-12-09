import WalkCore
import N8IntegerCertificates
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open FiniteLadder
namespace ContinuationCases
def adjacency (twisted : Bool) (removed : List Nat) : IM 16 := fun i j => (IntegerLadderCertificate.graphI 8 twisted removed)[i.val]![j.val]!
namespace case_twisted_2_3
def W : IM 16 := fun i j => n8_twisted_2_3.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_2_3.p[i.val]!
def C : IV 16 := fun i => n8_twisted_2_3.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [2,3]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 6 223554 5 6 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [2,3])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/6) ((5:ℝ)/6) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 6 223554 5 6 typed.1 typed.2)
#print axioms result
end case_twisted_2_3
namespace case_twisted_2_4
def W : IM 16 := fun i j => n8_twisted_2_4.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_2_4.p[i.val]!
def C : IV 16 := fun i => n8_twisted_2_4.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [2,4]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 19864 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [2,4])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 19864 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_2_4
namespace case_twisted_2_6
def W : IM 16 := fun i j => n8_twisted_2_6.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_2_6.p[i.val]!
def C : IV 16 := fun i => n8_twisted_2_6.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [2,6]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 2 7540 1 2 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [2,6])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/2) ((1:ℝ)/2) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 2 7540 1 2 typed.1 typed.2)
#print axioms result
end case_twisted_2_6
namespace case_twisted_2_7
def W : IM 16 := fun i j => n8_twisted_2_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_2_7.p[i.val]!
def C : IV 16 := fun i => n8_twisted_2_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [2,7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 32517246 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [2,7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 32517246 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_2_7
namespace case_twisted_2_8
def W : IM 16 := fun i j => n8_twisted_2_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_2_8.p[i.val]!
def C : IV 16 := fun i => n8_twisted_2_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [2,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 22 946 5 11 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [2,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/22) ((5:ℝ)/11) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 22 946 5 11 typed.1 typed.2)
#print axioms result
end case_twisted_2_8
namespace case_twisted_2
def W : IM 16 := fun i j => n8_twisted_2.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_2.p[i.val]!
def C : IV 16 := fun i => n8_twisted_2.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [2]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 142153490 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [2])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 142153490 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_2
namespace case_twisted_3_4
def W : IM 16 := fun i j => n8_twisted_3_4.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_3_4.p[i.val]!
def C : IV 16 := fun i => n8_twisted_3_4.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [3,4]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 10 171018810 9 10 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [3,4])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/10) ((9:ℝ)/10) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 10 171018810 9 10 typed.1 typed.2)
#print axioms result
end case_twisted_3_4
namespace case_twisted_3_6
def W : IM 16 := fun i j => n8_twisted_3_6.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_3_6.p[i.val]!
def C : IV 16 := fun i => n8_twisted_3_6.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [3,6]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 32517246 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [3,6])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 32517246 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_3_6
namespace case_twisted_3_7
def W : IM 16 := fun i j => n8_twisted_3_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_3_7.p[i.val]!
def C : IV 16 := fun i => n8_twisted_3_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [3,7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 2 290 1 2 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [3,7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/2) ((1:ℝ)/2) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 2 290 1 2 typed.1 typed.2)
#print axioms result
end case_twisted_3_7
namespace case_twisted_3_8
def W : IM 16 := fun i j => n8_twisted_3_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_3_8.p[i.val]!
def C : IV 16 := fun i => n8_twisted_3_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [3,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 32517246 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [3,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 32517246 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_3_8
namespace case_twisted_3
def W : IM 16 := fun i j => n8_twisted_3.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_3.p[i.val]!
def C : IV 16 := fun i => n8_twisted_3.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [3]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 39542 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [3])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 39542 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_3
namespace case_twisted_4_6
def W : IM 16 := fun i j => n8_twisted_4_6.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_4_6.p[i.val]!
def C : IV 16 := fun i => n8_twisted_4_6.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [4,6]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 2 3056 1 2 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [4,6])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/2) ((1:ℝ)/2) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 2 3056 1 2 typed.1 typed.2)
#print axioms result
end case_twisted_4_6
namespace case_twisted_4_7
def W : IM 16 := fun i j => n8_twisted_4_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_4_7.p[i.val]!
def C : IV 16 := fun i => n8_twisted_4_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [4,7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 32517246 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [4,7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 32517246 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_4_7
namespace case_twisted_4_8
def W : IM 16 := fun i j => n8_twisted_4_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_4_8.p[i.val]!
def C : IV 16 := fun i => n8_twisted_4_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [4,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 2 7540 1 2 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [4,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/2) ((1:ℝ)/2) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 2 7540 1 2 typed.1 typed.2)
#print axioms result
end case_twisted_4_8
namespace case_twisted_4
def W : IM 16 := fun i j => n8_twisted_4.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_4.p[i.val]!
def C : IV 16 := fun i => n8_twisted_4.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [4]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 10 142153490 9 10 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [4])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/10) ((9:ℝ)/10) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 10 142153490 9 10 typed.1 typed.2)
#print axioms result
end case_twisted_4
namespace case_twisted_6_7
def W : IM 16 := fun i j => n8_twisted_6_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_6_7.p[i.val]!
def C : IV 16 := fun i => n8_twisted_6_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [6,7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 10 171018810 9 10 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [6,7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/10) ((9:ℝ)/10) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 10 171018810 9 10 typed.1 typed.2)
#print axioms result
end case_twisted_6_7
namespace case_twisted_6_8
def W : IM 16 := fun i j => n8_twisted_6_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_6_8.p[i.val]!
def C : IV 16 := fun i => n8_twisted_6_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [6,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 11 77572 9 11 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [6,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/11) ((9:ℝ)/11) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 11 77572 9 11 typed.1 typed.2)
#print axioms result
end case_twisted_6_8
namespace case_twisted_6
def W : IM 16 := fun i j => n8_twisted_6.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_6.p[i.val]!
def C : IV 16 := fun i => n8_twisted_6.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [6]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 10 284306980 9 10 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [6])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/10) ((9:ℝ)/10) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 10 284306980 9 10 typed.1 typed.2)
#print axioms result
end case_twisted_6
namespace case_twisted_7_8
def W : IM 16 := fun i j => n8_twisted_7_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_7_8.p[i.val]!
def C : IV 16 := fun i => n8_twisted_7_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [7,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 6 223554 5 6 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [7,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/6) ((5:ℝ)/6) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 6 223554 5 6 typed.1 typed.2)
#print axioms result
end case_twisted_7_8
namespace case_twisted_7
def W : IM 16 := fun i j => n8_twisted_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_7.p[i.val]!
def C : IV 16 := fun i => n8_twisted_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 7190 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 7190 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_7
namespace case_twisted_8
def W : IM 16 := fun i j => n8_twisted_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_8.p[i.val]!
def C : IV 16 := fun i => n8_twisted_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true [8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 284306980 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 284306980 1 1 typed.1 typed.2)
#print axioms result
end case_twisted_8
namespace case_twisted_intact
def W : IM 16 := fun i j => n8_twisted_intact.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_twisted_intact.p[i.val]!
def C : IV 16 := fun i => n8_twisted_intact.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency true []) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 2 3298 1 2 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency true [])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/2) ((1:ℝ)/2) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 2 3298 1 2 typed.1 typed.2)
#print axioms result
end case_twisted_intact
namespace case_untwisted_2_3
def W : IM 16 := fun i j => n8_untwisted_2_3.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_2_3.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_2_3.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [2,3]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 6 12 5 6 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [2,3])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/6) ((5:ℝ)/6) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 6 12 5 6 typed.1 typed.2)
#print axioms result
end case_untwisted_2_3
namespace case_untwisted_2_4
def W : IM 16 := fun i j => n8_untwisted_2_4.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_2_4.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_2_4.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [2,4]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 370 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [2,4])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 370 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_2_4
namespace case_untwisted_2_6
def W : IM 16 := fun i j => n8_untwisted_2_6.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_2_6.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_2_6.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [2,6]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 448 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [2,6])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 448 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_2_6
namespace case_untwisted_2_7
def W : IM 16 := fun i j => n8_untwisted_2_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_2_7.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_2_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [2,7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 3050 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [2,7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 3050 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_2_7
namespace case_untwisted_2_8
def W : IM 16 := fun i j => n8_untwisted_2_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_2_8.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_2_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [2,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 740 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [2,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 740 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_2_8
namespace case_untwisted_2
def W : IM 16 := fun i j => n8_untwisted_2.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_2.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_2.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [2]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 5424 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [2])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 5424 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_2
namespace case_untwisted_3_4
def W : IM 16 := fun i j => n8_untwisted_3_4.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_3_4.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_3_4.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [3,4]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 608 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [3,4])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 608 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_3_4
namespace case_untwisted_3_6
def W : IM 16 := fun i j => n8_untwisted_3_6.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_3_6.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_3_6.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [3,6]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 3050 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [3,6])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 3050 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_3_6
namespace case_untwisted_3_7
def W : IM 16 := fun i j => n8_untwisted_3_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_3_7.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_3_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [3,7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 32 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [3,7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 32 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_3_7
namespace case_untwisted_3_8
def W : IM 16 := fun i j => n8_untwisted_3_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_3_8.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_3_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [3,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 3050 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [3,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 3050 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_3_8
namespace case_untwisted_3
def W : IM 16 := fun i j => n8_untwisted_3.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_3.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_3.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [3]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 72 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [3])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 72 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_3
namespace case_untwisted_4_6
def W : IM 16 := fun i j => n8_untwisted_4_6.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_4_6.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_4_6.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [4,6]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 740 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [4,6])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 740 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_4_6
namespace case_untwisted_4_7
def W : IM 16 := fun i j => n8_untwisted_4_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_4_7.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_4_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [4,7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 3050 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [4,7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 3050 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_4_7
namespace case_untwisted_4_8
def W : IM 16 := fun i j => n8_untwisted_4_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_4_8.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_4_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [4,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 448 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [4,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 448 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_4_8
namespace case_untwisted_4
def W : IM 16 := fun i j => n8_untwisted_4.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_4.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_4.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [4]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 5424 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [4])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 5424 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_4
namespace case_untwisted_6_7
def W : IM 16 := fun i j => n8_untwisted_6_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_6_7.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_6_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [6,7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 608 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [6,7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 608 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_6_7
namespace case_untwisted_6_8
def W : IM 16 := fun i j => n8_untwisted_6_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_6_8.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_6_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [6,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 370 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [6,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 370 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_6_8
namespace case_untwisted_6
def W : IM 16 := fun i j => n8_untwisted_6.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_6.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_6.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [6]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 5424 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [6])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 5424 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_6
namespace case_untwisted_7_8
def W : IM 16 := fun i j => n8_untwisted_7_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_7_8.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_7_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [7,8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 6 12 5 6 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [7,8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/6) ((5:ℝ)/6) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 6 12 5 6 typed.1 typed.2)
#print axioms result
end case_untwisted_7_8
namespace case_untwisted_7
def W : IM 16 := fun i j => n8_untwisted_7.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_7.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_7.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [7]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 72 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [7])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 72 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_7
namespace case_untwisted_8
def W : IM 16 := fun i j => n8_untwisted_8.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_8.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_8.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false [8]) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 1 5424 1 1 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [8])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/1) ((1:ℝ)/1) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 1 5424 1 1 typed.1 typed.2)
#print axioms result
end case_untwisted_8
namespace case_untwisted_intact
def W : IM 16 := fun i j => n8_untwisted_intact.cols[j.val]![i.val]!
def P : IV 16 := fun i => n8_untwisted_intact.p[i.val]!
def C : IV 16 := fun i => n8_untwisted_intact.c[i.val]!
theorem typed : WalkTable (by decide : 0<16) (adjacency false []) W (FiniteLadder.unitI 16 12) ∧ DataCertificate W (FiniteLadder.unitI 16 0) P C 6 24 2 3 := by decide +kernel
theorem result : ProjectionClaim (receiverMatrix (realM (adjacency false [])) (realV (FiniteLadder.unitI 16 12))) (realV (FiniteLadder.unitI 16 0)) (fun i => (P i:ℝ)/6) ((2:ℝ)/3) := by simpa using (projection_of_receiver_walks (by decide) _ W _ _ P C 6 24 2 3 typed.1 typed.2)
#print axioms result
end case_untwisted_intact
end ContinuationCases
