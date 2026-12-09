import C2Dynamics
import N8Semantics

/-! Actual C2 graph and all 44 accepted projection rows. -/
noncomputable section
open Matrix Filter Topology NormedSpace
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace C2Closure

def c2Source : Fin 16 → ℝ := FiniteLadder.realV (FiniteLadder.unitI 16 0)
def c2Receiver : Fin 16 → ℝ := FiniteLadder.realV (FiniteLadder.unitI 16 12)
def c2Matrix (twisted : Bool) (removed : List ℕ) : Matrix (Fin 16) (Fin 16) ℝ :=
  FiniteLadder.realM (ContinuationCases.adjacency twisted removed)
def c2Capture (twisted : Bool) (removed : List ℕ) (γ t : ℝ) : ℝ :=
  1 - ‖exp (t • BridgeProof.gen (operator (c2Matrix twisted removed)) (eC c2Receiver) γ)
    (eC c2Source)‖ ^ 2

lemma c2_source_unit : dotProduct c2Source c2Source = 1 := by
  norm_num [c2Source,FiniteLadder.realV,FiniteLadder.unitI,dotProduct,Fin.sum_univ_succ]

lemma twisted_2_3_symmetric : ∀ i j, c2Matrix true [2,3] i j = c2Matrix true [2,3] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [2,3] i j =
      ContinuationCases.adjacency true [2,3] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_2_3_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [2,3] γ t) atTop (𝓝 ((5 : ℝ)/6)) := by
  exact capture_from_real_certificate (c2Matrix true [2,3]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_2_3.P i : ℝ)/6) ((5 : ℝ)/6)
    twisted_2_3_symmetric c2_source_unit ContinuationCases.case_twisted_2_3.result γ hγ

theorem twisted_2_3_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,3]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,3]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,3]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,3]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_2_3.result

lemma twisted_2_4_symmetric : ∀ i j, c2Matrix true [2,4] i j = c2Matrix true [2,4] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [2,4] i j =
      ContinuationCases.adjacency true [2,4] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_2_4_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [2,4] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [2,4]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_2_4.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_2_4_symmetric c2_source_unit ContinuationCases.case_twisted_2_4.result γ hγ

theorem twisted_2_4_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,4]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,4]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,4]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,4]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_2_4.result

lemma twisted_2_6_symmetric : ∀ i j, c2Matrix true [2,6] i j = c2Matrix true [2,6] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [2,6] i j =
      ContinuationCases.adjacency true [2,6] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_2_6_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [2,6] γ t) atTop (𝓝 ((1 : ℝ)/2)) := by
  exact capture_from_real_certificate (c2Matrix true [2,6]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_2_6.P i : ℝ)/2) ((1 : ℝ)/2)
    twisted_2_6_symmetric c2_source_unit ContinuationCases.case_twisted_2_6.result γ hγ

theorem twisted_2_6_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,6]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,6]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,6]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,6]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_2_6.result

lemma twisted_2_7_symmetric : ∀ i j, c2Matrix true [2,7] i j = c2Matrix true [2,7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [2,7] i j =
      ContinuationCases.adjacency true [2,7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_2_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [2,7] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [2,7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_2_7.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_2_7_symmetric c2_source_unit ContinuationCases.case_twisted_2_7.result γ hγ

theorem twisted_2_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_2_7.result

lemma twisted_2_8_symmetric : ∀ i j, c2Matrix true [2,8] i j = c2Matrix true [2,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [2,8] i j =
      ContinuationCases.adjacency true [2,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_2_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [2,8] γ t) atTop (𝓝 ((5 : ℝ)/11)) := by
  exact capture_from_real_certificate (c2Matrix true [2,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_2_8.P i : ℝ)/22) ((5 : ℝ)/11)
    twisted_2_8_symmetric c2_source_unit ContinuationCases.case_twisted_2_8.result γ hγ

theorem twisted_2_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_2_8.result

lemma twisted_2_symmetric : ∀ i j, c2Matrix true [2] i j = c2Matrix true [2] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [2] i j =
      ContinuationCases.adjacency true [2] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_2_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [2] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [2]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_2.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_2_symmetric c2_source_unit ContinuationCases.case_twisted_2.result γ hγ

theorem twisted_2_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [2]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [2]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_2.result

lemma twisted_3_4_symmetric : ∀ i j, c2Matrix true [3,4] i j = c2Matrix true [3,4] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [3,4] i j =
      ContinuationCases.adjacency true [3,4] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_3_4_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [3,4] γ t) atTop (𝓝 ((9 : ℝ)/10)) := by
  exact capture_from_real_certificate (c2Matrix true [3,4]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_3_4.P i : ℝ)/10) ((9 : ℝ)/10)
    twisted_3_4_symmetric c2_source_unit ContinuationCases.case_twisted_3_4.result γ hγ

theorem twisted_3_4_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3,4]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3,4]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3,4]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3,4]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_3_4.result

lemma twisted_3_6_symmetric : ∀ i j, c2Matrix true [3,6] i j = c2Matrix true [3,6] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [3,6] i j =
      ContinuationCases.adjacency true [3,6] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_3_6_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [3,6] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [3,6]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_3_6.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_3_6_symmetric c2_source_unit ContinuationCases.case_twisted_3_6.result γ hγ

theorem twisted_3_6_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3,6]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3,6]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3,6]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3,6]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_3_6.result

lemma twisted_3_7_symmetric : ∀ i j, c2Matrix true [3,7] i j = c2Matrix true [3,7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [3,7] i j =
      ContinuationCases.adjacency true [3,7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_3_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [3,7] γ t) atTop (𝓝 ((1 : ℝ)/2)) := by
  exact capture_from_real_certificate (c2Matrix true [3,7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_3_7.P i : ℝ)/2) ((1 : ℝ)/2)
    twisted_3_7_symmetric c2_source_unit ContinuationCases.case_twisted_3_7.result γ hγ

theorem twisted_3_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3,7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3,7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3,7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3,7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_3_7.result

lemma twisted_3_8_symmetric : ∀ i j, c2Matrix true [3,8] i j = c2Matrix true [3,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [3,8] i j =
      ContinuationCases.adjacency true [3,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_3_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [3,8] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [3,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_3_8.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_3_8_symmetric c2_source_unit ContinuationCases.case_twisted_3_8.result γ hγ

theorem twisted_3_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_3_8.result

lemma twisted_3_symmetric : ∀ i j, c2Matrix true [3] i j = c2Matrix true [3] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [3] i j =
      ContinuationCases.adjacency true [3] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_3_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [3] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [3]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_3.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_3_symmetric c2_source_unit ContinuationCases.case_twisted_3.result γ hγ

theorem twisted_3_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [3]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [3]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_3.result

lemma twisted_4_6_symmetric : ∀ i j, c2Matrix true [4,6] i j = c2Matrix true [4,6] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [4,6] i j =
      ContinuationCases.adjacency true [4,6] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_4_6_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [4,6] γ t) atTop (𝓝 ((1 : ℝ)/2)) := by
  exact capture_from_real_certificate (c2Matrix true [4,6]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_4_6.P i : ℝ)/2) ((1 : ℝ)/2)
    twisted_4_6_symmetric c2_source_unit ContinuationCases.case_twisted_4_6.result γ hγ

theorem twisted_4_6_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [4,6]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [4,6]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [4,6]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [4,6]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_4_6.result

lemma twisted_4_7_symmetric : ∀ i j, c2Matrix true [4,7] i j = c2Matrix true [4,7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [4,7] i j =
      ContinuationCases.adjacency true [4,7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_4_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [4,7] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [4,7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_4_7.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_4_7_symmetric c2_source_unit ContinuationCases.case_twisted_4_7.result γ hγ

theorem twisted_4_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [4,7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [4,7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [4,7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [4,7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_4_7.result

lemma twisted_4_8_symmetric : ∀ i j, c2Matrix true [4,8] i j = c2Matrix true [4,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [4,8] i j =
      ContinuationCases.adjacency true [4,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_4_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [4,8] γ t) atTop (𝓝 ((1 : ℝ)/2)) := by
  exact capture_from_real_certificate (c2Matrix true [4,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_4_8.P i : ℝ)/2) ((1 : ℝ)/2)
    twisted_4_8_symmetric c2_source_unit ContinuationCases.case_twisted_4_8.result γ hγ

theorem twisted_4_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [4,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [4,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [4,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [4,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_4_8.result

lemma twisted_4_symmetric : ∀ i j, c2Matrix true [4] i j = c2Matrix true [4] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [4] i j =
      ContinuationCases.adjacency true [4] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_4_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [4] γ t) atTop (𝓝 ((9 : ℝ)/10)) := by
  exact capture_from_real_certificate (c2Matrix true [4]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_4.P i : ℝ)/10) ((9 : ℝ)/10)
    twisted_4_symmetric c2_source_unit ContinuationCases.case_twisted_4.result γ hγ

theorem twisted_4_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [4]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [4]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [4]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [4]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_4.result

lemma twisted_6_7_symmetric : ∀ i j, c2Matrix true [6,7] i j = c2Matrix true [6,7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [6,7] i j =
      ContinuationCases.adjacency true [6,7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_6_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [6,7] γ t) atTop (𝓝 ((9 : ℝ)/10)) := by
  exact capture_from_real_certificate (c2Matrix true [6,7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_6_7.P i : ℝ)/10) ((9 : ℝ)/10)
    twisted_6_7_symmetric c2_source_unit ContinuationCases.case_twisted_6_7.result γ hγ

theorem twisted_6_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [6,7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [6,7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [6,7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [6,7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_6_7.result

lemma twisted_6_8_symmetric : ∀ i j, c2Matrix true [6,8] i j = c2Matrix true [6,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [6,8] i j =
      ContinuationCases.adjacency true [6,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_6_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [6,8] γ t) atTop (𝓝 ((9 : ℝ)/11)) := by
  exact capture_from_real_certificate (c2Matrix true [6,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_6_8.P i : ℝ)/11) ((9 : ℝ)/11)
    twisted_6_8_symmetric c2_source_unit ContinuationCases.case_twisted_6_8.result γ hγ

theorem twisted_6_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [6,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [6,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [6,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [6,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_6_8.result

lemma twisted_6_symmetric : ∀ i j, c2Matrix true [6] i j = c2Matrix true [6] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [6] i j =
      ContinuationCases.adjacency true [6] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_6_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [6] γ t) atTop (𝓝 ((9 : ℝ)/10)) := by
  exact capture_from_real_certificate (c2Matrix true [6]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_6.P i : ℝ)/10) ((9 : ℝ)/10)
    twisted_6_symmetric c2_source_unit ContinuationCases.case_twisted_6.result γ hγ

theorem twisted_6_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [6]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [6]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [6]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [6]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_6.result

lemma twisted_7_8_symmetric : ∀ i j, c2Matrix true [7,8] i j = c2Matrix true [7,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [7,8] i j =
      ContinuationCases.adjacency true [7,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_7_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [7,8] γ t) atTop (𝓝 ((5 : ℝ)/6)) := by
  exact capture_from_real_certificate (c2Matrix true [7,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_7_8.P i : ℝ)/6) ((5 : ℝ)/6)
    twisted_7_8_symmetric c2_source_unit ContinuationCases.case_twisted_7_8.result γ hγ

theorem twisted_7_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [7,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [7,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [7,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [7,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_7_8.result

lemma twisted_7_symmetric : ∀ i j, c2Matrix true [7] i j = c2Matrix true [7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [7] i j =
      ContinuationCases.adjacency true [7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [7] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_7.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_7_symmetric c2_source_unit ContinuationCases.case_twisted_7.result γ hγ

theorem twisted_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_7.result

lemma twisted_8_symmetric : ∀ i j, c2Matrix true [8] i j = c2Matrix true [8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [8] i j =
      ContinuationCases.adjacency true [8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [8] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix true [8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_8.P i : ℝ)/1) ((1 : ℝ)/1)
    twisted_8_symmetric c2_source_unit ContinuationCases.case_twisted_8.result γ hγ

theorem twisted_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true [8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true [8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true [8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true [8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_8.result

lemma twisted_intact_symmetric : ∀ i j, c2Matrix true [] i j = c2Matrix true [] j i := by
  have h : ∀ i j, ContinuationCases.adjacency true [] i j =
      ContinuationCases.adjacency true [] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem twisted_intact_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [] γ t) atTop (𝓝 ((1 : ℝ)/2)) := by
  exact capture_from_real_certificate (c2Matrix true []) c2Receiver c2Source
    (fun i => (ContinuationCases.case_twisted_intact.P i : ℝ)/2) ((1 : ℝ)/2)
    twisted_intact_symmetric c2_source_unit ContinuationCases.case_twisted_intact.result γ hγ

theorem twisted_intact_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix true []) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix true []) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix true []) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix true []) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_twisted_intact.result

lemma untwisted_2_3_symmetric : ∀ i j, c2Matrix false [2,3] i j = c2Matrix false [2,3] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [2,3] i j =
      ContinuationCases.adjacency false [2,3] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_2_3_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [2,3] γ t) atTop (𝓝 ((5 : ℝ)/6)) := by
  exact capture_from_real_certificate (c2Matrix false [2,3]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_2_3.P i : ℝ)/6) ((5 : ℝ)/6)
    untwisted_2_3_symmetric c2_source_unit ContinuationCases.case_untwisted_2_3.result γ hγ

theorem untwisted_2_3_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,3]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,3]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,3]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,3]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_2_3.result

lemma untwisted_2_4_symmetric : ∀ i j, c2Matrix false [2,4] i j = c2Matrix false [2,4] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [2,4] i j =
      ContinuationCases.adjacency false [2,4] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_2_4_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [2,4] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [2,4]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_2_4.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_2_4_symmetric c2_source_unit ContinuationCases.case_untwisted_2_4.result γ hγ

theorem untwisted_2_4_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,4]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,4]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,4]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,4]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_2_4.result

lemma untwisted_2_6_symmetric : ∀ i j, c2Matrix false [2,6] i j = c2Matrix false [2,6] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [2,6] i j =
      ContinuationCases.adjacency false [2,6] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_2_6_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [2,6] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [2,6]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_2_6.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_2_6_symmetric c2_source_unit ContinuationCases.case_untwisted_2_6.result γ hγ

theorem untwisted_2_6_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,6]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,6]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,6]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,6]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_2_6.result

lemma untwisted_2_7_symmetric : ∀ i j, c2Matrix false [2,7] i j = c2Matrix false [2,7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [2,7] i j =
      ContinuationCases.adjacency false [2,7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_2_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [2,7] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [2,7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_2_7.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_2_7_symmetric c2_source_unit ContinuationCases.case_untwisted_2_7.result γ hγ

theorem untwisted_2_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_2_7.result

lemma untwisted_2_8_symmetric : ∀ i j, c2Matrix false [2,8] i j = c2Matrix false [2,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [2,8] i j =
      ContinuationCases.adjacency false [2,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_2_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [2,8] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [2,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_2_8.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_2_8_symmetric c2_source_unit ContinuationCases.case_untwisted_2_8.result γ hγ

theorem untwisted_2_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_2_8.result

lemma untwisted_2_symmetric : ∀ i j, c2Matrix false [2] i j = c2Matrix false [2] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [2] i j =
      ContinuationCases.adjacency false [2] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_2_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [2] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [2]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_2.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_2_symmetric c2_source_unit ContinuationCases.case_untwisted_2.result γ hγ

theorem untwisted_2_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [2]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [2]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_2.result

lemma untwisted_3_4_symmetric : ∀ i j, c2Matrix false [3,4] i j = c2Matrix false [3,4] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [3,4] i j =
      ContinuationCases.adjacency false [3,4] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_3_4_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [3,4] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [3,4]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_3_4.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_3_4_symmetric c2_source_unit ContinuationCases.case_untwisted_3_4.result γ hγ

theorem untwisted_3_4_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3,4]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3,4]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3,4]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3,4]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_3_4.result

lemma untwisted_3_6_symmetric : ∀ i j, c2Matrix false [3,6] i j = c2Matrix false [3,6] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [3,6] i j =
      ContinuationCases.adjacency false [3,6] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_3_6_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [3,6] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [3,6]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_3_6.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_3_6_symmetric c2_source_unit ContinuationCases.case_untwisted_3_6.result γ hγ

theorem untwisted_3_6_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3,6]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3,6]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3,6]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3,6]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_3_6.result

lemma untwisted_3_7_symmetric : ∀ i j, c2Matrix false [3,7] i j = c2Matrix false [3,7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [3,7] i j =
      ContinuationCases.adjacency false [3,7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_3_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [3,7] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [3,7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_3_7.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_3_7_symmetric c2_source_unit ContinuationCases.case_untwisted_3_7.result γ hγ

theorem untwisted_3_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3,7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3,7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3,7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3,7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_3_7.result

lemma untwisted_3_8_symmetric : ∀ i j, c2Matrix false [3,8] i j = c2Matrix false [3,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [3,8] i j =
      ContinuationCases.adjacency false [3,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_3_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [3,8] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [3,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_3_8.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_3_8_symmetric c2_source_unit ContinuationCases.case_untwisted_3_8.result γ hγ

theorem untwisted_3_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_3_8.result

lemma untwisted_3_symmetric : ∀ i j, c2Matrix false [3] i j = c2Matrix false [3] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [3] i j =
      ContinuationCases.adjacency false [3] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_3_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [3] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [3]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_3.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_3_symmetric c2_source_unit ContinuationCases.case_untwisted_3.result γ hγ

theorem untwisted_3_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [3]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [3]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_3.result

lemma untwisted_4_6_symmetric : ∀ i j, c2Matrix false [4,6] i j = c2Matrix false [4,6] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [4,6] i j =
      ContinuationCases.adjacency false [4,6] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_4_6_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [4,6] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [4,6]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_4_6.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_4_6_symmetric c2_source_unit ContinuationCases.case_untwisted_4_6.result γ hγ

theorem untwisted_4_6_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [4,6]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [4,6]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [4,6]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [4,6]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_4_6.result

lemma untwisted_4_7_symmetric : ∀ i j, c2Matrix false [4,7] i j = c2Matrix false [4,7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [4,7] i j =
      ContinuationCases.adjacency false [4,7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_4_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [4,7] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [4,7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_4_7.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_4_7_symmetric c2_source_unit ContinuationCases.case_untwisted_4_7.result γ hγ

theorem untwisted_4_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [4,7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [4,7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [4,7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [4,7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_4_7.result

lemma untwisted_4_8_symmetric : ∀ i j, c2Matrix false [4,8] i j = c2Matrix false [4,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [4,8] i j =
      ContinuationCases.adjacency false [4,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_4_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [4,8] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [4,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_4_8.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_4_8_symmetric c2_source_unit ContinuationCases.case_untwisted_4_8.result γ hγ

theorem untwisted_4_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [4,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [4,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [4,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [4,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_4_8.result

lemma untwisted_4_symmetric : ∀ i j, c2Matrix false [4] i j = c2Matrix false [4] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [4] i j =
      ContinuationCases.adjacency false [4] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_4_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [4] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [4]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_4.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_4_symmetric c2_source_unit ContinuationCases.case_untwisted_4.result γ hγ

theorem untwisted_4_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [4]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [4]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [4]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [4]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_4.result

lemma untwisted_6_7_symmetric : ∀ i j, c2Matrix false [6,7] i j = c2Matrix false [6,7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [6,7] i j =
      ContinuationCases.adjacency false [6,7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_6_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [6,7] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [6,7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_6_7.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_6_7_symmetric c2_source_unit ContinuationCases.case_untwisted_6_7.result γ hγ

theorem untwisted_6_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [6,7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [6,7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [6,7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [6,7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_6_7.result

lemma untwisted_6_8_symmetric : ∀ i j, c2Matrix false [6,8] i j = c2Matrix false [6,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [6,8] i j =
      ContinuationCases.adjacency false [6,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_6_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [6,8] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [6,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_6_8.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_6_8_symmetric c2_source_unit ContinuationCases.case_untwisted_6_8.result γ hγ

theorem untwisted_6_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [6,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [6,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [6,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [6,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_6_8.result

lemma untwisted_6_symmetric : ∀ i j, c2Matrix false [6] i j = c2Matrix false [6] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [6] i j =
      ContinuationCases.adjacency false [6] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_6_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [6] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [6]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_6.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_6_symmetric c2_source_unit ContinuationCases.case_untwisted_6.result γ hγ

theorem untwisted_6_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [6]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [6]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [6]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [6]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_6.result

lemma untwisted_7_8_symmetric : ∀ i j, c2Matrix false [7,8] i j = c2Matrix false [7,8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [7,8] i j =
      ContinuationCases.adjacency false [7,8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_7_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [7,8] γ t) atTop (𝓝 ((5 : ℝ)/6)) := by
  exact capture_from_real_certificate (c2Matrix false [7,8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_7_8.P i : ℝ)/6) ((5 : ℝ)/6)
    untwisted_7_8_symmetric c2_source_unit ContinuationCases.case_untwisted_7_8.result γ hγ

theorem untwisted_7_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [7,8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [7,8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [7,8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [7,8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_7_8.result

lemma untwisted_7_symmetric : ∀ i j, c2Matrix false [7] i j = c2Matrix false [7] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [7] i j =
      ContinuationCases.adjacency false [7] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_7_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [7] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [7]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_7.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_7_symmetric c2_source_unit ContinuationCases.case_untwisted_7.result γ hγ

theorem untwisted_7_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [7]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [7]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [7]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [7]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_7.result

lemma untwisted_8_symmetric : ∀ i j, c2Matrix false [8] i j = c2Matrix false [8] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [8] i j =
      ContinuationCases.adjacency false [8] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_8_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [8] γ t) atTop (𝓝 ((1 : ℝ)/1)) := by
  exact capture_from_real_certificate (c2Matrix false [8]) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_8.P i : ℝ)/1) ((1 : ℝ)/1)
    untwisted_8_symmetric c2_source_unit ContinuationCases.case_untwisted_8.result γ hγ

theorem untwisted_8_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false [8]) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false [8]) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false [8]) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false [8]) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_8.result

lemma untwisted_intact_symmetric : ∀ i j, c2Matrix false [] i j = c2Matrix false [] j i := by
  have h : ∀ i j, ContinuationCases.adjacency false [] i j =
      ContinuationCases.adjacency false [] j i := by
    unfold ContinuationCases.adjacency
    decide +kernel
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (h i j)

theorem untwisted_intact_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture false [] γ t) atTop (𝓝 ((2 : ℝ)/3)) := by
  exact capture_from_real_certificate (c2Matrix false []) c2Receiver c2Source
    (fun i => (ContinuationCases.case_untwisted_intact.P i : ℝ)/6) ((2 : ℝ)/3)
    untwisted_intact_symmetric c2_source_unit ContinuationCases.case_untwisted_intact.result γ hγ

theorem untwisted_intact_projection_link :
    (columnsC (FiniteLadder.receiverMatrix (c2Matrix false []) c2Receiver)).starProjection
      (eC c2Source) = complexify
        ((columnsR (FiniteLadder.receiverMatrix (c2Matrix false []) c2Receiver)).starProjection
          (eR c2Source)) ∧
    ‖(columnsC (FiniteLadder.receiverMatrix (c2Matrix false []) c2Receiver)).starProjection
      (eC c2Source)‖ ^ 2 =
    ‖(columnsR (FiniteLadder.receiverMatrix (c2Matrix false []) c2Receiver)).starProjection
      (eR c2Source)‖ ^ 2 :=
  real_to_complex_projection _ _ _ _ ContinuationCases.case_untwisted_intact.result

theorem twisted_intact_not_full (γ : ℝ) (hγ : 0 < γ) :
    ¬ Tendsto (fun t : ℝ => c2Capture true [] γ t) atTop (𝓝 (1 : ℝ)) := by
  intro hwrong
  have h := tendsto_nhds_unique (twisted_intact_capture γ hγ) hwrong
  norm_num at h

theorem c2_primary_capture (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => c2Capture true [] γ t) atTop (𝓝 ((1 : ℝ)/2)) ∧
    Tendsto (fun t : ℝ => c2Capture false [] γ t) atTop (𝓝 ((2 : ℝ)/3)) ∧
    Tendsto (fun t : ℝ => c2Capture true [3] γ t) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun t : ℝ => c2Capture false [3] γ t) atTop (𝓝 (1 : ℝ)) := by
  refine ⟨twisted_intact_capture γ hγ, untwisted_intact_capture γ hγ, ?_, ?_⟩
  · simpa using twisted_3_capture γ hγ
  · simpa using untwisted_3_capture γ hγ

end C2Closure
