import NavierStokes.PeriodicIntegration
import NSLemmas.CellTests

/- GCY. Result 41: the analytic map from cell integrals to the tilt test of
`C4_detect_all_tilts`. For a pressure p = q + ⟨a, x⟩ with q periodic, the weak
cell form ∫ p div θ and the strong cell form -∫ ∇p · θ differ, for every
periodic test θ, by exactly the face term ∑ a_j (face integral of θ_j). Constant
tests see every tilt, so the two forms agree for all periodic tests exactly when
a = 0, and then the pressure is periodic. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff
namespace NSLemmas.CellFaces
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

/-- The integral over the face {x_j = 0} of the unit cell. -/
def faceIntegral (j : Fin 3) (g : Space → ℝ) : ℝ :=
  ∫ y in Icc (0 : Fin 2 → ℝ) 1, g (toSpace (j.insertNth 0 y))

/-- The linear tilt x ↦ ⟨a, x⟩. -/
def tilt (a : Space) (x : Space) : ℝ := ⟪a, x⟫_ℝ

/-- Divergence of a spatial field. -/
def cellDiv (θ : Space → Space) (x : Space) : ℝ :=
  ∑ k : Fin 3, spatialPartial k (fun y => θ y k) x

theorem comp_contDiff {n : WithTop ℕ∞} {θ : Space → Space} (hθ : ContDiff ℝ n θ) (k : Fin 3) :
    ContDiff ℝ n (fun y => θ y k) :=
  (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff.comp hθ

theorem comp_periodic {θ : Space → Space} (hθ : UnitPeriods θ) (k : Fin 3) :
    UnitPeriods (fun y => θ y k) := fun x i => congrArg (fun v : Space => v k) (hθ x i)

theorem tilt_contDiff (a : Space) {n : WithTop ℕ∞} : ContDiff ℝ n (tilt a) :=
  (innerSL ℝ a).contDiff

theorem partial_tilt (a : Space) (k : Fin 3) (x : Space) : spatialPartial k (tilt a) x = a k := by
  have h : HasFDerivAt (tilt a) (innerSL ℝ a) x := (innerSL ℝ a).hasFDerivAt
  unfold spatialPartial
  rw [h.fderiv]
  simp [coordinateVector, EuclideanSpace.inner_single_right]

theorem tilt_add_single (a x : Space) (k : Fin 3) :
    tilt a (x + coordinateVector k) = tilt a x + a k := by
  simp [tilt, inner_add_right, coordinateVector, EuclideanSpace.inner_single_right]

theorem coord_partial {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) (y : Coords) :
    fderiv ℝ (fun z : Coords => f (toSpace z)) y (Pi.single i 1) =
      spatialPartial i f (toSpace y) := by
  have hd := ((hf.differentiable (by norm_num) (toSpace y)).hasFDerivAt.comp y
    toSpace.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ toSpace) y (Pi.single i 1) = _
  rw [hd]
  rfl

theorem insertNth_one (i : Fin 3) (y : Fin 2 → ℝ) :
    i.insertNth (1 : ℝ) y = (i.insertNth (0 : ℝ) y : Coords) + Pi.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst k
    simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    simp

theorem cellDiv_continuous {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) : Continuous (cellDiv θ) :=
  continuous_finsetSum _ (fun k _ => continuous_partial (comp_contDiff hθ k) k)

/-- Result 41, lemma 2: the linear tilt leaves exactly the face term. -/
theorem cell_tilt_face (a : Space) {θ : Space → Space} (hθ : ContDiff ℝ 1 θ)
    (hθp : UnitPeriods θ) :
    cubeIntegral (fun x => tilt a x * cellDiv θ x) =
      (∑ k : Fin 3, a k * faceIntegral k (fun x => θ x k)) -
        cubeIntegral (fun x => ∑ k : Fin 3, a k * θ x k) := by
  let F : Fin 3 → Coords → ℝ := fun k y => tilt a (toSpace y) * θ (toSpace y) k
  let F' : Fin 3 → Coords → Coords →L[ℝ] ℝ := fun k y => fderiv ℝ (F k) y
  have hG : ∀ k, ContDiff ℝ 1 (fun x => tilt a x * θ x k) := fun k =>
    (tilt_contDiff a).mul (comp_contDiff hθ k)
  have hF : ∀ k, ContDiff ℝ 1 (F k) := fun k => (hG k).comp toSpace.contDiff
  have hsum : ∀ y, (∑ k, F' k y (Pi.single k 1)) =
      tilt a (toSpace y) * cellDiv θ (toSpace y) + ∑ k, a k * θ (toSpace y) k := by
    intro y
    rw [Finset.sum_congr rfl (fun k _ => coord_partial (hG k) k y)]
    unfold cellDiv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [partial_mul (tilt_contDiff a) (comp_contDiff hθ k), partial_tilt]
    ring
  have Hc : ∀ k, ContinuousOn (F k) (Icc (0 : Coords) 1) := fun k => (hF k).continuous.continuousOn
  have Hd : ∀ y ∈ (univ.pi fun k : Fin 3 => Ioo ((0 : Coords) k) ((1 : Coords) k)) \ ∅,
      ∀ k, HasFDerivAt (F k) (F' k y) y :=
    fun y _ k => ((hF k).differentiable (by norm_num) y).hasFDerivAt
  have Hi : IntegrableOn (fun y => ∑ k, F' k y (Pi.single k 1)) (Icc (0 : Coords) 1) :=
    (continuous_finsetSum _ (fun k _ =>
      ((hF k).continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrableOn_Icc
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable'
    (n := 2) (E := ℝ) (0 : Coords) 1 (by intro k; exact zero_le_one)
    F F' ∅ countable_empty Hc Hd Hi
  have hbd : ∀ k (y : Fin 2 → ℝ), F k (k.insertNth 1 y) =
      F k (k.insertNth 0 y) + a k * θ (toSpace (k.insertNth 0 y)) k := by
    intro k y
    change tilt a (toSpace (k.insertNth 1 y)) * θ (toSpace (k.insertNth 1 y)) k = _
    rw [insertNth_one, map_add, toSpace_single, hθp _ k, tilt_add_single]
    ring
  have hface : ∀ k, (∫ y in Icc ((0 : Coords) ∘ k.succAbove) ((1 : Coords) ∘ k.succAbove),
      F k (k.insertNth ((1 : Coords) k) y)) -
      (∫ y in Icc ((0 : Coords) ∘ k.succAbove) ((1 : Coords) ∘ k.succAbove),
      F k (k.insertNth ((0 : Coords) k) y)) = a k * faceIntegral k (fun x => θ x k) := by
    intro k
    have e0 : (0 : Coords) ∘ k.succAbove = 0 := rfl
    have e1 : (1 : Coords) ∘ k.succAbove = 1 := rfl
    simp only [e0, e1, Pi.zero_apply, Pi.one_apply]
    simp_rw [hbd]
    have hc0 : Continuous (fun y : Fin 2 → ℝ => F k (k.insertNth 0 y)) :=
      (hF k).continuous.comp (continuous_const.finInsertNth k continuous_id)
    have hc1 : Continuous (fun y : Fin 2 → ℝ => a k * θ (toSpace (k.insertNth 0 y)) k) :=
      continuous_const.mul ((comp_contDiff hθ k).continuous.comp
        (toSpace.continuous.comp (continuous_const.finInsertNth k continuous_id)))
    rw [integral_add hc0.integrableOn_Icc hc1.integrableOn_Icc, integral_const_mul]
    unfold faceIntegral
    ring
  rw [Finset.sum_congr rfl (fun k _ => hface k)] at hdiv
  simp_rw [hsum] at hdiv
  have hc1 : Continuous (fun x => tilt a x * cellDiv θ x) :=
    (tilt_contDiff a (n := 0)).continuous.mul (cellDiv_continuous hθ)
  have hc2 : Continuous (fun x => ∑ k : Fin 3, a k * θ x k) :=
    continuous_finsetSum _ (fun k _ => continuous_const.mul (comp_contDiff hθ k).continuous)
  have hadd := cubeIntegral_add hc1 hc2
  change (∫ y in Icc (0 : Coords) 1, tilt a (toSpace y) * cellDiv θ (toSpace y) +
    ∑ k, a k * θ (toSpace y) k) = _ at hadd
  rw [hadd] at hdiv
  linarith

/-- The weak and strong cell pressure forms differ by exactly the face term. -/
theorem pressure_form_defect {q : Space → ℝ} (hq : ContDiff ℝ 1 q) (hqp : UnitPeriods q)
    (a : Space) {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) (hθp : UnitPeriods θ) :
    cubeIntegral (fun x => (q x + tilt a x) * cellDiv θ x) +
      cubeIntegral (fun x => ∑ k : Fin 3,
        spatialPartial k (fun y => q y + tilt a y) x * θ x k) =
      ∑ k : Fin 3, a k * faceIntegral k (fun x => θ x k) := by
  have hpart : ∀ k x, spatialPartial k (fun y => q y + tilt a y) x =
      spatialPartial k q x + a k := by
    intro k x
    unfold spatialPartial
    rw [fderiv_fun_add (hq.differentiable (by norm_num) x)
      ((tilt_contDiff a (n := 1)).differentiable (by norm_num) x),
      _root_.add_apply]
    congr 1
    exact partial_tilt a k x
  have hθc : ∀ k, Continuous (fun x => θ x k) := fun k => (comp_contDiff hθ k).continuous
  have hdq : ∀ k, Continuous (spatialPartial k q) := fun k => continuous_partial hq k
  have hqdiv : cubeIntegral (fun x => q x * cellDiv θ x) =
      -cubeIntegral (fun x => ∑ k : Fin 3, spatialPartial k q x * θ x k) := by
    unfold cellDiv
    simp_rw [Finset.mul_sum]
    have hs1 := cubeIntegral_sum Finset.univ
      (fun k x => q x * spatialPartial k (fun y => θ y k) x)
      (fun k _ => hq.continuous.mul (continuous_partial (comp_contDiff hθ k) k))
    have hs2 := cubeIntegral_sum Finset.univ (fun k x => spatialPartial k q x * θ x k)
      (fun k _ => (hdq k).mul (hθc k))
    beta_reduce at hs1 hs2
    rw [hs1, hs2, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [cubeIntegral_mul_partial hq (comp_contDiff hθ k) hqp (comp_periodic hθp k) k]
    congr 1
    congr 1
    funext x
    ring
  have hsplit1 : cubeIntegral (fun x => (q x + tilt a x) * cellDiv θ x) =
      cubeIntegral (fun x => q x * cellDiv θ x) +
        cubeIntegral (fun x => tilt a x * cellDiv θ x) := by
    rw [← cubeIntegral_add (f := fun x => q x * cellDiv θ x)
      (g := fun x => tilt a x * cellDiv θ x) (hq.continuous.mul (cellDiv_continuous hθ))
      ((tilt_contDiff a (n := 0)).continuous.mul (cellDiv_continuous hθ))]
    congr 1
    funext x
    ring
  have hsplit2 : cubeIntegral (fun x => ∑ k : Fin 3,
      spatialPartial k (fun y => q y + tilt a y) x * θ x k) =
      cubeIntegral (fun x => ∑ k : Fin 3, spatialPartial k q x * θ x k) +
        cubeIntegral (fun x => ∑ k : Fin 3, a k * θ x k) := by
    rw [← cubeIntegral_add (f := fun x => ∑ k : Fin 3, spatialPartial k q x * θ x k)
      (g := fun x => ∑ k : Fin 3, a k * θ x k)
      (continuous_finsetSum _ (fun k _ => (hdq k).mul (hθc k)))
      (continuous_finsetSum _ (fun k _ => continuous_const.mul (hθc k)))]
    congr 1
    funext x
    beta_reduce
    simp_rw [hpart, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsplit1, hsplit2, hqdiv, cell_tilt_face a hθ hθp]
  ring

theorem faceIntegral_const (j : Fin 3) (c : ℝ) : faceIntegral j (fun _ => c) = c := by
  unfold faceIntegral
  rw [setIntegral_const, measureReal_def, Real.volume_Icc_pi]
  simp

/-- Result 41, lemma 4: face duality, every tilt is seen by a constant test. -/
theorem exists_test_face (j : Fin 3) :
    ∃ θ : Space → Space, ContDiff ℝ ∞ θ ∧ UnitPeriods θ ∧
      faceIntegral j (fun x => θ x j) = 1 ∧
      ∀ k, k ≠ j → faceIntegral k (fun x => θ x k) = 0 := by
  refine ⟨fun _ => coordinateVector j, contDiff_const, fun _ _ => rfl, ?_, ?_⟩
  · rw [faceIntegral_const]
    simp [coordinateVector]
  · intro k hk
    rw [faceIntegral_const]
    simp [coordinateVector, hk]

/-- Result 41: for p = q + ⟨a, x⟩ with q periodic, the weak cell form of the pressure
equals the strong cell form for every smooth periodic test exactly when a = 0. The last
step is the existing finite detection theorem `C4_detect_all_tilts`. -/
theorem tilt_detection {q : Space → ℝ} (hq : ContDiff ℝ 1 q) (hqp : UnitPeriods q) (a : Space) :
    (∀ θ : Space → Space, ContDiff ℝ ∞ θ → UnitPeriods θ →
      cubeIntegral (fun x => (q x + tilt a x) * cellDiv θ x) =
        -cubeIntegral (fun x => ∑ k : Fin 3,
          spatialPartial k (fun y => q y + tilt a y) x * θ x k)) ↔ a = 0 := by
  constructor
  · intro h
    have hall : ∀ c : Fin 3 → ℝ, ∑ j : Fin 3, (fun j => a j) j * c j = 0 := by
      intro c
      have hd := pressure_form_defect hq hqp a (θ := fun _ => toSpace c) contDiff_const
        (fun _ _ => rfl)
      have hc := h (fun _ => toSpace c) contDiff_const (fun _ _ => rfl)
      simp only [faceIntegral_const, toSpace_apply] at hd hc
      show ∑ j : Fin 3, a j * c j = 0
      linarith
    have ha := (NSLemmas.C4_detect_all_tilts (fun j => a j)).mp hall
    ext j
    exact congrFun ha j
  · rintro rfl θ hθ hθp
    have hd := pressure_form_defect hq hqp 0 (hθ.of_le (by simp)) hθp
    rw [show (∑ k : Fin 3, (0 : Space) k * faceIntegral k (fun x => θ x k)) = 0 by simp] at hd
    linarith

/-- Result 41, conclusion: when the two cell forms agree for every smooth periodic test,
the pressure repeats under the unit shifts. -/
theorem pressure_periodic_of_forms {q : Space → ℝ} (hq : ContDiff ℝ 1 q) (hqp : UnitPeriods q)
    (a : Space)
    (h : ∀ θ : Space → Space, ContDiff ℝ ∞ θ → UnitPeriods θ →
      cubeIntegral (fun x => (q x + tilt a x) * cellDiv θ x) =
        -cubeIntegral (fun x => ∑ k : Fin 3,
          spatialPartial k (fun y => q y + tilt a y) x * θ x k)) :
    a = 0 ∧ UnitPeriods (fun x => q x + tilt a x) := by
  have ha := (tilt_detection hq hqp a).mp h
  refine ⟨ha, fun x i => ?_⟩
  subst ha
  simp only [tilt, inner_zero_left, add_zero]
  exact hqp x i

end NSLemmas.CellFaces

#print axioms NSLemmas.CellFaces.cell_tilt_face
#print axioms NSLemmas.CellFaces.exists_test_face
#print axioms NSLemmas.CellFaces.tilt_detection
#print axioms NSLemmas.CellFaces.pressure_periodic_of_forms
