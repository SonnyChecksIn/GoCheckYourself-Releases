import WRMore
import NSContinuation.H
import FinalTheorem
import NavierStokes.ReferencePath
import CellMean
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/- Written-rows part (28 Oct 2026). GCY.
   The curl of OpenAI's force is not identically zero (chapter 8, section 5: written; Lean conditional on a
   periodic-potential premise). The premise is proved here for forces that are smooth on all of
   R^3 x R (OpenAI's force is: its candidate properties include global smoothness):
   a curl-free smooth force that repeats in space has, after removing its cell mean, a potential that is
   smooth up to t = 0 and repeats in space. The potential at a fixed time is the radial line integral
   (Mathlib's Poincaré lemma for closed 1-forms on a convex set); joint smoothness in (x, t) comes from the
   book's lemma on parameter integrals over [0, 1]; periodicity comes from the cell-integral of a coordinate
   derivative of a repeating function (existing Lean), which forces the period jumps to vanish.
   Then: OpenAI's force (each viscosity) has nonzero curl, and the degenerate readings of the
   construction column (dt u = 0, dt u + grad p = 0, curl dt u = 0, printed (12) binding, the
   pressure-sign-corrected identity binding) leave it no competitor from rest. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace WrittenRows
open JustCheckin JustCheckin.Statement NSLemmas.Targets NSContinuation

abbrev ei (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Zero curl gives a symmetric Jacobian -/

theorem expand3 (x : Space) : x = x 0 • ei 0 + x 1 • ei 1 + x 2 • ei 2 := by
  ext k
  fin_cases k <;> simp [ei, EuclideanSpace.single_apply]

theorem jac_symm {L : Space →L[ℝ] Space} (h : NavierStokes.SpatialCurl.curlLinear L = 0)
    (x y : Space) : ∑ i : Fin 3, (L x) i * y i = ∑ i : Fin 3, (L y) i * x i := by
  have h0 := congrArg (fun w : Space => w 0) h
  have h1 := congrArg (fun w : Space => w 1) h
  have h2 := congrArg (fun w : Space => w 2) h
  simp only [NavierStokes.SpatialCurl.curlLinear_apply_zero, NavierStokes.SpatialCurl.curlLinear_apply_one,
    NavierStokes.SpatialCurl.curlLinear_apply_two, NavierStokes.ProblemStatement.coordinateVector,
    PiLp.zero_apply] at h0 h1 h2
  have ex := expand3 x
  have ey := expand3 y
  rw [ex, ey]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, ei,
    EuclideanSpace.single_apply]
  simp only [if_true, if_false, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
  linear_combination (x 1 * y 2 - x 2 * y 1) * h0 + (x 2 * y 0 - x 0 * y 2) * h1 +
    (x 0 * y 1 - x 1 * y 0) * h2

/-! ### 2. The radial potential at a fixed time -/

/-- The 1-form `v ↦ ⟨F z, v⟩`, written with coordinates. -/
def form (F : Space → Space) (z : Space) : Space →L[ℝ] ℝ :=
  ∑ i : Fin 3, F z i • (EuclideanSpace.proj i : Space →L[ℝ] ℝ)

theorem form_apply (F : Space → Space) (z v : Space) : form F z v = ∑ i : Fin 3, F z i * v i := by
  simp [form]

def radial (F : Space → Space) (x : Space) : ℝ := ∫ s in (0 : ℝ)..1, ∑ i : Fin 3, F (s • x) i * x i

theorem radial_hasFDerivAt {F : Space → Space} (hF : ContDiff ℝ ∞ F)
    (hc : ∀ x, NavierStokes.SpatialCurl.curl F x = 0) (b : Space) :
    HasFDerivAt (radial F) (form F b) b := by
  set dω : Space → Space →L[ℝ] Space →L[ℝ] ℝ := fun x =>
    ∑ i : Fin 3, ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ F x)).smulRight
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) with hdω
  have hω : ∀ x ∈ (univ : Set Space), HasFDerivWithinAt (form F) (dω x) univ x := by
    intro x _
    have hd : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
    have hsum := HasFDerivAt.sum (u := Finset.univ) (fun i _ =>
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).smul_const
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ)))
    have e : (form F) = fun z => ∑ i ∈ Finset.univ,
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (F z) • (EuclideanSpace.proj i : Space →L[ℝ] ℝ) := by
      funext z; simp [form]
    rw [e]
    exact hsum.hasFDerivWithinAt
  have hsym : ∀ a ∈ (univ : Set Space), ∀ x ∈ tangentConeAt ℝ univ a, ∀ y ∈ tangentConeAt ℝ univ a,
      dω a x y = dω a y x := by
    intro a _ x _ y _
    have := jac_symm (hc a) x y
    simpa [hdω, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply] using this
  have h := convex_univ.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    hω hsym (mem_univ (0 : Space)) (mem_univ b)
  rw [hasFDerivWithinAt_univ] at h
  have he : (fun x => ∫ᶜ z in .segment (0 : Space) x, form F z) = radial F := by
    funext x
    rw [curveIntegral_segment]
    simp only [radial, form_apply, AffineMap.lineMap_apply, vsub_eq_sub, sub_zero, vadd_eq_add,
      add_zero]
  rw [he] at h
  exact h

/-! ### 3. The space-time potential -/

/-- `φ(x, t) = ∫₀¹ ⟨f(s x, t), x⟩ ds − ⟨m(t), x⟩`, with `m` the cell mean of the force. -/
def potential (f : Velocity) (z : SpaceTime) : ℝ :=
  (∫ s in (0 : ℝ)..1, ∑ i : Fin 3, f (s • z.1, z.2) i * z.1 i) -
    ∑ i : Fin 3, meanForce f z.2 i * z.1 i

theorem potential_slice (f : Velocity) (t : ℝ) :
    (fun x => potential f (x, t)) =
      fun x => radial (fun y => f (y, t)) x - ∑ i : Fin 3, meanForce f t i * x i := rfl

theorem radial_part_smooth {f : Velocity} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : SpaceTime => ∫ s in (0 : ℝ)..1, ∑ i : Fin 3, f (s • z.1, z.2) i * z.1 i) := by
  have hF : ContDiff ℝ ∞ (fun q : SpaceTime × ℝ => ∑ i : Fin 3, f (q.2 • q.1.1, q.1.2) i * q.1.1 i) := by
    apply ContDiff.sum
    intro i _
    have hin : ContDiff ℝ ∞ (fun q : SpaceTime × ℝ => ((q.2 • q.1.1, q.1.2) : SpaceTime)) :=
      (contDiff_snd.smul contDiff_fst.fst).prodMk contDiff_fst.snd
    exact ((OriginalWording.proj_smooth i).comp (hf.comp hin)).mul
      ((OriginalWording.proj_smooth i).comp contDiff_fst.fst)
  have h := NavierStokes.ReferencePath.compact_integral_smooth (H := SpaceTime)
    (F := fun z s => ∑ i : Fin 3, f (s • z.1, z.2) i * z.1 i) isOpen_univ
    (fun p _ t _ => hF.contDiffAt)
  exact contDiffOn_univ.mp h

theorem potential_smooth {f : Velocity} (hf : ContDiff ℝ ∞ f) : Smooth (potential f) := by
  have hm : ContDiffOn ℝ ∞ (meanForce f) (Ici 0) :=
    JustCheckin.A3.cubeIntegral_time_contDiffOn f hf.contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun z : SpaceTime => ∑ i : Fin 3, meanForce f z.2 i * z.1 i) domain := by
    apply ContDiffOn.sum
    intro i _
    have hmi : ContDiffOn ℝ ∞ (fun z : SpaceTime => meanForce f z.2) domain :=
      hm.comp contDiffOn_snd (fun z hz => hz.2)
    exact ((OriginalWording.proj_smooth i).comp_contDiffOn hmi).mul
      ((OriginalWording.proj_smooth i).comp contDiff_fst).contDiffOn
  exact (radial_part_smooth hf).contDiffOn.sub h1

theorem linear_hasFDerivAt (m : Space) (x : Space) :
    HasFDerivAt (fun y : Space => ∑ i : Fin 3, m i * y i) (form (fun _ => m) x) x := by
  have e : (fun y : Space => ∑ i : Fin 3, m i * y i) = form (fun _ => m) 0 := by
    funext y; rw [form_apply]
  rw [e]
  exact (form (fun _ => m) 0).hasFDerivAt

/-! ### 4. The slice of the potential: its derivative and its periods -/

theorem slice_hasFDerivAt {f : Velocity} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (hc : ∀ x, curlField f (x, t) = 0) (x : Space) :
    HasFDerivAt (fun y => potential f (y, t))
      (form (fun y => f (y, t)) x - form (fun _ => meanForce f t) x) x := by
  rw [potential_slice]
  have hF : ContDiff ℝ ∞ (fun y => f (y, t)) := hf.comp (contDiff_id.prodMk contDiff_const)
  exact (radial_hasFDerivAt hF (fun y => hc y) x).sub (linear_hasFDerivAt _ x)

theorem slice_differentiable {f : Velocity} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (hc : ∀ x, curlField f (x, t) = 0) : Differentiable ℝ (fun y => potential f (y, t)) :=
  fun x => (slice_hasFDerivAt hf hc x).differentiableAt

theorem slice_periodic {f : Velocity} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 ≤ t)
    (hper : Periodic f) (hc : ∀ x, curlField f (x, t) = 0) (x : Space) (j : Fin 3) :
    potential f (x + ei j, t) = potential f (x, t) := by
  set P := fun y => potential f (y, t) with hP
  have hdP := slice_hasFDerivAt hf hc
  -- the period jumps are constant
  have hjump : ∀ k : Fin 3, ∃ c : ℝ, ∀ y, P (y + ei k) = P y + c := by
    intro k
    have hD' : ∀ y, HasFDerivAt (fun y => P (y + ei k) - P y)
        ((form (fun y => f (y, t)) (y + ei k) - form (fun _ => meanForce f t) (y + ei k)) -
          (form (fun y => f (y, t)) y - form (fun _ => meanForce f t) y)) y := by
      intro y
      have h1 := (hdP (y + ei k)).comp y ((hasFDerivAt_id y).add_const (ei k))
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1.sub (hdP y)
    have hD : Differentiable ℝ (fun y => P (y + ei k) - P y) := fun y => (hD' y).differentiableAt
    have hD0 : ∀ y, fderiv ℝ (fun y => P (y + ei k) - P y) y = 0 := by
      intro y
      rw [(hD' y).fderiv]
      have hfp : f (y + ei k, t) = f (y, t) := hper (y, t) ⟨mem_univ _, ht⟩ k
      ext v
      simp [form_apply, hfp]
    refine ⟨P (0 + ei k) - P 0, fun y => ?_⟩
    have := is_const_of_fderiv_eq_zero hD hD0 y 0
    linarith
  choose c hc' using hjump
  -- the jumps vanish: integrate a coordinate derivative of a repeating function over the cell
  set ψ : Space → ℝ := fun y => P y - ∑ k : Fin 3, c k * y k with hψ
  have hψd : ∀ y, HasFDerivAt ψ (form (fun y => f (y, t)) y - form (fun _ => meanForce f t) y -
      form (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm c) y) y := by
    intro y
    have hl := linear_hasFDerivAt ((EuclideanSpace.equiv (Fin 3) ℝ).symm c) y
    have e : (fun y : Space => ∑ k : Fin 3, ((EuclideanSpace.equiv (Fin 3) ℝ).symm c) k * y k) =
        fun y => ∑ k : Fin 3, c k * y k := by
      funext y; rfl
    rw [e] at hl
    exact (hdP y).sub hl
  have hψc : ContDiff ℝ 1 ψ := by
    have hP1 : ContDiff ℝ ∞ P := by
      rw [hP, potential_slice]
      exact ((radial_part_smooth hf).comp (contDiff_id.prodMk contDiff_const)).sub
        (ContDiff.sum fun i _ => contDiff_const.mul (OriginalWording.proj_smooth i))
    have hl : ContDiff ℝ ∞ (fun y : Space => ∑ k : Fin 3, c k * y k) :=
      ContDiff.sum fun i _ => contDiff_const.mul (OriginalWording.proj_smooth i)
    exact (hP1.sub hl).of_le (by exact_mod_cast le_top)
  have hψp : NavierStokes.PeriodicIntegration.UnitPeriods ψ := by
    intro y k
    simp only [hψ, NavierStokes.ProblemStatement.coordinateVector]
    rw [show (EuclideanSpace.single k (1 : ℝ) : Space) = ei k from rfl, hc' k y]
    simp only [PiLp.add_apply, ei, EuclideanSpace.single_apply, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hint := NavierStokes.PeriodicIntegration.cubeIntegral_partial_eq_zero hψc hψp j
  have hpart : NavierStokes.PeriodicIntegration.spatialPartial j ψ =
      fun y => f (y, t) j - meanForce f t j - c j := by
    funext y
    simp only [NavierStokes.PeriodicIntegration.spatialPartial, (hψd y).fderiv,
      NavierStokes.ProblemStatement.coordinateVector]
    simp [form_apply, EuclideanSpace.single_apply]
  rw [hpart] at hint
  have hcf : Continuous (fun y : Space => f (y, t) j) :=
    (OriginalWording.proj_smooth j).continuous.comp (hf.continuous.comp (continuous_id.prodMk continuous_const))
  rw [NavierStokes.PeriodicIntegration.cubeIntegral_sub (f := fun y => f (y, t) j - meanForce f t j)
      (g := fun _ => c j) (hcf.sub continuous_const) continuous_const,
    NavierStokes.PeriodicIntegration.cubeIntegral_sub (f := fun y => f (y, t) j)
      (g := fun _ => meanForce f t j) hcf continuous_const,
    CellMean.cubeIntegral_const, CellMean.cubeIntegral_const] at hint
  have hmean : NavierStokes.PeriodicIntegration.cubeIntegral (fun y : Space => f (y, t) j) =
      meanForce f t j := by
    rw [meanForce, cube_component (fun y => f (y, t)) (hf.continuous.comp
      (continuous_id.prodMk continuous_const)) j]
  rw [hmean] at hint
  have hcj : c j = 0 := by linarith
  show P (x + ei j) = P x
  rw [hc' j x, hcj, add_zero]

/-! ### 5. The premise of the conditional theorem, for forces smooth on all of space-time -/

theorem potential_of_curl_free (f : Velocity) (hf : ContDiff ℝ ∞ f) (hper : Periodic f)
    (hc : ∀ z ∈ domain, curlField f z = 0) :
    ∃ φ : Pressure, Smooth φ ∧ Periodic φ ∧ ∀ z ∈ domain, gradient φ z = f z - meanForce f z.2 := by
  refine ⟨potential f, potential_smooth hf, ?_, ?_⟩
  · intro z hz j
    exact slice_periodic hf hz.2 hper (fun x => hc (x, z.2) ⟨mem_univ _, hz.2⟩) z.1 j
  · rintro ⟨x, t⟩ hz
    have hc' : ∀ y, curlField f (y, t) = 0 := fun y => hc (y, t) ⟨mem_univ _, hz.2⟩
    have hd := (slice_hasFDerivAt hf hc' x).fderiv
    ext j
    show (Statement.gradient (potential f) (x, t)) j = _
    simp only [Statement.gradient]
    show («partial» j (potential f) (x, t)) = _
    change D (spatialDirection j) (potential f) (x, t) = _
    rw [spatial_slice (potential_smooth hf) hz.2, hd]
    simp [form_apply, EuclideanSpace.single_apply]

/-! ### 6. OpenAI's force: nonzero curl, and the degenerate readings of the construction column -/

/-- For every viscosity, OpenAI's force (the force of the forced breakdown with repeating pressure)
meets (8), (9), has no periodic-pressure competitor from rest, and its curl is not identically zero. -/
theorem openai_force_curl_nonzero : ∀ ν : ℝ, 0 < ν → ∃ f : Velocity, ForcedBreakdown.PrintedForce f ∧
    (¬ ∃ u p, PrintedSolution ν f u p ∧ Periodic p) ∧ ∃ z ∈ domain, curlField f z ≠ 0 := by
  intro ν hν
  obtain ⟨u, p, f, K, h, hno⟩ := NavierStokes.PeriodicPaper.periodic_corollary ν hν
  have he := NavierStokes.ComparatorBridge.option_D_same_force_of_paper_candidate h hno
  set fb : Velocity := Function.uncurry (NavierStokes.ComparatorBridge.toComparator f) with hfb
  have hpf : ForcedBreakdown.PrintedForce fb := (ForcedBreakdown.printed_force_iff_comparator _).mpr he.2.1
  have hex : ¬ ∃ u p, PrintedSolution ν fb u p ∧ Periodic p := by
    rintro ⟨v, q, hsol⟩
    exact he.2.2 ⟨JustCheckin.StatementBridge.curryField v, JustCheckin.StatementBridge.curryField q,
      (JustCheckin.StatementBridge.periodic_solution_iff ν _ v q).mp hsol⟩
  have hglob : ContDiff ℝ ∞ fb := h.force_smooth.comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨fb, hpf, hex, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨φ, hφ, hper, hgrad⟩ := potential_of_curl_free fb hglob hpf.periodic hc
  have hm : ContDiffOn ℝ ∞ (meanForce fb) (Ici 0) :=
    JustCheckin.A3.cubeIntegral_time_contDiffOn fb hpf.smooth
  exact hex ⟨uniformPrimitive (meanForce fb), φ, uniformPrimitive_solution ν fb φ hm hφ hgrad, hper⟩

/-- The construction column, smooth solutions from rest: for every viscosity, OpenAI's force has no
competitor (any velocity or pressure condition) satisfying a degenerate identity, pointwise
(dt u = 0, dt u + grad p = 0, curl dt u = 0) or binding on the text's test fields (printed (12), the
pressure-sign-corrected identity). -/
theorem openai_degenerate_no_competitor : ∀ ν : ℝ, 0 < ν → ∃ f : Velocity, ForcedBreakdown.PrintedForce f ∧
    (¬ ∃ u p, PrintedSolution ν f u p ∧ Periodic p) ∧
    ∀ (u : Velocity) (p : Pressure), SmoothSolution ν f (fun _ => 0) u p →
      ¬ ((∀ z ∈ domain, timePartial u z = 0) ∨
         (∀ z ∈ domain, timePartial u z + gradient p z = 0) ∨
         (∀ z ∈ domain, curlField (timePartial u) z = 0) ∨
         PrintedIdentity ν f u p ∨
         NSContinuation.PressureCorrectedIdentity ν f u p) := by
  intro ν hν
  obtain ⟨f, hpf, hex, hcurl⟩ := openai_force_curl_nonzero ν hν
  refine ⟨f, hpf, hex, fun u p hsol hdeg => ?_⟩
  apply D1_smooth ν f u p hν hpf.smooth hcurl hsol
  rcases hdeg with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (OriginalWording.reduction_printed_force hpf.smooth hsol h))
  · exact Or.inl (OriginalWording.reduction_pressure_corrected_force hpf.smooth hsol h)

/-- The binding identities tested through time zero (zero extension) contain the text's tests, so
they give the text-test forms. -/
theorem printed_of_zeroext {ν : ℝ} {f u : Velocity} {p : Pressure}
    (h : CClosures.ZeroExtendedIdentity 1 (-1) ν f u p) : PrintedIdentity ν f u p := fun θ hθ => by
  obtain ⟨hi, he⟩ := h θ ⟨hθ.1, hθ.2.1⟩
  exact ⟨hi, by linarith⟩

theorem pressureCorrected_of_zeroext {ν : ℝ} {f u : Velocity} {p : Pressure}
    (h : CClosures.ZeroExtendedIdentity 1 1 ν f u p) : NSContinuation.PressureCorrectedIdentity ν f u p :=
  fun θ hθ => by
    obtain ⟨hi, he⟩ := h θ ⟨hθ.1, hθ.2.1⟩
    exact ⟨hi, by linarith⟩

/-- The same for the two binding identities tested through time zero. -/
theorem openai_zero_extended_no_competitor : ∀ ν : ℝ, 0 < ν → ∃ f : Velocity, ForcedBreakdown.PrintedForce f ∧
    (¬ ∃ u p, PrintedSolution ν f u p ∧ Periodic p) ∧
    ∀ (u : Velocity) (p : Pressure), SmoothSolution ν f (fun _ => 0) u p →
      ¬ (CClosures.ZeroExtendedIdentity 1 (-1) ν f u p ∨ CClosures.ZeroExtendedIdentity 1 1 ν f u p) := by
  intro ν hν
  obtain ⟨f, hpf, hex, hno⟩ := openai_degenerate_no_competitor ν hν
  refine ⟨f, hpf, hex, fun u p hsol hz => ?_⟩
  rcases hz with h | h
  · exact hno u p hsol (Or.inr (Or.inr (Or.inr (Or.inl (printed_of_zeroext h)))))
  · exact hno u p hsol (Or.inr (Or.inr (Or.inr (Or.inr (pressureCorrected_of_zeroext h)))))

end WrittenRows

#print axioms WrittenRows.jac_symm
#print axioms WrittenRows.radial_hasFDerivAt
#print axioms WrittenRows.potential_of_curl_free
#print axioms WrittenRows.openai_force_curl_nonzero
#print axioms WrittenRows.openai_degenerate_no_competitor
#print axioms WrittenRows.openai_zero_extended_no_competitor
