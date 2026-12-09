/-
weak-class part, 28 Oct 2026. GCY.
The trace weak class of the closure proofs (section 1), the weak forms of the degenerate identities, Clay's
(A), (B), (C), (D) with the smoothness clauses removed (stated with the book's comparator definitions of
Clay's data clauses), and the passage from the momentum identity to the initial value (section 2):
  * `pairing_of_identity`: testing the book's corrected identity with `psi ε (t) φ(x)` gives the averaged
    pairing identity, once the time and pressure terms vanish;
  * `limit_of_degenerate`: with the strong trace this pairing identity holds for the start itself;
  * `frozen_curl_obstruction` and `pressure_free_obstruction`: the two weak compatibility equations.
-/
import WCCore
import ZeroExtendedDeriv
import NSContinuation.WPrimeTests
import OWDefs

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakClass
open CClosures JustCheckin JustCheckin.Statement NSLemmas.Targets
open NavierStokes.Comparator

/-! ## 1. The trace weak class -/

/-- A scalar test function of the text: smooth, compactly supported, support in positive time. -/
def ScalarTextTest (Θ : SpaceTime → ℝ) : Prop :=
  ContDiff ℝ ∞ Θ ∧ HasCompactSupport Θ ∧ tsupport Θ ⊆ positiveDomain

/-- `div u = 0` in distributions on positive time. -/
def WeakDivFree (u : Velocity) : Prop :=
  ∀ Θ : SpaceTime → ℝ, ScalarTextTest Θ →
    IntegrableOn (fun z => inner ℝ (u z) (gradient Θ z)) positiveDomain ∧
    ∫ z in positiveDomain, inner ℝ (u z) (gradient Θ z) = 0

/-- The trace weak class (closure proofs, section 1): `u` locally square integrable (the existing weak-class
definition), the momentum equation as the book's corrected identity against the text's test fields (which
also asks the products and the pressure term to be locally integrable), `div u = 0` in distributions, and a
strong local L² initial trace `u0`. -/
structure TraceWeakSolution (ν : ℝ) (f : Velocity) (u0 : Space → Space) (u : Velocity)
    (p : Pressure) : Prop where
  locally_square_integrable : LocallySquareIntegrable u
  momentum : CorrectedIdentity ν f u p
  divergence_free : WeakDivFree u
  initial_trace : StrongInitialTrace u u0

/-- A solution of the trace weak class has the existing distributional initial trace. -/
theorem TraceWeakSolution.hasInitialTrace {ν : ℝ} {f : Velocity} {u0 : Space → Space} {u : Velocity}
    {p : Pressure} (h : TraceWeakSolution ν f u0 u p) (hu0 : Continuous u0) : HasInitialTrace u u0 :=
  h.initial_trace.hasInitialTrace hu0

/-! ## 2. Extra conditions: the degenerate identities in weak form, and Clay's further clauses -/

/-- `∂ₜu = 0` in distributions. -/
def WeakStationary (u : Velocity) : Prop := ∀ θ : Velocity, TextTest θ → A u θ = 0

/-- `∂ₜu + ∇p = 0` in distributions. -/
def WeakPressureCancels (u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, TextTest θ → A u θ + P p θ = 0

/-- `curl ∂ₜu = 0` in distributions (tested against divergence-free test fields). -/
def WeakCurlTimeZero (u : Velocity) : Prop :=
  ∀ θ : Velocity, TextTest θ → (∀ z ∈ positiveDomain, divergence θ z = 0) → A u θ = 0

/-- `∇p = 0` in distributions. -/
def WeakPressureFree (p : Pressure) : Prop := ∀ θ : Velocity, TextTest θ → P p θ = 0

theorem WeakStationary.curl {u : Velocity} (h : WeakStationary u) : WeakCurlTimeZero u :=
  fun θ hθ _ => h θ hθ

/-- Condition (10) for a weak velocity: it repeats under the unit shifts at positive times. -/
def WeakVelocityPeriodic (u : Velocity) : Prop :=
  ∀ z ∈ positiveDomain, ∀ j : Fin 3, u (z.1 + EuclideanSpace.single j 1, z.2) = u z

/-- Condition (7) for a weak velocity: finite energy at positive times, bounded uniformly. -/
def WeakEnergy (u : Velocity) : Prop :=
  ∃ E : ℝ, ∀ t : ℝ, 0 < t → Integrable (fun x => ‖u (x, t)‖ ^ 2) ∧ ∫ x, ‖u (x, t)‖ ^ 2 < E

/-- The reading "minimal period exactly 1" for the start: its least positive period along each
coordinate is one. -/
def MinimalPeriodOne (u0 : Space → Space) : Prop :=
  ∀ (j : Fin 3) (a : ℝ), 0 < a → (∀ x, u0 (x + a • EuclideanSpace.single j 1) = u0 x) → 1 ≤ a

/-! ## 3. Clay's statements with the smoothness clauses removed (weak solutions), plus one extra condition -/

/-- (B), weak solutions: every repeating start has a trace weak solution (zero force) with repeating
velocity (10) and the extra condition `X`. -/
def ClayBWeakWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionPeriodic u0 →
    ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun _ => 0) u0 u p ∧
      WeakVelocityPeriodic u ∧ X u p

/-- (B), weak solutions, under the reading "minimal period exactly 1" for the start. -/
def ClayBWeakMinWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionPeriodic u0 → MinimalPeriodOne u0 →
    ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun _ => 0) u0 u p ∧
      WeakVelocityPeriodic u ∧ X u p

/-- (D), weak solutions: some repeating start and force (8), (9) have no trace weak solution with
repeating velocity and the extra condition `X`. -/
def ClayDWeakWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∃ (u0 : Space → Space) (f : Space → ℝ → Space), InitialVelocityConditionPeriodic u0 ∧
    ForceConditionPeriodic f ∧
    ¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧
      WeakVelocityPeriodic u ∧ X u p

/-- (D), weak solutions, under the reading "minimal period exactly 1" for the start. -/
def ClayDWeakMinWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∃ (u0 : Space → Space) (f : Space → ℝ → Space), InitialVelocityConditionPeriodic u0 ∧
    MinimalPeriodOne u0 ∧ ForceConditionPeriodic f ∧
    ¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧
      WeakVelocityPeriodic u ∧ X u p

/-- (A), weak solutions on all of space: every decaying start has a trace weak solution (zero force) with
finite energy (7) and the extra condition `X`. -/
def ClayAWeakWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionDecay u0 →
    ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun _ => 0) u0 u p ∧ WeakEnergy u ∧ X u p

/-- (C), weak solutions on all of space: some decaying start and force (5) have no trace weak solution
with finite energy and the extra condition `X`. -/
def ClayCWeakWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∃ (u0 : Space → Space) (f : Space → ℝ → Space), InitialVelocityConditionDecay u0 ∧
    ForceConditionDecay f ∧
    ¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧
      WeakEnergy u ∧ X u p

theorem not_clayBWeak_of_min {ν : ℝ} {X : Velocity → Pressure → Prop}
    (h : ¬ ClayBWeakMinWith ν X) : ¬ ClayBWeakWith ν X :=
  fun hB => h (fun u0 h0 _ => hB u0 h0)

theorem clayDWeak_of_min {ν : ℝ} {X : Velocity → Pressure → Prop}
    (h : ClayDWeakMinWith ν X) : ClayDWeakWith ν X := by
  obtain ⟨u0, f, h0, -, hf, hno⟩ := h
  exact ⟨u0, f, h0, hf, hno⟩

/-! ## 4. Test fields `psi ε (t) φ(x)` -/

def testField (ε : ℝ) (φ : R3 → R3) : Velocity := fun w => psi ε w.2 • φ w.1

theorem testField_eq (ε : ℝ) (φ : R3 → R3) : testField ε φ = fun w => psi ε w.2 • φ w.1 := rfl

theorem tsupport_sub {α E : Type*} [TopologicalSpace α] [Zero E] (f : α → E) (K : Set α)
    (hK : IsClosed K) (h : ∀ w, w ∉ K → f w = 0) : tsupport f ⊆ K :=
  closure_minimal (fun w hw => by by_contra h'; exact hw (h w h')) hK

theorem slab_sub (R ε : ℝ) (hε : 0 < ε) :
    Metric.closedBall (0 : R3) R ×ˢ Icc ε (3 * ε) ⊆ positiveDomain :=
  fun w hw => ⟨mem_univ _, lt_of_lt_of_le hε hw.2.1⟩

theorem slab_compact (R ε : ℝ) : IsCompact (Metric.closedBall (0 : R3) R ×ˢ Icc ε (3 * ε)) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

theorem testField_textTest (ε : ℝ) (hε : 0 < ε) (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ) (R : ℝ)
    (hφS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → φ x = 0) : TextTest (testField ε φ) := by
  have hz : ∀ w, w ∉ Metric.closedBall (0 : R3) R ×ˢ Icc ε (3 * ε) → testField ε φ w = 0 := by
    intro w hw
    by_cases h1 : w.1 ∈ Metric.closedBall (0 : R3) R
    · have h2 : w.2 ∉ Icc ε (3 * ε) := fun h2 => hw ⟨h1, h2⟩
      have : psi ε w.2 = 0 := by
        apply psi_zero ε w.2 hε
        by_contra hc
        push Not at hc
        exact h2 ⟨hc.1.le, hc.2.le⟩
      simp [testField, this]
    · simp [testField, hφS w.1 h1]
  refine ⟨((psi_contDiff ε).comp contDiff_snd).smul (hφ.comp contDiff_fst),
    HasCompactSupport.intro (slab_compact R ε) hz, ?_⟩
  exact (tsupport_sub _ _ (slab_compact R ε).isClosed hz).trans (slab_sub R ε hε)

/-- Derivatives of the spatial field, as a matrix: `Dφ φ x i j = ∂ⱼ φᵢ (x)`. -/
def Dφ (φ : R3 → R3) (x : R3) (i j : Fin 3) : ℝ := (fderiv ℝ φ x (EuclideanSpace.single j 1)) i

/-- The Laplacian of the spatial field. -/
def Lφ (φ : R3 → R3) (x : R3) : R3 :=
  ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1)

theorem dir_smooth (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ) (v : R3) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ φ y v) :=
  (hφ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem Dφ_cont (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) :
    Continuous (fun x => Dφ φ x i j) :=
  (show Continuous fun y : R3 => y i by fun_prop).comp (dir_smooth φ hφ _).continuous

theorem Lφ_cont (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ) : Continuous (Lφ φ) := by
  unfold Lφ
  refine continuous_finsetSum _ fun j _ => ?_
  exact dir_smooth _ (dir_smooth φ hφ _) _ |>.continuous

theorem fderiv_zero_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : R3 → E) (R : ℝ)
    (hφS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → φ x = 0) (x : R3)
    (hx : x ∉ Metric.closedBall (0 : R3) R) : fderiv ℝ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact hφS y hy
  rw [hev.fderiv_eq]; simp

theorem Dφ_zero (φ : R3 → R3) (R : ℝ) (hφS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → φ x = 0)
    (x : R3) (hx : x ∉ Metric.closedBall (0 : R3) R) (i j : Fin 3) : Dφ φ x i j = 0 := by
  simp [Dφ, fderiv_zero_off φ R hφS x hx]

theorem Lφ_zero (φ : R3 → R3) (R : ℝ) (hφS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → φ x = 0)
    (x : R3) (hx : x ∉ Metric.closedBall (0 : R3) R) : Lφ φ x = 0 := by
  unfold Lφ
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : ∀ y, y ∉ Metric.closedBall (0 : R3) R →
      fderiv ℝ φ y (EuclideanSpace.single j 1) = 0 := fun y hy => by
    simp [fderiv_zero_off φ R hφS y hy]
  simp [fderiv_zero_off _ R h1 x hx]

/-! ## 5. From the identity to the averaged pairing -/

theorem positiveDomain_sub_domain : positiveDomain ⊆ domain :=
  fun z hz => ⟨mem_univ _, mem_Ici.2 (le_of_lt hz.2)⟩

theorem measurableSet_positiveDomain : MeasurableSet positiveDomain :=
  MeasurableSet.univ.prod measurableSet_Ioi

theorem pairing_of_identity (ν : ℝ) (u : Velocity) (p : Pressure)
    (hmom : CorrectedIdentity ν (fun _ => 0) u p) (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ) (R : ℝ)
    (hφS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → φ x = 0) (ε : ℝ) (hε : 0 < ε)
    (hA : A u (testField ε φ) = 0) (hP : P p (testField ε φ) = 0) :
    IntegrableOn (fun z : R3 × ℝ => psi ε z.2 * pairing (Dφ φ) (Lφ φ) ν z.1 (u z))
        (univ ×ˢ Ioi (0 : ℝ)) ∧
      ∫ z in univ ×ˢ Ioi (0 : ℝ), psi ε z.2 * pairing (Dφ φ) (Lφ φ) ν z.1 (u z) = 0 := by
  set θ := testField ε φ with hθdef
  obtain ⟨hint, hident⟩ := hmom θ (testField_textTest ε hε φ hφ R hφS)
  have hdom : ∀ z ∈ positiveDomain, z ∈ domain := fun z hz => positiveDomain_sub_domain hz
  have eB : ∀ i j, EqOn (fun z => u z i * u z j * «partial» j θ z i)
      (fun z => psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j)) positiveDomain := by
    intro i j z hz
    simp only [hθdef]
    rw [testField_eq, partial_prod_field (psi ε) φ (psi_contDiff ε) hφ j z (hdom z hz)]
    simp only [Dφ, PiLp.smul_apply, smul_eq_mul]
    ring
  have eL : EqOn (fun z => inner ℝ (u z) (laplacian θ z))
      (fun z => psi ε z.2 * inner ℝ (u z) (Lφ φ z.1)) positiveDomain := by
    intro z hz
    simp only [hθdef]
    rw [testField_eq, laplacian_prod_field (psi ε) φ (psi_contDiff ε) hφ z (hdom z hz), inner_smul_right]
    rfl
  have hBi : ∀ i j, IntegrableOn (fun z => psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j))
      positiveDomain := fun i j => (hint.2.1 i j).congr_fun (eB i j) measurableSet_positiveDomain
  have hLi : IntegrableOn (fun z => psi ε z.2 * inner ℝ (u z) (Lφ φ z.1)) positiveDomain :=
    hint.2.2.1.congr_fun eL measurableSet_positiveDomain
  have hB : B u θ = ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ z in positiveDomain, psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j) := by
    unfold B
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact setIntegral_congr_fun measurableSet_positiveDomain (eB i j)
  have hL : L ν u θ = ν * ∫ z in positiveDomain, psi ε z.2 * inner ℝ (u z) (Lφ φ z.1) := by
    unfold L
    rw [setIntegral_congr_fun measurableSet_positiveDomain eL]
  have hF : F (fun _ => 0) θ = 0 := by unfold F; simp
  have hBL : B u θ + L ν u θ = 0 := by linarith
  have hpt : ∀ z : R3 × ℝ, psi ε z.2 * pairing (Dφ φ) (Lφ φ) ν z.1 (u z)
      = (∑ i : Fin 3, ∑ j : Fin 3, psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j))
        + ν * (psi ε z.2 * inner ℝ (u z) (Lφ φ z.1)) := by
    intro z
    simp only [pairing, mul_add, Finset.mul_sum]
    ring
  have hsumi : IntegrableOn (fun z : R3 × ℝ =>
      ∑ i : Fin 3, ∑ j : Fin 3, psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j)) positiveDomain :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hBi i j
  have hcomb : IntegrableOn (fun z : R3 × ℝ => (∑ i : Fin 3, ∑ j : Fin 3,
      psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j)) + ν * (psi ε z.2 * inner ℝ (u z) (Lφ φ z.1)))
      positiveDomain := hsumi.add (hLi.const_mul ν)
  simp_rw [hpt]
  refine ⟨hcomb, ?_⟩
  show ∫ z in positiveDomain, _ = 0
  rw [integral_add hsumi (hLi.const_mul ν), integral_const_mul, integral_finset_sum _
    (fun i _ => integrable_finset_sum _ fun j _ => hBi i j)]
  simp_rw [integral_finset_sum _ (fun j _ => hBi _ j)]
  rw [← hB, ← hL]
  exact hBL

/-- The limit: the pairing identity holds at the start. -/
theorem limit_of_degenerate (ν : ℝ) (u0 : R3 → R3) (hu0 : Continuous u0) (u : Velocity)
    (p : Pressure) (hmom : CorrectedIdentity ν (fun _ => 0) u p) (htr : StrongInitialTrace u u0)
    (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ) (R : ℝ)
    (hφS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → φ x = 0)
    (hAP : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → A u (testField ε φ) = 0 ∧ P p (testField ε φ) = 0) :
    ∫ x, pairing (Dφ φ) (Lφ φ) ν x (u0 x) = 0 :=
  limit_identity u u0 hu0 htr R (Dφ φ) (Lφ φ) ν (Dφ_cont φ hφ) (Lφ_cont φ hφ)
    (fun x hx i j => Dφ_zero φ R hφS x hx i j) (Lφ_zero φ R hφS)
    (fun ε hε _ => pairing_of_identity ν u p hmom φ hφ R hφS ε hε (hAP ε hε (by assumption)).1
      (hAP ε hε (by assumption)).2)

/-! ## 6. The two weak compatibility equations -/

theorem divergence_testField (ε : ℝ) (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ)
    (hdiv : ∀ x, ∑ j : Fin 3, Dφ φ x j j = 0) :
    ∀ z ∈ positiveDomain, divergence (testField ε φ) z = 0 := by
  intro z hz
  rw [testField_eq, divergence_prod_field (psi ε) φ (psi_contDiff ε) hφ z
    (positiveDomain_sub_domain hz)]
  have := hdiv z.1
  simp only [Dφ] at this
  rw [this, mul_zero]

/-- Frozen-curl compatibility equation, weak form: if `curl ∂ₜu = 0` in distributions (zero force), then
for every smooth divergence-free spatial field `φ` vanishing outside a ball,
`∫ u0ᵢ u0ⱼ ∂ⱼφᵢ + ν ∫ u0 · Δφ = 0`. -/
theorem frozen_curl_obstruction (ν : ℝ) (u0 : R3 → R3) (hu0 : Continuous u0) (u : Velocity)
    (p : Pressure) (hmom : CorrectedIdentity ν (fun _ => 0) u p) (htr : StrongInitialTrace u u0)
    (hcurl : WeakCurlTimeZero u) (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ) (R : ℝ)
    (hφS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → φ x = 0)
    (hdiv : ∀ x, ∑ j : Fin 3, Dφ φ x j j = 0) :
    ∫ x, pairing (Dφ φ) (Lφ φ) ν x (u0 x) = 0 := by
  refine limit_of_degenerate ν u0 hu0 u p hmom htr φ hφ R hφS fun ε hε _ => ⟨?_, ?_⟩
  · exact hcurl _ (testField_textTest ε hε φ hφ R hφS) (divergence_testField ε φ hφ hdiv)
  · unfold P
    rw [setIntegral_congr_fun measurableSet_positiveDomain (g := fun _ => (0 : ℝ))
      (fun z hz => by simp only; rw [divergence_testField ε φ hφ hdiv z hz, mul_zero])]
    simp

/-- Spatial gradient field of a scalar function. -/
def gradField (g : R3 → ℝ) (x : R3) : R3 :=
  coordinates.symm (fun j => fderiv ℝ g x (EuclideanSpace.single j 1))

theorem gradField_smooth (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (gradField g) := by
  unfold gradField
  refine coordinates.symm.contDiff.comp (contDiff_pi.2 fun j => ?_)
  exact (hg.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem gradField_zero (g : R3 → ℝ) (R : ℝ) (hgS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → g x = 0)
    (x : R3) (hx : x ∉ Metric.closedBall (0 : R3) R) : gradField g x = 0 := by
  have h := fderiv_zero_off g R hgS x hx
  have : (fun j : Fin 3 => fderiv ℝ g x (EuclideanSpace.single j 1)) = 0 := by
    funext j; simp [h]
  rw [gradField, this, map_zero]

theorem partial_prod_scalar (φ : ℝ → ℝ) (g : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (j : Fin 3) (z : SpaceTime) (hz : z ∈ domain) :
    «partial» j (fun w : SpaceTime => φ w.2 * g w.1) z
      = φ z.2 * fderiv ℝ g z.1 (EuclideanSpace.single j 1) := by
  have hF : ContDiff ℝ ∞ (fun w : SpaceTime => φ w.2 * g w.1) :=
    (hφ.comp contDiff_snd).mul (hg.comp contDiff_fst)
  unfold «partial» derivative
  rw [DifferentiableAt.fderivWithin (hF.differentiable (by simp) z) (uniqueDiffOn_dom z hz)]
  have h1 : HasFDerivAt (fun w : SpaceTime => φ w.2)
      ((fderiv ℝ φ z.2).comp (ContinuousLinearMap.snd ℝ Space ℝ)) z :=
    ((hφ.differentiable (by simp)) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h2 : HasFDerivAt (fun w : SpaceTime => g w.1)
      ((fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ Space ℝ)) z :=
    ((hg.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h3 : HasFDerivAt (fun w : SpaceTime => φ w.2 * g w.1) _ z := h1.mul h2
  rw [h3.fderiv]
  simp [spatialDirection]

theorem gradient_prod_scalar (φ : ℝ → ℝ) (g : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (z : SpaceTime) (hz : z ∈ domain) :
    gradient (fun w : SpaceTime => φ w.2 * g w.1) z = φ z.2 • gradField g z.1 := by
  have e : (fun j => «partial» j (fun w : SpaceTime => φ w.2 * g w.1) z)
      = φ z.2 • (fun j : Fin 3 => fderiv ℝ g z.1 (EuclideanSpace.single j 1)) := by
    funext j
    rw [partial_prod_scalar φ g hφ hg j z hz]
    rfl
  unfold Statement.gradient
  rw [e, map_smul]
  rfl

theorem deriv_psi_zero (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : t ∉ Icc ε (3 * ε)) :
    deriv (psi ε) t = 0 := by
  have hU : ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∀ s ∈ U, s ≤ ε ∨ 3 * ε ≤ s := by
    by_cases h1 : t < ε
    · exact ⟨Iio ε, isOpen_Iio, h1, fun s hs => Or.inl (le_of_lt hs)⟩
    · have h2 : 3 * ε < t := by
        by_contra h2
        exact ht ⟨not_lt.1 h1, not_lt.1 h2⟩
      exact ⟨Ioi (3 * ε), isOpen_Ioi, h2, fun s hs => Or.inr (le_of_lt hs)⟩
  obtain ⟨U, hUo, htU, hUs⟩ := hU
  have hev : psi ε =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hUo.mem_nhds htU] with s hs
    exact psi_zero ε s hε (hUs s hs)
  rw [hev.deriv_eq]; simp

theorem dpsi_smooth (ε : ℝ) : ContDiff ℝ ∞ (deriv (psi ε)) :=
  (contDiff_infty_iff_deriv.1 (psi_contDiff ε)).2

/-- Pressure-free compatibility equation, weak form: if `∇p = 0` in distributions (zero force) and
`div u = 0` in distributions, then for every smooth scalar `g` vanishing outside a ball, the pairing of the
start with the gradient test `∇g` vanishes. -/
theorem pressure_free_obstruction (ν : ℝ) (u0 : R3 → R3) (hu0 : Continuous u0) (u : Velocity)
    (p : Pressure) (hmom : CorrectedIdentity ν (fun _ => 0) u p) (htr : StrongInitialTrace u u0)
    (hdivu : WeakDivFree u) (hpf : WeakPressureFree p) (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) (R : ℝ)
    (hgS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → g x = 0) :
    ∫ x, pairing (Dφ (gradField g)) (Lφ (gradField g)) ν x (u0 x) = 0 := by
  have hφ := gradField_smooth g hg
  have hφS := gradField_zero g R hgS
  refine limit_of_degenerate ν u0 hu0 u p hmom htr (gradField g) hφ R hφS fun ε hε _ => ⟨?_, ?_⟩
  · -- the time term is the pairing of `u` with a spatial gradient
    set Θ : SpaceTime → ℝ := fun w => deriv (psi ε) w.2 * g w.1 with hΘ
    have hz : ∀ w, w ∉ Metric.closedBall (0 : R3) R ×ˢ Icc ε (3 * ε) → Θ w = 0 := by
      intro w hw
      by_cases h1 : w.1 ∈ Metric.closedBall (0 : R3) R
      · have h2 : w.2 ∉ Icc ε (3 * ε) := fun h2 => hw ⟨h1, h2⟩
        simp [hΘ, deriv_psi_zero ε hε w.2 h2]
      · simp [hΘ, hgS w.1 h1]
    have hΘt : ScalarTextTest Θ :=
      ⟨((dpsi_smooth ε).comp contDiff_snd).mul (hg.comp contDiff_fst),
        HasCompactSupport.intro (slab_compact R ε) hz,
        (tsupport_sub _ _ (slab_compact R ε).isClosed hz).trans (slab_sub R ε hε)⟩
    have eA : EqOn (fun z => inner ℝ (u z) (timePartial (testField ε (gradField g)) z))
        (fun z => inner ℝ (u z) (gradient Θ z)) positiveDomain := by
      intro z hz
      simp only
      rw [testField_eq, timePartial_prod_field (psi ε) (gradField g) (psi_contDiff ε) hφ z
        (positiveDomain_sub_domain hz), hΘ,
        gradient_prod_scalar (deriv (psi ε)) g (dpsi_smooth ε) hg z (positiveDomain_sub_domain hz)]
    unfold A
    rw [setIntegral_congr_fun measurableSet_positiveDomain eA]
    exact (hdivu Θ hΘt).2
  · exact hpf _ (testField_textTest ε hε (gradField g) hφ R hφS)

end WeakClass

#print axioms WeakClass.TraceWeakSolution.hasInitialTrace
#print axioms WeakClass.pairing_of_identity
#print axioms WeakClass.limit_of_degenerate
#print axioms WeakClass.frozen_curl_obstruction
#print axioms WeakClass.pressure_free_obstruction
