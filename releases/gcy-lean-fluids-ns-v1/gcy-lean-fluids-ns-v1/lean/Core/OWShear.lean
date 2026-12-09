import NSContinuation
import StatementBridge
import ForcePrinted
import OWDefs

/- Original-wording part (27-28 Oct 2026). GCY.
   (B), the repeating box, original wording: an extra IDENTITY that degenerates makes (B) NOT MET.
   The four degenerate identities are the book's pointwise forms
   (dt u = 0, dt u + grad p = 0, curl dt u = 0, grad p = 0). The step from the integral
   identity quantified over test fields to these pointwise forms is the book's written
   "extra-identity reduction"; it is NOT proved here. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace OriginalWording
open NavierStokes.Comparator
open JustCheckin JustCheckin.StatementBridge NSLemmas.Targets NSContinuation

/-! ### The pointwise degenerate identities, for a Clay-style solution `(v, p)` -/

def Stationary (v : R3 → ℝ → R3) : Prop :=
  ∀ x : R3, ∀ t ≥ 0, derivWithin (v x ·) (Ici 0) t = 0

def PressureCancels (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ) : Prop :=
  ∀ x : R3, ∀ t ≥ 0, derivWithin (v x ·) (Ici 0) t + _root_.gradient (p · t) x = 0

def CurlTimeZero (v : R3 → ℝ → R3) : Prop :=
  ∀ x : R3, ∀ t ≥ 0,
    NavierStokes.SpatialCurl.curl (fun y => derivWithin (v y ·) (Ici 0) t) x = 0

def PressureFree (p : R3 → ℝ → ℝ) : Prop :=
  ∀ x : R3, ∀ t ≥ 0, _root_.gradient (p · t) x = 0

/-! ### Bridge: a Clay solution is a book `SmoothSolution` -/

/-- A Clay-style solution with force `F` (in the book's `SpaceTime` convention) is the book's
`SmoothSolution` for the same force, start, velocity and pressure. -/
theorem smoothSolution_of_clay_force {ν : ℝ} {F : Velocity} {u0 : R3 → R3}
    {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : ClaySolution ν u0 (Function.curry F) v p) :
    SmoothSolution ν F u0 (Function.uncurry v) (Function.uncurry p) := by
  have hu : Smooth (Function.uncurry v) := h.velocity_smooth
  have hp : Smooth (Function.uncurry p) := h.pressure_smooth
  refine ⟨hu, hp, ?_, ?_, h.initial_condition⟩
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    exact (JustCheckin.StatementBridge.momentum_iff ν F (Function.uncurry v) (Function.uncurry p)
      hu hp x t ht).mpr (h.navier_stokes x t ht)
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    rw [JustCheckin.StatementBridge.divergence_eq (Function.uncurry v) hu x t ht]
    exact h.div_free x t ht

/-- For the start 0 (from rest), Clay's solution class is the book's printed solution
`Statement.PrintedSolution` (from rest), transported to the comparator's argument order. -/
theorem clayB_rest_iff (ν : ℝ) (f u : Velocity) (p : Pressure) :
    Statement.PrintedSolution ν f u p ↔
      ClaySolution ν (fun _ => 0) (curryField f) (curryField u) (curryField p) := by
  rw [JustCheckin.StatementBridge.printed_solution_iff, JustCheckin.StatementBridge.periodic_iff]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h, hp⟩
  · intro h
    exact ⟨h.toNavierStokesExistenceAndSmoothness, h.velocity_periodic⟩

theorem smoothSolution_of_clay {ν : ℝ} {u0 : R3 → R3} {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : ClaySolution ν u0 (fun _ _ => 0) v p) :
    SmoothSolution ν (fun _ => 0) u0 (Function.uncurry v) (Function.uncurry p) :=
  smoothSolution_of_clay_force (F := fun _ => 0) h

theorem timePartial_uncurry {v : R3 → ℝ → R3} (hu : Smooth (Function.uncurry v))
    (x : R3) {t : ℝ} (ht : 0 ≤ t) :
    Statement.timePartial (Function.uncurry v) (x, t) = derivWithin (v x ·) (Ici 0) t :=
  (JustCheckin.StatementBridge.time_slice (Function.uncurry v) hu x t ht).symm

theorem gradient_uncurry {p : R3 → ℝ → ℝ} (hp : Smooth (Function.uncurry p))
    (x : R3) {t : ℝ} (ht : 0 ≤ t) :
    Statement.gradient (Function.uncurry p) (x, t) = _root_.gradient (p · t) x :=
  JustCheckin.StatementBridge.gradient_eq (Function.uncurry p) hp x t ht

theorem Stationary.toUltra {v : R3 → ℝ → R3} (hu : Smooth (Function.uncurry v))
    (h : Stationary v) : ∀ z ∈ domain, Statement.timePartial (Function.uncurry v) z = 0 := by
  rintro ⟨x, t⟩ ⟨_, ht⟩
  rw [timePartial_uncurry hu x ht]
  exact h x t ht

theorem PressureCancels.toUltra {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (hu : Smooth (Function.uncurry v)) (hp : Smooth (Function.uncurry p))
    (h : PressureCancels v p) :
    ∀ z ∈ domain, Statement.timePartial (Function.uncurry v) z +
      Statement.gradient (Function.uncurry p) z = 0 := by
  rintro ⟨x, t⟩ ⟨_, ht⟩
  rw [timePartial_uncurry hu x ht, gradient_uncurry hp x ht]
  exact h x t ht

theorem CurlTimeZero.toUltra {v : R3 → ℝ → R3} (hu : Smooth (Function.uncurry v))
    (h : CurlTimeZero v) :
    ∀ z ∈ domain, curlField (Statement.timePartial (Function.uncurry v)) z = 0 := by
  rintro ⟨x, t⟩ ⟨_, ht⟩
  have hfun : (fun y : R3 => Statement.timePartial (Function.uncurry v) (y, t)) =
      fun y => derivWithin (v y ·) (Ici 0) t :=
    funext fun y => timePartial_uncurry hu y ht
  change NavierStokes.SpatialCurl.curl
    (fun y => Statement.timePartial (Function.uncurry v) (y, t)) x = 0
  rw [hfun]
  exact h x t ht

theorem PressureFree.toUltra {p : R3 → ℝ → ℝ} (hp : Smooth (Function.uncurry p))
    (h : PressureFree p) : ∀ z ∈ domain, Statement.gradient (Function.uncurry p) z = 0 := by
  rintro ⟨x, t⟩ ⟨_, ht⟩
  rw [gradient_uncurry hp x ht]
  exact h x t ht

/-! ### The shear starts (smooth, divergence free, repeating) -/

theorem shearStart_eq_wave_zero : shearStart = fun x => wave 1 0 (x, 0) :=
  funext fun x => shear_eq_wave x 0

theorem shearStart_periodic_start : InitialVelocityConditionPeriodic shearStart where
  div_free := by
    intro x
    have h := JustCheckin.StatementBridge.divergence_eq (wave 1 0) (smooth_wave 1 0) x 0 le_rfl
    have hc : (curryField (wave 1 0) · 0) = shearStart :=
      funext (fun y => (shear_eq_wave y 0).symm)
    rw [hc] at h
    rw [← h]
    exact shear_divergence_zero (x, 0) ⟨mem_univ _, Set.mem_Ici.mpr le_rfl⟩
  smooth := by
    rw [shearStart_eq_wave_zero]
    exact (smooth_wave 1 0).comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun x => ⟨mem_univ _, Set.mem_Ici.mpr le_rfl⟩)
  isOnePeriodic := by
    intro x i
    ext k
    fin_cases k <;> fin_cases i <;>
      simp [shearStart, coordinates, mul_add, Real.sin_add_two_pi]

theorem crossed_divergence_zero : ∀ z ∈ domain, Statement.divergence crossed z = 0 := by
  intro z hz
  have hw : Statement.divergence (wave 0 1) z = 0 := by
    simp [Statement.divergence, partial_wave 0 1 _ hz, Fin.sum_univ_three, coordL,
      spatialDirection]
  have := NSContinuation.divergence_add (smooth_wave 1 0) (smooth_wave 0 1) (z := z) hz
  unfold crossed
  rw [show Statement.divergence (wave 1 0 + wave 0 1) z = _ from this, shear_divergence_zero z hz, hw]
  simp

theorem crossedShearStart_periodic_start :
    InitialVelocityConditionPeriodic crossedShearStart where
  div_free := by
    intro x
    have h := JustCheckin.StatementBridge.divergence_eq crossed smooth_crossed x 0 le_rfl
    have hc : (curryField crossed · 0) = crossedShearStart :=
      funext (fun y => (crossed_eq_start y 0).symm)
    rw [hc] at h
    rw [← h]
    exact crossed_divergence_zero (x, 0) ⟨mem_univ _, Set.mem_Ici.mpr le_rfl⟩
  smooth := by
    have : crossedShearStart = fun x => crossed (x, 0) := funext fun x => crossed_eq_start x 0
    rw [this]
    exact smooth_crossed.comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun x => ⟨mem_univ _, Set.mem_Ici.mpr le_rfl⟩)
  isOnePeriodic := by
    intro x i
    ext k
    fin_cases k <;> fin_cases i <;>
      simp [crossedShearStart, coordinates, mul_add, Real.sin_add_two_pi]

/-! ### (B), original wording, an extra degenerate identity: NOT MET -/

/-- (B) with the extra identity `dt u = 0`: NOT MET (start: the shear). -/
theorem B_stationary_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWith ν (fun v _ => Stationary v) := by
  intro h
  obtain ⟨v, p, hs, hst⟩ := h shearStart shearStart_periodic_start
  exact D2_shear_stationary hν (smoothSolution_of_clay hs)
    (hst.toUltra hs.velocity_smooth)

/-- (B) with the extra identity `dt u + grad p = 0`: NOT MET (start: the shear). -/
theorem B_pressure_cancels_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWith ν PressureCancels := by
  intro h
  obtain ⟨v, p, hs, hst⟩ := h shearStart shearStart_periodic_start
  exact D2_shear_cancel hν (smoothSolution_of_clay hs)
    (hst.toUltra hs.velocity_smooth hs.pressure_smooth)

/-- (B) with the extra identity `curl dt u = 0`: NOT MET (start: the shear). -/
theorem B_curl_time_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWith ν (fun v _ => CurlTimeZero v) := by
  intro h
  obtain ⟨v, p, hs, hst⟩ := h shearStart shearStart_periodic_start
  exact D2_shear_curl_time hν (smoothSolution_of_clay hs) (hst.toUltra hs.velocity_smooth)

/-- (B) with the extra identity `grad p = 0`: NOT MET (start: the crossed shear). -/
theorem B_pressure_free_not_met (ν : ℝ) (_hν : 0 < ν) :
    ¬ ClayBWith ν (fun _ p => PressureFree p) := by
  intro h
  obtain ⟨v, p, hs, hst⟩ := h crossedShearStart crossedShearStart_periodic_start
  exact D2_crossed_zero_pressure (smoothSolution_of_clay hs) (hst.toUltra hs.pressure_smooth)

/-! ### (D), original wording, the same four identities: MET (witness forces) -/

theorem shearForce_comparator :
    ForceConditionPeriodic (Function.curry shearForce) :=
  (ForcedBreakdown.printed_force_iff_comparator _).mp
    ((ForcedBreakdown.printed_force_iff_admissible _).mpr shearForce_admissible)

theorem gradientForce_comparator :
    ForceConditionPeriodic (Function.curry gradientForce) :=
  (ForcedBreakdown.printed_force_iff_comparator _).mp
    ((ForcedBreakdown.printed_force_iff_admissible _).mpr gradientForce_admissible)

/-- (D) with the extra identity `dt u = 0`: MET (start 0, force: the written exponential shear). -/
theorem D_stationary_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWith ν (fun v _ => Stationary v) := by
  refine ⟨fun _ => 0, Function.curry shearForce, const_start_periodic 0, shearForce_comparator, ?_⟩
  rintro ⟨v, p, hs, hst⟩
  exact D3a_shear_stationary_exclusion hν (smoothSolution_of_clay_force hs)
    (hst.toUltra hs.velocity_smooth)

/-- (D) with the extra identity `dt u + grad p = 0`: MET (same witness). -/
theorem D_pressure_cancels_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWith ν PressureCancels := by
  refine ⟨fun _ => 0, Function.curry shearForce, const_start_periodic 0, shearForce_comparator, ?_⟩
  rintro ⟨v, p, hs, hst⟩
  exact D1_smooth ν shearForce _ _ hν shearForce_admissible.force_smooth shearForce_nonzero_curl
    (smoothSolution_of_clay_force hs)
    (Or.inr (Or.inl (hst.toUltra hs.velocity_smooth hs.pressure_smooth)))

/-- (D) with the extra identity `curl dt u = 0`: MET (same witness). -/
theorem D_curl_time_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWith ν (fun v _ => CurlTimeZero v) := by
  refine ⟨fun _ => 0, Function.curry shearForce, const_start_periodic 0, shearForce_comparator, ?_⟩
  rintro ⟨v, p, hs, hst⟩
  exact D1_smooth ν shearForce _ _ hν shearForce_admissible.force_smooth shearForce_nonzero_curl
    (smoothSolution_of_clay_force hs) (Or.inr (Or.inr (hst.toUltra hs.velocity_smooth)))

/-- (D) with the extra identity `grad p = 0`: MET (start 0, force: the written gradient force). -/
theorem D_pressure_free_met (ν : ℝ) (_hν : 0 < ν) :
    ClayDWith ν (fun _ p => PressureFree p) := by
  refine ⟨fun _ => 0, Function.curry gradientForce, const_start_periodic 0,
    gradientForce_comparator, ?_⟩
  rintro ⟨v, p, hs, hst⟩
  exact D3a_gradient_exclusion (smoothSolution_of_clay_force hs) (hst.toUltra hs.pressure_smooth)

/-! ### (D), original wording, a smooth zero extension: MET (witness force with `f(.,0) != 0`) -/

/-- The book's residual only sees a field through its values on `domain`. -/
theorem residual_congr_domain {ν : ℝ} {f u u' : Velocity} {p p' : Pressure}
    (hu : EqOn u u' domain) (hp : EqOn p p' domain) :
    ∀ z ∈ domain, Statement.residual ν f u p z = Statement.residual ν f u' p' z := by
  intro z hz
  have hder : ∀ w ∈ domain, Statement.derivative u w = Statement.derivative u' w := by
    intro w hw
    exact fderivWithin_congr' hu hw
  have hpart : ∀ j : Fin 3, EqOn (Statement.«partial» j u) (Statement.«partial» j u') domain := by
    intro j w hw
    simp only [Statement.«partial», hder w hw]
  have hlap : Statement.laplacian u z = Statement.laplacian u' z := by
    unfold Statement.laplacian
    apply Finset.sum_congr rfl
    intro j _
    simp only [Statement.«partial»]
    rw [show Statement.derivative (Statement.«partial» j u) z =
        Statement.derivative (Statement.«partial» j u') z from
      fderivWithin_congr' (hpart j) hz]
  have hgrad : Statement.gradient p z = Statement.gradient p' z := by
    unfold Statement.gradient
    congr 1
    funext j
    simp only [Statement.«partial», show Statement.derivative p z = Statement.derivative p' z from
      fderivWithin_congr' hp hz]
  unfold Statement.residual Statement.timePartial
  rw [hder z hz, hlap, hgrad, hu hz]

/-- (D) with a smooth zero extension to negative times: MET. Start 0, force: the written
exponential shear, whose value at `t = 0` is nonzero. -/
theorem D_smooth_zero_extension_met (ν : ℝ) (_hν : 0 < ν) :
    ClayDWith ν SmoothZeroExtension := by
  refine ⟨fun _ => 0, Function.curry shearForce, const_start_periodic 0, shearForce_comparator, ?_⟩
  rintro ⟨v, p, hs, V, P, hV, hP, hVv, hPp, hV0, hP0⟩
  have hsol := smoothSolution_of_clay_force hs
  refine D3b_admissible_witness_exclusion ν (Function.uncurry V) (Function.uncurry P) hV hP
    (fun z hz => hV0 z.1 z.2 hz) (fun z hz => hP0 z.1 z.2 hz) ?_
  intro z hz
  have huv : EqOn (Function.uncurry V) (Function.uncurry v) domain :=
    fun w hw => hVv w.1 w.2 hw.2
  have hpp : EqOn (Function.uncurry P) (Function.uncurry p) domain :=
    fun w hw => hPp w.1 w.2 hw.2
  rw [residual_congr_domain (ν := ν) (f := shearForce) huv hpp z hz]
  exact hsol.2.2.1 z hz


/-! ### The same rows read as BINDING INTEGRAL IDENTITIES, conditional on the written reduction

The book's "extra-identity reduction" says: for a smooth solution, the identity tested against
every smooth compactly supported field in `R^3 x (0, infinity)` holds iff the pointwise
condition does. Only the sign algebra of this reduction is in Lean (`Wprime_*`). The
integration by parts and the fundamental lemma are written, so the three statements below take
the needed direction of the reduction as a NAMED HYPOTHESIS. -/

/-- Written reduction (a): printed (12) binding on all text tests gives `dt u + grad p = 0`. -/
def ReductionPrinted : Prop :=
  ∀ (ν : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure),
    SmoothSolution ν (fun _ => 0) u0 u p → PrintedIdentity ν (fun _ => 0) u p →
      ∀ z ∈ domain, Statement.timePartial u z + Statement.gradient p z = 0

/-- Written reduction (b): only the time sign corrected, binding, gives `grad p = 0`. -/
def ReductionTimeCorrected : Prop :=
  ∀ (ν : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure),
    SmoothSolution ν (fun _ => 0) u0 u p → TimeCorrectedIdentity ν (fun _ => 0) u p →
      ∀ z ∈ domain, Statement.gradient p z = 0

/-- Written reduction (c): only the pressure sign corrected, binding, gives `dt u = 0`. -/
def ReductionPressureCorrected : Prop :=
  ∀ (ν : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure),
    SmoothSolution ν (fun _ => 0) u0 u p → PressureCorrectedIdentity ν (fun _ => 0) u p →
      ∀ z ∈ domain, Statement.timePartial u z = 0

/-- (B) with printed (12) also binding: NOT MET, conditional on `ReductionPrinted`. -/
theorem B_printed_identity_not_met (hred : ReductionPrinted) (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWith ν (fun v p => PrintedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  obtain ⟨v, p, hs, hid⟩ := h shearStart shearStart_periodic_start
  exact D2_shear_cancel hν (smoothSolution_of_clay hs)
    (fun z hz => hred ν shearStart _ _ (smoothSolution_of_clay hs) hid z hz)

/-- (B) with only the time sign of the identity corrected, binding: NOT MET,
conditional on `ReductionTimeCorrected`. -/
theorem B_time_corrected_identity_not_met (hred : ReductionTimeCorrected) (ν : ℝ) (_hν : 0 < ν) :
    ¬ ClayBWith ν (fun v p =>
      TimeCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  obtain ⟨v, p, hs, hid⟩ := h crossedShearStart crossedShearStart_periodic_start
  exact D2_crossed_zero_pressure (smoothSolution_of_clay hs)
    (fun z hz => hred ν crossedShearStart _ _ (smoothSolution_of_clay hs) hid z hz)

/-- (B) with only the pressure sign of the identity corrected, binding: NOT MET,
conditional on `ReductionPressureCorrected`. -/
theorem B_pressure_corrected_identity_not_met (hred : ReductionPressureCorrected) (ν : ℝ)
    (hν : 0 < ν) :
    ¬ ClayBWith ν (fun v p =>
      PressureCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  obtain ⟨v, p, hs, hid⟩ := h shearStart shearStart_periodic_start
  exact D2_shear_stationary hν (smoothSolution_of_clay hs)
    (fun z hz => hred ν shearStart _ _ (smoothSolution_of_clay hs) hid z hz)

end OriginalWording

#print axioms OriginalWording.clayB_rest_iff
#print axioms OriginalWording.smoothSolution_of_clay
#print axioms OriginalWording.B_stationary_not_met
#print axioms OriginalWording.B_pressure_cancels_not_met
#print axioms OriginalWording.B_curl_time_not_met
#print axioms OriginalWording.B_pressure_free_not_met
#print axioms OriginalWording.D_stationary_met
#print axioms OriginalWording.D_pressure_cancels_met
#print axioms OriginalWording.D_curl_time_met
#print axioms OriginalWording.D_pressure_free_met
#print axioms OriginalWording.D_smooth_zero_extension_met
#print axioms OriginalWording.B_printed_identity_not_met
#print axioms OriginalWording.B_time_corrected_identity_not_met
#print axioms OriginalWording.B_pressure_corrected_identity_not_met
