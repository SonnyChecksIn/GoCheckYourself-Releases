/-
c-closures, 27 Oct 2026. GCY.
Two generic lemmas (Mathlib only) used by the energy-inequality reading of the ordinary printed (C):
 * `bound_all_of_ae`: a bound on the energy that holds for almost every t >= 0 holds for every t >= 0,
   when the energy is a lower-semicontinuous function of t by Fatou (the written proof: Fatou and
   continuity in time).
 * `work_bound`: the work of a compactly supported force against a continuous velocity is bounded.
-/
import Mathlib

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CClosures

abbrev R3 := EuclideanSpace ℝ (Fin 3)

theorem bound_all_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℝ → α → ℝ≥0∞) (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (F t))
    (hcont : ∀ a, ContinuousOn (fun t => F t a) (Ici (0:ℝ))) (B : ℝ≥0∞)
    (hae : ∀ᵐ t ∂(volume.restrict (Ici (0:ℝ))), ∫⁻ a, F t a ∂μ ≤ B) :
    ∀ t0 : ℝ, 0 ≤ t0 → ∫⁻ a, F t0 a ∂μ ≤ B := by
  intro t0 ht0
  have hex : ∀ n : ℕ, ∃ t ∈ Ioo t0 (t0 + 1 / ((n:ℝ) + 1)), ∫⁻ a, F t a ∂μ ≤ B := by
    intro n
    have hpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have hne : volume (Ioo t0 (t0 + 1 / ((n:ℝ) + 1))) ≠ 0 := by
      rw [Real.volume_Ioo]
      simpa using hpos
    have hsub : Ioo t0 (t0 + 1 / ((n:ℝ) + 1)) ⊆ Ici (0:ℝ) := fun t ht => le_trans ht0 ht.1.le
    have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae
    exact Measure.exists_mem_of_measure_ne_zero_of_ae hne hae'
  choose t ht hb using hex
  have ht_tendsto : Tendsto t atTop (𝓝 t0) := by
    have h1 : Tendsto (fun n : ℕ => t0 + 1 / ((n:ℝ) + 1)) atTop (𝓝 t0) := by
      simpa using (tendsto_const_nhds (x := t0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => (ht n).1.le) (fun n => (ht n).2.le)
  have ht_within : Tendsto t atTop (𝓝[Ici (0:ℝ)] t0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht_tendsto, Eventually.of_forall fun n => le_trans ht0 (ht n).1.le⟩
  have hlim : ∀ a, Tendsto (fun n => F (t n) a) atTop (𝓝 (F t0 a)) := fun a =>
    ((hcont a).continuousWithinAt ht0).tendsto.comp ht_within
  calc ∫⁻ a, F t0 a ∂μ = ∫⁻ a, liminf (fun n => F (t n) a) atTop ∂μ := by
        congr 1; funext a; exact (hlim a).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ a, F (t n) a ∂μ) atTop := lintegral_liminf_le (fun n => hmeas (t n) (le_trans ht0 (ht n).1.le))
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hb)

theorem work_bound (g : ℝ × R3 → ℝ) (S0 : Set (ℝ × R3)) (hS : volume S0 < ∞) (M : ℝ)
    (hM : ∀ z ∈ S0, ‖g z‖ ≤ M) (hz : ∀ z : ℝ × R3, 0 ≤ z.1 → z ∉ S0 → g z = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖∫ z in Ioc (0:ℝ) t ×ˢ (univ : Set R3), g z‖ ≤ max M 0 * (volume S0).toReal := by
  have hA : MeasurableSet (Ioc (0:ℝ) t ×ˢ (univ : Set R3)) := measurableSet_Ioc.prod MeasurableSet.univ
  have h1 : ∫ z in Ioc (0:ℝ) t ×ˢ (univ : Set R3), g z
      = ∫ z in (Ioc (0:ℝ) t ×ˢ (univ : Set R3)) ∩ S0, g z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA inter_subset_left
    intro z hzm
    apply hz z hzm.1.1.1.le
    intro hS0
    exact hzm.2 ⟨hzm.1, hS0⟩
  rw [h1]
  have hfin : volume ((Ioc (0:ℝ) t ×ˢ (univ : Set R3)) ∩ S0) < ∞ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) hS
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g) (C := max M 0) hfin
    (fun z hz' => le_trans (hM z hz'.2) (le_max_left _ _))
  refine le_trans h2 ?_
  apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
  exact ENNReal.toReal_mono hS.ne (measure_mono inter_subset_right)

end CClosures

#print axioms CClosures.bound_all_of_ae
#print axioms CClosures.work_bound
