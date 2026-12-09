import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

                                                                           
noncomputable section
open Set MeasureTheory
namespace JustExploringWaiting

theorem entry_from_integral (psi : ℝ → ℝ) (T cap etaSq : ℝ)
    (hT : 0 < T) (hpsi : ContinuousOn psi (Icc 0 T))
    (hbudget : (∫ s in (0 : ℝ)..T, psi s) ≤ cap) (hwait : cap ≤ T*etaSq) :
    ∃ t ∈ Icc 0 T, psi t ≤ etaSq := by
  have hpsi' : ContinuousOn psi (uIcc 0 T) := by simpa [uIcc_of_le hT.le] using hpsi
  obtain ⟨t,ht,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    hpsi' (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 T)
      (fun s _ => (by norm_num : (0 : ℝ) ≤ 1))
  have ht' : t ∈ Icc 0 T := by simpa [uIcc_of_le hT.le] using ht
  have havg : (∫ s in (0 : ℝ)..T, psi s) = psi t*T := by simpa using he
  refine ⟨t,ht',?_⟩
  rw [havg] at hbudget
  nlinarith

theorem physical_waiting_identity (nu m c E0 : ℝ) (hnu : 0 < nu) (hm : 0 < m)
    (hc : 0 < c) :
    (8*c^2*E0/(nu^3*m^3))*(nu*m/(4*c))^2 = E0/(2*nu*m) := by
  field_simp
  <;> ring

theorem physical_entry (psi : ℝ → ℝ) (nu m c E0 : ℝ)
    (hnu : 0 < nu) (hm : 0 < m) (hc : 0 < c) (hE : 0 < E0)
    (hpsi : ContinuousOn psi (Icc 0 (8*c^2*E0/(nu^3*m^3))))
    (hbudget : (∫ s in (0 : ℝ)..(8*c^2*E0/(nu^3*m^3)), psi s) ≤ E0/(2*nu*m)) :
    ∃ t ∈ Icc 0 (8*c^2*E0/(nu^3*m^3)), psi t ≤ (nu*m/(4*c))^2 := by
  have hT : 0 < 8*c^2*E0/(nu^3*m^3) := by positivity
  apply entry_from_integral psi _ _ _ hT hpsi hbudget
  exact (physical_waiting_identity nu m c E0 hnu hm hc).ge

end JustExploringWaiting
#print axioms JustExploringWaiting.entry_from_integral
#print axioms JustExploringWaiting.physical_waiting_identity
#print axioms JustExploringWaiting.physical_entry
