import NSClose.Literal

/- GCY.
   These theorems concern the exact differential defect and finite face algebra.
   They do not formalize the integration or periodic-extension argument. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace LiteralResearch
open JustCheckin JustCheckin.Statement NSClose

def pressureDefect (j : Fin 3) (p : Pressure) : Pressure :=
  fun z => shift j p z - p z

theorem gradient_shift (j : Fin 3) (p : Pressure) (z : SpaceTime) :
    gradient (shift j p) z = gradient p (z + spatialDirection j) := by
  unfold gradient
  congr 1
  funext i
  exact congrFun (partial_shift i j p) z

theorem gradient_sub (p q : Pressure) (hp : Smooth p) (hq : Smooth q)
    (z : SpaceTime) (hz : z ∈ domain) :
    gradient (fun w => p w - q w) z = gradient p z - gradient q z := by
  unfold gradient
  rw [← map_sub]
  congr 1
  funext i
  exact partial_sub i p q hp hq z hz

/-- A periodic force suffices for the shifted PDE if the pressure is shifted too. -/
theorem shifted_momentum (ν : ℝ) (f u : Velocity) (p : Pressure)
    (hf : Periodic f)
    (hm : ∀ z ∈ domain, residual ν f u p z = 0)
    (j : Fin 3) (z : SpaceTime) (hz : z ∈ domain) :
    residual ν f (shift j u) (shift j p) z = 0 := by
  have he := hm _ (mem_domain_add z j hz)
  have hfz : f (z + spatialDirection j) = f z := by
    rw [add_dir]
    exact hf z hz j
  unfold Statement.residual at he ⊢
  rw [timePartial_shift, derivative_shift, laplacian_shift, gradient_shift]
  rw [hfz] at he
  simpa only [shift] using he

/-- The pressure defect is retained when the pressure is unrestricted. -/
theorem defect_with_pressure (ν : ℝ) (f u : Velocity) (p : Pressure)
    (hf : Periodic f) (hu : Smooth u) (hp : Smooth p)
    (hm : ∀ z ∈ domain, residual ν f u p z = 0)
    (j : Fin 3) (z : SpaceTime) (hz : z ∈ domain) :
    timePartial (defect j u) z +
      derivative (defect j u) z (shift j u z, 0) +
      derivative u z (defect j u z, 0) - ν • laplacian (defect j u) z +
      gradient (pressureDefect j p) z = 0 := by
  have hs := smooth_shift j u hu
  have hps := smooth_shift j p hp
  have e1 := shifted_momentum ν f u p hf hm j z hz
  have e2 := hm z hz
  unfold Statement.residual at e1 e2
  unfold defect pressureDefect
  rw [timePartial_sub _ _ hs hu z hz, derivative_sub _ _ hs hu z hz,
    laplacian_sub _ _ hs hu z hz, gradient_sub _ _ hps hp z hz]
  have hpair : ((shift j u z - u z, (0 : ℝ)) : SpaceTime) =
      (shift j u z, 0) - (u z, 0) := by ext <;> simp
  rw [hpair, map_sub]
  simp only [ContinuousLinearMap.sub_apply, smul_sub]
  have he : timePartial (shift j u) z - timePartial u z +
      (derivative (shift j u) z (shift j u z, 0) - derivative u z (shift j u z, 0)) +
      (derivative u z (shift j u z, 0) - derivative u z (u z, 0)) -
      (ν • laplacian (shift j u) z - ν • laplacian u z) +
      (gradient (shift j p) z - gradient p z) =
      (timePartial (shift j u) z + derivative (shift j u) z (shift j u z, 0) -
        ν • laplacian (shift j u) z + gradient (shift j p) z - f z) -
      (timePartial u z + derivative u z (u z, 0) -
        ν • laplacian u z + gradient p z - f z) := by abel
  rw [he, e1, e2, sub_zero]

/-- Periodic starting data give zero initial defects without a rest assumption. -/
theorem defect_initial_zero (u : Velocity) (u0 : Space → Space)
    (h0 : ∀ x, u (x, 0) = u0 x)
    (hper : ∀ x (j : Fin 3), u0 (x + EuclideanSpace.single j 1) = u0 x)
    (j : Fin 3) (x : Space) : defect j u (x, 0) = 0 := by
  simp only [defect, shift, add_dir]
  rw [h0, h0, hper, sub_self]

/-- This packages the exact system relevant to periodic-data literal (B). -/
theorem periodic_data_defect_system (ν : ℝ) (f u : Velocity) (p : Pressure)
    (u0 : Space → Space) (hf : Periodic f) (hu : Smooth u) (hp : Smooth p)
    (hm : ∀ z ∈ domain, residual ν f u p z = 0)
    (hd : ∀ z ∈ domain, divergence u z = 0)
    (h0 : ∀ x, u (x, 0) = u0 x)
    (hper : ∀ x (j : Fin 3), u0 (x + EuclideanSpace.single j 1) = u0 x)
    (j : Fin 3) :
    (∀ z ∈ domain,
      timePartial (defect j u) z + derivative (defect j u) z (shift j u z, 0) +
        derivative u z (defect j u z, 0) - ν • laplacian (defect j u) z +
        gradient (pressureDefect j p) z = 0) ∧
    (∀ z ∈ domain, divergence (defect j u) z = 0) ∧
    (∀ x, defect j u (x, 0) = 0) := by
  refine ⟨fun z hz => defect_with_pressure ν f u p hf hu hp hm j z hz, ?_,
    defect_initial_zero u u0 h0 hper j⟩
  intro z hz
  unfold defect
  rw [divergence_sub _ _ (smooth_shift j u hu) hu z hz, divergence_shift,
    hd _ (mem_domain_add z j hz), hd z hz, sub_zero]

theorem periodic_pressure_defect_gradient_zero (p : Pressure) (hp : Smooth p)
    (hper : Periodic p) (j : Fin 3) (z : SpaceTime) (hz : z ∈ domain) :
    gradient (pressureDefect j p) z = 0 := by
  unfold pressureDefect
  rw [gradient_sub _ _ (smooth_shift j p hp) hp z hz, gradient_shift,
    gradient_periodic j p hper z hz, sub_self]

/-- The pressure-free system also holds for any periodic, possibly non-rest datum. -/
theorem periodic_pressure_data_system (ν : ℝ) (f u : Velocity) (p : Pressure)
    (u0 : Space → Space) (hf : Periodic f) (hu : Smooth u) (hp : Smooth p)
    (hpp : Periodic p)
    (hm : ∀ z ∈ domain, residual ν f u p z = 0)
    (hd : ∀ z ∈ domain, divergence u z = 0)
    (h0 : ∀ x, u (x, 0) = u0 x)
    (hper : ∀ x (j : Fin 3), u0 (x + EuclideanSpace.single j 1) = u0 x)
    (j : Fin 3) :
    (∀ z ∈ domain,
      timePartial (defect j u) z + derivative (defect j u) z (shift j u z, 0) +
        derivative u z (defect j u z, 0) - ν • laplacian (defect j u) z = 0) ∧
    (∀ z ∈ domain, divergence (defect j u) z = 0) ∧
    (∀ x, defect j u (x, 0) = 0) := by
  obtain ⟨hmom, hdiv, hinit⟩ :=
    periodic_data_defect_system ν f u p u0 hf hu hp hm hd h0 hper j
  refine ⟨?_, hdiv, hinit⟩
  intro z hz
  have he := hmom z hz
  rw [periodic_pressure_defect_gradient_zero p hp hpp j z hz, add_zero] at he
  exact he

/-- Independent value and normal-derivative test traces isolate both coefficients. -/
theorem face_coefficients (ν A B : ℝ) (hν : 0 < ν)
    (h : ∀ a b : ℝ, ν * A * b + B * a = 0) : A = 0 ∧ B = 0 := by
  have hA := h 0 1
  have hB := h 1 0
  simp only [mul_zero, mul_one, add_zero, zero_add] at hA hB
  exact ⟨(mul_eq_zero.mp hA).resolve_left (ne_of_gt hν), hB⟩

/-- With zero normal-divergence jump, matching fluxes force pressure matching. -/
theorem face_pressure_and_derivative (ν : ℝ) (hν : 0 < ν)
    (D : Fin 3 → ℝ) (P : ℝ) (j : Fin 3)
    (hflux : ∀ i, ν * D i = if i = j then P else 0)
    (hdiv : D j = 0) : P = 0 ∧ ∀ i, D i = 0 := by
  have hP := hflux j
  simp only [hdiv, mul_zero, if_true] at hP
  refine ⟨hP.symm, fun i => ?_⟩
  have hi := hflux i
  rw [hP.symm] at hi
  simp only [ite_self] at hi
  exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt hν)

end LiteralResearch

#print axioms LiteralResearch.defect_with_pressure
#print axioms LiteralResearch.defect_initial_zero
#print axioms LiteralResearch.periodic_data_defect_system
#print axioms LiteralResearch.periodic_pressure_defect_gradient_zero
#print axioms LiteralResearch.periodic_pressure_data_system
#print axioms LiteralResearch.face_coefficients
#print axioms LiteralResearch.face_pressure_and_derivative
#check LiteralResearch.periodic_data_defect_system
