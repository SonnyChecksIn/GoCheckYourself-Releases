                                         
import JustExploring.Calculus

open Set
open scoped ContDiff BigOperators

namespace ClayWording

theorem joint_time_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) (x : Vec) {t : ℝ} (ht : t ∈ times) :
    D F (x, t) temporal = derivWithin (fun s => F (x, s)) times t := by
  have hz : (x, t) ∈ domain := ⟨mem_univ _, ht⟩
  have hf := (hF.differentiableOn (by simp) (x, t) hz).hasFDerivWithinAt
  have hemb : HasDerivWithinAt (fun s : ℝ => (x, s)) ((0 : Vec), (1 : ℝ)) times t :=
    (hasDerivWithinAt_const t times x).prodMk (hasDerivWithinAt_id t times)
  have hd := hf.comp_hasDerivWithinAt t hemb (fun _ hs => ⟨mem_univ _, hs⟩)
  exact (hd.derivWithin ((uniqueDiffOn_Ici 0) t ht)).symm

theorem joint_space_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) (x a : Vec) {t : ℝ} (ht : t ∈ times) :
    D F (x, t) (spatial a) = fderiv ℝ (fun y => F (y, t)) x a := by
  have hz : (x, t) ∈ domain := ⟨mem_univ _, ht⟩
  have hf := (hF.differentiableOn (by simp) (x, t) hz).hasFDerivWithinAt
  have hemb : HasFDerivWithinAt (fun y : Vec => (y, t))
      ((ContinuousLinearMap.id ℝ Vec).prod 0) univ x :=
    (hasFDerivWithinAt_id (𝕜 := ℝ) x (univ : Set Vec)).prodMk
      (hasFDerivWithinAt_const (𝕜 := ℝ) t x (univ : Set Vec))
  have hd := hf.comp x hemb (show MapsTo (fun y : Vec => (y, t)) univ domain from
    fun y _ => ⟨mem_univ _, ht⟩)
  have he := congrArg (fun L => L a) (hd.fderivWithin uniqueDiffWithinAt_univ)
  simpa [Function.comp_def, fderivWithin_univ, D, spatial] using he.symm

theorem joint_second_space_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) (x : Vec) (i j : Fin 3) {t : ℝ} (ht : t ∈ times) :
    spacePartial (spacePartial F i) j (x, t) =
      fderiv ℝ (fun y => fderiv ℝ (fun q => F (q, t)) y (unit i)) x (unit j) := by
  have h1 := joint_space_derivative (smooth_partial hF i) x (unit j) ht
  have he : (fun y => spacePartial F i (y, t)) =
      (fun y => fderiv ℝ (fun q => F (q, t)) y (unit i)) := by
    funext y
    exact joint_space_derivative hF y (unit i) ht
  change spacePartial (spacePartial F i) j (x, t) = _ at h1
  rw [he] at h1
  exact h1

theorem residual_coordinate_formula {u f : Velocity} {p : Pressure}
    (hu : Smooth u) (hp : Smooth p) (ν : ℝ) (x : Vec) {t : ℝ} (ht : t ∈ times) :
    residual ν u p f (x, t) =
      derivWithin (fun s => u (x, s)) times t +
      fderiv ℝ (fun y => u (y, t)) x (u (x, t)) -
      ν • (∑ j, fderiv ℝ (fun y => fderiv ℝ (fun q => u (q, t)) y (unit j)) x (unit j)) +
      (fun j => fderiv ℝ (fun y => p (y, t)) x (unit j)) - f (x, t) := by
  have hlap : laplacian u (x, t) =
      ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun q => u (q, t)) y (unit j)) x (unit j) := by
    unfold laplacian
    apply Finset.sum_congr rfl
    intro j _
    exact joint_second_space_derivative hu x j j ht
  have hg : gradient p (x, t) = fun j => fderiv ℝ (fun y => p (y, t)) x (unit j) := by
    funext j
    exact joint_space_derivative hp x (unit j) ht
  unfold residual
  rw [joint_time_derivative hu x ht, joint_space_derivative hu x (u (x, t)) ht, hlap, hg]

end ClayWording
