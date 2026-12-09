                                         
import JustExploring.Definitions

open Set
open scoped ContDiff BigOperators

namespace ClayWording

theorem unique_domain : UniqueDiffOn ℝ domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem shift_mem (Y : ℝ → Vec) {z : SpaceTime} (hz : z ∈ domain) :
    shift Y z ∈ domain := ⟨mem_univ _, hz.2⟩

theorem smooth_speed {Y : ℝ → Vec} (hY : SmoothPath Y) : SmoothPath (speed Y) :=
  hY.derivWithin (uniqueDiffOn_Ici 0) (by simp)

theorem smooth_acceleration {Y : ℝ → Vec} (hY : SmoothPath Y) :
    SmoothPath (acceleration Y) := smooth_speed (smooth_speed hY)

theorem smooth_time {Y : ℝ → Vec} (hY : SmoothPath Y) : Smooth (fun z => Y z.2) :=
  hY.comp contDiffOn_snd (fun _ hz => hz.2)

theorem smooth_shift {Y : ℝ → Vec} (hY : SmoothPath Y) : Smooth (shift Y) :=
  (contDiffOn_fst.sub (smooth_time hY)).prodMk contDiffOn_snd

theorem smooth_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {Y : ℝ → Vec} (hY : SmoothPath Y) :
    Smooth (fun z => F (shift Y z)) :=
  hF.comp (smooth_shift hY) (fun _ hz => shift_mem Y hz)

theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) (j : Fin 3) : Smooth (spacePartial F j) :=
  (hF.fderivWithin unique_domain (by simp)).clm_apply contDiffOn_const

@[simp] theorem spacePartial_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E) (j : Fin 3) : spacePartial (fun _ => b) j = fun _ => 0 := by
  funext z
  simp [spacePartial, D]

@[simp] theorem gradient_const (b : ℝ) : gradient (fun _ => b) = fun _ => 0 := by
  funext z j
  simp [gradient]

@[simp] theorem laplacian_const (b : Vec) : laplacian (fun _ => b) = fun _ => 0 := by
  funext z
  simp [laplacian]

@[simp] theorem divergence_const (b : Vec) (z : SpaceTime) :
    divergence (fun _ => b) z = 0 := by simp [divergence]

@[simp] theorem zero_residual (ν : ℝ) (f : Velocity) (z : SpaceTime) :
    residual ν (fun _ => 0) (fun _ => 0) f z = -f z := by
  simp [residual, D]

theorem D_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} (hF : Smooth F) (hG : Smooth G)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (fun q => F q + G q) z v = D F z v + D G z v := by
  exact congrArg (fun L => L v) (fderivWithin_add (unique_domain z hz)
    (hF.differentiableOn (by simp) z hz) (hG.differentiableOn (by simp) z hz))

theorem D_time {Y : ℝ → Vec} (hY : SmoothPath Y)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (fun q => Y q.2) z v = v.2 • speed Y z.2 := by
  have h := (hY.differentiableOn (by simp) z.2 hz.2).hasFDerivWithinAt.comp z
    (hasFDerivWithinAt_snd (s := domain)) (fun _ (hq : _ ∈ domain) => hq.2)
  have he := congrArg (fun L => L v) (h.fderivWithin (unique_domain z hz))
  calc
    D (fun q => Y q.2) z v = fderivWithin ℝ Y times z.2 v.2 := he
    _ = _ := by simpa [speed, derivWithin] using
      (map_smul (fderivWithin ℝ Y times z.2) v.2 (1 : ℝ))

theorem D_shift {Y : ℝ → Vec} (hY : SmoothPath Y)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (shift Y) z v = (v.1 - v.2 • speed Y z.2, v.2) := by
  have htime := (hY.differentiableOn (by simp) z.2 hz.2).hasFDerivWithinAt.comp z
    (hasFDerivWithinAt_snd (s := domain)) (fun _ (hq : _ ∈ domain) => hq.2)
  have h := (hasFDerivWithinAt_fst.sub htime).prodMk hasFDerivWithinAt_snd
  have he := congrArg (fun L => L v) (h.fderivWithin (unique_domain z hz))
  calc
    D (shift Y) z v = (v.1 - fderivWithin ℝ Y times z.2 v.2, v.2) := he
    _ = _ := by
      congr 1
      simpa [speed, derivWithin] using
        (map_smul (fderivWithin ℝ Y times z.2) v.2 (1 : ℝ))

theorem D_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {Y : ℝ → Vec} (hY : SmoothPath Y)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (fun q => F (shift Y q)) z v =
      D F (shift Y z) (v.1 - v.2 • speed Y z.2, v.2) := by
  have he := congrArg (fun L => L v) (fderivWithin_comp z
    (hF.differentiableOn (by simp) _ (shift_mem Y hz))
    ((smooth_shift hY).differentiableOn (by simp) z hz)
    (fun _ hq => shift_mem Y hq) (unique_domain z hz))
  change D (fun q => F (shift Y q)) z v = D F (shift Y z) (D (shift Y) z v) at he
  rw [D_shift hY hz] at he
  exact he

theorem partial_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {Y : ℝ → Vec} (hY : SmoothPath Y)
    {z : SpaceTime} (hz : z ∈ domain) (j : Fin 3) :
    spacePartial (fun q => F (shift Y q)) j z = spacePartial F j (shift Y z) := by
  simpa [spacePartial, spatial] using D_pull hF hY hz (spatial (unit j))

theorem partial_slideVelocity {w : Velocity} (hw : Smooth w)
    {Y : ℝ → Vec} (hY : SmoothPath Y) {z : SpaceTime} (hz : z ∈ domain) (j : Fin 3) :
    spacePartial (slideVelocity Y w) j z = spacePartial w j (shift Y z) := by
  change D (fun q => w (shift Y q) + speed Y q.2) z (spatial (unit j)) = _
  rw [D_add (smooth_pull hw hY) (smooth_time (smooth_speed hY)) hz]
  rw [D_pull hw hY hz, D_time (smooth_speed hY) hz]
  simp [spatial, spacePartial]

theorem smooth_dot {a b : Velocity} (ha : Smooth a) (hb : Smooth b) :
    Smooth (fun z => dot (a z) (b z)) := by
  exact ContDiffOn.sum (fun j _ =>
    (contDiffOn_pi.mp ha j).mul (contDiffOn_pi.mp hb j))

theorem D_fst {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D Prod.fst z v = v.1 := by
  exact congrArg (fun L => L v)
    (hasFDerivWithinAt_fst.fderivWithin (unique_domain z hz))

theorem D_dot {a b : Velocity} (ha : Smooth a) (hb : Smooth b)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (fun q => dot (a q) (b q)) z v =
      ∑ j, ((D a z v) j * b z j + a z j * (D b z v) j) := by
  have hA := ha.differentiableOn (by simp) z hz
  have hB := hb.differentiableOn (by simp) z hz
  have hAi := fun j => (contDiffOn_pi.mp ha j).differentiableOn (by simp) z hz
  have hBi := fun j => (contDiffOn_pi.mp hb j).differentiableOn (by simp) z hz
  unfold dot D
  rw [fderivWithin_fun_sum (A := fun j q => a q j * b q j) (u := Finset.univ)
    (unique_domain z hz) (fun j _ => (hAi j).mul (hBi j))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderivWithin_fun_mul (unique_domain z hz) (hAi j) (hBi j)]
  rw [fderivWithin_apply hA (unique_domain z hz) j,
    fderivWithin_apply hB (unique_domain z hz) j]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

theorem smooth_tilt {b : ℝ → Vec} (hb : SmoothPath b) :
    Smooth (fun z => dot (b z.2) z.1) := smooth_dot (smooth_time hb) contDiffOn_fst

theorem gradient_tilt {b : ℝ → Vec} (hb : SmoothPath b)
    {z : SpaceTime} (hz : z ∈ domain) :
    gradient (fun q => dot (b q.2) q.1) z = b z.2 := by
  funext j
  change D (fun q => dot (b q.2) q.1) z (spatial (unit j)) = b z.2 j
  rw [D_dot (smooth_time hb) contDiffOn_fst hz,
    D_time hb hz, D_fst hz]
  simp [spatial, unit, Pi.single_apply]

end ClayWording
