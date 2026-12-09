import PressurePDE

                                                                        
noncomputable section
open Set
open scoped ContDiff
namespace JustExploringFlow
open JustExploringPressure JustExploringTime

def speed (Y : ℝ → Space) : ℝ → Space := derivWithin Y times
def acceleration (Y : ℝ → Space) : ℝ → Space := derivWithin (speed Y) times
def shift (Y : ℝ → Space) (z : SpaceTime) : SpaceTime := (z.1 + Y z.2,z.2)
def tilt (a : ℝ → Space) (z : SpaceTime) : ℝ := ∑ j, a z.2 j * z.1 j
def remainder (p : Pressure) (z : SpaceTime) : ℝ := p z - tilt (slope p) z
def normalizedVelocity (Y : ℝ → Space) (u : Velocity) (z : SpaceTime) : Space :=
  u (shift Y z) - speed Y z.2
def normalizedPressure (Y : ℝ → Space) (p : Pressure) (z : SpaceTime) : ℝ :=
  remainder p (shift Y z)
def divergence (u : Velocity) (z : SpaceTime) : ℝ := ∑ j, spacePartial u j z j

theorem shift_mem (Y : ℝ → Space) {z : SpaceTime} (hz : z ∈ domain) :
    shift Y z ∈ domain := ⟨mem_univ _,hz.2⟩

theorem smooth_speed {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times) :
    ContDiffOn ℝ ∞ (speed Y) times := hY.derivWithin (uniqueDiffOn_Ici 0) (by simp)

theorem smooth_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → E} (hY : ContDiffOn ℝ ∞ Y times) : Smooth (fun z => Y z.2) :=
  hY.comp contDiffOn_snd (fun z hz => hz.2)

theorem smooth_shift {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times) : Smooth (shift Y) :=
  (contDiffOn_fst.add (smooth_time hY)).prodMk contDiffOn_snd

theorem smooth_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times) :
    Smooth (fun z => f (shift Y z)) := hf.comp (smooth_shift hY) (fun z hz => shift_mem Y hz)

theorem smooth_tilt {a : ℝ → Space} (ha : ContDiffOn ℝ ∞ a times) : Smooth (tilt a) := by
  apply ContDiffOn.sum
  intro j _
  exact (contDiffOn_pi.mp (smooth_time ha) j).mul (contDiffOn_pi.mp contDiffOn_fst j)

theorem smooth_remainder {p : Pressure} (hp : Smooth p) : Smooth (remainder p) :=
  hp.sub (smooth_tilt (smooth_slope hp))

theorem D_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : SpaceTime → E} (hf : Smooth f) (hg : Smooth g)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (fun q => f q - g q) z v = D f z v - D g z v := by
  exact congrArg (fun L => L v) (fderivWithin_sub (unique_domain z hz)
    (hf.differentiableOn (by simp) z hz) (hg.differentiableOn (by simp) z hz))

theorem D_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → E} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (fun q => Y q.2) z v = v.2 • derivWithin Y times z.2 := by
  have h := (hY.differentiableOn (by simp) z.2 hz.2).hasFDerivWithinAt.comp z
    (hasFDerivWithinAt_snd (s := domain)) (fun q (hq : q ∈ domain) => hq.2)
  have he := congrArg (fun L => L v) (h.fderivWithin (unique_domain z hz))
  calc
    D (fun q => Y q.2) z v = fderivWithin ℝ Y times z.2 v.2 := he
    _ = _ := by simpa [derivWithin] using
      (map_smul (fderivWithin ℝ Y times z.2) v.2 (1 : ℝ))

theorem D_shift {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (shift Y) z v = (v.1 + v.2 • speed Y z.2,v.2) := by
  have htime := (hY.differentiableOn (by simp) z.2 hz.2).hasFDerivWithinAt.comp z
    (hasFDerivWithinAt_snd (s := domain)) (fun q (hq : q ∈ domain) => hq.2)
  have h := (hasFDerivWithinAt_fst.add htime).prodMk hasFDerivWithinAt_snd
  have he := congrArg (fun L => L v) (h.fderivWithin (unique_domain z hz))
  calc
    D (shift Y) z v = (v.1 + fderivWithin ℝ Y times z.2 v.2,v.2) := he
    _ = _ := by
      congr 1
      simpa [speed,derivWithin] using map_smul (fderivWithin ℝ Y times z.2) v.2 (1 : ℝ)

theorem D_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (fun q => f (shift Y q)) z v = D f (shift Y z) (v.1 + v.2 • speed Y z.2,v.2) := by
  have he := congrArg (fun L => L v) (fderivWithin_comp z
    (hf.differentiableOn (by simp) _ (shift_mem Y hz))
    ((smooth_shift hY).differentiableOn (by simp) z hz)
    (fun q hq => shift_mem Y hq) (unique_domain z hz))
  change D (fun q => f (shift Y q)) z v = D f (shift Y z) (D (shift Y) z v) at he
  rw [D_shift hY hz] at he
  exact he

theorem partial_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) (j : Fin 3) :
    spacePartial (fun q => f (shift Y q)) j z = spacePartial f j (shift Y z) := by
  simpa [spacePartial] using D_pull hf hY hz (basis j,0)

theorem D_normalizedVelocity {u : Velocity} (hu : Smooth u)
    {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D (normalizedVelocity Y u) z v =
      D u (shift Y z) (v.1 + v.2 • speed Y z.2,v.2) - v.2 • acceleration Y z.2 := by
  rw [show normalizedVelocity Y u = (fun q => u (shift Y q) - speed Y q.2) by rfl,
    D_sub (smooth_pull hu hY) (smooth_time (smooth_speed hY)) hz,
    D_pull hu hY hz, D_time (smooth_speed hY) hz]
  rfl

theorem partial_normalizedVelocity {u : Velocity} (hu : Smooth u)
    {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) (j : Fin 3) :
    spacePartial (normalizedVelocity Y u) j z = spacePartial u j (shift Y z) := by
  simpa [spacePartial] using D_normalizedVelocity hu hY hz (basis j,0)

theorem laplacian_normalizedVelocity {u : Velocity} (hu : Smooth u)
    {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) :
    laplacian (normalizedVelocity Y u) z = laplacian u (shift Y z) := by
  apply Finset.sum_congr rfl
  intro j _
  have he : EqOn (spacePartial (normalizedVelocity Y u) j)
      (fun q => spacePartial u j (shift Y q)) domain :=
    fun q hq => partial_normalizedVelocity hu hY hq j
  change fderivWithin ℝ (spacePartial (normalizedVelocity Y u) j) domain z (basis j,0) = _
  rw [fderivWithin_congr' he hz]
  exact partial_pull (smooth_partial hu j) hY hz j

theorem material_normalizedVelocity {u : Velocity} (hu : Smooth u)
    {Y : ℝ → Space} (hY : ContDiffOn ℝ ∞ Y times)
    {z : SpaceTime} (hz : z ∈ domain) :
    D (normalizedVelocity Y u) z (0,1) +
      D (normalizedVelocity Y u) z (normalizedVelocity Y u z,0) =
      D u (shift Y z) (0,1) + D u (shift Y z) (u (shift Y z),0) - acceleration Y z.2 := by
  rw [D_normalizedVelocity hu hY hz, D_normalizedVelocity hu hY hz]
  simp only [one_smul,zero_smul,add_zero,zero_add,sub_zero]
  have hv : (speed Y z.2,(1 : ℝ)) + (normalizedVelocity Y u z,0) =
      (0,(1 : ℝ)) + (u (shift Y z),0) := by
    simp [normalizedVelocity,Prod.mk_add_mk]
  calc
    D u (shift Y z) (speed Y z.2,1) - acceleration Y z.2 +
        D u (shift Y z) (normalizedVelocity Y u z,0) =
        D u (shift Y z) ((speed Y z.2,1) + (normalizedVelocity Y u z,0)) -
          acceleration Y z.2 := by rw [map_add]; abel
    _ = _ := by rw [hv,map_add]

end JustExploringFlow

#print axioms JustExploringFlow.shift_mem
#print axioms JustExploringFlow.smooth_speed
#print axioms JustExploringFlow.smooth_time
#print axioms JustExploringFlow.smooth_shift
#print axioms JustExploringFlow.smooth_pull
#print axioms JustExploringFlow.smooth_tilt
#print axioms JustExploringFlow.smooth_remainder
#print axioms JustExploringFlow.D_sub
#print axioms JustExploringFlow.D_time
#print axioms JustExploringFlow.D_shift
#print axioms JustExploringFlow.D_pull
#print axioms JustExploringFlow.partial_pull
#print axioms JustExploringFlow.D_normalizedVelocity
#print axioms JustExploringFlow.partial_normalizedVelocity
#print axioms JustExploringFlow.laplacian_normalizedVelocity
#print axioms JustExploringFlow.material_normalizedVelocity
