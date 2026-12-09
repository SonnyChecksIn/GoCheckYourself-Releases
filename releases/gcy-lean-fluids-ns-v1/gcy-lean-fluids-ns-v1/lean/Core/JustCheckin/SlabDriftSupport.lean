                                              
                                                         
                                                                
                                                                      
import JustCheckin.SlabDefinitions

noncomputable section
open Set
open scoped ContDiff
namespace JustCheckin.A3.DriftSupport
open JustCheckin Statement

def shift (Y : ℝ → Space) (z : SpaceTime) : SpaceTime := (z.1 - Y z.2,z.2)

theorem domain_unique : UniqueDiffOn ℝ domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))

theorem time_maps : MapsTo (fun z : SpaceTime => z.2) domain times := fun _ hz => hz.2

theorem shift_maps (Y : ℝ → Space) : MapsTo (shift Y) domain domain :=
  fun _ hz => ⟨Set.mem_univ _, hz.2⟩

theorem smooth_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → E) (hB : ContDiffOn ℝ ∞ B times) : Smooth (fun z : SpaceTime => B z.2) :=
  hB.comp contDiff_snd.contDiffOn time_maps

theorem speed_smooth (Y : ℝ → Space) (hY : ContDiffOn ℝ ∞ Y times) :
    ContDiffOn ℝ ∞ (Statement.speed Y) times :=
  hY.derivWithin (uniqueDiffOn_Ici 0) (by simp)

theorem acceleration_smooth (Y : ℝ → Space) (hY : ContDiffOn ℝ ∞ Y times) :
    ContDiffOn ℝ ∞ (Statement.acceleration Y) times :=
  (speed_smooth Y hY).derivWithin (uniqueDiffOn_Ici 0) (by simp)

theorem shift_smooth (Y : ℝ → Space) (hY : ContDiffOn ℝ ∞ Y times) : Smooth (shift Y) :=
  (contDiff_fst.contDiffOn.sub (smooth_time Y hY)).prodMk contDiff_snd.contDiffOn

theorem pull_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (hF : Smooth F) (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) : Smooth (fun z => F (shift Y z)) :=
  hF.comp (shift_smooth Y hY) (shift_maps Y)

theorem time_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → E) (hB : ContDiffOn ℝ ∞ B times) (z : SpaceTime) (hz : z ∈ domain)
    (v : Space) (s : ℝ) :
    Statement.derivative (fun q : SpaceTime => B q.2) z (v,s) = s • derivWithin B times z.2 := by
  have hd := ((hB z.2 hz.2).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp z
    (hasFDerivAt_snd (p := z)).hasFDerivWithinAt time_maps
  have he := hd.fderivWithin (domain_unique z hz)
  simp only [Function.comp_def] at he
  unfold Statement.derivative
  rw [he]
  change (fderivWithin ℝ B times z.2) s = s • (fderivWithin ℝ B times z.2) 1
  conv_lhs => rw [show s = s • (1 : ℝ) by simp]
  rw [map_smul]

theorem pull_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (hF : Smooth F) (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (z : SpaceTime) (hz : z ∈ domain)
    (v : Space) (s : ℝ) :
    Statement.derivative (fun q => F (shift Y q)) z (v,s) =
      Statement.derivative F (shift Y z) (v - s • Statement.speed Y z.2,s) := by
  have hYd := ((hY z.2 hz.2).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp z
    (hasFDerivAt_snd (p := z)).hasFDerivWithinAt time_maps
  have hs := ((hasFDerivAt_fst (p := z)).hasFDerivWithinAt.sub hYd).prodMk
    (hasFDerivAt_snd (p := z)).hasFDerivWithinAt
  change HasFDerivWithinAt (shift Y) _ domain z at hs
  have hd := ((hF (shift Y z) (shift_maps Y hz)).differentiableWithinAt
    (by norm_num)).hasFDerivWithinAt.comp z hs (shift_maps Y)
  have he := hd.fderivWithin (domain_unique z hz)
  simp only [Function.comp_def] at he
  unfold Statement.derivative
  rw [he]
  change (fderivWithin ℝ F domain (shift Y z)) (v - (fderivWithin ℝ Y times z.2) s,s) = _
  have hscalar : (fderivWithin ℝ Y times z.2) s = s • Statement.speed Y z.2 := by
    change (fderivWithin ℝ Y times z.2) s = s • (fderivWithin ℝ Y times z.2) 1
    conv_lhs => rw [show s = s • (1 : ℝ) by simp]
    rw [map_smul]
  rw [hscalar]

theorem partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (hF : Smooth F) (j : Fin 3) : Smooth (Statement.partial j F) := by
  exact (hF.fderivWithin domain_unique (by simp)).clm_apply contDiffOn_const


theorem derivative_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : SpaceTime → E) (hF : Smooth F) (hG : Smooth G)
    (z : SpaceTime) (hz : z ∈ domain) (d : SpaceTime) :
    Statement.derivative (fun q => F q + G q) z d =
      Statement.derivative F z d + Statement.derivative G z d := by
  unfold Statement.derivative
  rw [fderivWithin_fun_add (domain_unique z hz)
    ((hF z hz).differentiableWithinAt (by norm_num))
    ((hG z hz).differentiableWithinAt (by norm_num))]
  rfl

theorem pull_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (hF : Smooth F) (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (z : SpaceTime) (hz : z ∈ domain) (j : Fin 3) :
    Statement.partial j (fun q => F (shift Y q)) z = Statement.partial j F (shift Y z) := by
  simpa [Statement.partial, spatialDirection] using
    pull_derivative F hF Y hY z hz (EuclideanSpace.single j 1) 0

theorem velocity_smooth (w : Velocity) (hw : Smooth w) (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) : Smooth (pullVelocity w Y) :=
  (pull_smooth w hw Y hY).add (smooth_time _ (speed_smooth Y hY))

theorem velocity_derivative (w : Velocity) (hw : Smooth w) (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (z : SpaceTime) (hz : z ∈ domain) (v : Space) (s : ℝ) :
    Statement.derivative (pullVelocity w Y) z (v,s) =
      Statement.derivative w (shift Y z) (v - s • Statement.speed Y z.2,s) +
        s • Statement.acceleration Y z.2 := by
  change Statement.derivative (fun q => w (shift Y q) + Statement.speed Y q.2) z (v,s) = _
  rw [derivative_add _ _ (pull_smooth w hw Y hY) (smooth_time _ (speed_smooth Y hY)) z hz]
  rw [pull_derivative w hw Y hY z hz, time_derivative _ (speed_smooth Y hY) z hz]
  rfl

theorem velocity_partial (w : Velocity) (hw : Smooth w) (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (z : SpaceTime) (hz : z ∈ domain) (j : Fin 3) :
    Statement.partial j (pullVelocity w Y) z = Statement.partial j w (shift Y z) := by
  simpa [Statement.partial, spatialDirection] using
    velocity_derivative w hw Y hY z hz (EuclideanSpace.single j 1) 0

theorem velocity_laplacian (w : Velocity) (hw : Smooth w) (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (z : SpaceTime) (hz : z ∈ domain) :
    Statement.laplacian (pullVelocity w Y) z = Statement.laplacian w (shift Y z) := by
  unfold Statement.laplacian
  apply Finset.sum_congr rfl
  intro j _
  have he : EqOn (Statement.partial j (pullVelocity w Y))
      (fun q => Statement.partial j w (shift Y q)) domain :=
    fun q hq => velocity_partial w hw Y hY q hq j
  have hd := fderivWithin_congr' (𝕜 := ℝ) he hz
  change (fderivWithin ℝ (Statement.partial j (pullVelocity w Y)) domain z)
      (spatialDirection j) = _
  rw [hd]
  exact pull_partial (Statement.partial j w) (partial_smooth w hw j) Y hY z hz j

theorem velocity_divergence (w : Velocity) (hw : Smooth w) (Y : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (z : SpaceTime) (hz : z ∈ domain) :
    Statement.divergence (pullVelocity w Y) z = Statement.divergence w (shift Y z) := by
  unfold Statement.divergence
  apply Finset.sum_congr rfl
  intro j _
  rw [velocity_partial w hw Y hY z hz j]

theorem pressure_smooth (π : Pressure) (hp : Smooth π) (Y a : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (ha : ContDiffOn ℝ ∞ a times) :
    Smooth (pullPressure π Y a) :=
  (pull_smooth π hp Y hY).add ((smooth_time a ha).inner ℝ contDiff_fst.contDiffOn)

theorem pressure_gradient (π : Pressure) (hp : Smooth π) (Y a : ℝ → Space)
    (hY : ContDiffOn ℝ ∞ Y times) (ha : ContDiffOn ℝ ∞ a times)
    (haff : ∀ q ∈ domain, Statement.gradient (affinePressure a) q = a q.2)
    (z : SpaceTime) (hz : z ∈ domain) :
    Statement.gradient (pullPressure π Y a) z = Statement.gradient π (shift Y z) + a z.2 := by
  have hs : Smooth (affinePressure a) := (smooth_time a ha).inner ℝ contDiff_fst.contDiffOn
  have hh : Statement.gradient (pullPressure π Y a) z =
      Statement.gradient π (shift Y z) + Statement.gradient (affinePressure a) z := by
    apply coordinates.injective
    ext j
    change Statement.partial j (pullPressure π Y a) z =
      Statement.partial j π (shift Y z) + Statement.partial j (affinePressure a) z
    change Statement.derivative (fun q => π (shift Y q) + affinePressure a q) z (spatialDirection j) = _
    rw [derivative_add _ _ (pull_smooth π hp Y hY) hs z hz]
    rw [show Statement.derivative (fun q => π (shift Y q)) z (spatialDirection j) =
        Statement.partial j π (shift Y z) from pull_partial π hp Y hY z hz j]
    rfl
  rw [hh, haff z hz]


end JustCheckin.A3.DriftSupport
