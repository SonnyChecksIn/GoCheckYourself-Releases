import NSContinuation.ForceDecay

/- GCY. Exact e^(-t) trigonometric force profiles. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement

def expo : Pressure := fun z => Real.exp (-z.2)
def combo (i : Fin 3) (a b : ℝ) : Pressure := a • sine i + b • cosine i
def forceProfile (i j : Fin 3) (a b : ℝ) : Velocity :=
  fun z => (expo z * combo i a b z) • EuclideanSpace.single j 1

theorem smooth_expo : Smooth expo := (contDiff_snd.neg.exp).contDiffOn
theorem smooth_combo (i : Fin 3) (a b : ℝ) : Smooth (combo i a b) :=
  ((smooth_sine i).const_smul a).add ((smooth_cosine i).const_smul b)
theorem smooth_forceProfile (i j : Fin 3) (a b : ℝ) : Smooth (forceProfile i j a b) :=
  (smooth_expo.mul (smooth_combo i a b)).smul contDiffOn_const

theorem D_scale {g : Pressure} (hg : Smooth g) (c : ℝ) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) : D v (c • g) z = c * D v g z := by
  have hd := ((hg.differentiableOn (by simp) z hz).hasFDerivWithinAt.const_smul c).fderivWithin
    (unique_domain z hz)
  simpa only [D,derivative,ContinuousLinearMap.smul_apply,smul_eq_mul] using
    congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v) hd

theorem D_expo {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v expo z = -expo z * v.2 := by
  have hd := ((ContinuousLinearMap.snd ℝ Space ℝ).hasFDerivAt (x := z)).neg.exp
  have he := congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v)
    (hd.hasFDerivWithinAt.fderivWithin (unique_domain z hz))
  change (fderivWithin ℝ (fun q : SpaceTime => Real.exp (-q.2)) domain z) v = _
  simpa [expo] using he

theorem D_combo (i : Fin 3) (a b : ℝ) {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (combo i a b) z =
      a*(kappa*cosine i z*coordL i v) + b*(-kappa*sine i z*coordL i v) := by
  change D v (a • sine i + b • cosine i) z = _
  rw [D_add (F := a • sine i) (G := b • cosine i)
    ((smooth_sine i).const_smul a) ((smooth_cosine i).const_smul b) hz,
    D_scale (smooth_sine i) a hz,D_scale (smooth_cosine i) b hz,D_sine i hz,D_cosine i hz]

theorem D_forceProfile (i j : Fin 3) (a b : ℝ) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) : D v (forceProfile i j a b) z =
      forceProfile i j (-v.2*a-kappa*coordL i v*b) (-v.2*b+kappa*coordL i v*a) z := by
  change D v (fun q => (expo q * combo i a b q) • EuclideanSpace.single j (1 : ℝ)) z = _
  rw [D_basis (smooth_expo.mul (smooth_combo i a b)) j hz,
    D_mul smooth_expo (smooth_combo i a b) hz,D_expo hz,D_combo i a b hz]
  ext k
  simp only [forceProfile,combo,Pi.add_apply,Pi.smul_apply,smul_eq_mul,PiLp.smul_apply]
  ring

def InForceProfiles (i j : Fin 3) (F : Velocity) : Prop :=
  ∃ a b : ℝ, EqOn F (forceProfile i j a b) domain

theorem profiles_D (i j : Fin 3) (v : SpaceTime) {F : Velocity}
    (hF : InForceProfiles i j F) : InForceProfiles i j (D v F) := by
  obtain ⟨a,b,he⟩ := hF
  refine ⟨-v.2*a-kappa*coordL i v*b,-v.2*b+kappa*coordL i v*a,?_⟩
  intro z hz
  exact (D_congr he hz v).trans (D_forceProfile i j a b hz v)

theorem profiles_iterate (i j : Fin 3) (T : Velocity → Velocity)
    (hT : ∀ F, InForceProfiles i j F → InForceProfiles i j (T F))
    (n : ℕ) {F : Velocity} (hF : InForceProfiles i j F) : InForceProfiles i j (T^[n] F) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hT _ ih

theorem mixed_forceProfile (i j : Fin 3) (a b : ℝ) (α : Fin 3 → ℕ) (m : ℕ) :
    InForceProfiles i j (mixedPartial α m (forceProfile i j a b)) := by
  have ht := profiles_iterate i j timePartial (fun _ h => profiles_D i j timeDirection h) m
    (show InForceProfiles i j (forceProfile i j a b) from ⟨a,b,fun _ _ => rfl⟩)
  have h2 := profiles_iterate i j («partial» 2) (fun _ h => profiles_D i j (spatialDirection 2) h) (α 2) ht
  have h1 := profiles_iterate i j («partial» 1) (fun _ h => profiles_D i j (spatialDirection 1) h) (α 1) h2
  exact profiles_iterate i j («partial» 0) (fun _ h => profiles_D i j (spatialDirection 0) h) (α 0) h1

theorem forceProfile_norm_le (i j : Fin 3) (a b : ℝ) (z : SpaceTime) :
    ‖forceProfile i j a b z‖ ≤ (|a|+|b|)*Real.exp (-z.2) := by
  have hc : |combo i a b z| ≤ |a|+|b| := by
    change |a*sine i z+b*cosine i z| ≤ _
    calc
      _ ≤ |a*sine i z|+|b*cosine i z| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        exact add_le_add
          (by simpa only [mul_one,sine] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg a))
          (by simpa only [mul_one,cosine] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg b))
  have he : 0 ≤ expo z := (Real.exp_pos _).le
  simpa [forceProfile,norm_smul,Real.norm_eq_abs,abs_mul,expo,
    abs_of_pos (Real.exp_pos _),mul_comm] using mul_le_mul_of_nonneg_left hc he

theorem forceProfile_periodic (i j : Fin 3) (a b : ℝ) : Periodic (forceProfile i j a b) := by
  intro z hz k
  by_cases hik : i = k
  · subst k
    have hc : coordL i (z.1 + EuclideanSpace.single i 1,z.2) = coordL i z + 1 := by
      simp [coordL]
    have ha : kappa*(coordL i z+1) = kappa*coordL i z+2*Real.pi := by unfold kappa; ring
    simp [forceProfile,expo,combo,sine,cosine,hc,ha,Real.sin_add_two_pi,Real.cos_add_two_pi]
  · have hc : coordL i (z.1 + EuclideanSpace.single k 1,z.2) = coordL i z := by
      simp [coordL,Pi.single_apply,hik]
    simp [forceProfile,expo,combo,sine,cosine,hc]

theorem forceProfile_admissible (i j : Fin 3) (a b : ℝ) : ForceAdmissible (forceProfile i j a b) := by
  refine ⟨smooth_forceProfile i j a b,forceProfile_periodic i j a b,?_⟩
  intro α m N hN
  obtain ⟨a',b',he⟩ := mixed_forceProfile i j a b α m
  obtain ⟨C,hC,hbound⟩ := exponential_polynomial_decay N
  refine ⟨(|a'|+|b'|+1)*C,mul_pos (by positivity) hC,?_⟩
  intro z hz
  rw [he hz,abs_of_nonneg (show 0 ≤ z.2 from hz.2)]
  calc
    _ ≤ (|a'|+|b'|)*Real.exp (-z.2) := forceProfile_norm_le i j a' b' z
    _ ≤ (|a'|+|b'|+1)*(C*(1+z.2)^(-N)) := by
      exact mul_le_mul (by linarith) (hbound z.2 hz.2) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end NSContinuation
