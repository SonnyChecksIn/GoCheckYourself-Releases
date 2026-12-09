import JustCheckin.Statement

/- The literal-erratum competitor class, written against the book's own
   definitions (JustCheckin/Statement.lean). Credit: OpenAI (NavierStokesAndEuler package,
   the Statement definitions and OpenAI's forced periodic force), Fefferman (problem statement and erratum). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Pointwise
namespace NSClose
open JustCheckin JustCheckin.Statement

/-- The literal reading: every clause of `PrintedSolution` except velocity periodicity,
plus periodic pressure. -/
structure LiteralSolution (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop where
  velocity_smooth : Smooth u
  pressure_smooth : Smooth p
  momentum : ∀ z ∈ domain, residual ν f u p z = 0
  incompressible : ∀ z ∈ domain, divergence u z = 0
  initial_rest : ∀ x : Space, u (x, 0) = 0
  pressure_periodic : Periodic p

theorem literal_of_periodic (ν : ℝ) (f u : Velocity) (p : Pressure)
    (h : PrintedSolution ν f u p ∧ Periodic p) : LiteralSolution ν f u p :=
  ⟨h.1.velocity_smooth, h.1.pressure_smooth, h.1.momentum, h.1.incompressible,
    h.1.initial_rest, h.2⟩

theorem periodic_of_literal (ν : ℝ) (f u : Velocity) (p : Pressure)
    (h : LiteralSolution ν f u p) (hu : Periodic u) : PrintedSolution ν f u p ∧ Periodic p :=
  ⟨⟨h.velocity_smooth, h.pressure_smooth, h.momentum, h.incompressible, h.initial_rest, hu⟩,
    h.pressure_periodic⟩

/-! ## Translation by one period -/

/-- The field read one period further along coordinate `j`. -/
def shift {E : Type*} (j : Fin 3) (F : SpaceTime → E) : SpaceTime → E :=
  fun z => F (z + spatialDirection j)

/-- The period defect `δ_j u = u(· + e_j) - u`. -/
def defect (j : Fin 3) (u : Velocity) : Velocity := fun z => shift j u z - u z

theorem add_dir (z : SpaceTime) (j : Fin 3) :
    z + spatialDirection j = (z.1 + EuclideanSpace.single j 1, z.2) := by
  ext <;> simp [spatialDirection]

theorem mem_domain_add (z : SpaceTime) (j : Fin 3) (hz : z ∈ domain) :
    z + spatialDirection j ∈ domain := by
  rw [add_dir]; exact ⟨mem_univ _, hz.2⟩

theorem vadd_domain (j : Fin 3) : spatialDirection j +ᵥ domain = domain := by
  ext z
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  simp [domain, spatialDirection]

theorem uniqueDiffOn_domain : UniqueDiffOn ℝ domain := by
  change UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ))
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))

theorem derivative_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (F : SpaceTime → E) (z : SpaceTime) :
    derivative (shift j F) z = derivative F (z + spatialDirection j) := by
  unfold derivative shift
  rw [fderivWithin_comp_add_right, vadd_domain]

theorem partial_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin 3) (F : SpaceTime → E) :
    «partial» i (shift j F) = shift j («partial» i F) := by
  funext z
  simp only [«partial», derivative_shift, shift]

theorem timePartial_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (F : SpaceTime → E) (z : SpaceTime) :
    timePartial (shift j F) z = timePartial F (z + spatialDirection j) := by
  simp only [timePartial, derivative_shift]

theorem laplacian_shift (j : Fin 3) (u : Velocity) (z : SpaceTime) :
    laplacian (shift j u) z = laplacian u (z + spatialDirection j) := by
  simp only [laplacian, partial_shift, shift]

theorem divergence_shift (j : Fin 3) (u : Velocity) (z : SpaceTime) :
    divergence (shift j u) z = divergence u (z + spatialDirection j) := by
  simp only [divergence, partial_shift, shift]

theorem shift_eqOn {E : Type*} (j : Fin 3) (F : SpaceTime → E) (hF : Periodic F) :
    EqOn (shift j F) F domain := by
  intro z hz
  simp only [shift, add_dir]
  exact hF z hz j

/-- A periodic field's gradient does not change under a period shift. -/
theorem gradient_periodic (j : Fin 3) (p : Pressure) (hp : Periodic p)
    (z : SpaceTime) (hz : z ∈ domain) :
    gradient p (z + spatialDirection j) = gradient p z := by
  unfold gradient
  congr 1
  funext i
  have h1 : «partial» i (shift j p) z = «partial» i p (z + spatialDirection j) := by
    rw [partial_shift]; rfl
  rw [← h1]
  unfold «partial» derivative
  rw [fderivWithin_congr' (shift_eqOn j p hp) hz]

theorem smooth_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (F : SpaceTime → E) (hF : Smooth F) : Smooth (shift j F) := by
  unfold Smooth shift
  exact hF.comp (contDiff_id.add contDiff_const).contDiffOn
    (fun z hz => mem_domain_add z j hz)

/-- Translation invariance: with periodic force and periodic pressure, the velocity read one
period further is again a literal-class solution, with the same pressure and force. -/
theorem shift_literal (ν : ℝ) (f u : Velocity) (p : Pressure) (hf : Periodic f)
    (h : LiteralSolution ν f u p) (j : Fin 3) : LiteralSolution ν f (shift j u) p := by
  refine ⟨smooth_shift j u h.velocity_smooth, h.pressure_smooth, ?_, ?_, ?_, h.pressure_periodic⟩
  · intro z hz
    have hz' := mem_domain_add z j hz
    have hm := h.momentum _ hz'
    have hfz : f (z + spatialDirection j) = f z := by rw [add_dir]; exact hf z hz j
    unfold Statement.residual at hm ⊢
    rw [timePartial_shift, derivative_shift, laplacian_shift]
    rw [gradient_periodic j p h.pressure_periodic z hz, hfz] at hm
    simpa only [shift] using hm
  · intro z hz
    rw [divergence_shift]
    exact h.incompressible _ (mem_domain_add z j hz)
  · intro x
    simp only [shift, add_dir]
    exact h.initial_rest _

/-! ## Calculus of differences on the closed half-space -/

theorem smooth_differentiableWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (hF : Smooth F) (z : SpaceTime) (hz : z ∈ domain) :
    DifferentiableWithinAt ℝ F domain z :=
  (hF.differentiableOn (by simp)) z hz

theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (F : SpaceTime → E) (hF : Smooth F) : Smooth («partial» i F) := by
  unfold Smooth «partial» derivative
  have hd : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ F domain y) domain :=
    hF.fderivWithin uniqueDiffOn_domain (by simp)
  exact hd.clm_apply contDiffOn_const

theorem smooth_timePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (hF : Smooth F) : Smooth (timePartial F) := by
  unfold Smooth timePartial derivative
  have hd : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ F domain y) domain :=
    hF.fderivWithin uniqueDiffOn_domain (by simp)
  exact hd.clm_apply contDiffOn_const

theorem derivative_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : SpaceTime → E) (hF : Smooth F) (hG : Smooth G) (z : SpaceTime) (hz : z ∈ domain) :
    derivative (fun w => F w - G w) z = derivative F z - derivative G z := by
  unfold derivative
  exact fderivWithin_fun_sub (uniqueDiffOn_domain z hz)
    (smooth_differentiableWithinAt F hF z hz) (smooth_differentiableWithinAt G hG z hz)

theorem partial_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (F G : SpaceTime → E) (hF : Smooth F) (hG : Smooth G)
    (z : SpaceTime) (hz : z ∈ domain) :
    «partial» i (fun w => F w - G w) z = «partial» i F z - «partial» i G z := by
  unfold «partial»
  rw [derivative_sub F G hF hG z hz]
  rfl

theorem partial_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (A B : SpaceTime → E) (hAB : EqOn A B domain) (z : SpaceTime) (hz : z ∈ domain) :
    «partial» i A z = «partial» i B z := by
  unfold «partial» derivative
  rw [fderivWithin_congr' hAB hz]

theorem partial_partial_sub (i : Fin 3) (F G : Velocity) (hF : Smooth F) (hG : Smooth G)
    (z : SpaceTime) (hz : z ∈ domain) :
    «partial» i («partial» i (fun w => F w - G w)) z =
      «partial» i («partial» i F) z - «partial» i («partial» i G) z := by
  have heq : EqOn («partial» i (fun w => F w - G w))
      (fun w => «partial» i F w - «partial» i G w) domain :=
    fun w hw => partial_sub i F G hF hG w hw
  rw [partial_congr i _ _ heq z hz]
  exact partial_sub i _ _ (smooth_partial i F hF) (smooth_partial i G hG) z hz

theorem laplacian_sub (F G : Velocity) (hF : Smooth F) (hG : Smooth G)
    (z : SpaceTime) (hz : z ∈ domain) :
    laplacian (fun w => F w - G w) z = laplacian F z - laplacian G z := by
  unfold laplacian
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => partial_partial_sub i F G hF hG z hz)

theorem timePartial_sub (F G : Velocity) (hF : Smooth F) (hG : Smooth G)
    (z : SpaceTime) (hz : z ∈ domain) :
    timePartial (fun w => F w - G w) z = timePartial F z - timePartial G z := by
  unfold timePartial
  rw [derivative_sub F G hF hG z hz]
  rfl

theorem divergence_sub (F G : Velocity) (hF : Smooth F) (hG : Smooth G)
    (z : SpaceTime) (hz : z ∈ domain) :
    divergence (fun w => F w - G w) z = divergence F z - divergence G z := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [partial_sub i F G hF hG z hz]
  rfl

/-! ## The pressure-free defect system -/

/-- The period defect of a literal-class solution solves a linear system with no pressure
term, is divergence free, and starts at zero:
  ∂ₜδ + (u(·+eⱼ)·∇)δ + (δ·∇)u − νΔδ = 0,  div δ = 0,  δ(·,0) = 0. -/
theorem defect_system (ν : ℝ) (f u : Velocity) (p : Pressure) (hf : Periodic f)
    (h : LiteralSolution ν f u p) (j : Fin 3) :
    (∀ z ∈ domain,
      timePartial (defect j u) z + derivative (defect j u) z (shift j u z, 0) +
        derivative u z (defect j u z, 0) - ν • laplacian (defect j u) z = 0) ∧
    (∀ z ∈ domain, divergence (defect j u) z = 0) ∧
    (∀ x : Space, defect j u (x, 0) = 0) := by
  have hs := shift_literal ν f u p hf h j
  have hS := hs.velocity_smooth
  have hU := h.velocity_smooth
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have e1 := hs.momentum z hz
    have e2 := h.momentum z hz
    unfold Statement.residual at e1 e2
    unfold defect
    rw [timePartial_sub _ _ hS hU z hz, derivative_sub _ _ hS hU z hz,
      laplacian_sub _ _ hS hU z hz]
    have hpair : ((shift j u z - u z, (0 : ℝ)) : SpaceTime) =
        (shift j u z, 0) - (u z, 0) := by ext <;> simp
    rw [hpair, map_sub]
    simp only [ContinuousLinearMap.sub_apply, smul_sub]
    have : timePartial (shift j u) z - timePartial u z +
        (derivative (shift j u) z (shift j u z, 0) - derivative u z (shift j u z, 0)) +
        (derivative u z (shift j u z, 0) - derivative u z (u z, 0)) -
        (ν • laplacian (shift j u) z - ν • laplacian u z) =
      (timePartial (shift j u) z + derivative (shift j u) z (shift j u z, 0) -
          ν • laplacian (shift j u) z + gradient p z - f z) -
        (timePartial u z + derivative u z (u z, 0) - ν • laplacian u z +
          gradient p z - f z) := by abel
    rw [this, e1, e2, sub_zero]
  · intro z hz
    unfold defect
    rw [divergence_sub _ _ hS hU z hz, hs.incompressible z hz, h.incompressible z hz, sub_zero]
  · intro x
    unfold defect
    rw [hs.initial_rest x, h.initial_rest x, sub_zero]

/-- Zero defects mean periodic velocity. -/
theorem periodic_of_defect_zero (u : Velocity)
    (h0 : ∀ j : Fin 3, ∀ z ∈ domain, defect j u z = 0) : Periodic u := by
  intro z hz j
  have := h0 j z hz
  simp only [defect, shift, add_dir, sub_eq_zero] at this
  exact this

/-- The narrowing in Lean. Let `f` be any periodic force whose periodic-velocity,
periodic-pressure competitors from rest are excluded (OpenAI's forced periodic force supplies such an `f`, with
`PrintedForce.periodic`). Then every literal-class competitor for `f` has a period defect that
is somewhere nonzero, and that defect is a solution of the pressure-free, zero-data,
divergence-free linear system of `defect_system`. -/
theorem competitor_carries_nonzero_defect (ν : ℝ) (f : Velocity) (hf : Periodic f)
    (hno : ¬ ∃ u : Velocity, ∃ p : Pressure, PrintedSolution ν f u p ∧ Periodic p)
    (u : Velocity) (p : Pressure) (h : LiteralSolution ν f u p) :
    ∃ j : Fin 3, (∃ z ∈ domain, defect j u z ≠ 0) ∧
      (∀ z ∈ domain,
        timePartial (defect j u) z + derivative (defect j u) z (shift j u z, 0) +
          derivative u z (defect j u z, 0) - ν • laplacian (defect j u) z = 0) ∧
      (∀ z ∈ domain, divergence (defect j u) z = 0) ∧
      (∀ x : Space, defect j u (x, 0) = 0) := by
  by_contra hcon
  push_neg at hcon
  apply hno
  refine ⟨u, p, periodic_of_literal ν f u p h (periodic_of_defect_zero u ?_)⟩
  intro j z hz
  by_contra hne
  obtain ⟨a, b, c⟩ := defect_system ν f u p hf h j
  obtain ⟨x, hx⟩ := hcon j ⟨z, hz, hne⟩ a b
  exact hx (c x)

/-- Conditional exclusion: any uniqueness theorem for the zero-data defect system on a
subclass of competitors excludes that subclass. The written weighted-energy proof
(PROOF.md, Theorem B) supplies `huniq` for velocities of at most linear spatial growth. -/
theorem subclass_exclusion (ν : ℝ) (f : Velocity)
    (hno : ¬ ∃ u : Velocity, ∃ p : Pressure, PrintedSolution ν f u p ∧ Periodic p)
    (Good : Velocity → Prop)
    (huniq : ∀ (u : Velocity) (p : Pressure), LiteralSolution ν f u p → Good u →
      ∀ j : Fin 3, ∀ z ∈ domain, defect j u z = 0) :
    ¬ ∃ u : Velocity, ∃ p : Pressure, LiteralSolution ν f u p ∧ Good u := by
  rintro ⟨u, p, h, hg⟩
  exact hno ⟨u, p, periodic_of_literal ν f u p h (periodic_of_defect_zero u (huniq u p h hg))⟩

end NSClose

#print axioms NSClose.shift_literal
#print axioms NSClose.defect_system
#print axioms NSClose.competitor_carries_nonzero_defect
#print axioms NSClose.subclass_exclusion
