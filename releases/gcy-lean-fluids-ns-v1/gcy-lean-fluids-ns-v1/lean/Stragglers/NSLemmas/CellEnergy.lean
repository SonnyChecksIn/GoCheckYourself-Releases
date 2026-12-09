import NSLemmas.ViscousEnergy
import NSLemmas.ExistenceReadings

/- GCY. Result 43 (iii): the energy equality on the unit cell for the unforced
periodic problem with periodic pressure, and the existence question read with
the energy equality added. The proof moves the inherited fields to the
time-leading Euclidean fields of the periodic uniqueness module and integrates
the exact viscous energy balance in time. -/
noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators ContDiff InnerProductSpace
namespace NSLemmas.CellEnergy
open NavierStokes NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration NavierStokes.PeriodicUniqueness

/-- Energy on the unit cell at time t. -/
def cellEnergy (u : InheritedPressure.Velocity) (t : ℝ) : ℝ :=
  ∫ x in InheritedPressure.cube, InheritedPressure.squaredSpeed (u (x, t))

/-- Dissipation on the unit cell at time t: the squared spatial gradient. -/
def cellDissipation (u : InheritedPressure.Velocity) (t : ℝ) : ℝ :=
  ∑ j : Fin 3, ∫ x in InheritedPressure.cube,
    InheritedPressure.squaredSpeed (InheritedPressure.spacePartial u j (x, t))

/-- The energy equality at every time t ≥ 0. -/
def EnergyReading (ν : ℝ) (u : InheritedPressure.Velocity) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (1 / 2) * cellEnergy u t + ν * ∫ s in (0 : ℝ)..t, cellDissipation u s =
      (1 / 2) * cellEnergy u 0

/-- Time leading, Euclidean space. -/
def flipL : SpaceTime →L[ℝ] InheritedPressure.SpaceTime :=
  ((toSpace.symm : Space →L[ℝ] Coords).comp (ContinuousLinearMap.snd ℝ ℝ Space)).prod
    (ContinuousLinearMap.fst ℝ ℝ Space)

@[simp] theorem flipL_apply (z : SpaceTime) : flipL z = (toSpace.symm z.2, z.1) := rfl

def liftU (u : InheritedPressure.Velocity) : VelocityField := fun z => toSpace (u (flipL z))
def liftP (p : InheritedPressure.Pressure) : PressureField := fun z => p (flipL z)

theorem unique_domain : UniqueDiffOn ℝ InheritedPressure.domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : InheritedPressure.SpaceTime → E} (hF : InheritedPressure.Smooth F) (j : Fin 3) :
    InheritedPressure.Smooth (InheritedPressure.spacePartial F j) :=
  (hF.fderivWithin unique_domain (by simp [ENat.coe_top_add_one])).clm_apply contDiffOn_const

theorem flip_maps {a b : ℝ} (ha : 0 ≤ a) : MapsTo flipL (slab a b) InheritedPressure.domain :=
  fun _ hz => ⟨mem_univ _, ha.trans hz.1.1⟩

theorem liftU_smooth {u : InheritedPressure.Velocity} (hu : InheritedPressure.Smooth u)
    {a b : ℝ} (ha : 0 ≤ a) : ContDiffOn ℝ ∞ (liftU u) (slab a b) :=
  toSpace.contDiff.comp_contDiffOn (hu.comp flipL.contDiff.contDiffOn (flip_maps ha))

theorem liftP_smooth {p : InheritedPressure.Pressure} (hp : InheritedPressure.Smooth p)
    {a b : ℝ} (ha : 0 ≤ a) : ContDiffOn ℝ ∞ (liftP p) (slab a b) :=
  hp.comp flipL.contDiff.contDiffOn (flip_maps ha)

theorem symm_coordinateVector (i : Fin 3) :
    toSpace.symm (coordinateVector i) = InheritedPressure.unit i := by
  rw [← toSpace_single, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Spatial slice derivative at t ≥ 0, through an outer linear map. -/
theorem fderiv_slice {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : InheritedPressure.SpaceTime → E} (hF : InheritedPressure.Smooth F) (L : E →L[ℝ] E')
    {t : ℝ} (ht : 0 ≤ t) (x w : Space) :
    fderiv ℝ (fun y : Space => L (F (toSpace.symm y, t))) x w =
      L (InheritedPressure.D F (toSpace.symm x, t) (toSpace.symm w, 0)) := by
  have hz : (toSpace.symm x, t) ∈ InheritedPressure.domain := ⟨mem_univ _, ht⟩
  have h1 := ((hF _ hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : Space => (toSpace.symm y, t))
      ((toSpace.symm : Space →L[ℝ] Coords).prod 0) x :=
    toSpace.symm.hasFDerivAt.prodMk (hasFDerivAt_const t x)
  have h3 := h1.comp x (h2.hasFDerivWithinAt (s := univ))
    (fun y _ => (⟨mem_univ _, ht⟩ : (toSpace.symm y, t) ∈ InheritedPressure.domain))
  have h4 := L.hasFDerivAt.comp_hasFDerivWithinAt x h3
  rw [hasFDerivWithinAt_univ] at h4
  have h5 : HasFDerivAt (fun y : Space => L (F (toSpace.symm y, t))) _ x := h4
  rw [h5.fderiv]
  rfl

/-- Time derivative at t > 0, through an outer linear map. -/
theorem fderiv_time {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : InheritedPressure.SpaceTime → E} (hF : InheritedPressure.Smooth F) (L : E →L[ℝ] E')
    {t : ℝ} (ht : 0 < t) (y : Coords) :
    fderiv ℝ (fun s : ℝ => L (F (y, s))) t 1 =
      L (InheritedPressure.D F (y, t) InheritedPressure.temporal) := by
  have hz : (y, t) ∈ InheritedPressure.domain := ⟨mem_univ _, ht.le⟩
  have h1 := ((hF _ hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun s : ℝ => (y, s))
      ((0 : ℝ →L[ℝ] Coords).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)
  have h3 := h1.comp t (h2.hasFDerivWithinAt (s := Ioi 0))
    (fun s hs => (⟨mem_univ _, le_of_lt hs⟩ : (y, s) ∈ InheritedPressure.domain))
  have h4 := (L.hasFDerivAt.comp_hasFDerivWithinAt t h3).hasFDerivAt (Ioi_mem_nhds ht)
  have h5 : HasFDerivAt (fun s : ℝ => L (F (y, s))) _ t := h4
  rw [h5.fderiv]
  rfl

theorem spatialDerivative_liftU {u : InheritedPressure.Velocity}
    (hu : InheritedPressure.Smooth u) {t : ℝ} (ht : 0 ≤ t) (x w : Space) :
    spatialDerivative (liftU u) t x w =
      toSpace (InheritedPressure.D u (toSpace.symm x, t) (toSpace.symm w, 0)) :=
  fderiv_slice hu (toSpace : Coords →L[ℝ] Space) ht x w

theorem spatialDerivative_liftU_unit {u : InheritedPressure.Velocity}
    (hu : InheritedPressure.Smooth u) {t : ℝ} (ht : 0 ≤ t) (x : Space) (i : Fin 3) :
    spatialDerivative (liftU u) t x (coordinateVector i) =
      toSpace (InheritedPressure.spacePartial u i (toSpace.symm x, t)) := by
  rw [spatialDerivative_liftU hu ht, symm_coordinateVector]
  rfl

theorem toSpace_eq_sum (v : Coords) : toSpace v = ∑ i, v i • coordinateVector i := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : Coords) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc toSpace v = toSpace (∑ i, v i • (Pi.single i 1 : Coords)) := by rw [← hv]
    _ = _ := by simp only [map_sum, map_smul, toSpace_single]

theorem divergence_liftU {u : InheritedPressure.Velocity}
    (hu : InheritedPressure.Smooth u) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    spatialDivergence (liftU u) t x = InheritedPressure.divergence u (toSpace.symm x, t) := by
  unfold spatialDivergence InheritedPressure.divergence
  apply Finset.sum_congr rfl
  intro i _
  rw [spatialDerivative_liftU_unit hu ht]
  rfl

theorem laplacian_liftU {u : InheritedPressure.Velocity}
    (hu : InheritedPressure.Smooth u) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    spatialLaplacian (liftU u) t x =
      toSpace (InheritedPressure.laplacian u (toSpace.symm x, t)) := by
  unfold spatialLaplacian InheritedPressure.laplacian
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y : Space => spatialDerivative (liftU u) t y (coordinateVector i)) =
      fun y => (toSpace : Coords →L[ℝ] Space)
        (InheritedPressure.spacePartial u i (toSpace.symm y, t)) := by
    funext y
    exact spatialDerivative_liftU_unit hu ht y i
  rw [he, fderiv_slice (smooth_partial hu i) (toSpace : Coords →L[ℝ] Space) ht,
    symm_coordinateVector]
  rfl

theorem gradient_liftP {p : InheritedPressure.Pressure}
    (hp : InheritedPressure.Smooth p) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    pressureGradient (liftP p) t x =
      toSpace (InheritedPressure.gradient p (toSpace.symm x, t)) := by
  rw [toSpace_eq_sum]
  unfold pressureGradient
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have h := fderiv_slice hp (ContinuousLinearMap.id ℝ ℝ) ht x (coordinateVector i)
  rw [symm_coordinateVector] at h
  exact h

theorem residual_liftU (ν : ℝ) {u : InheritedPressure.Velocity} {p : InheritedPressure.Pressure}
    (hu : InheritedPressure.Smooth u) (hp : InheritedPressure.Smooth p)
    {t : ℝ} (ht : 0 < t) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν (liftU u) (liftP p) t x =
      toSpace (InheritedPressure.residual ν u p (fun _ => 0) (toSpace.symm x, t)) := by
  have hT : temporalDerivative (liftU u) t x =
      toSpace (InheritedPressure.D u (toSpace.symm x, t) InheritedPressure.temporal) :=
    fderiv_time hu (toSpace : Coords →L[ℝ] Space) ht (toSpace.symm x)
  have hA : advection (liftU u) t x =
      toSpace (InheritedPressure.D u (toSpace.symm x, t)
        (InheritedPressure.spatial (u (toSpace.symm x, t)))) := by
    unfold advection
    rw [spatialDerivative_liftU hu ht.le]
    change toSpace (InheritedPressure.D u _ (toSpace.symm (toSpace (u _)), 0)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  unfold NavierStokesR3.ProblemStatement.navierStokesResidual InheritedPressure.residual
  rw [hT, hA, laplacian_liftU hu ht.le, gradient_liftP hp ht.le]
  simp only [map_add, map_sub, map_smul, sub_zero]

theorem periodic_liftU {u : InheritedPressure.Velocity} (hu : InheritedPressure.Periodic u)
    {t : ℝ} (ht : 0 ≤ t) : UnitPeriods (fun x : Space => liftU u (t, x)) := by
  intro x i
  change toSpace (u (toSpace.symm (x + coordinateVector i), t)) =
    toSpace (u (toSpace.symm x, t))
  rw [map_add, symm_coordinateVector, hu (toSpace.symm x, t) ⟨mem_univ _, ht⟩ i]

theorem periodic_liftP {p : InheritedPressure.Pressure} (hp : InheritedPressure.Periodic p)
    {t : ℝ} (ht : 0 ≤ t) : UnitPeriods (fun x : Space => liftP p (t, x)) := by
  intro x i
  change p (toSpace.symm (x + coordinateVector i), t) = p (toSpace.symm x, t)
  rw [map_add, symm_coordinateVector, hp (toSpace.symm x, t) ⟨mem_univ _, ht⟩ i]

theorem norm_sq_toSpace (v : Coords) :
    ‖toSpace v‖ ^ 2 = InheritedPressure.squaredSpeed v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [InheritedPressure.squaredSpeed]

theorem energy_liftU (u : InheritedPressure.Velocity) (t : ℝ) :
    energy (liftU u) 0 t = cellEnergy u t := by
  unfold energy cellEnergy cubeIntegral cubeMeasure
  congr 1
  funext y
  change ‖toSpace (u (toSpace.symm (toSpace y), t)) - 0‖ ^ 2 = _
  rw [sub_zero, ContinuousLinearEquiv.symm_apply_apply, norm_sq_toSpace]

theorem dissipation_liftU {u : InheritedPressure.Velocity} (hu : InheritedPressure.Smooth u)
    {t : ℝ} (ht : 0 ≤ t) : dissipation (liftU u - 0) t = cellDissipation u t := by
  unfold dissipation cellDissipation
  apply Finset.sum_congr rfl
  intro i _
  unfold cubeIntegral cubeMeasure
  congr 1
  funext y
  rw [sub_zero]
  change ‖spatialDerivative (liftU u) t (toSpace y) (coordinateVector i)‖ ^ 2 = _
  rw [spatialDerivative_liftU_unit hu ht, ContinuousLinearEquiv.symm_apply_apply,
    norm_sq_toSpace]

/-- The cell energy equality, in the time-leading Euclidean fields. -/
theorem lifted_energy_equality {ν : ℝ} {u0 : InheritedPressure.Vec → InheritedPressure.Vec}
    {u : InheritedPressure.Velocity} {p : InheritedPressure.Pressure}
    (h : InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p) {t : ℝ} (ht : 0 < t) :
    (1 / 2) * energy (liftU u) 0 t +
        ν * ∫ s in (0 : ℝ)..t, dissipation (liftU u - 0) s =
      (1 / 2) * energy (liftU u) 0 0 := by
  have hU := liftU_smooth h.velocity_smooth (le_refl (0 : ℝ)) (b := t)
  have hP := liftP_smooth h.pressure_smooth (le_refl (0 : ℝ)) (b := t)
  have h0 : ContDiffOn ℝ ∞ (0 : VelocityField) (slab 0 t) := contDiffOn_const
  have hrate : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt (energy (liftU u) 0) (-2 * ν * dissipation (liftU u - 0) s) s := by
    intro s hs
    have hd := energy_hasDerivAt hU h0 hs
    have hs' : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, hs.2.le⟩
    have hus := spatial_smooth hU hs'
    have hpu := periodic_liftU h.velocity_periodic hs.1.le
    have hdu : ∀ x, spatialDivergence (liftU u) s x = 0 := fun x => by
      rw [divergence_liftU h.velocity_smooth hs.1.le]
      exact h.incompressible (toSpace.symm x, s) ⟨mem_univ _, hs.1.le⟩
    have hbal := NSLemmas.PositiveTime.viscous_energy_balance (ν := ν) (u := liftU u) (v := 0)
      (p := liftP p) (q := 0) hus
      contDiff_const (spatial_smooth hP hs') contDiff_const hpu (fun _ _ => rfl)
      (periodic_liftP h.pressure_periodic hs.1.le) (fun _ _ => rfl) hdu
      (fun x => by simp [spatialDivergence, spatialDerivative])
      (time_differentiable_at_interior hU hs) (fun _ => differentiableAt_const (0 : Space))
      (fun x => by
        rw [residual_liftU ν h.velocity_smooth h.pressure_smooth hs.1,
          h.momentum (toSpace.symm x, s) ⟨mem_univ _, hs.1.le⟩, map_zero]
        simp [NavierStokesR3.ProblemStatement.navierStokesResidual, temporalDerivative,
          advection, spatialDerivative, spatialLaplacian, pressureGradient])
    have hcpl : coupling (liftU u) (liftU u - 0) s = 0 := by
      rw [sub_zero]
      exact cubeIntegral_transport_energy_zero hus hus hpu hpu hdu
    rw [hbal, hcpl, mul_zero, sub_zero] at hd
    exact hd
  have hcont : ContinuousOn (fun s => dissipation (liftU u - 0) s) (Icc 0 t) := by
    have hF : ∀ i : Fin 3, ContinuousOn (fun z : SpaceTime =>
        ‖toSpace (InheritedPressure.spacePartial u i (flipL z))‖ ^ 2)
        (Icc 0 t ×ˢ (univ : Set Space)) := fun i =>
      ((toSpace.continuous.comp_continuousOn ((smooth_partial h.velocity_smooth i).continuousOn.comp
        flipL.continuous.continuousOn (flip_maps (le_refl 0)))).norm).pow 2
    have hc : ContinuousOn (fun s => ∑ i : Fin 3, cubeIntegral (fun x =>
        ‖toSpace (InheritedPressure.spacePartial u i (flipL (s, x)))‖ ^ 2)) (Icc 0 t) :=
      continuousOn_finsetSum _ (fun i _ => cubeIntegral_continuousOn_Icc (hF i))
    refine hc.congr (fun s hs => ?_)
    unfold dissipation
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext x
    rw [sub_zero]
    change ‖spatialDerivative (liftU u) s x (coordinateVector i)‖ ^ 2 = _
    rw [spatialDerivative_liftU_unit h.velocity_smooth hs.1]
    rfl
  have hint : IntervalIntegrable (fun s => -2 * ν * dissipation (liftU u - 0) s) volume 0 t :=
    (continuousOn_const.mul hcont).intervalIntegrable_of_Icc ht.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (energy_continuousOn hU h0) hrate hint
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Result 43 (iii): every solution of the unforced periodic problem with periodic pressure
satisfies the cell energy equality at every time t ≥ 0. -/
theorem cell_energy_equality {ν : ℝ} {u0 : InheritedPressure.Vec → InheritedPressure.Vec}
    {u : InheritedPressure.Velocity} {p : InheritedPressure.Pressure}
    (h : InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p) : EnergyReading ν u := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have he := lifted_energy_equality h ht
  rw [energy_liftU, energy_liftU] at he
  rw [← he, intervalIntegral.integral_congr (fun s hs => ?_)]
  rw [uIcc_of_le ht.le] at hs
  exact (dissipation_liftU h.velocity_smooth hs.1).symm

/-- The same equality with the time integral over Icc 0 t. -/
theorem cell_energy_equality_Icc {ν : ℝ} {u0 : InheritedPressure.Vec → InheritedPressure.Vec}
    {u : InheritedPressure.Velocity} {p : InheritedPressure.Pressure}
    (h : InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p) (t : ℝ) (ht : 0 ≤ t) :
    (1 / 2) * cellEnergy u t + ν * ∫ s in Icc 0 t, cellDissipation u s =
      (1 / 2) * cellEnergy u 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  exact cell_energy_equality h t ht

/-- Result 43 (iii'): with the energy equality added, the periodic-pressure reading
asks the same existence question as the printed reading. -/
theorem energy_reading_iff (ν : ℝ) (u0 : InheritedPressure.Vec → InheritedPressure.Vec) :
    (∃ u p, InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p ∧ EnergyReading ν u) ↔
      ∃ u p, InheritedPressure.PrintedSolution ν u0 (fun _ => 0) u p :=
  NSLemmas.M_intermediate_existence ν u0
    (fun u p => InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p ∧ EnergyReading ν u)
    (fun _ _ h => ⟨h, cell_energy_equality h⟩) (fun _ _ h => h.1.toPrintedSolution)

end NSLemmas.CellEnergy

#print axioms NSLemmas.CellEnergy.cell_energy_equality
#print axioms NSLemmas.CellEnergy.cell_energy_equality_Icc
#print axioms NSLemmas.CellEnergy.energy_reading_iff
