                                                  
                                                              
                                                                
                                          
                                                                       
  
import NavierStokes.PeriodicIntegration
import JustCheckin.Geometry

noncomputable section
open scoped BigOperators ContDiff
namespace JustCheckinRoadBProbe
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

def transportPairing (u v : Space → Space) : ℝ :=
  cubeIntegral (fun x => ∑ j : Fin 3, ∑ i : Fin 3,
    u x i * spatialPartial i (fun y => v y j) x * v x j)

def coordinateTransportPairing (u v : JustCheckin.Coords → JustCheckin.Coords) : ℝ :=
  ∫ y : JustCheckin.Coords in Set.Icc 0 1,
    ∑ j : Fin 3, ∑ i : Fin 3,
      u y i * fderiv ℝ (fun z => v z j) y (Pi.single i 1) * v y j

                                                                                          
                                                                       
theorem transplanted_transport_cancellation (u v : JustCheckin.Coords → JustCheckin.Coords)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hpu : ∀ y i, u (y + Pi.single i 1) = u y)
    (hpv : ∀ y i, v (y + Pi.single i 1) = v y)
    (hdiv : ∀ y, ∑ i : Fin 3, (fderiv ℝ u y (Pi.single i 1)) i = 0) :
    coordinateTransportPairing u v = 0 := by
  classical
  let D (i : Fin 3) (a : JustCheckin.Coords → ℝ) (y : JustCheckin.Coords) :=
    fderiv ℝ a y (Pi.single i 1)
  have hscalar (a : JustCheckin.Coords → ℝ) (ha : ContDiff ℝ ∞ a)
      (hp : ∀ y i, a (y + Pi.single i 1) = a y) (i : Fin 3) :
      (∫ y : JustCheckin.Coords in Set.Icc 0 1, D i a y) = 0 := by
    let A : Space → ℝ := fun x => a (JustCheckin.coordinates x)
    have hA : ContDiff ℝ 1 A :=
      (ha.of_le (by norm_num)).comp JustCheckin.coordinates.contDiff
    have hpA : UnitPeriods A := by
      intro x j
      change a (JustCheckin.coordinates (x + coordinateVector j)) = a (JustCheckin.coordinates x)
      rw [map_add]
      exact hp _ j
    have hz := cubeIntegral_partial_eq_zero hA hpA i
    have hd (y : JustCheckin.Coords) : spatialPartial i A (toSpace y) = D i a y := by
      have hh := ((ha.differentiable (by norm_num)) y).hasFDerivAt.comp
        (toSpace y) JustCheckin.coordinates.hasFDerivAt
      change fderiv ℝ (a ∘ JustCheckin.coordinates) (toSpace y) (coordinateVector i) = _
      rw [hh.fderiv]
      rfl
    change (∫ y in Set.Icc (0 : JustCheckin.Coords) 1, spatialPartial i A (toSpace y)) = 0 at hz
    simpa only [hd] using hz
  have hui (i : Fin 3) : ContDiff ℝ ∞ (fun y => u y i) := contDiff_pi.mp hu i
  have hvj (j : Fin 3) : ContDiff ℝ ∞ (fun y => v y j) := contDiff_pi.mp hv j
  let flux (i j : Fin 3) (y : JustCheckin.Coords) := u y i * (v y j * v y j)
  have hf (i j : Fin 3) : ContDiff ℝ ∞ (flux i j) := (hui i).mul ((hvj j).mul (hvj j))
  have hfp (i j : Fin 3) : ∀ y k, flux i j (y + Pi.single k 1) = flux i j y := by
    intro y k
    simp only [flux, hpu y k, hpv y k]
  have hflux (i j : Fin 3) :
      (∫ y : JustCheckin.Coords in Set.Icc 0 1, D i (flux i j) y) = 0 :=
    hscalar _ (hf i j) (hfp i j) i
  have hi (i j : Fin 3) : MeasureTheory.IntegrableOn (D i (flux i j)) (Set.Icc 0 1) := by
    have hfc : ContDiff ℝ 1 (flux i j) := (hf i j).of_le (by norm_num)
    exact (hfc.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.integrableOn_Icc
  have hsum :
      (∫ y : JustCheckin.Coords in Set.Icc 0 1, ∑ j : Fin 3, ∑ i : Fin 3, D i (flux i j) y) = 0 := by
    calc
      _ = ∑ j : Fin 3, ∑ i : Fin 3,
          ∫ y : JustCheckin.Coords in Set.Icc 0 1, D i (flux i j) y := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ =>
          MeasureTheory.integrable_finsetSum Finset.univ (fun i _ => hi i j))]
        apply Finset.sum_congr rfl
        intro j _
        exact MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hi i j)
      _ = 0 := by simp only [hflux, Finset.sum_const_zero]
  have hdflux (y : JustCheckin.Coords) (i j : Fin 3) :
      D i (flux i j) y =
        (fderiv ℝ u y (Pi.single i 1)) i * (v y j * v y j) +
          2 * (u y i * fderiv ℝ (fun z => v z j) y (Pi.single i 1) * v y j) := by
    have hui' := (hui i).differentiable (by norm_num) y
    have hvj' := (hvj j).differentiable (by norm_num) y
    have hd := hui'.hasFDerivAt.mul (hvj'.hasFDerivAt.mul hvj'.hasFDerivAt)
    change HasFDerivAt (flux i j) _ y at hd
    dsimp only [D]
    rw [hd.fderiv, fderiv_apply (hu.differentiable (by norm_num) y) i]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hpoint (y : JustCheckin.Coords) :
      (∑ j : Fin 3, ∑ i : Fin 3, D i (flux i j) y) =
        2 * (∑ j : Fin 3, ∑ i : Fin 3,
          u y i * fderiv ℝ (fun z => v z j) y (Pi.single i 1) * v y j) := by
    simp_rw [hdflux, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hdiv y]
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    simp only [Finset.sum_mul]
  simp_rw [hpoint] at hsum
  rw [MeasureTheory.integral_const_mul] at hsum
  unfold coordinateTransportPairing
  linarith


end JustCheckinRoadBProbe
