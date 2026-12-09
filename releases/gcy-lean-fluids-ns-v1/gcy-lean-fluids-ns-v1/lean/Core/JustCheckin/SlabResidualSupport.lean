                                              
                                                                  
                                                                 
                                                                   
                                     
import JustCheckin.SlabDefinitions
import JustCheckin.SlabFourierLinearSupport
import JustCheckin.SlabSpatialSupport
import JustCheckin.SlabPressureGradientSupport

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace JustCheckin.A3.ResidualSupport
open JustCheckin Statement

theorem gradient_periodic (T : ℝ) (hT : 0 < T) (π : Pressure)
    (hs : ContDiffOn ℝ ∞ π (slab T)) (hp : PeriodicOn T π) : PeriodicOn T (slabGradient T π) := by
  intro z hz j
  unfold slabGradient
  congr 1
  funext i
  exact SpatialSupport.partial_periodic T hT i π hs hp z hz j

theorem residual_smooth (ν T : ℝ) (hT : 0 < T) (h u : Velocity) (π : Pressure)
    (hh : ContDiffOn ℝ ∞ h (slab T)) (hu : ContDiffOn ℝ ∞ u (slab T))
    (hπ : ContDiffOn ℝ ∞ π (slab T)) : ContDiffOn ℝ ∞ (slabResidual ν T h u π) (slab T) := by
  exact (((SpatialSupport.time_smooth T hT u hu).add (SpatialSupport.advection_smooth T hT u u hu hu)).sub
    (ContDiffOn.fun_smul (f := fun _ : SpaceTime => ν) (g := slabLaplacian T u) contDiffOn_const (SpatialSupport.laplacian_smooth T hT u hu))).add
      (PressureGradientSupport.gradient_smooth T hT π hπ) |>.sub hh

theorem residual_periodic (ν T : ℝ) (hT : 0 < T) (h u : Velocity) (π : Pressure)
    (hu : ContDiffOn ℝ ∞ u (slab T)) (hπ : ContDiffOn ℝ ∞ π (slab T))
    (hph : PeriodicOn T h) (hpu : PeriodicOn T u) (hpπ : PeriodicOn T π) :
    PeriodicOn T (slabResidual ν T h u π) := by
  intro z hz j
  unfold slabResidual
  rw [SpatialSupport.time_periodic T hT u hu hpu z hz j,
    SpatialSupport.advection_periodic T hT u u hu hpu hpu z hz j,
    SpatialSupport.laplacian_periodic T hT u hu hpu z hz j,
    gradient_periodic T hT π hπ hpπ z hz j,hph z hz j]

theorem projected_balance (ν d : ℝ) (k : Frequency) (v h a : CSpace)
    (dt : CSpace) (grad : CSpace)
    (ht : dt = ((-(ν*d) : ℝ) : ℂ) • v + lerayMode k h - lerayMode k a)
    (hg : grad = (h-a)-lerayMode k (h-a)) :
    dt + a - (ν : ℂ) • ((-d : ℝ) : ℂ) • v + grad - h = 0 := by
  rw [ht,hg,map_sub]
  have he : (ν : ℂ) • (((-d : ℝ) : ℂ) • v) = (((-(ν*d) : ℝ) : ℂ)) • v := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [he]
  abel


theorem residual_coefficient (ν : ℝ) (d a l g f : Space → Space)
    (hd : Continuous d) (ha : Continuous a) (hl : Continuous l)
    (hg : Continuous g) (hf : Continuous f) (k : Frequency) :
    Statement.fourierCoefficient (fun x => d x + a x - ν • l x + g x - f x) k =
      Statement.fourierCoefficient d k + Statement.fourierCoefficient a k -
        (ν : ℂ) • Statement.fourierCoefficient l k + Statement.fourierCoefficient g k -
          Statement.fourierCoefficient f k := by
  have hν : Continuous (fun x : Space => ν • l x) :=
    Continuous.fun_smul (f := fun _ : Space => ν) (g := l) continuous_const hl
  have hda : Continuous (fun x : Space => d x+a x) := hd.fun_add ha
  have hdal : Continuous (fun x : Space => d x+a x-ν•l x) := hda.fun_sub hν
  have hdag : Continuous (fun x : Space => d x+a x-ν•l x+g x) := hdal.fun_add hg
  rw [FourierLinearSupport.coefficient_sub (fun x => d x+a x-ν•l x+g x) f hdag hf k,
    FourierLinearSupport.coefficient_add (fun x => d x+a x-ν•l x) g hdal hg k,
    FourierLinearSupport.coefficient_sub (fun x => d x+a x) (fun x => ν•l x) hda hν k,
    FourierLinearSupport.coefficient_add d a hd ha k,
    FourierLinearSupport.coefficient_smul ν l k]

end JustCheckin.A3.ResidualSupport
