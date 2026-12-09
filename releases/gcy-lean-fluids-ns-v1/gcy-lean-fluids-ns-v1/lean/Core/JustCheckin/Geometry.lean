                                                  
                                                              
                                                                
  
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

noncomputable section
open Set
open scoped BigOperators ContDiff

namespace JustCheckin

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev CSpace := EuclideanSpace ℂ (Fin 3)
abbrev CTensor := EuclideanSpace ℂ (Fin 3 × Fin 3)
abbrev Coords := Fin 3 → ℝ
abbrev SpaceTime := Space × ℝ
abbrev CoordSpaceTime := Coords × ℝ
abbrev Frequency := Fin 3 → ℤ
abbrev Velocity := SpaceTime → Space
abbrev Pressure := SpaceTime → ℝ

def coordinates : Space ≃L[ℝ] Coords := EuclideanSpace.equiv (Fin 3) ℝ

def spaceTimeCoordinates : SpaceTime ≃L[ℝ] CoordSpaceTime :=
  coordinates.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

def domain : Set SpaceTime := univ ×ˢ Ici (0 : ℝ)
def coordDomain : Set CoordSpaceTime := univ ×ˢ Ici (0 : ℝ)
def times : Set ℝ := Ici 0

def spatialDirection (j : Fin 3) : SpaceTime := (EuclideanSpace.single j 1, 0)
def timeDirection : SpaceTime := (0, 1)

def Smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) : Prop := ContDiffOn ℝ ∞ F domain

def coordinateField (F : Velocity) : CoordSpaceTime → Coords :=
  fun z => coordinates (F (spaceTimeCoordinates.symm z))

theorem coordinate_domain_iff (z : SpaceTime) :
    spaceTimeCoordinates z ∈ coordDomain ↔ z ∈ domain := by
  simp [domain, coordDomain, spaceTimeCoordinates]

section FiniteNorms
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

theorem coordinates_norm_le (v : EuclideanSpace 𝕜 ι) :
    ‖(EuclideanSpace.equiv ι 𝕜) v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
  intro i
  exact PiLp.norm_apply_le v i

theorem euclidean_norm_le_sqrt_card (v : EuclideanSpace 𝕜 ι) :
    ‖v‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖(EuclideanSpace.equiv ι 𝕜) v‖ := by
  classical
  let M : ℝ := ‖(EuclideanSpace.equiv ι 𝕜) v‖
  have hM : 0 ≤ M := norm_nonneg _
  apply (sq_le_sq₀ (norm_nonneg v)
    (mul_nonneg (Real.sqrt_nonneg _) hM)).mp
  calc
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
    _ ≤ ∑ _i : ι, M ^ 2 := by
      apply Finset.sum_le_sum
      intro i _hi
      have h : ‖v i‖ ≤ M := norm_le_pi_norm ((EuclideanSpace.equiv ι 𝕜) v) i
      exact (sq_le_sq₀ (norm_nonneg _) hM).2 h
    _ = (Real.sqrt (Fintype.card ι : ℝ) * M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp

end FiniteNorms

theorem vector_norm_bounds (v : Space) :
    ‖coordinates v‖ ≤ ‖v‖ ∧ ‖v‖ ≤ Real.sqrt 3 * ‖coordinates v‖ := by
  constructor
  · exact coordinates_norm_le v
  · simpa [coordinates] using euclidean_norm_le_sqrt_card v

theorem tensor_norm_bounds (T : CTensor) :
    ‖(EuclideanSpace.equiv (Fin 3 × Fin 3) ℂ) T‖ ≤ ‖T‖ ∧
    ‖T‖ ≤ 3 * ‖(EuclideanSpace.equiv (Fin 3 × Fin 3) ℂ) T‖ := by
  constructor
  · exact coordinates_norm_le T
  · have hs : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [hs] using euclidean_norm_le_sqrt_card T

                                                                           
theorem smooth_coordinateField (F : Velocity) (hF : Smooth F) :
    ContDiffOn ℝ ∞ (coordinateField F) coordDomain := by
  have hmap : MapsTo spaceTimeCoordinates.symm coordDomain domain := by
    intro z hz
    simpa [domain, coordDomain, spaceTimeCoordinates] using hz
  have hcomp : ContDiffOn ℝ ∞ (F ∘ spaceTimeCoordinates.symm) coordDomain :=
    (show ContDiffOn ℝ ∞ F domain from hF).comp
      spaceTimeCoordinates.symm.contDiff.contDiffOn hmap
  change ContDiffOn ℝ ∞
    (fun z : CoordSpaceTime => coordinates (F (spaceTimeCoordinates.symm z))) coordDomain
  exact coordinates.contDiff.fun_comp_contDiffOn hcomp

                                                                                 
theorem fderivWithin_coordinateField (F : Velocity) (hF : Smooth F)
    (z : SpaceTime) (hz : z ∈ domain) :
    fderivWithin ℝ (coordinateField F) coordDomain (spaceTimeCoordinates z) =
      coordinates.toContinuousLinearMap.comp
        ((fderivWithin ℝ F domain z).comp
          spaceTimeCoordinates.symm.toContinuousLinearMap) := by
  have hpre : spaceTimeCoordinates.symm ⁻¹' domain = coordDomain := by
    ext x
    simp [domain, coordDomain, spaceTimeCoordinates]
  have hu : UniqueDiffOn ℝ coordDomain := by
    change UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ))
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))
  have hq : UniqueDiffWithinAt ℝ coordDomain (spaceTimeCoordinates z) :=
    hu _ ((coordinate_domain_iff z).2 hz)
  change fderivWithin ℝ (coordinates ∘ (F ∘ spaceTimeCoordinates.symm))
    coordDomain (spaceTimeCoordinates z) = _
  rw [coordinates.comp_fderivWithin hq]
  have hi := spaceTimeCoordinates.symm.comp_right_fderivWithin
    (f := F) (s := domain) (x := spaceTimeCoordinates z)
    (by rw [hpre]; exact hq)
  rw [hpre] at hi
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    congrArg (fun A : CoordSpaceTime →L[ℝ] Space => coordinates.toContinuousLinearMap.comp A) hi

def kSq (k : Frequency) : ℝ := ∑ j, (k j : ℝ) ^ 2

def lambda (k : Frequency) : ℝ := Real.sqrt (1 + 4 * Real.pi ^ 2 * kSq k)

theorem kSq_nonneg (k : Frequency) : 0 ≤ kSq k := by
  exact Finset.sum_nonneg (fun j _ => sq_nonneg (k j : ℝ))

theorem lambda_pos (k : Frequency) : 0 < lambda k := by
  apply Real.sqrt_pos.2
  have h := kSq_nonneg k
  have hp := sq_nonneg Real.pi
  positivity

theorem kSq_neg (k : Frequency) : kSq (-k) = kSq k := by
  simp [kSq]

theorem lambda_neg (k : Frequency) : lambda (-k) = lambda k := by
  simp [lambda, kSq_neg]

def frequencyReal (k : Frequency) : Space :=
  coordinates.symm (fun j => (k j : ℝ))

def frequencyComplex (k : Frequency) : CSpace :=
  (EuclideanSpace.equiv (Fin 3) ℂ).symm (fun j => (k j : ℂ))

def coordMaxNorm (v : Space) : ℝ := max |v 0| (max |v 1| |v 2|)

def realLeray (k : Frequency) (v : Space) : Space :=
  v - ((∑ j, (k j : ℝ) * v j) / kSq k) • frequencyReal k

def diagonalVector : Space := coordinates.symm ![1, 1, 1]
def counterFrequency : Frequency := ![1, 2, 0]
def counterVector : Space := coordinates.symm ![1, -1, 0]

theorem diagonal_norm_square : ‖diagonalVector‖ ^ 2 = 3 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [diagonalVector, coordinates, Fin.sum_univ_succ]

theorem diagonal_max_norm : coordMaxNorm diagonalVector = 1 := by
  norm_num [coordMaxNorm, diagonalVector, coordinates]

theorem diagonal_refutes_isometry :
    ¬ (‖diagonalVector‖ ^ 2 = coordMaxNorm diagonalVector ^ 2) := by
  rw [diagonal_norm_square, diagonal_max_norm]
  norm_num

theorem realLeray_max_counterexample :
    coordMaxNorm counterVector = 1 ∧
      coordMaxNorm (realLeray counterFrequency counterVector) = 6 / 5 := by
  norm_num [coordMaxNorm, realLeray, counterFrequency, counterVector,
    kSq, frequencyReal, coordinates, Fin.sum_univ_succ]

theorem realLeray_refutes_max_contraction :
    ¬ (coordMaxNorm (realLeray counterFrequency counterVector) ≤
      coordMaxNorm counterVector) := by
  rw [realLeray_max_counterexample.1, realLeray_max_counterexample.2]
  norm_num

end JustCheckin
