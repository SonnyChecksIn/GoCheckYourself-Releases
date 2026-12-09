                                          
                                                                
                                                                           
                                                                                 
import JustCheckin.TensorDuhamel
import JustCheckin.PolynomialIdentity
import JustCheckin.AxialReuse
import JustCheckin.Examples
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology ContDiff
namespace JustCheckin.A2
attribute [local instance] Classical.propDecidable

def phase (k : Frequency) (x : Coords) : ℝ := 2 * Real.pi * ∑ j, (k j : ℝ) * x j
def character (k : Frequency) (x : Coords) : ℂ := Complex.exp ((phase k x : ℂ) * Complex.I)
def term (u : H3Vec) (k : Frequency) (x : Coords) : CSpace := character k x • physicalCoefficient u k
def reconstruct (u : H3Vec) (x : Coords) : CSpace := ∑' k, term u k x
def realField (u : H3Vec) (x : Coords) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => (reconstruct u x j).re)
def cube : Set Coords := Icc 0 1
def cubeMeasure : Measure Coords := volume.restrict cube
def coefficient (F : Coords → CSpace) (k : Frequency) : CSpace :=
  ∫ x in cube, character (-k) x • F x
def rapid (u : H3Vec) : Prop := ∀ m : ℕ, Summable (fun k => lambda k ^ m * ‖physicalCoefficient u k‖)
def multiplier (a : Fin 3 → ℕ) (k : Frequency) : ℂ :=
  ∏ j, ((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)) ^ a j
def derivativeSeries (u : H3Vec) (a : Fin 3 → ℕ) (x : Coords) : CSpace :=
  ∑' k, (character k x * multiplier a k) • physicalCoefficient u k
def order (a : Fin 3 → Fin 4) : ℕ := ∑ j, (a j : ℕ)
def multiWeight (a : Fin 3 → Fin 4) : ℕ :=
  Nat.factorial 3 / (Nat.factorial (3 - order a) * ∏ j, Nat.factorial (a j : ℕ))
def physicalH3Sq (u : H3Vec) : ℝ :=
  ∑ a : Fin 3 → Fin 4, if order a ≤ 3 then
    (multiWeight a : ℝ) * ∫ x in cube, ‖derivativeSeries u (fun j => (a j : ℕ)) x‖^2 else 0
def wordDerivative : List (Fin 3) → (Coords → ℂ) → Coords → ℂ
  | [], f => f
  | j :: js, f => fun x => fderiv ℝ (wordDerivative js f) x (Pi.single j 1)
def periodicScalar (f : Coords → ℂ) : Prop := ∀ x j, f (x + Pi.single j 1) = f x
def WeakH3 (u : H3Vec) : Prop :=
  ∀ js : List (Fin 3), js.length ≤ 3 → ∃ g : Lp CSpace 2 cubeMeasure,
    ∀ φ : Coords → ℂ, ContDiff ℝ ∞ φ → periodicScalar φ →
      (∫ x in cube, wordDerivative js φ x • reconstruct u x) =
        ((-1 : ℂ) ^ js.length) • ∫ x in cube, φ x • g x

                                                                        
theorem character_properties (k : Frequency) :
    (∀ x, ‖character k x‖ = 1) ∧ Continuous (character k) := by
  constructor
  · intro x
    simp [character, Complex.norm_exp]
  · unfold character phase
    fun_prop


                                                                         
theorem character_periodic (k : Frequency) (x : Coords) (j : Fin 3) :
    character k (x + Pi.single j 1) = character k x := by
  have hp : phase k (x + Pi.single j 1) = phase k x + 2 * Real.pi * (k j : ℝ) := by
    unfold phase
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp [Pi.single_apply, mul_ite]
    <;> ring
  unfold character
  rw [hp]
  push_cast
  rw [add_mul, Complex.exp_add]
  have he : Complex.exp (2 * (Real.pi : ℂ) * (k j : ℂ) * Complex.I) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (k j) using 1 <;> congr 1 <;> push_cast <;> ring
  rw [he, mul_one]


                                                                               
theorem reconstruction_summable (u : H3Vec) :
    (∀ x, Summable (fun k => term u k x)) ∧
    (∀ x, ‖reconstruct u x‖ ≤ 2 * ‖u‖) ∧
    (u 0 = 0 → ∀ x, ‖reconstruct u x‖ ≤ ‖u‖) := by
  have hAll : (∑' k, ‖physicalCoefficient u k‖) ≤ 2 * ‖u‖ := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have hw : Summable (fun k : Frequency => (1 / lambda k ^ 3)^2) := by
      apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ WeightKernel.B_hasSum.summable
      intro k
      convert WeightKernel.kernel_majorant k using 1 <;> ring
    have hwb : (∑' k : Frequency, (1 / lambda k ^ 3)^2) ≤ (2 : ℝ)^2 := by
      apply (hw.tsum_le_tsum (fun k => by convert WeightKernel.kernel_majorant k using 1 <;> ring)
        WeightKernel.B_hasSum.summable).trans
      rw [WeightKernel.B_hasSum.tsum_eq]
      norm_num
    have hm : Memℓp (fun k : Frequency => 1 / lambda k ^ 3) 2 := by
      apply (memℓp_gen_iff hp).2
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hw
    let a : ShiftedProduct.R2 := ⟨fun k => 1 / lambda k ^ 3, hm⟩
    let b : ShiftedProduct.R2 := ⟨fun k => ‖u k‖, (lp.memℓp u).norm⟩
    have ha : ‖a‖ ≤ 2 := by
      apply lp.norm_le_of_tsum_le hp (by norm_num)
      simpa only [a, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hwb
    have hb : ‖b‖ ≤ ‖u‖ := lp.norm_mono (by norm_num) (by intro k; simp [b])
    have he (k : Frequency) : ‖physicalCoefficient u k‖ = ‖a k‖ * ‖b k‖ := by
      have hl := lambda_pos k
      simp [physicalCoefficient, a, b, norm_smul, Complex.norm_real, one_div]
    simp_rw [he]
    exact (lp.tsum_mul_le_mul_norm' (by simpa using Real.HolderConjugate.two_two) a b).trans
      (mul_le_mul ha hb (norm_nonneg _) (by norm_num))
  have he (k : Frequency) (x : Coords) : ‖term u k x‖ = ‖physicalCoefficient u k‖ := by
    simp only [term, norm_smul, (character_properties k).1 x, one_mul]
  have hsum (x : Coords) : Summable (fun k => ‖term u k x‖) := by
    simpa only [he] using ShiftedProduct.all_coefficients_summable u
  have hn (x : Coords) : ‖reconstruct u x‖ ≤ ∑' k, ‖physicalCoefficient u k‖ := by
    calc
      _ ≤ ∑' k, ‖term u k x‖ := norm_tsum_le_tsum_norm (hsum x)
      _ = _ := tsum_congr (fun k => he k x)
  refine ⟨fun x => (hsum x).of_norm, fun x => (hn x).trans hAll, ?_⟩
  intro h0 x
  exact (hn x).trans (A1.coefficient_l1 u h0).2


                                                                                
theorem reconstruction_continuous (u : H3Vec) : Continuous (reconstruct u) := by
  unfold reconstruct
  apply continuous_tsum (f := fun k x => term u k x)
    (fun k => by
      unfold term
      exact (character_properties k).2.smul (continuous_const : Continuous (fun _ : Coords => physicalCoefficient u k)))
    (ShiftedProduct.all_coefficients_summable u)
  intro k x
  rw [term, norm_smul, (character_properties k).1 x, one_mul]


                                                                                        
theorem reconstruction_periodic (u : H3Vec) (x : Coords) (j : Fin 3) :
    reconstruct u (x + Pi.single j 1) = reconstruct u x := by
  unfold reconstruct
  apply tsum_congr
  intro k
  rw [term, term, character_periodic]


                                                                          
theorem reconstruction_real (u : H3Vec) (hu : GoodCoefficients u) :
    ∀ x j, star (reconstruct u x j) = reconstruct u x j := by
  have hp (k : Frequency) (x : Coords) : character (-k) x = star (character k x) := by
    have he : phase (-k) x = -phase k x := by simp [phase, neg_mul, Finset.sum_neg_distrib]
    unfold character
    rw [he]
    change Complex.exp ((-phase k x : ℝ) * Complex.I) = (starRingEnd ℂ) (Complex.exp ((phase k x : ℂ)*Complex.I))
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hreal (k : Frequency) (j : Fin 3) : physicalCoefficient u (-k) j = star (physicalCoefficient u k j) := by
    change (((lambda (-k)^3 : ℝ) : ℂ)⁻¹) * u (-k) j = star ((((lambda k^3 : ℝ) : ℂ)⁻¹) * u k j)
    rw [lambda_neg, hu.2.1 k j]
    simp [star_mul, mul_comm]
  have heval (x : Coords) (j : Fin 3) : reconstruct u x j = ∑' k, character k x * physicalCoefficient u k j := by
    have h := (EuclideanSpace.proj j).map_tsum ((reconstruction_summable u).1 x)
    change (∑' k, term u k x) j = ∑' k, term u k x j at h
    simpa only [reconstruct, term, PiLp.smul_apply, smul_eq_mul] using h
  intro x j
  rw [heval]
  let e : Frequency ≃ Frequency :=
    { toFun := fun k => -k
      invFun := fun k => -k
      left_inv := by intro k; simp
      right_inv := by intro k; simp }
  calc
    star (∑' k, character k x * physicalCoefficient u k j) = ∑' k, star (character k x * physicalCoefficient u k j) := tsum_star
    _ = ∑' k, character (-k) x * physicalCoefficient u (-k) j := by
      apply tsum_congr
      intro k
      rw [hp, hreal]
      simp [star_mul, mul_comm]
    _ = ∑' k, character k x * physicalCoefficient u k j := by
      have hneg (k : Frequency) : e k = -k := rfl
      have hh := e.tsum_eq (fun k : Frequency => character k x * physicalCoefficient u k j)
      simpa only [hneg] using hh


local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 3)
def quotientPoint (x : Coords) : Torus := fun j => (x j : UnitAddCircle)

def scalarCoefficient (F : Coords → ℂ) (k : Frequency) : ℂ :=
  ∫ x in A2.cube, A2.character (-k) x * F x

def periodicVector (F : Coords → CSpace) : Prop :=
  ∀ x j, F (x + Pi.single j 1) = F x


                                                               
theorem mathlib_character_eq (k : Frequency) (x : Coords) :
    UnitAddTorus.mFourier k (quotientPoint x) = A2.character k x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, quotientPoint,
    fourier_coe_apply, div_one]
  rw [← Complex.exp_sum]
  unfold A2.character A2.phase
  congr 1
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

                                                                                            
theorem torus_cube_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Torus → E) :
    (∫ t : Torus, F t) = ∫ x in A2.cube, F (quotientPoint x) := by
  have h := UnitAddTorus.integral_preimage F (0 : Coords)
  simp only [Pi.zero_apply, zero_add] at h
  have hb : (∫ x : Coords in {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
      F (quotientPoint x)) = ∫ x in A2.cube, F (quotientPoint x) := by
    unfold A2.cube
    rw [volume_pi]
    simpa only [Set.pi, Set.mem_univ, forall_const, Pi.zero_apply, Pi.one_apply] using
      (setIntegral_congr_set (f := fun x : Coords => F (quotientPoint x))
        (Measure.univ_pi_Ioc_ae_eq_Icc
          (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (f := (0 : Coords)) (g := 1)))
  exact h.trans hb

                                                         
theorem character_orthogonality (k l : Frequency) :
    (∫ x in A2.cube, A2.character (-k) x * A2.character l x) =
      if k = l then (1 : ℂ) else 0 := by
  have h := orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin 3)) k l
  have ht : (∫ t : Torus,
      UnitAddTorus.mFourier (-k) t * UnitAddTorus.mFourier l t) =
      if k = l then (1 : ℂ) else 0 := by
    simpa only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg, mul_comm] using h
  rw [torus_cube_integral] at ht
  simpa only [mathlib_character_eq] using ht

                                                                                                
theorem scalar_cell_parseval (F : Coords → ℂ) (hF : Continuous F) :
    (∫ x in A2.cube, ‖F x‖^2) = ∑' k, ‖scalarCoefficient F k‖^2 := by
  classical
  let e := UnitAddTorus.measurableEquivPiIoc (0 : Coords)
  let rep : Torus → Coords := fun t => (e t).val
  have hrep (x : Coords) (hx : ∀ j, x j ∈ Ioc (0 : ℝ) 1) :
      rep (quotientPoint x) = x := by
    let y : {x : Coords // ∀ j, x j ∈ Ioc ((0 : Coords) j) ((0 : Coords) j + 1)} :=
      ⟨x, by simpa only [Pi.zero_apply, zero_add] using hx⟩
    exact congrArg Subtype.val (e.apply_symm_apply y)
  have hquot (t : Torus) : quotientPoint (rep t) = t := by
    exact e.symm_apply_apply t
  have hmem (t : Torus) : rep t ∈ A2.cube := by
    constructor
    · intro j
      exact (show (0 : ℝ) < rep t j from (e t).property j |>.1).le
    · intro j
      simpa only [Pi.zero_apply, Pi.one_apply, zero_add] using ((e t).property j).2
  have pull (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Coords → E) : (∫ t : Torus, f (rep t)) = ∫ x in A2.cube, f x := by
    have h := UnitAddTorus.integral_preimage (fun t : Torus => f (rep t)) (0 : Coords)
    simp only [Pi.zero_apply, zero_add] at h
    have hi : (∫ x : Coords in {x | ∀ j, x j ∈ Ioc (0 : ℝ) 1},
        f (rep (quotientPoint x))) = ∫ x : Coords in {x | ∀ j, x j ∈ Ioc (0 : ℝ) 1}, f x := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
      intro x hx
      change f (rep (quotientPoint x)) = f x
      rw [hrep x hx]
    have hb : (∫ x : Coords in {x | ∀ j, x j ∈ Ioc (0 : ℝ) 1}, f x) =
        ∫ x in A2.cube, f x := by
      unfold A2.cube
      rw [volume_pi]
      simpa only [Set.pi, Set.mem_univ, forall_const, Pi.zero_apply, Pi.one_apply] using
        (setIntegral_congr_set (f := f)
          (Measure.univ_pi_Ioc_ae_eq_Icc
            (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (f := (0 : Coords)) (g := 1)))
    exact h.trans (hi.trans hb)
  let G : Torus → ℂ := fun t => F (rep t)
  have hm : Measurable rep := measurable_subtype_coe.comp e.measurable
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hF.norm.continuousOn
  have hLp : MemLp G 2 (volume : Measure Torus) := by
    apply MemLp.of_bound (hF.measurable.comp hm).aestronglyMeasurable C
    exact Filter.Eventually.of_forall (fun t => hC (Set.mem_image_of_mem (fun x => ‖F x‖) (hmem t)))
  let v : Lp ℂ 2 (volume : Measure Torus) := hLp.toLp G
  have hv : v =ᵐ[(volume : Measure Torus)] G := hLp.coeFn_toLp
  have hcoeff (k : Frequency) : UnitAddTorus.mFourierCoeff v k = scalarCoefficient F k := by
    change (∫ t : Torus, UnitAddTorus.mFourier (-k) t • v t) = scalarCoefficient F k
    calc
      (∫ t : Torus, UnitAddTorus.mFourier (-k) t • v t) =
          ∫ t : Torus, A2.character (-k) (rep t) * F (rep t) := by
        apply integral_congr_ae
        filter_upwards [hv] with t ht
        rw [ht, ← mathlib_character_eq (-k) (rep t), hquot]
        rfl
      _ = scalarCoefficient F k := pull ℂ (fun x => A2.character (-k) x * F x)
  calc
    (∫ x in A2.cube, ‖F x‖^2) = ∫ t : Torus, ‖G t‖^2 :=
      (pull ℝ (fun x => ‖F x‖^2)).symm
    _ = ∫ t : Torus, ‖v t‖^2 := integral_congr_ae (hv.symm.fun_comp (fun z => ‖z‖^2))
    _ = ∑' k, ‖UnitAddTorus.mFourierCoeff v k‖^2 :=
      (UnitAddTorus.hasSum_sq_mFourierCoeff v).tsum_eq.symm
    _ = ∑' k, ‖scalarCoefficient F k‖^2 := by simp_rw [hcoeff]


                                                                                 
theorem coefficient_recovery (u : H3Vec) (k : Frequency) :
    coefficient (reconstruct u) k = physicalCoefficient u k := by
  classical
  let F (l : Frequency) (x : Coords) : CSpace :=
    (character (-k) x * character l x) • physicalCoefficient u l
  have hm : (volume : Measure Coords).real cube = 1 := by
    simp [Measure.real, cube, Real.volume_Icc_pi]
  have hc (l : Frequency) : Continuous (F l) := by
    exact ((character_properties (-k)).2.mul (character_properties l).2).smul continuous_const
  have hi (l : Frequency) : Integrable (F l) (volume.restrict cube) :=
    (hc l).integrableOn_Icc
  have hn (l : Frequency) :
      (∫ x in cube, ‖F l x‖) = ‖physicalCoefficient u l‖ := by
    have hp (x : Coords) : ‖F l x‖ = ‖physicalCoefficient u l‖ := by
      simp [F, norm_smul, norm_mul, (character_properties (-k)).1 x,
        (character_properties l).1 x]
    simp_rw [hp]
    rw [setIntegral_const]
    simp [hm]
  have hs : Summable (fun l : Frequency => ∫ x in cube, ‖F l x‖) := by
    simpa only [hn] using ShiftedProduct.all_coefficients_summable u
  have hp (x : Coords) :
      character (-k) x • reconstruct u x = ∑' l, F l x := by
    change character (-k) x • (∑' l, term u l x) = _
    rw [← ((reconstruction_summable u).1 x).tsum_const_smul]
    apply tsum_congr
    intro l
    simp only [F, term, smul_smul]
  have hs1 (l : Frequency) :
      (∫ x in cube, F l x) = if l = k then physicalCoefficient u k else 0 := by
    change (∫ x in cube, (character (-k) x * character l x) • physicalCoefficient u l) = _
    rw [integral_smul_const, character_orthogonality]
    by_cases h : l = k
    · subst l
      simp
    · simp [h, Ne.symm h]
  calc
    coefficient (reconstruct u) k = ∫ x in cube, ∑' l, F l x := by
      unfold coefficient
      exact integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = ∑' l, ∫ x in cube, F l x :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = physicalCoefficient u k := by
      simp_rw [hs1]
      simp

                                                                         
theorem cell_parseval (u : H3Vec) :
    (∫ x in cube, ‖reconstruct u x‖^2) = ∑' k, ‖physicalCoefficient u k‖^2 := by
  classical
  have hc (j : Fin 3) : Continuous (fun x : Coords => reconstruct u x j) :=
    (EuclideanSpace.proj j).continuous.comp (reconstruction_continuous u)
  have hcoeff (j : Fin 3) (k : Frequency) :
      scalarCoefficient (fun x => reconstruct u x j) k = physicalCoefficient u k j := by
    have hi : IntegrableOn (fun x : Coords => character (-k) x • reconstruct u x) cube :=
      ((character_properties (-k)).2.smul (reconstruction_continuous u)).integrableOn_Icc
    have h := (EuclideanSpace.proj j).integral_comp_comm hi
    change (∫ x in cube, (character (-k) x • reconstruct u x) j) =
      (∫ x in cube, character (-k) x • reconstruct u x) j at h
    change (∫ x in cube, character (-k) x * reconstruct u x j) = _
    rw [show (∫ x in cube, character (-k) x * reconstruct u x j) =
      (coefficient (reconstruct u) k) j from h, coefficient_recovery]
  have hi (j : Fin 3) : IntegrableOn (fun x : Coords => ‖reconstruct u x j‖^2) cube :=
    ((hc j).norm.pow 2).integrableOn_Icc
  have hs (j : Fin 3) : Summable (fun k : Frequency => ‖physicalCoefficient u k j‖^2) := by
    apply ((ShiftedProduct.all_coefficients_summable u).mul_left ‖u‖).of_nonneg_of_le
      (fun _ => sq_nonneg _) 
    intro k
    have h1 := PiLp.norm_apply_le (physicalCoefficient u k) j
    have h2 : ‖physicalCoefficient u k‖ ≤ ‖u‖ := ShiftedProduct.phys_norm_le u k
    have h3 := mul_nonneg (sub_nonneg.mpr h2) (norm_nonneg (physicalCoefficient u k))
    nlinarith [norm_nonneg (physicalCoefficient u k j), norm_nonneg (physicalCoefficient u k)]
  have hp (j : Fin 3) :
      (∫ x in cube, ‖reconstruct u x j‖^2) = ∑' k, ‖physicalCoefficient u k j‖^2 := by
    simpa only [hcoeff] using scalar_cell_parseval (fun x => reconstruct u x j) (hc j)
  have hn (v : CSpace) : ‖v‖^2 = ‖v 0‖^2 + (‖v 1‖^2 + ‖v 2‖^2) := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp_rw [hn]
  have hab := integral_add (hi 0) ((hi 1).add (hi 2))
  have hbc := integral_add (hi 1) (hi 2)
  simp only [Pi.add_apply] at hab hbc
  rw [hab, hbc]
  rw [hp 0, hp 1, hp 2, ← (hs 1).tsum_add (hs 2),
    ← (hs 0).tsum_add ((hs 1).add (hs 2))]

                                                                                   
theorem derivative_dictionary (u : H3Vec) (hu : rapid u) (a : Fin 3 → ℕ) (j : Fin 3) (x : Coords) :
    HasDerivAt (fun r : ℝ => derivativeSeries u a (x + r • Pi.single j 1))
      (derivativeSeries u (Function.update a j (a j + 1)) x) 0 := by
  classical
  let omega (k : Frequency) (i : Fin 3) : ℂ :=
    (2 * Real.pi : ℂ) * Complex.I * (k i : ℂ)
  have homega (k : Frequency) (i : Fin 3) : ‖omega k i‖ ≤ lambda k := by
    have h := PiLp.norm_apply_le (A1Symbol.lifted k) i.succ
    rw [A1Symbol.lifted_norm] at h
    fin_cases i <;>
      simpa [omega, A1Symbol.lifted, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h
  have hmult (b : Fin 3 → ℕ) (k : Frequency) :
      ‖multiplier b k‖ ≤ lambda k ^ (∑ i, b i) := by
    change ‖∏ i, omega k i ^ b i‖ ≤ _
    rw [norm_prod]
    calc
      (∏ i, ‖omega k i ^ b i‖) = ∏ i, ‖omega k i‖ ^ b i := by simp only [norm_pow]
      _ ≤ ∏ i : Fin 3, lambda k ^ b i :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (homega k i) (b i))
      _ = lambda k ^ (∑ i, b i) := by
        simp [Fin.prod_univ_succ, Fin.sum_univ_succ, pow_add]
        <;> ring
  have hupdate (k : Frequency) :
      multiplier (Function.update a j (a j + 1)) k = multiplier a k * omega k j := by
    fin_cases j <;>
      simp [multiplier, omega, Fin.prod_univ_succ, Function.update, pow_succ]
      <;> ring
  have hphase (k : Frequency) (s : ℝ) :
      phase k (x + s • Pi.single j 1) = phase k x + 2 * Real.pi * (k j : ℝ) * s := by
    unfold phase
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    simp [Pi.single_apply, mul_ite]
    <;> ring
  have he (k : Frequency) (s : ℝ) :
      character k (x + s • Pi.single j 1) =
        Complex.exp (((phase k x : ℝ) : ℂ) * Complex.I + (s : ℂ) * omega k j) := by
    unfold character
    rw [hphase]
    congr 1
    dsimp only [omega]
    push_cast
    ring
  have hchar (k : Frequency) (r : ℝ) :
      HasDerivAt (fun s : ℝ => character k (x + s • Pi.single j 1))
        (character k (x + r • Pi.single j 1) * omega k j) r := by
    have hr : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) r := by
      have h := Complex.ofRealCLM.hasDerivAt (x := r)
      change HasDerivAt (fun s : ℝ => (s : ℂ)) ((1 : ℝ) : ℂ) r at h
      simpa only [Complex.ofReal_one] using h
    have hh := ((hasDerivAt_const (x := r) (c := (((phase k x : ℝ) : ℂ) * Complex.I))).add
      (hr.mul_const (omega k j))).cexp
    simpa only [Pi.add_apply, zero_add, one_mul, ← he] using hh
  let G (k : Frequency) (r : ℝ) : CSpace :=
    (character k (x + r • Pi.single j 1) * multiplier a k) • physicalCoefficient u k
  let G' (k : Frequency) (r : ℝ) : CSpace :=
    (character k (x + r • Pi.single j 1) *
      multiplier (Function.update a j (a j + 1)) k) • physicalCoefficient u k
  have hd (k : Frequency) (r : ℝ) : HasDerivAt (G k) (G' k r) r := by
    have hh := ((hchar k r).mul_const (multiplier a k)).smul_const (physicalCoefficient u k)
    convert hh using 1
    dsimp only [G']
    rw [hupdate]
    congr 1
    ring
  have hmajor (b : Fin 3 → ℕ) (k : Frequency) (r : ℝ) :
      ‖(character k (x + r • Pi.single j 1) * multiplier b k) • physicalCoefficient u k‖ ≤
        lambda k ^ (∑ i, b i) * ‖physicalCoefficient u k‖ := by
    rw [norm_smul, norm_mul, (character_properties k).1, one_mul]
    exact mul_le_mul_of_nonneg_right (hmult b k) (norm_nonneg _)
  have hstart : Summable (fun k : Frequency => G k 0) :=
    (hu (∑ i, a i)).of_norm_bounded (fun k => hmajor a k 0)
  have hdBound (k : Frequency) (r : ℝ) :
      ‖G' k r‖ ≤ lambda k ^ (∑ i, (Function.update a j (a j + 1)) i) *
        ‖physicalCoefficient u k‖ :=
    hmajor (Function.update a j (a j + 1)) k r
  have hh := hasDerivAt_tsum (hu (∑ i, (Function.update a j (a j + 1)) i))
    hd hdBound hstart (0 : ℝ)
  simpa only [G, G', derivativeSeries, zero_smul, add_zero] using hh

                                                                                    
theorem reconstruction_smooth (u : H3Vec) (hu : rapid u) : ContDiff ℝ ∞ (reconstruct u) := by
  classical
  let Lk (k : Frequency) : Coords →L[ℝ] ℝ :=
    (2 * Real.pi) • ∑ i : Fin 3, (k i : ℝ) • ContinuousLinearMap.proj i
  have hLval (k : Frequency) (x : Coords) :
      Lk k x = ∑ i, (2 * Real.pi * (k i : ℝ)) * x i := by
    simp only [Lk, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hphase (k : Frequency) (x : Coords) : Lk k x = phase k x := by
    rw [hLval]
    unfold phase
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hfreq (k : Frequency) (i : Fin 3) :
      ‖2 * Real.pi * (k i : ℝ)‖ ≤ lambda k := by
    have h := PiLp.norm_apply_le (A1Symbol.lifted k) i.succ
    rw [A1Symbol.lifted_norm] at h
    fin_cases i <;> simpa [A1Symbol.lifted] using h
  have hLnorm (k : Frequency) : ‖Lk k‖ ≤ 3 * lambda k := by
    apply ContinuousLinearMap.opNorm_le_bound (Lk k) (mul_nonneg (by norm_num) (lambda_pos k).le)
    intro x
    rw [hLval]
    calc
      ‖∑ i : Fin 3, (2 * Real.pi * (k i : ℝ)) * x i‖ ≤
          ∑ i : Fin 3, ‖(2 * Real.pi * (k i : ℝ)) * x i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, lambda k * ‖x‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul (hfreq k i) (norm_le_pi_norm x i) (norm_nonneg _) (lambda_pos k).le
      _ = (3 * lambda k) * ‖x‖ := by simp; ring
  have series (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
      (hQb : ∀ n y, ‖iteratedFDeriv ℝ n Q y‖ ≤ 1)
      (v : Frequency → CSpace)
      (hv : ∀ n : ℕ, Summable (fun k => lambda k ^ n * ‖v k‖)) :
      ContDiff ℝ ∞ (fun x : Coords => ∑' k, Q (Lk k x) • v k) := by
    apply contDiff_tsum (fun k => (hQ.comp (Lk k).contDiff).smul contDiff_const)
      (fun n hn => (hv n).mul_left ((3 : ℝ)^n))
    intro n k x hn
    have hscalar : ‖iteratedFDeriv ℝ n (fun y => Q (Lk k y)) x‖ ≤
        (3 * lambda k)^n := by
      change ‖iteratedFDeriv ℝ n (Q ∘ Lk k) x‖ ≤ _
      rw [(Lk k).iteratedFDeriv_comp_right hQ x (by simp)]
      have hb := (iteratedFDeriv ℝ n Q (Lk k x)).norm_compContinuousLinearMap_le
        (fun _ : Fin n => Lk k)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
      exact hb.trans (mul_le_mul (hQb n (Lk k x))
        (pow_le_pow_left₀ (norm_nonneg _) (hLnorm k) n)
        (pow_nonneg (norm_nonneg _) _) (by norm_num)) |>.trans_eq (one_mul _)
    have hqc : ContDiffAt ℝ n (fun y : Coords => Q (Lk k y)) x :=
      ((hQ.comp (Lk k).contDiff).of_le (by simp)).contDiffAt
    change ‖iteratedFDeriv ℝ n (fun y => Q (Lk k y) • v k) x‖ ≤ _
    rw [iteratedFDeriv_smul_const_apply hqc]
    have hb := ((ContinuousLinearMap.id ℝ ℝ).smulRight (v k)).norm_compContinuousMultilinearMap_le
      (iteratedFDeriv ℝ n (fun y : Coords => Q (Lk k y)) x)
    simp only [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul] at hb
    calc
      _ ≤ ‖v k‖ * ‖iteratedFDeriv ℝ n (fun y : Coords => Q (Lk k y)) x‖ := hb
      _ ≤ ‖v k‖ * (3 * lambda k)^n := mul_le_mul_of_nonneg_left hscalar (norm_nonneg _)
      _ = 3^n * (lambda k^n * ‖v k‖) := by rw [mul_pow]; ring
  have hcos : ContDiff ℝ ∞ (fun x : Coords =>
      ∑' k, Real.cos (Lk k x) • physicalCoefficient u k) :=
    series Real.cos Real.contDiff_cos
      (fun n y => by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        Real.abs_iteratedDeriv_cos_le_one n y)
      (physicalCoefficient u) hu
  have hvI (n : ℕ) : Summable (fun k => lambda k^n * ‖Complex.I • physicalCoefficient u k‖) := by
    simpa only [norm_smul, Complex.norm_I, one_mul] using hu n
  have hsin : ContDiff ℝ ∞ (fun x : Coords =>
      ∑' k, Real.sin (Lk k x) • (Complex.I • physicalCoefficient u k)) :=
    series Real.sin Real.contDiff_sin
      (fun n y => by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        Real.abs_iteratedDeriv_sin_le_one n y)
      (fun k => Complex.I • physicalCoefficient u k) hvI
  have hsCos (x : Coords) : Summable (fun k => Real.cos (Lk k x) • physicalCoefficient u k) := by
    apply (ShiftedProduct.all_coefficients_summable u).of_norm_bounded
    intro k
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hsSin (x : Coords) : Summable (fun k => Real.sin (Lk k x) • (Complex.I • physicalCoefficient u k)) := by
    apply (ShiftedProduct.all_coefficients_summable u).of_norm_bounded
    intro k
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have heq : reconstruct u = fun x : Coords =>
      (∑' k, Real.cos (Lk k x) • physicalCoefficient u k) +
        ∑' k, Real.sin (Lk k x) • (Complex.I • physicalCoefficient u k) := by
    funext x
    rw [← (hsCos x).tsum_add (hsSin x)]
    unfold reconstruct
    apply tsum_congr
    intro k
    unfold term character
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hphase k x]
    rw [← IsScalarTower.algebraMap_smul ℂ (Real.cos (Lk k x)) (physicalCoefficient u k),
      ← IsScalarTower.algebraMap_smul ℂ (Real.sin (Lk k x)) (Complex.I • physicalCoefficient u k)]
    rw [← mul_smul, ← add_smul]
    simp only [Complex.coe_algebraMap]
  rw [heq]
  exact hcos.add hsin

                                                                                        
theorem physical_h3_dictionary (u : H3Vec) (hu : rapid u) : physicalH3Sq u = ‖u‖^2 := by
  classical
  let omega (k : Frequency) (i : Fin 3) : ℂ :=
    (2 * Real.pi : ℂ) * Complex.I * (k i : ℂ)
  have homega (k : Frequency) (i : Fin 3) : ‖omega k i‖ ≤ lambda k := by
    have h := PiLp.norm_apply_le (A1Symbol.lifted k) i.succ
    rw [A1Symbol.lifted_norm] at h
    fin_cases i <;>
      simpa [omega, A1Symbol.lifted, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h
  have hmult (b : Fin 3 → ℕ) (k : Frequency) :
      ‖multiplier b k‖ ≤ lambda k ^ (∑ i, b i) := by
    change ‖∏ i, omega k i ^ b i‖ ≤ _
    rw [norm_prod]
    calc
      (∏ i, ‖omega k i ^ b i‖) = ∏ i, ‖omega k i‖ ^ b i := by simp only [norm_pow]
      _ ≤ ∏ i : Fin 3, lambda k ^ b i :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (homega k i) (b i))
      _ = lambda k ^ (∑ i, b i) := by
        simp [Fin.prod_univ_succ, Fin.sum_univ_succ, pow_add]
        <;> ring
  have hSeries (b : Fin 3 → ℕ) :
      (∫ x in cube, ‖derivativeSeries u b x‖^2) =
          ∑' k, ‖multiplier b k‖^2 * ‖physicalCoefficient u k‖^2
      ∧ Summable (fun k => ‖multiplier b k‖^2 * ‖physicalCoefficient u k‖^2) := by
    let vseq : Frequency → CSpace := fun k => multiplier b k • u k
    have hsNorm : Summable (fun k => ‖vseq k‖) := by
      apply (hu ((∑ i, b i) + 3)).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro k
      change ‖multiplier b k • u k‖ ≤ _
      rw [norm_smul, ← ShiftedProduct.phys_norm_cancel u k]
      change ‖multiplier b k‖ * (lambda k^3 * ‖physicalCoefficient u k‖) ≤ _
      calc
        _ ≤ lambda k^(∑ i, b i) * (lambda k^3 * ‖physicalCoefficient u k‖) :=
          mul_le_mul_of_nonneg_right (hmult b k) (mul_nonneg (pow_nonneg (lambda_pos k).le 3) (norm_nonneg _))
        _ = lambda k^((∑ i, b i)+3) * ‖physicalCoefficient u k‖ := by rw [pow_add]; ring
    have hv1 : Memℓp vseq 1 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)]
      simpa only [ENNReal.toReal_one, Real.rpow_one] using hsNorm
    let v : H3Vec := ⟨vseq, hv1.of_exponent_ge (by norm_num)⟩
    have hcoeff (k : Frequency) :
        physicalCoefficient v k = multiplier b k • physicalCoefficient u k := by
      change (((lambda k^3 : ℝ) : ℂ)⁻¹) • (multiplier b k • u k) =
        multiplier b k • ((((lambda k^3 : ℝ) : ℂ)⁻¹) • u k)
      rw [smul_comm]
    have hrec : reconstruct v = derivativeSeries u b := by
      funext x
      unfold reconstruct derivativeSeries
      apply tsum_congr
      intro k
      change character k x • physicalCoefficient v k =
        (character k x * multiplier b k) • physicalCoefficient u k
      rw [hcoeff, mul_smul]
    constructor
    · simpa only [hrec, hcoeff, norm_smul, mul_pow] using cell_parseval v
    · have hs : Summable (fun k => ‖physicalCoefficient v k‖^2) := by
        apply ((ShiftedProduct.all_coefficients_summable v).mul_left ‖v‖).of_nonneg_of_le
          (fun _ => sq_nonneg _)
        intro k
        have hb : ‖physicalCoefficient v k‖ ≤ ‖v‖ := ShiftedProduct.phys_norm_le v k
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg (physicalCoefficient v k))]
      simpa only [hcoeff, norm_smul, mul_pow] using hs
  have poly (q : Fin 3 → ℝ) :
      (∑ a : Fin 3 → Fin 4, if order a ≤ 3 then
        (multiWeight a : ℝ) * ∏ i : Fin 3, (q i) ^ (2 * (a i : ℕ)) else 0) =
      (1 + (q 0)^2 + (q 1)^2 + (q 2)^2)^3 := by
    exact PolynomialIdentity.identity q
  have hWeight (k : Frequency) :
      (∑ a : Fin 3 → Fin 4, if order a ≤ 3 then
        (multiWeight a : ℝ) * ‖multiplier (fun i => (a i : ℕ)) k‖^2 else 0) =
          lambda k^6 := by
    have hm (a : Fin 3 → Fin 4) :
        ‖multiplier (fun i => (a i : ℕ)) k‖^2 =
          ∏ i : Fin 3, ‖omega k i‖^(2 * (a i : ℕ)) := by
      simp [multiplier, omega, Fin.prod_univ_succ, norm_mul, norm_pow, mul_pow,
        pow_mul, Nat.mul_comm]
      <;> ring
    simp_rw [hm]
    rw [poly]
    have hw (i : Fin 3) : ‖omega k i‖^2 = 4 * Real.pi^2 * (k i : ℝ)^2 := by
      simp [omega, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      <;> ring_nf
      <;> simp
    have hl := Real.sq_sqrt (show 0 ≤ 1 + 4 * Real.pi^2 * kSq k by
      have := kSq_nonneg k; positivity)
    change lambda k^2 = 1 + 4 * Real.pi^2 * kSq k at hl
    have heq : 1 + ‖omega k 0‖^2 + ‖omega k 1‖^2 + ‖omega k 2‖^2 = lambda k^2 := by
      rw [hw 0, hw 1, hw 2, hl]
      simp [kSq, Fin.sum_univ_succ]
      <;> ring
    rw [heq]
    ring
  let A (a : Fin 3 → Fin 4) (k : Frequency) : ℝ :=
    if order a ≤ 3 then (multiWeight a : ℝ) *
      (‖multiplier (fun i => (a i : ℕ)) k‖^2 * ‖physicalCoefficient u k‖^2) else 0
  have hsA (a : Fin 3 → Fin 4) : Summable (A a) := by
    by_cases ha : order a ≤ 3
    · simpa only [A, ha, ite_true] using
        (hSeries (fun i => (a i : ℕ))).2.mul_left (multiWeight a : ℝ)
    · simp only [A, ha, ite_false, summable_zero]
  have hterm (a : Fin 3 → Fin 4) :
      (if order a ≤ 3 then (multiWeight a : ℝ) *
        ∫ x in cube, ‖derivativeSeries u (fun i => (a i : ℕ)) x‖^2 else 0) =
      ∑' k, A a k := by
    by_cases ha : order a ≤ 3
    · simp only [A, ha, ite_true, (hSeries (fun i => (a i : ℕ))).1]
      exact ((hSeries (fun i => (a i : ℕ))).2.tsum_mul_left (multiWeight a : ℝ)).symm
    · simp only [A, ha, ite_false, tsum_zero]
  unfold physicalH3Sq
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun a _ => hsA a)]
  rw [(weighted_norm_identity u).2]
  apply tsum_congr
  intro k
  have heq : (∑ a : Fin 3 → Fin 4, A a k) =
      (∑ a : Fin 3 → Fin 4, if order a ≤ 3 then (multiWeight a : ℝ) *
        ‖multiplier (fun i => (a i : ℕ)) k‖^2 else 0) * ‖physicalCoefficient u k‖^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    dsimp only [A]
    split_ifs <;> ring
  rw [heq, hWeight]

                                                                                          
theorem reconstruction_joint :
    Continuous (fun z : H3Vec × Coords => reconstruct z.1 z.2) ∧
    (∀ u v x, reconstruct (u+v) x = reconstruct u x + reconstruct v x) ∧
    (∀ (c : ℂ) u x, reconstruct (c • u) x = c • reconstruct u x) := by
  have ha (u v : H3Vec) (k : Frequency) : physicalCoefficient (u+v) k = physicalCoefficient u k+physicalCoefficient v k := by
    change (((lambda k^3 : ℝ) : ℂ)⁻¹) • (u k+v k) = _
    simpa only [physicalCoefficient] using smul_add (((lambda k^3 : ℝ) : ℂ)⁻¹) (u k) (v k)
  have hs (c : ℂ) (u : H3Vec) (k : Frequency) : physicalCoefficient (c • u) k = c • physicalCoefficient u k := by
    change (((lambda k^3 : ℝ) : ℂ)⁻¹) • (c • u k) = c • ((((lambda k^3 : ℝ) : ℂ)⁻¹) • u k)
    rw [smul_comm]
  have hAdd (u v : H3Vec) (x : Coords) : reconstruct (u+v) x = reconstruct u x+reconstruct v x := by
    unfold reconstruct
    simp_rw [term, ha, smul_add]
    exact ((reconstruction_summable u).1 x).tsum_add ((reconstruction_summable v).1 x)
  have hSmul (c : ℂ) (u : H3Vec) (x : Coords) : reconstruct (c • u) x = c • reconstruct u x := by
    unfold reconstruct
    simp_rw [term, hs, smul_comm (character _ _) c]
    exact ((reconstruction_summable u).1 x).tsum_const_smul c
  have hSub (u v : H3Vec) (x : Coords) : reconstruct (u-v) x = reconstruct u x-reconstruct v x := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ v, hAdd, hSmul]
    simp [sub_eq_add_neg]
  refine ⟨?_, hAdd, hSmul⟩
  apply continuous_iff_continuousAt.mpr
  intro s
  have hsmall : Tendsto (fun z : H3Vec × Coords => reconstruct (z.1-s.1) z.2) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun z : H3Vec × Coords => 2 * ‖z.1-s.1‖) := by fun_prop
    have hz : Tendsto (fun z : H3Vec × Coords => 2 * ‖z.1-s.1‖) (𝓝 s) (𝓝 0) := by simpa using hc.continuousAt.tendsto (x := s)
    have hb : ∀ z : H3Vec × Coords, ‖reconstruct (z.1-s.1) z.2‖ ≤ 2 * ‖z.1-s.1‖ := by
      intro z
      exact (reconstruction_summable (z.1-s.1)).2.1 z.2
    exact squeeze_zero_norm' (Eventually.of_forall hb) hz
  have hother : Tendsto (fun z : H3Vec × Coords => reconstruct s.1 z.2-reconstruct s.1 s.2) (𝓝 s) (𝓝 0) := by
    have hh := (((reconstruction_continuous s.1).comp continuous_snd).continuousAt.tendsto (x := s)).sub
      (tendsto_const_nhds : Tendsto (fun _ : H3Vec × Coords => reconstruct s.1 s.2) (𝓝 s) (𝓝 (reconstruct s.1 s.2)))
    simpa using hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (hsmall.add hother).norm
  convert hh using 1
  · funext z
    congr 1
    rw [hSub]
    abel
  · simp


                                                                                        
theorem reconstruction_nontrivial : reconstruct exampleSequence (0 : Coords) ≠ 0 := by
  classical
  have hn : counterFrequency ≠ -counterFrequency := by
    intro he
    have hi := congrArg (fun k : Frequency => k 0) he
    norm_num [counterFrequency] at hi
  have hs : reconstruct exampleSequence (0 : Coords) =
      (2 : ℂ) • ((((lambda counterFrequency^3 : ℝ) : ℂ)⁻¹) • exampleAmplitude) := by
    unfold reconstruct
    rw [tsum_eq_sum (s := {counterFrequency, -counterFrequency}) (fun k hk => by
      have hnot : k ≠ counterFrequency ∧ k ≠ -counterFrequency := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hk
      rcases hnot with ⟨hp, hm⟩
      simp [term, physicalCoefficient, exampleSequence, lp.single_apply, Pi.single_apply, hp, hm, Ne.symm hp, Ne.symm hm])]
    simp [term, character, phase, physicalCoefficient, exampleSequence, lp.single_apply,
      Pi.single_apply, hn, Ne.symm hn, lambda_neg, two_smul]
  have hl : (((lambda counterFrequency^3 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt (pow_pos (lambda_pos counterFrequency) 3))
  intro hz
  rw [hs] at hz
  have he := congrArg (fun v : CSpace => v 0) hz
  have hnonzero : (2 : ℂ) * (((lambda counterFrequency^3 : ℝ) : ℂ)⁻¹ * 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero hl) (by norm_num))
  apply hnonzero
  simpa [exampleAmplitude] using he


                                                                                       
theorem physical_coefficient_derivative (F : Coords → CSpace)
    (hF : ContDiff ℝ ∞ F) (hpF : periodicVector F) (j : Fin 3) (k : Frequency) :
    A2.coefficient (fun x => fderiv ℝ F x (Pi.single j 1)) k =
      ((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)) • A2.coefficient F k := by
  classical
  let C : ℂ := (2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)
  have zeroIntegral (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
      (hpQ : periodicVector Q) :
      (∫ x in cube, fderiv ℝ Q x (Pi.single j 1)) = 0 := by
    have hdQ : Continuous (fun x : Coords => fderiv ℝ Q x (Pi.single j 1)) :=
      (hQ.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)
    have hiQ : IntegrableOn (fun x : Coords => fderiv ℝ Q x (Pi.single j 1)) cube :=
      hdQ.integrableOn_Icc
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro L
    rw [← L.integral_comp_comm hiQ]
    have hpL : ∀ x i, L (Q (x + Pi.single i 1)) = L (Q x) := by
      intro x i
      rw [hpQ x i]
    have h := JustCheckinRoadB0.coordinate_integration_by_parts
      (fun _ : Coords => (1 : ℝ)) (fun x => L (Q x))
      contDiff_const (L.contDiff.comp hQ) (by intros; rfl) hpL j
    have hder (x : Coords) :
        fderiv ℝ (fun y => L (Q y)) x (Pi.single j 1) =
          L (fderiv ℝ Q x (Pi.single j 1)) := by
      have hh := L.hasFDerivAt.comp x (hQ.differentiable (by norm_num) x).hasFDerivAt
      change HasFDerivAt (fun y => L (Q y)) _ x at hh
      rw [hh.fderiv]
      rfl
    simpa only [cube, one_mul, hder, fderiv_const_apply, ContinuousLinearMap.zero_apply,
      mul_zero, integral_zero, neg_zero] using h
  have hch : ContDiff ℝ ∞ (character (-k)) := by
    unfold character
    have hp : ContDiff ℝ ∞ (phase (-k)) := by unfold phase; fun_prop
    simpa only [Complex.ofRealCLM_apply, Function.comp_apply] using
      ((Complex.ofRealCLM.contDiff.comp hp).mul contDiff_const).cexp
  let Lk : Coords →L[ℝ] ℝ :=
    (2 * Real.pi) • ∑ i : Fin 3, (((-k) i : ℤ) : ℝ) • ContinuousLinearMap.proj i
  let Zk : Coords →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp Lk)
  have hZexp (x : Coords) : Complex.exp (Zk x) = character (-k) x := by
    unfold character phase
    congr 1
    simp only [Zk, Lk, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    push_cast
    ring
  have hZj : Zk (Pi.single j 1) = -C := by
    simp [Zk, Lk, ContinuousLinearMap.sum_apply, Pi.single_apply, smul_eq_mul, C]
    <;> push_cast
    <;> ring
  have hchar (x : Coords) :
      fderiv ℝ (character (-k)) x (Pi.single j 1) = (-C) * character (-k) x := by
    have hh : HasFDerivAt (character (-k)) (Complex.exp (Zk x) • Zk) x := by
      simpa only [hZexp] using (Zk.hasFDerivAt (x := x)).cexp
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hZj, hZexp]
    ring
  have hprod (x : Coords) :
      fderiv ℝ (fun y => character (-k) y • F y) x (Pi.single j 1) =
        ((-C) * character (-k) x) • F x +
          character (-k) x • fderiv ℝ F x (Pi.single j 1) := by
    have hh := (hch.differentiable (by norm_num) x).hasFDerivAt.smul
      (hF.differentiable (by norm_num) x).hasFDerivAt
    change HasFDerivAt (fun y => character (-k) y • F y) _ x at hh
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, hchar]
    exact add_comm _ _
  have hdF : Continuous (fun x : Coords => fderiv ℝ F x (Pi.single j 1)) :=
    (hF.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hiA : IntegrableOn (fun x : Coords => ((-C) * character (-k) x) • F x) cube :=
    ((continuous_const.mul hch.continuous).smul hF.continuous).integrableOn_Icc
  have hiB : IntegrableOn (fun x : Coords =>
      character (-k) x • fderiv ℝ F x (Pi.single j 1)) cube :=
    (hch.continuous.smul hdF).integrableOn_Icc
  have hz := zeroIntegral (fun x => character (-k) x • F x) (hch.smul hF)
    (by
      intro x i
      change character (-k) (x + Pi.single i 1) • F (x + Pi.single i 1) =
        character (-k) x • F x
      rw [character_periodic, hpF x i])
  simp_rw [hprod] at hz
  have hadd := integral_add hiA hiB
  try simp only [Pi.add_apply] at hadd
  rw [hadd] at hz
  simp_rw [mul_smul] at hz
  rw [integral_smul] at hz
  change (-C) • coefficient F k +
    coefficient (fun x => fderiv ℝ F x (Pi.single j 1)) k = 0 at hz
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg, add_comm]
  simpa only [neg_smul] using hz



                                                                                                
                                                                             
                                                                                            
local instance cellProbability : IsProbabilityMeasure cubeMeasure := by
  constructor
  simp [cubeMeasure, cube, Real.volume_Icc_pi]

def cellMode (k : Frequency) (v : CSpace) (x : Coords) : CSpace := character k x • v

theorem cellMode_memLp (k : Frequency) (v : CSpace) :
    MemLp (cellMode k v) 2 cubeMeasure := by
  apply MemLp.of_bound
    ((character_properties k).2.smul (continuous_const : Continuous (fun _ : Coords => v))).aestronglyMeasurable
    ‖v‖
  apply Filter.Eventually.of_forall
  intro x
  change ‖character k x • v‖ ≤ ‖v‖
  simp only [cellMode, norm_smul, (character_properties k).1 x, one_mul, le_refl]

def cellModeLp (k : Frequency) (v : CSpace) : Lp CSpace 2 cubeMeasure :=
  (cellMode_memLp k v).toLp (cellMode k v)

theorem cellModeLp_ae (k : Frequency) (v : CSpace) :
    cellModeLp k v =ᵐ[cubeMeasure] cellMode k v := (cellMode_memLp k v).coeFn_toLp

theorem cellCharacter_star (k : Frequency) (x : Coords) :
    character (-k) x = star (character k x) := by
  have he : phase (-k) x = -phase k x := by simp [phase, neg_mul, Finset.sum_neg_distrib]
  unfold character
  rw [he]
  change Complex.exp ((-phase k x : ℝ) * Complex.I) =
    (starRingEnd ℂ) (Complex.exp ((phase k x : ℂ) * Complex.I))
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem cellMode_inner (k l : Frequency) (v w : CSpace) :
    inner ℂ (cellModeLp k v) (cellModeLp l w) =
      if k = l then inner ℂ v w else 0 := by
  calc
    inner ℂ (cellModeLp k v) (cellModeLp l w) =
        ∫ x in cube, (character (-k) x * character l x) * inner ℂ v w := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [cellModeLp_ae k v, cellModeLp_ae l w] with x hv hw
      rw [hv, hw]
      simp only [cellMode, inner_smul_left, inner_smul_right]
      have hst : (starRingEnd ℂ) (character k x) = character (-k) x := (cellCharacter_star k x).symm
      rw [hst]
      ring
    _ = (if k = l then (1 : ℂ) else 0) * inner ℂ v w := by
      rw [integral_mul_const, character_orthogonality]
    _ = if k = l then inner ℂ v w else 0 := by split_ifs <;> simp

theorem cellMode_norm (k : Frequency) (v : CSpace) : ‖cellModeLp k v‖ = ‖v‖ := by
  have hi := congrArg Complex.re (cellMode_inner k k v v)
  have hs : ‖cellModeLp k v‖^2 = ‖v‖^2 := by
    simpa [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

def cellModeIsometry (k : Frequency) : CSpace →ₗᵢ[ℂ] Lp CSpace 2 cubeMeasure where
  toFun := cellModeLp k
  map_add' v w := by
    apply Lp.ext
    filter_upwards [cellModeLp_ae k (v+w), cellModeLp_ae k v, cellModeLp_ae k w,
      Lp.coeFn_add (cellModeLp k v) (cellModeLp k w)] with x hvw hv hw hadd
    simp only [Pi.add_apply] at hadd
    rw [hvw, hadd, hv, hw]
    simp only [cellMode, smul_add]
  map_smul' c v := by
    change cellModeLp k (c • v) = c • cellModeLp k v
    apply Lp.ext
    filter_upwards [cellModeLp_ae k (c • v), cellModeLp_ae k v,
      Lp.coeFn_smul c (cellModeLp k v)] with x hcv hv hsmul
    simp only [Pi.smul_apply] at hsmul
    rw [hcv, hsmul, hv]
    simp only [cellMode]
    exact smul_comm _ _ _
  norm_map' := cellMode_norm k

theorem cellModes_orthogonal :
    OrthogonalFamily ℂ (fun _ : Frequency => CSpace) cellModeIsometry := by
  intro k l hkl v w
  change inner ℂ (cellModeLp k v) (cellModeLp l w) = 0
  simp only [cellMode_inner, hkl, ite_false]

theorem cellModes_summable (c : Frequency → CSpace)
    (hc : Summable (fun k => ‖c k‖^2)) :
    Summable (fun k => cellModeIsometry k (c k)) :=
  (cellModes_orthogonal.summable_iff_norm_sq_summable c).mpr hc


theorem cellContinuous_memLp (F : Coords → CSpace) (hF : Continuous F) :
    MemLp F 2 cubeMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hF.norm.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Coords)) measurableSet_Icc] with x hx
  exact hC (Set.mem_image_of_mem (fun y => ‖F y‖) hx)

def cellTestLp (φ : Coords → ℂ) (hφ : Continuous φ) (j : Fin 3) :
    Lp CSpace 2 cubeMeasure :=
  (cellContinuous_memLp (fun x => star (φ x) • EuclideanSpace.single j (1 : ℂ))
    (hφ.star.smul continuous_const)).toLp _

theorem cellTestLp_ae (φ : Coords → ℂ) (hφ : Continuous φ) (j : Fin 3) :
    cellTestLp φ hφ j =ᵐ[cubeMeasure]
      (fun x => star (φ x) • EuclideanSpace.single j (1 : ℂ)) :=
  (cellContinuous_memLp _ (hφ.star.smul continuous_const)).coeFn_toLp

def cellPairing (φ : Coords → ℂ) (hφ : Continuous φ) :
    Lp CSpace 2 cubeMeasure →L[ℂ] CSpace :=
  ∑ j : Fin 3, (innerSL ℂ (cellTestLp φ hφ j)).smulRight
    (EuclideanSpace.single j (1 : ℂ))

theorem cellPairing_coord (φ : Coords → ℂ) (hφ : Continuous φ)
    (g : Lp CSpace 2 cubeMeasure) (j : Fin 3) :
    cellPairing φ hφ g j = inner ℂ (cellTestLp φ hφ j) g := by
  simp [cellPairing, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.smul_apply, PiLp.single_apply, Pi.single_apply]

theorem cellPairing_integral (φ : Coords → ℂ) (hφ : Continuous φ)
    (g : Lp CSpace 2 cubeMeasure) :
    cellPairing φ hφ g = ∫ x in cube, φ x • g x := by
  have hpoint (j : Fin 3) :
      (fun x => inner ℂ (cellTestLp φ hφ j x) (g x)) =ᵐ[cubeMeasure]
        (fun x => φ x * g x j) := by
    filter_upwards [cellTestLp_ae φ hφ j] with x hx
    rw [hx, inner_smul_left]
    change star (star (φ x)) * inner ℂ (EuclideanSpace.single j (1 : ℂ)) (g x) =
      φ x * g x j
    simp only [star_star, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hi (j : Fin 3) : Integrable (fun x => φ x * g x j) cubeMeasure :=
    (MeasureTheory.L2.integrable_inner (cellTestLp φ hφ j) g).congr (hpoint j)
  have hI : Integrable (fun x => φ x • g x) cubeMeasure :=
    Integrable.of_eval_piLp (fun j => by
      simpa only [PiLp.smul_apply, smul_eq_mul] using hi j)
  apply (EuclideanSpace.equiv (Fin 3) ℂ).injective
  funext j
  change cellPairing φ hφ g j = (∫ x, φ x • g x ∂cubeMeasure) j
  rw [cellPairing_coord, MeasureTheory.L2.inner_def]
  calc
    (∫ x, inner ℂ (cellTestLp φ hφ j x) (g x) ∂cubeMeasure) =
        ∫ x, φ x * g x j ∂cubeMeasure := integral_congr_ae (hpoint j)
    _ = (∫ x, φ x • g x ∂cubeMeasure) j :=
      (EuclideanSpace.proj j).integral_comp_comm hI

theorem cellPairing_mode (φ : Coords → ℂ) (hφ : Continuous φ)
    (k : Frequency) (v : CSpace) :
    cellPairing φ hφ (cellModeIsometry k v) = scalarCoefficient φ (-k) • v := by
  rw [cellPairing_integral]
  calc
    (∫ x in cube, φ x • (cellModeIsometry k v) x) =
        ∫ x in cube, (character k x * φ x) • v := by
      apply integral_congr_ae
      filter_upwards [cellModeLp_ae k v] with x hx
      change φ x • cellModeLp k v x = (character k x * φ x) • v
      rw [hx]
      dsimp only [cellMode]
      rw [smul_smul]
      congr 1
      ring
    _ = scalarCoefficient φ (-k) • v := by
      rw [integral_smul_const]
      simp only [scalarCoefficient, neg_neg]


def frequencyFactor (k : Frequency) (j : Fin 3) : ℂ :=
  (2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)

def wordMultiplier (js : List (Fin 3)) (k : Frequency) : ℂ :=
  (js.map (frequencyFactor k)).prod

theorem frequencyFactor_norm_le (k : Frequency) (j : Fin 3) :
    ‖frequencyFactor k j‖ ≤ lambda k := by
  have h := PiLp.norm_apply_le (A1Symbol.lifted k) j.succ
  rw [A1Symbol.lifted_norm] at h
  fin_cases j <;>
    simpa [frequencyFactor, A1Symbol.lifted, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h

theorem lambda_ge_one (k : Frequency) : 1 ≤ lambda k := by
  have h := PiLp.norm_apply_le (A1Symbol.lifted k) (0 : Fin 4)
  rw [A1Symbol.lifted_norm] at h
  simpa [A1Symbol.lifted] using h

theorem wordMultiplier_norm_le (js : List (Fin 3)) (k : Frequency) :
    ‖wordMultiplier js k‖ ≤ lambda k^js.length := by
  induction js with
  | nil => simp [wordMultiplier]
  | cons j js ih =>
    change ‖frequencyFactor k j * wordMultiplier js k‖ ≤ lambda k^(js.length+1)
    rw [norm_mul]
    calc
      _ ≤ lambda k * lambda k^js.length :=
        mul_le_mul (frequencyFactor_norm_le k j) ih (norm_nonneg _) (lambda_pos k).le
      _ = lambda k^(js.length+1) := by rw [pow_succ]; ring

def weakWordSeq (u : H3Vec) (js : List (Fin 3)) (k : Frequency) : CSpace :=
  wordMultiplier js k • physicalCoefficient u k

theorem weakWordSeq_mem (u : H3Vec) (js : List (Fin 3)) (hlen : js.length ≤ 3) :
    Memℓp (weakWordSeq u js) 2 := by
  apply (lp.memℓp u).mono'
  intro k
  change ‖wordMultiplier js k • physicalCoefficient u k‖ ≤ ‖u k‖
  rw [norm_smul]
  calc
    _ ≤ lambda k^js.length * ‖physicalCoefficient u k‖ :=
      mul_le_mul_of_nonneg_right (wordMultiplier_norm_le js k) (norm_nonneg _)
    _ ≤ lambda k^3 * ‖physicalCoefficient u k‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (lambda_ge_one k) hlen) (norm_nonneg _)
    _ = ‖u k‖ := ShiftedProduct.phys_norm_cancel u k

def weakWordCoefficients (u : H3Vec) (js : List (Fin 3)) (hlen : js.length ≤ 3) :
    lp (fun _ : Frequency => CSpace) 2 := ⟨weakWordSeq u js, weakWordSeq_mem u js hlen⟩

def weakWordLp (u : H3Vec) (js : List (Fin 3)) (hlen : js.length ≤ 3) :
    Lp CSpace 2 cubeMeasure :=
  cellModes_orthogonal.linearIsometry (weakWordCoefficients u js hlen)

theorem weakWordLp_hasSum (u : H3Vec) (js : List (Fin 3)) (hlen : js.length ≤ 3) :
    HasSum (fun k => cellModeIsometry k (wordMultiplier js k • physicalCoefficient u k))
      (weakWordLp u js hlen) := by
  exact (cellModes_orthogonal.summable_of_lp (weakWordCoefficients u js hlen)).hasSum

theorem weakWordLp_norm_square (u : H3Vec) (js : List (Fin 3)) (hlen : js.length ≤ 3) :
    ‖weakWordLp u js hlen‖^2 =
      ∑' k, ‖wordMultiplier js k • physicalCoefficient u k‖^2 := by
  change ‖cellModes_orthogonal.linearIsometry (weakWordCoefficients u js hlen)‖^2 = _
  rw [LinearIsometry.norm_map]
  change ‖weakWordCoefficients u js hlen‖^2 = ∑' k, ‖weakWordCoefficients u js hlen k‖^2
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
    (weakWordCoefficients u js hlen)

theorem cellLp_integral_square (g : Lp CSpace 2 cubeMeasure) :
    (∫ x in cube, ‖g x‖^2) = ‖g‖^2 := by
  change (∫ x, ‖g x‖^2 ∂cubeMeasure) = ‖g‖^2
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
  rw [MeasureTheory.L2.inner_def] at h
  have hr := congrArg Complex.re h
  have hre : (∫ x, (inner ℂ (g x) (g x)).re ∂cubeMeasure) =
      (∫ x, inner ℂ (g x) (g x) ∂cubeMeasure).re :=
    integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) g g)
  have ht := hre.trans hr
  simpa [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using ht

theorem weakWordLp_nil_ae (u : H3Vec) :
    weakWordLp u [] (by simp) =ᵐ[cubeMeasure] reconstruct u := by
  have hnil : weakWordLp u [] (by simp) =
      ∑' k, cellModeIsometry k (physicalCoefficient u k) := by
    change (∑' k, cellModeIsometry k
      (wordMultiplier [] k • physicalCoefficient u k)) = _
    simp only [wordMultiplier, List.map_nil, List.prod_nil, one_smul]
  rw [hnil]
  have hn : Summable (fun k : Frequency => ‖cellModeIsometry k (physicalCoefficient u k)‖) := by
    simpa only [LinearIsometry.norm_map] using ShiftedProduct.all_coefficients_summable u
  have he := (tsum_enorm_ne_top_iff_summable_norm).2 hn
  have hm : ∀ᵐ x ∂cubeMeasure, ∀ k : Frequency,
      cellModeLp k (physicalCoefficient u k) x = cellMode k (physicalCoefficient u k) x :=
    ae_all_iff.mpr (fun k => cellModeLp_ae k (physicalCoefficient u k))
  filter_upwards [Lp.coeFn_tsum he, hm] with x hx hmx
  rw [hx]
  unfold reconstruct
  apply tsum_congr
  intro k
  exact hmx k

theorem scalarCoefficient_derivative (φ : Coords → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hp : periodicScalar φ) (j : Fin 3) (k : Frequency) :
    scalarCoefficient (fun x => fderiv ℝ φ x (Pi.single j 1)) k =
      frequencyFactor k j * scalarCoefficient φ k := by
  let e0 : CSpace := (EuclideanSpace.equiv (Fin 3) ℂ).symm (Pi.single 0 1)
  have hEmbed (ψ : Coords → ℂ) (q : Frequency) :
      coefficient (fun x => ψ x • e0) q = scalarCoefficient ψ q • e0 := by
    unfold coefficient scalarCoefficient
    simp_rw [smul_smul]
    exact integral_smul_const _ _
  have hderEmbed (x : Coords) :
      fderiv ℝ (fun y => φ y • e0) x (Pi.single j 1) =
        (fderiv ℝ φ x (Pi.single j 1)) • e0 := by
    have hh := (hφ.differentiable (by norm_num) x).hasFDerivAt.smul_const e0
    rw [hh.fderiv]
    rfl
  have hh := physical_coefficient_derivative (fun x => φ x • e0)
    (hφ.smul contDiff_const)
    (by intro x i; change φ (x + Pi.single i 1) • e0 = φ x • e0; rw [hp x i]) j k
  simp_rw [hderEmbed, hEmbed] at hh
  have he := congrArg (fun v : CSpace => v 0) hh
  simpa [frequencyFactor, e0, PiLp.smul_apply, smul_eq_mul] using he

theorem scalarPartial_regular (φ : Coords → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hp : periodicScalar φ) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (Pi.single j 1)) ∧
      periodicScalar (fun x => fderiv ℝ φ x (Pi.single j 1)) := by
  refine ⟨(hφ.contDiff_fderiv_apply (by simp)).comp
    (contDiff_id.prodMk contDiff_const), ?_⟩
  intro x i
  have hq : (fun y : Coords => φ (y + Pi.single i 1)) = φ :=
    funext (fun y => hp y i)
  have ht := (hφ.differentiable (by norm_num) (x + Pi.single i 1)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (Pi.single i 1))
  change HasFDerivAt (fun y : Coords => φ (y + Pi.single i 1)) _ x at ht
  rw [hq] at ht
  have he := congrArg (fun L : Coords →L[ℝ] ℂ => L (Pi.single j 1)) ht.fderiv.symm
  simpa only [ContinuousLinearMap.comp_id] using he

theorem wordDerivative_regular (φ : Coords → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hp : periodicScalar φ) (js : List (Fin 3)) :
    ContDiff ℝ ∞ (wordDerivative js φ) ∧ periodicScalar (wordDerivative js φ) := by
  induction js with
  | nil => exact ⟨hφ, hp⟩
  | cons j js ih => exact scalarPartial_regular (wordDerivative js φ) ih.1 ih.2 j

theorem scalarCoefficient_wordDerivative (φ : Coords → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hp : periodicScalar φ) (js : List (Fin 3)) (k : Frequency) :
    scalarCoefficient (wordDerivative js φ) k =
      wordMultiplier js k * scalarCoefficient φ k := by
  induction js with
  | nil => simp [wordDerivative, wordMultiplier]
  | cons j js ih =>
    have hr := wordDerivative_regular φ hφ hp js
    rw [wordDerivative, scalarCoefficient_derivative _ hr.1 hr.2 j k, ih]
    change frequencyFactor k j * (wordMultiplier js k * scalarCoefficient φ k) =
      (frequencyFactor k j * wordMultiplier js k) * scalarCoefficient φ k
    ring

theorem wordMultiplier_neg (js : List (Fin 3)) (k : Frequency) :
    wordMultiplier js (-k) = (-1 : ℂ)^js.length * wordMultiplier js k := by
  induction js with
  | nil => simp [wordMultiplier]
  | cons j js ih =>
    change frequencyFactor (-k) j * wordMultiplier js (-k) =
      (-1 : ℂ)^(js.length+1) * (frequencyFactor k j * wordMultiplier js k)
    rw [show frequencyFactor (-k) j = -frequencyFactor k j by simp [frequencyFactor], ih, pow_succ]
    ring

theorem weakWordLp_identity (u : H3Vec) (js : List (Fin 3)) (hlen : js.length ≤ 3)
    (φ : Coords → ℂ) (hφ : ContDiff ℝ ∞ φ) (hp : periodicScalar φ) :
    (∫ x in cube, wordDerivative js φ x • reconstruct u x) =
      ((-1 : ℂ)^js.length) • ∫ x in cube, φ x • weakWordLp u js hlen x := by
  have hr := wordDerivative_regular φ hφ hp js
  have hleft : HasSum
      (fun k => scalarCoefficient (wordDerivative js φ) (-k) • physicalCoefficient u k)
      (cellPairing (wordDerivative js φ) hr.1.continuous (weakWordLp u [] (by simp))) := by
    simpa only [cellPairing_mode, wordMultiplier, List.map_nil, List.prod_nil, one_smul] using
      (cellPairing (wordDerivative js φ) hr.1.continuous).hasSum (weakWordLp_hasSum u [] (by simp))
  have hright : HasSum
      (fun k => scalarCoefficient φ (-k) • (wordMultiplier js k • physicalCoefficient u k))
      (cellPairing φ hφ.continuous (weakWordLp u js hlen)) := by
    simpa only [cellPairing_mode] using
      (cellPairing φ hφ.continuous).hasSum (weakWordLp_hasSum u js hlen)
  calc
    (∫ x in cube, wordDerivative js φ x • reconstruct u x) =
        cellPairing (wordDerivative js φ) hr.1.continuous (weakWordLp u [] (by simp)) := by
      rw [cellPairing_integral]
      apply integral_congr_ae
      filter_upwards [weakWordLp_nil_ae u] with x hx
      change wordDerivative js φ x • reconstruct u x =
        wordDerivative js φ x • weakWordLp u [] (by simp) x
      rw [hx]
    _ = ∑' k, scalarCoefficient (wordDerivative js φ) (-k) • physicalCoefficient u k :=
      hleft.tsum_eq.symm
    _ = ((-1 : ℂ)^js.length) •
        ∑' k, scalarCoefficient φ (-k) • (wordMultiplier js k • physicalCoefficient u k) := by
      rw [← hright.summable.tsum_const_smul]
      apply tsum_congr
      intro k
      rw [scalarCoefficient_wordDerivative φ hφ hp js (-k), wordMultiplier_neg]
      simp only [smul_smul]
      congr 1
      ring
    _ = ((-1 : ℂ)^js.length) • cellPairing φ hφ.continuous (weakWordLp u js hlen) := by
      rw [hright.tsum_eq]
    _ = ((-1 : ℂ)^js.length) • ∫ x in cube, φ x • weakWordLp u js hlen x := by
      rw [cellPairing_integral]


                                                                                               
theorem weak_h3_dictionary (u : H3Vec) : WeakH3 u := by
  intro js hlen
  exact ⟨weakWordLp u js hlen, fun φ hφ hp => weakWordLp_identity u js hlen φ hφ hp⟩

                                                                                                  
theorem path_reconstruction (τ : ℝ) (hτ : 0 ≤ τ) (w : A1.Path τ) (hw : A1.GoodPath w) :
    Continuous (fun z : Icc (0 : ℝ) τ × Coords => reconstruct (w z.1) z.2) ∧
    (∀ t x j, reconstruct (w t) (x + Pi.single j 1) = reconstruct (w t) x) ∧
    (∀ t x j, star (reconstruct (w t) x j) = reconstruct (w t) x j) ∧
    (∀ t k, coefficient (reconstruct (w t)) k = physicalCoefficient (w t) k) ∧
    (∀ t, WeakH3 (w t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let outer : H3Vec × Coords → CSpace := fun z => reconstruct z.1 z.2
    let inner : Icc (0 : ℝ) τ × Coords → H3Vec × Coords := fun z => (w z.1, z.2)
    have hf : Continuous outer := reconstruction_joint.1
    have hleft : Continuous (fun z : Icc (0 : ℝ) τ × Coords => w z.1) := by
      exact Continuous.comp'
        (g := fun t : Icc (0 : ℝ) τ => w t)
        (f := fun z : Icc (0 : ℝ) τ × Coords => z.1)
        w.continuous continuous_fst
    have hg : Continuous inner := by
      exact Continuous.prodMk
        (f := fun z : Icc (0 : ℝ) τ × Coords => w z.1)
        (g := fun z : Icc (0 : ℝ) τ × Coords => z.2)
        hleft continuous_snd
    change Continuous (fun z => outer (inner z))
    exact Continuous.comp' (g := outer) (f := inner) hf hg
  · intro t x j
    exact reconstruction_periodic (w t) x j
  · intro t x j
    exact reconstruction_real (w t) (hw t) x j
  · intro t k
    exact coefficient_recovery (w t) k
  · intro t
    exact weak_h3_dictionary (w t)

                                                                                       
theorem reconstruction_solenoidal (u : H3Vec) (hu : GoodCoefficients u)
    (φ : Coords → ℂ) (hφ : ContDiff ℝ ∞ φ) (hp : periodicScalar φ) :
    (∫ x in cube, ∑ j : Fin 3, (fderiv ℝ φ x (Pi.single j 1)) * reconstruct u x j) = 0 := by
  classical
  let e0 : CSpace := (EuclideanSpace.equiv (Fin 3) ℂ).symm (Pi.single 0 1)
  have hEmbed (ψ : Coords → ℂ) (q : Frequency) :
      coefficient (fun x => ψ x • e0) q = scalarCoefficient ψ q • e0 := by
    unfold coefficient scalarCoefficient
    simp_rw [smul_smul]
    exact integral_smul_const _ _
  have hderEmbed (x : Coords) (j : Fin 3) :
      fderiv ℝ (fun y => φ y • e0) x (Pi.single j 1) =
        (fderiv ℝ φ x (Pi.single j 1)) • e0 := by
    have hh := (hφ.differentiable (by norm_num) x).hasFDerivAt.smul_const e0
    rw [hh.fderiv]
    rfl
  have hDcoeff (q : Frequency) (j : Fin 3) :
      scalarCoefficient (fun x => fderiv ℝ φ x (Pi.single j 1)) q =
        ((2 * Real.pi : ℂ) * Complex.I * (q j : ℂ)) * scalarCoefficient φ q := by
    have hh := physical_coefficient_derivative (fun x => φ x • e0)
      (hφ.smul contDiff_const)
      (by intro x i; change φ (x + Pi.single i 1) • e0 = φ x • e0; rw [hp x i]) j q
    simp_rw [hderEmbed, hEmbed] at hh
    have he := congrArg (fun v : CSpace => v 0) hh
    simpa [e0, PiLp.smul_apply, smul_eq_mul] using he
  have heval (x : Coords) (j : Fin 3) :
      reconstruct u x j = ∑' k, character k x * physicalCoefficient u k j := by
    have hh := (EuclideanSpace.proj j).map_tsum ((reconstruction_summable u).1 x)
    change (∑' k, term u k x) j = ∑' k, term u k x j at hh
    simpa only [reconstruct, term, PiLp.smul_apply, smul_eq_mul] using hh
  have hm : (volume : Measure Coords).real cube = 1 := by
    simp [Measure.real, cube, Real.volume_Icc_pi]
  have perComponent (j : Fin 3) :
      (∫ x in cube, (fderiv ℝ φ x (Pi.single j 1)) * reconstruct u x j) =
        ∑' k, scalarCoefficient (fun x => fderiv ℝ φ x (Pi.single j 1)) (-k) *
          physicalCoefficient u k j
      ∧ Summable (fun k => scalarCoefficient (fun x => fderiv ℝ φ x (Pi.single j 1)) (-k) *
          physicalCoefficient u k j) := by
    let dφ : Coords → ℂ := fun x => fderiv ℝ φ x (Pi.single j 1)
    have hdφ : Continuous dφ :=
      (hφ.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hdφ.norm.continuousOn
    let B : ℝ := max C 0
    have hB : 0 ≤ B := le_max_right _ _
    have hbound (x : Coords) (hx : x ∈ cube) : ‖dφ x‖ ≤ B :=
      (hC (Set.mem_image_of_mem (fun y => ‖dφ y‖) hx)).trans (le_max_left _ _)
    let T (k : Frequency) (x : Coords) : ℂ :=
      dφ x * (character k x * physicalCoefficient u k j)
    have hi (k : Frequency) : IntegrableOn (T k) cube :=
      (hdφ.mul ((character_properties k).2.mul continuous_const)).integrableOn_Icc
    have hn (k : Frequency) : (∫ x in cube, ‖T k x‖) ≤ B * ‖physicalCoefficient u k‖ := by
      calc
        (∫ x in cube, ‖T k x‖) ≤ ∫ x in cube, B * ‖physicalCoefficient u k‖ := by
          apply integral_mono_ae (hi k).norm continuous_const.integrableOn_Icc
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          dsimp only [T]
          rw [norm_mul, norm_mul, (character_properties k).1, one_mul]
          exact mul_le_mul (hbound x hx) (PiLp.norm_apply_le (physicalCoefficient u k) j)
            (norm_nonneg _) hB
        _ = B * ‖physicalCoefficient u k‖ := by rw [setIntegral_const]; simp [hm]
    have hsNorm : Summable (fun k : Frequency => ∫ x in cube, ‖T k x‖) :=
      ((ShiftedProduct.all_coefficients_summable u).mul_left B).of_nonneg_of_le
        (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hn
    have hInt (k : Frequency) : (∫ x in cube, T k x) =
        scalarCoefficient dφ (-k) * physicalCoefficient u k j := by
      calc
        (∫ x in cube, T k x) =
            ∫ x in cube, (character k x * dφ x) * physicalCoefficient u k j := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun x => by dsimp only [T]; ring)
        _ = scalarCoefficient dφ (-k) * physicalCoefficient u k j := by
          rw [integral_mul_const]
          simp only [scalarCoefficient, neg_neg]
    have hsInt : Summable (fun k : Frequency => ∫ x in cube, T k x) :=
      hsNorm.of_norm_bounded (fun k => norm_integral_le_integral_norm (T k))
    constructor
    · have hpoint (x : Coords) : dφ x * reconstruct u x j = ∑' k, T k x := by
        rw [heval]
        have hs : Summable (fun k : Frequency => character k x * physicalCoefficient u k j) := by
          apply (ShiftedProduct.all_coefficients_summable u).of_norm_bounded
          intro k
          rw [norm_mul, (character_properties k).1, one_mul]
          exact PiLp.norm_apply_le (physicalCoefficient u k) j
        exact (hs.tsum_mul_left (dφ x)).symm
      calc
        (∫ x in cube, dφ x * reconstruct u x j) = ∫ x in cube, ∑' k, T k x :=
          integral_congr_ae (Filter.Eventually.of_forall hpoint)
        _ = ∑' k, ∫ x in cube, T k x :=
          (integral_tsum_of_summable_integral_norm hi hsNorm).symm
        _ = ∑' k, scalarCoefficient dφ (-k) * physicalCoefficient u k j := by
          simp_rw [hInt]
    · simpa only [hInt] using hsInt
  have hsol (k : Frequency) : ∑ j : Fin 3, (k j : ℂ) * physicalCoefficient u k j = 0 := by
    change (∑ j : Fin 3, (k j : ℂ) *
      ((((lambda k^3 : ℝ) : ℂ)⁻¹) • u k) j) = 0
    simp only [PiLp.smul_apply, smul_eq_mul]
    calc
      (∑ j : Fin 3, (k j : ℂ) * (((lambda k^3 : ℝ) : ℂ)⁻¹ * u k j)) =
          (((lambda k^3 : ℝ) : ℂ)⁻¹) * ∑ j : Fin 3, (k j : ℂ) * u k j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 0 := by rw [hu.2.2 k, mul_zero]
  have hi (j : Fin 3) :
      IntegrableOn (fun x : Coords =>
        (fderiv ℝ φ x (Pi.single j 1)) * reconstruct u x j) cube :=
    (((hφ.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).mul
        ((EuclideanSpace.proj j).continuous.comp (reconstruction_continuous u))).integrableOn_Icc
  rw [integral_finset_sum Finset.univ (fun j _ => hi j)]
  simp_rw [(perComponent _).1]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => (perComponent j).2)]
  have hz (k : Frequency) :
      (∑ j : Fin 3, scalarCoefficient (fun x => fderiv ℝ φ x (Pi.single j 1)) (-k) *
        physicalCoefficient u k j) = 0 := by
    simp_rw [hDcoeff]
    calc
      (∑ j : Fin 3,
        ((2 * Real.pi : ℂ) * Complex.I * ((-k) j : ℂ) * scalarCoefficient φ (-k)) *
          physicalCoefficient u k j) =
        ((-(2 * Real.pi : ℂ) * Complex.I) * scalarCoefficient φ (-k)) *
          ∑ j : Fin 3, (k j : ℂ) * physicalCoefficient u k j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Pi.neg_apply, Int.cast_neg]
        ring
      _ = 0 := by rw [hsol k, mul_zero]
  simp_rw [hz]
  simp only [tsum_zero]

                                                                                         
theorem physical_coefficients_unique (F G : Coords → CSpace)
    (hF : Continuous F) (hG : Continuous G) (hpF : periodicVector F)
    (hpG : periodicVector G) (hc : ∀ k, A2.coefficient F k = A2.coefficient G k) :
    F = G := by
  classical
  let H : Coords → CSpace := fun x => F x - G x
  have hH : Continuous H := hF.sub hG
  have hcoeff (k : Frequency) : coefficient H k = 0 := by
    have hiF : IntegrableOn (fun x : Coords => character (-k) x • F x) cube :=
      ((character_properties (-k)).2.smul hF).integrableOn_Icc
    have hiG : IntegrableOn (fun x : Coords => character (-k) x • G x) cube :=
      ((character_properties (-k)).2.smul hG).integrableOn_Icc
    unfold coefficient H
    simp_rw [smul_sub]
    rw [integral_sub hiF hiG]
    change coefficient F k - coefficient G k = 0
    rw [hc k, sub_self]
  have hsc (j : Fin 3) (k : Frequency) :
      scalarCoefficient (fun x => H x j) k = 0 := by
    have hi : IntegrableOn (fun x : Coords => character (-k) x • H x) cube :=
      ((character_properties (-k)).2.smul hH).integrableOn_Icc
    have h := (EuclideanSpace.proj j).integral_comp_comm hi
    change scalarCoefficient (fun x => H x j) k = (coefficient H k) j at h
    simpa only [hcoeff, PiLp.zero_apply] using h
  have hU : cube ⊆ closure (interior cube) := by
    have hcl : closure (interior cube) = cube := by
      simp only [cube, ← pi_univ_Icc,
        interior_pi_set (Set.toFinite univ), interior_Icc, closure_pi_set,
        Pi.zero_apply, Pi.one_apply, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact hcl.symm.subset
  have hcell : Set.EqOn F G cube := by
    intro x hx
    apply (EuclideanSpace.equiv (Fin 3) ℂ).injective
    funext j
    have hj : Continuous (fun y : Coords => H y j) :=
      (EuclideanSpace.proj j).continuous.comp hH
    have hz : (∫ y in cube, ‖H y j‖^2) = 0 := by
      simpa only [hsc, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), tsum_zero] using
        scalar_cell_parseval (fun y => H y j) hj
    have hae : (fun y => ‖H y j‖^2) =ᵐ[volume.restrict cube] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg ‖H y j‖)
        (hj.norm.pow 2).integrableOn_Icc).mp hz
    have heq := Measure.eqOn_of_ae_eq hae (hj.norm.pow 2).continuousOn
      continuous_const.continuousOn hU
    have hzero : H x j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (heq hx))
    exact sub_eq_zero.mp hzero
  have reduce (Q : Coords → CSpace) (hp : periodicVector Q) (x : Coords) :
      Q (fun j => Int.fract (x j)) = Q x := by
    let n : Frequency := fun j => -Int.floor (x j)
    have hperiod (s : Finset (Fin 3)) :
        Function.Periodic Q (∑ j ∈ s, n j • Pi.single j (1 : ℝ)) := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using Function.periodic_with_period_zero Q
      | @insert j s hjs ih =>
        rw [Finset.sum_insert hjs]
        exact ((show Function.Periodic Q (Pi.single j (1 : ℝ)) from fun y => hp y j).zsmul
          (n j)).add_period ih
    have hshift : x + ∑ j : Fin 3, n j • Pi.single j (1 : ℝ) =
        fun j => Int.fract (x j) := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, n, zsmul_eq_mul,
        Int.fract, sub_eq_add_neg]
    rw [← hshift]
    exact hperiod Finset.univ x
  funext x
  let y : Coords := fun j => Int.fract (x j)
  have hy : y ∈ cube := by
    constructor
    · intro j
      exact Int.fract_nonneg (x j)
    · intro j
      simpa only [Pi.one_apply] using (Int.fract_lt_one (x j)).le
  calc
    F x = F y := (reduce F hpF x).symm
    _ = G y := hcell hy
    _ = G x := reduce G hpG x

                                                                                                  
theorem smooth_physical_roundtrip (F : Coords → CSpace)
    (hF : ContDiff ℝ ∞ F) (hpF : periodicVector F) :
    ∃! u : H3Vec, (∀ k, physicalCoefficient u k = A2.coefficient F k) ∧
      A2.reconstruct u = F := by
  classical
  let D (Q : Coords → CSpace) (j : Fin 3) : Coords → CSpace :=
    fun x => fderiv ℝ Q x (Pi.single j 1)
  let E (Q : Coords → CSpace) : Coords → CSpace :=
    fun x => Q x - ∑ j : Fin 3, D (D Q j) j x
  let omega (k : Frequency) (j : Fin 3) : ℂ :=
    (2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)
  have hDs (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q) (j : Fin 3) :
      ContDiff ℝ ∞ (D Q j) :=
    (hQ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hDp (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
      (hpQ : periodicVector Q) (j : Fin 3) : periodicVector (D Q j) := by
    intro x i
    have hq : (fun y : Coords => Q (y + Pi.single i 1)) = Q :=
      funext (fun y => hpQ y i)
    have ht := (hQ.differentiable (by norm_num) (x + Pi.single i 1)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (Pi.single i 1))
    change HasFDerivAt (fun y : Coords => Q (y + Pi.single i 1)) _ x at ht
    rw [hq] at ht
    have he := congrArg (fun L : Coords →L[ℝ] CSpace => L (Pi.single j 1)) ht.fderiv.symm
    simpa only [D, ContinuousLinearMap.comp_id] using he
  have hEs (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (E Q) := by
    change ContDiff ℝ ∞ (fun x => Q x - ∑ j : Fin 3, D (D Q j) j x)
    exact hQ.sub (ContDiff.sum (fun j _ => hDs (D Q j) (hDs Q hQ j) j))
  have hEp (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
      (hpQ : periodicVector Q) : periodicVector (E Q) := by
    intro x i
    change Q (x + Pi.single i 1) - ∑ j : Fin 3, D (D Q j) j (x + Pi.single i 1) =
      Q x - ∑ j : Fin 3, D (D Q j) j x
    rw [hpQ x i]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact hDp (D Q j) (hDs Q hQ j) (hDp Q hQ hpQ j) j x i
  have hCE (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
      (hpQ : periodicVector Q) (k : Frequency) :
      coefficient (E Q) k = (((lambda k^2 : ℝ) : ℂ)) • coefficient Q k := by
    have hiQ : IntegrableOn (fun x : Coords => character (-k) x • Q x) cube :=
      ((character_properties (-k)).2.smul hQ.continuous).integrableOn_Icc
    have hiD (j : Fin 3) :
        IntegrableOn (fun x : Coords => character (-k) x • D (D Q j) j x) cube :=
      ((character_properties (-k)).2.smul (hDs (D Q j) (hDs Q hQ j) j).continuous).integrableOn_Icc
    have hiS : IntegrableOn (fun x : Coords =>
        ∑ j : Fin 3, character (-k) x • D (D Q j) j x) cube :=
      (continuous_finset_sum Finset.univ (fun j _ =>
        (character_properties (-k)).2.smul (hDs (D Q j) (hDs Q hQ j) j).continuous)).integrableOn_Icc
    have hc1 (j : Fin 3) :
        coefficient (D Q j) k = omega k j • coefficient Q k :=
      physical_coefficient_derivative Q hQ hpQ j k
    have hc2 (j : Fin 3) :
        coefficient (D (D Q j) j) k = omega k j • coefficient (D Q j) k :=
      physical_coefficient_derivative (D Q j) (hDs Q hQ j) (hDp Q hQ hpQ j) j k
    have heq : coefficient (E Q) k =
        coefficient Q k - ∑ j : Fin 3, coefficient (D (D Q j) j) k := by
      unfold coefficient
      dsimp only [E]
      simp_rw [smul_sub, Finset.smul_sum]
      rw [integral_sub hiQ hiS, integral_finset_sum Finset.univ (fun j _ => hiD j)]
    rw [heq]
    simp_rw [hc2, hc1, smul_smul]
    calc
      coefficient Q k - ∑ j : Fin 3, (omega k j * omega k j) • coefficient Q k =
          (1 - ∑ j : Fin 3, omega k j * omega k j) • coefficient Q k := by
        rw [sub_smul, one_smul, Finset.sum_smul]
      _ = (((lambda k^2 : ℝ) : ℂ)) • coefficient Q k := by
        congr 1
        have hl := Real.sq_sqrt (show 0 ≤ 1 + 4 * Real.pi^2 * kSq k by
          have := kSq_nonneg k; positivity)
        change lambda k^2 = 1 + 4 * Real.pi^2 * kSq k at hl
        rw [hl]
        simp [omega, kSq, Fin.sum_univ_succ]
        <;> push_cast
        <;> ring_nf
        <;> simp only [Complex.I_sq]
        <;> ring
  let Q1 := E F
  let Q2 := E Q1
  let Q3 := E Q2
  have hs1 : ContDiff ℝ ∞ Q1 := hEs F hF
  have hp1 : periodicVector Q1 := hEp F hF hpF
  have hs2 : ContDiff ℝ ∞ Q2 := hEs Q1 hs1
  have hp2 : periodicVector Q2 := hEp Q1 hs1 hp1
  have hs3 : ContDiff ℝ ∞ Q3 := hEs Q2 hs2
  have hc3 (k : Frequency) : coefficient Q3 k =
      (((lambda k^6 : ℝ) : ℂ)) • coefficient F k := by
    calc
      coefficient Q3 k = (((lambda k^2 : ℝ) : ℂ)) • coefficient Q2 k := hCE Q2 hs2 hp2 k
      _ = (((lambda k^2 : ℝ) : ℂ)) •
          ((((lambda k^2 : ℝ) : ℂ)) • ((((lambda k^2 : ℝ) : ℂ)) • coefficient F k)) := by
        rw [hCE Q1 hs1 hp1 k, hCE F hF hpF k]
      _ = (((lambda k^6 : ℝ) : ℂ)) • coefficient F k := by
        rw [smul_smul, smul_smul]
        congr 1
        push_cast
        ring
  let B : ℝ := ∫ x in cube, ‖Q3 x‖
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  have hbound (k : Frequency) : lambda k^6 * ‖coefficient F k‖ ≤ B := by
    calc
      lambda k^6 * ‖coefficient F k‖ =
          ‖(((lambda k^6 : ℝ) : ℂ)) • coefficient F k‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (lambda_pos k).le 6)]
      _ = ‖coefficient Q3 k‖ := congrArg norm (hc3 k).symm
      _ ≤ ∫ x in cube, ‖character (-k) x • Q3 x‖ :=
        norm_integral_le_integral_norm _
      _ = B := by simp only [norm_smul, (character_properties (-k)).1, one_mul, B]
  let vseq : Frequency → CSpace := fun k => (((lambda k^3 : ℝ) : ℂ)) • coefficient F k
  have hnorm (k : Frequency) : ‖vseq k‖ = lambda k^3 * ‖coefficient F k‖ := by
    dsimp only [vseq]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (lambda_pos k).le 3)]
  have hsq (k : Frequency) : ‖vseq k‖^2 ≤ B^2 * (1 / lambda k^6) := by
    rw [mul_one_div, le_div_iff₀ (pow_pos (lambda_pos k) 6)]
    calc
      ‖vseq k‖^2 * lambda k^6 = (lambda k^6 * ‖coefficient F k‖)^2 := by
        rw [hnorm]
        ring
      _ ≤ B^2 := pow_le_pow_left₀
        (mul_nonneg (pow_nonneg (lambda_pos k).le 6) (norm_nonneg _)) (hbound k) 2
  have hsum : Summable (fun k => ‖vseq k‖^2) := by
    apply (WeightKernel.B_hasSum.summable.mul_left (B^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro k
    exact (hsq k).trans (mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) (sq_nonneg B))
  have hv : Memℓp vseq 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  let u : H3Vec := ⟨vseq, hv⟩
  have hphys (k : Frequency) : physicalCoefficient u k = coefficient F k := by
    have hn : (((lambda k^3 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (pow_ne_zero 3 (ne_of_gt (lambda_pos k)))
    change (((lambda k^3 : ℝ) : ℂ)⁻¹) •
      ((((lambda k^3 : ℝ) : ℂ)) • coefficient F k) = coefficient F k
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hrec : reconstruct u = F :=
    physical_coefficients_unique (reconstruct u) F
      (reconstruction_continuous u) hF.continuous
      (reconstruction_periodic u) hpF
      (fun k => by rw [coefficient_recovery, hphys])
  refine ⟨u, ⟨hphys, hrec⟩, ?_⟩
  intro v hv
  apply lp.ext
  funext k
  have he : physicalCoefficient v k = physicalCoefficient u k := (hv.1 k).trans (hphys k).symm
  have hh := congrArg (fun z : CSpace => (((lambda k^3 : ℝ) : ℂ)) • z) he
  have hn : (((lambda k^3 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 3 (ne_of_gt (lambda_pos k)))
  simpa only [physicalCoefficient, smul_smul, mul_inv_cancel₀ hn, one_smul] using hh

                                                                                           
theorem generic_physical_h3 (u : H3Vec) :
    A2.WeakH3 u ∧
    (∃ g : (Fin 3 → Fin 4) → Lp CSpace 2 A2.cubeMeasure,
      (∀ a, A2.order a ≤ 3 →
        ∀ φ : Coords → ℂ, ContDiff ℝ ∞ φ → A2.periodicScalar φ →
          (∫ x in A2.cube,
            A2.wordDerivative ((List.finRange 3).flatMap (fun j => List.replicate (a j) j)) φ x
              • A2.reconstruct u x) =
            ((-1 : ℂ) ^ A2.order a) • ∫ x in A2.cube, φ x • g a x) ∧
      (∑ a, if A2.order a ≤ 3 then
        (A2.multiWeight a : ℝ) * ∫ x in A2.cube, ‖g a x‖^2 else 0) = ‖u‖^2) := by
  classical
  let J (a : Fin 3 → Fin 4) : List (Fin 3) :=
    (List.finRange 3).flatMap (fun j => List.replicate (a j) j)
  have hfr : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide
  have hlen (a : Fin 3 → Fin 4) : (J a).length = order a := by
    simp [J, hfr, order, Fin.sum_univ_succ]
    <;> omega
  have hWord (a : Fin 3 → Fin 4) (k : Frequency) :
      wordMultiplier (J a) k = multiplier (fun j => (a j : ℕ)) k := by
    simp [J, hfr, wordMultiplier, multiplier, frequencyFactor, Fin.prod_univ_succ,
      List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    <;> ring
  have validLength (a : Fin 3 → Fin 4) (ha : order a ≤ 3) : (J a).length ≤ 3 := by
    rw [hlen]
    exact ha
  let g : (Fin 3 → Fin 4) → Lp CSpace 2 cubeMeasure := fun a =>
    if ha : order a ≤ 3 then weakWordLp u (J a) (validLength a ha) else 0
  have hg (a : Fin 3 → Fin 4) (ha : order a ≤ 3) :
      g a = weakWordLp u (J a) (validLength a ha) := by
    simp only [g, dif_pos ha]
  refine ⟨weak_h3_dictionary u, ⟨g, ?_, ?_⟩⟩
  · intro a ha φ hφ hp
    change (∫ x in cube, wordDerivative (J a) φ x • reconstruct u x) =
      ((-1 : ℂ)^order a) • ∫ x in cube, φ x • g a x
    rw [hg a ha]
    simpa only [hlen] using weakWordLp_identity u (J a) (validLength a ha) φ hφ hp
  · have hInt (a : Fin 3 → Fin 4) (ha : order a ≤ 3) :
        (∫ x in cube, ‖g a x‖^2) =
          ∑' k, ‖multiplier (fun j => (a j : ℕ)) k‖^2 * ‖physicalCoefficient u k‖^2 := by
      rw [hg a ha, cellLp_integral_square, weakWordLp_norm_square]
      apply tsum_congr
      intro k
      rw [hWord, norm_smul, mul_pow]
    have hSum (a : Fin 3 → Fin 4) (ha : order a ≤ 3) :
        Summable (fun k => ‖multiplier (fun j => (a j : ℕ)) k‖^2 * ‖physicalCoefficient u k‖^2) := by
      have hs := (weakWordSeq_mem u (J a) (validLength a ha)).summable
        (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, weakWordSeq, hWord, norm_smul, mul_pow] using hs
    have hWeight (k : Frequency) :
        (∑ a : Fin 3 → Fin 4, if order a ≤ 3 then
          (multiWeight a : ℝ) * ‖multiplier (fun j => (a j : ℕ)) k‖^2 else 0) =
            lambda k^6 := by
      have poly (q : Fin 3 → ℝ) :
          (∑ a : Fin 3 → Fin 4, if order a ≤ 3 then
            (multiWeight a : ℝ) * ∏ i : Fin 3, (q i) ^ (2 * (a i : ℕ)) else 0) =
          (1 + (q 0)^2 + (q 1)^2 + (q 2)^2)^3 := PolynomialIdentity.identity q
      have hm (a : Fin 3 → Fin 4) :
          ‖multiplier (fun i => (a i : ℕ)) k‖^2 =
            ∏ i : Fin 3, ‖frequencyFactor k i‖^(2 * (a i : ℕ)) := by
        simp [multiplier, frequencyFactor, Fin.prod_univ_succ, norm_mul, norm_pow,
          mul_pow, pow_mul, Nat.mul_comm]
        <;> ring
      simp_rw [hm]
      rw [poly]
      have hw (i : Fin 3) :
          ‖frequencyFactor k i‖^2 = 4 * Real.pi^2 * (k i : ℝ)^2 := by
        simp [frequencyFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        <;> ring_nf
        <;> simp
      have hl := Real.sq_sqrt (show 0 ≤ 1 + 4 * Real.pi^2 * kSq k by
        have := kSq_nonneg k; positivity)
      change lambda k^2 = 1 + 4 * Real.pi^2 * kSq k at hl
      have heq : 1 + ‖frequencyFactor k 0‖^2 + ‖frequencyFactor k 1‖^2 +
          ‖frequencyFactor k 2‖^2 = lambda k^2 := by
        rw [hw 0, hw 1, hw 2, hl]
        simp [kSq, Fin.sum_univ_succ]
        <;> ring
      rw [heq]
      ring
    let A (a : Fin 3 → Fin 4) (k : Frequency) : ℝ :=
      if order a ≤ 3 then (multiWeight a : ℝ) *
        (‖multiplier (fun j => (a j : ℕ)) k‖^2 * ‖physicalCoefficient u k‖^2) else 0
    have hsA (a : Fin 3 → Fin 4) : Summable (A a) := by
      by_cases ha : order a ≤ 3
      · simpa only [A, ha, ite_true] using (hSum a ha).mul_left (multiWeight a : ℝ)
      · simp only [A, ha, ite_false, summable_zero]
    have hterm (a : Fin 3 → Fin 4) :
        (if order a ≤ 3 then (multiWeight a : ℝ) * ∫ x in cube, ‖g a x‖^2 else 0) =
        ∑' k, A a k := by
      by_cases ha : order a ≤ 3
      · simp only [A, ha, ite_true, hInt a ha]
        exact ((hSum a ha).tsum_mul_left (multiWeight a : ℝ)).symm
      · simp only [A, ha, ite_false, tsum_zero]
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun a _ => hsA a)]
    rw [(weighted_norm_identity u).2]
    apply tsum_congr
    intro k
    have heq : (∑ a : Fin 3 → Fin 4, A a k) =
        (∑ a : Fin 3 → Fin 4, if order a ≤ 3 then (multiWeight a : ℝ) *
          ‖multiplier (fun j => (a j : ℕ)) k‖^2 else 0) * ‖physicalCoefficient u k‖^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      dsimp only [A]
      split_ifs <;> ring
    rw [heq, hWeight]


end JustCheckin.A2
