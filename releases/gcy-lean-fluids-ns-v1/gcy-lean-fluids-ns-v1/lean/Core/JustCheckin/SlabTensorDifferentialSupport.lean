                                              
                                                                  
                                                                 
                                                                   
                                       
import JustCheckin.SlabDefinitions
import JustCheckin.SlabUniformCoefficients

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace JustCheckin.A3.TensorDifferentialSupport
open JustCheckin Statement

def component (v : Space → Space) (i : Fin 3) (x : Coords) : ℂ :=
  ((v (coordinates.symm x)) i : ℂ)

theorem component_smooth (v : Space → Space) (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    ContDiff ℝ ∞ (component v i) := by
  let L : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have he : component v i = L ∘ v ∘ coordinates.symm := by funext x;rfl
  rw [he]
  exact L.contDiff.comp (hv.comp coordinates.symm.contDiff)

theorem component_periodic (v : Space → Space)
    (hp : ∀ x j, v (x+EuclideanSpace.single j 1)=v x) (i : Fin 3) :
    A2.periodicScalar (component v i) := by
  intro x j
  have he : coordinates.symm (x+Pi.single j 1) = coordinates.symm x+EuclideanSpace.single j 1 := by
    ext r;simp [coordinates]
  dsimp [component]
  rw [he,hp]

theorem component_derivative (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (i j : Fin 3) (x : Coords) :
    fderiv ℝ (component v i) x (Pi.single j 1) =
      ((fderiv ℝ v (coordinates.symm x) (EuclideanSpace.single j 1)) i : ℂ) := by
  let L : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hd := L.hasFDerivAt.comp x
    ((hv.differentiable (by norm_num) (coordinates.symm x)).hasFDerivAt.comp x coordinates.symm.hasFDerivAt)
  have hd' : HasFDerivAt (component v i) (L.comp
      ((fderiv ℝ v (coordinates.symm x)).comp coordinates.symm.toContinuousLinearMap)) x := hd
  rw [hd'.fderiv]
  have he : coordinates.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext r;simp [coordinates]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,he]
  rfl

theorem basis_decomposition (v : Space) :
    (∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ)) = v := by
  ext i
  simp [Fin.sum_univ_succ,PiLp.smul_apply,PiLp.single_apply,Pi.single_apply]
  fin_cases i <;> simp

theorem derivative_direction (L : Space →L[ℝ] Space) (v : Space) (i : Fin 3) :
    (L v) i = ∑ j : Fin 3, v j * (L (EuclideanSpace.single j 1)) i := by
  conv_lhs => rw [← basis_decomposition v]
  simp [map_sum,map_smul,PiLp.smul_apply,smul_eq_mul]

theorem product_divergence (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ v x (EuclideanSpace.single j 1)) j = 0)
    (i : Fin 3) (x : Coords) :
    (∑ j : Fin 3, fderiv ℝ (fun y => component v i y * component v j y) x (Pi.single j 1)) =
      ((fderiv ℝ v (coordinates.symm x) (v (coordinates.symm x))) i : ℂ) := by
  have hprod (j : Fin 3) :
      fderiv ℝ (fun y => component v i y * component v j y) x (Pi.single j 1) =
        component v i x * fderiv ℝ (component v j) x (Pi.single j 1) +
          fderiv ℝ (component v i) x (Pi.single j 1) * component v j x := by
    have hd := ((component_smooth v hv i).differentiable (by norm_num) x).hasFDerivAt.fun_mul
      ((component_smooth v hv j).differentiable (by norm_num) x).hasFDerivAt
    rw [hd.fderiv]
    simp <;> ring
  simp only [hprod,component_derivative v hv]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hdivC : (∑ j : Fin 3, ((fderiv ℝ v (coordinates.symm x) (EuclideanSpace.single j 1)) j : ℂ)) = 0 := by
    exact_mod_cast hdiv (coordinates.symm x)
  rw [hdivC,mul_zero,zero_add,derivative_direction]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  dsimp [component]
  ring

theorem advection_component_coefficient (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x+EuclideanSpace.single j 1)=v x)
    (hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ v x (EuclideanSpace.single j 1)) j = 0)
    (i : Fin 3) (k : Frequency) :
    A2.scalarCoefficient (fun x => ((fderiv ℝ v (coordinates.symm x) (v (coordinates.symm x))) i : ℂ)) k =
      ∑ j : Fin 3, A2.frequencyFactor k j *
        A2.scalarCoefficient (fun x => component v i x * component v j x) k := by
  let P (j : Fin 3) (x : Coords) := component v i x * component v j x
  have hP (j : Fin 3) : ContDiff ℝ ∞ (P j) := (component_smooth v hv i).mul (component_smooth v hv j)
  have hpP (j : Fin 3) : A2.periodicScalar (P j) := by
    intro x l;dsimp [P];rw [component_periodic v hp i x l,component_periodic v hp j x l]
  have hder (j : Fin 3) := A2.scalarCoefficient_derivative (P j) (hP j) (hpP j) j k
  have hInt (j : Fin 3) : IntegrableOn
      (fun x => A2.character (-k) x * fderiv ℝ (P j) x (Pi.single j 1)) A2.cube :=
    ((A2.character_properties (-k)).2.mul
      ((A2.scalarPartial_regular (P j) (hP j) (hpP j) j).1.continuous)).integrableOn_Icc
  have he : (fun x => ((fderiv ℝ v (coordinates.symm x) (v (coordinates.symm x))) i : ℂ)) =
      fun x => ∑ j : Fin 3, fderiv ℝ (P j) x (Pi.single j 1) := by
    funext x;exact (product_divergence v hv hdiv i x).symm
  rw [he]
  unfold A2.scalarCoefficient
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum Finset.univ (fun j _ => hInt j)]
  exact Finset.sum_congr rfl (fun j _ => hder j)

end JustCheckin.A3.TensorDifferentialSupport
