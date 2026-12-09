/-
weak-class part, 28 Oct 2026. GCY.
The witness computations of the closure proofs, section 3, for the book's primitive start
v = (sin 2πy + sin 2πz, sin 2πx, 0) (`CloseReadings.Book.primitiveStart`, least periods one):
  * frozen-curl test φ = (-∂₂g, 0, ∂₀g), g = β(x)β(y)β(z):  ∫ vᵢvⱼ∂ⱼφᵢ + ν ∫ v·Δφ = -ν (∫β)² k³ ∫cos(kt)β(t) < 0;
  * pressure-free test ∇g:                                ∫ vᵢvⱼ∂ⱼ∂ᵢg + ν ∫ v·Δ∇g = 2 k² (∫cos(kt)β(t))² ∫β > 0;
  * both tests vanish outside the ball of radius 1/2, so any start equal to v on the unit ball gives the same
    values (this serves the decaying copy for (A), (C)).
Also: the primitive start is the rotation field of an explicit potential, hence an admissible start of
(B), (D) in the book's comparator definitions, and its cut-off copy is an admissible start of (A), (C).
-/
import WCClass
import WCProd
import OWA2
import CloseBridge
import ZeroExtendedStart

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakClass
open CClosures JustCheckin JustCheckin.Statement NSLemmas.Targets NavierStokes.Comparator

/-! ## 1. Fields whose components are signed product functions -/

def vf (σ : Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ → ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 (fun i => σ i * pf (G i) x)

theorem vf_apply (σ : Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ → ℝ) (x : R3) (i : Fin 3) :
    vf σ G x i = σ i * pf (G i) x := rfl

theorem vf_smooth (σ : Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ → ℝ) (hG : ∀ i j, ContDiff ℝ ∞ (G i j)) :
    ContDiff ℝ ∞ (vf σ G) := by
  rw [contDiff_euclidean]
  intro i
  exact contDiff_const.mul (pf_contDiff (G i) (hG i))

theorem update_smooth (g : Fin 3 → ℝ → ℝ) (hg : ∀ k, ContDiff ℝ ∞ (g k)) (j : Fin 3) :
    ∀ k, ContDiff ℝ ∞ (Function.update g j (deriv (g j)) k) := by
  intro k
  by_cases h : k = j
  · subst h; rw [Function.update_self]; exact (contDiff_infty_iff_deriv.1 (hg k)).2
  · rw [Function.update_of_ne h]; exact hg k

theorem dir_vf (σ : Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ → ℝ) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (x : R3) (i j : Fin 3) :
    (fderiv ℝ (vf σ G) x (EuclideanSpace.single j 1)) i
      = σ i * pf (Function.update (G i) j (deriv (G i j))) x := by
  rw [coord_fderiv (vf σ G) x ((vf_smooth σ G hG).differentiable (by simp) x)]
  have e : (fun y => vf σ G y i) = fun y => σ i * pf (G i) y := rfl
  have hd : DifferentiableAt ℝ (pf (G i)) x :=
    pf_differentiable (G i) (fun k => (hG i k).differentiable (by simp)) x
  rw [e, fderiv_const_mul hd, ContinuousLinearMap.smul_apply, smul_eq_mul,
    pf_fderiv (G i) (fun k => (hG i k).differentiable (by simp)) x j]

theorem Dφ_vf (σ : Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ → ℝ) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (x : R3) (i j : Fin 3) :
    Dφ (vf σ G) x i j = σ i * pf (Function.update (G i) j (deriv (G i j))) x :=
  dir_vf σ G hG x i j

theorem Lφ_vf (σ : Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ → ℝ) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (x : R3) (i : Fin 3) :
    Lφ (vf σ G) x i
      = ∑ j : Fin 3, σ i * pf (Function.update (G i) j (deriv (deriv (G i j)))) x := by
  unfold Lφ
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : DifferentiableAt ℝ (fun y => fderiv ℝ (vf σ G) y (EuclideanSpace.single j 1)) x :=
    (dir_smooth _ (vf_smooth σ G hG) _).differentiable (by simp) x
  rw [coord_fderiv _ x hb]
  have e : (fun y => (fderiv ℝ (vf σ G) y (EuclideanSpace.single j 1)) i)
      = fun y => σ i * pf (Function.update (G i) j (deriv (G i j))) y :=
    funext fun y => dir_vf σ G hG y i j
  have hs := update_smooth (G i) (hG i) j
  have hd : DifferentiableAt ℝ (pf (Function.update (G i) j (deriv (G i j)))) x :=
    pf_differentiable _ (fun k => (hs k).differentiable (by simp)) x
  rw [e, fderiv_const_mul hd, ContinuousLinearMap.smul_apply, smul_eq_mul,
    pf_fderiv _ (fun k => (hs k).differentiable (by simp)) x j]
  simp

theorem vf_zero_off (σ : Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ → ℝ) (hz : ∀ i j, Zb (G i j)) (x : R3)
    (hx : x ∉ Metric.closedBall (0 : R3) (1 / 2)) : vf σ G x = 0 := by
  ext i
  simp [vf_apply, pf_zero_off (G i) (hz i) x hx]

/-! ## 2. The bumps as a table, and the integrals of the terms -/

theorem dβ0 : deriv β0 = β1 := rfl
theorem dβ1 : deriv β1 = β2 := rfl
theorem dβ2 : deriv β2 = β3 := rfl

def bk : Fin 4 → ℝ → ℝ := ![β0, β1, β2, β3]

theorem bk_cont (k : Fin 4) : Continuous (bk k) := by
  fin_cases k
  · exact β0_smooth.continuous
  · exact β1_smooth.continuous
  · exact β2_smooth.continuous
  · exact β3_smooth.continuous

theorem bk_Zb (k : Fin 4) : Zb (bk k) := by
  fin_cases k
  · exact β0_Zb
  · exact β1_Zb
  · exact β2_Zb
  · exact β3_Zb

/-- A term factor: `sn(t)^a * β_k(t)`. -/
def tw (a : ℕ) (k : Fin 4) (t : ℝ) : ℝ := sn t ^ a * bk k t

theorem tw_cont (a : ℕ) (k : Fin 4) : Continuous (tw a k) := (sn_cont.pow a).mul (bk_cont k)

theorem tw_Zb (a : ℕ) (k : Fin 4) : Zb (tw a k) := (bk_Zb k).mul_left _

theorem tw_int01 : ∫ t, tw 0 1 t = 0 := by simpa [tw, bk] using β1_int
theorem tw_int02 : ∫ t, tw 0 2 t = 0 := by simpa [tw, bk] using β2_int
theorem tw_int03 : ∫ t, tw 0 3 t = 0 := by simpa [tw, bk] using β3_int
theorem tw_int11 : ∫ t, tw 1 1 t = -kk * ∫ t, cs t * β0 t := by simpa [tw, bk] using int_sn_β1
theorem tw_int13 : ∫ t, tw 1 3 t = kk ^ 3 * ∫ t, cs t * β0 t := by
  simpa [tw, bk] using int_sn_β3_val
theorem tw_int00 : ∫ t, tw 0 0 t = ∫ t, β0 t := by simp [tw, bk]

/-- A table of product terms: coefficient times `pf` of `tw` factors. -/
def termSum (n : ℕ) (coef : Fin n → ℝ) (A : Fin n → Fin 3 → ℕ) (K : Fin n → Fin 3 → Fin 4)
    (x : R3) : ℝ :=
  ∑ m, coef m * pf (fun i => tw (A m i) (K m i)) x

theorem integral_termSum (n : ℕ) (coef : Fin n → ℝ) (A : Fin n → Fin 3 → ℕ)
    (K : Fin n → Fin 3 → Fin 4) :
    ∫ x, termSum n coef A K x = ∑ m, coef m * ((∫ t, tw (A m 0) (K m 0) t) *
      (∫ t, tw (A m 1) (K m 1) t) * (∫ t, tw (A m 2) (K m 2) t)) := by
  unfold termSum
  rw [integral_finset_sum _ (fun m _ => (pf_integrable _ (fun i => tw_cont _ _)
    (fun i => tw_Zb _ _)).const_mul _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, pf_integral]

/-! ## 3. The primitive start -/

abbrev prim : Space → Space := CloseReadings.Book.primitiveStart

theorem prim_apply0 (x : R3) : prim x 0 = sn (x 1) + sn (x 2) := rfl
theorem prim_apply1 (x : R3) : prim x 1 = sn (x 0) := rfl
theorem prim_apply2 (x : R3) : prim x 2 = 0 := rfl

theorem inner_R3 (a b : R3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-! ## 4. The frozen-curl witness -/

def σfc : Fin 3 → ℝ := ![-1, 0, 1]
def Gfc : Fin 3 → Fin 3 → ℝ → ℝ := ![![β0, β0, β1], ![β0, β0, β0], ![β1, β0, β0]]
def φfc : R3 → R3 := vf σfc Gfc

theorem Gfc_smooth : ∀ i j, ContDiff ℝ ∞ (Gfc i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Gfc] <;> first | exact β0_smooth | exact β1_smooth

theorem Gfc_Zb : ∀ i j, Zb (Gfc i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Gfc] <;> first | exact β0_Zb | exact β1_Zb

theorem φfc_smooth : ContDiff ℝ ∞ φfc := vf_smooth σfc Gfc Gfc_smooth

theorem φfc_zero : ∀ x, x ∉ Metric.closedBall (0 : R3) (1 / 2) → φfc x = 0 :=
  vf_zero_off σfc Gfc Gfc_Zb

theorem φfc_div (x : R3) : ∑ j : Fin 3, Dφ φfc x j j = 0 := by
  simp only [φfc, Dφ_vf σfc Gfc Gfc_smooth, Fin.sum_univ_three]
  simp [σfc, Gfc, pf, Function.update_apply, dβ0]

def cfc (ν : ℝ) : Fin 11 → ℝ := ![-1, -2, -1, -1, -1, -ν, -ν, -ν, -ν, -ν, -ν]
def Afc : Fin 11 → Fin 3 → ℕ :=
  ![![0, 2, 0], ![0, 1, 1], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 0], ![0, 0, 1],
    ![0, 1, 0], ![0, 0, 1], ![0, 1, 0], ![0, 0, 1]]
def Kfc : Fin 11 → Fin 3 → Fin 4 :=
  ![![1, 0, 1], ![1, 0, 1], ![1, 0, 1], ![0, 1, 1], ![0, 1, 1], ![2, 0, 1], ![2, 0, 1],
    ![0, 2, 1], ![0, 2, 1], ![0, 0, 3], ![0, 0, 3]]

theorem pairing_fc (ν : ℝ) (x : R3) :
    pairing (Dφ φfc) (Lφ φfc) ν x (prim x) = termSum 11 (cfc ν) Afc Kfc x := by
  have hD := Dφ_vf σfc Gfc Gfc_smooth x
  have hL := Lφ_vf σfc Gfc Gfc_smooth x
  simp only [pairing, inner_R3, Fin.sum_univ_three, φfc, hD, hL, prim_apply0, prim_apply1, prim_apply2]
  simp only [termSum, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [σfc, Gfc, cfc, Afc, Kfc, tw, bk, pf, Function.update_apply, dβ0, dβ1, dβ2]
  ring

theorem integral_fc (ν : ℝ) :
    ∫ x, pairing (Dφ φfc) (Lφ φfc) ν x (prim x)
      = -ν * ((∫ t, β0 t) * (∫ t, β0 t) * (kk ^ 3 * ∫ t, cs t * β0 t)) := by
  simp_rw [pairing_fc]
  rw [integral_termSum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [cfc, Afc, Kfc, tw_int01, tw_int02, tw_int03, tw_int13, tw_int00]

theorem integral_fc_ne (ν : ℝ) (hν : 0 < ν) :
    ∫ x, pairing (Dφ φfc) (Lφ φfc) ν x (prim x) ≠ 0 := by
  rw [integral_fc]
  have h1 := β0_int_pos
  have h2 := int_cs_β0_pos
  have h3 := kk_pos
  have : 0 < ν * ((∫ t, β0 t) * (∫ t, β0 t) * (kk ^ 3 * ∫ t, cs t * β0 t)) := by positivity
  linarith

/-! ## 5. The pressure-free witness -/

def gpf : R3 → ℝ := pf ![β0, β0, β0]
def Gpf : Fin 3 → Fin 3 → ℝ → ℝ := ![![β1, β0, β0], ![β0, β1, β0], ![β0, β0, β1]]
def σ1 : Fin 3 → ℝ := ![1, 1, 1]

theorem gpf_smooth : ContDiff ℝ ∞ gpf := by
  apply pf_contDiff
  intro i; fin_cases i <;> simp <;> exact β0_smooth

theorem gpf_zero : ∀ x, x ∉ Metric.closedBall (0 : R3) (1 / 2) → gpf x = 0 := by
  apply pf_zero_off
  intro i; fin_cases i <;> simp <;> exact β0_Zb

theorem Gpf_smooth : ∀ i j, ContDiff ℝ ∞ (Gpf i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Gpf] <;> first | exact β0_smooth | exact β1_smooth

theorem gradField_gpf : gradField gpf = vf σ1 Gpf := by
  funext x
  ext i
  have hd : ∀ k, Differentiable ℝ ((![β0, β0, β0] : Fin 3 → ℝ → ℝ) k) := by
    intro k; fin_cases k <;> simp <;> exact β0_smooth.differentiable (by simp)
  have e : (gradField gpf x) i = fderiv ℝ gpf x (EuclideanSpace.single i 1) := rfl
  rw [e, gpf, pf_fderiv _ hd x i, vf_apply]
  fin_cases i <;> simp [σ1, Gpf, pf, Function.update_apply, dβ0]

def cpf (ν : ℝ) : Fin 15 → ℝ := ![1, 2, 1, 2, 2, 1, ν, ν, ν, ν, ν, ν, ν, ν, ν]
def Apf : Fin 15 → Fin 3 → ℕ :=
  ![![0, 2, 0], ![0, 1, 1], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![2, 0, 0], ![0, 1, 0],
    ![0, 0, 1], ![0, 1, 0], ![0, 0, 1], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0]]
def Kpf : Fin 15 → Fin 3 → Fin 4 :=
  ![![2, 0, 0], ![2, 0, 0], ![2, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 2, 0], ![3, 0, 0],
    ![3, 0, 0], ![1, 2, 0], ![1, 2, 0], ![1, 0, 2], ![1, 0, 2], ![2, 1, 0], ![0, 3, 0], ![0, 1, 2]]

theorem pairing_pf (ν : ℝ) (x : R3) :
    pairing (Dφ (gradField gpf)) (Lφ (gradField gpf)) ν x (prim x) = termSum 15 (cpf ν) Apf Kpf x := by
  rw [gradField_gpf]
  have hD := Dφ_vf σ1 Gpf Gpf_smooth x
  have hL := Lφ_vf σ1 Gpf Gpf_smooth x
  simp only [pairing, inner_R3, Fin.sum_univ_three, hD, hL, prim_apply0, prim_apply1, prim_apply2]
  simp only [termSum, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [σ1, Gpf, cpf, Apf, Kpf, tw, bk, pf, Function.update_apply, dβ0, dβ1, dβ2]
  ring

theorem integral_pf (ν : ℝ) :
    ∫ x, pairing (Dφ (gradField gpf)) (Lφ (gradField gpf)) ν x (prim x)
      = 2 * ((-kk * ∫ t, cs t * β0 t) * (-kk * ∫ t, cs t * β0 t) * ∫ t, β0 t) := by
  simp_rw [pairing_pf]
  rw [integral_termSum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [cpf, Apf, Kpf, tw_int01, tw_int02, tw_int03, tw_int11, tw_int00]

theorem integral_pf_ne (ν : ℝ) :
    ∫ x, pairing (Dφ (gradField gpf)) (Lφ (gradField gpf)) ν x (prim x) ≠ 0 := by
  rw [integral_pf]
  have h1 := β0_int_pos
  have h2 := int_cs_β0_pos
  have h3 := kk_pos
  have e : 2 * ((-kk * ∫ t, cs t * β0 t) * (-kk * ∫ t, cs t * β0 t) * ∫ t, β0 t)
      = 2 * ((kk * ∫ t, cs t * β0 t) * (kk * ∫ t, cs t * β0 t) * ∫ t, β0 t) := by ring
  rw [e]
  exact (by positivity : (0 : ℝ) < 2 * ((kk * ∫ t, cs t * β0 t) * (kk * ∫ t, cs t * β0 t) * ∫ t, β0 t)).ne'

/-! ## 6. Locality: a start equal to the primitive start on the unit ball gives the same integrals -/

theorem pairing_local (φ : R3 → R3) (hφS : ∀ x, x ∉ Metric.closedBall (0 : R3) (1 / 2) → φ x = 0)
    (ν : ℝ) (u0 : R3 → R3) (hloc : ∀ x, ‖x‖ < 1 → u0 x = prim x) :
    ∫ x, pairing (Dφ φ) (Lφ φ) ν x (u0 x) = ∫ x, pairing (Dφ φ) (Lφ φ) ν x (prim x) := by
  congr 1
  funext x
  by_cases hx : x ∈ Metric.closedBall (0 : R3) (1 / 2)
  · rw [hloc x (by rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith)]
  · rw [pairing_zero_off _ _ _ x _ (fun i j => Dφ_zero φ _ hφS x hx i j) (Lφ_zero φ _ hφS x hx),
      pairing_zero_off _ _ _ x _ (fun i j => Dφ_zero φ _ hφS x hx i j) (Lφ_zero φ _ hφS x hx)]

/-! ## 7. The primitive start as a rotation field: admissible starts for (B), (D) and (A), (C) -/

/-- The potential: `-cos(kx)/k + cos(ky)/k - y sin(kz)`. -/
def Gpot : Fin 3 → Fin 3 → ℝ → ℝ :=
  ![![fun t => -cs t / kk, fun _ => 1, fun _ => 1],
    ![fun _ => 1, fun t => cs t / kk, fun _ => 1],
    ![fun _ => 1, fun t => -t, sn]]

def psiV (x : R3) : ℝ := pf (Gpot 0) x + pf (Gpot 1) x + pf (Gpot 2) x

theorem cs_div_hasDeriv (t : ℝ) : HasDerivAt (fun t => cs t / kk) (-sn t) t := by
  have h := (cs_hasDeriv t).div_const kk
  have e : -kk * sn t / kk = -sn t := by field_simp [kk_pos.ne']
  rw [e] at h
  exact h

theorem ncs_div_hasDeriv (t : ℝ) : HasDerivAt (fun t => -cs t / kk) (sn t) t := by
  have h := (cs_hasDeriv t).neg.div_const kk
  have e : -(-kk * sn t) / kk = sn t := by field_simp [kk_pos.ne']
  rw [e] at h
  exact h

theorem Gpot_smooth : ∀ i j, ContDiff ℝ ∞ (Gpot i j) := by
  have hcs : ContDiff ℝ ∞ cs := by
    show ContDiff ℝ ∞ (fun t => Real.cos (CloseReadings.Witness.k * t)); fun_prop
  have hsn : ContDiff ℝ ∞ sn := by
    show ContDiff ℝ ∞ (fun t => Real.sin (CloseReadings.Witness.k * t)); fun_prop
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Gpot]
  · exact hcs.neg.div_const _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact hcs.div_const _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_id.neg
  · exact hsn

theorem psiV_smooth : ContDiff ℝ ∞ psiV :=
  ((pf_contDiff _ (Gpot_smooth 0)).add (pf_contDiff _ (Gpot_smooth 1))).add
    (pf_contDiff _ (Gpot_smooth 2))

theorem fderiv_psiV (x : R3) (j : Fin 3) :
    fderiv ℝ psiV x (EuclideanSpace.single j 1)
      = pf (Function.update (Gpot 0) j (deriv (Gpot 0 j))) x
        + pf (Function.update (Gpot 1) j (deriv (Gpot 1 j))) x
        + pf (Function.update (Gpot 2) j (deriv (Gpot 2 j))) x := by
  have hd : ∀ i k, Differentiable ℝ (Gpot i k) := fun i k =>
    (Gpot_smooth i k).differentiable (by simp)
  have h0 := (pf_differentiable _ (hd 0)) x
  have h1 := (pf_differentiable _ (hd 1)) x
  have h2 := (pf_differentiable _ (hd 2)) x
  have e : psiV = fun y => pf (Gpot 0) y + pf (Gpot 1) y + pf (Gpot 2) y := rfl
  have H : HasFDerivAt (fun y => pf (Gpot 0) y + pf (Gpot 1) y + pf (Gpot 2) y)
      (fderiv ℝ (pf (Gpot 0)) x + fderiv ℝ (pf (Gpot 1)) x + fderiv ℝ (pf (Gpot 2)) x) x :=
    (h0.hasFDerivAt.add h1.hasFDerivAt).add h2.hasFDerivAt
  rw [e, H.fderiv]
  simp only [ContinuousLinearMap.add_apply]
  rw [pf_fderiv _ (hd 0), pf_fderiv _ (hd 1), pf_fderiv _ (hd 2)]

theorem rotField_psiV (x : R3) : OriginalWording.rotField psiV x = prim x := by
  have d0 : deriv (fun t => -cs t / kk) = sn := funext fun t => (ncs_div_hasDeriv t).deriv
  have d1 : deriv (fun t => cs t / kk) = fun t => -sn t := funext fun t => (cs_div_hasDeriv t).deriv
  have d2 : deriv (fun t : ℝ => -t) = fun _ => -1 := funext fun t => by simp
  have dc : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext fun t => by simp
  have f0 : fderiv ℝ psiV x (EuclideanSpace.single 0 1) = sn (x 0) := by
    rw [fderiv_psiV]
    simp [Gpot, pf, Function.update_apply, d0, d1, d2, dc]
  have f1 : fderiv ℝ psiV x (EuclideanSpace.single 1 1) = -sn (x 1) - sn (x 2) := by
    rw [fderiv_psiV]
    simp [Gpot, pf, Function.update_apply, d0, d1, d2, dc]
    ring
  ext k
  fin_cases k
  · simp [OriginalWording.rotField, f1]
    show _ = sn (x 1) + sn (x 2)
    ring
  · simp [OriginalWording.rotField, f0]
    rfl
  · simp [OriginalWording.rotField]
    rfl

theorem prim_periodic_start : InitialVelocityConditionPeriodic prim := by
  have e : prim = OriginalWording.rotField psiV := funext fun x => (rotField_psiV x).symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e]; exact OriginalWording.rotField_div_free psiV_smooth
  · rw [e]; exact OriginalWording.rotField_smooth psiV_smooth
  · intro x i
    exact CloseReadings.Book.primitive_start_periods x i

theorem prim_minimal : MinimalPeriodOne prim :=
  fun j a ha hp => CloseReadings.Book.primitive_start_minimal j a ha hp

theorem prim_continuous : Continuous prim := prim_periodic_start.smooth.continuous

/-- The decaying copy: the rotation field of the cut-off potential. -/
def primDecay : R3 → R3 := OriginalWording.rotField (OriginalWording.phi * psiV)

theorem primDecay_condition : InitialVelocityConditionDecay primDecay :=
  OriginalWording.rotField_condition
    (show ContDiff ℝ ∞ (OriginalWording.phi * psiV) from OriginalWording.phi_smooth.mul psiV_smooth)
    OriginalWording.phi_compact.mul_right

theorem primDecay_local (x : R3) (hx : ‖x‖ < 1) : primDecay x = prim x := by
  rw [primDecay, OriginalWording.rotField_cutoff_eq x hx, rotField_psiV]

theorem primDecay_continuous : Continuous primDecay := primDecay_condition.smooth.continuous

end WeakClass

#print axioms WeakClass.integral_fc_ne
#print axioms WeakClass.integral_pf_ne
#print axioms WeakClass.prim_periodic_start
#print axioms WeakClass.primDecay_condition
#print axioms WeakClass.primDecay_local
