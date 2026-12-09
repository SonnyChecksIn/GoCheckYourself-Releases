import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Exact routing condition (capture matrix = identity)

Formalisation of the core exact routing statement of the quantum ladder family:

  For parked unit states x_l (one per catcher l), the capture matrix
  Q_(j,l) = q_j(x_l) equals the identity
  if and only if every x_l lies in
  E_l = (storage) ⊓ (wrong-port kernel U_l) ⊓ (bright space K_C).

Setting: V a finite-dimensional complex inner product space (the one-excitation
space, C^N in the source).  G : V →ₗ V is the post-key generator
(G_C = -i H_C - W W*/2 in the source).  A catcher j is represented by its
output amplitude functional φ j : V →ₗ ℂ  (x ↦ w_j* x in the source).

Three layers:

* Layer A (fully proved here, pure linear algebra):
  the "invisible" subspace  U(φ) = ⋂_k ker(φ ∘ G^k),  its G-invariance and
  maximality, the Cayley–Hamilton reduction to k < finrank V, and the fact
  that adding damping at a catcher does not change that catcher's own invisible
  subspace (the "pair exclusion" lemma of the source).

* Layer B (fully proved here, bookkeeping over the analytic bridge):
  a structure `CaptureData` records the three analytic facts the source proves
  on paper (capture is nonnegative; the release law
  Σ_j q_j(x) + res(x) = ‖x‖²; res(x) = 0 iff x is bright; q_j(x) = 0 iff x is
  invisible to catcher j).  From these the iff is proved exactly.

* Layer C (NOT formalised): the analytic bridge itself, i.e. that
  q_j(x) = γ_j ∫_0^∞ |φ_j(e^{tG} x)|² dt satisfies the three facts above.
  It is stated as hypotheses of `CaptureData`, not as axioms.  See the
  accompanying LEAN-NOTE.md.

No `sorry`, no new axioms.  Axiom profile is printed at the end.
-/

open Polynomial Module

namespace ExactRouting

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- States whose every output moment at the port `φ` vanishes:
`U(φ) = ⋂_{k ≥ 0} ker (φ ∘ G^k)`. -/
def invisible (G : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) : Submodule ℂ V :=
  ⨅ k : ℕ, LinearMap.ker (φ ∘ₗ (G ^ k))

/-- The truncated version using only moments `k < N`. -/
def invisibleUpTo (N : ℕ) (G : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) : Submodule ℂ V :=
  ⨅ (k : ℕ) (_ : k < N), LinearMap.ker (φ ∘ₗ (G ^ k))

theorem mem_invisible {G : V →ₗ[ℂ] V} {φ : V →ₗ[ℂ] ℂ} {x : V} :
    x ∈ invisible G φ ↔ ∀ k : ℕ, φ ((G ^ k) x) = 0 := by
  simp [invisible, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_invisibleUpTo {N : ℕ} {G : V →ₗ[ℂ] V} {φ : V →ₗ[ℂ] ℂ} {x : V} :
    x ∈ invisibleUpTo N G φ ↔ ∀ k : ℕ, k < N → φ ((G ^ k) x) = 0 := by
  simp [invisibleUpTo, Submodule.mem_iInf, LinearMap.mem_ker]

theorem invisible_le_invisibleUpTo (N : ℕ) (G : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) :
    invisible G φ ≤ invisibleUpTo N G φ := by
  intro x hx
  rw [mem_invisibleUpTo]
  intro k _
  exact mem_invisible.1 hx k

/-- Invisible states are inside the port kernel. -/
theorem invisible_le_ker (G : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) :
    invisible G φ ≤ LinearMap.ker φ := by
  intro x hx
  have h := mem_invisible.1 hx 0
  simpa using h

/-- The invisible subspace is `G`-invariant. -/
theorem invisible_mapsTo (G : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) {x : V}
    (hx : x ∈ invisible G φ) : G x ∈ invisible G φ := by
  rw [mem_invisible] at hx ⊢
  intro k
  have h := hx (k + 1)
  rwa [pow_succ, Module.End.mul_apply] at h

/-- Maximality: every `G`-invariant subspace inside `ker φ` is invisible. -/
theorem le_invisible_of_invariant (G : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ)
    (S : Submodule ℂ V) (hS : ∀ x ∈ S, G x ∈ S) (hker : S ≤ LinearMap.ker φ) :
    S ≤ invisible G φ := by
  intro x hx
  rw [mem_invisible]
  intro k
  have hmem : ∀ k : ℕ, (G ^ k) x ∈ S := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hS _ ih
  exact LinearMap.mem_ker.1 (hker (hmem k))

/-- Damping-invariance ("pair exclusion" lemma of the source): adding a rank-one
term `c • (φ x) • u` to the generator, driven by the same port `φ`, does not
change the port's own invisible subspace.  In the source this is
"adding damping at a wrong catcher does not change the all-wrong-output
invisible subspace". -/
theorem invisible_add_damping (G : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) (u : V) (c : ℂ) :
    invisible (G - c • LinearMap.smulRight φ u) φ = invisible G φ := by
  apply le_antisymm
  · apply le_invisible_of_invariant
    · intro x hx
      have h0 : φ x = 0 := LinearMap.mem_ker.1 (invisible_le_ker _ _ hx)
      have : G x = (G - c • LinearMap.smulRight φ u) x + c • φ x • u := by
        simp [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]
      rw [this, h0, zero_smul, smul_zero, add_zero]
      exact invisible_mapsTo _ _ hx
    · exact invisible_le_ker _ _
  · apply le_invisible_of_invariant
    · intro x hx
      have h0 : φ x = 0 := LinearMap.mem_ker.1 (invisible_le_ker _ _ hx)
      have : (G - c • LinearMap.smulRight φ u) x = G x := by
        simp [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, h0]
      rw [this]
      exact invisible_mapsTo _ _ hx
    · exact invisible_le_ker _ _

/-- Cayley–Hamilton reduction: on a space of finite rank `N`, the moments `k < N`
already decide invisibility. -/
theorem invisibleUpTo_finrank_eq [FiniteDimensional ℂ V]
    (G : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] ℂ) :
    invisibleUpTo (finrank ℂ V) G φ = invisible G φ := by
  apply le_antisymm
  · intro x hx
    rw [mem_invisibleUpTo] at hx
    rw [mem_invisible]
    intro k
    -- Cayley–Hamilton: G^k = aeval G (X^k %ₘ charpoly G)
    have hmonic : (LinearMap.charpoly G).Monic := LinearMap.charpoly_monic G
    have hdeg : (LinearMap.charpoly G).natDegree = finrank ℂ V :=
      LinearMap.charpoly_natDegree G
    have hCH : aeval G (LinearMap.charpoly G) = 0 := LinearMap.aeval_self_charpoly G
    have hsplit : (X ^ k : ℂ[X]) =
        (X ^ k) %ₘ LinearMap.charpoly G
          + LinearMap.charpoly G * ((X ^ k) /ₘ LinearMap.charpoly G) :=
      (modByMonic_add_div (X ^ k) (LinearMap.charpoly G)).symm
    have hpow : G ^ k = aeval G ((X ^ k) %ₘ LinearMap.charpoly G) := by
      have := congrArg (aeval G) hsplit
      rw [map_add, map_mul, hCH, zero_mul, add_zero] at this
      simpa using this
    by_cases hr : (X ^ k) %ₘ LinearMap.charpoly G = 0
    · rw [hpow, hr, map_zero]
      simp
    · have hlt : ((X ^ k) %ₘ LinearMap.charpoly G).natDegree < finrank ℂ V := by
        rw [← hdeg]
        exact natDegree_lt_natDegree hr (degree_modByMonic_lt (X ^ k) hmonic)
      rw [hpow, aeval_eq_sum_range' hlt, LinearMap.sum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [LinearMap.smul_apply, map_smul, hx i hi, smul_zero]
  · exact invisible_le_invisibleUpTo _ _ _

end Algebraic

section Capture

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The analytic facts the source proves on paper about eventual capture,
packaged as data.  `q j x` is the eventual probability captured at port `j`
from initial state `x`; `res x` is the eventual residual (the part that never
leaves); `bright` is the bright space `K_C` after the key. -/
structure CaptureData (G : V →ₗ[ℂ] V) (φ : J → V →ₗ[ℂ] ℂ) where
  q : J → V → ℝ
  res : V → ℝ
  bright : Submodule ℂ V
  q_nonneg : ∀ j x, 0 ≤ q j x
  res_nonneg : ∀ x, 0 ≤ res x
  /-- The release law: total capture plus residual is the initial norm. -/
  balance : ∀ x, (∑ j, q j x) + res x = ‖x‖ ^ 2
  /-- The residual vanishes exactly on the bright space. -/
  res_eq_zero_iff : ∀ x, res x = 0 ↔ x ∈ bright
  /-- The analytic bridge: zero capture at a port iff all output moments vanish. -/
  q_eq_zero_iff : ∀ j x, q j x = 0 ↔ x ∈ invisible G (φ j)

variable {G : V →ₗ[ℂ] V} {φ : J → V →ₗ[ℂ] ℂ}

/-- The wrong-port kernel `U_l`: invisible to every catcher other than `l`. -/
def wrongPortKernel (G : V →ₗ[ℂ] V) (φ : J → V →ₗ[ℂ] ℂ) (l : J) : Submodule ℂ V :=
  ⨅ (j : J) (_ : j ≠ l), invisible G (φ j)

theorem mem_wrongPortKernel {l : J} {x : V} :
    x ∈ wrongPortKernel G φ l ↔ ∀ j, j ≠ l → x ∈ invisible G (φ j) := by
  simp [wrongPortKernel, Submodule.mem_iInf]

/-- The routing space `E_l = storage ⊓ U_l ⊓ K_C`. -/
def routingSpace (C : CaptureData G φ) (storage : Submodule ℂ V) (l : J) : Submodule ℂ V :=
  storage ⊓ wrongPortKernel G φ l ⊓ C.bright

theorem mem_routingSpace {C : CaptureData G φ} {storage : Submodule ℂ V} {l : J} {x : V} :
    x ∈ routingSpace C storage l ↔
      x ∈ storage ∧ (∀ j, j ≠ l → x ∈ invisible G (φ j)) ∧ x ∈ C.bright := by
  simp [routingSpace, Submodule.mem_inf, mem_wrongPortKernel, and_assoc]

/-- The capture matrix `Q_(j,l) = q_j(x_l)` is the identity. -/
def CaptureIsIdentity (C : CaptureData G φ) (x : J → V) : Prop :=
  ∀ j l, C.q j (x l) = if j = l then 1 else 0

/-- One column: full capture at its own port and none elsewhere iff bright and
invisible to every wrong port. -/
theorem column_iff (C : CaptureData G φ) (l : J) {x : V} (hunit : ‖x‖ = 1) :
    (∀ j, C.q j x = if j = l then 1 else 0) ↔
      ((∀ j, j ≠ l → x ∈ invisible G (φ j)) ∧ x ∈ C.bright) := by
  have hbal := C.balance x
  rw [hunit, one_pow] at hbal
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have := h j
      rw [if_neg hj] at this
      exact (C.q_eq_zero_iff j x).1 this
    · have hsum : (∑ j, C.q j x) = 1 := by
        rw [Finset.sum_eq_single l]
        · simpa using h l
        · intro b _ hb
          have := h b
          rwa [if_neg hb] at this
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hsum] at hbal
      have : C.res x = 0 := by linarith
      exact (C.res_eq_zero_iff x).1 this
  · rintro ⟨hinv, hbright⟩ j
    have hzero : ∀ b, b ≠ l → C.q b x = 0 := fun b hb =>
      (C.q_eq_zero_iff b x).2 (hinv b hb)
    have hres : C.res x = 0 := (C.res_eq_zero_iff x).2 hbright
    have hsum : (∑ j, C.q j x) = C.q l x := by
      rw [Finset.sum_eq_single l]
      · intro b _ hb; exact hzero b hb
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hsum, hres, add_zero] at hbal
    by_cases hjl : j = l
    · subst hjl; simpa using hbal
    · rw [if_neg hjl]; exact hzero j hjl

/-- **Exact routing condition.**  For parked unit states `x l` (one per catcher),
the capture matrix is the identity iff every `x l` lies in its routing space
`E_l = storage ⊓ U_l ⊓ K_C`. -/
theorem captureIsIdentity_iff (C : CaptureData G φ) (storage : Submodule ℂ V)
    (x : J → V) (hpark : ∀ l, x l ∈ storage) (hunit : ∀ l, ‖x l‖ = 1) :
    CaptureIsIdentity C x ↔ ∀ l, x l ∈ routingSpace C storage l := by
  unfold CaptureIsIdentity
  constructor
  · intro h l
    rw [mem_routingSpace]
    refine ⟨hpark l, ?_⟩
    exact (column_iff C l (hunit l)).1 (fun j => h j l)
  · intro h j l
    have hl := (mem_routingSpace.1 (h l)).2
    exact (column_iff C l (hunit l)).2 hl j

/-- Existence form: some choice of parked unit states routes exactly iff every
routing space is nonzero. -/
theorem exists_route_iff (C : CaptureData G φ) (storage : Submodule ℂ V) :
    (∃ x : J → V, (∀ l, x l ∈ storage) ∧ (∀ l, ‖x l‖ = 1) ∧ CaptureIsIdentity C x) ↔
      ∀ l, routingSpace C storage l ≠ ⊥ := by
  constructor
  · rintro ⟨x, hpark, hunit, hQ⟩ l
    have hx := ((captureIsIdentity_iff C storage x hpark hunit).1 hQ) l
    intro hbot
    rw [hbot, Submodule.mem_bot] at hx
    have := hunit l
    rw [hx, norm_zero] at this
    exact zero_ne_one this
  · intro h
    have hne : ∀ l, ∃ y, y ∈ routingSpace C storage l ∧ y ≠ 0 := fun l => by
      obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (h l)
      exact ⟨y, hy, hy0⟩
    choose y hy using hne
    refine ⟨fun l => ((‖y l‖⁻¹ : ℝ) : ℂ) • y l, ?_, ?_, ?_⟩
    · intro l
      exact Submodule.smul_mem _ _ (mem_routingSpace.1 (hy l).1).1
    · intro l
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hy l).2)
    · have hunit : ∀ l, ‖((‖y l‖⁻¹ : ℝ) : ℂ) • y l‖ = 1 := by
        intro l
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hy l).2)
      have hpark : ∀ l, ((‖y l‖⁻¹ : ℝ) : ℂ) • y l ∈ storage := fun l =>
        Submodule.smul_mem _ _ (mem_routingSpace.1 (hy l).1).1
      rw [captureIsIdentity_iff C storage _ hpark hunit]
      intro l
      exact Submodule.smul_mem _ _ (hy l).1

/-- Distinct routing spaces for distinct catchers meet only in `0`
(the orthogonality statement of the source is stronger; this is the part
that follows from the kernel conditions alone). -/
theorem routingSpace_inf_eq_bot (C : CaptureData G φ) (storage : Submodule ℂ V)
    {l m : J} (hlm : l ≠ m) :
    routingSpace C storage l ⊓ routingSpace C storage m = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨hl, hm⟩ := hx
  have hbright := (mem_routingSpace.1 hl).2.2
  -- x is invisible to m (from E_l, since m ≠ l) and to l (from E_m, since l ≠ m)
  have hinv : ∀ j, x ∈ invisible G (φ j) := by
    intro j
    by_cases hj : j = l
    · subst hj
      exact (mem_routingSpace.1 hm).2.1 j hlm
    · exact (mem_routingSpace.1 hl).2.1 j hj
  have hq : ∀ j, C.q j x = 0 := fun j => (C.q_eq_zero_iff j x).2 (hinv j)
  have hres : C.res x = 0 := (C.res_eq_zero_iff x).2 hbright
  have hbal := C.balance x
  rw [Finset.sum_eq_zero (fun j _ => hq j), hres, add_zero] at hbal
  have : ‖x‖ = 0 := by
    have h2 : ‖x‖ ^ 2 = 0 := hbal.symm
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  exact norm_eq_zero.1 this

end Capture

/-! ## Planted false statement, refuted

The shortcut "bright alone is enough" (dropping the wrong-port condition) is
false.  Concrete witness: `V = ℂ`, two ports both reading the whole state,
each capturing half.  The unit state `1` is bright, yet the capture matrix is
the all-halves matrix, not the identity. -/

section Counterexample

/-- Two identical ports on `ℂ`, each capturing half the probability. -/
noncomputable def halfSplit : CaptureData (J := Fin 2) (V := ℂ) 0 (fun _ => LinearMap.id) where
  q := fun _ x => ‖x‖ ^ 2 / 2
  res := fun _ => 0
  bright := ⊤
  q_nonneg := fun _ x => by positivity
  res_nonneg := fun _ => le_rfl
  balance := fun x => by simp; ring
  res_eq_zero_iff := fun x => by simp
  q_eq_zero_iff := fun j x => by
    rw [mem_invisible]
    constructor
    · intro h k
      have : ‖x‖ = 0 := by
        have h2 : ‖x‖ ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff two_ne_zero |>.1 h2
      have hx : x = 0 := norm_eq_zero.1 this
      simp [hx]
    · intro h
      have := h 0
      simp at this
      simp [this]

/-- The planted shortcut fails: bright parked unit states need not route. -/
theorem planted_shortcut_fails :
    ¬ (∀ (x : Fin 2 → ℂ), (∀ l, ‖x l‖ = 1) → (∀ l, x l ∈ halfSplit.bright) →
        CaptureIsIdentity halfSplit x) := by
  intro h
  have hQ := h (fun _ => 1) (fun _ => by simp) (fun _ => Submodule.mem_top)
  have := hQ 0 1
  norm_num [halfSplit] at this

end Counterexample

end ExactRouting

#print axioms ExactRouting.invisible_add_damping
#print axioms ExactRouting.invisibleUpTo_finrank_eq
#print axioms ExactRouting.column_iff
#print axioms ExactRouting.captureIsIdentity_iff
#print axioms ExactRouting.exists_route_iff
#print axioms ExactRouting.routingSpace_inf_eq_bot
#print axioms ExactRouting.planted_shortcut_fails
