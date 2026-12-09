import BridgeProof.Bridge

/-!
# The combination lock: cutting links in a network with one sink


Setting as in `Bridge.lean`: `E` a finite-dimensional complex inner product space, `A` the
couplings before the cut, `A'` the couplings after the cut (both symmetric), `w` the sink vector,
`γ > 0`. A state `s` is parked when it lies in `darkSpace A w`.

* `release_law`         : after the cut, the released amount tends to `‖s‖² - ‖P_{D'} s‖²`.
* `release_eq_walk_part`: that amount equals the squared length of the part of `s` in
                          `D'ᗮ`, and `D'ᗮ` is the cut network's walk space.
* `support_stays_dark`  : if the cut does not touch the orbit of a dark state, it stays dark.
* `eigen_support_stays_dark` : the eigen-pattern form (the cut leaves `v` unchanged).
* `kick_criterion`      : a dark eigen-pattern stays dark after the cut exactly when its kick
                          `A' v - A v` is dark for the cut network.
* `odd_is_dark`         : a state that a sink-fixing symmetry `S` sends to minus itself is dark.
* `mirror_cut_opens_nothing` : if every parked state is odd under `S` and the cut keeps `S`, the
                          cut releases nothing.
* `full_key_of_dark_in_walk` : if every dark state of the cut network is visible before the cut,
                          every parked state is released in full.
-/

open scoped InnerProductSpace ComplexConjugate
open Filter Topology NormedSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace BridgeProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A vector the receiver never sees along the walks of `A` is dark. -/
lemma mem_dark_of_inner_pow {A : E →L[ℂ] E} (w : E) (hA : (A : E →ₗ[ℂ] E).IsSymmetric) {z : E}
    (hz : ∀ k : ℕ, ⟪w, (A ^ k) z⟫_ℂ = 0) : z ∈ darkSpace A w := by
  rw [darkSpace, Submodule.mem_orthogonal]
  intro u hu
  unfold walkSpace at hu
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; rw [pow_symm hA]; exact hz k
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- Orthogonality to every walk vector gives darkness (no symmetry needed). -/
lemma mem_dark_of_walk_orth {A : E →L[ℂ] E} (w : E) {z : E}
    (hz : ∀ k : ℕ, ⟪(A ^ k) w, z⟫_ℂ = 0) : z ∈ darkSpace A w := by
  rw [darkSpace, Submodule.mem_orthogonal]
  intro u hu
  unfold walkSpace at hu
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hz k
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-! ## The release law -/

/-- **Release law.** Start the cut network `A'` from any state `s` (for example a state parked in
the old dark subspace). The amount the sink has taken tends to `‖s‖² - ‖P_{D'} s‖²`. -/
theorem release_law {A' : E →L[ℂ] E} (w : E) (γ : ℝ) (hA' : (A' : E →ₗ[ℂ] E).IsSymmetric)
    (hγ : 0 < γ) (s : E) :
    Tendsto (fun t : ℝ => ‖s‖ ^ 2 - ‖exp (t • gen A' w γ) s‖ ^ 2) atTop
      (𝓝 (‖s‖ ^ 2 - ‖(darkSpace A' w).starProjection s‖ ^ 2)) :=
  (norm_sq_tendsto_dark w γ hA' hγ s).const_sub _

/-- The released amount is the squared length of the part of `s` orthogonal to the cut
network's dark subspace, and that orthogonal complement is exactly the cut network's walk space
(the part its sink can see). -/
theorem release_eq_walk_part {A' : E →L[ℂ] E} (w : E) (hA' : (A' : E →ₗ[ℂ] E).IsSymmetric)
    (s : E) :
    ‖s‖ ^ 2 - ‖(darkSpace A' w).starProjection s‖ ^ 2 =
      ‖(darkSpace A' w)ᗮ.starProjection s‖ ^ 2 ∧ (darkSpace A' w)ᗮ = walkSpace A' w := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection s (darkSpace A' w)
  exact ⟨by linarith, walk_eq_dark_orth w hA'⟩

/-! ## The support lemma and its exact converse for eigen-patterns -/

/-- **Support lemma.** If the cut network agrees with the old one on the whole orbit
`v, A v, A² v, …` of a dark state `v`, then `v` is still dark after the cut. -/
theorem support_stays_dark {A A' : E →L[ℂ] E} (w : E) (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
    (hA' : (A' : E →ₗ[ℂ] E).IsSymmetric) {v : E} (hv : v ∈ darkSpace A w)
    (hagree : ∀ k : ℕ, A' ((A ^ k) v) = A ((A ^ k) v)) : v ∈ darkSpace A' w := by
  have hpow : ∀ k : ℕ, (A' ^ k) v = (A ^ k) v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hagree k, ← ContinuousLinearMap.mul_apply,
        ← pow_succ']
  apply mem_dark_of_inner_pow w hA'
  intro k
  rw [hpow k]
  have hmem : ∀ j : ℕ, (A ^ j) v ∈ darkSpace A w := by
    intro j
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact dark_invariant w hA ih
  exact dark_inner_w w (hmem k)

lemma eigen_pow {A : E →L[ℂ] E} {v : E} {μ : ℂ} (heig : A v = μ • v) (k : ℕ) :
    (A ^ k) v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, heig, smul_smul, pow_succ]

/-- **Support lemma, eigen-pattern form.** A dark eigen-pattern that the cut leaves unchanged
(`A' v = A v`, which holds when `v` is zero on both ends of every cut link) stays dark. -/
theorem eigen_support_stays_dark {A A' : E →L[ℂ] E} (w : E) (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
    (hA' : (A' : E →ₗ[ℂ] E).IsSymmetric) {v : E} (hv : v ∈ darkSpace A w) {μ : ℂ}
    (heig : A v = μ • v) (hcut : A' v = A v) : v ∈ darkSpace A' w := by
  apply support_stays_dark w hA hA' hv
  intro k
  rw [eigen_pow heig k, map_smul, map_smul, hcut]

/-- **Kick criterion (exact converse).** For a dark eigen-pattern `v` of the old network, `v` is
still dark after the cut if and only if its kick `A' v - A v` is dark for the cut network. -/
theorem kick_criterion {A A' : E →L[ℂ] E} (w : E) (hA' : (A' : E →ₗ[ℂ] E).IsSymmetric)
    {v : E} (hv : v ∈ darkSpace A w) {μ : ℂ} (heig : A v = μ • v) :
    v ∈ darkSpace A' w ↔ A' v - A v ∈ darkSpace A' w := by
  constructor
  · intro h
    rw [heig]
    exact Submodule.sub_mem _ (dark_invariant w hA' h) (Submodule.smul_mem _ _ h)
  · intro hk
    have step : ∀ k : ℕ, (A' ^ k) v - μ ^ k • v ∈ darkSpace A' w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e : (A' ^ (k + 1)) v - μ ^ (k + 1) • v =
            A' ((A' ^ k) v - μ ^ k • v) + μ ^ k • (A' v - A v) := by
          rw [heig, pow_succ', ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub,
            smul_smul, ← pow_succ]
          abel
        rw [e]
        exact Submodule.add_mem _ (dark_invariant w hA' ih) (Submodule.smul_mem _ _ hk)
    apply mem_dark_of_inner_pow w hA'
    intro k
    have hw0 : ⟪w, v⟫_ℂ = 0 := dark_inner_w w hv
    have hsplit : (A' ^ k) v = μ ^ k • v + ((A' ^ k) v - μ ^ k • v) := by abel
    rw [hsplit, inner_add_right, inner_smul_right, hw0, mul_zero, zero_add]
    exact dark_inner_w w (step k)

/-! ## Symmetry protection -/

/-- **Symmetry protection.** Let `S` be a symmetric operator that commutes with the couplings and
fixes the sink. Every state that `S` sends to minus itself is dark. (No symmetry of `A` needed.) -/
theorem odd_is_dark {A S : E →L[ℂ] E} (w : E) (hS : (S : E →ₗ[ℂ] E).IsSymmetric)
    (hSA : Commute S A) (hSw : S w = w) {v : E} (hv : S v = -v) : v ∈ darkSpace A w := by
  apply mem_dark_of_walk_orth w
  intro k
  have hfix : S ((A ^ k) w) = (A ^ k) w := by
    rw [← ContinuousLinearMap.mul_apply, (hSA.pow_right k).eq, ContinuousLinearMap.mul_apply, hSw]
  have h1 := hS ((A ^ k) w) v
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [hfix, hv, inner_neg_right] at h1
  have h2 : (2 : ℂ) * ⟪(A ^ k) w, v⟫_ℂ = 0 := by linear_combination h1
  simpa using h2

/-- **Mirror cuts open nothing.** If every parked state is odd under a sink-fixing symmetry `S`
and the cut network still commutes with `S`, every parked state is still dark after the cut, so
the released amount is zero. -/
theorem mirror_cut_opens_nothing {A A' S : E →L[ℂ] E} (w : E)
    (hS : (S : E →ₗ[ℂ] E).IsSymmetric) (hSA' : Commute S A') (hSw : S w = w)
    (hD : ∀ v ∈ darkSpace A w, S v = -v) {s : E} (hs : s ∈ darkSpace A w) :
    (darkSpace A' w).starProjection s = s ∧
      ‖s‖ ^ 2 - ‖(darkSpace A' w).starProjection s‖ ^ 2 = 0 := by
  have hdark : s ∈ darkSpace A' w := odd_is_dark w hS hSA' hSw (hD s hs)
  have hP : (darkSpace A' w).starProjection s = s :=
    Submodule.starProjection_eq_self_iff.mpr hdark
  exact ⟨hP, by rw [hP]; ring⟩

/-! ## Full keys -/

/-- **Full key.** If every dark state of the cut network was visible before the cut
(`D' ≤ K`), then every parked state is released in full. -/
theorem full_key_of_dark_in_walk {A A' : E →L[ℂ] E} (w : E)
    (hsub : darkSpace A' w ≤ walkSpace A w) {s : E} (hs : s ∈ darkSpace A w) :
    (darkSpace A' w).starProjection s = 0 ∧
      ‖s‖ ^ 2 - ‖(darkSpace A' w).starProjection s‖ ^ 2 = ‖s‖ ^ 2 := by
  have horth : s ∈ (darkSpace A' w)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' : u ∈ walkSpace A w := hsub hu
    have := (Submodule.mem_orthogonal _ _).1 hs u hu'
    exact this
  have hP : (darkSpace A' w).starProjection s = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr horth
  exact ⟨hP, by rw [hP]; simp⟩

/-- Converse of the full-key statement: if every parked state is released in full, then every
dark state of the cut network was visible before the cut. -/
theorem dark_in_walk_of_full_key {A A' : E →L[ℂ] E} (w : E)
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
    (hfull : ∀ s ∈ darkSpace A w, (darkSpace A' w).starProjection s = 0) :
    darkSpace A' w ≤ walkSpace A w := by
  intro d hd
  rw [← walk_eq_dark_orth w hA, Submodule.mem_orthogonal]
  intro u hu
  have h0 := hfull u hu
  have hu' : u ∈ (darkSpace A' w)ᗮ := (Submodule.starProjection_apply_eq_zero_iff _).mp h0
  have := (Submodule.mem_orthogonal _ _).1 hu' d hd
  rw [← inner_conj_symm, this, map_zero]

/-! ## Write–read reciprocity (the bound half) -/

/-- **Write bound.** Anything written through the sink of the cut network lies in a subspace `K`
(the cut network's walk space). Its overlap with any target `v` is then at most the length of the
part of `v` inside `K`, times its own length. With `K` the cut network's walk space this says:
a key cannot load more of a pattern than it can release. -/
theorem write_bound (K : Submodule ℂ E) {v s : E} (hs : s ∈ K) :
    ‖⟪v, s⟫_ℂ‖ ≤ ‖K.starProjection v‖ * ‖s‖ := by
  have hP : K.starProjection s = s := Submodule.starProjection_eq_self_iff.mpr hs
  have e : ⟪v, s⟫_ℂ = ⟪K.starProjection v, s⟫_ℂ := by
    rw [Submodule.inner_starProjection_left_eq_right, hP]
  rw [e]
  exact norm_inner_le_norm _ _

end BridgeProof
