import TheoremI.Model

/-!
# Theorem I: the obstruction is preserved under adjoining a package that passes the per-step test

23 October 2026. Source: `induction-candidate-001/THEOREM.md`, Section 3 (Theorem I),
Section 2 (Lemmas I.1, I.2), Section 5 (Proposition I.5); `union-theory-001/THEOREM.md`, Section 5 (Theorem P) and
Section 6 (Proposition 6).

* `ENS.Psi_sel_mul`           : the one computation inside Theorem P: `Ψ_Φ(s' · w) = Ψ_φ(φ'_{s'} · w)`.
* `ENS.IsPseudoCompletion.union` : **Theorem P** (two packages): the product polynomials
  `Φ_s = φa_{s ∩ S₁} · φb_{s ∩ S₂}` pseudo-complete the union.
* `ENS.theoremI_step`         : **Theorem I, the step**: `E_{≤k}` pseudo-completable (with any `Φ`) and `E_{k+1}`
  passing give `1 ∉ C_D(F, E_{≤k} ∪ E_{k+1})`, witnessed by the explicit product design, and the union is
  pseudo-completable with the product polynomials, so the induction continues.
* `ENS.theoremI`              : **Theorem I** for a list of packages: all pass ⇒ the union of all of them is
  pseudo-completable with the product polynomials `Φ_{s_1 … s_k} = Π_i φ^i_{s_i}`, hence has no degree-`D`
  extended refutation (`ENS.theoremI_not_hasExtRefutation`), for every prefix (`ENS.theoremI_prefix`).
* `ENS.theoremI_D5`           : the case `D = 5` (the degree-five obstruction).
* `ENS.ellPhi_base_row`, `ENS.isPseudoCompletion_of_companions` : **Lemma I.1** (base rows with selector
  multipliers are automatic; only companion rows need checking).
* `ENS.IsPseudoCompletion.truncate` : **Lemma I.2** in general form (`φ_s := 0` is admissible for every `s`
  larger than any selector part occurring in a companion row).
* `ENS.forced_refusal`, `ENS.forced_refusal_step`, `ENS.one_mem_C_unionList_of_mem_sup` : **Proposition I.5**.
-/

open Finset
open scoped Pointwise

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α] (old : Finset α)

/-! ## A general extensionality principle on supports -/

/-- Linear maps agreeing on the monomials satisfying `P` agree on polynomials supported on such monomials. -/
theorem Poly.linearMap_ext_support {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {f g : Poly α →ₗ[ZMod 2] M} {P : Mono α → Prop} (h : ∀ m : Mono α, P m → f (X m) = g (X m))
    {p : Poly α} (hp : ∀ m ∈ p.coeff.support, P m) : f p = g p := by
  rw [eq_sum_X p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, h m (hp m hm)]

/-- `Ψ_φ` is the identity on `A` when `φ_1 = 1`. -/
theorem Psi_eq_self_of_varsIn {φ : Finset α → Poly α} (h1 : φ ∅ = 1) {p : Poly α} (hp : p.VarsIn old) :
    Psi old φ p = p := by
  refine Poly.linearMap_ext_varsIn (f := Psi old φ) (g := LinearMap.id) ?_ hp
  intro m hm
  rw [Psi_X, LinearMap.id_apply]
  have h2 : m.s \ old = ∅ := Finset.sdiff_eq_empty_iff_subset.2 hm
  have h3 : m.s ∩ old = m.s := Finset.inter_eq_left.2 hm
  rw [h2, h3, h1, one_mul]

/-! ## The one computation inside Theorem P -/

/-- **The computation inside Theorem P.** If `Φ_{s ⊔ t} = φ_t · ψ_s` for `s ⊆ S_b` and `t ⊆ S_a` (selectors of
two packages), `ψ_s ∈ A`, and `p` is a polynomial over the old variables and `S_a`, then
`Ψ_Φ (X s · p) = Ψ_φ (ψ_s · p)` ("linearity in the old monomials of `w`" in the written proof). -/
theorem Psi_sel_mul {Sa Sb : Finset α} {Φ φ ψ : Finset α → Poly α}
    (hΦ : ∀ s t, s ⊆ Sb → t ⊆ Sa → Φ (s ∪ t) = φ t * ψ s)
    (hψ : ∀ s, (ψ s).VarsIn old) (hSb : Disjoint Sb old)
    {s : Finset α} (hs : s ⊆ Sb) {p : Poly α} (hp : p.VarsIn (old ∪ Sa)) :
    Psi old Φ (X ⟨s⟩ * p) = Psi old φ (ψ s * p) := by
  rw [Psi_old_mul old φ (hψ s) p]
  have hsold : Disjoint s old := Finset.disjoint_of_subset_left hs hSb
  refine Poly.linearMap_ext_varsIn (f := (Psi old Φ).comp (LinearMap.mulLeft (ZMod 2) (X ⟨s⟩)))
    (g := (LinearMap.mulLeft (ZMod 2) (ψ s)).comp (Psi old φ)) ?_ hp
  intro m hm
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, X_mul_X, Psi_X, Mono.mul_s]
  have h1 : (s ∪ m.s) \ old = s ∪ m.s \ old := by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_iff_disjoint.2 hsold]
  have h2 : (s ∪ m.s) ∩ old = m.s ∩ old := by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hsold, Finset.empty_union]
  have h3 : m.s \ old ⊆ Sa := sdiff_le_iff.2 hm
  rw [h1, h2, hΦ s (m.s \ old) hs h3]
  ring

/-! ## Theorem P: the product polynomials pseudo-complete the union -/

/-- The product polynomials of two pseudo-completions: `Φ_s = φa_{s ∩ S₁} · φb_{s ∩ S₂}`. -/
def prodPhi (S₁ S₂ : Finset α) (φa φb : Finset α → Poly α) : Finset α → Poly α :=
  fun s => φa (s ∩ S₁) * φb (s ∩ S₂)

/-- A row `X m · f` of a package with generators over `old ∪ S_a`, with a multiplier over
`old ∪ S_a ∪ S_b`, is killed by `ℓ₀ ∘ Ψ_Φ` whenever `ℓ₀ ∘ Ψ_φ` kills `W_D` of that package and `Φ` splits as
`φ · ψ` with `ψ` of bounded degree. -/
theorem kills_row_aux {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {Ga : List (Gen α)} {Sa Sb : Finset α}
    {Φ φ ψ : Finset α → Poly α}
    (hΦ : ∀ s t, s ⊆ Sb → t ⊆ Sa → Φ (s ∪ t) = φ t * ψ s)
    (hψv : ∀ s, (ψ s).VarsIn old) (hψd : ∀ s, (ψ s).DegLE s.card) (hSb : Disjoint Sb old)
    (hkill : ∀ p ∈ W D Ga (old ∪ Sa), ℓ₀ (Psi old φ p) = 0)
    {f : Gen α} (hf : f ∈ Ga) (hfv : f.poly.VarsIn (old ∪ Sa)) {m : Mono α}
    (hm : m.s ⊆ old ∪ Sa ∪ Sb) (hd : m.deg + f.charge ≤ D) :
    ℓ₀ (Psi old Φ (X m * f.poly)) = 0 := by
  -- split the multiplier: `m = s₂ ⊔ m₁` with `s₂ = m ∩ S_b`, `m₁ = m \ S_b`
  set s₂ : Finset α := m.s ∩ Sb with hs₂
  set m₁ : Finset α := m.s \ Sb with hm₁
  have hsplit : (⟨s₂⟩ : Mono α) * ⟨m₁⟩ = m := by
    apply Mono.ext
    simp only [Mono.mul_s, hs₂, hm₁]
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  have hm₁U : m₁ ⊆ old ∪ Sa := by
    rw [hm₁, sdiff_le_iff]
    intro v hv
    rcases Finset.mem_union.1 (hm hv) with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ h
  have hcard : m₁.card + s₂.card = m.deg := by
    rw [hm₁, hs₂, Mono.deg, ← Finset.sdiff_inter_self_left m.s Sb]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have hw : (X ⟨m₁⟩ * f.poly).VarsIn (old ∪ Sa) := (Poly.varsIn_X hm₁U).mul hfv
  rw [← hsplit, ← X_mul_X, mul_assoc,
    Psi_sel_mul old hΦ hψv hSb Finset.inter_subset_right hw]
  apply hkill
  exact mul_row_mem_W (hψd s₂) ((hψv s₂).mono Finset.subset_union_left) hf hm₁U (by simp only [Mono.deg]; omega)

/-- **Theorem P (union-theory-001, Section 5), two packages.**  If `E₁` and `E₂` are `ℓ₀`-pseudo-completable
at budget `D` with `φa`, `φb`, and their selectors are fresh (disjoint from each other and from the old
variables), then their union is `ℓ₀`-pseudo-completable with the product polynomials
`Φ_s = φa_{s ∩ S₁} · φb_{s ∩ S₂}`. -/
theorem IsPseudoCompletion.union {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    {E₁ E₂ : Package α} {φa φb : Finset α → Poly α}
    (h₁ : IsPseudoCompletion old ℓ₀ D F E₁ φa) (h₂ : IsPseudoCompletion old ℓ₀ D F E₂ φb)
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hE₁ : E₁.GensIn old) (hE₂ : E₂.GensIn old)
    (hS₁ : Disjoint old E₁.sel) (hS₂ : Disjoint old E₂.sel) (h12 : Disjoint E₁.sel E₂.sel) :
    IsPseudoCompletion old ℓ₀ D F (E₁.union E₂) (prodPhi E₁.sel E₂.sel φa φb) := by
  set S₁ := E₁.sel with hS₁def
  set S₂ := E₂.sel with hS₂def
  -- the two splitting identities for `Φ`
  have hΦ₁ : ∀ s t, s ⊆ S₂ → t ⊆ S₁ → prodPhi S₁ S₂ φa φb (s ∪ t) = φa t * φb s := by
    intro s t hs ht
    simp only [prodPhi, Finset.union_inter_distrib_right]
    rw [Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hs h12.symm),
      Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left ht h12),
      Finset.inter_eq_left.2 hs, Finset.inter_eq_left.2 ht, Finset.empty_union, Finset.union_empty]
  have hΦ₂ : ∀ s t, s ⊆ S₁ → t ⊆ S₂ → prodPhi S₁ S₂ φa φb (s ∪ t) = φb t * φa s := by
    intro s t hs ht
    simp only [prodPhi, Finset.union_inter_distrib_right]
    rw [Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hs h12),
      Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left ht h12.symm),
      Finset.inter_eq_left.2 hs, Finset.inter_eq_left.2 ht, Finset.empty_union, Finset.union_empty,
      mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [prodPhi, h₁.one, h₂.one]
  · intro s; exact (h₁.vars _).mul (h₂.vars _)
  · intro s
    refine ((h₁.deg _).mul (h₂.deg _)).mono ?_
    have hdisj : Disjoint (s ∩ S₁) (s ∩ S₂) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right h12)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  · -- every admitted row of the union is killed
    intro p hp
    have : Wext old D F (E₁.union E₂) ≤ LinearMap.ker (ℓ₀.comp (Psi old (prodPhi S₁ S₂ φa φb))) := by
      rw [Wext, W, Submodule.span_le]
      rintro q ⟨f, hf, m, hm, hd, rfl⟩
      rw [Package.gens_union, Package.sel_union, ← List.append_assoc] at *
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      have hm' : m.s ⊆ old ∪ S₁ ∪ S₂ := by rw [Finset.union_assoc]; exact hm
      rcases List.mem_append.1 hf with hf₁ | hf₂
      · -- a base row or a companion row of `E₁`
        have hfv : f.poly.VarsIn (old ∪ S₁) := by
          rcases List.mem_append.1 hf₁ with h | h
          · exact (hF f h).mono Finset.subset_union_left
          · exact hE₁ f h
        exact kills_row_aux old hΦ₁ h₂.vars h₂.deg hS₂.symm h₁.kills hf₁ hfv
          hm' hd
      · -- a companion row of `E₂`
        have hfv : f.poly.VarsIn (old ∪ S₂) := hE₂ f hf₂
        have hf' : f ∈ F ++ E₂.gens := List.mem_append_right _ hf₂
        exact kills_row_aux old hΦ₂ h₁.vars h₁.deg hS₁.symm h₂.kills hf' hfv
          (by rw [Finset.union_assoc, Finset.union_comm S₂ S₁, ← Finset.union_assoc]; exact hm') hd
    exact LinearMap.mem_ker.1 (this hp)

/-! ## Theorem I -/

/-- **Theorem I, the step (induction-candidate-001 THEOREM.md, Section 3).**  Let `ℓ₀ 1 = 1`.  If the union
`E_{≤k}` of the packages adjoined so far is `ℓ₀`-pseudo-completable at budget `D` (with any polynomials `Φ`, for
instance the product polynomials of the previous steps) and `E_{k+1}` passes the per-step condition for `ℓ₀`
(is `ℓ₀`-pseudo-completable with `φ`), then `1 ∉ C_D(F, E_{≤k} ∪ E_{k+1})`, witnessed by the explicit design
`ℓ₀ ∘ Ψ_{Φ·φ}`, and `E_{≤k} ∪ E_{k+1}` is `ℓ₀`-pseudo-completable with the product polynomials, so the induction
continues. -/
theorem theoremI_step {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} (h1 : ℓ₀ 1 = 1) {D : ℕ} {F : List (Gen α)}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) {Ek Enext : Package α} {Φ φ : Finset α → Poly α}
    (hk : IsPseudoCompletion old ℓ₀ D F Ek Φ) (hnext : IsPseudoCompletion old ℓ₀ D F Enext φ)
    (hEk : Ek.GensIn old) (hEnext : Enext.GensIn old)
    (hSk : Disjoint old Ek.sel) (hSnext : Disjoint old Enext.sel) (hdisj : Disjoint Ek.sel Enext.sel) :
    IsPseudoCompletion old ℓ₀ D F (Ek.union Enext) (prodPhi Ek.sel Enext.sel Φ φ) ∧
    IsDesign old (ellPhi old ℓ₀ (prodPhi Ek.sel Enext.sel Φ φ)) D F (Ek.union Enext) ∧
    ¬ HasExtRefutation old D F (Ek.union Enext) := by
  have hu := hk.union old hnext hF hEk hEnext hSk hSnext hdisj
  exact ⟨hu, hu.isDesign old h1, not_hasExtRefutation_of_isDesign old (hu.isDesign old h1)⟩

/-- The union of a list of packages (all blocks of all of them). -/
def Package.unionList : List (Package α) → Package α
  | [] => Package.empty
  | E :: Es => E.union (Package.unionList Es)

/-- The product polynomials of a list of pseudo-completions: `Φ_{s_1 … s_k} = Π_i φ^i_{s_i}`, where `s_i` is the
part of the selector monomial inside the selectors of the `i`-th package. -/
def prodPhiList : List (Package α × (Finset α → Poly α)) → (Finset α → Poly α)
  | [] => fun _ => 1
  | x :: rest => prodPhi x.1.sel (Package.unionList (rest.map Prod.fst)).sel x.2 (prodPhiList rest)

@[simp] theorem Package.unionList_nil : Package.unionList ([] : List (Package α)) = Package.empty := rfl
@[simp] theorem Package.unionList_cons (E : Package α) (Es : List (Package α)) :
    Package.unionList (E :: Es) = E.union (Package.unionList Es) := rfl

theorem Package.mem_sel_unionList (Es : List (Package α)) (v : α) :
    v ∈ (Package.unionList Es).sel ↔ ∃ E ∈ Es, v ∈ E.sel := by
  induction Es with
  | nil => simp
  | cons E Es ih => simp [ih, or_and_right, exists_or]

theorem Package.mem_gens_unionList (Es : List (Package α)) (g : Gen α) :
    g ∈ (Package.unionList Es).gens ↔ ∃ E ∈ Es, g ∈ E.gens := by
  induction Es with
  | nil => simp
  | cons E Es ih => simp [ih, or_and_right, exists_or]

theorem Package.gensIn_unionList {Es : List (Package α)} (h : ∀ E ∈ Es, E.GensIn old) :
    (Package.unionList Es).GensIn old := by
  intro g hg
  obtain ⟨E, hE, hgE⟩ := (Package.mem_gens_unionList Es g).1 hg
  refine (h E hE g hgE).mono (Finset.union_subset_union_right ?_)
  intro v hv
  exact (Package.mem_sel_unionList Es v).2 ⟨E, hE, hv⟩

theorem Package.disjoint_old_sel_unionList {Es : List (Package α)} (h : ∀ E ∈ Es, Disjoint old E.sel) :
    Disjoint old (Package.unionList Es).sel := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨E, hE, hvE⟩ := (Package.mem_sel_unionList Es v).1 hv'
  exact Finset.disjoint_left.1 (h E hE) hv hvE

theorem Package.disjoint_sel_unionList {E : Package α} {Es : List (Package α)}
    (h : ∀ E' ∈ Es, Disjoint E.sel E'.sel) : Disjoint E.sel (Package.unionList Es).sel := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨E', hE', hvE'⟩ := (Package.mem_sel_unionList Es v).1 hv'
  exact Finset.disjoint_left.1 (h E' hE') hv hvE'

/-- The base case: the empty package is pseudo-completable with `φ ≡ 1` for every base design. -/
theorem isPseudoCompletion_empty {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old) :
    IsPseudoCompletion old ℓ₀ D F Package.empty (fun _ => 1) := by
  refine ⟨rfl, fun _ => Poly.varsIn_one, fun _ => Poly.degLE_one, ?_⟩
  intro p hp
  rw [← R_eq_Wext_empty] at hp
  have hpA : p.VarsIn old := (R_le_C old D hF Package.empty hp).2
  rw [Psi_eq_self_of_varsIn old rfl hpA]
  exact hℓ.2 p hp

/-- **Theorem I (induction-candidate-001 THEOREM.md, Section 3), list form.**  Let `F` be a base, `ℓ₀` a base
design at budget `D`, and `E_1, …, E_k` complete packages with fresh selectors (pairwise disjoint, disjoint
from the old variables, every generator of `E_i` over `V_0 ∪ S_i`), each `ℓ₀`-pseudo-completable at budget `D`
with polynomials `φ^i`.  Then the union `E_1 ∪ … ∪ E_k` is `ℓ₀`-pseudo-completable with the product polynomials
`Φ_{s_1 … s_k} = Π_i φ^i_{s_i}`. -/
theorem theoremI {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ D F x.1 x.2) :
    IsPseudoCompletion old ℓ₀ D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) := by
  induction L with
  | nil => exact isPseudoCompletion_empty old hℓ hF
  | cons x rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpair
    have hrest := ih (fun y hy => hgens y (List.mem_cons_of_mem _ hy))
      (fun y hy => hold y (List.mem_cons_of_mem _ hy)) hpair.2
      (fun y hy => heach y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, Package.unionList_cons, prodPhiList]
    refine (heach x (List.mem_cons_self ..)).union old hrest hF (hgens x (List.mem_cons_self ..))
      (Package.gensIn_unionList old fun E hE => ?_) (hold x (List.mem_cons_self ..))
      (Package.disjoint_old_sel_unionList old fun E hE => ?_)
      (Package.disjoint_sel_unionList fun E' hE' => ?_)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE
      exact hgens y (List.mem_cons_of_mem _ hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE
      exact hold y (List.mem_cons_of_mem _ hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE'
      exact hpair.1 _ (List.mem_map.2 ⟨y, hy, rfl⟩)

/-- **Theorem I, the conclusion.** Under the hypotheses of `theoremI`, the union `E_1 ∪ … ∪ E_k` (every block
of every package, cross rows included) has no extended Nullstellensatz refutation of degree `D`:
`1 ∉ C_D(F, E_1 ∪ … ∪ E_k)`, witnessed by the explicit design `ℓ(m₀ s_1 … s_k) = ℓ₀(φ^1_{s_1} ⋯ φ^k_{s_k} m₀)`. -/
theorem theoremI_not_hasExtRefutation {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ D F x.1 x.2) :
    IsDesign old (ellPhi old ℓ₀ (prodPhiList L)) D F (Package.unionList (L.map Prod.fst)) ∧
    ¬ HasExtRefutation old D F (Package.unionList (L.map Prod.fst)) := by
  have h := theoremI old hℓ hF L hgens hold hpair heach
  exact ⟨h.isDesign old hℓ.1, not_hasExtRefutation_of_isDesign old (h.isDesign old hℓ.1)⟩

/-- **Preservation.** The obstruction holds for every prefix `E_1 ∪ … ∪ E_i`: adjoining the next passing package
never destroys it. -/
theorem theoremI_prefix {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ D F x.1 x.2) (i : ℕ) :
    ¬ HasExtRefutation old D F (Package.unionList ((L.take i).map Prod.fst)) := by
  have hsub : ∀ x ∈ L.take i, x ∈ L := fun x hx => List.mem_of_mem_take hx
  refine (theoremI_not_hasExtRefutation old hℓ hF (L.take i) (fun x hx => hgens x (hsub x hx))
    (fun x hx => hold x (hsub x hx)) ?_ (fun x hx => heach x (hsub x hx))).2
  exact List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist i L)) hpair

/-- **Theorem I at budget five**: the degree-five obstruction is preserved under adjoining packages that pass the
per-step test for the fixed base design `ℓ₀`. -/
theorem theoremI_D5 {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ 5 F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ 5 F x.1 x.2) :
    (1 : Poly α) ∉ C old 5 F (Package.unionList (L.map Prod.fst)) :=
  (theoremI_not_hasExtRefutation old hℓ hF L hgens hold hpair heach).2

/-! ## Lemma I.1: base rows with selector multipliers are automatic -/

/-- **Lemma I.1 (induction-candidate-001 THEOREM.md, Section 2).** For any family `φ` with `φ_1 = 1`, `φ_s ∈ A`,
`deg φ_s ≤ |s|`, and any base design `ℓ₀`, `ℓ_φ` vanishes on every admitted base row `X m · f` (`f ∈ F`), with
any multiplier `m` (old variables and selectors): `ℓ_φ(s w) = ℓ₀(φ_s w)` and `φ_s w ∈ R_D(F)`. -/
theorem ellPhi_base_row {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old) {φ : Finset α → Poly α}
    (h1 : φ ∅ = 1) (hv : ∀ s, (φ s).VarsIn old) (hd : ∀ s, (φ s).DegLE s.card)
    {f : Gen α} (hf : f ∈ F) (m : Mono α) (hdeg : m.deg + f.charge ≤ D) :
    ℓ₀ (Psi old φ (X m * f.poly)) = 0 := by
  set s : Finset α := m.s \ old with hs
  set m₀ : Finset α := m.s ∩ old with hm₀
  have hsplit : (⟨s⟩ : Mono α) * ⟨m₀⟩ = m := by
    apply Mono.ext
    simp only [Mono.mul_s, hs, hm₀, Finset.sdiff_union_inter]
  have hcard : m₀.card + s.card = m.deg := by
    rw [hm₀, hs, Mono.deg, add_comm, ← Finset.sdiff_inter_self_left m.s old]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have hΦ : ∀ s' t, s' ⊆ s → t ⊆ (∅ : Finset α) → φ (s' ∪ t) = φ t * φ s' := by
    intro s' t _ ht
    rw [Finset.subset_empty.1 ht, Finset.union_empty, h1, one_mul]
  have hw : (X ⟨m₀⟩ * f.poly).VarsIn (old ∪ ∅) := by
    rw [Finset.union_empty]
    exact (Poly.varsIn_X Finset.inter_subset_right).mul (hF f hf)
  rw [← hsplit, ← X_mul_X, mul_assoc, Psi_sel_mul old hΦ hv Finset.sdiff_disjoint (subset_refl s) hw,
    Psi_eq_self_of_varsIn old h1 ((hv s).mul (by simpa using hw))]
  apply hℓ.2
  exact mul_row_mem_W (hd s) (hv s) hf Finset.inter_subset_right (by simp only [Mono.deg]; omega)

/-- **Lemma I.1, consequence (the system of Section 2 needs companion rows only).** If `ℓ₀` is a base design and
`ℓ_φ` kills every admitted companion row of `E`, then `φ` is a pseudo-completion of `E`. -/
theorem isPseudoCompletion_of_companions {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package α}
    {φ : Finset α → Poly α} (h1 : φ ∅ = 1) (hv : ∀ s, (φ s).VarsIn old) (hd : ∀ s, (φ s).DegLE s.card)
    (hcomp : ∀ g ∈ E.gens, ∀ m : Mono α, m.s ⊆ old ∪ E.sel → m.deg + g.charge ≤ D →
      ℓ₀ (Psi old φ (X m * g.poly)) = 0) :
    IsPseudoCompletion old ℓ₀ D F E φ := by
  refine ⟨h1, hv, hd, ?_⟩
  intro p hp
  have : Wext old D F E ≤ LinearMap.ker (ℓ₀.comp (Psi old φ)) := by
    rw [Wext, W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hdeg, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
    rcases List.mem_append.1 hf with hf | hf
    · exact ellPhi_base_row old hℓ hF h1 hv hd hf m hdeg
    · exact hcomp f hf m hm hdeg
  exact LinearMap.mem_ker.1 (this hp)

/-- Conversely, a pseudo-completion kills every companion row (they are admitted rows). -/
theorem IsPseudoCompletion.companion_row {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    {E : Package α} {φ : Finset α → Poly α} (h : IsPseudoCompletion old ℓ₀ D F E φ)
    {g : Gen α} (hg : g ∈ E.gens) {m : Mono α} (hm : m.s ⊆ old ∪ E.sel) (hdeg : m.deg + g.charge ≤ D) :
    ℓ₀ (Psi old φ (X m * g.poly)) = 0 :=
  h.kills _ (row_mem_W (List.mem_append_right _ hg) hm hdeg)

/-! ## Lemma I.2 (general form): large selector monomials may be set to zero -/

/-- **Lemma I.2 (induction-candidate-001 THEOREM.md, Section 2), general form.** If every monomial of every
admitted companion row has a selector part of size at most `k`, then `φ_s := 0` for `|s| > k` is admissible: the
truncated family is still a pseudo-completion.  (At `D = 5` with degree-three accuracy-one companions, `k = 3`.) -/
theorem IsPseudoCompletion.truncate {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package α}
    {φ : Finset α → Poly α} (h : IsPseudoCompletion old ℓ₀ D F E φ) (k : ℕ)
    (hk : ∀ g ∈ E.gens, ∀ m : Mono α, m.s ⊆ old ∪ E.sel → m.deg + g.charge ≤ D →
      ∀ n ∈ (X m * g.poly).coeff.support, (n.s \ old).card ≤ k) :
    IsPseudoCompletion old ℓ₀ D F E (fun s => if s.card ≤ k then φ s else 0) := by
  refine isPseudoCompletion_of_companions old hℓ hF ?_ ?_ ?_ ?_
  · simp [h.one]
  · intro s; split_ifs
    · exact h.vars s
    · exact Poly.varsIn_zero
  · intro s; split_ifs
    · exact h.deg s
    · exact Poly.degLE_zero
  · intro g hg m hm hdeg
    rw [Poly.linearMap_ext_support (f := Psi old (fun s => if s.card ≤ k then φ s else 0))
      (g := Psi old φ) (P := fun n => (n.s \ old).card ≤ k) ?_ (hk g hg m hm hdeg)]
    · exact h.companion_row old hg hm hdeg
    · intro n hn
      rw [Psi_X, Psi_X, ite_eq_left hn]

/-! ## Proposition I.5: the refusal at a package that completes a lowering is forced -/

/-- **Proposition I.5, part one.** If `ℓ₀ 1 = 1` and every package of the list passes for `ℓ₀`, then `1` is not
in the sum of their consequence spaces. -/
theorem forced_refusal {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} (h1 : ℓ₀ 1 = 1) {D : ℕ} {F : List (Gen α)}
    (L : List (Package α)) (hpass : ∀ E ∈ L, Passes old ℓ₀ D F E) :
    (1 : Poly α) ∉ ⨆ E ∈ L, C old D F E := by
  intro hmem
  have hle : (⨆ E ∈ L, C old D F E) ≤ LinearMap.ker ℓ₀ := by
    refine iSup_le fun E => iSup_le fun hE => ?_
    obtain ⟨φ, hφ⟩ := hpass E hE
    intro p hp
    exact LinearMap.mem_ker.2 (hφ.kills_C old hp)
  have := LinearMap.mem_ker.1 (hle hmem)
  rw [h1] at this
  exact one_ne_zero this

/-- **Proposition I.5, as a refusal.** If `ℓ₀` passes `E_1, …, E_k` and `1 ∈ C_D(F,E_1) + ⋯ + C_D(F,E_{k+1})`,
then `E_{k+1}` fails the per-step condition for `ℓ₀`. -/
theorem forced_refusal_step {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} (h1 : ℓ₀ 1 = 1) {D : ℕ} {F : List (Gen α)}
    (L : List (Package α)) (Enext : Package α) (hpass : ∀ E ∈ L, Passes old ℓ₀ D F E)
    (hsum : (1 : Poly α) ∈ ⨆ E ∈ L ++ [Enext], C old D F E) :
    ¬ Passes old ℓ₀ D F Enext := by
  intro hnext
  refine forced_refusal old h1 (L ++ [Enext]) ?_ hsum
  intro E hE
  rcases List.mem_append.1 hE with hE | hE
  · exact hpass E hE
  · rw [List.mem_singleton] at hE; subst hE; exact hnext

/-- `C_D(F, E) ⊆ C_D(F, E')` when `E'` contains all generators and selectors of `E`. -/
theorem C_mono {D : ℕ} {F : List (Gen α)} {E E' : Package α} (hg : ∀ g ∈ E.gens, g ∈ E'.gens)
    (hs : E.sel ⊆ E'.sel) : C old D F E ≤ C old D F E' := by
  refine inf_le_inf_right _ ?_
  refine (W_mono_G D ?_ _).trans (W_mono_U D _ (Finset.union_subset_union_right hs))
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact List.mem_append_left _ hf
  · exact List.mem_append_right _ (hg f hf)

/-- **Proposition 6 of union-theory-001 / Proposition I.5, second half.** `Σ_i C_D(F, E_i) ⊆ C_D(F, ∪_i E_i)`;
in particular if `1` is in the sum, the union has an extended refutation of degree `D`: the obstruction breaks. -/
theorem sup_C_le_C_unionList {D : ℕ} {F : List (Gen α)} (L : List (Package α)) :
    (⨆ E ∈ L, C old D F E) ≤ C old D F (Package.unionList L) := by
  refine iSup_le fun E => iSup_le fun hE => C_mono old ?_ ?_
  · intro g hg; exact (Package.mem_gens_unionList L g).2 ⟨E, hE, hg⟩
  · intro v hv; exact (Package.mem_sel_unionList L v).2 ⟨E, hE, hv⟩

theorem one_mem_C_unionList_of_mem_sup {D : ℕ} {F : List (Gen α)} (L : List (Package α))
    (hsum : (1 : Poly α) ∈ ⨆ E ∈ L, C old D F E) : HasExtRefutation old D F (Package.unionList L) :=
  sup_C_le_C_unionList old L hsum

end ENS

end
