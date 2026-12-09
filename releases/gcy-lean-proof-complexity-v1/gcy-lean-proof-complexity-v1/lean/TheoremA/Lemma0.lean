import TheoremA.Raw

/-!
# Nullstellensatz certificates in the polynomial ring and `1 ∈ R_D` (draft, step 1)

24 October 2026.

* `NSCert U G D` : a Nullstellensatz refutation of degree `D` of the generators `G` together with the Boolean axioms
  `x^2 - x` of the variables `U`: an identity `Σ_k h_k f_k = 1` in `F2[V]` with every `f_k` in `G` or a Boolean
  axiom, every multiplier `h_k` over `U`, and every product of ordinary degree `≤ D` (the draft's definition of the
  NS degree, "taken in the polynomial ring before any Boolean reduction").
* `nsCert_iff` : **step 1** : for generators over `U`, `NSCert U G D ↔ 1 ∈ R_D` (the span of the reduced admitted
  rows).  The lifting direction rests on `isBoolComb_of_red_eq_zero`: a polynomial of degree `≤ d` over `U` whose
  Boolean reduction is `0` is a combination of Boolean axioms with all products of degree `≤ d`.
* `ENSCert old F Bs D` : an ENS refutation of degree `D` in Krajíček's sense: an NS refutation of
  `F ∪ E ∪ R(E)` (`R(E)` = the selector field equations) over the original variables and the selectors.
* `rawTheoremA_cert` : **Theorem A, refutation form, fully in the polynomial ring**: for `D ≤ 4`, an ENS refutation
  of degree `D` with any complete leveled package yields an NS refutation of degree `D`.
* `rawDegree_floor` : **`d_ENS(F) ≥ min(d_NS(F), 5)`** with both degrees defined by polynomial-ring certificates.
-/

open Finset MvPolynomial

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-- The Boolean axiom `x^2 - x`. -/
def boolAx (v : α) : RPoly α := MvPolynomial.X v ^ 2 - MvPolynomial.X v

theorem red_boolAx (v : α) : red (boolAx v) = 0 := by
  rw [boolAx, map_sub, map_pow, red_X, pow_two, mul_self, sub_self]

/-- `q` is a combination `Σ h_k (x_k^2 - x_k)` of Boolean axioms of variables in `U`, multipliers over `U`, every
product of degree `≤ d`. -/
def IsBoolComb (U : Finset α) (d : ℕ) (q : RPoly α) : Prop :=
  ∃ l : List (RPoly α × α), (∀ x ∈ l, x.2 ∈ U ∧ x.1.vars ⊆ U ∧ (x.1 * boolAx x.2).totalDegree ≤ d) ∧
    q = (l.map fun x => x.1 * boolAx x.2).sum

namespace IsBoolComb

variable {U : Finset α} {d : ℕ}

theorem zero : IsBoolComb U d (0 : RPoly α) := ⟨[], by simp, by simp⟩

theorem add {p q : RPoly α} (hp : IsBoolComb U d p) (hq : IsBoolComb U d q) : IsBoolComb U d (p + q) := by
  obtain ⟨l, hl, rfl⟩ := hp
  obtain ⟨l', hl', rfl⟩ := hq
  refine ⟨l ++ l', fun x hx => ?_, by simp⟩
  rcases List.mem_append.1 hx with h | h
  · exact hl x h
  · exact hl' x h

theorem mono {p : RPoly α} (hp : IsBoolComb U d p) {U' : Finset α} {d' : ℕ} (hU : U ⊆ U') (hd : d ≤ d') :
    IsBoolComb U' d' p := by
  obtain ⟨l, hl, rfl⟩ := hp
  exact ⟨l, fun x hx => ⟨hU (hl x hx).1, (hl x hx).2.1.trans hU, (hl x hx).2.2.trans hd⟩, rfl⟩

theorem mul {p : RPoly α} (hp : IsBoolComb U d p) {a : RPoly α} (ha : a.vars ⊆ U) :
    IsBoolComb U (a.totalDegree + d) (a * p) := by
  obtain ⟨l, hl, rfl⟩ := hp
  refine ⟨l.map fun x => (a * x.1, x.2), fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    refine ⟨(hl y hy).1, (vars_mul _ _).trans (Finset.union_subset ha (hl y hy).2.1), ?_⟩
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left (hl y hy).2.2 _)
  · rw [List.map_map, ← List.sum_map_mul_left]
    simp [Function.comp_def, mul_assoc]

theorem smul {p : RPoly α} (hp : IsBoolComb U d p) (c : ZMod 2) : IsBoolComb U d (c • p) := by
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · rw [zero_smul]; exact zero
  · rwa [one_smul]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → RPoly α) (h : ∀ i ∈ s, IsBoolComb U d (f i)) :
    IsBoolComb U d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end IsBoolComb

theorem vars_X_pow_subset (v : α) (k : ℕ) : (MvPolynomial.X v ^ k : RPoly α).vars ⊆ {v} := by
  refine (vars_pow _ _).trans ?_
  rw [vars_X]

/-- `x^b - x` is a Boolean combination of degree `≤ b` for `b ≥ 1`. -/
theorem isBoolComb_pow_sub (v : α) : ∀ b, 1 ≤ b →
    IsBoolComb {v} b ((MvPolynomial.X v : RPoly α) ^ b - MvPolynomial.X v)
  | 1, _ => by rw [pow_one, sub_self]; exact IsBoolComb.zero
  | b + 2, _ => by
    have ih := isBoolComb_pow_sub v (b + 1) (by omega)
    have e : (MvPolynomial.X v : RPoly α) ^ (b + 2) - MvPolynomial.X v =
        MvPolynomial.X v ^ b * boolAx v + (MvPolynomial.X v ^ (b + 1) - MvPolynomial.X v) := by
      rw [boolAx]; ring
    rw [e]
    refine IsBoolComb.add ⟨[(MvPolynomial.X v ^ b, v)], ?_, by simp⟩ (ih.mono le_rfl (by omega))
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    refine ⟨Finset.mem_singleton_self v, vars_X_pow_subset v b, ?_⟩
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.X v ^ b : RPoly α).totalDegree ≤ b := by
      rw [totalDegree_X_pow]
    have h2 : (boolAx v : RPoly α).totalDegree ≤ 2 := by
      rw [boolAx]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_X_pow]
      · rw [totalDegree_X]; omega
    simp only
    omega

/-- **Multilinearisation.** `Π_{v ∈ s} x_v^{e_v} - Π_{v ∈ s} x_v` is a Boolean combination of degree
`≤ Σ_{v ∈ s} e_v`, when every `e_v ≥ 1`. -/
theorem isBoolComb_prod (e : α →₀ ℕ) : ∀ s : Finset α, (∀ v ∈ s, 1 ≤ e v) →
    IsBoolComb s (∑ v ∈ s, e v)
      ((∏ v ∈ s, (MvPolynomial.X v : RPoly α) ^ e v) - ∏ v ∈ s, MvPolynomial.X v) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp only [Finset.prod_empty, sub_self]; exact IsBoolComb.zero
  | insert a s ha ih =>
    intro he
    have hs : ∀ v ∈ s, 1 ≤ e v := fun v hv => he v (Finset.mem_insert_of_mem hv)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have e1 : (MvPolynomial.X a : RPoly α) ^ e a * (∏ v ∈ s, MvPolynomial.X v ^ e v) -
        MvPolynomial.X a * ∏ v ∈ s, MvPolynomial.X v =
        MvPolynomial.X a ^ e a * ((∏ v ∈ s, MvPolynomial.X v ^ e v) - ∏ v ∈ s, MvPolynomial.X v) +
        (∏ v ∈ s, MvPolynomial.X v) * (MvPolynomial.X a ^ e a - MvPolynomial.X a) := by ring
    rw [e1]
    have hsub : s ⊆ insert a s := Finset.subset_insert _ _
    have haU : ((MvPolynomial.X a : RPoly α) ^ e a).vars ⊆ insert a s :=
      (vars_X_pow_subset a _).trans (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a s))
    have hPs : (∏ v ∈ s, (MvPolynomial.X v : RPoly α)).vars ⊆ insert a s := by
      refine (vars_prod _).trans ?_
      intro w hw
      obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 hw
      rw [vars_X, Finset.mem_singleton] at hw
      exact hsub (hw ▸ hv)
    have hcard : s.card ≤ ∑ v ∈ s, e v := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum hs
    have hdegP : (∏ v ∈ s, (MvPolynomial.X v : RPoly α)).totalDegree ≤ s.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun v _ => (totalDegree_X (R := ZMod 2) v).le).trans ?_
      simp
    refine IsBoolComb.add ?_ ?_
    · have h := ((ih hs).mono hsub le_rfl).mul haU
      rw [totalDegree_X_pow] at h
      exact h
    · have h := ((isBoolComb_pow_sub a (e a) (he a (Finset.mem_insert_self a s))).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a s)) le_rfl).mul hPs
      exact h.mono le_rfl (by omega)

/-- A monomial minus its multilinearisation is a Boolean combination of its own degree. -/
theorem isBoolComb_monomial (e : α →₀ ℕ) :
    IsBoolComb e.support (e.sum fun _ n => n)
      (monomial e (1 : ZMod 2) - ∏ v ∈ e.support, MvPolynomial.X v) := by
  have h := isBoolComb_prod e e.support fun v hv => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
  rw [monomial_eq, C_1, one_mul]
  exact h

/-! ## Lifting reduced polynomials back to multilinear polynomials -/

/-- `X m ↦ Π_{v ∈ m} x_v`. -/
def lift : Poly α →ₗ[ZMod 2] RPoly α :=
  (Finsupp.linearCombination (ZMod 2) fun m : Mono α => (∏ v ∈ m.s, MvPolynomial.X v : RPoly α)).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

theorem lift_X (m : Mono α) : lift (ENS.X m) = ∏ v ∈ m.s, (MvPolynomial.X v : RPoly α) := by
  simp [lift, coeff_X, Finsupp.linearCombination_single]

theorem monomial_eq_smul (e : α →₀ ℕ) (c : ZMod 2) : (monomial e c : RPoly α) = c • monomial e 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

/-- Every polynomial is a Boolean combination plus the multilinear lift of its reduction. -/
theorem eq_boolComb_add_lift (q : RPoly α) :
    ∃ b, IsBoolComb q.vars q.totalDegree b ∧ q = b + lift (red q) := by
  refine ⟨∑ e ∈ q.support, q.coeff e • (monomial e (1 : ZMod 2) - ∏ v ∈ e.support, MvPolynomial.X v), ?_, ?_⟩
  · refine IsBoolComb.sum _ _ fun e he => IsBoolComb.smul ?_ _
    refine (isBoolComb_monomial e).mono ?_ (le_totalDegree he)
    intro v hv
    exact (mem_vars_iff_mem_support v).2 ⟨e, he, hv⟩
  · have hlift : lift (red q) = ∑ e ∈ q.support, q.coeff e • ∏ v ∈ e.support, (MvPolynomial.X v : RPoly α) := by
      conv_lhs => rw [q.as_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [red_monomial, map_smul, lift_X]
    rw [hlift]
    conv_lhs => rw [q.as_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [monomial_eq_smul e (q.coeff e), smul_sub, sub_add_cancel]

/-- **The Boolean kernel.** A polynomial whose Boolean reduction is `0` is a combination of Boolean axioms of its
own variables, every product of degree at most its degree. -/
theorem isBoolComb_of_red_eq_zero {q : RPoly α} (h : red q = 0) : IsBoolComb q.vars q.totalDegree q := by
  obtain ⟨b, hb, hq⟩ := eq_boolComb_add_lift q
  rw [h, map_zero, add_zero] at hq
  rwa [hq] at hb ⊢

/-! ## Nullstellensatz certificates -/

/-- A Nullstellensatz refutation of degree `D` of `G` together with the Boolean axioms of `U`, multipliers over
`U`: `Σ_k h_k f_k = 1` with every `f_k ∈ G` or `f_k = x^2 - x` (`x ∈ U`) and `totalDegree (h_k f_k) ≤ D`. -/
def NSCert (U : Finset α) (G : List (RPoly α)) (D : ℕ) : Prop :=
  ∃ l : List (RPoly α × RPoly α),
    (∀ x ∈ l, (x.2 ∈ G ∨ ∃ v ∈ U, x.2 = boolAx v) ∧ x.1.vars ⊆ U ∧ (x.1 * x.2).totalDegree ≤ D) ∧
    (l.map fun x => x.1 * x.2).sum = 1

/-- **Step 1, reduction direction.** -/
theorem one_mem_of_nsCert {U : Finset α} {G : List (RPoly α)} {D : ℕ} (hc : NSCert U G D) :
    (1 : Poly α) ∈ rawW D G U := by
  obtain ⟨l, hl, hsum⟩ := hc
  have : red ((l.map fun x => x.1 * x.2).sum) = (1 : Poly α) := by rw [hsum, map_one]
  rw [← this, map_list_sum, List.map_map]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hgen, hvars, hdeg⟩ := hl x hx
  simp only [Function.comp, map_mul]
  rcases hgen with hG | ⟨v, _, hv⟩
  · by_cases h0 : x.1 = 0
    · rw [h0, map_zero, zero_mul]; exact Submodule.zero_mem _
    by_cases hf0 : x.2 = 0
    · rw [hf0, map_zero, mul_zero]; exact Submodule.zero_mem _
    rw [totalDegree_mul_of_isDomain h0 hf0] at hdeg
    rw [x.1.as_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun e he => ?_
    rw [monomial_eq_smul, map_smul, smul_mul_assoc, ← map_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.2, hG, e, ?_, ?_, rfl⟩)
    · intro w hw; exact hvars ((mem_vars_iff_mem_support w).2 ⟨e, he, hw⟩)
    · rw [totalDegree_monomial e one_ne_zero]
      exact le_trans (Nat.add_le_add_right (le_totalDegree he) _) hdeg
  · rw [hv, red_boolAx, mul_zero]; exact Submodule.zero_mem _

theorem list_sum_map_neg_mul (l : List (RPoly α × α)) :
    (l.map fun x => -x.1 * boolAx x.2).sum = -(l.map fun x => x.1 * boolAx x.2).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, neg_mul, neg_add]

/-- **Step 1, lifting direction.** For generators over `U`, `1 ∈ R_D` gives an NS refutation of degree `D`. -/
theorem nsCert_of_one_mem {U : Finset α} {G : List (RPoly α)} (hG : ∀ f ∈ G, f.vars ⊆ U) {D : ℕ}
    (h1 : (1 : Poly α) ∈ rawW D G U) : NSCert U G D := by
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 h1
  have hg := fun i => (g i).2
  choose f hf e he hd hq using hg
  set K : RPoly α := ∑ i, MvPolynomial.C (c i) * (monomial (e i) 1 * f i) with hK
  have hredK : red K = 1 := by
    rw [hK, map_sum, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hq i, Algebra.smul_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hvarsK : K.vars ⊆ U := by
    refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun i _ => ?_)
    refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · rw [vars_C]; exact Finset.empty_subset _
    · refine (vars_mul _ _).trans (Finset.union_subset ?_ (hG _ (hf i)))
      rw [vars_monomial one_ne_zero]; exact he i
  have hdegterm : ∀ i, (MvPolynomial.C (c i) * (monomial (e i) (1 : ZMod 2) * f i)).totalDegree ≤ D := fun i => by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans (hd i)
  have hdegK : K.totalDegree ≤ D :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => hdegterm i)
  set q := K - 1 with hqdef
  have hredq : red q = 0 := by rw [hqdef, map_sub, hredK, map_one, sub_self]
  obtain ⟨lb, hlb, hqsum⟩ := isBoolComb_of_red_eq_zero hredq
  have hv1 : (1 : RPoly α).vars ⊆ U := by rw [vars_one]; exact Finset.empty_subset _
  have hvq : q.vars ⊆ U := Finset.Subset.trans (vars_sub_subset K (q := 1)) (Finset.union_subset hvarsK hv1)
  have hdq : q.totalDegree ≤ D :=
    (totalDegree_sub _ _).trans (max_le hdegK (by rw [totalDegree_one]; exact Nat.zero_le _))
  refine ⟨(List.ofFn fun i => (MvPolynomial.C (c i) * monomial (e i) 1, f i)) ++ lb.map fun x => (-x.1, boolAx x.2),
    fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      refine ⟨Or.inl (hf i), ?_, ?_⟩
      · refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
        · rw [vars_C]; exact Finset.empty_subset _
        · rw [vars_monomial one_ne_zero]; exact he i
      · rw [mul_assoc]; exact hdegterm i
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hy1, hy2, hy3⟩ := hlb y hy
      refine ⟨Or.inr ⟨y.2, hvq hy1, rfl⟩, ?_, ?_⟩
      · rw [vars_neg]; exact hy2.trans hvq
      · show (-y.1 * boolAx y.2).totalDegree ≤ D
        rw [neg_mul, totalDegree_neg]; exact hy3.trans hdq
  · rw [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, List.map_map]
    have : (lb.map ((fun x : RPoly α × RPoly α => x.1 * x.2) ∘ fun x => (-x.1, boolAx x.2))).sum =
        -(lb.map fun x => x.1 * boolAx x.2).sum := by
      rw [← list_sum_map_neg_mul]; rfl
    rw [this, ← hqsum, hqdef]
    simp only [Function.comp, mul_assoc]
    rw [← hK]; ring

/-- **Step 1.** For generators over `U`: an NS refutation of degree `D` exists iff `1 ∈ R_D`. -/
theorem nsCert_iff {U : Finset α} {G : List (RPoly α)} (hG : ∀ f ∈ G, f.vars ⊆ U) {D : ℕ} :
    NSCert U G D ↔ (1 : Poly α) ∈ rawW D G U :=
  ⟨one_mem_of_nsCert, nsCert_of_one_mem hG⟩

/-! ## ENS refutations in the polynomial ring and the floor -/

/-- An ENS refutation of degree `D` (Krajíček 2023, Definition 2.1(3)): an NS refutation of `F ∪ E ∪ R(E)` over the
original variables and the selectors, `R(E)` the selector field equations `r^2 - r` (the Boolean axioms of the
selectors). -/
def ENSCert (old : Finset α) (F : List (RPoly α)) (Bs : List (RBlock α)) (D : ℕ) : Prop :=
  NSCert (old ∪ rawSel Bs) (F ++ rawGens Bs) D

/-- **Theorem A, refutation form, in the polynomial ring.** For `D ≤ 4`: an ENS refutation of degree `D` of `F`
with a complete leveled package yields an NS refutation of `F` of degree `D`. -/
theorem rawTheoremA_cert (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old)
    {Bs : List (RBlock α)} (hBs : RLeveled old Bs) {D : ℕ} (hD : D ≤ 4) (h : ENSCert old F Bs D) :
    NSCert old F D := by
  refine (nsCert_iff hF).2 ?_
  have h1 : (1 : Poly α) ∈ rawC old D F Bs := ⟨one_mem_of_nsCert h, Poly.varsIn_one⟩
  rwa [rawTheoremA old hF Bs hBs hD] at h1

/-- `d_NS(F)` by polynomial-ring certificates (`⊤` if none). -/
def dNSraw (old : Finset α) (F : List (RPoly α)) : ℕ∞ := ⨅ (D : ℕ) (_ : NSCert old F D), (D : ℕ∞)

/-- `d_ENS(F)` by polynomial-ring certificates over all complete leveled packages (`⊤` if none). -/
def dENSraw (old : Finset α) (F : List (RPoly α)) : ℕ∞ :=
  ⨅ (D : ℕ) (Bs : List (RBlock α)) (_ : RLeveled old Bs ∧ ENSCert old F Bs D), (D : ℕ∞)

/-- **The degree-five floor in the polynomial ring: `d_ENS(F) ≥ min(d_NS(F), 5)`.** -/
theorem rawDegree_floor (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old) :
    min (dNSraw old F) 5 ≤ dENSraw old F := by
  refine le_iInf fun D => le_iInf fun Bs => le_iInf fun hDB => ?_
  by_cases hD : D ≤ 4
  · exact (min_le_left _ _).trans (iInf₂_le D (rawTheoremA_cert old hF hDB.1 hD hDB.2))
  · refine (min_le_right _ _).trans ?_
    exact_mod_cast (by omega : 5 ≤ D)

/-- The empty package: `d_ENS(F) ≤ d_NS(F)`. -/
theorem rawDENS_le_dNS (old : Finset α) (F : List (RPoly α)) : dENSraw old F ≤ dNSraw old F := by
  refine le_iInf fun D => le_iInf fun h => ?_
  refine iInf_le_of_le D (iInf_le_of_le [] (iInf_le_of_le ⟨trivial, ?_⟩ le_rfl))
  simpa [ENSCert, rawSel, rawGens] using h

end ENS

end
