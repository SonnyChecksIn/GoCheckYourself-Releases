import TheoremI.Sound

/-!
# Soundness of the refusal checker and of the literal union check

23 October 2026.

* `ENS.checkRefusal_sound` : a positive verdict of `checkRefusal` gives `¬ Passes`: for the fixed base design
  `ℓ₀`, the package has no pseudo-completion (rank `M` < rank `[M | b]`, exhibited by rows `y` with `yᵀM = 0`,
  `yᵀb = 1`).
* `ENS.checkUnionProduct_sound` : a positive verdict of `checkUnionProduct` gives a literal design of the union of
  two packages, namely the product design of Theorem P.
-/

open Finset
open scoped Pointwise

namespace ENS

theorem listSum_mem {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] (p : Submodule (ZMod 2) M) :
    ∀ l : List M, (∀ x ∈ l, x ∈ p) → l.sum ∈ p
  | [], _ => by simp
  | a :: l, h => by
    rw [List.sum_cons]
    exact p.add_mem (h a (List.mem_cons_self ..)) (listSum_mem p l fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem listSum_eq_zero {M : Type*} [AddCommMonoid M] : ∀ l : List M, (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.sum_cons, h a (List.mem_cons_self ..), zero_add]
    exact listSum_eq_zero l fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem boolZ_xorList_map {α : Type*} (f : α → Bool) (l : List α) :
    boolZ (Enc.xorList (l.map f)) = (l.map fun t => boolZ (f t)).sum := by
  rw [boolZ_xorList, List.map_map]; rfl

section refusal

variable {n nold D : ℕ} [NeZero n] {F : List EGen} {E : EPackage} {supp : List ℕ} {cert : List (ℕ × ℕ)}

theorem rowOk_sound (hr : Enc.rowOk n nold D E r = true) :
    ∃ g ∈ Enc.egens n E, (Enc.egens n E)[r.1]? = some g ∧ r.2 < 2 ^ n ∧
      (∀ i, r.2.testBit i = true → i ∈ List.range nold ++ Enc.eselectors E) ∧ Enc.bitCount n r.2 + g.charge ≤ D := by
  unfold Enc.rowOk at hr
  cases hg : (Enc.egens n E)[r.1]? with
  | none => rw [hg] at hr; simp at hr
  | some g =>
    rw [hg] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hr
    refine ⟨g, List.mem_of_getElem? hg, rfl, hr.1.1, ?_, hr.2⟩
    intro i hi
    have hin : i < n := lt_of_testBit hr.1.1 hi
    rcases hr.1.2 i (List.mem_range.2 hin) with h | h
    · rw [hi] at h; exact absurd h (by decide)
    · exact (List.contains_iff_mem).1 h

/-- **Soundness of the refusal certificate checker.** -/
theorem checkRefusal_sound (h : Enc.checkRefusal n nold D F E supp cert = true) :
    ¬ Passes (oldSet n nold) (decEll n supp) D (F.map (decGen n)) (decPackage n E) := by
  simp only [Enc.checkRefusal, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hcommon, hrows⟩, hc1⟩, hc2⟩ := h
  obtain ⟨hnn, hsupp, _, hwf⟩ := wfCommon_sound hcommon
  have hsupp' : ∀ c ∈ supp, c < 2 ^ n := fun c hc => lt_of_lt_of_le (hsupp c hc) (two_pow_le_two_pow hnn)
  rintro ⟨φ, hφ⟩
  set old := oldSet n nold with hold
  set S := (decPackage n E).sel with hS
  set ℓ₀ := decEll n supp with hℓ₀
  set p := Enc.certPoly n E cert with hpdef
  have hrow := fun r hr => rowOk_sound (hrows r hr)
  -- the codes of `p` are below `2^n`
  have hp : ∀ t ∈ p, t < 2 ^ n := by
    intro t ht
    simp only [hpdef, Enc.certPoly, List.mem_flatMap] at ht
    obtain ⟨r, hr, ht⟩ := ht
    obtain ⟨g, hg, hget, hr2, -, -⟩ := hrow r hr
    rw [hget] at ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
    exact Nat.or_lt_two_pow hr2 (egens_codes_lt hnn hwf g hg c hc)
  -- the abstract sum of the rows lies in `W_D(F, E)` and over `old ∪ S`
  have hgens : ∀ g ∈ Enc.egens n E, decGen n g ∈ (F.map (decGen n)) ++ (decPackage n E).gens := by
    intro g hg
    rw [decPackage_gens hnn hwf]
    exact List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩)
  have hPmem : decPoly n p ∈ Wext old D (F.map (decGen n)) (decPackage n E) := by
    rw [hpdef, Enc.certPoly, decPoly_flatMap]
    refine listSum_mem (Wext old D (F.map (decGen n)) (decPackage n E)) _ ?_
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g, hg, hget, hr2, hbits, hd⟩ := hrow r hr
    rw [hget, decPoly_map_or]
    exact row_mem_W (hgens g hg) (subset_of_bits_subset_U hwf hr2 hbits) (by rw [deg_decMono]; exact hd)
  have hPvars : (decPoly n p).VarsIn (old ∪ S) := by
    rw [hpdef, Enc.certPoly, decPoly_flatMap]
    apply Poly.VarsIn.listSum
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g, hg, hget, hr2, hbits, hd⟩ := hrow r hr
    rw [hget, decPoly_map_or]
    exact (Poly.varsIn_X (subset_of_bits_subset_U hwf hr2 hbits)).mul
      ((decPackage_gensIn hwf) (decGen n g) (by
        rw [decPackage_gens hnn hwf]; exact List.mem_map.2 ⟨g, hg, rfl⟩))
  -- `ℓ_φ` kills the sum …
  have h0 := hφ.kills _ hPmem
  -- … and equals the constant part plus the system part
  rw [Psi_congr_on old (S := S) (φ' := phiOf old (xOf old S φ))
    (fun s hs => (phiOf_xOf_eq old hφ.one hφ.vars hφ.deg hs).symm) hPvars, ell_Psi_phiOf] at h0
  -- the constant part is `1`
  have hb : ℓ₀ (Psi old deltaOne (decPoly n p)) = 1 := by
    rw [decPoly, map_list_sum, map_list_sum]
    simp only [List.map_map]
    have hterm : ∀ t ∈ p, (ℓ₀ ∘ Psi old deltaOne ∘ fun c => X (decMono n c)) t =
        if (Enc.selPart nold t == 0) = true then boolZ (Enc.ellMono (Enc.suppMask supp) (Enc.oldPart nold t))
        else 0 := by
      intro t ht
      simp only [Function.comp]
      rw [Psi_X, ← decMono_selPart, ← decMono_oldPart, Mono.eta, deltaOne]
      by_cases hs : Enc.selPart nold t = 0
      · rw [hs, decMono_zero]
        simp only [ite_true, one_mul, beq_self_eq_true]
        exact decEll_X_code hsupp' (oldPart_lt (hp t ht))
      · have hne : (decMono n (Enc.selPart nold t)).s ≠ ∅ :=
          fun h' => hs ((decMono_s_eq_empty_iff (selPart_lt (hp t ht))).1 h')
        rw [ite_eq_right hne, zero_mul, map_zero]
        simp [hs]
    rw [List.map_congr_left hterm, sum_map_ite_filter, ← boolZ_xorList_map, hc1]
    rfl
  -- every column of the system vanishes on the sum
  have hM : ∀ c : Unk old S, ℓ₀ (Psi old (delta old c) (decPoly n p)) = 0 := by
    intro c
    obtain ⟨μc, hμc, hdec⟩ := exists_code (⟨c.1.2⟩ : Mono (Fin n))
    rw [decPoly, map_list_sum, map_list_sum]
    simp only [List.map_map]
    have hterm : ∀ t ∈ p, (ℓ₀ ∘ Psi old (delta old c) ∘ fun c => X (decMono n c)) t =
        if (decMono n (Enc.selPart nold t)).s = c.1.1 then
          boolZ (Enc.ellMono (Enc.suppMask supp) (μc ||| Enc.oldPart nold t)) else 0 := by
      intro t ht
      simp only [Function.comp]
      rw [Psi_X, ← decMono_selPart, ← decMono_oldPart, Mono.eta, delta]
      split_ifs with hs
      · rw [← hdec, X_mul_X, ← decMono_or, decEll_X_code hsupp' (Nat.or_lt_two_pow hμc (oldPart_lt (hp t ht)))]
      · rw [zero_mul, map_zero]
    rw [List.map_congr_left hterm]
    by_cases hex : ∃ t₀ ∈ p, (decMono n (Enc.selPart nold t₀)).s = c.1.1
    · obtain ⟨t₀, ht₀, hs₀⟩ := hex
      have hs₀lt : Enc.selPart nold t₀ < 2 ^ n := selPart_lt (hp t₀ ht₀)
      have hcond : ∀ t ∈ p, ((decMono n (Enc.selPart nold t)).s = c.1.1) ↔
          ((Enc.selPart nold t == Enc.selPart nold t₀) = true) := by
        intro t ht
        rw [beq_iff_eq]
        constructor
        · intro h'; exact decMono_eq_of_lt (selPart_lt (hp t ht)) hs₀lt (Mono.ext (h'.trans hs₀.symm))
        · intro h'; rw [h']; exact hs₀
      have hrw : (p.map fun t => if (decMono n (Enc.selPart nold t)).s = c.1.1 then
            boolZ (Enc.ellMono (Enc.suppMask supp) (μc ||| Enc.oldPart nold t)) else 0) =
          p.map fun t => if (Enc.selPart nold t == Enc.selPart nold t₀) = true then
            boolZ (Enc.ellMono (Enc.suppMask supp) (μc ||| Enc.oldPart nold t)) else 0 := by
        apply List.map_congr_left
        intro t ht
        simp only [hcond t ht]
      rw [hrw, sum_map_ite_filter, ← boolZ_xorList_map]
      have hs₀0 : Enc.selPart nold t₀ ≠ 0 := by
        intro h0
        apply c.2.2.1.ne_empty
        rw [← hs₀, h0, decMono_zero]
      have hmem₀ : Enc.selPart nold t₀ ∈ (p.map (Enc.selPart nold)).dedup :=
        List.mem_dedup.2 (List.mem_map.2 ⟨t₀, ht₀, rfl⟩)
      have h2 := hc2 _ hmem₀
      rw [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 hs₀0
      rw [List.all_eq_true] at h2
      have hμmem : μc ∈ Enc.submasks (List.range nold) (Enc.bitCount n (Enc.selPart nold t₀)) := by
        refine mem_submasks _ _ μc hμc ?_ ?_
        · exact bits_subset_old hμc (by rw [hdec]; exact c.2.2.2.1)
        · rw [← card_decMono, ← card_decMono, hdec, hs₀]; exact c.2.2.2.2
      have := h2 μc hμmem
      rw [decide_eq_true_eq] at this
      rw [this]
      rfl
    · push_neg at hex
      apply listSum_eq_zero
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact ite_eq_right (hex t ht)
  rw [hb] at h0
  simp only [hM, mul_zero, Finset.sum_const_zero, add_zero] at h0
  exact one_ne_zero h0

end refusal

/-! ## The literal union check -/

section union

variable {n nold D : ℕ} [NeZero n] {F : List EGen} {E₁ E₂ : EPackage} {supp : List ℕ}
  {φ₁ φ₂ : List (ℕ × List ℕ)}

theorem decMono_selMask {E : EPackage} (hwf : Enc.wfPackage n nold E = true) :
    (decMono n (Enc.selMask E)).s = (decPackage n E).sel := by
  ext i
  rw [mem_decMono, Enc.selMask, testBit_suppMask, mem_sel_decPackage]
  constructor
  · intro h
    exact ⟨i.val, h, Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt i.2])⟩
  · rintro ⟨v, hv, rfl⟩
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (eselectors_bound hwf v hv).2]
    exact hv

theorem decMono_and (n a b : ℕ) : (decMono n (a &&& b)).s = (decMono n a).s ∩ (decMono n b).s := by
  ext i; simp [decMono, Nat.testBit_and]

theorem decPhi_and_mask {φ : List (ℕ × List ℕ)} (hwf : Enc.wfPhi n nold φ = true) {s M : ℕ} (hs : s < 2 ^ n) :
    decPhi n φ ((decMono n s).s ∩ (decMono n M).s) =
      decPoly n (if s &&& M = 0 then [0] else Enc.phiLookup φ (s &&& M)) := by
  rw [← decMono_and]
  split_ifs with h
  · rw [h, decMono_zero, decPhi_empty, decPoly_single_zero]
  · exact decPhi_code hwf h (lt_of_le_of_lt Nat.and_le_left hs)

/-- `ℓ_Φ` on a monomial code for the product table, computed by the checker. -/
theorem ellProdMono_eq (hwf₁ : Enc.wfPackage n nold E₁ = true) (hwf₂ : Enc.wfPackage n nold E₂ = true)
    (hφ₁ : Enc.wfPhi n nold φ₁ = true) (hφ₂ : Enc.wfPhi n nold φ₂ = true) (hnn : nold ≤ n)
    (hsupp : ∀ c ∈ supp, c < 2 ^ n) {t : ℕ} (ht : t < 2 ^ n) :
    boolZ (Enc.ellProdMono nold (Enc.suppMask supp) (Enc.selMask E₁) (Enc.selMask E₂) φ₁ φ₂ t) =
      decEll n supp (Psi (oldSet n nold)
        (prodPhi (decPackage n E₁).sel (decPackage n E₂).sel (decPhi n φ₁) (decPhi n φ₂)) (X (decMono n t))) := by
  rw [Psi_X, ← decMono_selPart, ← decMono_oldPart, Mono.eta, prodPhi, ← decMono_selMask hwf₁,
    ← decMono_selMask hwf₂]
  simp only [Enc.ellProdMono]
  by_cases hs : Enc.selPart nold t = 0
  · rw [ite_eq_left hs, hs]
    simp only [decMono_zero, Finset.empty_inter, decPhi_empty, one_mul]
    exact (decEll_X_code hsupp (oldPart_lt ht)).symm
  · rw [ite_eq_right hs, decPhi_and_mask hφ₁ (selPart_lt ht), decPhi_and_mask hφ₂ (selPart_lt ht), ← decPoly_pmul,
      decPoly_mul_X_code, decEll_decPoly hsupp]
    · simp only [Enc.prodLookup, List.map_map]; rfl
    · intro c hc
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hc
      refine Nat.or_lt_two_pow ?_ (oldPart_lt ht)
      -- entries of the product table are unions of table entries (or `0`), hence below `2^n`
      have hentry : ∀ (φ : List (ℕ × List ℕ)), Enc.wfPhi n nold φ = true → ∀ a : ℕ,
          ∀ μ ∈ (if a = 0 then [0] else Enc.phiLookup φ a), μ < 2 ^ n := by
        intro φ hwfφ a μ hμ
        split_ifs at hμ with ha
        · simp only [List.mem_singleton] at hμ; subst hμ; exact Nat.two_pow_pos n
        · unfold Enc.phiLookup at hμ
          cases hf : φ.find? (fun e => e.1 == a) with
          | none => rw [hf] at hμ; simp at hμ
          | some e =>
            rw [hf] at hμ
            exact lt_of_lt_of_le (((wfPhi_sound hwfφ).2 e (List.mem_of_find?_eq_some hf)).2.2 μ hμ).1
              (two_pow_le_two_pow hnn)
      exact pmul_codes_lt (hentry φ₁ hφ₁ _) (hentry φ₂ hφ₂ _) μ hμ

/-- **Soundness of the literal union check**: the product functional is a design of `E₁ ∪ E₂`. -/
theorem checkUnionProduct_sound (h : Enc.checkUnionProduct n nold D F E₁ E₂ supp φ₁ φ₂ = true) :
    Disjoint (decPackage n E₁).sel (decPackage n E₂).sel ∧
    IsDesign (oldSet n nold)
      (ellPhi (oldSet n nold) (decEll n supp)
        (prodPhi (decPackage n E₁).sel (decPackage n E₂).sel (decPhi n φ₁) (decPhi n φ₂)))
      D (F.map (decGen n)) ((decPackage n E₁).union (decPackage n E₂)) := by
  simp only [Enc.checkUnionProduct, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hcommon, hφ₁⟩, hφ₂⟩, hone⟩, hdisj⟩, hbase⟩, hcomp⟩ := h
  obtain ⟨hnn, hsupp, hF, hwf⟩ := wfCommon_sound hcommon
  have hsupp' : ∀ c ∈ supp, c < 2 ^ n := fun c hc => lt_of_lt_of_le (hsupp c hc) (two_pow_le_two_pow hnn)
  have hwf₁ : Enc.wfPackage n nold E₁ = true := by
    simp only [Enc.wfPackage, List.all_eq_true] at hwf ⊢
    exact fun B hB => hwf B (List.mem_append_left _ hB)
  have hwf₂ : Enc.wfPackage n nold E₂ = true := by
    simp only [Enc.wfPackage, List.all_eq_true] at hwf ⊢
    exact fun B hB => hwf B (List.mem_append_right _ hB)
  refine ⟨disjointSel_sound hwf₁ hwf₂ hdisj, ?_, ?_⟩
  · -- `ℓ_Φ 1 = 1`
    rw [ellPhi_apply, Psi_one _ _ (by simp [prodPhi, decPhi_empty])]
    exact decEll_one supp hone
  · intro p hp
    set Φ := prodPhi (decPackage n E₁).sel (decPackage n E₂).sel (decPhi n φ₁) (decPhi n φ₂) with hΦ
    have hrowval : ∀ {μ : ℕ}, μ < 2 ^ n → ∀ {l : List ℕ}, (∀ c ∈ l, c < 2 ^ n) →
        boolZ (Enc.xorList (l.map fun c =>
          Enc.ellProdMono nold (Enc.suppMask supp) (Enc.selMask E₁) (Enc.selMask E₂) φ₁ φ₂ (μ ||| c))) =
        decEll n supp (Psi (oldSet n nold) Φ (X (decMono n μ) * decPoly n l)) := by
      intro μ hμ l hl
      rw [← decPoly_map_or, boolZ_xorList, decPoly, map_list_sum, map_list_sum]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro c hc
      simp only [Function.comp]
      exact ellProdMono_eq hwf₁ hwf₂ hφ₁ hφ₂ hnn hsupp' (Nat.or_lt_two_pow hμ (hl c hc))
    have : Wext (oldSet n nold) D (F.map (decGen n)) ((decPackage n E₁).union (decPackage n E₂)) ≤
        LinearMap.ker (ellPhi (oldSet n nold) (decEll n supp) Φ) := by
      rw [← decPackage_union, Wext, W, Submodule.span_le]
      rintro q ⟨f, hf, m, hm, hd, rfl⟩
      obtain ⟨c, hc, rfl⟩ := exists_code m
      rw [SetLike.mem_coe, LinearMap.mem_ker, ellPhi_apply]
      have hbits := bits_subset_U hwf hc hm
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        have hcode := hbase g hg
        have hchg : g.charge ≤ D := by have := hd; simp only [decGen] at this; omega
        rw [ite_eq_left hchg, List.all_eq_true] at hcode
        have hmem : c ∈ Enc.submasks (List.range nold ++ Enc.eselectors ⟨E₁.blocks ++ E₂.blocks⟩) (D - g.charge) := by
          refine mem_submasks _ _ c hc hbits ?_
          rw [← deg_decMono]; simp only [decGen] at hd; omega
        have hrow := hcode c hmem
        rw [decide_eq_true_eq] at hrow
        have hgl : ∀ c ∈ g.poly, c < 2 ^ n :=
          fun c hc => lt_of_lt_of_le ((wfGen_sound (hF g hg)).2 c hc) (two_pow_le_two_pow hnn)
        rw [decGen, ← hrowval hc hgl, hrow]; rfl
      · rw [decPackage_gens hnn hwf] at hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        have hcode := hcomp g hg
        have hchg : g.charge ≤ D := by have := hd; simp only [decGen] at this; omega
        rw [ite_eq_left hchg, List.all_eq_true] at hcode
        have hmem : c ∈ Enc.submasks (List.range nold ++ Enc.eselectors ⟨E₁.blocks ++ E₂.blocks⟩) (D - g.charge) := by
          refine mem_submasks _ _ c hc hbits ?_
          rw [← deg_decMono]; simp only [decGen] at hd; omega
        have hrow := hcode c hmem
        rw [decide_eq_true_eq] at hrow
        rw [decGen, ← hrowval hc (egens_codes_lt hnn hwf g hg), hrow]; rfl
    exact LinearMap.mem_ker.1 (this hp)

end union

end ENS
