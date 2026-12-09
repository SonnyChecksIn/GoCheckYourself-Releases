import TheoremG.Subst
import U56.Syzygy

/-!
# Theorem 2 of prove-r56-u56-syzygy-lane-008: `C_5(G, B) ⊆ R_6(G)` for one accuracy-1 block

24 October 2026.

Written source: `prove-r56-u56-syzygy-lane-008\FINDING.md` §2 Theorem 2, accepted with the scope fix of
`replay-prove-r56-u56-syzygy-lane-008\REVIEW.md` (row G4, verdict item 1): `B` is ONE accuracy-1, level-1
block with `m ≤ 3` arguments of degree exactly 1.

"A base `G` in a Boolean ring `𝔄`" is modelled as in the Theorem G development: `𝔄` is the subring of `Poly α`
of polynomials over a variable set `U` (`ENS.A U`), the base is a list of generators over `U`, and the base row
spaces are `R U d G` (multipliers over `U`).  The block's selectors `ts` are fresh (not in `U`).

## Proof route (differs from the written one; BRIDGE.md §2)

The written proof applies union-theory-001 Lemma 5 and then Theorem 1 (Identity 2).  Lean uses the selector
substitution `σ = subst (tauL L)` with `L = ts.zip args`:

    t_ℓ ↦ Π_{ℓ' > ℓ} (1 + g_{ℓ'})        (for m = 3: t₁ ↦ c₁ = (1+g₂)(1+g₃), t₂ ↦ c₂ = 1+g₃, t₃ ↦ 1),

every other variable fixed.  Then
* `σ(Π_B) = Π_ℓ (1 + g_ℓ) = Ω_g` (`telescope`, any commutative ring), so `σ` kills every companion `g_j Π_B`
  (`mul_omegaL`: `g_j Ω_g = 0`, Step 1 of Theorem 1);
* a base row `X m · f` at budget `D` goes to a row at budget `D + 1`, because only `t₁` is sent to a polynomial of
  degree 2 (here `m ≤ 3` is used);
* `σ` fixes `𝔄`.
So `C_D(G, B) = σ(C_D(G, B)) ⊆ R_{D+1}(G)` for every `D` (`C_le_R_succ`).  Identity 2 of Theorem 1 is the
coefficient form of this substitution.  The written route itself is also formalised from Lemma 5's conclusions
(`u_mem_R6_of_lemma5_conditions`), so both steps after Lemma 5 are checked; Lemma 5 itself is not formalised.
-/

open Finset

noncomputable section

namespace ENS

namespace U56

variable {α : Type*} [DecidableEq α]

/-! ## The substitution and the telescoping identity -/

/-- `Ω_L = Π_{(t, g) ∈ L} (1 + g)`. -/
def omegaL (L : List (α × Poly α)) : Poly α := (L.map fun p => 1 + p.2).prod

/-- `t_ℓ ↦ Π_{ℓ' > ℓ} (1 + g_{ℓ'})` for the selectors of `L` (earliest occurrence), every other variable fixed. -/
def tauL : List (α × Poly α) → α → Poly α
  | [], v => Xv v
  | p :: L, v => if v = p.1 then omegaL L else tauL L v

theorem tauL_of_not_mem : ∀ (L : List (α × Poly α)) {v : α}, v ∉ L.map Prod.fst → tauL L v = Xv v
  | [], _, _ => rfl
  | p :: L, v, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [tauL, if_neg h.1]
    exact tauL_of_not_mem L h.2

/-- **Telescoping**: `1 + Σ_ℓ τ(t_ℓ) g_ℓ = Π_ℓ (1 + g_ℓ)` (selectors distinct; any commutative ring). -/
theorem telescope : ∀ (L : List (α × Poly α)), (L.map Prod.fst).Nodup →
    1 + (L.map fun p => tauL L p.1 * p.2).sum = omegaL L
  | [], _ => by simp [omegaL]
  | p :: L, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have hrest : (L.map fun q => tauL (p :: L) q.1 * q.2) = L.map fun q => tauL L q.1 * q.2 := by
      apply List.map_congr_left
      intro q hq
      have hq' : q.1 ≠ p.1 := fun e => h.1 (List.mem_map.2 ⟨q, hq, e⟩)
      simp only [tauL, if_neg hq']
    have ih := telescope L h.2
    have hhead : tauL (p :: L) p.1 = omegaL L := by simp [tauL]
    show 1 + (tauL (p :: L) p.1 * p.2 + (L.map fun q => tauL (p :: L) q.1 * q.2).sum) = (1 + p.2) * omegaL L
    rw [hhead, hrest, ← ih]
    ring

/-- Every argument annihilates `Ω_L` (Step 1 of Theorem 1: `g (1 + g) = 0`). -/
theorem mul_omegaL : ∀ (L : List (α × Poly α)) {g : Poly α}, g ∈ L.map Prod.snd → g * omegaL L = 0
  | [], _, h => by simp at h
  | p :: L, g, h => by
    simp only [omegaL, List.map_cons, List.prod_cons] at h ⊢
    rcases List.mem_cons.1 h with rfl | h
    · rw [← mul_assoc, mul_one_add_self Poly.mul_self, zero_mul]
    · have := mul_omegaL L h
      simp only [omegaL] at this
      rw [mul_left_comm, this, mul_zero]

theorem omegaL_varsIn {U : Finset α} : ∀ (L : List (α × Poly α)), (∀ g ∈ L.map Prod.snd, g.VarsIn U) →
    (omegaL L).VarsIn U
  | [], _ => by simpa [omegaL] using Poly.varsIn_one
  | p :: L, h => by
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h
    have := omegaL_varsIn L h.2
    simp only [omegaL, List.map_cons, List.prod_cons] at this ⊢
    exact (Poly.varsIn_one.add h.1).mul this

theorem omegaL_degLE : ∀ (L : List (α × Poly α)), (∀ g ∈ L.map Prod.snd, g.DegLE 1) →
    (omegaL L).DegLE L.length
  | [], _ => by simpa [omegaL] using (Poly.degLE_one (α := α) (d := 0))
  | p :: L, h => by
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h
    have := omegaL_degLE L h.2
    simp only [omegaL, List.map_cons, List.prod_cons, List.length_cons] at this ⊢
    exact ((Poly.degLE_one.add h.1).mul this).mono (by omega)

theorem tauL_varsIn {U : Finset α} : ∀ (L : List (α × Poly α)), (∀ g ∈ L.map Prod.snd, g.VarsIn U) →
    ∀ v ∈ L.map Prod.fst, (tauL L v).VarsIn U
  | [], _, v, hv => by simp at hv
  | p :: L, h, v, hv => by
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h hv
    simp only [tauL]
    split_ifs with hvp
    · exact omegaL_varsIn L h.2
    · exact tauL_varsIn L h.2 v (hv.resolve_left hvp)

theorem tauL_degLE : ∀ (L : List (α × Poly α)), (∀ g ∈ L.map Prod.snd, g.DegLE 1) →
    ∀ v ∈ L.map Prod.fst, (tauL L v).DegLE (L.length - 1)
  | [], _, v, hv => by simp at hv
  | p :: L, h, v, hv => by
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h hv
    simp only [tauL, List.length_cons, Nat.add_sub_cancel]
    split_ifs with hvp
    · exact omegaL_degLE L h.2
    · exact (tauL_degLE L h.2 v (hv.resolve_left hvp)).mono (by omega)

/-- The degree weights: the selector `t₁` (head of the list) goes to degree `≤ 2`, every other variable to degree `≤ 1`
(this is where `m ≤ 3` is used). -/
theorem tauL_weight {U : Finset α} (L : List (α × Poly α)) (hU : ∀ g ∈ L.map Prod.snd, g.VarsIn U)
    (hd : ∀ g ∈ L.map Prod.snd, g.DegLE 1) (hlen : L.length ≤ 3) (hfresh : ∀ t ∈ L.map Prod.fst, t ∉ U)
    {v : α} (hv : v ∈ U ∪ (L.map Prod.fst).toFinset) :
    (tauL L v).VarsIn U ∧ (tauL L v).DegLE (if v ∈ ((L.map Prod.fst).take 1).toFinset then 2 else 1) := by
  rcases Finset.mem_union.1 hv with hvU | hvT
  · have hnot : v ∉ L.map Prod.fst := fun h => hfresh v h hvU
    rw [tauL_of_not_mem L hnot]
    refine ⟨Poly.varsIn_Xv hvU, ?_⟩
    split_ifs <;> exact (Poly.degLE_Xv v).mono (by omega)
  · rw [List.mem_toFinset] at hvT
    refine ⟨tauL_varsIn L hU v hvT, ?_⟩
    cases L with
    | nil => simp at hvT
    | cons p L =>
      simp only [List.map_cons, List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.mem_singleton]
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hd hvT
      simp only [tauL]
      by_cases hvp : v = p.1
      · rw [if_pos hvp, if_pos hvp]
        exact (omegaL_degLE L hd.2).mono (by omega)
      · rw [if_neg hvp, if_neg hvp]
        exact (tauL_degLE L hd.2 v (hvT.resolve_left hvp)).mono (by omega)

theorem zip_fst_snd : ∀ L : List (α × Poly α), (L.map Prod.fst).zip (L.map Prod.snd) = L
  | [] => rfl
  | p :: L => by simp [zip_fst_snd L]

/-! ## The block `⟨L.map snd, [L.map fst]⟩` -/

theorem factor_eq {B : Block α} {L : List (α × Poly α)} (hargs : B.args = L.map Prod.snd)
    (hsel : B.sel = [L.map Prod.fst]) :
    B.factor = 1 + (L.map fun rg => Xv rg.1 * rg.2).sum := by
  simp [Block.factor, Block.h, Block.selSum, hsel, hargs, zip_fst_snd]

/-- **The substitution kills every companion of the block.** -/
theorem subst_companion {B : Block α} {L : List (α × Poly α)} {U : Finset α} (hargs : B.args = L.map Prod.snd)
    (hsel : B.sel = [L.map Prod.fst]) (hnd : (L.map Prod.fst).Nodup)
    (hU : ∀ g ∈ L.map Prod.snd, g.VarsIn U) (hfresh : ∀ t ∈ L.map Prod.fst, t ∉ U)
    {f : Gen α} (hf : f ∈ B.companions) : subst (tauL L) f.poly = 0 := by
  have hfix : ∀ v ∈ U, tauL L v = Xv v := fun v hv => tauL_of_not_mem L fun h => hfresh v h hv
  simp only [Block.companions, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  rw [hargs] at hg
  have hσfac : subst (tauL L) B.factor = omegaL L := by
    rw [factor_eq hargs hsel, map_add, map_one, map_list_sum, List.map_map, ← telescope L hnd]
    congr 2
    apply List.map_congr_left
    intro q hq
    simp only [Function.comp_apply, map_mul, subst_Xv]
    rw [subst_eq_self hfix (hU q.2 (List.mem_map_of_mem hq))]
  show subst (tauL L) (g * B.factor) = 0
  rw [map_mul, hσfac, subst_eq_self hfix (hU g hg), mul_omegaL L hg]

/-- **Theorem 2, wider form (Lean).**  One accuracy-1 block with at most 3 fresh selectors and arguments over
`U` of degree `≤ 1`; any base `G` over `U`; any budget `D`:  `C_D(G, B) ⊆ R_{D+1}(G)`. -/
theorem C_le_R_succ_core {U : Finset α} {G : List (Gen α)} {B : Block α} {L : List (α × Poly α)} {D : ℕ}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) (hargs : B.args = L.map Prod.snd) (hsel : B.sel = [L.map Prod.fst])
    (hlen : L.length ≤ 3) (hnd : (L.map Prod.fst).Nodup) (hfresh : ∀ t ∈ L.map Prod.fst, t ∉ U)
    (hU : ∀ g ∈ L.map Prod.snd, g.VarsIn U) (hd : ∀ g ∈ L.map Prod.snd, g.DegLE 1) :
    C U D G ⟨[B]⟩ ≤ R U (D + 1) G := by
  have hfix : ∀ v ∈ U, tauL L v = Xv v := fun v hv => tauL_of_not_mem L fun h => hfresh v h hv
  have hgens : (⟨[B]⟩ : Package α).gens = B.companions := by simp [Package.gens]
  have hsels : (⟨[B]⟩ : Package α).sel = (L.map Prod.fst).toFinset := by simp [Package.sel, hsel]
  set S : Finset α := ((L.map Prod.fst).take 1).toFinset with hS
  have hScard : S.card ≤ 1 :=
    (List.toFinset_card_le _).trans ((List.length_take_le _ _).trans (by simp))
  have key : Wext U D G ⟨[B]⟩ ≤ (R U (D + 1) G).comap (subst (tauL L)).toLinearMap := by
    rw [Wext, hgens, hsels, W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hdm, rfl⟩
    show subst (tauL L) (X m * f.poly) ∈ W (D + 1) G U
    rw [map_mul]
    rcases List.mem_append.1 hf with hfG | hfC
    · rw [subst_X, subst_eq_self hfix (hG f hfG)]
      obtain ⟨hv, hdeg⟩ := prod_degLE_varsIn (τ := tauL L) (S := S) (U' := U) (e := 2) m.s
        fun v hv => tauL_weight L hU hd hlen hfresh (hm hv)
      have hfil : (m.s.filter (· ∈ S)).card ≤ 1 :=
        (Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2).trans hScard
      rw [← one_mul f.poly, ← X_one]
      refine mul_row_mem_W (k := m.deg + 1) (hdeg.mono ?_) hv hfG (by simp) ?_
      · unfold Mono.deg; omega
      · simp only [Mono.deg, Mono.one_s, Finset.card_empty] at hdm ⊢; omega
    · rw [subst_companion hargs hsel hnd hU hfresh hfC, mul_zero]
      exact Submodule.zero_mem _
  intro p hp
  obtain ⟨hW, hA⟩ := Submodule.mem_inf.1 hp
  have := key hW
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, subst_eq_self hfix ((mem_A U).1 hA)] at this
  exact this

/-- **Theorem 2, wider form, stated on the block itself** (`B.sel = [ts]`, `ts` the selectors). -/
theorem C_le_R_succ {U : Finset α} {G : List (Gen α)} {B : Block α} {ts : List α} {D : ℕ}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) (hsel : B.sel = [ts]) (hlen : ts.length = B.args.length)
    (harity : B.args.length ≤ 3) (hnd : ts.Nodup) (hfresh : ∀ t ∈ ts, t ∉ U)
    (hargs : ∀ g ∈ B.args, g.VarsIn U ∧ g.DegLE 1) :
    C U D G ⟨[B]⟩ ≤ R U (D + 1) G := by
  have hfst : (ts.zip B.args).map Prod.fst = ts := List.map_fst_zip (le_of_eq hlen)
  have hsnd : (ts.zip B.args).map Prod.snd = B.args := List.map_snd_zip (le_of_eq hlen.symm)
  refine C_le_R_succ_core (L := ts.zip B.args) hG hsnd.symm (by rw [hfst, hsel]) ?_ (by rwa [hfst])
    (by rwa [hfst]) (by rw [hsnd]; exact fun g hg => (hargs g hg).1) (by rw [hsnd]; exact fun g hg => (hargs g hg).2)
  rw [List.length_zip]; omega

/-! ## Theorem 2 in the replay's corrected scope -/

/-- **The scope of REVIEW.md verdict item 1**, as a hypothesis: `B` is one block of accuracy 1 (one selector list
`ts`, one selector per argument, selectors distinct and fresh for `U`), level 1 (arguments over `U`), with
`m ≤ 3` arguments, each of degree exactly 1. -/
structure OneBlockScope (U : Finset α) (B : Block α) (ts : List α) : Prop where
  accuracy_one : B.sel = [ts]
  complete : ts.length = B.args.length
  arity_le_three : B.args.length ≤ 3
  sel_nodup : ts.Nodup
  sel_fresh : ∀ t ∈ ts, t ∉ U
  level_one : ∀ g ∈ B.args, g.VarsIn U
  degree_exactly_one : ∀ g ∈ B.args, g.deg = 1

/-- **Theorem 2 (lane-008, replay scope).**  For any base `G` over `U` and one accuracy-1, level-1 block `B`
with `m ≤ 3` arguments of degree exactly 1:  `C_5(G, B) ⊆ R_6(G)`. -/
theorem theorem2 {U : Finset α} {G : List (Gen α)} {B : Block α} {ts : List α}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) (hB : OneBlockScope U B ts) :
    C U 5 G ⟨[B]⟩ ≤ R U 6 G :=
  C_le_R_succ hG hB.accuracy_one hB.complete hB.arity_le_three hB.sel_nodup hB.sel_fresh
    fun g hg => ⟨hB.level_one g hg, (Poly.degLE_deg g).mono (hB.degree_exactly_one g hg).le⟩

/-! ## The written route after Lemma 5 (Step 2 of the written proof of Theorem 2) -/

theorem one_add_varsIn {U : Finset α} {g : Poly α} (h : g.VarsIn U) : (1 + g).VarsIn U :=
  Poly.varsIn_one.add h

theorem one_add_degLE {g : Poly α} (h : g.DegLE 1) : (1 + g).DegLE 1 := Poly.degLE_one.add h

/-- **Step 2 of the written proof of Theorem 2.**  If `u, v_ℓ, w_{ℓℓ'} ∈ I_g` satisfy the conclusions of
union-theory-001 Lemma 5 (`α_ℓ ∈ R_4(G)`, `δ_{ℓℓ'} ∈ R_3(G)`, `ε₁₂₃ ∈ R_2(G)`) and the arguments are over `U` of
degree `≤ 1`, then `u ∈ R_6(G)` (by Theorem 1, Identity 2, and the row calculus). -/
theorem u_mem_R6_of_lemma5_conditions {U : Finset α} {G : List (Gen α)}
    {g₁ g₂ g₃ u v₁ v₂ v₃ w₁₂ w₁₃ w₂₃ : Poly α}
    (hg₂ : g₂.VarsIn U ∧ g₂.DegLE 1) (hg₃ : g₃.VarsIn U ∧ g₃.DegLE 1)
    (hu : u ∈ Ideal.span ({g₁, g₂, g₃} : Set (Poly α)))
    (hv₁ : v₁ ∈ Ideal.span ({g₁, g₂, g₃} : Set (Poly α))) (hv₂ : v₂ ∈ Ideal.span ({g₁, g₂, g₃} : Set (Poly α)))
    (hv₃ : v₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set (Poly α)))
    (hw₁₂ : w₁₂ ∈ Ideal.span ({g₁, g₂, g₃} : Set (Poly α)))
    (hw₁₃ : w₁₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set (Poly α)))
    (hw₂₃ : w₂₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set (Poly α)))
    (hα₁ : alpha g₁ u v₁ ∈ R U 4 G) (hα₂ : alpha g₂ u v₂ ∈ R U 4 G) (hα₃ : alpha g₃ u v₃ ∈ R U 4 G)
    (hδ₁₂ : delta g₁ g₂ v₁ v₂ w₁₂ ∈ R U 3 G) (hδ₁₃ : delta g₁ g₃ v₁ v₃ w₁₃ ∈ R U 3 G)
    (hδ₂₃ : delta g₂ g₃ v₂ v₃ w₂₃ ∈ R U 3 G) (hε : epsilon g₁ g₂ g₃ w₁₂ w₁₃ w₂₃ ∈ R U 2 G) :
    u ∈ R U 6 G := by
  rw [syzygy_identity_two Poly.mul_self g₁ g₂ g₃ u v₁ v₂ v₃ w₁₂ w₁₃ w₂₃ hu hv₁ hv₂ hv₃ hw₁₂ hw₁₃ hw₂₃]
  simp only [R] at *
  have m34 := W_mono_D (show 3 ≤ 4 by omega) G U
  have m24 := W_mono_D (show 2 ≤ 4 by omega) G U
  have hc₁ := mul_mem_W (k := 2) (((one_add_degLE hg₂.2).mul (one_add_degLE hg₃.2)).mono le_rfl)
    ((one_add_varsIn hg₂.1).mul (one_add_varsIn hg₃.1))
    (add_mem (add_mem (add_mem hα₁ (m34 hδ₁₂)) (m34 hδ₁₃)) (m24 hε))
  have hc₂ := mul_mem_W (k := 1) (one_add_degLE hg₃.2) (one_add_varsIn hg₃.1) (add_mem hα₂ (m34 hδ₂₃))
  exact add_mem (add_mem hc₁ (W_mono_D (by omega) G U hc₂)) (W_mono_D (by omega) G U hα₃)

end U56

end ENS

end
