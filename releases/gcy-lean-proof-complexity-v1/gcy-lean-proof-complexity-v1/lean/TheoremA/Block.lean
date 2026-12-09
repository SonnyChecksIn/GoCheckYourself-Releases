import TheoremA.OneBlock

/-!
# Theorem A for one block: the case split (draft, steps 3 to 8)

24 October 2026.

* `oneBlock_const`  (in `OneBlock.lean`) : some argument is `1` (step 3);
* `oneBlock_acc`    : no argument is `1`, accuracy `h ≥ 2`: no nonzero companion is admitted at budget `≤ 4` (step 5);
* `oneBlock_one`    : no argument is `1`, accuracy `h = 1`: every admitted companion row is a parametrised
  contribution (`parSub`), and `core` applies (steps 6 to 8; zero arguments, quadratic and higher arguments, and all
  budgets `D ≤ 4` at once).
* `oneBlock`        : **Theorem A for one block**: `W_D(G ++ L, U ∪ S) ∩ A(U) ⊆ W_D(G, U)` for `D ≤ 4`.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-! ## A zip sum as a sum over indices -/

theorem zip_sum_fin : ∀ (l1 : List α) (l2 : List (Poly α)) (n : ℕ) (h1 : l1.length = n) (h2 : l2.length = n)
    (f : α → Poly α → Poly α),
    ((l1.zip l2).map fun rg => f rg.1 rg.2).sum =
      ∑ i : Fin n, f (l1[i.val]'(by rw [h1]; exact i.2)) (l2[i.val]'(by rw [h2]; exact i.2))
  | [], l2, n, h1, h2, f => by
    subst h1
    simp
  | a :: t, [], n, h1, h2, f => by simp at h2; subst h2; simp at h1
  | a :: t, b :: t2, n, h1, h2, f => by
    cases n with
    | zero => simp at h1
    | succ m =>
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [zip_sum_fin t t2 m (by simpa using h1) (by simpa using h2) f]

/-! ## The parametrised contributions form a subspace -/

variable {n : ℕ}

/-- The subspace of parametrised accuracy-one contributions allowed at budget `D`. -/
def parSub (U : Finset α) (D : ℕ) (g : Fin n → Poly α) (r : Fin n → α) : Submodule (ZMod 2) (Poly α) where
  carrier := {Q | ∃ a b, ParOK U D g a b ∧ Q = parSum g r a b}
  zero_mem' := ⟨0, 0, ⟨fun _ => ⟨Poly.varsIn_zero, Poly.degLE_zero⟩, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩,
    by simp [parSum]⟩
  add_mem' := by
    rintro Q Q' ⟨a, b, hab, rfl⟩ ⟨a', b', hab', rfl⟩
    refine ⟨a + a', b + b', ⟨fun i => ⟨(hab.1 i).1.add (hab'.1 i).1, (hab.1 i).2.add (hab'.1 i).2⟩,
      fun i hi => ⟨?_, fun k => ?_⟩⟩, ?_⟩
    · simp [(hab.2 i hi).1, (hab'.2 i hi).1]
    · simp [(hab.2 i hi).2 k, (hab'.2 i hi).2 k]
    · simp only [parSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      ring
  smul_mem' := by
    rintro c Q ⟨a, b, hab, rfl⟩
    refine ⟨c • a, fun i k => c * b i k, ⟨fun i => ⟨(hab.1 i).1.smul c, (hab.1 i).2.smul c⟩,
      fun i hi => ⟨?_, fun k => ?_⟩⟩, ?_⟩
    · simp [(hab.2 i hi).1]
    · simp [(hab.2 i hi).2 k]
    · simp only [parSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_mul_assoc, smul_add, Finset.smul_sum]
      simp only [Pi.smul_apply, smul_smul]

/-! ## Accuracy at least two -/

/-- With no argument equal to `1`, a nonzero companion has charge at least `1 + 2h`. -/
theorem companion_charge {B : Block α} {L : List (Gen α)} (hL : CompanionList B L)
    (h1 : (1 : Poly α) ∉ B.args) {e : Gen α} (he : e ∈ L) :
    ∃ g ∈ B.args, e.poly = g * B.factor ∧ (g = 0 ∨ (1 ≤ g.deg ∧ g.deg + B.h * (g.deg + 1) ≤ e.charge)) := by
  obtain ⟨g, hg, hpe, hce⟩ := hL e he
  refine ⟨g, hg, hpe, ?_⟩
  by_cases g0 : g = 0
  · exact Or.inl g0
  · exact Or.inr ⟨one_le_deg g0 (fun h => h1 (h ▸ hg)), hce g0⟩

/-- **Step 5 (accuracy `h ≥ 2`).** No nonzero companion is admitted at budget `D ≤ 4`. -/
theorem oneBlock_acc {U : Finset α} {G : List (Gen α)} (hG : ∀ f ∈ G, f.poly.VarsIn U) {B : Block α}
    (hB : B.WF U) {L : List (Gen α)} (hL : CompanionList B L) (h1 : (1 : Poly α) ∉ B.args) (hh : 2 ≤ B.h)
    {D : ℕ} (hD : D ≤ 4) {p : Poly α} (hp : p ∈ W D (G ++ L) (U ∪ B.selectors)) (hpU : p.VarsIn U) :
    p ∈ W D G U := by
  rw [W_append, Submodule.mem_sup] at hp
  obtain ⟨P, hP, Q, hQ, rfl⟩ := hp
  have hQ0 : Q = 0 := by
    have : W D L (U ∪ B.selectors) ≤ ⊥ := by
      rw [W, Submodule.span_le]
      rintro q ⟨e, he, m, _, hd, rfl⟩
      obtain ⟨g, _, hpe, hg⟩ := companion_charge hL h1 he
      rcases hg with rfl | ⟨hg, hce⟩
      · simp [hpe]
      · exfalso
        have : 2 * (g.deg + 1) ≤ B.h * (g.deg + 1) := Nat.mul_le_mul_right _ hh
        have : m.deg + e.charge ≤ 4 := hd.trans hD
        omega
    simpa using this hQ
  rw [hQ0, add_zero]
  exact mem_W_of_varsIn hB.disjoint hG hP (by rwa [hQ0, add_zero] at hpU)

/-! ## Accuracy one -/

/-- **Steps 6 to 8 (accuracy `h = 1`).** -/
theorem oneBlock_one {U : Finset α} {G : List (Gen α)} (hG : ∀ f ∈ G, f.poly.VarsIn U) {B : Block α}
    (hB : B.WF U) {L : List (Gen α)} (hL : CompanionList B L) (h1 : (1 : Poly α) ∉ B.args) (hh : B.h = 1)
    {D : ℕ} (hD : D ≤ 4) {p : Poly α} (hp : p ∈ W D (G ++ L) (U ∪ B.selectors)) (hpU : p.VarsIn U) :
    p ∈ W D G U := by
  obtain ⟨args, sel⟩ := B
  -- the single selector row
  obtain ⟨row0, rfl⟩ : ∃ row0, sel = [row0] := by
    match sel, hh with
    | [row0], _ => exact ⟨row0, rfl⟩
  set B : Block α := ⟨args, [row0]⟩ with hBdef
  set N := args.length with hN
  have hlen : row0.length = N := hB.rows row0 (List.mem_singleton_self _)
  have hflat : B.sel.flatten = row0 := by simp [hBdef]
  have hnd : row0.Nodup := by have := hB.nodup; rwa [hflat] at this
  let g : Fin N → Poly α := fun i => args[i.val]
  let r : Fin N → α := fun i => row0[i.val]'(by rw [hlen]; exact i.2)
  have hgU : ∀ i, (g i).VarsIn U := fun i => hB.args _ (List.getElem_mem _)
  have hr : Function.Injective r := by
    intro i j hij
    exact Fin.ext ((hnd.getElem_inj_iff).1 hij)
  have hrS : ∀ i, r i ∈ B.selectors := fun i => by
    show r i ∈ B.sel.flatten.toFinset
    rw [hflat, List.mem_toFinset]
    exact List.getElem_mem _
  have hfac : B.factor = 1 + ∑ j, Xv (r j) * g j := by
    have hs : B.selSum 0 = ∑ j, Xv (r j) * g j := by
      simp only [Block.selSum, hBdef, List.getD_cons_zero]
      exact zip_sum_fin row0 args N hlen rfl (fun x y => Xv x * y)
    simp only [Block.factor, show B.h = 1 from hh, List.range_one, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, hs]
  rw [W_append, Submodule.mem_sup] at hp
  obtain ⟨P, hP, Q, hQ, rfl⟩ := hp
  -- every admitted companion row is a parametrised contribution
  have hpar : W D L (U ∪ B.selectors) ≤ parSub U D g r := by
    rw [W, Submodule.span_le]
    rintro q ⟨e, he, m, hm, hd, rfl⟩
    obtain ⟨g0, hg0, hpe, hg0'⟩ := companion_charge hL h1 he
    rcases hg0' with rfl | ⟨hdeg, hce⟩
    · show X m * e.poly ∈ parSub U D g r
      rw [hpe, zero_mul, mul_zero]; exact Submodule.zero_mem _
    rw [show B.h = 1 from hh, one_mul] at hce
    have hm1 : m.deg + 3 ≤ D := by omega
    have hg1 : g0.deg ≤ 1 := by omega
    obtain ⟨i0, hi0, hgi0⟩ := List.mem_iff_getElem.1 hg0
    let j0 : Fin N := ⟨i0, hi0⟩
    have hgj0 : g j0 = g0 := hgi0
    have hadm : Adm D g j0 := ⟨hgj0 ▸ (Poly.degLE_deg g0).mono hg1, by omega⟩
    have hE : e.poly = g j0 * (1 + ∑ j, Xv (r j) * g j) := by rw [hpe, hfac, hgj0]
    have hcard : m.s.card ≤ 1 := by have : m.deg = m.s.card := rfl; omega
    show X m * e.poly ∈ parSub U D g r
    -- the multiplier is `1`, an old variable, or one selector
    have key : ∀ (a : Fin N → Poly α) (b : Fin N → Fin N → ZMod 2), ParOK U D g a b →
        X m * e.poly = parSum g r a b → X m * e.poly ∈ parSub U D g r :=
      fun a b hab he => ⟨a, b, hab, he⟩
    rcases Finset.eq_empty_or_nonempty m.s with h0 | ⟨x, hxm⟩
    · -- `m = 1`
      refine key (fun i => if i = j0 then 1 else 0) 0 ⟨fun i => ?_, fun i hi => ?_⟩ ?_
      · dsimp only
        split_ifs
        · exact ⟨Poly.varsIn_one, Poly.degLE_one⟩
        · exact ⟨Poly.varsIn_zero, Poly.degLE_zero⟩
      · have : i ≠ j0 := fun h => hi (h ▸ hadm)
        simp [this]
      · have hm : m = 1 := Mono.ext h0
        simp [parSum, hm, hE]
    · have hx1 : m.s = {x} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hxm, fun y hy => Finset.card_le_one.1 hcard y hy x hxm⟩
      rcases Finset.mem_union.1 (hm hxm) with hxU | hxS
      · -- an old variable
        refine key (fun i => if i = j0 then X m else 0) 0 ⟨fun i => ?_, fun i hi => ?_⟩ ?_
        · dsimp only
          split_ifs
          · refine ⟨Poly.varsIn_X (hx1 ▸ Finset.singleton_subset_iff.2 hxU), Poly.degLE_X ?_⟩
            have : m.deg = m.s.card := rfl
            omega
          · exact ⟨Poly.varsIn_zero, Poly.degLE_zero⟩
        · have : i ≠ j0 := fun h => hi (h ▸ hadm)
          simp [this]
        · simp [parSum, hE]
      · -- one selector `x = r k`
        have hx0 : x ∈ row0 := by
          have : x ∈ B.sel.flatten.toFinset := hxS
          rwa [hflat, List.mem_toFinset] at this
        obtain ⟨k0, hk0, hxk⟩ := List.mem_iff_getElem.1 hx0
        let k : Fin N := ⟨k0, hlen ▸ hk0⟩
        have hrk : r k = x := hxk
        refine key 0 (fun i k' => if i = j0 ∧ k' = k then 1 else 0) ⟨fun i => ⟨Poly.varsIn_zero, Poly.degLE_zero⟩,
          fun i hi => ⟨rfl, fun k' => ?_⟩⟩ ?_
        · have : i ≠ j0 := fun h => hi (h ▸ hadm)
          simp [this]
        · have hm : m = ⟨{r k}⟩ := Mono.ext (by rw [hx1, hrk])
          simp only [parSum, Pi.zero_apply, zero_add, ite_smul, one_smul, zero_smul]
          rw [Finset.sum_eq_single j0]
          · simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            rw [hm, hE]; rfl
          · intro i _ hi
            simp [hi]
          · simp
  obtain ⟨a, b, hab, hQeq⟩ := hpar hQ
  exact core hB.disjoint hD hG g hgU r hr hrS a b hab hpU hP (by rw [hQeq])

/-! ## Theorem A for one block -/

/-- **Theorem A for one block.** For a block `B` well formed relative to `U`, any companion list `L` of `B`, any base
`G` over `U` (any charges) and `D ≤ 4`: an old-only element of `W_D(G ++ L, U ∪ S)` lies in `W_D(G, U)`. -/
theorem oneBlock {U : Finset α} {G : List (Gen α)} (hG : ∀ f ∈ G, f.poly.VarsIn U) {B : Block α}
    (hB : B.WF U) {L : List (Gen α)} (hL : CompanionList B L) {D : ℕ} (hD : D ≤ 4) {p : Poly α}
    (hp : p ∈ W D (G ++ L) (U ∪ B.selectors)) (hpU : p.VarsIn U) : p ∈ W D G U := by
  by_cases h1 : (1 : Poly α) ∈ B.args
  · exact oneBlock_const hG hB hL h1 hp hpU
  · by_cases hh : B.h = 1
    · exact oneBlock_one hG hB hL h1 hh hD hp hpU
    · exact oneBlock_acc hG hB hL h1 (by have := hB.acc; omega) hD hp hpU

end ENS

end
