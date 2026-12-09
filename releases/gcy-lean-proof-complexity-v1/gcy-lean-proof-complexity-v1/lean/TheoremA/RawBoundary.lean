import TheoremA.Faithful
import TheoremA.Instances

/-!
# The boundary at the level of the draft's own definitions (polynomial ring)

24 October 2026.

The reduced-layer boundary (`Instances.lean`) is carried to the polynomial ring:

* `lift : A[V] → F2[V]` (multilinear lift) satisfies `red ∘ lift = id`, keeps variables and has
  `totalDegree (lift p) = deg p`;
* `liftBlock B` (arguments lifted, same selectors) has `(liftBlock B).red = B`, is well formed when `B` is, and the
  ordinary degree of each of its companions is at most the reduced layer's charge `deg g + h (q + 1)` (the upper half
  of step 4, `liftBlock_charge_le`);
* `transfer_one_mem` : if the reduced base `F` is the reduction of `F'` with ordinary-degree charges, then
  `1 ∈ C_D(F, E)` (reduced layer) gives `1 ∈ C_D(F', lift E)` (polynomial ring).

For the height-4 pyramid (`rawPF := pF` lifted; the base charges are checked to be the ordinary degrees by the kernel,
`pyr_charges`):

* `raw_pyr_C5_ne_R5` : `C_5(F, U₄) ≠ R_5(F)` with the draft's objects: **Theorem A fails at `D = 5`**;
* `raw_pyr_dENS_eq_five`, `raw_pyr_dNS_ge_six` : `d_ENS = 5`, `d_NS ≥ 6` with the draft's definitions
  (`dENSdraft`, `dNSdraft`);
* `raw_pyr_floor_six_false` : `min(d_NS, 6) ≤ d_ENS` is false with the draft's definitions.
-/

open Finset MvPolynomial ENS.Data ENS.Instances

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-! ## The multilinear lift -/

theorem red_lift (p : Poly α) : red (lift p) = p := by
  have : (red : RPoly α →ₐ[ZMod 2] Poly α).toLinearMap ∘ₗ lift = LinearMap.id := by
    apply Poly.linearMap_ext
    intro m
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, lift_X, map_prod, red_X, prod_Xv,
      LinearMap.id_coe, id_eq]
  exact congrArg (fun L => L p) this

theorem totalDegree_prod_X_le (s : Finset α) : (∏ v ∈ s, (MvPolynomial.X v : RPoly α)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun v _ => (totalDegree_X (R := ZMod 2) v).le).trans ?_
  simp

theorem totalDegree_lift_le (p : Poly α) : (lift p).totalDegree ≤ p.deg := by
  conv_lhs => rw [eq_sum_X p]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [map_smul, lift_X]
  exact (totalDegree_smul_le _ _).trans ((totalDegree_prod_X_le m.s).trans (Poly.degLE_deg p m hm))

theorem totalDegree_lift (p : Poly α) : (lift p).totalDegree = p.deg :=
  le_antisymm (totalDegree_lift_le p) (by simpa [red_lift] using deg_red_le (lift p))

theorem vars_lift {p : Poly α} {U : Finset α} (hp : p.VarsIn U) : (lift p).vars ⊆ U := by
  conv_lhs => rw [eq_sum_X p]
  rw [map_sum]
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun m hm => ?_)
  rw [map_smul, lift_X]
  have hsm : ∀ (c : ZMod 2) (q : RPoly α), (c • q).vars ⊆ q.vars := by
    intro c q
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · rw [zero_smul, vars_0]; exact Finset.empty_subset _
    · rw [one_smul]
  refine (hsm _ _).trans ((vars_prod _).trans ?_)
  intro w hw
  obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 hw
  rw [vars_X, Finset.mem_singleton] at hw
  rw [hw]
  exact hp m hm hv

/-! ## Lifted blocks -/

/-- A reduced block with its arguments lifted to the polynomial ring. -/
def liftBlock (B : Block α) : RBlock α := ⟨B.args.map lift, B.sel⟩

theorem liftBlock_red (B : Block α) : (liftBlock B).red = B := by
  simp [liftBlock, RBlock.red, List.map_map, Function.comp_def, red_lift]

theorem liftBlock_WF {U : Finset α} {B : Block α} (hB : B.WF U) : (liftBlock B).WF U where
  acc := hB.acc
  rows := fun l hl => by rw [liftBlock, List.length_map]; exact hB.rows l hl
  nodup := hB.nodup
  fresh := hB.fresh
  args := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact vars_lift (hB.args g' hg')

theorem rLeveled_lift : ∀ (U : Finset α) (Bs : List (Block α)), Leveled U Bs → RLeveled U (Bs.map liftBlock)
  | _, [], _ => trivial
  | U, B :: Bs, h => ⟨liftBlock_WF h.1, by rw [liftBlock_red]; exact rLeveled_lift _ Bs h.2⟩

theorem totalDegree_list_sum_le {k : ℕ} : ∀ l : List (RPoly α), (∀ p ∈ l, p.totalDegree ≤ k) →
    l.sum.totalDegree ≤ k
  | [], _ => by simp
  | p :: l, h => by
    rw [List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (h p (List.mem_cons_self ..))
      (totalDegree_list_sum_le l fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- **Step 4, upper half, for lifted blocks**: the ordinary degree of a companion is at most `deg g + h (q + 1)`. -/
theorem liftBlock_charge_le (B : Block α) {g : Poly α} (hg : g ∈ B.args) :
    (lift g * (liftBlock B).factor).totalDegree ≤ g.deg + B.h * (B.argDeg + 1) := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_lift_le g) ?_)
  refine (totalDegree_list_prod _).trans ?_
  rw [List.map_map]
  have hu : ∀ u, (1 - (liftBlock B).selSum u).totalDegree ≤ B.argDeg + 1 := by
    intro u
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_)
    refine totalDegree_list_sum_le _ fun p hp => ?_
    obtain ⟨⟨r, G⟩, hrG, rfl⟩ := List.mem_map.1 hp
    have hG : G ∈ B.args.map lift := (List.of_mem_zip hrG).2
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hG
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    exact Nat.add_le_add_right ((totalDegree_lift_le g').trans (Block.deg_le_argDeg hg')) 1
  have : ∀ l : List ℕ, ((l.map ((totalDegree ∘ fun u => 1 - (liftBlock B).selSum u))).sum ≤
      l.length * (B.argDeg + 1)) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm (l.length * _)]
      exact Nat.add_le_add (hu a) ih
  have h := this (List.range (liftBlock B).h)
  rwa [List.length_range, show (liftBlock B).h = B.h from rfl] at h

/-! ## Transfer from the reduced layer to the polynomial ring -/

theorem W_mono_charge (D : ℕ) {G G' : List (Gen α)}
    (h : ∀ f ∈ G, ∃ f' ∈ G', f'.poly = f.poly ∧ f'.charge ≤ f.charge) (U : Finset α) : W D G U ≤ W D G' U := by
  rw [W, Submodule.span_le]
  rintro p ⟨f, hf, m, hm, hd, rfl⟩
  obtain ⟨f', hf', hp, hc⟩ := h f hf
  rw [← hp]
  exact row_mem_W hf' hm (le_trans (Nat.add_le_add_left hc _) hd)

theorem selOf_map_liftBlock_red (Bs : List (Block α)) : rawSel (Bs.map liftBlock) = selOf Bs := by
  simp [rawSel, List.map_map, Function.comp_def, liftBlock_red]

/-- **Transfer.** If the reduced base is the reduction of a polynomial base with ordinary-degree charges, every
reduced-layer extended row space lies in the polynomial-ring row space of the lifted package. -/
theorem Wext_le_rawW (old : Finset α) {F' : List (RPoly α)} (D : ℕ) (E : Package α) :
    Wext old D (F'.map ofRaw) E ≤ rawW D (F' ++ rawGens (E.blocks.map liftBlock)) (old ∪ rawSel (E.blocks.map liftBlock)) := by
  rw [rawW_eq, selOf_map_liftBlock_red, Wext, Package.sel_eq_selOf, List.map_append]
  refine W_mono_charge D (fun f hf => ?_) _
  rcases List.mem_append.1 hf with hf | hf
  · exact ⟨f, List.mem_append_left _ hf, rfl, le_rfl⟩
  · simp only [Package.gens, List.mem_flatMap] at hf
    obtain ⟨B, hB, hfB⟩ := hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hfB
    refine ⟨ofRaw (lift g * (liftBlock B).factor), List.mem_append_right _ ?_, ?_, ?_⟩
    · refine List.mem_map.2 ⟨lift g * (liftBlock B).factor, ?_, rfl⟩
      simp only [rawGens, List.mem_flatMap, List.mem_map]
      exact ⟨liftBlock B, ⟨B, hB, rfl⟩, List.mem_map.2 ⟨lift g, List.mem_map.2 ⟨g, hg, rfl⟩, rfl⟩⟩
    · show red (lift g * (liftBlock B).factor) = g * B.factor
      rw [map_mul, red_lift, RBlock.red_factor, liftBlock_red]
    · exact liftBlock_charge_le B hg

/-- `1 ∈ C_D(F, E)` in the reduced layer gives `1 ∈ C_D(F', lift E)` in the polynomial ring. -/
theorem transfer_one_mem (old : Finset α) {F' : List (RPoly α)} {D : ℕ} {E : Package α}
    (h : HasExtRefutation old D (F'.map ofRaw) E) : (1 : Poly α) ∈ rawC old D F' (E.blocks.map liftBlock) :=
  ⟨Wext_le_rawW old D E h.1, Poly.varsIn_one⟩

end ENS

/-! ## The height-4 pyramid in the polynomial ring -/

namespace ENS.Instances

/-- The pyramid base as polynomials in `F2[x]`. -/
abbrev rawPF : List (RPoly (Fin 32)) := pyrBase.map fun g => lift (decPoly 32 g.poly)

/-- The base charges are the ordinary degrees (kernel check). -/
theorem pyr_charges_check : pyrBase.all (fun g => g.charge == Enc.edeg 32 g.poly && Enc.nodupB g.poly &&
    g.poly.all fun c => decide (c < 2 ^ 32)) = true := by
  decide +kernel

theorem pyr_charges : rawPF.map ofRaw = pF := by
  rw [List.map_map]
  refine List.map_congr_left fun g hg => ?_
  have h := List.all_eq_true.1 pyr_charges_check g hg
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hnd⟩, hlt⟩ := h
  show (⟨red (lift (decPoly 32 g.poly)), (lift (decPoly 32 g.poly)).totalDegree⟩ : Gen (Fin 32)) =
    ⟨decPoly 32 g.poly, g.charge⟩
  rw [red_lift, totalDegree_lift, deg_decPoly g.poly (nodupB_sound _ hnd) hlt, hc]

theorem rawPF_vars : ∀ f ∈ rawPF, f.vars ⊆ pOld := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have hwfF : ∀ g ∈ pyrBase, Enc.wfGen 15 g = true := by decide +kernel
  exact vars_lift (varsIn_decPoly (wfGen_sound (hwfF g hg)).2)

/-- The lifted union `U₄`. -/
abbrev rawU4 : List (RBlock (Fin 32)) := pU4.blocks.map liftBlock

theorem raw_pyr_leveled : RLeveled pOld rawU4 := rLeveled_lift _ _ pyr_leveled

theorem raw_pyr_R (D : ℕ) : rawW D rawPF pOld = R pOld D pF := by
  rw [rawW_eq, pyr_charges, R]

/-- `1 ∈ C_5(F, U₄)` with the draft's objects. -/
theorem raw_pyr_break : (1 : Poly (Fin 32)) ∈ rawC pOld 5 rawPF rawU4 := by
  have h := pyrA_break
  rw [← pyr_charges] at h
  exact transfer_one_mem pOld h

/-- `1 ∉ R_D(F)` for `D ≤ 5` with the draft's objects. -/
theorem raw_pyr_not_R {D : ℕ} (hD : D ≤ 5) : (1 : Poly (Fin 32)) ∉ rawW D rawPF pOld := by
  rw [raw_pyr_R]; exact pyr_not_R hD

/-- **Theorem A fails at `D = 5`, with the draft's objects** (polynomial ring, ordinary-degree charges,
Krajíček companions). -/
theorem raw_pyr_C5_ne_R5 : rawC pOld 5 rawPF rawU4 ≠ rawW 5 rawPF pOld := by
  intro h
  have h1 := raw_pyr_break
  rw [h] at h1
  exact raw_pyr_not_R le_rfl h1

/-- No NS identity of degree `≤ 5`: `d_NS ≥ 6` with the draft's definition. -/
theorem raw_pyr_dNS_ge_six : 6 ≤ dNSdraft pOld rawPF := by
  refine le_iInf fun D => le_iInf fun hid => ?_
  by_contra hlt
  have hD : D ≤ 5 := by
    have : (D : ℕ∞) < 6 := lt_of_not_ge hlt
    exact_mod_cast Order.le_of_lt_add_one (by simpa using this)
  exact raw_pyr_not_R hD ((nsCert_iff rawPF_vars).1 ((nsIdentity_iff _ _ _).1 hid))

/-- **`d_ENS = 5` with the draft's definitions.** -/
theorem raw_pyr_dENS_eq_five : dENSdraft pOld rawPF = 5 := by
  apply le_antisymm
  · exact iInf_le_of_le 5 (iInf_le_of_le rawU4 (iInf_le_of_le ⟨raw_pyr_leveled, raw_pyr_break⟩ (by norm_num)))
  · have h := degree_floor_draft pOld rawPF_vars
    rwa [min_eq_right (le_trans (by norm_num) raw_pyr_dNS_ge_six)] at h

/-- **The floor cannot be raised to six, with the draft's definitions.** -/
theorem raw_pyr_floor_six_false : ¬ min (dNSdraft pOld rawPF) 6 ≤ dENSdraft pOld rawPF := by
  rw [raw_pyr_dENS_eq_five, min_eq_right raw_pyr_dNS_ge_six]
  norm_num

end ENS.Instances

end
