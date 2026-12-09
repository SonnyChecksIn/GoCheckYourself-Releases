import TheoremP.TheoremP

/-!
# The named completable packages of Corollary P2

24 October 2026. Source: `union-theory-001/THEOREM.md`, Section 5 ("arity-one blocks,
blocks with a constant argument, blocks whose arguments sum to 1", and case (ii): "every block whose arguments sum
to 1 modulo the base by a single base polynomial of degree ≤ 1 (set the selectors to 1)").

All examples are single blocks of accuracy `h = 1` with one selector per argument and level-one arguments
(`oneRowPkg gs rs`); the companions are `g_i (1 + Σ_j r_j g_j)`.  The accuracy and the row length are part of the
hypotheses (audit note N1): with `h = 0` the "companion" is the bare argument and the arity-one claim is false
(`accuracyZero_not_affine`).  Two-variable packages (Theorem C2 of the two-bit proof) are Lean-verified in a
separate model (lean-c2-001, `TwoBit.theoremC2`) and are NOT connected to this model.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α] (old : Finset α)

theorem Poly.add_self_eq_zero (p : Poly α) : p + p = 0 := by
  rw [← two_smul (ZMod 2) p, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- One block of accuracy one with arguments `gs` and one selector `r_j` per argument. -/
def oneRowPkg (gs : List (Poly α)) (rs : List α) : Package α := ⟨[⟨gs, [rs]⟩]⟩

/-- `Σ_j σ(r_j) g_j`. -/
def oneRowSum (gs : List (Poly α)) (rs : List α) (σ : α → Poly α) : Poly α :=
  ((rs.zip gs).map fun rg => σ rg.1 * rg.2).sum

theorem oneRowPkg_sel (gs : List (Poly α)) (rs : List α) : (oneRowPkg gs rs).sel = rs.toFinset := by
  simp [oneRowPkg, Package.sel]

theorem mem_oneRowPkg_gens {gs : List (Poly α)} {rs : List α} {c : Gen α} (hc : c ∈ (oneRowPkg gs rs).gens) :
    ∃ g ∈ gs, c.poly = g * (1 + ((rs.zip gs).map fun rg => Xv rg.1 * rg.2).sum) ∧
      c.charge = g.deg + 1 * (Block.argDeg ⟨gs, [rs]⟩ + 1) := by
  simp only [oneRowPkg, Package.gens, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Block.companions, List.mem_map] at hc
  obtain ⟨g, hg, rfl⟩ := hc
  refine ⟨g, hg, ?_, rfl⟩
  simp [Block.factor, Block.h, Block.selSum]

/-- `σ~(g (1 + Σ_j r_j g_j)) = g (1 + Σ_j σ(r_j) g_j)` for level-one arguments. -/
theorem subst_oneRow {gs : List (Poly α)} {rs : List α} (hgs : ∀ g ∈ gs, g.VarsIn old)
    (hrs : Disjoint old rs.toFinset) (σ : α → Poly α) {g : Poly α} (hg : g ∈ gs) :
    subst (selSubst rs.toFinset σ) (g * (1 + ((rs.zip gs).map fun rg => Xv rg.1 * rg.2).sum)) =
      g * (1 + oneRowSum gs rs σ) := by
  rw [map_mul, map_add, map_one, map_list_sum, List.map_map, subst_selSubst_eq_self σ hrs (hgs g hg),
    oneRowSum]
  congr 3
  apply List.map_congr_left
  intro rg hrg
  have hr : rg.1 ∈ rs := (List.of_mem_zip hrg).1
  have hgg : rg.2 ∈ gs := (List.of_mem_zip hrg).2
  simp only [Function.comp, map_mul]
  rw [subst_selSubst_eq_self σ hrs (hgs _ hgg), Xv, subst_X]
  simp [selSubst, hr]

/-- **The general one-row criterion.** If `σ` is affine on the selectors and `g (1 + Σ_j σ(r_j) g_j) = 0` for
every argument `g`, then `σ` is an affine completion of the block. -/
theorem oneRow_affineCompletion {gs : List (Poly α)} {rs : List α} (hgs : ∀ g ∈ gs, g.VarsIn old)
    (hrs : Disjoint old rs.toFinset) {σ : α → Poly α} (hσv : ∀ v ∈ rs, (σ v).VarsIn old)
    (hσd : ∀ v ∈ rs, (σ v).DegLE 1) (hkill : ∀ g ∈ gs, g * (1 + oneRowSum gs rs σ) = 0) :
    AffineCompletion old (oneRowPkg gs rs) σ := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun c hc => ?_⟩
  · rw [oneRowPkg_sel, List.mem_toFinset] at hv; exact hσv v hv
  · rw [oneRowPkg_sel, List.mem_toFinset] at hv; exact hσd v hv
  · obtain ⟨g, hg, hpoly, -⟩ := mem_oneRowPkg_gens hc
    rw [hpoly, oneRowPkg_sel, subst_oneRow old hgs hrs σ hg]
    exact hkill g hg

/-- **Base version (case (ii)).** If `1 + Σ_j σ(r_j) g_j` is a base polynomial `f ∈ F` of charge `≤ 1`, then `σ`
is a base completion of the block: every companion becomes `g · f ∈ R_{deg g + 1}(F)`. -/
theorem oneRow_baseCompletion {F : List (Gen α)} {gs : List (Poly α)} {rs : List α}
    (hgs : ∀ g ∈ gs, g.VarsIn old) (hrs : Disjoint old rs.toFinset) {σ : α → Poly α}
    (hσv : ∀ v ∈ rs, (σ v).VarsIn old) (hσd : ∀ v ∈ rs, (σ v).DegLE 1) {f : Gen α} (hf : f ∈ F)
    (hfc : f.charge ≤ 1) (hsum : 1 + oneRowSum gs rs σ = f.poly) :
    BaseCompletion old F (oneRowPkg gs rs) σ := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun c hc => ?_⟩
  · rw [oneRowPkg_sel, List.mem_toFinset] at hv; exact hσv v hv
  · rw [oneRowPkg_sel, List.mem_toFinset] at hv; exact hσd v hv
  · obtain ⟨g, hg, hpoly, hcharge⟩ := mem_oneRowPkg_gens hc
    rw [hpoly, oneRowPkg_sel, subst_oneRow old hgs hrs σ hg, hsum, hcharge]
    have hrow : f.poly ∈ W f.charge F old := by
      have := row_mem_W (D := f.charge) (U := old) hf (m := 1) (by simp) (by simp [Mono.deg])
      rwa [X_one, one_mul] at this
    have := mul_mem_W (Poly.degLE_deg g) (hgs g hg) hrow
    exact W_mono_D (show f.charge + g.deg ≤ g.deg + 1 * (Block.argDeg ⟨gs, [rs]⟩ + 1) by omega) F old this

/-- **(a) Arguments that sum to `1` under `σ`.** -/
theorem sumOne_affineCompletion {gs : List (Poly α)} {rs : List α} (hgs : ∀ g ∈ gs, g.VarsIn old)
    (hrs : Disjoint old rs.toFinset) {σ : α → Poly α} (hσv : ∀ v ∈ rs, (σ v).VarsIn old)
    (hσd : ∀ v ∈ rs, (σ v).DegLE 1) (hsum : oneRowSum gs rs σ = 1) :
    AffineCompletion old (oneRowPkg gs rs) σ :=
  oneRow_affineCompletion old hgs hrs hσv hσd fun g _ => by
    rw [hsum, Poly.add_self_eq_zero, mul_zero]

/-- With all selectors set to `1`, `Σ_j σ(r_j) g_j = Σ_j g_j` (one selector per argument). -/
theorem oneRowSum_one {gs : List (Poly α)} {rs : List α} (hlen : gs.length ≤ rs.length) :
    oneRowSum gs rs (fun _ => 1) = gs.sum := by
  simp only [oneRowSum, one_mul]
  rw [show (fun rg : α × Poly α => rg.2) = Prod.snd from rfl, List.map_snd_zip hlen]

/-- **(a') Blocks whose arguments sum to `1`** (as polynomials): selectors `:= 1` is an affine completion. -/
theorem argsSumOne_affineCompletion {gs : List (Poly α)} {rs : List α} (hgs : ∀ g ∈ gs, g.VarsIn old)
    (hrs : Disjoint old rs.toFinset) (hlen : gs.length ≤ rs.length) (hsum : gs.sum = 1) :
    AffineCompletion old (oneRowPkg gs rs) (fun _ => 1) :=
  sumOne_affineCompletion old hgs hrs (fun _ _ => Poly.varsIn_one) (fun _ _ => Poly.degLE_one)
    (by rw [oneRowSum_one hlen, hsum])

/-- **(b) Arity-one blocks** (accuracy one, level-one argument): selector `:= 1` is an affine completion, since
`g (1 + g) = g + g² = 0` in the Boolean ring. -/
theorem arityOne_affineCompletion (g : Poly α) (r : α) (hg : g.VarsIn old) (hr : r ∉ old) :
    AffineCompletion old (oneRowPkg [g] [r]) (fun _ => 1) := by
  refine oneRow_affineCompletion old (by simpa using hg) (by simpa using hr)
    (fun _ _ => Poly.varsIn_one) (fun _ _ => Poly.degLE_one) ?_
  intro g' hg'
  rw [List.mem_singleton] at hg'
  subst hg'
  simp only [oneRowSum, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, one_mul]
  rw [mul_add, mul_one, Poly.mul_self, Poly.add_self_eq_zero]

/-- **(c) Blocks with a constant argument `1`**: `σ(r_0) := 1`, the other selectors `:= 0`. -/
theorem constArg_affineCompletion {gs : List (Poly α)} {r : α} {rs : List α}
    (hgs : ∀ g ∈ (1 : Poly α) :: gs, g.VarsIn old) (hrs : Disjoint old (r :: rs).toFinset) (hr : r ∉ rs) :
    AffineCompletion old (oneRowPkg ((1 : Poly α) :: gs) (r :: rs)) (fun v => if v = r then 1 else 0) := by
  refine sumOne_affineCompletion old hgs hrs (fun v _ => ?_) (fun v _ => ?_) ?_
  · split_ifs
    · exact Poly.varsIn_one
    · exact Poly.varsIn_zero
  · split_ifs
    · exact Poly.degLE_one
    · exact Poly.degLE_zero
  · simp only [oneRowSum, List.zip_cons_cons, List.map_cons, List.sum_cons, if_true, mul_one]
    rw [List.sum_eq_zero, add_zero]
    intro x hx
    obtain ⟨rg, hrg, rfl⟩ := List.mem_map.1 hx
    have hne : rg.1 ≠ r := fun h => hr (h ▸ (List.of_mem_zip hrg).1)
    simp [hne]

/-- **(d) Arguments summing to `1` modulo the base by one base polynomial of degree `≤ 1`** (THEOREM.md case (ii),
"set the selectors to 1"): if `1 + Σ_j g_j = f` for a base generator `f` of charge `≤ 1`, selectors `:= 1` is a
base completion. -/
theorem argsSumBase_baseCompletion {F : List (Gen α)} {gs : List (Poly α)} {rs : List α}
    (hgs : ∀ g ∈ gs, g.VarsIn old) (hrs : Disjoint old rs.toFinset) (hlen : gs.length ≤ rs.length)
    {f : Gen α} (hf : f ∈ F) (hfc : f.charge ≤ 1) (hsum : 1 + gs.sum = f.poly) :
    BaseCompletion old F (oneRowPkg gs rs) (fun _ => 1) :=
  oneRow_baseCompletion old hgs hrs (fun _ _ => Poly.varsIn_one) (fun _ _ => Poly.degLE_one) hf hfc
    (by rw [oneRowSum_one hlen, hsum])

/-! ## Boundary of the examples: accuracy zero -/

/-- **The accuracy hypothesis is needed (audit note N1).** A block of accuracy `h = 0` (no selector rows) with
the single argument `x_v` has NO affine completion: its "companion" is the bare argument `x_v`, which no
substitution kills. -/
theorem accuracyZero_not_affine (v : α) (σ : α → Poly α) :
    ¬ AffineCompletion old (⟨[⟨[Xv v], []⟩]⟩ : Package α) σ := by
  intro h
  have hmem : (⟨Xv v * 1, (Xv v).deg + 0 * (Block.argDeg ⟨[Xv v], []⟩ + 1)⟩ : Gen α) ∈
      (⟨[⟨[Xv v], []⟩]⟩ : Package α).gens := by
    simp [Package.gens, Block.companions, Block.factor, Block.h]
  have := h.comp _ hmem
  dsimp only at this
  have hsel : (⟨[⟨[Xv v], []⟩]⟩ : Package α).sel = ∅ := by simp [Package.sel]
  rw [hsel, mul_one, subst_selSubst_eq_self σ (U := {v}) (p := Xv v) (Finset.disjoint_empty_right _)
    (show (Xv v).VarsIn {v} from Poly.varsIn_X (by simp))] at this
  exact X_ne_zero _ this

end ENS

end

#print axioms ENS.oneRow_affineCompletion
#print axioms ENS.oneRow_baseCompletion
#print axioms ENS.sumOne_affineCompletion
#print axioms ENS.argsSumOne_affineCompletion
#print axioms ENS.arityOne_affineCompletion
#print axioms ENS.constArg_affineCompletion
#print axioms ENS.argsSumBase_baseCompletion
#print axioms ENS.accuracyZero_not_affine
