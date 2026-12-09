import TheoremA.Instances
import TheoremA.Lemma0

/-!
# False variants of Theorem A, refuted inside the main build

24 October 2026.

Each hypothesis of Theorem A is load-bearing.  For each variant below the main build proves that the variant's
conclusion FAILS on a concrete package that satisfies every other hypothesis; `False.lean` (not imported) then
plants the variant as a theorem, and Lean rejects it exactly at the violated hypothesis.

* `V1` budget `D = 5`         : `pyr_C5_ne_R5` (height-4 pyramid, `Instances.lean`);
* `V1'` floor six              : `pyr_floor_six_false`;
* `V2` accuracy `h = 0`        : `h0_counterexample`  (`1 ∈ C_0`, `R_0 = 0`);
* `V3` a selector that is an original variable (not fresh) : `old_counterexample` (`1 + x_0 ∈ C_1`, `R_1 = 0`);
* `V4` a repeated selector (not distinct)                   : `rep_counterexample` (`1 ∈ C_1`, `R_1 = 0`).
-/

open ENS

noncomputable section

namespace ENS.Variants

theorem W_nil (D : ℕ) (U : Finset ℕ) : W D ([] : List (Gen ℕ)) U = ⊥ := by
  rw [W, Submodule.span_eq_bot]
  rintro p ⟨f, hf, _⟩
  simp at hf

theorem one_ne_zero' : (1 : Poly ℕ) ≠ 0 := by rw [← X_one]; exact X_ne_zero _

theorem deg_one : (1 : Poly ℕ).deg = 0 := Nat.le_zero.1 (Poly.deg_le_of_degLE Poly.degLE_one)

/-- The original variables `{x_0}`. -/
abbrev o0 : Finset ℕ := {0}

theorem one_mem_C_of_gen {D : ℕ} {E : Package ℕ} {g : Gen ℕ} (hg : g ∈ E.gens) (hc : g.charge ≤ D)
    (hv : g.poly.VarsIn o0) : g.poly ∈ C o0 D [] E := by
  refine ⟨?_, hv⟩
  have := row_mem_W (D := D) (G := [] ++ E.gens) (U := o0 ∪ E.sel) (f := g) (by simpa using hg) (m := 1)
    (by simp) (by simpa [Mono.deg] using hc)
  rw [X_one, one_mul] at this
  exact this

/-- A single well-formed block is a leveled package. -/
theorem leveled_single {U : Finset ℕ} {B : Block ℕ} (h : B.WF U) : Leveled U [B] := ⟨h, trivial⟩

/-! ## V2: accuracy zero -/

def B_h0 : Block ℕ := ⟨[1], []⟩
def E_h0 : Package ℕ := ⟨[B_h0]⟩

theorem h0_rows : ∀ l ∈ B_h0.sel, l.length = B_h0.args.length := by simp [B_h0]
theorem h0_nodup : B_h0.sel.flatten.Nodup := by simp [B_h0]
theorem h0_fresh : ∀ v ∈ B_h0.sel.flatten, v ∉ o0 := by simp [B_h0]
theorem h0_args : ∀ g ∈ B_h0.args, g.VarsIn o0 := by
  intro g hg; simp only [B_h0, List.mem_singleton] at hg; subst hg; exact Poly.varsIn_one
theorem h0_acc_fails : ¬ 1 ≤ B_h0.h := by simp [B_h0, Block.h]

/-- **V2.** Without `h ≥ 1` the companion is the bare argument `1`: `1 ∈ C_0(∅, E)` while `R_0(∅) = 0`. -/
theorem h0_counterexample : C o0 0 [] E_h0 ≠ R o0 0 [] := by
  have hg : (⟨1 * B_h0.factor, (1 : Poly ℕ).deg + B_h0.h * (B_h0.argDeg + 1)⟩ : Gen ℕ) ∈ E_h0.gens := by
    simp [E_h0, Package.gens, Block.companions, B_h0]
  have hfac : B_h0.factor = 1 := by simp [Block.factor, Block.h, B_h0]
  have h1 := one_mem_C_of_gen (D := 0) hg (by simp [deg_one, Block.h, B_h0]) (by
    rw [hfac, mul_one]; exact Poly.varsIn_one)
  rw [hfac, mul_one] at h1
  intro h
  rw [h, R, W_nil] at h1
  exact one_ne_zero' ((Submodule.mem_bot _).1 h1)

/-! ## V3: a selector that is an original variable -/

def B_old : Block ℕ := ⟨[1], [[0]]⟩
def E_old : Package ℕ := ⟨[B_old]⟩

theorem old_acc : 1 ≤ B_old.h := by simp [B_old, Block.h]
theorem old_rows : ∀ l ∈ B_old.sel, l.length = B_old.args.length := by simp [B_old]
theorem old_nodup : B_old.sel.flatten.Nodup := by simp [B_old]
theorem old_args : ∀ g ∈ B_old.args, g.VarsIn o0 := by
  intro g hg; simp only [B_old, List.mem_singleton] at hg; subst hg; exact Poly.varsIn_one
theorem old_fresh_fails : ¬ ∀ v ∈ B_old.sel.flatten, v ∉ o0 := by simp [B_old]

theorem one_add_Xv_ne_zero : (1 + Xv 0 : Poly ℕ) ≠ 0 := by
  intro h
  rw [← X_one, Xv] at h
  have hne : (⟨{0}⟩ : Mono ℕ) ≠ 1 := by
    intro h'; have := congrArg Mono.s h'; simp at this
  have := congrArg (fun p : Poly ℕ => p.coeff 1) h
  simp only [MonoidAlgebra.coeff_add, coeff_X, MonoidAlgebra.coeff_zero] at this
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply, if_neg hne, add_zero,
    Finsupp.coe_zero, Pi.zero_apply] at this
  exact one_ne_zero this

/-- **V3.** If a selector is an original variable, `1 + x_0 ∈ C_1(∅, E)` while `R_1(∅) = 0`. -/
theorem old_counterexample : C o0 1 [] E_old ≠ R o0 1 [] := by
  have hg : (⟨1 * B_old.factor, (1 : Poly ℕ).deg + B_old.h * (B_old.argDeg + 1)⟩ : Gen ℕ) ∈ E_old.gens := by
    simp [E_old, Package.gens, Block.companions, B_old]
  have hfac : B_old.factor = 1 + Xv 0 := by
    simp [Block.factor, Block.h, Block.selSum, B_old]
  have hargDeg : B_old.argDeg = 0 := by simp [Block.argDeg, B_old, deg_one]
  have h1 := one_mem_C_of_gen (D := 1) hg (by
    show (1 : Poly ℕ).deg + B_old.h * (B_old.argDeg + 1) ≤ 1
    rw [hargDeg, deg_one]; simp [Block.h, B_old]) (by
    rw [hfac, one_mul]
    exact Poly.varsIn_one.add (Poly.varsIn_X (by simp)))
  rw [hfac, one_mul] at h1
  intro h
  rw [h, R, W_nil] at h1
  exact one_add_Xv_ne_zero ((Submodule.mem_bot _).1 h1)

/-! ## V4: a repeated selector -/

def B_rep : Block ℕ := ⟨[1, 1], [[5, 5]]⟩
def E_rep : Package ℕ := ⟨[B_rep]⟩

theorem rep_acc : 1 ≤ B_rep.h := by simp [B_rep, Block.h]
theorem rep_rows : ∀ l ∈ B_rep.sel, l.length = B_rep.args.length := by simp [B_rep]
theorem rep_fresh : ∀ v ∈ B_rep.sel.flatten, v ∉ o0 := by simp [B_rep]
theorem rep_args : ∀ g ∈ B_rep.args, g.VarsIn o0 := by
  intro g hg
  simp only [B_rep, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, or_self] at hg
  subst hg; exact Poly.varsIn_one
theorem rep_nodup_fails : ¬ B_rep.sel.flatten.Nodup := by simp [B_rep]

/-- **V4.** If a selector is repeated, the factor `1 + r + r` is `1`: `1 ∈ C_1(∅, E)` while `R_1(∅) = 0`. -/
theorem rep_counterexample : C o0 1 [] E_rep ≠ R o0 1 [] := by
  have hg : (⟨1 * B_rep.factor, (1 : Poly ℕ).deg + B_rep.h * (B_rep.argDeg + 1)⟩ : Gen ℕ) ∈ E_rep.gens := by
    simp [E_rep, Package.gens, Block.companions, B_rep]
  have hfac : B_rep.factor = 1 := by
    simp [Block.factor, Block.h, Block.selSum, B_rep, add_self]
  have hargDeg : B_rep.argDeg = 0 := by simp [Block.argDeg, B_rep, deg_one]
  have h1 := one_mem_C_of_gen (D := 1) hg (by
    show (1 : Poly ℕ).deg + B_rep.h * (B_rep.argDeg + 1) ≤ 1
    rw [hargDeg, deg_one]; simp [Block.h, B_rep]) (by
    rw [hfac, mul_one]; exact Poly.varsIn_one)
  rw [hfac, mul_one] at h1
  intro h
  rw [h, R, W_nil] at h1
  exact one_ne_zero' ((Submodule.mem_bot _).1 h1)

/-! ## A tiny polynomial-ring instance (the hypotheses of `rawTheoremA_cert` are satisfiable) -/

/-- `F = {x_0, x_0 + 1}` and one accuracy-one block with argument `x_0` and fresh selector `5`. -/
def rawF : List (RPoly ℕ) := [MvPolynomial.X 0, MvPolynomial.X 0 + 1]
def rawB : RBlock ℕ := ⟨[MvPolynomial.X 0], [[5]]⟩

theorem rawF_vars : ∀ f ∈ rawF, f.vars ⊆ o0 := by
  intro f hf
  simp only [rawF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · rw [MvPolynomial.vars_X]
  · refine (MvPolynomial.vars_add_subset _ _).trans ?_
    rw [MvPolynomial.vars_X, MvPolynomial.vars_one]
    simp

theorem rawB_leveled : RLeveled o0 [rawB] := by
  refine ⟨⟨by simp [rawB, RBlock.h], by simp [rawB], by simp [rawB], by simp [rawB], ?_⟩, trivial⟩
  intro g hg
  simp only [rawB, List.mem_singleton] at hg
  subst hg
  rw [MvPolynomial.vars_X]

/-- `F` has an NS refutation of degree `1`: `1 · (x_0 + 1) + 1 · x_0 = 1` (characteristic two). -/
theorem rawF_cert1 : NSCert o0 rawF 1 := by
  refine ⟨[(1, MvPolynomial.X 0 + 1), (1, MvPolynomial.X 0)], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨Or.inl (by simp [rawF]), by rw [MvPolynomial.vars_one]; exact Finset.empty_subset _, ?_⟩
      rw [one_mul]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
      · rw [MvPolynomial.totalDegree_one]; omega
    · exact ⟨Or.inl (by simp [rawF]), by rw [MvPolynomial.vars_one]; exact Finset.empty_subset _,
        by rw [one_mul, MvPolynomial.totalDegree_X]⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
    have h2 : (2 : RPoly ℕ) = 0 := by
      have : (2 : RPoly ℕ) = (2 : ZMod 2) • (1 : RPoly ℕ) := by rw [two_smul]; norm_num
      rw [this, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    linear_combination (MvPolynomial.X 0 : RPoly ℕ) * h2

/-- The polynomial-ring chain applies: from any ENS refutation of degree `≤ 4` with `rawB` we recover an NS
refutation of the same degree (here one also exists directly, `rawF_cert1`). -/
theorem rawB_transfer {D : ℕ} (hD : D ≤ 4) (h : ENSCert o0 rawF [rawB] D) : NSCert o0 rawF D :=
  rawTheoremA_cert o0 rawF_vars rawB_leveled hD h

/-- The empty package turns `rawF_cert1` into an ENS refutation of degree `1` (non-vacuity of `ENSCert`). -/
theorem rawF_ens1 : ENSCert o0 rawF [] 1 := by
  simpa [ENSCert, rawSel, rawGens] using rawF_cert1

end ENS.Variants

end
