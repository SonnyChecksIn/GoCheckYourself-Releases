import Lean
import OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard
import OAI.LinearAlgebra.MatrixExponent.Diagram.Permute
import OAI.LinearAlgebra.MatrixExponent.Distinctness
import OAI.LinearAlgebra.MatrixExponent.CompareExchange

/-!
# Formal Bridge: Fan-In-2 Boolean Circuits (Basis B₂) to `Net (ZMod 2)`

Defines general fan-in-2 Boolean circuits over the full binary basis `B₂`
(`Bool → Bool → Bool`, unbounded fan-out), translates any `(n, s)`-gate circuit
into a trivalent `ZMod 2`-tensor network (`Net (ZMod 2)`) of at most
`n + 3 * s + 2` vertices, and derives the Element Distinctness lower bound
directly from `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full`.
-/

namespace GcyCircuitBridge

open OAI.LinearAlgebra.MatrixExponent
open Filter

/-! ## 1. General Fan-In-2 Boolean Circuit Model (Full Basis B₂, Unbounded Fan-Out) -/

/-- A 2-input Boolean gate over the full binary basis `B₂ = (Bool → Bool → Bool)`. -/
structure BoolGate (w : ℕ) where
  op : Bool → Bool → Bool
  left : Fin w
  right : Fin w

/-- Straight-line DAG of `s` fan-in-2 gates over `n` input wires (unbounded fan-out). -/
inductive BoolProg (n : ℕ) : ℕ → Type where
  | nil : BoolProg n 0
  | step {s : ℕ} : BoolProg n s → BoolGate (n + s) → BoolProg n (s + 1)

/-- Evaluate every wire `Fin (n + s)` on input `x : Fin n → Bool`. -/
def BoolProg.evalWire {n : ℕ} : {s : ℕ} → BoolProg n s → (Fin n → Bool) → Fin (n + s) → Bool
  | 0, .nil, x, i => x i
  | _ + 1, .step p g, x, i =>
    Fin.lastCases (g.op (p.evalWire x g.left) (p.evalWire x g.right)) (p.evalWire x) i

/-- A general fan-in-2 Boolean circuit on `n` input bits with `size` gates and designated output. -/
structure BoolCircuit (n : ℕ) where
  size : ℕ
  prog : BoolProg n size
  output : Fin (n + size)

def BoolCircuit.eval {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  c.prog.evalWire x c.output

/-! ## 2. Canonical Bit-Vector Correspondence with `Val (word n)` and `Val (lists w 1)` -/

def wordOfFun : (n : ℕ) → (Fin n → Bool) → Val (word n)
  | 0, _ => ()
  | n + 1, f => (f (Fin.last n), wordOfFun n (fun i => f i.castSucc))

def funOfWord : (n : ℕ) → Val (word n) → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.lastCases x.1 (funOfWord n x.2)

@[simp] theorem funOfWord_wordOfFun (n : ℕ) (f : Fin n → Bool) :
    funOfWord n (wordOfFun n f) = f := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [funOfWord, wordOfFun]
    · simp only [funOfWord, wordOfFun, Fin.lastCases_castSucc]
      exact congrFun (ih (fun k => f k.castSucc)) j

@[simp] theorem wordOfFun_funOfWord (n : ℕ) (x : Val (word n)) :
    wordOfFun n (funOfWord n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | mk a b =>
      apply Prod.ext
      · simp [wordOfFun, funOfWord]
      · simp only [wordOfFun, funOfWord, Fin.lastCases_castSucc]
        exact ih b

/-- Canonical bijection `slots (word n) ≃ Fin n` matching `funOfWord`. -/
def slotsWordEquiv : (n : ℕ) → slots (word n) ≃ Fin n
  | 0 => Equiv.equivOfIsEmpty Empty (Fin 0)
  | n + 1 =>
    { toFun := fun s => match s with
        | .inl () => Fin.last n
        | .inr s' => ((slotsWordEquiv n) s').castSucc
      invFun := fun i => Fin.lastCases (.inl ()) (fun j => .inr ((slotsWordEquiv n).symm j)) i
      left_inv := by
        intro s
        rcases s with ⟨⟩ | s'
        · simp
        · simp
      right_inv := by
        intro i
        refine Fin.lastCases (by simp) (fun j => by simp) i }

noncomputable def listSlotsEquiv (w : ℕ) : slots (lists w 1) ≃ Fin (listBits w) :=
  Fintype.equivOfCardEq (by rw [card_slots, wd_lists, one_mul, Fintype.card_fin])

/-- Canonical flat bit-vector input encoding for `lists w 1`. -/
noncomputable def listsInputEquiv (w : ℕ) : (Fin (listBits w) → Bool) ≃ Val (lists w 1) where
  toFun f := (bits (lists w 1)).symm (f ∘ listSlotsEquiv w)
  invFun x := bits (lists w 1) x ∘ (listSlotsEquiv w).symm
  left_inv f := by
    funext i
    simp
  right_inv x := by
    apply (bits (lists w 1)).injective
    funext s
    simp

/-- `ComputesDistinctness w c` asserts that `c` returns `true` on input `f`
iff the `2^w` words of `2w` bits decoded from `f` are pairwise distinct. -/
def ComputesDistinctness (w : ℕ) (c : BoolCircuit (listBits w)) : Prop :=
  ∀ x : Val (lists w 1),
    c.eval ((listsInputEquiv w).symm x) = decide (flatten w x.1).Nodup

/-! ## 3. Generic `DNet` Trace & Fan-Out Gadgets -/

private def repeatWord : (d : ℕ) → Bool → Val (word d)
  | 0, _ => ()
  | d + 1, b => (b, repeatWord d b)

private theorem dnet_congr {F : Type} [Field F] {a b : Wire} {f g : Val a → Val b} {m : ℕ}
    (h : DNet F a b f m) (heq : ∀ x, f x = g x) : DNet F a b g m := by
  rw [← funext heq]
  exact h

private theorem dnet_trace {F : Type} [Field F] {a b c : Wire}
    {f : Val (.pair a c) → Val (.pair b c)} {g : Val a → Val b} {h : Val a → Val c} {m : ℕ}
    (hn : DNet F (.pair a c) (.pair b c) f m)
    (heq : ∀ x y z, f (x, z) = (y, z) ↔ (g x = y ∧ z = h x)) :
    DNet F a b g m := by
  classical
  obtain ⟨v, hv, hnet⟩ := hn
  refine ⟨v, hv, ?_⟩
  convert hnet.trace using 1
  funext x y
  simp_rw [heq x y]
  by_cases hgy : g x = y
  · simp [hgy]
  · simp [hgy]

private theorem fanout_ge_two (F : Type) [Field F] (k : ℕ) :
    DNet F .bit (word (k + 2)) (repeatWord (k + 2)) (k + 1) := by
  induction k with
  | zero =>
    exact (DNet.dup F .bit).post ((Rewire.id .bit).par (Rewire.unit' .bit))
  | succ k ih =>
    have hp := ih.par (DNet.dup F .bit)
    have hr1 : Rewire (.pair (word (k + 2)) (.pair .bit .bit))
        (.pair (word (k + 3)) .bit)
        (fun p => ((p.2.1, (p.2.2, p.1.2)), p.1.1)) := by
      have s1 := (Rewire.swap .bit (word (k + 1))).par (Rewire.id (.pair .bit .bit))
      have s2 := Rewire.assoc (word (k + 1)) .bit (.pair .bit .bit)
      have s3 := (Rewire.id (word (k + 1))).par (Rewire.swap .bit (.pair .bit .bit))
      have s4 := Rewire.assoc' (word (k + 1)) (.pair .bit .bit) .bit
      have s5 := (Rewire.swap (word (k + 1)) (.pair .bit .bit)).par (Rewire.id .bit)
      have s6 := (Rewire.assoc .bit .bit (word (k + 1))).par (Rewire.id .bit)
      exact s1.comp (s2.comp (s3.comp (s4.comp (s5.comp s6))))
    refine dnet_trace (hp.post hr1) (h := fun x => x) ?_
    intro x y z
    rcases y with ⟨y1, y2, y3⟩
    simp only [repeatWord, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl, h3⟩, rfl⟩
      exact ⟨⟨rfl, rfl, h3⟩, rfl⟩
    · rintro ⟨⟨rfl, rfl, h3⟩, rfl⟩
      exact ⟨⟨rfl, rfl, h3⟩, rfl⟩

private theorem fanout_dnet (F : Type) [Field F] (d : ℕ) :
    DNet F .bit (word d) (repeatWord d) (d + 1) := by
  cases d with
  | zero => exact (DNet.discard F .bit).mono (by simp [wd])
  | succ d =>
    cases d with
    | zero => exact ((DNet.id F .bit).post (Rewire.unit' .bit)).mono (by simp [wd])
    | succ k => exact (fanout_ge_two F k).mono (by omega)

private theorem gate_fanout_dnet (F : Type) [Field F] (op : Bool → Bool → Bool) (d : ℕ) :
    DNet F (.pair .bit .bit) (word d) (fun p => repeatWord d (op p.1 p.2)) (d + 1) := by
  cases d with
  | zero =>
    exact (DNet.table F (.pair .bit .bit) .unit (fun _ => ()) (by decide)).mono (by omega)
  | succ d =>
    cases d with
    | zero =>
      exact ((DNet.table F (.pair .bit .bit) .bit (fun p => op p.1 p.2) (by decide)).post
        (Rewire.unit' .bit)).mono (by omega)
    | succ k =>
      have hg := DNet.table F (.pair .bit .bit) .bit (fun p => op p.1 p.2) (by decide)
      exact (hg.comp (fanout_ge_two F k)).mono (by omega)

/-! ## 4. Demand-Profile Wire Bundles and `pluck_rewire` -/

private def demandWire : (k : ℕ) → (Fin k → ℕ) → Wire
  | 0, _ => .unit
  | k + 1, dem => .pair (demandWire k (fun i => dem i.castSucc)) (word (dem (Fin.last k)))

private def expectedDemand : (k : ℕ) → (dem : Fin k → ℕ) → (Fin k → Bool) → Val (demandWire k dem)
  | 0, _, _ => ()
  | k + 1, dem, v =>
    (expectedDemand k (fun i => dem i.castSucc) (fun i => v i.castSucc),
     repeatWord (dem (Fin.last k)) (v (Fin.last k)))

private def addOne {k : ℕ} (idx : Fin k) (dem : Fin k → ℕ) (i : Fin k) : ℕ :=
  dem i + if i = idx then 1 else 0

private theorem demand_cast_congr {k : ℕ} {d₁ d₂ : Fin k → ℕ} (h : d₁ = d₂) :
    ∃ f : Val (demandWire k d₁) → Val (demandWire k d₂),
      Rewire (demandWire k d₁) (demandWire k d₂) f ∧
      ∀ (v : Fin k → Bool), f (expectedDemand k d₁ v) = expectedDemand k d₂ v := by
  rcases h with rfl
  exact ⟨fun x => x, .id _, fun _ => rfl⟩

private theorem word_succ_congr {m n : ℕ} (h : m = n + 1) :
    ∃ f : Val (word m) → Val (.pair .bit (word n)),
      Rewire (word m) (.pair .bit (word n)) f ∧
      ∀ b, f (repeatWord m b) = (b, repeatWord n b) := by
  subst h
  exact ⟨fun x => x, .id _, fun _ => rfl⟩

private theorem word_eq_congr {m n : ℕ} (h : m = n) :
    ∃ f : Val (word m) → Val (word n),
      Rewire (word m) (word n) f ∧
      ∀ b, f (repeatWord m b) = repeatWord n b := by
  subst h
  exact ⟨fun x => x, .id _, fun _ => rfl⟩

private theorem demand_add_last {k : ℕ} (dem : Fin (k + 1) → ℕ) :
    (fun i : Fin k => addOne (Fin.last k) dem i.castSucc) = (fun i => dem i.castSucc) := by
  funext i
  simp [addOne, Fin.castSucc_ne_last]

private theorem demand_add_cast {k : ℕ} (j : Fin k) (dem : Fin (k + 1) → ℕ) :
    (fun i : Fin k => addOne j.castSucc dem i.castSucc) =
      addOne j (fun i => dem i.castSucc) := by
  funext i
  simp [addOne]

private theorem pluck_rewire (k : ℕ) (dem : Fin k → ℕ) (idx : Fin k) :
    ∃ f : Val (demandWire k (addOne idx dem)) → Val (.pair (demandWire k dem) .bit),
      Rewire (demandWire k (addOne idx dem)) (.pair (demandWire k dem) .bit) f ∧
      ∀ (v : Fin k → Bool), f (expectedDemand k (addOne idx dem) v) = (expectedDemand k dem v, v idx) := by
  induction k with
  | zero => exact idx.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) idx
    · obtain ⟨fc, hfc, hfeq⟩ := demand_cast_congr (demand_add_last dem)
      obtain ⟨fw, hfw, hweq⟩ := word_succ_congr
        (show addOne (Fin.last k) dem (Fin.last k) = dem (Fin.last k) + 1 by simp [addOne])
      refine ⟨_, (hfc.par (hfw.comp (Rewire.swap .bit (word (dem (Fin.last k)))))).comp
        (Rewire.assoc' _ _ .bit), ?_⟩
      intro v
      simp only [expectedDemand]
      rw [hfeq, hweq]
      rfl
    · obtain ⟨f₀, hf₀, heq₀⟩ := ih (fun i => dem i.castSucc) j
      obtain ⟨fc, hfc, hce⟩ := demand_cast_congr (demand_add_cast j dem)
      obtain ⟨fw, hfw, hweq⟩ := word_eq_congr
        (show addOne j.castSucc dem (Fin.last k) = dem (Fin.last k) by simp [addOne, (Fin.castSucc_ne_last j).symm])
      refine ⟨_, ((hfc.comp hf₀).par hfw).comp
        ((Rewire.assoc _ .bit _).comp
          (((Rewire.id _).par (Rewire.swap .bit _)).comp (Rewire.assoc' _ _ .bit))), ?_⟩
      intro v
      simp only [expectedDemand]
      rw [hce, heq₀, hweq]
      rfl

/-! ## 5. Linear-Size Translation of Any `(n, s)` Boolean Circuit to `Net (ZMod 2)` -/

private theorem dnet_pair_words (F : Type) [Field F] (n : ℕ) (dem : Fin n → ℕ) :
    DNet F (word n) (demandWire n dem)
      (fun x => expectedDemand n dem (funOfWord n x))
      (n + ∑ i : Fin n, dem i) := by
  induction n with
  | zero =>
    simpa [word, demandWire, expectedDemand, wd] using (DNet.id F .unit)
  | succ n ih =>
    have hprev := ih (fun i => dem i.castSucc)
    have hbit := fanout_dnet F (dem (Fin.last n))
    have hpar := (hprev.par hbit).pre (Rewire.swap .bit (word n))
    have hm : (n + ∑ i : Fin n, dem i.castSucc) + (dem (Fin.last n) + 1) ≤
        n + 1 + ∑ i : Fin (n + 1), dem i := by
      rw [Fin.sum_univ_castSucc]
      omega
    exact dnet_congr (hpar.mono hm) fun x => by
      simp [expectedDemand, funOfWord]
      rfl

private theorem boolProg_dnet (F : Type) [Field F] (n : ℕ) :
    ∀ {s : ℕ} (p : BoolProg n s) (dem : Fin (n + s) → ℕ),
      DNet F (word n) (demandWire (n + s) dem)
        (fun x => expectedDemand (n + s) dem (p.evalWire (funOfWord n x)))
        (n + 3 * s + ∑ i : Fin (n + s), dem i)
  | 0, .nil, dem => by
    simpa [BoolProg.evalWire] using dnet_pair_words F n dem
  | s + 1, .step p g, dem => by
    let dem_prev : Fin (n + s) → ℕ := fun i => dem i.castSucc
    let dem₁ := addOne g.left dem_prev
    let dem' := addOne g.right dem₁
    have hih := boolProg_dnet F n p dem'
    have hgate := gate_fanout_dnet F g.op (dem (Fin.last (n + s)))
    have hpar := hih.par hgate
    obtain ⟨fR, hfR, heqR⟩ := pluck_rewire (n + s) dem₁ g.right
    obtain ⟨fL, hfL, heqL⟩ := pluck_rewire (n + s) dem_prev g.left
    have hrout : Rewire
        (.pair (demandWire (n + s) dem') (word (dem (Fin.last (n + s)))))
        (.pair (demandWire (n + s + 1) dem) (.pair .bit .bit))
        (fun q => (((fL (fR q.1).1).1, q.2), ((fL (fR q.1).1).2, (fR q.1).2))) :=
      (hfR.par (Rewire.id _)).comp <|
        ((hfL.par (Rewire.id .bit)).par (Rewire.id _)).comp <|
          ((Rewire.assoc (demandWire (n + s) dem_prev) .bit .bit).par (Rewire.id _)).comp <|
            (Rewire.assoc (demandWire (n + s) dem_prev) (.pair .bit .bit) (word (dem (Fin.last (n + s))))).comp <|
              ((Rewire.id _).par (Rewire.swap (.pair .bit .bit) (word (dem (Fin.last (n + s)))))).comp
                (Rewire.assoc' (demandWire (n + s) dem_prev) (word (dem (Fin.last (n + s)))) (.pair .bit .bit))
    have hsum : (∑ i : Fin (n + s), dem' i) = (∑ i : Fin (n + s), dem_prev i) + 2 := by
      have h1 : ∀ i, dem' i = dem₁ i + if i = g.right then 1 else 0 := fun _ => rfl
      have h2 : ∀ i, dem₁ i = dem_prev i + if i = g.left then 1 else 0 := fun _ => rfl
      simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hcost : (n + 3 * s + ∑ i : Fin (n + s), dem' i) + (dem (Fin.last (n + s)) + 1) ≤
        n + 3 * (s + 1) + ∑ i : Fin (n + s + 1), dem i := by
      rw [hsum, Fin.sum_univ_castSucc]
      dsimp [dem_prev]
      omega
    have hpost := (hpar.post hrout).mono hcost
    refine dnet_trace hpost (h := fun x => (p.evalWire (funOfWord n x) g.left, p.evalWire (funOfWord n x) g.right)) ?_
    intro x y z
    rcases y with ⟨y1, y2⟩
    rcases z with ⟨z1, z2⟩
    have hr := heqR (p.evalWire (funOfWord n x))
    have hl := heqL (p.evalWire (funOfWord n x))
    change ((((fL (fR (expectedDemand (n + s) dem' (p.evalWire (funOfWord n x)))).1).1,
        repeatWord (dem (Fin.last (n + s))) (g.op z1 z2)),
        ((fL (fR (expectedDemand (n + s) dem' (p.evalWire (funOfWord n x)))).1).2,
         (fR (expectedDemand (n + s) dem' (p.evalWire (funOfWord n x)))).2)) = ((y1, y2), (z1, z2))) ↔ _
    rw [hr, hl]
    simp only [Prod.mk.injEq]
    have h1 : (fun i => (p.step g).evalWire (funOfWord n x) i.castSucc) =
        p.evalWire (funOfWord n x) := funext fun i => by
      exact Fin.lastCases_castSucc i
    have h2 : (p.step g).evalWire (funOfWord n x) (Fin.last (n + s)) =
        g.op (p.evalWire (funOfWord n x) g.left) (p.evalWire (funOfWord n x) g.right) := by
      exact Fin.lastCases_last
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hz1, hz2⟩
      have hzl : z1 = p.evalWire (funOfWord n x) g.left := hz1.symm
      have hzr : z2 = p.evalWire (funOfWord n x) g.right := hz2.symm
      refine ⟨?_, ⟨hzl, hzr⟩⟩
      subst hzl; subst hzr
      change expectedDemand (n + s + 1) dem ((p.step g).evalWire (funOfWord n x)) = (y1, y2)
      rw [expectedDemand, h1, h2]
      exact Prod.ext (by simpa [dem_prev] using hy1) hy2
    · rintro ⟨hy, hz1, hz2⟩
      subst hz1; subst hz2
      change expectedDemand (n + s + 1) dem ((p.step g).evalWire (funOfWord n x)) = (y1, y2) at hy
      rw [expectedDemand, h1, h2] at hy
      exact ⟨⟨by simpa [dem_prev] using (congrArg Prod.fst hy), congrArg Prod.snd hy⟩, rfl, rfl⟩

/-- Any `(n, s)`-gate fan-in-2 Boolean circuit compiles to a `Net F (word n) .unit`
with `v ≤ n + 3 * s + 2` vertices computing `if c.eval (funOfWord n x) then 1 else 0`. -/
theorem boolCircuit_net (F : Type) [Field F] {n : ℕ} (c : BoolCircuit n) :
    ∃ v ≤ n + 3 * c.size + 2,
      Net F (word n) .unit (fun x _ => if c.eval (funOfWord n x) = true then 1 else 0) v := by
  classical
  let dem : Fin (n + c.size) → ℕ := fun i => if i = c.output then 1 else 0
  have hprog := boolProg_dnet F n c.prog dem
  obtain ⟨f_out, hf_out, heq_out⟩ := pluck_rewire (n + c.size) (fun _ => 0) c.output
  have hdem_eq : dem = addOne c.output (fun _ => 0) := by
    funext i; simp [dem, addOne]
  obtain ⟨fc, hfc, hce⟩ := demand_cast_congr hdem_eq
  let d_zero : Wire := demandWire (n + c.size) (fun _ => 0)
  have hzero_rewire : Rewire d_zero .unit (fun _ => ()) := by
    have : ∀ k : ℕ, Rewire (demandWire k (fun _ => 0)) .unit (fun _ => ()) := by
      intro k
      induction k with
      | zero => exact .id .unit
      | succ k ih =>
        exact (ih.par (.id .unit)).comp (.unit .unit)
    exact this (n + c.size)
  have hbit := hprog.post (hfc.comp (hf_out.comp ((hzero_rewire.par (.id .bit)).comp
    ((Rewire.swap .unit .bit).comp (Rewire.unit .bit)))))
  have hsum : (∑ i : Fin (n + c.size), dem i) = 1 := by
    simp [dem, Finset.sum_ite_eq']
  have heval_bit : DNet F (word n) .bit (fun x => c.eval (funOfWord n x)) (n + 3 * c.size + 1) := by
    rw [hsum] at hbit
    exact dnet_congr hbit fun x => by
      change ((), (f_out (fc (expectedDemand (n + c.size) dem (c.prog.evalWire (funOfWord n x))))).2).2 = _
      rw [hce, heq_out]
      rfl
  obtain ⟨v, hv, hnet⟩ := heval_bit
  have hpin : Net F .bit .unit (fun b _ => if b = true then 1 else 0) 1 :=
    Net.table .bit .unit (fun b _ => if b = true then 1 else 0) (by decide)
  refine ⟨v + 1, by omega, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using hnet.comp hpin

/-! ## 6. Element Distinctness Bridge and Main Lower Bound Theorem -/

private theorem lists_to_word_rewire (w : ℕ) :
    ∃ f : Val (lists w 1) → Val (word (listBits w)),
      Rewire (lists w 1) (word (listBits w)) f ∧
      ∀ x : Val (lists w 1), funOfWord (listBits w) (f x) = (listsInputEquiv w).symm x := by
  let e_list := listSlotsEquiv w
  let e_word := slotsWordEquiv (listBits w)
  let e : slots (word (listBits w)) ≃ slots (lists w 1) := e_word.trans e_list.symm
  refine ⟨reindex e, rewire_reindex e, ?_⟩
  intro x
  funext i
  have hbit : ∀ (m : ℕ) (y : Val (word m)) (j : Fin m),
      funOfWord m y j = bits (word m) y ((slotsWordEquiv m).symm j) := by
    intro m y j
    induction m with
    | zero => exact j.elim0
    | succ m ih =>
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [funOfWord, slotsWordEquiv, bits, Equiv.sumPiEquivProdPi]
      · simpa [funOfWord, slotsWordEquiv, bits, Equiv.sumPiEquivProdPi] using ih y.2 k
  rw [hbit, bits_reindex]
  simp [e, listsInputEquiv, e_list, e_word]

/-- Every fan-in-2 Boolean circuit deciding `ComputesDistinctness w c` yields a
`Realizes (ZMod 2) w 1` trivalent tensor network of size `m ≤ 2 * listBits w + 3 * c.size + 2`. -/
theorem realizes_of_boolCircuit (w : ℕ) (c : BoolCircuit (listBits w))
    (hc : ComputesDistinctness w c) :
    ∃ m : ℕ, Realizes (ZMod 2) w 1 m ∧ m ≤ 2 * listBits w + 3 * c.size + 2 := by
  obtain ⟨v, hv, hnet⟩ := boolCircuit_net (ZMod 2) c
  obtain ⟨f, hf, hfeq⟩ := lists_to_word_rewire w
  refine ⟨v + 1 * listBits w, ⟨v, ?_, rfl⟩, by omega⟩
  convert hnet.pre hf using 1
  funext x _
  rw [hfeq x, hc x]
  simp [distinctPower]

/-- **Main Bridge Theorem (`PROVED`, `ZMod 2`):**
Any family of fan-in-2 Boolean circuits over the full binary basis `B₂` (unbounded fan-out)
computing Element Distinctness on `2^w` words of `2w` bits (`n_w = 2 * w * 2^w` input bits)
requires circuit size `s > (n_w * w^η - 3 * n_w) / 4 = Ω(n_w * (log n_w)^η)` for some `η > 0`
and all sufficiently large `w`. -/
theorem boolean_element_distinctness_lower_bound :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop,
      ∀ c : BoolCircuit (listBits w), ComputesDistinctness w c →
        ((listBits w : ℝ) * (w : ℝ) ^ η - 3 * (listBits w : ℝ)) / 4 < (c.size : ℝ) := by
  obtain ⟨η, hη, hmany⟩ := BatchDescent.manyList_full (ZMod 2)
  refine ⟨η, hη, ?_⟩
  filter_upwards [hmany, eventually_ge_atTop 1] with w hlow hw c hc
  obtain ⟨m, hreal, hm⟩ := realizes_of_boolCircuit w c hc
  have hone : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) := by
    simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity)
  have hlt := hlow 1 m le_rfl hone hreal
  have hnw : 2 ≤ listBits w := by
    unfold listBits
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    nlinarith
  have hm' : (m : ℝ) ≤ 4 * (c.size : ℝ) + 3 * (listBits w : ℝ) := by
    exact_mod_cast (show m ≤ 4 * c.size + 3 * listBits w by omega)
  have hlt' : (listBits w : ℝ) * (w : ℝ) ^ η < 4 * (c.size : ℝ) + 3 * (listBits w : ℝ) := by
    simpa only [Nat.cast_one, one_mul] using hlt.trans_le hm'
  linarith

#print axioms boolean_element_distinctness_lower_bound

end GcyCircuitBridge
