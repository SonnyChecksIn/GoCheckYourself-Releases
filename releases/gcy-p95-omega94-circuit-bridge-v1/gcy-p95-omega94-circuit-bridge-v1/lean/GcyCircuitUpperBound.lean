import GcyCircuitBridge

/-!
# Explicit Non-Vacuity Upper-Bound Witness for `GcyCircuitBridge`

Constructs an explicit polynomial-size fan-in-2 Boolean circuit over the full
binary basis `B₂` deciding Element Distinctness on `2^w` words of `2w` bits
(`listBits w = 2 * w * 2^w` input bits) for every `w ≥ 1`, proving that
`GcyCircuitBridge.ComputesDistinctness w c` is inhabited (and therefore
`GcyCircuitBridge.boolean_element_distinctness_lower_bound` is strictly non-vacuous).

We also prove `empty_boolCircuit_zero : IsEmpty (BoolCircuit (listBits 0))`,
documenting the exact `w = 0` boundary (`listBits 0 = 0`, where `Fin 0` is empty).
-/

namespace GcyCircuitUpperBound

open OAI.LinearAlgebra.MatrixExponent
open GcyCircuitBridge
open Filter

/-! ## 1. Boundary Check at `w = 0` -/

/-- `BoolCircuit (listBits 0)` is uninhabited because `listBits 0 = 0` and
`BoolGate 0` / `BoolCircuit 0` require wire indices in `Fin 0`. -/
theorem empty_boolCircuit_zero : IsEmpty (BoolCircuit (listBits 0)) := by
  refine ⟨fun c => ?_⟩
  rcases c with ⟨s, p, out⟩
  have hz : listBits 0 = 0 := rfl
  rw [hz] at p out
  induction s with
  | zero => exact out.elim0
  | succ s ih =>
    cases p with
    | step p g => exact ih p (g.left.cast (by omega))

theorem not_exists_boolCircuit_zero :
    ¬ ∃ c : BoolCircuit (listBits 0), ComputesDistinctness 0 c := by
  rintro ⟨c, _⟩
  exact empty_boolCircuit_zero.false c

/-! ## 2. Pure Incremental `BoolProg` Builder -/

private structure ProgState (n : ℕ) where
  size : ℕ
  prog : BoolProg n size

private def evalAt {n s : ℕ} (p : BoolProg n s) (x : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n + s then p.evalWire x ⟨i, h⟩ else false

private theorem evalAt_lt {n s : ℕ} (p : BoolProg n s) (x : Fin n → Bool) {i : ℕ}
    (hi : i < n + s) : evalAt p x i = p.evalWire x ⟨i, hi⟩ := by
  simp [evalAt, hi]

private def pushGate {n : ℕ} (st : ProgState n) (op : Bool → Bool → Bool)
    (l r : ℕ) (hl : l < n + st.size) (hr : r < n + st.size) : ProgState n :=
  ⟨st.size + 1, st.prog.step ⟨op, ⟨l, hl⟩, ⟨r, hr⟩⟩⟩

private theorem evalAt_pushGate_old {n : ℕ} (st : ProgState n) (op : Bool → Bool → Bool)
    (l r : ℕ) (hl : l < n + st.size) (hr : r < n + st.size)
    (x : Fin n → Bool) {i : ℕ} (hi : i < n + st.size) :
    evalAt (pushGate st op l r hl hr).prog x i = evalAt st.prog x i := by
  dsimp only [pushGate]
  rw [evalAt_lt _ _ (show i < n + (st.size + 1) by omega), evalAt_lt _ _ hi]
  simp only [BoolProg.evalWire]
  exact Fin.lastCases_castSucc (⟨i, hi⟩ : Fin (n + st.size))

private theorem evalAt_pushGate_new {n : ℕ} (st : ProgState n) (op : Bool → Bool → Bool)
    (l r : ℕ) (hl : l < n + st.size) (hr : r < n + st.size) (x : Fin n → Bool) :
    evalAt (pushGate st op l r hl hr).prog x (n + st.size) =
      op (evalAt st.prog x l) (evalAt st.prog x r) := by
  dsimp only [pushGate]
  rw [evalAt_lt _ _ (show n + st.size < n + (st.size + 1) by omega),
    evalAt_lt _ _ hl, evalAt_lt _ _ hr]
  simp only [BoolProg.evalWire]
  exact Fin.lastCases_last

private def foldXorOr {n : ℕ} (st : ProgState n) (acc : ℕ) (hacc : acc < n + st.size)
    (pairs : List (Fin n × Fin n)) : ProgState n × ℕ :=
  match pairs with
  | [] => (st, acc)
  | (a, b) :: rest =>
    let st1 := pushGate st xor a.val b.val (by omega) (by omega)
    let st2 := pushGate st1 (· || ·) acc (n + st.size) (by simp [st1, pushGate]; omega)
      (by simp [st1, pushGate])
    foldXorOr st2 (n + st1.size) (by simp [st2, st1, pushGate]) rest

private theorem foldXorOr_spec {n : ℕ} (pairs : List (Fin n × Fin n))
    (st : ProgState n) (acc : ℕ) (hacc : acc < n + st.size)
    (hinp : ∀ x (i : Fin n), evalAt st.prog x i.val = x i) :
    let res := foldXorOr st acc hacc pairs
    res.1.size = st.size + 2 * pairs.length ∧
    res.2 < n + res.1.size ∧
    (∀ x (i : ℕ), i < n + st.size → evalAt res.1.prog x i = evalAt st.prog x i) ∧
    (∀ x, evalAt res.1.prog x res.2 =
      (evalAt st.prog x acc || pairs.any fun p => xor (x p.1) (x p.2))) := by
  induction pairs generalizing st acc with
  | nil =>
    simp [foldXorOr, hacc]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    dsimp only [foldXorOr]
    let st1 := pushGate st xor a.val b.val (by omega) (by omega)
    let st2 := pushGate st1 (· || ·) acc (n + st.size) (by simp [st1, pushGate]; omega)
      (by simp [st1, pushGate])
    have hs1 : st1.size = st.size + 1 := rfl
    have hs2 : st2.size = st.size + 2 := rfl
    have hpres1 : ∀ x (i : ℕ), i < n + st.size → evalAt st1.prog x i = evalAt st.prog x i :=
      fun x i hi => evalAt_pushGate_old st xor a.val b.val _ _ x hi
    have hpres2 : ∀ x (i : ℕ), i < n + st1.size → evalAt st2.prog x i = evalAt st1.prog x i :=
      fun x i hi => evalAt_pushGate_old st1 (· || ·) acc (n + st.size) _ _ x hi
    have hinp2 : ∀ x (i : Fin n), evalAt st2.prog x i.val = x i := fun x i => by
      rw [hpres2 x i.val (by omega), hpres1 x i.val (by omega), hinp x i]
    have hrec := ih st2 (n + st1.size) (by omega) hinp2
    rcases hrec with ⟨hr_sz, hr_lt, hr_pres, hr_eval⟩
    refine ⟨?_, hr_lt, ?_, ?_⟩
    · simp only [List.length_cons]
      change (foldXorOr st2 (n + st1.size) _ rest).1.size = _
      rw [hr_sz]
      omega
    · intro x i hi
      change evalAt (foldXorOr st2 (n + st1.size) _ rest).1.prog x i = _
      rw [hr_pres x i (by omega), hpres2 x i (by omega), hpres1 x i hi]
    · intro x
      change evalAt (foldXorOr st2 (n + st1.size) _ rest).1.prog x
        (foldXorOr st2 (n + st1.size) _ rest).2 = _
      rw [hr_eval x]
      have hor : evalAt st2.prog x (n + st1.size) =
          (evalAt st.prog x acc || xor (x a) (x b)) := by
        rw [evalAt_pushGate_new st1 (· || ·) acc (n + st.size) _ _ x,
          hpres1 x acc hacc, evalAt_pushGate_new st xor a.val b.val _ _ x,
          hinp x a, hinp x b]
      rw [hor, Bool.or_assoc, List.any_cons]

private theorem foldXorOr_lt {n : ℕ} (pairs : List (Fin n × Fin n))
    (st : ProgState n) (acc : ℕ) (hacc : acc < n + st.size) :
    (foldXorOr st acc hacc pairs).2 < n + (foldXorOr st acc hacc pairs).1.size ∧
    st.size ≤ (foldXorOr st acc hacc pairs).1.size := by
  induction pairs generalizing st acc with
  | nil => exact ⟨hacc, le_rfl⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    dsimp only [foldXorOr]
    let st1 := pushGate st xor a.val b.val (by omega) (by omega)
    let st2 := pushGate st1 (· || ·) acc (n + st.size) (by simp [st1, pushGate]; omega)
      (by simp [st1, pushGate])
    have h := ih st2 (n + st1.size) (by simp [st2, st1, pushGate])
    exact ⟨h.1, le_trans (by simp [st2, st1, pushGate]; omega) h.2⟩

private def foldPairs {n : ℕ} (st : ProgState n) (falseWire accWire : ℕ)
    (hfalse : falseWire < n + st.size) (hacc : accWire < n + st.size)
    (wordPairs : List (List (Fin n × Fin n))) : ProgState n × ℕ :=
  match wordPairs with
  | [] => (st, accWire)
  | ps :: rest =>
    let r1 := foldXorOr st falseWire hfalse ps
    let st2 := pushGate r1.1 (· && ·) accWire r1.2
      (lt_of_lt_of_le hacc (Nat.add_le_add_left (foldXorOr_lt ps st falseWire hfalse).2 n))
      (foldXorOr_lt ps st falseWire hfalse).1
    foldPairs st2 falseWire (n + r1.1.size)
      (lt_of_lt_of_le hfalse (Nat.add_le_add_left
        (le_trans (foldXorOr_lt ps st falseWire hfalse).2 (Nat.le_succ _)) n))
      (by simp [st2, pushGate]) rest

private theorem foldPairs_spec {n : ℕ} (wordPairs : List (List (Fin n × Fin n)))
    (st : ProgState n) (falseWire accWire : ℕ)
    (hfalse : falseWire < n + st.size) (hacc : accWire < n + st.size)
    (hinp : ∀ x (i : Fin n), evalAt st.prog x i.val = x i)
    (hfw : ∀ x, evalAt st.prog x falseWire = false) :
    let res := foldPairs st falseWire accWire hfalse hacc wordPairs
    res.1.size = st.size + (wordPairs.map fun ps => 2 * ps.length + 1).sum ∧
    res.2 < n + res.1.size ∧
    (∀ x, evalAt res.1.prog x res.2 =
      (evalAt st.prog x accWire &&
        wordPairs.all fun ps => ps.any fun p => xor (x p.1) (x p.2))) := by
  induction wordPairs generalizing st accWire with
  | nil =>
    simp [foldPairs, hacc]
  | cons ps rest ih =>
    dsimp only [foldPairs]
    have hr1 := foldXorOr_spec ps st falseWire hfalse hinp
    rcases hr1 with ⟨h1_sz, h1_lt, h1_pres, h1_eval⟩
    let r1 := foldXorOr st falseWire hfalse ps
    let st1 := r1.1
    let neqWire := r1.2
    let st2 := pushGate st1 (· && ·) accWire neqWire
      (lt_of_lt_of_le hacc (Nat.add_le_add_left (foldXorOr_lt ps st falseWire hfalse).2 n))
      (foldXorOr_lt ps st falseWire hfalse).1
    have hst1 : st1.size = (foldXorOr st falseWire hfalse ps).1.size := rfl
    have hs2 : st2.size = st1.size + 1 := rfl
    have hpres2 : ∀ x (i : ℕ), i < n + st1.size → evalAt st2.prog x i = evalAt st1.prog x i :=
      fun x i hi => evalAt_pushGate_old st1 (· && ·) accWire neqWire _ _ x hi
    have hfalse2 : falseWire < n + st2.size := by rw [hs2, hst1]; omega
    have hnew_lt : n + st1.size < n + st2.size := by rw [hs2]; omega
    have hinp2 : ∀ x (i : Fin n), evalAt st2.prog x i.val = x i := fun x i => by
      rw [hpres2 x i.val (by rw [hst1]; omega), h1_pres x i.val (by omega), hinp x i]
    have hfw2 : ∀ x, evalAt st2.prog x falseWire = false := fun x => by
      rw [hpres2 x falseWire (by rw [hst1]; omega), h1_pres x falseWire hfalse, hfw x]
    have hrec := ih st2 (n + st1.size) hfalse2 hnew_lt hinp2 hfw2
    rcases hrec with ⟨hr_sz, hr_lt, hr_eval⟩
    refine ⟨?_, hr_lt, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [hr_sz, hs2, hst1, h1_sz]
      omega
    · intro x
      rw [hr_eval x]
      have hand : evalAt st2.prog x (n + st1.size) =
          (evalAt st.prog x accWire && ps.any fun p => xor (x p.1) (x p.2)) := by
        rw [evalAt_pushGate_new st1 (· && ·) accWire neqWire _ _ x,
          h1_pres x accWire hacc, h1_eval x, hfw x, Bool.false_or]
      rw [hand, Bool.and_assoc, List.all_cons]

/-! ## 3. Tree Indexing and Bit-Slot Correspondence -/

private def leafAt {a : Wire} : (w : ℕ) → Fin (2 ^ w) → Val (tree w a) → Val a
  | 0, _, x => x
  | w + 1, i, x =>
    if h : i.val < 2 ^ w then
      leafAt w ⟨i.val, h⟩ x.1
    else
      leafAt w ⟨i.val - 2 ^ w, by
        have hi : i.val < 2 ^ w * 2 := by simpa [pow_succ] using i.isLt
        omega⟩ x.2

private def slotOfTree {a : Wire} : (w : ℕ) → Fin (2 ^ w) → slots a → slots (tree w a)
  | 0, _, s => s
  | w + 1, i, s =>
    if h : i.val < 2 ^ w then
      Sum.inl (slotOfTree w ⟨i.val, h⟩ s)
    else
      Sum.inr (slotOfTree w ⟨i.val - 2 ^ w, by
        have hi : i.val < 2 ^ w * 2 := by simpa [pow_succ] using i.isLt
        omega⟩ s)

private theorem flatten_eq_ofFn {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    flatten w x = List.ofFn (fun i : Fin (2 ^ w) => leafAt w i x) := by
  induction w with
  | zero =>
    simp [flatten, leafAt, List.ofFn_succ]
  | succ w ih =>
    apply List.ext_getElem?
    intro k
    rw [flatten, List.getElem?_append, ih x.1, ih x.2, List.getElem?_ofFn,
      List.getElem?_ofFn, List.getElem?_ofFn]
    simp only [List.length_ofFn]
    by_cases hk1 : k < 2 ^ w
    · have hk2 : k < 2 ^ (w + 1) := by rw [pow_succ]; omega
      simp [hk1, hk2, leafAt]
    · by_cases hk2 : k < 2 ^ (w + 1)
      · have hsub : k - 2 ^ w < 2 ^ w := by rw [pow_succ] at hk2; omega
        simp [hk1, hk2, hsub, leafAt]
      · have hsub : ¬ k - 2 ^ w < 2 ^ w := by rw [pow_succ] at hk2; omega
        simp [hk1, hk2, hsub]

private theorem bits_slotOfTree {a : Wire} (w : ℕ) (i : Fin (2 ^ w))
    (x : Val (tree w a)) (s : slots a) :
    bits (tree w a) x (slotOfTree w i s) = bits a (leafAt w i x) s := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [slotOfTree, leafAt]
    split_ifs with h
    · simpa [bits, Equiv.sumPiEquivProdPi] using ih ⟨i.val, h⟩ x.1
    · simpa [bits, Equiv.sumPiEquivProdPi] using ih ⟨i.val - 2 ^ w, _⟩ x.2

private noncomputable def wireIdx (w : ℕ) (i : Fin (2 ^ w)) (k : Fin (2 * w)) :
    Fin (listBits w) :=
  listSlotsEquiv w (.inl (slotOfTree w i ((slotsWordEquiv (2 * w)).symm k)))

private theorem input_wireIdx (w : ℕ) (x : Val (lists w 1))
    (i : Fin (2 ^ w)) (k : Fin (2 * w)) :
    ((listsInputEquiv w).symm x) (wireIdx w i k) =
      bits (word (2 * w)) (leafAt w i x.1) ((slotsWordEquiv (2 * w)).symm k) := by
  simp only [listsInputEquiv, wireIdx, Equiv.coe_fn_symm_mk, Function.comp_apply,
    Equiv.symm_apply_apply]
  change bits (.pair (tree w (word (2 * w))) .unit) x (.inl _) = _
  simpa [bits, Equiv.sumPiEquivProdPi] using
    bits_slotOfTree w i x.1 ((slotsWordEquiv (2 * w)).symm k)

private theorem nodup_iff_pairwise_bits (w : ℕ) (x : Val (lists w 1)) :
    (flatten w x.1).Nodup ↔
      ∀ i j : Fin (2 ^ w), i ≠ j →
        ∃ k : Fin (2 * w),
          ((listsInputEquiv w).symm x) (wireIdx w i k) ≠
          ((listsInputEquiv w).symm x) (wireIdx w j k) := by
  rw [flatten_eq_ofFn, List.nodup_ofFn]
  constructor
  · intro hinj i j hij
    have hne : leafAt w i x.1 ≠ leafAt w j x.1 := fun heq => hij (hinj heq)
    by_contra hnone
    push Not at hnone
    apply hne
    apply (bits (word (2 * w))).injective
    funext s
    have hk := hnone (slotsWordEquiv (2 * w) s)
    rw [input_wireIdx, input_wireIdx, Equiv.symm_apply_apply] at hk
    exact hk
  · intro hdiff i j heq
    dsimp only at heq
    by_contra hne
    obtain ⟨k, hk⟩ := hdiff i j hne
    apply hk
    rw [input_wireIdx, input_wireIdx, heq]

/-! ## 4. Explicit Pairwise-Word Distinctness Circuit (`w ≥ 1`) -/

private noncomputable def distinctnessWordPairs (w : ℕ) :
    List (List (Fin (listBits w) × Fin (listBits w))) :=
  (List.finRange (2 ^ w)).flatMap fun i =>
    ((List.finRange (2 ^ w)).filter (· ≠ i)).map fun j =>
      (List.finRange (2 * w)).map fun k => (wireIdx w i k, wireIdx w j k)

private theorem distinctnessWordPairs_length (w : ℕ) :
    (distinctnessWordPairs w).length ≤ 2 ^ w * 2 ^ w := by
  unfold distinctnessWordPairs
  rw [List.length_flatMap]
  have h1 : ∀ len ∈ (List.finRange (2 ^ w)).map (fun i =>
      (((List.finRange (2 ^ w)).filter (· ≠ i)).map fun j =>
        (List.finRange (2 * w)).map fun k => (wireIdx w i k, wireIdx w j k)).length),
      len ≤ 2 ^ w := by
    intro len hlen
    rw [List.mem_map] at hlen
    rcases hlen with ⟨i, _, rfl⟩
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have h2 := List.sum_le_length_nsmul _ (2 ^ w) h1
  simpa [List.length_map, List.length_finRange, smul_eq_mul] using h2

private theorem distinctnessWordPairs_elem_length (w : ℕ)
    {ps : List (Fin (listBits w) × Fin (listBits w))}
    (hps : ps ∈ distinctnessWordPairs w) :
    ps.length = 2 * w := by
  unfold distinctnessWordPairs at hps
  rw [List.mem_flatMap] at hps
  rcases hps with ⟨i, _, hps⟩
  rw [List.mem_map] at hps
  rcases hps with ⟨j, _, rfl⟩
  simp

private theorem listBits_pos {w : ℕ} (hw : 1 ≤ w) : 0 < listBits w := by
  unfold listBits
  have hp : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  nlinarith

private noncomputable def distinctnessStep0 (w : ℕ) : ProgState (listBits w) :=
  ⟨0, .nil⟩

private noncomputable def distinctnessStep1 (w : ℕ) (hw : 1 ≤ w) : ProgState (listBits w) :=
  pushGate (distinctnessStep0 w) (fun _ _ => false) 0 0
    (show 0 < listBits w + (distinctnessStep0 w).size from listBits_pos hw)
    (show 0 < listBits w + (distinctnessStep0 w).size from listBits_pos hw)

private noncomputable def distinctnessBase (w : ℕ) (hw : 1 ≤ w) : ProgState (listBits w) :=
  pushGate (distinctnessStep1 w hw) (fun _ _ => true) 0 0
    (Nat.lt_trans (listBits_pos hw) (Nat.lt_succ_self _))
    (Nat.lt_trans (listBits_pos hw) (Nat.lt_succ_self _))

private theorem distinctnessBase_size (w : ℕ) (hw : 1 ≤ w) :
    (distinctnessBase w hw).size = 2 := rfl

private theorem distinctnessBase_inp (w : ℕ) (hw : 1 ≤ w)
    (x : Fin (listBits w) → Bool) (i : Fin (listBits w)) :
    evalAt (distinctnessBase w hw).prog x i.val = x i := by
  dsimp only [distinctnessBase]
  rw [evalAt_pushGate_old (distinctnessStep1 w hw) _ 0 0 _ _ x
    (by simp [distinctnessStep1, distinctnessStep0, pushGate])]
  dsimp only [distinctnessStep1]
  rw [evalAt_pushGate_old (distinctnessStep0 w) _ 0 0 _ _ x i.isLt]
  rw [evalAt_lt (distinctnessStep0 w).prog x i.isLt]
  rfl

private theorem distinctnessBase_false (w : ℕ) (hw : 1 ≤ w) (x : Fin (listBits w) → Bool) :
    evalAt (distinctnessBase w hw).prog x (listBits w) = false := by
  dsimp only [distinctnessBase]
  rw [evalAt_pushGate_old (distinctnessStep1 w hw) _ 0 0 _ _ x
    (by simp [distinctnessStep1, distinctnessStep0, pushGate])]
  dsimp only [distinctnessStep1]
  exact evalAt_pushGate_new (distinctnessStep0 w) (fun _ _ => false) 0 0 _ _ x

private theorem distinctnessBase_true (w : ℕ) (hw : 1 ≤ w) (x : Fin (listBits w) → Bool) :
    evalAt (distinctnessBase w hw).prog x (listBits w + 1) = true := by
  dsimp only [distinctnessBase]
  exact evalAt_pushGate_new (distinctnessStep1 w hw) (fun _ _ => true) 0 0 _ _ x

private noncomputable def distinctnessCircuit (w : ℕ) (hw : 1 ≤ w) :
    BoolCircuit (listBits w) :=
  let st2 := distinctnessBase w hw
  have hfw : listBits w < listBits w + st2.size := by rw [distinctnessBase_size]; omega
  have htw : listBits w + 1 < listBits w + st2.size := by rw [distinctnessBase_size]; omega
  let res := foldPairs st2 (listBits w) (listBits w + 1) hfw htw (distinctnessWordPairs w)
  have hspec := foldPairs_spec (distinctnessWordPairs w) st2 (listBits w) (listBits w + 1)
    hfw htw (distinctnessBase_inp w hw) (distinctnessBase_false w hw)
  ⟨res.1.size, res.1.prog, ⟨res.2, hspec.2.1⟩⟩

private theorem distinctnessCircuit_correct (w : ℕ) (hw : 1 ≤ w) :
    ComputesDistinctness w (distinctnessCircuit w hw) := by
  intro x
  unfold distinctnessCircuit BoolCircuit.eval
  dsimp only
  set f := (listsInputEquiv w).symm x
  have hspec := foldPairs_spec (distinctnessWordPairs w) (distinctnessBase w hw)
    (listBits w) (listBits w + 1)
    (by rw [distinctnessBase_size]; omega) (by rw [distinctnessBase_size]; omega)
    (distinctnessBase_inp w hw) (distinctnessBase_false w hw)
  rw [← evalAt_lt _ f hspec.2.1, hspec.2.2 f, distinctnessBase_true w hw f, Bool.true_and]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, nodup_iff_pairwise_bits w x]
  have hxor : ∀ a b : Bool, (xor a b = true) ↔ a ≠ b := by decide
  simp only [List.all_eq_true, List.any_eq_true, hxor]
  constructor
  · intro hall i j hij
    have hmem : (List.finRange (2 * w)).map (fun k => (wireIdx w i k, wireIdx w j k)) ∈
        distinctnessWordPairs w := by
      unfold distinctnessWordPairs
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, ?_⟩
      rw [List.mem_map]
      refine ⟨j, ?_, rfl⟩
      simp [List.mem_filter, List.mem_finRange, Ne.symm hij]
    obtain ⟨p, hp, hne⟩ := hall _ hmem
    rw [List.mem_map] at hp
    rcases hp with ⟨k, _, rfl⟩
    exact ⟨k, hne⟩
  · intro hdiff ps hps
    unfold distinctnessWordPairs at hps
    rw [List.mem_flatMap] at hps
    rcases hps with ⟨i, _, hps⟩
    rw [List.mem_map] at hps
    rcases hps with ⟨j, hj, rfl⟩
    simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq] at hj
    obtain ⟨k, hk⟩ := hdiff i j hj.2.symm
    exact ⟨(wireIdx w i k, wireIdx w j k), List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, hk⟩

private theorem distinctnessCircuit_size_le (w : ℕ) (hw : 1 ≤ w) :
    (distinctnessCircuit w hw).size ≤ 4 * (listBits w) ^ 2 := by
  unfold distinctnessCircuit
  dsimp only
  have hspec := foldPairs_spec (distinctnessWordPairs w) (distinctnessBase w hw)
    (listBits w) (listBits w + 1)
    (by rw [distinctnessBase_size]; omega) (by rw [distinctnessBase_size]; omega)
    (distinctnessBase_inp w hw) (distinctnessBase_false w hw)
  rw [hspec.1, distinctnessBase_size]
  have hsum : ((distinctnessWordPairs w).map fun ps => 2 * ps.length + 1).sum ≤
      (distinctnessWordPairs w).length * (4 * w + 1) := by
    have hle : ∀ x ∈ (distinctnessWordPairs w).map (fun ps => 2 * ps.length + 1),
        x ≤ 4 * w + 1 := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨ps, hps, rfl⟩
      have hlen := distinctnessWordPairs_elem_length w hps
      omega
    have hsmul := List.sum_le_length_nsmul _ (4 * w + 1) hle
    simpa [List.length_map, smul_eq_mul] using hsmul
  have hlen := distinctnessWordPairs_length w
  have hmul : (distinctnessWordPairs w).length * (4 * w + 1) ≤ (2 ^ w * 2 ^ w) * (4 * w + 1) :=
    Nat.mul_le_mul_right (4 * w + 1) hlen
  have hpow : (2 ^ w * 2 ^ w) * (4 * w + 1) + 2 ≤ 4 * (listBits w) ^ 2 := by
    have h4 : 4 * (listBits w) ^ 2 = 16 * w ^ 2 * (2 ^ w * 2 ^ w) := by
      unfold listBits
      ring
    rw [h4]
    have hp : 1 ≤ 2 ^ w * 2 ^ w := by
      have h2 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      nlinarith
    have hw2 : 4 * w + 1 + 2 ≤ 16 * w ^ 2 := by nlinarith
    nlinarith
  omega

/-! ## 5. Main Non-Vacuity Theorems -/

/-- **Non-Vacuity Witness (`PROVED`):** For every `w ≥ 1`, there exists an explicit
fan-in-2 Boolean circuit over `B₂` deciding Element Distinctness on `2^w` words of
`2w` bits (`listBits w` input bits). -/
theorem exists_boolCircuit_computesDistinctness (w : ℕ) (hw : 1 ≤ w) :
    ∃ c : BoolCircuit (listBits w), ComputesDistinctness w c :=
  ⟨distinctnessCircuit w hw, distinctnessCircuit_correct w hw⟩

/-- **Polynomial-Size Non-Vacuity Witness (`PROVED`):** For every `w ≥ 1`, the
explicit witness has size at most `4 * (listBits w)^2 = O(n_w^2)`. -/
theorem exists_boolCircuit_computesDistinctness_poly (w : ℕ) (hw : 1 ≤ w) :
    ∃ c : BoolCircuit (listBits w), ComputesDistinctness w c ∧ c.size ≤ 4 * (listBits w) ^ 2 :=
  ⟨distinctnessCircuit w hw, distinctnessCircuit_correct w hw, distinctnessCircuit_size_le w hw⟩

/-- **Asymptotic Non-Vacuity (`PROVED`):** `ComputesDistinctness w c` is inhabited
for all sufficiently large `w` (`∀ᶠ w in atTop`). -/
theorem eventually_exists_boolCircuit_computesDistinctness :
    ∀ᶠ w : ℕ in atTop, ∃ c : BoolCircuit (listBits w), ComputesDistinctness w c := by
  filter_upwards [eventually_ge_atTop 1] with w hw
  exact exists_boolCircuit_computesDistinctness w hw

/-- **Combined Non-Vacuous Lower Bound (`PROVED`, `ZMod 2`):** Both an explicit
polynomial-size circuit family exists AND every circuit computing Element Distinctness
has super-linear size `> (n_w * w^η - 3 * n_w) / 4`. -/
theorem nonvacuous_boolean_element_distinctness_lower_bound :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop,
      (∃ c : BoolCircuit (listBits w), ComputesDistinctness w c ∧ c.size ≤ 4 * (listBits w) ^ 2) ∧
      ∀ c : BoolCircuit (listBits w), ComputesDistinctness w c →
        ((listBits w : ℝ) * (w : ℝ) ^ η - 3 * (listBits w : ℝ)) / 4 < (c.size : ℝ) := by
  obtain ⟨η, hη, hlow⟩ := boolean_element_distinctness_lower_bound
  refine ⟨η, hη, ?_⟩
  filter_upwards [hlow, eventually_ge_atTop 1] with w hw_low hw_ge
  exact ⟨exists_boolCircuit_computesDistinctness_poly w hw_ge, hw_low⟩

#print axioms empty_boolCircuit_zero
#print axioms not_exists_boolCircuit_zero
#print axioms exists_boolCircuit_computesDistinctness
#print axioms exists_boolCircuit_computesDistinctness_poly
#print axioms eventually_exists_boolCircuit_computesDistinctness
#print axioms nonvacuous_boolean_element_distinctness_lower_bound

end GcyCircuitUpperBound
