/-
Sonny. Sparse hitting sets over F_q, checked with core Lean 4.34.1 only (no Mathlib).

A polynomial supported on at most s monomials from a list `mons` is written in canonical
sparse form: a strictly increasing list `T` of monomial indices and a coefficient `d b` for
the monomial at position `b` of `T`. Arithmetic in F_q is expressed as divisibility by q in
the integers: `(q : Int) ∣ x` means x = 0 in F_q.

`Hits q mons H s` says: every such polynomial whose value is 0 in F_q at every point of `H`
has every coefficient equal to 0 in F_q. Equivalently, every nonzero polynomial in the class
has a nonzero value at some point of `H`.
-/

namespace GCY

/-- `S k f = f 0 + f 1 + ... + f (k - 1)`. -/
def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => S k f + f k

/-- Value of the monomial with exponent list `e` at the point `p` (an integer list). -/
def mono : List Nat → List Int → Int
  | e :: es, x :: xs => x ^ e * mono es xs
  | _, _ => 1

/-- Value of the sparse polynomial `(T, d)` at the point `p`. -/
def value (mons : List (List Nat)) (T : List Nat) (d : Nat → Int) (p : List Int) : Int :=
  S T.length (fun b => d b * mono (mons.getD (T.getD b 0) []) p)

/-- Canonical sparse form: strictly increasing monomial indices. -/
def strictInc : List Nat → Bool
  | a :: b :: l => Nat.blt a b && strictInc (b :: l)
  | _ => true

/-- The hitting property for the class of polynomials with at most `s` monomials from `mons`. -/
def Hits (q : Int) (mons : List (List Nat)) (H : List (List Int)) (s : Nat) : Prop :=
  ∀ T : List Nat, T.length ≤ s → T.Pairwise (· < ·) → (∀ j ∈ T, j < mons.length) →
  ∀ d : Nat → Int, (∀ p ∈ H, q ∣ value mons T d p) →
  ∀ b, b < T.length → q ∣ d b

/-! ## Finite sums -/

theorem S_congr {k : Nat} {f g : Nat → Int} (h : ∀ i, i < k → f i = g i) : S k f = S k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [S]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem S_zero (k : Nat) : S k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [S, ih]

theorem S_add (k : Nat) (f g : Nat → Int) : S k (fun i => f i + g i) = S k f + S k g := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S]; rw [ih]; omega

theorem S_sub (k : Nat) (f g : Nat → Int) : S k (fun i => f i - g i) = S k f - S k g := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S]; rw [ih]; omega

theorem S_mul_left (k : Nat) (c : Int) (f : Nat → Int) : S k (fun i => c * f i) = c * S k f := by
  induction k with
  | zero => simp [S]
  | succ k ih => simp only [S]; rw [ih, Int.mul_add]

theorem S_comm (k m : Nat) (f : Nat → Nat → Int) :
    S k (fun i => S m (fun j => f i j)) = S m (fun j => S k (fun i => f i j)) := by
  induction k with
  | zero => simp only [S]; exact (S_zero m).symm
  | succ k ih =>
    simp only [S]
    rw [ih, ← S_add]

theorem S_dvd (q : Int) (k : Nat) (f : Nat → Int) (h : ∀ i, i < k → q ∣ f i) : q ∣ S k f := by
  induction k with
  | zero => exact Int.dvd_zero q
  | succ k ih =>
    simp only [S]
    exact Int.dvd_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem S_delta (k i : Nat) (d : Nat → Int) (hi : i < k) :
    S k (fun b => (if b = i then 1 else 0) * d b) = d i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [S]
    by_cases h : i < k
    · rw [ih h]
      have : k ≠ i := by omega
      simp [this]
    · have hik : i = k := by omega
      subst hik
      have : S i (fun b => (if b = i then 1 else 0) * d b) = 0 := by
        rw [S_congr (g := fun _ => 0) (fun b hb => by
          have : b ≠ i := by omega
          simp [this])]
        exact S_zero i
      rw [this]
      simp

/-! ## Inverse-matrix certificate -/

/-- If `W * V = I` modulo `q` (on a `k × k` block) and `V * d = 0` modulo `q`, then `d = 0`
modulo `q`. -/
theorem inv_sound (q : Int) (k : Nat) (W V : Nat → Nat → Int) (d : Nat → Int)
    (hW : ∀ i, i < k → ∀ b, b < k →
      q ∣ S k (fun r => W i r * V r b) - (if b = i then 1 else 0))
    (hV : ∀ r, r < k → q ∣ S k (fun b => d b * V r b)) :
    ∀ i, i < k → q ∣ d i := by
  intro i hi
  have expand : S k (fun b => S k (fun r => W i r * V r b) * d b)
      = S k (fun r => W i r * S k (fun b => d b * V r b)) := by
    have h1 : S k (fun b => S k (fun r => W i r * V r b) * d b)
        = S k (fun b => S k (fun r => W i r * V r b * d b)) := by
      apply S_congr
      intro b _
      rw [Int.mul_comm, ← S_mul_left]
      apply S_congr
      intro r _
      rw [Int.mul_comm]
    have h2 : S k (fun r => W i r * S k (fun b => d b * V r b))
        = S k (fun r => S k (fun b => W i r * V r b * d b)) := by
      apply S_congr
      intro r _
      rw [← S_mul_left]
      apply S_congr
      intro b _
      rw [Int.mul_comm (d b), Int.mul_assoc]
    rw [h1, h2, S_comm]
  have key : d i = S k (fun r => W i r * S k (fun b => d b * V r b))
      - S k (fun b => (S k (fun r => W i r * V r b) - (if b = i then 1 else 0)) * d b) := by
    have h3 : S k (fun b => (S k (fun r => W i r * V r b) - (if b = i then 1 else 0)) * d b)
        = S k (fun b => S k (fun r => W i r * V r b) * d b)
          - S k (fun b => (if b = i then 1 else 0) * d b) := by
      rw [← S_sub]
      apply S_congr
      intro b _
      rw [Int.sub_mul]
    rw [h3, S_delta k i d hi, expand]
    omega
  rw [key]
  apply Int.dvd_sub
  · apply S_dvd
    intro r hr
    exact Int.dvd_trans (hV r hr) (Int.dvd_mul_left _ _)
  · apply S_dvd
    intro b hb
    exact Int.dvd_trans (hW i hi b hb) (Int.dvd_mul_right _ _)

/-! ## The certificate check -/

/-- Evaluation matrix block: row `r` is the point `H[R[r]]`, column `b` is the monomial
`mons[T[b]]`. -/
def V (mons : List (List Nat)) (H : List (List Int)) (T R : List Nat) (r b : Nat) : Int :=
  mono (mons.getD (T.getD b 0) []) (H.getD (R.getD r 0) [])

/-- A certificate entry: the support `T`, the chosen rows `R`, and a matrix `W` given as rows. -/
abbrev Cert := List Nat × List Nat × List (List Int)

def Wf (W : List (List Int)) (i r : Nat) : Int := (W.getD i []).getD r 0

def checkInv (q : Int) (k : Nat) (W V : Nat → Nat → Int) : Bool :=
  (List.range k).all fun i => (List.range k).all fun b =>
    (S k (fun r => W i r * V r b) - (if b = i then 1 else 0)) % q == 0

def certOK (q : Int) (mons : List (List Nat)) (H : List (List Int)) (c : Cert) : Bool :=
  c.2.1.length == c.1.length && c.2.1.all (fun j => decide (j < H.length)) &&
    checkInv q c.1.length (Wf c.2.2) (V mons H c.1 c.2.1)

/-- All index lists of length at most `k` with entries below `n`. -/
def cand (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => [] :: (List.range n).flatMap (fun a => (cand n k).map (a :: ·))

def tOK (q : Int) (mons : List (List Nat)) (H : List (List Int)) (certs : List Cert)
    (T : List Nat) : Bool :=
  !(strictInc T && T.all (fun j => decide (j < mons.length))) ||
    certs.any (fun c => c.1 == T && certOK q mons H c)

def checkAll (q : Int) (mons : List (List Nat)) (H : List (List Int)) (s : Nat)
    (certs : List Cert) : Bool :=
  (cand mons.length s).all (tOK q mons H certs)

/-! ## Soundness of the check -/

theorem mem_cand (n : Nat) : ∀ (T : List Nat) (k : Nat), T.length ≤ k → (∀ j ∈ T, j < n) →
    T ∈ cand n k := by
  intro T
  induction T with
  | nil =>
    intro k _ _
    cases k with
    | zero => simp [cand]
    | succ k => simp [cand]
  | cons a L ih =>
    intro k hk hj
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [cand, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
      right
      refine ⟨a, hj a (by simp), L, ih k (by simp at hk; omega) (fun j hjL => hj j (by simp [hjL])), rfl⟩

theorem strictInc_of_pairwise : ∀ (T : List Nat), T.Pairwise (· < ·) → strictInc T = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    have hab : a < b := List.rel_of_pairwise_cons h (by simp)
    have hrest : (b :: l).Pairwise (· < ·) := h.of_cons
    simp only [strictInc, Bool.and_eq_true]
    exact ⟨Nat.blt_eq.mpr hab, strictInc_of_pairwise (b :: l) hrest⟩

theorem checkInv_sound {q : Int} {k : Nat} {W V : Nat → Nat → Int} (h : checkInv q k W V = true) :
    ∀ i, i < k → ∀ b, b < k → q ∣ S k (fun r => W i r * V r b) - (if b = i then 1 else 0) := by
  intro i hi b hb
  simp only [checkInv, List.all_eq_true, List.mem_range] at h
  have := h i hi b hb
  exact Int.dvd_of_emod_eq_zero (by simpa using this)

theorem getD_mem' {α : Type} : ∀ (l : List α) (i : Nat) (d : α), i < l.length → l.getD i d ∈ l
  | [], _, _, h => by simp at h
  | a :: l, 0, _, _ => by simp
  | a :: l, i + 1, d, h => by
    have := getD_mem' l i d (by simp at h; omega)
    exact List.mem_cons_of_mem a this

theorem getD_mem {H : List (List Int)} {i : Nat} (h : i < H.length) : H.getD i [] ∈ H :=
  getD_mem' H i [] h

theorem hits_of_check (q : Int) (mons : List (List Nat)) (H : List (List Int)) (s : Nat)
    (certs : List Cert) (hc : checkAll q mons H s certs = true) : Hits q mons H s := by
  intro T hlen hinc hlt d hval
  have hT : T ∈ cand mons.length s := mem_cand mons.length T s hlen hlt
  have ht := (List.all_eq_true.mp hc) T hT
  have hsi : strictInc T = true := strictInc_of_pairwise T hinc
  have hall : T.all (fun j => decide (j < mons.length)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]; exact hlt
  simp only [tOK, hsi, hall, Bool.and_self, Bool.not_true, Bool.false_or] at ht
  obtain ⟨c, _, hcT⟩ := List.any_eq_true.mp ht
  simp only [Bool.and_eq_true, beq_iff_eq] at hcT
  obtain ⟨hTeq, hcert⟩ := hcT
  simp only [certOK, Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨⟨hRlen, hRin⟩, hinv⟩ := hcert
  subst hTeq
  have hW := checkInv_sound hinv
  intro b hb
  apply inv_sound q c.1.length (Wf c.2.2) (V mons H c.1 c.2.1) d hW _ b hb
  intro r hr
  have hrR : r < c.2.1.length := by omega
  have hRr : c.2.1.getD r 0 < H.length := by
    have := (List.all_eq_true.mp hRin) (c.2.1.getD r 0) (getD_mem' _ _ _ hrR)
    simpa using this
  have := hval _ (getD_mem hRr)
  simpa [value, V] using this

/-! ## Lower limits (fewer than s points never suffice), for every integer point -/

def P00_mons : List (List Nat) := [[0], [1], [2]]
def P01_mons : List (List Nat) := [[0, 0], [0, 1], [1, 0], [0, 2], [1, 1], [2, 0]]

/-- P00: no set of at most one point (any integer x) is a hitting set over F_5. -/
theorem P00_lower : ∀ H : List (List Int), H.length ≤ 1 → (∀ p ∈ H, p.length = 1) →
    ¬ Hits 5 P00_mons H 2 := by
  intro H hlen hp h
  match H, hlen, hp with
  | [], _, _ =>
    have h1 := h [0] (by decide) (by decide) (by decide) (fun _ => 1) (by simp) 0 (by decide)
    exact absurd h1 (by decide)
  | [p], _, hp1 =>
    match p, hp1 p (by simp) with
    | [x], _ =>
      -- the polynomial x - x0 vanishes at x0
      have hv : ∀ p ∈ ([[x]] : List (List Int)),
          (5 : Int) ∣ value P00_mons [0, 1] (fun b => if b = 0 then -x else 1) p := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        have : value P00_mons [0, 1] (fun b => if b = 0 then -x else 1) [x] = 0 := by
          simp [value, S, mono, P00_mons, Int.pow_succ, Int.pow_zero]; omega
        rw [this]; exact Int.dvd_zero 5
      have h1 := h [0, 1] (by decide) (by decide) (by decide) _ hv 1 (by decide)
      simp at h1

/-- P01, two arbitrary integer points: some nonzero polynomial with at most 3 of the six
monomials vanishes at both modulo 11. -/
theorem P01_two (x1 y1 x2 y2 : Int) : ¬ Hits 11 P01_mons [[x1, y1], [x2, y2]] 3 := by
  intro h
  by_cases hc : (11 : Int) ∣ (y1 - y2) ∧ (11 : Int) ∣ (x2 - x1)
  · -- the points agree modulo 11: use x - x1 (monomials 1 and x, indices 0 and 2)
    have hv : ∀ p ∈ ([[x1, y1], [x2, y2]] : List (List Int)),
        (11 : Int) ∣ value P01_mons [0, 2] (fun b => if b = 0 then -x1 else 1) p := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have : value P01_mons [0, 2] (fun b => if b = 0 then -x1 else 1) [x1, y1] = 0 := by
          simp [value, S, mono, P01_mons, Int.pow_succ, Int.pow_zero]; omega
        rw [this]; exact Int.dvd_zero 11
      · have : value P01_mons [0, 2] (fun b => if b = 0 then -x1 else 1) [x2, y2] = x2 - x1 := by
          simp [value, S, mono, P01_mons, Int.pow_succ, Int.pow_zero]; omega
        rw [this]; exact hc.2
    have h1 := h [0, 2] (by decide) (by decide) (by decide) _ hv 1 (by decide)
    simp at h1
  · -- otherwise use c0 + c1 y + c2 x with c1 = x2 - x1, c2 = y1 - y2 (indices 0, 1, 2)
    let d : Nat → Int := fun b =>
      if b = 0 then -((x2 - x1) * y1 + (y1 - y2) * x1) else if b = 1 then x2 - x1 else y1 - y2
    have hv : ∀ p ∈ ([[x1, y1], [x2, y2]] : List (List Int)), (11 : Int) ∣ value P01_mons [0, 1, 2] d p := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have : value P01_mons [0, 1, 2] d [x1, y1] = 0 := by
          simp [value, S, mono, P01_mons, d, Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.dvd_zero 11
      · have : value P01_mons [0, 1, 2] d [x2, y2] = 0 := by
          simp [value, S, mono, P01_mons, d, Int.pow_succ, Int.pow_zero]; grind
        rw [this]; exact Int.dvd_zero 11
    have h1 := h [0, 1, 2] (by decide) (by decide) (by decide) d hv 1 (by decide)
    have h2 := h [0, 1, 2] (by decide) (by decide) (by decide) d hv 2 (by decide)
    simp [d] at h1 h2
    exact hc ⟨h2, h1⟩

/-- P01: no set of at most two integer points is a hitting set over F_11. -/
theorem P01_lower : ∀ H : List (List Int), H.length ≤ 2 → (∀ p ∈ H, p.length = 2) →
    ¬ Hits 11 P01_mons H 3 := by
  intro H hlen hp h
  match H, hlen, hp with
  | [], _, _ =>
    have h1 := h [0] (by decide) (by decide) (by decide) (fun _ => 1) (by simp) 0 (by decide)
    exact absurd h1 (by decide)
  | [p], _, hp1 =>
    match p, hp1 p (by simp) with
    | [x, y], _ =>
      -- a single point: apply the two-point case with the point repeated
      apply P01_two x y x y
      intro T hT hinc hlt d hval b hb
      exact h T hT hinc hlt d (fun q hq => hval q (by simp at hq; simp [hq])) b hb
  | [p1, p2], _, hp1 =>
    match p1, p2, hp1 p1 (by simp), hp1 p2 (by simp) with
    | [x1, y1], [x2, y2], _, _ => exact P01_two x1 y1 x2 y2 h

end GCY

#print axioms GCY.P00_lower
#print axioms GCY.P01_two
#print axioms GCY.P01_lower
