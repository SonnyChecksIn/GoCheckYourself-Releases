/-
  Zero-Mathlib, zero-Classical.choice proofs for:
    1. dotProd / l1Norm / matVecLeftK / FarkasTree soundness (farkas_tree_sound)
    2. Basis inclusion soundness (basis_equiv_sound)
-/

namespace HodgeSixfold44Certified

def zeroVec : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeroVec n

theorem zeroVec_length (K : Nat) : (zeroVec K).length = K := by
  induction K with
  | zero => rfl
  | succ k ih => simp [zeroVec, ih]

def dotProd : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotProd xs ys
  | _, _ => 0

def l1Norm : List Int → Int
  | [] => 0
  | x :: xs => (if x ≥ 0 then x else -x) + l1Norm xs

def vecAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys
  | [], ys => ys
  | xs, [] => xs

def vecSub : List Int → List Int → List Int
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys
  | [], ys => ys.map (fun y => -y)
  | xs, [] => xs

def scaleVec (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: scaleVec c xs

theorem scaleVec_length (c : Int) (xs : List Int) : (scaleVec c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scaleVec, ih]

theorem scaleVec_zero (r : List Int) : scaleVec 0 r = zeroVec r.length := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [scaleVec, List.length_cons, zeroVec]
    rw [Int.zero_mul, ih]

def matVecLeftK (K : Nat) : List Int → List (List Int) → List Int
  | c :: cs, r :: rs => vecAdd (scaleVec c r) (matVecLeftK K cs rs)
  | _, _ => zeroVec K

theorem l1Norm_nonneg (xs : List Int) : 0 ≤ l1Norm xs := by
  induction xs with
  | nil => simp [l1Norm]
  | cons x xs ih =>
    unfold l1Norm
    if hx : x ≥ 0 then
      simp only [hx, ↓reduceIte]
      omega
    else
      simp only [hx, ↓reduceIte]
      omega

theorem dotProd_le_scale_l1Norm (D : Int) (hD : 0 ≤ D) (pi v : List Int)
    (hpi : ∀ p ∈ pi, -D ≤ p ∧ p ≤ D) :
    dotProd pi v ≤ D * l1Norm v := by
  induction pi generalizing v with
  | nil =>
    cases v with
    | nil => simp [dotProd, l1Norm]
    | cons x xs =>
      simp only [dotProd]
      exact Int.mul_nonneg hD (l1Norm_nonneg (x :: xs))
  | cons p ps ih =>
    cases v with
    | nil => simp [dotProd, l1Norm]
    | cons x xs =>
      simp only [dotProd, l1Norm]
      have hp := hpi p List.mem_cons_self
      have hps : ∀ q ∈ ps, -D ≤ q ∧ q ≤ D := fun q hq => hpi q (List.mem_cons_of_mem p hq)
      have ih_xs := ih xs hps
      have hterm : p * x ≤ D * (if x ≥ 0 then x else -x) := by
        if hx : x ≥ 0 then
          simp only [hx, ↓reduceIte]
          exact Int.mul_le_mul_of_nonneg_right hp.2 hx
        else
          simp only [hx, ↓reduceIte]
          have hneg : x ≤ 0 := by omega
          have hm : (-D) * x ≥ p * x := Int.mul_le_mul_of_nonpos_right hp.1 hneg
          have hswap : (-D) * x = D * (-x) := by rw [Int.neg_mul, Int.mul_neg]
          omega
      rw [Int.mul_add]
      omega

theorem vecAdd_length (a b : List Int) (K : Nat) (ha : a.length = K) (hb : b.length = K) :
    (vecAdd a b).length = K := by
  induction a generalizing b K with
  | nil =>
    cases b with
    | nil => simp_all [vecAdd]
    | cons _ _ => simp at ha hb; omega
  | cons x xs ih =>
    cases b with
    | nil => simp at ha hb; omega
    | cons y ys =>
      cases K with
      | zero => simp at ha
      | succ k' =>
        simp only [List.length_cons] at ha hb
        simp only [vecAdd, List.length_cons]
        exact congrArg Nat.succ (ih ys k' (by omega) (by omega))

theorem vecSub_length (a b : List Int) (K : Nat) (ha : a.length = K) (hb : b.length = K) :
    (vecSub a b).length = K := by
  induction a generalizing b K with
  | nil =>
    cases b with
    | nil => simp_all [vecSub]
    | cons _ _ => simp at ha hb; omega
  | cons x xs ih =>
    cases b with
    | nil => simp at ha hb; omega
    | cons y ys =>
      cases K with
      | zero => simp at ha
      | succ k' =>
        simp only [List.length_cons] at ha hb
        simp only [vecSub, List.length_cons]
        exact congrArg Nat.succ (ih ys k' (by omega) (by omega))

theorem dotProd_vecAdd (pi a b : List Int) (ha : a.length = pi.length) (hb : b.length = pi.length) :
    dotProd pi (vecAdd a b) = dotProd pi a + dotProd pi b := by
  induction pi generalizing a b with
  | nil =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [dotProd]
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hb; cases hb
    | cons _ _ => simp only [List.length_nil, List.length_cons] at ha; cases ha
  | cons p ps ih =>
    cases a with
    | nil => simp only [List.length_nil, List.length_cons] at ha; cases ha
    | cons x xs =>
      cases b with
      | nil => simp only [List.length_nil, List.length_cons] at hb; cases hb
      | cons y ys =>
        simp only [List.length_cons] at ha hb
        simp only [vecAdd, dotProd]
        have h1 := ih xs ys (by omega) (by omega)
        rw [Int.mul_add]
        omega

theorem dotProd_vecSub (pi a b : List Int) (ha : a.length = pi.length) (hb : b.length = pi.length) :
    dotProd pi (vecSub a b) = dotProd pi a - dotProd pi b := by
  induction pi generalizing a b with
  | nil =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [dotProd]
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hb; cases hb
    | cons _ _ => simp only [List.length_nil, List.length_cons] at ha; cases ha
  | cons p ps ih =>
    cases a with
    | nil => simp only [List.length_nil, List.length_cons] at ha; cases ha
    | cons x xs =>
      cases b with
      | nil => simp only [List.length_nil, List.length_cons] at hb; cases hb
      | cons y ys =>
        simp only [List.length_cons] at ha hb
        simp only [vecSub, dotProd]
        have h1 := ih xs ys (by omega) (by omega)
        rw [Int.mul_sub]
        omega

theorem dotProd_scaleVec (pi r : List Int) (c : Int) :
    dotProd pi (scaleVec c r) = c * dotProd r pi := by
  induction pi generalizing r with
  | nil => cases r <;> simp [dotProd]
  | cons p ps ih =>
    cases r with
    | nil => simp [scaleVec, dotProd]
    | cons x xs =>
      simp only [scaleVec, dotProd]
      have h1 := ih xs
      have hcomm : p * (c * x) = c * (x * p) := by
        rw [← Int.mul_assoc, Int.mul_comm p c, Int.mul_assoc, Int.mul_comm p x]
      rw [hcomm, h1, ← Int.mul_add]

theorem dotProd_zeroVec (pi : List Int) (K : Nat) :
    dotProd pi (zeroVec K) = 0 := by
  induction pi generalizing K with
  | nil => simp [dotProd]
  | cons p ps ih =>
    cases K with
    | zero => simp [zeroVec, dotProd]
    | succ k' =>
      simp only [zeroVec, dotProd]
      rw [ih k']
      omega

theorem matVecLeftK_length (K : Nat) (z : List Int) (H : List (List Int))
    (hH : ∀ r ∈ H, r.length = K) :
    (matVecLeftK K z H).length = K := by
  induction z generalizing H with
  | nil => simp [matVecLeftK, zeroVec_length]
  | cons c cs ih =>
    cases H with
    | nil => simp [matVecLeftK, zeroVec_length]
    | cons r rs =>
      have hr : r.length = K := hH r List.mem_cons_self
      have hrs : ∀ r' ∈ rs, r'.length = K := fun r' hr' => hH r' (List.mem_cons_of_mem r hr')
      have hsc : (scaleVec c r).length = K := by rw [scaleVec_length, hr]
      have htl := ih rs hrs
      simp only [matVecLeftK]
      exact vecAdd_length (scaleVec c r) (matVecLeftK K cs rs) K hsc htl

theorem dotProd_pi_matVecLeftK (pi z : List Int) (H : List (List Int))
    (hH : ∀ r ∈ H, r.length = pi.length) (hz : z.length = H.length) :
    dotProd pi (matVecLeftK pi.length z H) = dotProd z (H.map (fun r => dotProd r pi)) := by
  induction z generalizing H with
  | nil =>
    cases H with
    | nil =>
      simp only [matVecLeftK, dotProd]
      exact dotProd_zeroVec pi pi.length
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hz; cases hz
  | cons c cs ih =>
    cases H with
    | nil => simp only [List.length_nil, List.length_cons] at hz; cases hz
    | cons r rs =>
      simp only [List.length_cons] at hz
      have hr : r.length = pi.length := hH r List.mem_cons_self
      have hrs : ∀ r' ∈ rs, r'.length = pi.length := fun r' hr' => hH r' (List.mem_cons_of_mem r hr')
      have hsc : (scaleVec c r).length = pi.length := by rw [scaleVec_length, hr]
      have htl : (matVecLeftK pi.length cs rs).length = pi.length :=
        matVecLeftK_length pi.length cs rs hrs
      simp only [matVecLeftK, List.map_cons, dotProd]
      rw [dotProd_vecAdd pi (scaleVec c r) (matVecLeftK pi.length cs rs) hsc htl]
      rw [dotProd_scaleVec, ih rs hrs (by omega)]

theorem vecAdd_comm (a b : List Int) (K : Nat) (ha : a.length = K) (hb : b.length = K) :
    vecAdd a b = vecAdd b a := by
  induction a generalizing b K with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at ha hb; omega
  | cons x xs ih =>
    cases b with
    | nil => simp at ha hb; omega
    | cons y ys =>
      cases K with
      | zero => simp at ha
      | succ k' =>
        simp only [List.length_cons] at ha hb
        simp only [vecAdd]
        rw [Int.add_comm x y, ih ys k' (by omega) (by omega)]

theorem vecAdd_assoc (a b c : List Int) (K : Nat) (ha : a.length = K) (hb : b.length = K) (hc : c.length = K) :
    vecAdd (vecAdd a b) c = vecAdd a (vecAdd b c) := by
  induction a generalizing b c K with
  | nil =>
    cases b with
    | nil => cases c with
      | nil => rfl
      | cons _ _ => simp at ha hc; omega
    | cons _ _ => simp at ha hb; omega
  | cons x xs ih =>
    cases b with
    | nil => simp at ha hb; omega
    | cons y ys =>
      cases c with
      | nil => simp at ha hc; omega
      | cons z zs =>
        cases K with
        | zero => simp at ha
        | succ k' =>
          simp only [List.length_cons] at ha hb hc
          simp only [vecAdd]
          rw [Int.add_assoc, ih ys zs k' (by omega) (by omega) (by omega)]

theorem vecAdd_zero_right (a : List Int) (K : Nat) (ha : a.length = K) :
    vecAdd a (zeroVec K) = a := by
  induction a generalizing K with
  | nil =>
    cases K with
    | zero => rfl
    | succ _ => simp only [List.length_nil] at ha; cases ha
  | cons x xs ih =>
    cases K with
    | zero => simp only [List.length_cons] at ha; cases ha
    | succ k' =>
      simp only [List.length_cons] at ha
      simp only [zeroVec, vecAdd]
      rw [ih k' (by omega), Int.add_zero]

theorem vecAdd_zeroVec_self (K : Nat) :
    vecAdd (zeroVec K) (zeroVec K) = zeroVec K :=
  vecAdd_zero_right (zeroVec K) K (zeroVec_length K)

theorem scaleVec_vecAdd (c : Int) (a b : List Int) (ha : a.length = b.length) :
    scaleVec c (vecAdd a b) = vecAdd (scaleVec c a) (scaleVec c b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp only [List.length_nil, List.length_cons] at ha; cases ha
  | cons x xs ih =>
    cases b with
    | nil => simp only [List.length_cons, List.length_nil] at ha; cases ha
    | cons y ys =>
      simp only [List.length_cons] at ha
      simp only [vecAdd, scaleVec]
      rw [Int.mul_add, ih ys (by omega)]

theorem scaleVec_scaleVec (c d : Int) (a : List Int) :
    scaleVec c (scaleVec d a) = scaleVec (c * d) a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [scaleVec] at ih ⊢
    rw [← Int.mul_assoc, ih]

theorem scaleVec_zeroVec (c : Int) (K : Nat) :
    scaleVec c (zeroVec K) = zeroVec K := by
  induction K with
  | zero => rfl
  | succ k' ih =>
    simp only [zeroVec, scaleVec]
    rw [Int.mul_zero, ih]

theorem scaleVec_add_left (x y : Int) (r : List Int) :
    scaleVec (x + y) r = vecAdd (scaleVec x r) (scaleVec y r) := by
  induction r with
  | nil => rfl
  | cons v vs ih =>
    simp only [scaleVec, vecAdd]
    rw [Int.add_mul, ih]

theorem matVecLeftK_zeroVec (K : Nat) (z : List Int) (H : List (List Int))
    (hz : z = zeroVec H.length) (hH : ∀ r ∈ H, r.length = K) :
    matVecLeftK K z H = zeroVec K := by
  subst hz
  induction H with
  | nil => simp [zeroVec, matVecLeftK]
  | cons r rs ih =>
    have hr : r.length = K := hH r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, r'.length = K := fun r' hr' => hH r' (List.mem_cons_of_mem r hr')
    simp only [List.length_cons, zeroVec, matVecLeftK]
    rw [scaleVec_zero r, hr, ih hrs]
    exact vecAdd_zeroVec_self K

theorem matVecLeftK_vecAdd (K : Nat) (a b : List Int) (H : List (List Int))
    (ha : a.length = H.length) (hb : b.length = H.length) (hH : ∀ r ∈ H, r.length = K) :
    matVecLeftK K (vecAdd a b) H = vecAdd (matVecLeftK K a H) (matVecLeftK K b H) := by
  induction a generalizing b H with
  | nil =>
    cases H with
    | nil =>
      cases b with
      | nil => simp [matVecLeftK, vecAdd_zeroVec_self]
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hb; cases hb
    | cons _ _ => simp only [List.length_nil, List.length_cons] at ha; cases ha
  | cons x xs ih =>
    cases b with
    | nil =>
      cases H with
      | nil => simp only [List.length_nil, List.length_cons] at ha; cases ha
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hb; cases hb
    | cons y ys =>
      cases H with
      | nil => simp only [List.length_nil, List.length_cons] at ha; cases ha
      | cons r rs =>
        simp only [List.length_cons] at ha hb
        have hr : r.length = K := hH r List.mem_cons_self
        have hrs : ∀ r' ∈ rs, r'.length = K := fun r' hr' => hH r' (List.mem_cons_of_mem r hr')
        simp only [vecAdd, matVecLeftK]
        rw [ih ys rs (by omega) (by omega) hrs, scaleVec_add_left]
        have hlen_x : (scaleVec x r).length = K := by rw [scaleVec_length, hr]
        have hlen_y : (scaleVec y r).length = K := by rw [scaleVec_length, hr]
        have hlen_A : (matVecLeftK K xs rs).length = K := matVecLeftK_length K xs rs hrs
        have hlen_B : (matVecLeftK K ys rs).length = K := matVecLeftK_length K ys rs hrs
        have h1 : vecAdd (vecAdd (scaleVec x r) (scaleVec y r)) (vecAdd (matVecLeftK K xs rs) (matVecLeftK K ys rs)) =
            vecAdd (scaleVec x r) (vecAdd (scaleVec y r) (vecAdd (matVecLeftK K xs rs) (matVecLeftK K ys rs))) :=
          vecAdd_assoc _ _ _ K hlen_x hlen_y (vecAdd_length _ _ K hlen_A hlen_B)
        have h2 : vecAdd (vecAdd (scaleVec x r) (matVecLeftK K xs rs)) (vecAdd (scaleVec y r) (matVecLeftK K ys rs)) =
            vecAdd (scaleVec x r) (vecAdd (matVecLeftK K xs rs) (vecAdd (scaleVec y r) (matVecLeftK K ys rs))) :=
          vecAdd_assoc _ _ _ K hlen_x hlen_A (vecAdd_length _ _ K hlen_y hlen_B)
        have h3 : vecAdd (scaleVec y r) (vecAdd (matVecLeftK K xs rs) (matVecLeftK K ys rs)) =
            vecAdd (matVecLeftK K xs rs) (vecAdd (scaleVec y r) (matVecLeftK K ys rs)) := by
          rw [← vecAdd_assoc (scaleVec y r) (matVecLeftK K xs rs) (matVecLeftK K ys rs) K hlen_y hlen_A hlen_B]
          rw [vecAdd_comm (scaleVec y r) (matVecLeftK K xs rs) K hlen_y hlen_A]
          rw [vecAdd_assoc (matVecLeftK K xs rs) (scaleVec y r) (matVecLeftK K ys rs) K hlen_A hlen_y hlen_B]
        rw [h1, h2, h3]

theorem matVecLeftK_scaleVec (K : Nat) (c : Int) (a : List Int) (H : List (List Int))
    (hH : ∀ r ∈ H, r.length = K) :
    matVecLeftK K (scaleVec c a) H = scaleVec c (matVecLeftK K a H) := by
  induction a generalizing H with
  | nil =>
    simp [scaleVec, matVecLeftK]
    exact (scaleVec_zeroVec c K).symm
  | cons x xs ih =>
    cases H with
    | nil =>
      simp [scaleVec, matVecLeftK]
      exact (scaleVec_zeroVec c K).symm
    | cons r rs =>
      have hr : r.length = K := hH r List.mem_cons_self
      have hrs : ∀ r' ∈ rs, r'.length = K := fun r' hr' => hH r' (List.mem_cons_of_mem r hr')
      simp only [scaleVec, matVecLeftK]
      have hsc_x : (scaleVec x r).length = K := by rw [scaleVec_length, hr]
      have htl : (matVecLeftK K xs rs).length = K := matVecLeftK_length K xs rs hrs
      rw [scaleVec_vecAdd c (scaleVec x r) (matVecLeftK K xs rs) (by omega)]
      rw [ih rs hrs, scaleVec_scaleVec]

theorem basis_equiv_sound (K : Nat) (Gens H C : List (List Int))
    (hH : ∀ r ∈ H, r.length = K)
    (hC : ∀ r ∈ C, r.length = H.length)
    (hG : Gens = C.map (fun crow => matVecLeftK K crow H)) :
    ∀ (coeffs : List Int), coeffs.length = Gens.length →
      ∃ (z : List Int), z.length = H.length ∧ matVecLeftK K coeffs Gens = matVecLeftK K z H := by
  intro coeffs hlen
  refine ⟨matVecLeftK H.length coeffs C, matVecLeftK_length H.length coeffs C hC, ?_⟩
  subst hG
  induction coeffs generalizing C with
  | nil =>
    simp only [matVecLeftK]
    exact (matVecLeftK_zeroVec K (zeroVec H.length) H rfl hH).symm
  | cons x xs ih =>
    cases C with
    | nil => simp only [List.length_cons, List.length_nil, List.map_nil] at hlen; cases hlen
    | cons crow cs =>
      simp only [List.length_cons, List.length_map] at hlen
      simp only [List.map_cons, matVecLeftK]
      have hcrow : crow.length = H.length := hC crow List.mem_cons_self
      have hcs : ∀ r' ∈ cs, r'.length = H.length := fun r' hr' => hC r' (List.mem_cons_of_mem crow hr')
      have hlen_sub : xs.length = (cs.map (fun crow => matVecLeftK K crow H)).length := by
        simp only [List.length_map]; omega
      rw [ih cs hcs hlen_sub]
      have hlen1 : (scaleVec x crow).length = H.length := by rw [scaleVec_length, hcrow]
      have hlen2 : (matVecLeftK H.length xs cs).length = H.length := matVecLeftK_length H.length xs cs hcs
      rw [matVecLeftK_vecAdd K (scaleVec x crow) (matVecLeftK H.length xs cs) H hlen1 hlen2 hH]
      rw [matVecLeftK_scaleVec K x crow H hH]

/-! =========================================================================
    Farkas Branch-and-Bound Tree Checker & Soundness Theorem
    ========================================================================= -/

inductive FarkasTree where
  | branch (varIdx : Nat) (floorVal : Int) (left right : FarkasTree) : FarkasTree
  | leaf (D : Int) (pi alpha beta : List Int) : FarkasTree
  deriving Repr

def optAt : Nat → List (Option Int) → Option Int
  | _, [] => none
  | 0, x :: _ => x
  | n + 1, _ :: xs => optAt n xs

def updateAt {α : Type} : Nat → α → List α → List α
  | _, _, [] => []
  | 0, v, _ :: xs => v :: xs
  | n + 1, v, x :: xs => x :: updateAt n v xs

theorem updateAt_length {α : Type} (idx : Nat) (v : α) (xs : List α) :
    (updateAt idx v xs).length = xs.length := by
  induction xs generalizing idx with
  | nil => cases idx <;> rfl
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ idx' => simp [updateAt, ih]

theorem optAt_updateAt_same (xs : List (Option Int)) (idx : Nat) (v : Option Int) (hidx : idx < xs.length) :
    optAt idx (updateAt idx v xs) = v := by
  induction xs generalizing idx with
  | nil => simp only [List.length_nil] at hidx; cases hidx
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ idx' =>
      simp only [List.length_cons] at hidx
      exact ih idx' (by omega)

theorem optAt_updateAt_ne (xs : List (Option Int)) (idx i : Nat) (v : Option Int) (hne : i ≠ idx) :
    optAt i (updateAt idx v xs) = optAt i xs := by
  induction xs generalizing idx i with
  | nil => cases idx <;> rfl
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases i with
      | zero => exact False.elim (hne rfl)
      | succ i' => rfl
    | succ idx' =>
      cases i with
      | zero => rfl
      | succ i' => exact ih idx' i' (fun h => hne (congrArg Nat.succ h))

def checkBoundAlpha : List Int → List (Option Int) → Bool
  | [], [] => true
  | a :: as, u :: us =>
    ((a == 0) || (a ≥ 0 && u.isSome)) && checkBoundAlpha as us
  | _, _ => false

def dotBound : List Int → List (Option Int) → Int
  | a :: as, (some b) :: bs => a * b + dotBound as bs
  | _ :: as, none :: bs => dotBound as bs
  | _, _ => 0

def checkLeaf (H : List (List Int)) (target : List Int) (cutoff : Int)
    (up lo : List (Option Int)) (D : Int) (pi alpha beta : List Int) : Bool :=
  (D > 0) &&
  (pi.length == target.length) &&
  (alpha.length == H.length) &&
  (beta.length == H.length) &&
  (up.length == H.length) &&
  (lo.length == H.length) &&
  (pi.all (fun p => (-D ≤ p) && (p ≤ D))) &&
  checkBoundAlpha alpha up &&
  checkBoundAlpha beta lo &&
  (H.map (fun row => dotProd row pi) == vecSub alpha beta) &&
  (dotProd pi target - dotBound alpha up + dotBound beta lo > cutoff * D)

def checkFarkasAux (H : List (List Int)) (target : List Int) (cutoff : Int)
    (up lo : List (Option Int)) : FarkasTree → Bool
  | .branch idx fl left right =>
    (idx < H.length) &&
    let upL := match optAt idx up with
      | some old => updateAt idx (some (if fl ≤ old then fl else old)) up
      | none => updateAt idx (some fl) up
    let loR := match optAt idx lo with
      | some old => updateAt idx (some (if old ≤ fl + 1 then fl + 1 else old)) lo
      | none => updateAt idx (some (fl + 1)) lo
    checkFarkasAux H target cutoff upL lo left &&
    checkFarkasAux H target cutoff up loR right
  | .leaf D pi alpha beta =>
    checkLeaf H target cutoff up lo D pi alpha beta

def checkFarkasTree (H : List (List Int)) (target : List Int) (cutoff : Int) (t : FarkasTree) : Bool :=
  H.all (fun row => row.length == target.length) &&
  checkFarkasAux H target cutoff (List.replicate H.length none) (List.replicate H.length none) t

def SatisfiesUpper (z : List Int) (up : List (Option Int)) : Prop :=
  ∀ (i : Nat) (u : Int), optAt i up = some u → z.getD i 0 ≤ u

def SatisfiesLower (z : List Int) (lo : List (Option Int)) : Prop :=
  ∀ (i : Nat) (l : Int), optAt i lo = some l → l ≤ z.getD i 0

theorem optAt_replicate_none (n i : Nat) :
    optAt i (List.replicate n none) = none := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n' ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

theorem satisfiesUpper_replicate_none (z : List Int) (n : Nat) :
    SatisfiesUpper z (List.replicate n none) := by
  intro i u h
  rw [optAt_replicate_none] at h
  cases h

theorem satisfiesLower_replicate_none (z : List Int) (n : Nat) :
    SatisfiesLower z (List.replicate n none) := by
  intro i l h
  rw [optAt_replicate_none] at h
  cases h

theorem dotProd_le_dotBound_upper (z alpha : List Int) (up : List (Option Int))
    (hck : checkBoundAlpha alpha up = true)
    (hl1 : alpha.length = z.length) (hl2 : up.length = z.length)
    (hsat : SatisfiesUpper z up) :
    dotProd z alpha ≤ dotBound alpha up := by
  induction z generalizing alpha up with
  | nil =>
    cases alpha with
    | nil =>
      cases up with
      | nil => simp [dotProd, dotBound]
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hl2; cases hl2
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hl1; cases hl1
  | cons c cs ih =>
    cases alpha with
    | nil => simp only [List.length_nil, List.length_cons] at hl1; cases hl1
    | cons a as =>
      cases up with
      | nil => simp only [List.length_nil, List.length_cons] at hl2; cases hl2
      | cons u us =>
        simp only [List.length_cons] at hl1 hl2
        simp only [checkBoundAlpha, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
        have hsub : SatisfiesUpper cs us := fun i val hi => hsat (i + 1) val hi
        have hih := ih as us hck.2 (by omega) (by omega) hsub
        simp only [dotProd]
        rcases hck.1 with ha0 | ⟨ha_nn, hu_some⟩
        · subst ha0
          cases u with
          | none => simp [dotBound]; omega
          | some b => simp [dotBound]; omega
        · cases u with
          | none => simp only [Option.isSome_none, Bool.false_eq_true] at hu_some
          | some b =>
            have hcb : c ≤ b := hsat 0 b rfl
            have hm := Int.mul_le_mul_of_nonneg_right hcb ha_nn
            have hm' : c * a ≤ a * b := by rw [Int.mul_comm a b]; exact hm
            simp only [dotBound]
            omega

theorem dotBound_le_dotProd_lower (z beta : List Int) (lo : List (Option Int))
    (hck : checkBoundAlpha beta lo = true)
    (hl1 : beta.length = z.length) (hl2 : lo.length = z.length)
    (hsat : SatisfiesLower z lo) :
    dotBound beta lo ≤ dotProd z beta := by
  induction z generalizing beta lo with
  | nil =>
    cases beta with
    | nil =>
      cases lo with
      | nil => simp [dotProd, dotBound]
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hl2; cases hl2
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hl1; cases hl1
  | cons c cs ih =>
    cases beta with
    | nil => simp only [List.length_nil, List.length_cons] at hl1; cases hl1
    | cons b bs =>
      cases lo with
      | nil => simp only [List.length_nil, List.length_cons] at hl2; cases hl2
      | cons l ls =>
        simp only [List.length_cons] at hl1 hl2
        simp only [checkBoundAlpha, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
        have hsub : SatisfiesLower cs ls := fun i val hi => hsat (i + 1) val hi
        have hih := ih bs ls hck.2 (by omega) (by omega) hsub
        simp only [dotProd]
        rcases hck.1 with hb0 | ⟨hb_nn, hl_some⟩
        · subst hb0
          cases l with
          | none => simp [dotBound]; omega
          | some bv => simp [dotBound]; omega
        · cases l with
          | none => simp only [Option.isSome_none, Bool.false_eq_true] at hl_some
          | some bv =>
            have hbc : bv ≤ c := hsat 0 bv rfl
            have hm := Int.mul_le_mul_of_nonneg_right hbc hb_nn
            have hm' : b * bv ≤ c * b := by rw [Int.mul_comm b bv]; exact hm
            simp only [dotBound]
            omega

theorem checkLeaf_sound (H : List (List Int)) (target : List Int) (cutoff : Int)
    (up lo : List (Option Int)) (D : Int) (pi alpha beta : List Int)
    (hH : ∀ r ∈ H, r.length = target.length)
    (hck : checkLeaf H target cutoff up lo D pi alpha beta = true) :
    ∀ (z : List Int), z.length = H.length → SatisfiesUpper z up → SatisfiesLower z lo →
      l1Norm (vecSub target (matVecLeftK target.length z H)) ≥ cutoff + 1 := by
  intro z hz hup hlo
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hpi_len⟩, ha_len⟩, hb_len⟩, hu_len⟩, hl_len⟩, hpi_bnd⟩, hck_a⟩, hck_b⟩, hHpi⟩, hobj⟩
  have hpi_b : ∀ p ∈ pi, -D ≤ p ∧ p ≤ D := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpi_bnd
    exact hpi_bnd
  have hH_pi_len : ∀ r ∈ H, r.length = pi.length := fun r hr => by rw [hpi_len]; exact hH r hr
  have hv_len : (matVecLeftK target.length z H).length = target.length :=
    matVecLeftK_length target.length z H hH
  have h1 := dotProd_le_scale_l1Norm D (by omega) pi (vecSub target (matVecLeftK target.length z H)) hpi_b
  have h2 : dotProd pi (vecSub target (matVecLeftK target.length z H)) =
      dotProd pi target - dotProd pi (matVecLeftK pi.length z H) := by
    have hsub := dotProd_vecSub pi target (matVecLeftK target.length z H) (by omega) (by rw [hv_len, hpi_len])
    rw [hpi_len]
    exact hsub
  have h3 : dotProd pi (matVecLeftK pi.length z H) = dotProd z (vecSub alpha beta) := by
    rw [dotProd_pi_matVecLeftK pi z H hH_pi_len hz, hHpi]
  have h4 : dotProd z (vecSub alpha beta) = dotProd z alpha - dotProd z beta :=
    dotProd_vecSub z alpha beta (by omega) (by omega)
  have h5 := dotProd_le_dotBound_upper z alpha up hck_a (by omega) (by omega) hup
  have h6 := dotBound_le_dotProd_lower z beta lo hck_b (by omega) (by omega) hlo
  have hcomb : D * l1Norm (vecSub target (matVecLeftK target.length z H)) > cutoff * D := by omega
  if hres : l1Norm (vecSub target (matVecLeftK target.length z H)) ≥ cutoff + 1 then
    exact hres
  else
    have hbad : l1Norm (vecSub target (matVecLeftK target.length z H)) ≤ cutoff := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hbad (by omega : 0 ≤ D)
    rw [Int.mul_comm D cutoff] at hmul
    omega

theorem tightenUpper_length (up : List (Option Int)) (idx : Nat) (fl : Int) :
    (match optAt idx up with
      | some old => updateAt idx (some (if fl ≤ old then fl else old)) up
      | none => updateAt idx (some fl) up).length = up.length := by
  cases optAt idx up <;> exact updateAt_length idx _ up

theorem tightenLower_length (lo : List (Option Int)) (idx : Nat) (fl : Int) :
    (match optAt idx lo with
      | some old => updateAt idx (some (if old ≤ fl + 1 then fl + 1 else old)) lo
      | none => updateAt idx (some (fl + 1)) lo).length = lo.length := by
  cases optAt idx lo <;> exact updateAt_length idx _ lo

theorem satisfiesUpper_tighten (z : List Int) (up : List (Option Int)) (idx : Nat) (fl : Int)
    (hidx : idx < up.length) (hsat : SatisfiesUpper z up) (hle : z.getD idx 0 ≤ fl) :
    SatisfiesUpper z (match optAt idx up with
      | some old => updateAt idx (some (if fl ≤ old then fl else old)) up
      | none => updateAt idx (some fl) up) := by
  intro i u hi
  cases hget : optAt idx up with
  | none =>
    simp only [hget] at hi
    if hieq : i = idx then
      subst hieq
      rw [optAt_updateAt_same up i (some fl) hidx] at hi
      injection hi with hu
      subst hu; exact hle
    else
      rw [optAt_updateAt_ne up idx i (some fl) hieq] at hi
      exact hsat i u hi
  | some old =>
    simp only [hget] at hi
    if hieq : i = idx then
      have hcold : z.getD idx 0 ≤ old := hsat idx old hget
      subst hieq
      rw [optAt_updateAt_same up i (some (if fl ≤ old then fl else old)) hidx] at hi
      injection hi with hu
      subst hu
      if hfold : fl ≤ old then
        simp only [hfold, ↓reduceIte]
        exact hle
      else
        simp only [hfold, ↓reduceIte]
        exact hcold
    else
      rw [optAt_updateAt_ne up idx i (some (if fl ≤ old then fl else old)) hieq] at hi
      exact hsat i u hi

theorem satisfiesLower_tighten (z : List Int) (lo : List (Option Int)) (idx : Nat) (fl : Int)
    (hidx : idx < lo.length) (hsat : SatisfiesLower z lo) (hge : fl + 1 ≤ z.getD idx 0) :
    SatisfiesLower z (match optAt idx lo with
      | some old => updateAt idx (some (if old ≤ fl + 1 then fl + 1 else old)) lo
      | none => updateAt idx (some (fl + 1)) lo) := by
  intro i l hi
  cases hget : optAt idx lo with
  | none =>
    simp only [hget] at hi
    if hieq : i = idx then
      subst hieq
      rw [optAt_updateAt_same lo i (some (fl + 1)) hidx] at hi
      injection hi with hl
      subst hl; exact hge
    else
      rw [optAt_updateAt_ne lo idx i (some (fl + 1)) hieq] at hi
      exact hsat i l hi
  | some old =>
    simp only [hget] at hi
    if hieq : i = idx then
      have hcold : old ≤ z.getD idx 0 := hsat idx old hget
      subst hieq
      rw [optAt_updateAt_same lo i (some (if old ≤ fl + 1 then fl + 1 else old)) hidx] at hi
      injection hi with hl
      subst hl
      if hfold : old ≤ fl + 1 then
        simp only [hfold, ↓reduceIte]
        exact hge
      else
        simp only [hfold, ↓reduceIte]
        exact hcold
    else
      rw [optAt_updateAt_ne lo idx i (some (if old ≤ fl + 1 then fl + 1 else old)) hieq] at hi
      exact hsat i l hi

theorem checkFarkasAux_sound (H : List (List Int)) (target : List Int) (cutoff : Int)
    (up lo : List (Option Int)) (t : FarkasTree)
    (hH : ∀ r ∈ H, r.length = target.length)
    (hup : up.length = H.length) (hlo : lo.length = H.length)
    (hck : checkFarkasAux H target cutoff up lo t = true) :
    ∀ (z : List Int), z.length = H.length → SatisfiesUpper z up → SatisfiesLower z lo →
      l1Norm (vecSub target (matVecLeftK target.length z H)) ≥ cutoff + 1 := by
  induction t generalizing up lo with
  | leaf D pi alpha beta =>
    exact checkLeaf_sound H target cutoff up lo D pi alpha beta hH hck
  | branch idx fl left right ihl ihr =>
    intro z hz hup_sat hlo_sat
    simp only [checkFarkasAux, Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with ⟨hidx, hck_l, hck_r⟩
    if hle : z.getD idx 0 ≤ fl then
      exact ihl _ lo (by rw [tightenUpper_length, hup]) hlo hck_l z hz
        (satisfiesUpper_tighten z up idx fl (by omega) hup_sat hle) hlo_sat
    else
      have hge : fl + 1 ≤ z.getD idx 0 := by omega
      exact ihr up _ hup (by rw [tightenLower_length, hlo]) hck_r z hz hup_sat
        (satisfiesLower_tighten z lo idx fl (by omega) hlo_sat hge)

theorem farkas_tree_sound (H : List (List Int)) (target : List Int) (cutoff : Int) (t : FarkasTree)
    (hck : checkFarkasTree H target cutoff t = true) :
    ∀ (z : List Int), z.length = H.length →
      l1Norm (vecSub target (matVecLeftK target.length z H)) ≥ cutoff + 1 := by
  intro z hz
  simp only [checkFarkasTree, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hck
  exact checkFarkasAux_sound H target cutoff (List.replicate H.length none) (List.replicate H.length none) t
    hck.1 List.length_replicate List.length_replicate hck.2
    z hz (satisfiesUpper_replicate_none z H.length) (satisfiesLower_replicate_none z H.length)

theorem gens_farkas_lower_bound (K : Nat) (Gens H C : List (List Int))
    (target : List Int) (cutoff : Int) (t : FarkasTree)
    (htlen : target.length = K)
    (hH : H.all (fun row => row.length == K) = true)
    (hC : C.all (fun row => row.length == H.length) = true)
    (hG : (Gens == C.map (fun crow => matVecLeftK K crow H)) = true)
    (hft : checkFarkasTree H target cutoff t = true) :
    ∀ (coeffs : List Int), coeffs.length = Gens.length →
      l1Norm (vecSub target (matVecLeftK K coeffs Gens)) ≥ cutoff + 1 := by
  intro coeffs hlen
  have hH' : ∀ r ∈ H, r.length = K := by
    intro r hr; simp only [List.all_eq_true, beq_iff_eq] at hH; exact hH r hr
  have hC' : ∀ r ∈ C, r.length = H.length := by
    intro r hr; simp only [List.all_eq_true, beq_iff_eq] at hC; exact hC r hr
  have hG' : Gens = C.map (fun crow => matVecLeftK K crow H) := beq_iff_eq.mp hG
  rcases basis_equiv_sound K Gens H C hH' hC' hG' coeffs hlen with ⟨z, hz, heq⟩
  rw [heq, ← htlen]
  exact farkas_tree_sound H target cutoff t hft z hz


/-! =========================================================================
    PART 2: Sparse Vector, Sparse Basis, & Sparse Farkas Tree Soundness Bridge
    ========================================================================= -/

def addAtK : Nat → Int → List Int → List Int
  | _, _, [] => []
  | 0, w, x :: xs => (x + w) :: xs
  | n + 1, w, x :: xs => x :: addAtK n w xs

theorem addAtK_length (k : Nat) (w : Int) (xs : List Int) :
    (addAtK k w xs).length = xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [addAtK, ih]

theorem addAtK_zero (k : Nat) (xs : List Int) : addAtK k 0 xs = xs := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp [addAtK, Int.add_zero]
    | succ k' => simp [addAtK, ih]

theorem addAtK_add (k : Nat) (w1 w2 : Int) (xs : List Int) :
    addAtK k w1 (addAtK k w2 xs) = addAtK k (w2 + w1) xs := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp [addAtK, Int.add_assoc]
    | succ k' => simp [addAtK, ih]

theorem addAtK_comm (k1 k2 : Nat) (w1 w2 : Int) (xs : List Int) :
    addAtK k1 w1 (addAtK k2 w2 xs) = addAtK k2 w2 (addAtK k1 w1 xs) := by
  induction xs generalizing k1 k2 with
  | nil => cases k1 <;> cases k2 <;> rfl
  | cons x xs ih =>
    cases k1 with
    | zero =>
      cases k2 with
      | zero =>
        simp only [addAtK]
        rw [Int.add_assoc, Int.add_comm w2 w1, ← Int.add_assoc]
      | succ _ => rfl
    | succ k1' =>
      cases k2 with
      | zero => rfl
      | succ k2' =>
        simp only [addAtK]
        exact congrArg (List.cons x) (ih k1' k2')

def applyPairs (acc : List Int) (sp : List (Nat × Int)) : List Int :=
  sp.foldl (fun a p => addAtK p.1 p.2 a) acc

def toDenseK (K : Nat) (sp : List (Nat × Int)) : List Int :=
  applyPairs (zeroVec K) sp

theorem applyPairs_length (acc : List Int) (sp : List (Nat × Int)) :
    (applyPairs acc sp).length = acc.length := by
  induction sp generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyPairs, List.foldl_cons] at ih ⊢
    rw [ih, addAtK_length]

theorem toDenseK_length (K : Nat) (sp : List (Nat × Int)) :
    (toDenseK K sp).length = K := by
  unfold toDenseK
  rw [applyPairs_length, zeroVec_length]

theorem applyPairs_addAtK_comm (k : Nat) (v : Int) (acc : List Int) (ps : List (Nat × Int)) :
    applyPairs (addAtK k v acc) ps = addAtK k v (applyPairs acc ps) := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    change applyPairs (addAtK p.1 p.2 (addAtK k v acc)) ps = addAtK k v (applyPairs (addAtK p.1 p.2 acc) ps)
    rw [addAtK_comm p.1 k p.2 v acc]
    exact ih (addAtK p.1 p.2 acc)

theorem applyPairs_cons (acc : List Int) (p : Nat × Int) (ps : List (Nat × Int)) :
    applyPairs acc (p :: ps) = addAtK p.1 p.2 (applyPairs acc ps) := by
  change applyPairs (addAtK p.1 p.2 acc) ps = addAtK p.1 p.2 (applyPairs acc ps)
  exact applyPairs_addAtK_comm p.1 p.2 acc ps

theorem applyPairs_append (acc : List Int) (a b : List (Nat × Int)) :
    applyPairs acc (a ++ b) = applyPairs (applyPairs acc a) b := by
  induction a generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    change applyPairs (addAtK p.1 p.2 acc) (ps ++ b) = applyPairs (applyPairs (addAtK p.1 p.2 acc) ps) b
    exact ih (addAtK p.1 p.2 acc)

def canonInsert (k : Nat) (v : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if v == 0 then [] else [(k, v)]
  | (i, w) :: rest =>
    if k < i then if v == 0 then (i, w) :: rest else (k, v) :: (i, w) :: rest
    else if k == i then let nv := w + v; if nv == 0 then rest else (i, nv) :: rest
    else (i, w) :: canonInsert k v rest

theorem applyPairs_canonInsert (k : Nat) (v : Int) (xs : List (Nat × Int)) (acc : List Int) :
    applyPairs acc (canonInsert k v xs) = addAtK k v (applyPairs acc xs) := by
  induction xs generalizing acc with
  | nil =>
    unfold canonInsert
    if hv : v = 0 then
      have hvb : (v == 0) = true := beq_iff_eq.mpr hv
      subst hv
      simp only [hvb, ↓reduceIte, addAtK_zero]
    else
      have hbeq : (v == 0) = false := beq_false_of_ne hv
      simp only [hbeq, ↓reduceIte, Bool.false_eq_true]
      rfl
  | cons p ps ih =>
    rcases p with ⟨i, w⟩
    unfold canonInsert
    if hlt : k < i then
      simp only [hlt, ↓reduceIte]
      if hv : v = 0 then
        have hvb : (v == 0) = true := beq_iff_eq.mpr hv
        subst hv
        simp only [hvb, ↓reduceIte, addAtK_zero]
      else
        have hbeq : (v == 0) = false := beq_false_of_ne hv
        simp only [hbeq, ↓reduceIte, Bool.false_eq_true]
        rw [applyPairs_cons]
    else
      simp only [hlt, ↓reduceIte]
      if heq : k = i then
        subst heq
        have hbeq : (k == k) = true := beq_iff_eq.mpr rfl
        simp only [hbeq, ↓reduceIte]
        if hzero : w + v = 0 then
          have hzb : (w + v == 0) = true := beq_iff_eq.mpr hzero
          simp only [hzb, ↓reduceIte]
          rw [applyPairs_cons, addAtK_add, hzero, addAtK_zero]
        else
          have hzb : (w + v == 0) = false := beq_false_of_ne hzero
          simp only [hzb, ↓reduceIte, Bool.false_eq_true]
          rw [applyPairs_cons, applyPairs_cons, addAtK_add]
      else
        have hne : (k == i) = false := beq_false_of_ne heq
        simp only [hne, ↓reduceIte, Bool.false_eq_true]
        rw [applyPairs_cons, applyPairs_cons, ih acc, addAtK_comm]

theorem addAtK_vecAdd (k : Nat) (v : Int) (a b : List Int) (hab : a.length = b.length) :
    vecAdd (addAtK k v a) b = addAtK k v (vecAdd a b) := by
  induction a generalizing k b with
  | nil =>
    cases b with
    | nil => cases k <;> rfl
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hab; cases hab
  | cons x xs ih =>
    cases b with
    | nil => simp only [List.length_nil, List.length_cons] at hab; cases hab
    | cons y ys =>
      simp only [List.length_cons] at hab
      cases k with
      | zero =>
        simp only [addAtK, vecAdd]
        rw [Int.add_assoc, Int.add_comm v y, ← Int.add_assoc]
      | succ k' =>
        simp only [addAtK, vecAdd]
        rw [ih k' ys (by omega)]

theorem scaleVec_addAtK (c : Int) (k : Nat) (w : Int) (a : List Int) :
    scaleVec c (addAtK k w a) = addAtK k (c * w) (scaleVec c a) := by
  induction a generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [addAtK, scaleVec]
      rw [Int.mul_add]
    | succ k' =>
      simp only [addAtK, scaleVec]
      rw [ih k']

theorem applyPairs_vecAdd (K : Nat) (sp : List (Nat × Int)) (acc : List Int) (hacc : acc.length = K) :
    applyPairs acc sp = vecAdd (toDenseK K sp) acc := by
  induction sp generalizing acc with
  | nil =>
    unfold toDenseK
    change acc = vecAdd (zeroVec K) acc
    rw [vecAdd_comm (zeroVec K) acc K (zeroVec_length K) hacc, vecAdd_zero_right acc K hacc]
  | cons p ps ih =>
    rw [applyPairs_cons]
    change addAtK p.1 p.2 (applyPairs acc ps) = vecAdd (applyPairs (zeroVec K) (p :: ps)) acc
    rw [applyPairs_cons (zeroVec K) p ps]
    have htd : (toDenseK K ps).length = K := toDenseK_length K ps
    change addAtK p.1 p.2 (applyPairs acc ps) = vecAdd (addAtK p.1 p.2 (toDenseK K ps)) acc
    rw [ih acc hacc, addAtK_vecAdd p.1 p.2 (toDenseK K ps) acc (by omega)]

def addScaledPairs (c : Int) (row acc : List (Nat × Int)) : List (Nat × Int) :=
  row.foldl (fun a (i, w) => canonInsert i (c * w) a) acc

theorem toDenseK_addScaledPairs (K : Nat) (c : Int) (row acc : List (Nat × Int)) :
    toDenseK K (addScaledPairs c row acc) = vecAdd (scaleVec c (toDenseK K row)) (toDenseK K acc) := by
  induction row generalizing acc with
  | nil =>
    change toDenseK K acc = vecAdd (scaleVec c (zeroVec K)) (toDenseK K acc)
    have hlen : (toDenseK K acc).length = K := toDenseK_length K acc
    rw [scaleVec_zeroVec, vecAdd_comm (zeroVec K) (toDenseK K acc) K (zeroVec_length K) hlen,
      vecAdd_zero_right (toDenseK K acc) K hlen]
  | cons p ps ih =>
    rcases p with ⟨i, w⟩
    have h1 := ih (canonInsert i (c * w) acc)
    change toDenseK K (addScaledPairs c ps (canonInsert i (c * w) acc)) = _ at h1
    change toDenseK K (addScaledPairs c ps (canonInsert i (c * w) acc)) = _
    rw [h1]
    have hap : (toDenseK K acc).length = K := toDenseK_length K acc
    have hps : (toDenseK K ps).length = K := toDenseK_length K ps
    have hsc_ps : (scaleVec c (toDenseK K ps)).length = K := by rw [scaleVec_length, hps]
    have hcn : toDenseK K (canonInsert i (c * w) acc) = addAtK i (c * w) (toDenseK K acc) :=
      applyPairs_canonInsert i (c * w) acc (zeroVec K)
    rw [hcn]
    have hcons : toDenseK K ((i, w) :: ps) = addAtK i w (toDenseK K ps) :=
      applyPairs_cons (zeroVec K) (i, w) ps
    rw [hcons, scaleVec_addAtK c i w (toDenseK K ps)]
    rw [addAtK_vecAdd i (c * w) (scaleVec c (toDenseK K ps)) (toDenseK K acc) (by omega)]
    rw [vecAdd_comm (scaleVec c (toDenseK K ps)) (addAtK i (c * w) (toDenseK K acc)) K hsc_ps (by rw [addAtK_length, hap])]
    rw [addAtK_vecAdd i (c * w) (toDenseK K acc) (scaleVec c (toDenseK K ps)) (by omega)]
    rw [vecAdd_comm (toDenseK K acc) (scaleVec c (toDenseK K ps)) K hap hsc_ps]

def unitVec : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | n + 1, 0, c => c :: zeroVec n
  | n + 1, idx + 1, c => 0 :: unitVec n idx c

theorem unitVec_length (n idx : Nat) (c : Int) : (unitVec n idx c).length = n := by
  induction n generalizing idx with
  | zero => rfl
  | succ n' ih =>
    cases idx with
    | zero => simp [unitVec, zeroVec_length]
    | succ idx' => simp [unitVec, ih]

theorem getD_length_eq (K : Nat) (xs : List (List Int)) (idx : Nat)
    (hxs : ∀ r ∈ xs, r.length = K) : (xs.getD idx (zeroVec K)).length = K := by
  induction xs generalizing idx with
  | nil => exact zeroVec_length K
  | cons r rs ih =>
    cases idx with
    | zero => exact hxs r List.mem_cons_self
    | succ idx' =>
      exact ih idx' (fun r' hr' => hxs r' (List.mem_cons_of_mem r hr'))

theorem matVecLeftK_unitVec (K : Nat) (idx : Nat) (c : Int) (H : List (List Int))
    (hidx : idx < H.length) (hH : ∀ r ∈ H, r.length = K) :
    matVecLeftK K (unitVec H.length idx c) H = scaleVec c (H.getD idx (zeroVec K)) := by
  induction H generalizing idx with
  | nil => simp only [List.length_nil] at hidx; cases hidx
  | cons r rs ih =>
    cases idx with
    | zero =>
      have hr : r.length = K := hH r List.mem_cons_self
      have hrs : ∀ r' ∈ rs, r'.length = K := fun r' hr' => hH r' (List.mem_cons_of_mem r hr')
      simp only [List.length_cons, unitVec, matVecLeftK, List.getD_cons_zero]
      rw [matVecLeftK_zeroVec K (zeroVec rs.length) rs rfl hrs]
      exact vecAdd_zero_right (scaleVec c r) K (by rw [scaleVec_length, hr])
    | succ idx' =>
      simp only [List.length_cons] at hidx
      have hr : r.length = K := hH r List.mem_cons_self
      have hrs : ∀ r' ∈ rs, r'.length = K := fun r' hr' => hH r' (List.mem_cons_of_mem r hr')
      simp only [List.length_cons, unitVec, matVecLeftK, List.getD_cons_succ]
      rw [scaleVec_zero r, hr, ih idx' (by omega) hrs]
      have hget : (rs.getD idx' (zeroVec K)).length = K := getD_length_eq K rs idx' hrs
      rw [vecAdd_comm (zeroVec K) _ K (zeroVec_length K) (by rw [scaleVec_length, hget])]
      exact vecAdd_zero_right _ K (by rw [scaleVec_length, hget])

def sparseCombCanon : List (Nat × Int) → List (List (Nat × Int)) → List (Nat × Int) → List (Nat × Int)
  | [], _, acc => acc
  | (idx, c) :: ps, H, acc => sparseCombCanon ps H (addScaledPairs c (H.getD idx []) acc)

theorem sparseCombCanon_append (a b : List (Nat × Int)) (H : List (List (Nat × Int))) (acc : List (Nat × Int)) :
    sparseCombCanon (a ++ b) H acc = sparseCombCanon b H (sparseCombCanon a H acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons p ps ih => exact ih (addScaledPairs p.2 (H.getD p.1 []) acc)

theorem getD_map_toDenseK (K : Nat) (H : List (List (Nat × Int))) (idx : Nat) :
    toDenseK K (H.getD idx []) = (H.map (toDenseK K)).getD idx (zeroVec K) := by
  induction H generalizing idx with
  | nil =>
    simp only [List.getD_nil, List.map_nil]
    rfl
  | cons r rs ih =>
    cases idx with
    | zero => rfl
    | succ idx' =>
      simp only [List.getD_cons_succ, List.map_cons]
      exact ih idx'

theorem sparseCombCanon_in_span (K : Nat) (sc : List (Nat × Int)) (H : List (List (Nat × Int)))
    (hsc : sc.all (fun p => p.1 < H.length) = true) :
    ∀ acc : List (Nat × Int),
      (∃ z0 : List Int, z0.length = H.length ∧ toDenseK K acc = matVecLeftK K z0 (H.map (toDenseK K))) →
      ∃ z : List Int, z.length = H.length ∧ toDenseK K (sparseCombCanon sc H acc) = matVecLeftK K z (H.map (toDenseK K)) := by
  have hHd : ∀ r ∈ H.map (toDenseK K), r.length = K := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨sp, _, rfl⟩
    exact toDenseK_length K sp
  induction sc with
  | nil =>
    intro acc hz0
    exact hz0
  | cons p ps ih =>
    rcases p with ⟨idx, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsc
    intro acc ⟨z0, hz0_len, hz0_eq⟩
    apply ih hsc.2
    refine ⟨vecAdd (unitVec H.length idx c) z0, vecAdd_length _ _ H.length (unitVec_length H.length idx c) hz0_len, ?_⟩
    rw [toDenseK_addScaledPairs, hz0_eq, getD_map_toDenseK]
    have hu := matVecLeftK_unitVec K idx c (H.map (toDenseK K)) (by simp only [List.length_map]; exact hsc.1) hHd
    simp only [List.length_map] at hu
    rw [← hu]
    exact (matVecLeftK_vecAdd K (unitVec H.length idx c) z0 (H.map (toDenseK K))
      (by simp only [List.length_map, unitVec_length]) (by simp only [List.length_map]; exact hz0_len) hHd).symm

theorem vecAdd_neg_eq_zero (K : Nat) (a b : List Int) (ha : a.length = K) (hb : b.length = K)
    (heq : vecAdd (scaleVec (-1) a) b = zeroVec K) : a = b := by
  induction a generalizing K b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp only [List.length_nil, List.length_cons] at ha hb; omega
  | cons x xs ih =>
    cases b with
    | nil => simp only [List.length_nil, List.length_cons] at ha hb; omega
    | cons y ys =>
      cases K with
      | zero => simp only [List.length_cons] at ha; cases ha
      | succ k' =>
        simp only [List.length_cons] at ha hb
        simp only [scaleVec, vecAdd, zeroVec] at heq
        injection heq with hxy htl
        have hx : x = y := by omega
        subst hx
        exact congrArg (List.cons x) (ih k' ys (by omega) (by omega) htl)

theorem list_isEmpty_eq {α : Type} (xs : List α) (h : xs.isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true] at h

theorem empty_addScaledPairs_neg (K : Nat) (g res : List (Nat × Int))
    (h : (addScaledPairs (-1) g res).isEmpty = true) :
    toDenseK K g = toDenseK K res := by
  have hempty : addScaledPairs (-1) g res = [] := list_isEmpty_eq _ h
  have hdense := congrArg (toDenseK K) hempty
  rw [toDenseK_addScaledPairs] at hdense
  exact vecAdd_neg_eq_zero K (toDenseK K g) (toDenseK K res)
    (toDenseK_length K g) (toDenseK_length K res) hdense

def checkSparseGensChunk (H : List (List (Nat × Int))) :
    List (List (Nat × Int)) → List (List (Nat × Int)) → Bool
  | [], [] => true
  | sc :: scs, g :: gs =>
    sc.all (fun p => p.1 < H.length) &&
    (addScaledPairs (-1) g (sparseCombCanon sc H [])).isEmpty &&
    checkSparseGensChunk H scs gs
  | _, _ => false

theorem checkSparseGensChunk_append (H : List (List (Nat × Int)))
    (sc1 sc2 g1 g2 : List (List (Nat × Int)))
    (h1 : checkSparseGensChunk H sc1 g1 = true)
    (h2 : checkSparseGensChunk H sc2 g2 = true) :
    checkSparseGensChunk H (sc1 ++ sc2) (g1 ++ g2) = true := by
  induction sc1 generalizing g1 with
  | nil =>
    cases g1 with
    | nil => exact h2
    | cons _ _ => simp only [checkSparseGensChunk, Bool.false_eq_true] at h1
  | cons s ss ih =>
    cases g1 with
    | nil => simp only [checkSparseGensChunk, Bool.false_eq_true] at h1
    | cons g gs =>
      simp only [List.cons_append, checkSparseGensChunk, Bool.and_eq_true] at h1 ⊢
      exact ⟨⟨h1.1.1, h1.1.2⟩, ih gs h1.2⟩

theorem checkSparseGens_basis_sound (K : Nat) (H_sp SC G_sp : List (List (Nat × Int)))
    (hck : checkSparseGensChunk H_sp SC G_sp = true) :
    ∀ (coeffs : List Int), coeffs.length = G_sp.length →
      ∃ (z : List Int), z.length = H_sp.length ∧
        matVecLeftK K coeffs (G_sp.map (toDenseK K)) = matVecLeftK K z (H_sp.map (toDenseK K)) := by
  have hHd : ∀ r ∈ H_sp.map (toDenseK K), r.length = K := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨sp, _, rfl⟩
    exact toDenseK_length K sp
  induction SC generalizing G_sp with
  | nil =>
    intro coeffs hlen
    cases G_sp with
    | nil =>
      cases coeffs with
      | nil =>
        refine ⟨zeroVec H_sp.length, zeroVec_length _, ?_⟩
        change zeroVec K = _
        exact (matVecLeftK_zeroVec K (zeroVec H_sp.length) (H_sp.map (toDenseK K))
          (congrArg zeroVec (List.length_map (toDenseK K)).symm) hHd).symm
      | cons _ _ => cases hlen
    | cons _ _ => exact False.elim (Bool.false_ne_true hck)
  | cons sc scs ih =>
    cases G_sp with
    | nil => exact False.elim (Bool.false_ne_true hck)
    | cons g gs =>
      intro coeffs hlen
      cases coeffs with
      | nil => cases hlen
      | cons c cs =>
        simp only [List.length_cons] at hlen
        simp only [checkSparseGensChunk, Bool.and_eq_true] at hck
        have h_sc_bnds := hck.1.1
        have h_empty := hck.1.2
        have h_rest := hck.2
        have hz0 : ∃ z0 : List Int, z0.length = H_sp.length ∧
            toDenseK K [] = matVecLeftK K z0 (H_sp.map (toDenseK K)) :=
          ⟨zeroVec H_sp.length, zeroVec_length _, by
            change zeroVec K = _
            exact (matVecLeftK_zeroVec K (zeroVec H_sp.length) (H_sp.map (toDenseK K))
              (congrArg zeroVec (List.length_map (toDenseK K)).symm) hHd).symm⟩
        rcases sparseCombCanon_in_span K sc H_sp h_sc_bnds [] hz0 with ⟨zg, hzg_len, hzg_eq⟩
        have hg_eq : toDenseK K g = matVecLeftK K zg (H_sp.map (toDenseK K)) := by
          rw [empty_addScaledPairs_neg K g (sparseCombCanon sc H_sp []) h_empty, hzg_eq]
        rcases ih gs h_rest cs (Nat.succ.inj hlen) with ⟨zrest, hzrest_len, hzrest_eq⟩
        refine ⟨vecAdd (scaleVec c zg) zrest,
          vecAdd_length _ _ H_sp.length (by rw [scaleVec_length, hzg_len]) hzrest_len, ?_⟩
        change vecAdd (scaleVec c (toDenseK K g)) (matVecLeftK K cs (gs.map (toDenseK K))) = _
        rw [hg_eq, hzrest_eq]
        rw [← matVecLeftK_scaleVec K c zg (H_sp.map (toDenseK K)) hHd]
        exact (matVecLeftK_vecAdd K (scaleVec c zg) zrest (H_sp.map (toDenseK K))
          (by rw [List.length_map, scaleVec_length, hzg_len])
          (by rw [List.length_map]; exact hzrest_len) hHd).symm

inductive SpFarkasTree where
  | branch (varIdx : Nat) (floorVal : Int) (left right : SpFarkasTree) : SpFarkasTree
  | leaf (D : Int) (pi alpha beta : List (Nat × Int)) : SpFarkasTree
  deriving Repr

def optAssoc (k : Nat) : List (Nat × Int) → Option Int
  | [] => none
  | (i, v) :: rest => if k == i then some v else optAssoc k rest

def setAssoc (k : Nat) (v : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [(k, v)]
  | (i, w) :: rest => if k == i then (i, v) :: rest else (i, w) :: setAssoc k v rest

theorem optAssoc_setAssoc_same (xs : List (Nat × Int)) (k : Nat) (v : Int) :
    optAssoc k (setAssoc k v xs) = some v := by
  induction xs with
  | nil =>
    have hb : (k == k) = true := beq_iff_eq.mpr rfl
    simp only [setAssoc, optAssoc, hb, ↓reduceIte]
  | cons p ps ih =>
    rcases p with ⟨i, w⟩
    unfold setAssoc
    if heq : k = i then
      have hb : (k == i) = true := beq_iff_eq.mpr heq
      simp only [hb, ↓reduceIte, optAssoc]
    else
      have hb : (k == i) = false := beq_false_of_ne heq
      simp only [hb, ↓reduceIte, Bool.false_eq_true, optAssoc]
      exact ih

theorem optAssoc_setAssoc_ne (xs : List (Nat × Int)) (k q : Nat) (v : Int) (hne : q ≠ k) :
    optAssoc q (setAssoc k v xs) = optAssoc q xs := by
  induction xs with
  | nil =>
    have hb : (q == k) = false := beq_false_of_ne hne
    simp only [setAssoc, optAssoc, hb, Bool.false_eq_true, ↓reduceIte]
  | cons p ps ih =>
    rcases p with ⟨i, w⟩
    unfold setAssoc
    if heq : k = i then
      subst heq
      have hb : (k == k) = true := beq_iff_eq.mpr rfl
      have hqb : (q == k) = false := beq_false_of_ne hne
      simp only [hb, ↓reduceIte, optAssoc, hqb, Bool.false_eq_true]
    else
      have hb : (k == i) = false := beq_false_of_ne heq
      simp only [hb, ↓reduceIte, Bool.false_eq_true, optAssoc]
      if hqi : q = i then
        have hqb : (q == i) = true := beq_iff_eq.mpr hqi
        simp only [hqb, ↓reduceIte]
      else
        have hqb : (q == i) = false := beq_false_of_ne hqi
        simp only [hqb, ↓reduceIte, Bool.false_eq_true]
        exact ih

def isStrictSortedGt (prev : Int) : List (Nat × Int) → Bool
  | [] => true
  | (i, _) :: rest => (prev < (i : Int)) && isStrictSortedGt (i : Int) rest

def isStrictSorted (xs : List (Nat × Int)) : Bool :=
  isStrictSortedGt (-1) xs

def lookupSorted (k : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (i, v) :: rest => if k < i then 0 else if k == i then v else lookupSorted k rest

def dotPairsLeft : List (Nat × Int) → List (Nat × Int) → Int
  | [], _ => 0
  | (i, a) :: as, bs => a * lookupSorted i bs + dotPairsLeft as bs

def dotBoundAssoc : List (Nat × Int) → List (Nat × Int) → Bool × Int
  | [], _ => (true, 0)
  | (i, a) :: as, bounds =>
    let (okRest, sRest) := dotBoundAssoc as bounds
    if !okRest then (false, 0)
    else if a == 0 then (true, sRest)
    else if a < 0 then (false, 0)
    else match optAssoc i bounds with
      | some b => (true, a * b + sRest)
      | none => (false, 0)

def checkRowsDot (pi alpha beta : List (Nat × Int)) : Nat → List (List (Nat × Int)) → Bool
  | _, [] => true
  | idx, hrow :: rest =>
    (dotPairsLeft hrow pi == lookupSorted idx alpha - lookupSorted idx beta) &&
    checkRowsDot pi alpha beta (idx + 1) rest

def checkSpLeaf (K r : Nat) (H : List (List (Nat × Int))) (target : List (Nat × Int)) (cutoff : Int)
    (up lo : List (Nat × Int)) (D : Int) (pi alpha beta : List (Nat × Int)) : Bool :=
  (D > 0) &&
  isStrictSorted pi &&
  isStrictSorted alpha &&
  isStrictSorted beta &&
  (pi.all (fun p => p.1 < K && (-D ≤ p.2) && (p.2 ≤ D))) &&
  (alpha.all (fun p => p.1 < r && p.2 ≥ 0)) &&
  (beta.all (fun p => p.1 < r && p.2 ≥ 0)) &&
  let (okA, dbA) := dotBoundAssoc alpha up
  let (okB, dbB) := dotBoundAssoc beta lo
  okA && okB &&
  checkRowsDot pi alpha beta 0 H &&
  (dotPairsLeft target pi - dbA + dbB > cutoff * D)

def checkSpAux (K r : Nat) (H : List (List (Nat × Int))) (target : List (Nat × Int)) (cutoff : Int)
    (up lo : List (Nat × Int)) : SpFarkasTree → Bool
  | .branch idx fl left right =>
    (idx < r) &&
    let upL := match optAssoc idx up with
      | some old => setAssoc idx (if fl ≤ old then fl else old) up
      | none => setAssoc idx fl up
    let loR := match optAssoc idx lo with
      | some old => setAssoc idx (if old ≤ fl + 1 then fl + 1 else old) lo
      | none => setAssoc idx (fl + 1) lo
    checkSpAux K r H target cutoff upL lo left &&
    checkSpAux K r H target cutoff up loR right
  | .leaf D pi alpha beta =>
    checkSpLeaf K r H target cutoff up lo D pi alpha beta

def checkSpTree (K : Nat) (H : List (List (Nat × Int))) (target : List (Nat × Int)) (cutoff : Int) (t : SpFarkasTree) : Bool :=
  (H.all (fun row => row.all (fun p => p.1 < K))) &&
  (target.all (fun p => p.1 < K)) &&
  checkSpAux K H.length H target cutoff [] [] t

theorem getD_addAtK_same (k : Nat) (v : Int) (xs : List Int) (hk : k < xs.length) :
    (addAtK k v xs).getD k 0 = xs.getD k 0 + v := by
  induction xs generalizing k with
  | nil => simp only [List.length_nil] at hk; cases hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [addAtK, List.getD_cons_succ]
      exact ih k' (by omega)

theorem getD_addAtK_ne (k q : Nat) (v : Int) (xs : List Int) (hne : q ≠ k) :
    (addAtK k v xs).getD q 0 = xs.getD q 0 := by
  induction xs generalizing k q with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero =>
      cases q with
      | zero => exact False.elim (hne rfl)
      | succ _ => rfl
    | succ k' =>
      cases q with
      | zero => rfl
      | succ q' =>
        simp only [addAtK, List.getD_cons_succ]
        exact ih k' q' (fun h => hne (congrArg Nat.succ h))

theorem getD_applyPairs_not_lt (xs : List (Nat × Int)) (prev : Int) (k : Nat) (acc : List Int)
    (hsorted : isStrictSortedGt prev xs = true) (hle : (k : Int) ≤ prev) :
    (applyPairs acc xs).getD k 0 = acc.getD k 0 := by
  induction xs generalizing prev acc with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i, v⟩
    simp only [isStrictSortedGt, Bool.and_eq_true, decide_eq_true_eq] at hsorted
    rw [applyPairs_cons]
    have hne : k ≠ i := by omega
    rw [getD_addAtK_ne i k v (applyPairs acc ps) hne]
    exact ih (i : Int) acc hsorted.2 (by omega)

theorem lookupSorted_eq_getD_toDenseK (K : Nat) (xs : List (Nat × Int)) (prev : Int) (k : Nat)
    (hsorted : isStrictSortedGt prev xs = true) (hk : k < K) (hle : prev < (k : Int)) :
    ∀ acc : List Int, acc.length = K →
      (∀ p ∈ xs, p.1 < K) →
      (applyPairs acc xs).getD k 0 = acc.getD k 0 + lookupSorted k xs := by
  induction xs generalizing prev with
  | nil =>
    intro acc _ _
    simp only [applyPairs, List.foldl_nil, lookupSorted, Int.add_zero]
  | cons p ps ih =>
    rcases p with ⟨i, v⟩
    intro acc hacc hmem
    simp only [isStrictSortedGt, Bool.and_eq_true, decide_eq_true_eq] at hsorted
    have hiK : i < K := hmem (i, v) List.mem_cons_self
    have hps_mem : ∀ q ∈ ps, q.1 < K := fun q hq => hmem q (List.mem_cons_of_mem (i, v) hq)
    rw [applyPairs_cons]
    unfold lookupSorted
    if hlt : k < i then
      simp only [hlt, ↓reduceIte]
      have hne : k ≠ i := by omega
      rw [getD_addAtK_ne i k v (applyPairs acc ps) hne]
      rw [getD_applyPairs_not_lt ps (i : Int) k acc hsorted.2 (by omega)]
      omega
    else
      simp only [hlt, ↓reduceIte]
      if heq : k = i then
        subst heq
        have hbeq : (k == k) = true := beq_iff_eq.mpr rfl
        simp only [hbeq, ↓reduceIte]
        have hlen : (applyPairs acc ps).length = K := by rw [applyPairs_length, hacc]
        rw [getD_addAtK_same k v (applyPairs acc ps) (by omega)]
        rw [getD_applyPairs_not_lt ps (k : Int) k acc hsorted.2 (by omega)]
      else
        have hbeq : (k == i) = false := beq_false_of_ne heq
        simp only [hbeq, ↓reduceIte, Bool.false_eq_true]
        have hne : k ≠ i := heq
        rw [getD_addAtK_ne i k v (applyPairs acc ps) hne]
        exact ih (i : Int) hsorted.2 (by omega) acc hacc hps_mem

theorem zeroVec_getD (K k : Nat) : (zeroVec K).getD k 0 = 0 := by
  induction K generalizing k with
  | zero => rfl
  | succ k' ih =>
    cases k with
    | zero => rfl
    | succ q' => exact ih q'

theorem zeroVec_l1Norm (K : Nat) : l1Norm (zeroVec K) = 0 := by
  induction K with
  | zero => rfl
  | succ k' ih => simp [zeroVec, l1Norm, ih]

theorem lookupSorted_eq_toDenseK (K : Nat) (xs : List (Nat × Int)) (k : Nat)
    (hsorted : isStrictSorted xs = true) (hmem : xs.all (fun p => p.1 < K) = true) (hk : k < K) :
    lookupSorted k xs = (toDenseK K xs).getD k 0 := by
  have hm : ∀ p ∈ xs, p.1 < K := by
    intro p hp; simp only [List.all_eq_true, decide_eq_true_eq] at hmem; exact hmem p hp
  have h := lookupSorted_eq_getD_toDenseK K xs (-1) k hsorted hk (by omega) (zeroVec K)
    (zeroVec_length K) hm
  change (toDenseK K xs).getD k 0 = (zeroVec K).getD k 0 + lookupSorted k xs at h
  rw [zeroVec_getD K k] at h
  omega

theorem dotProd_addAtK (pi xs : List Int) (k : Nat) (v : Int) (hpi : xs.length = pi.length) (hk : k < pi.length) :
    dotProd pi (addAtK k v xs) = dotProd pi xs + v * pi.getD k 0 := by
  induction pi generalizing xs k with
  | nil => simp only [List.length_nil] at hk; cases hk
  | cons p ps ih =>
    cases xs with
    | nil => simp only [List.length_nil, List.length_cons] at hpi; cases hpi
    | cons x xs' =>
      simp only [List.length_cons] at hpi hk
      cases k with
      | zero =>
        simp only [addAtK, dotProd, List.getD_cons_zero]
        rw [Int.mul_add]
        have hcomm : p * v = v * p := Int.mul_comm p v
        omega
      | succ k' =>
        simp only [addAtK, dotProd, List.getD_cons_succ]
        have h1 := ih xs' k' (by omega) (by omega)
        omega

theorem dotPairsLeft_eq_dotProd (K : Nat) (row pi_sp : List (Nat × Int))
    (hrow : row.all (fun p => p.1 < K) = true)
    (hpi_s : isStrictSorted pi_sp = true)
    (hpi_m : pi_sp.all (fun p => p.1 < K) = true) :
    dotPairsLeft row pi_sp = dotProd (toDenseK K pi_sp) (toDenseK K row) := by
  have hpi_len : (toDenseK K pi_sp).length = K := toDenseK_length K pi_sp
  suffices h : ∀ (acc : List Int), acc.length = K →
      dotProd (toDenseK K pi_sp) (applyPairs acc row) =
      dotProd (toDenseK K pi_sp) acc + dotPairsLeft row pi_sp by
    have hz := h (zeroVec K) (zeroVec_length K)
    rw [dotProd_zeroVec] at hz
    change dotProd (toDenseK K pi_sp) (toDenseK K row) = 0 + dotPairsLeft row pi_sp at hz
    omega
  induction row with
  | nil =>
    intro acc _
    simp only [applyPairs, List.foldl_nil, dotPairsLeft, Int.add_zero]
  | cons p ps ih =>
    rcases p with ⟨i, a⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hrow
    intro acc hacc
    rw [applyPairs_cons]
    have hap_len : (applyPairs acc ps).length = K := by rw [applyPairs_length, hacc]
    rw [dotProd_addAtK (toDenseK K pi_sp) (applyPairs acc ps) i a (by omega) (by omega)]
    rw [ih hrow.2 acc hacc]
    rw [← lookupSorted_eq_toDenseK K pi_sp i hpi_s hpi_m hrow.1]
    simp only [dotPairsLeft]
    omega

theorem addAtK_mem_bounded (D : Int) (ys : List Int) (idx : Nat) (v : Int)
    (hv : -D ≤ v ∧ v ≤ D) (h0 : ys.getD idx 0 = 0) (hys : ∀ y ∈ ys, -D ≤ y ∧ y ≤ D) :
    ∀ z ∈ addAtK idx v ys, -D ≤ z ∧ z ≤ D := by
  induction ys generalizing idx with
  | nil => cases idx <;> intro z hz <;> cases hz
  | cons y ys' ih =>
    cases idx with
    | zero =>
      simp only [List.getD_cons_zero] at h0
      subst h0
      intro z hz
      simp only [addAtK, Int.zero_add] at hz
      cases hz with
      | head => exact hv
      | tail _ hmem => exact hys z (List.mem_cons_of_mem 0 hmem)
    | succ idx' =>
      simp only [List.getD_cons_succ] at h0
      intro z hz
      simp only [addAtK] at hz
      cases hz with
      | head => exact hys y List.mem_cons_self
      | tail _ hmem => exact ih idx' h0 (fun y' hy' => hys y' (List.mem_cons_of_mem y hy')) z hmem

theorem mem_toDenseK_bounded_gt (D : Int) (_hD : 0 ≤ D) (xs : List (Nat × Int)) (prev : Int)
    (hsorted : isStrictSortedGt prev xs = true)
    (hbnd : xs.all (fun p => (-D ≤ p.2) && (p.2 ≤ D)) = true)
    (acc : List Int) (hacc : ∀ x ∈ acc, -D ≤ x ∧ x ≤ D)
    (hacc_zero : ∀ (k : Nat), (k : Int) > prev → acc.getD k 0 = 0) :
    ∀ x ∈ applyPairs acc xs, -D ≤ x ∧ x ≤ D := by
  induction xs generalizing prev acc with
  | nil => exact hacc
  | cons p ps ih =>
    rcases p with ⟨i, v⟩
    simp only [isStrictSortedGt, Bool.and_eq_true, decide_eq_true_eq] at hsorted
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    rw [applyPairs_cons]
    have hps_b := ih (i : Int) hsorted.2 hbnd.2 acc hacc (fun (k : Nat) hk => hacc_zero k (by omega))
    have hzero_i : (applyPairs acc ps).getD i 0 = 0 := by
      rw [getD_applyPairs_not_lt ps (i : Int) i acc hsorted.2 (by omega)]
      exact hacc_zero i (by omega)
    exact addAtK_mem_bounded D (applyPairs acc ps) i v hbnd.1 hzero_i hps_b

theorem zeroVec_mem_bounded (K : Nat) (D : Int) (hD : 0 ≤ D) :
    ∀ x ∈ zeroVec K, -D ≤ x ∧ x ≤ D := by
  induction K with
  | zero => intro x hx; cases hx
  | succ k' ih =>
    intro x hx
    cases hx with
    | head => exact ⟨Int.neg_nonpos_of_nonneg hD, hD⟩
    | tail _ hmem => exact ih x hmem

theorem toDenseK_pi_bounded (K : Nat) (D : Int) (hD : 0 ≤ D) (pi : List (Nat × Int))
    (hs : isStrictSorted pi = true)
    (hb : pi.all (fun p => p.1 < K && (-D ≤ p.2) && (p.2 ≤ D)) = true) :
    ∀ p ∈ toDenseK K pi, -D ≤ p ∧ p ≤ D := by
  have hb' : pi.all (fun p => (-D ≤ p.2) && (p.2 ≤ D)) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    intro p hp; exact ⟨(hb p hp).1.2, (hb p hp).2⟩
  exact mem_toDenseK_bounded_gt D hD pi (-1) hs hb' (zeroVec K)
    (zeroVec_mem_bounded K D hD) (fun (k : Nat) _ => zeroVec_getD K k)

def SatisfiesUpperAssoc (z : List Int) (up : List (Nat × Int)) : Prop :=
  ∀ (i : Nat) (u : Int), optAssoc i up = some u → z.getD i 0 ≤ u

def SatisfiesLowerAssoc (z : List Int) (lo : List (Nat × Int)) : Prop :=
  ∀ (i : Nat) (l : Int), optAssoc i lo = some l → l ≤ z.getD i 0

theorem satisfiesUpperAssoc_tighten (z : List Int) (up : List (Nat × Int)) (idx : Nat) (fl : Int)
    (hsat : SatisfiesUpperAssoc z up) (hle : z.getD idx 0 ≤ fl) :
    SatisfiesUpperAssoc z (match optAssoc idx up with
      | some old => setAssoc idx (if fl ≤ old then fl else old) up
      | none => setAssoc idx fl up) := by
  intro i u hi
  cases hget : optAssoc idx up with
  | none =>
    simp only [hget] at hi
    if hieq : i = idx then
      subst hieq
      rw [optAssoc_setAssoc_same] at hi
      injection hi with hu
      subst hu; exact hle
    else
      rw [optAssoc_setAssoc_ne up idx i fl hieq] at hi
      exact hsat i u hi
  | some old =>
    simp only [hget] at hi
    if hieq : i = idx then
      have hcold : z.getD idx 0 ≤ old := hsat idx old hget
      subst hieq
      rw [optAssoc_setAssoc_same] at hi
      injection hi with hu
      subst hu
      if hfold : fl ≤ old then
        simp only [hfold, ↓reduceIte]; exact hle
      else
        simp only [hfold, ↓reduceIte]; exact hcold
    else
      rw [optAssoc_setAssoc_ne up idx i _ hieq] at hi
      exact hsat i u hi

theorem satisfiesLowerAssoc_tighten (z : List Int) (lo : List (Nat × Int)) (idx : Nat) (fl : Int)
    (hsat : SatisfiesLowerAssoc z lo) (hge : fl + 1 ≤ z.getD idx 0) :
    SatisfiesLowerAssoc z (match optAssoc idx lo with
      | some old => setAssoc idx (if old ≤ fl + 1 then fl + 1 else old) lo
      | none => setAssoc idx (fl + 1) lo) := by
  intro i l hi
  cases hget : optAssoc idx lo with
  | none =>
    simp only [hget] at hi
    if hieq : i = idx then
      subst hieq
      rw [optAssoc_setAssoc_same] at hi
      injection hi with hl
      subst hl; exact hge
    else
      rw [optAssoc_setAssoc_ne lo idx i (fl + 1) hieq] at hi
      exact hsat i l hi
  | some old =>
    simp only [hget] at hi
    if hieq : i = idx then
      have hcold : old ≤ z.getD idx 0 := hsat idx old hget
      subst hieq
      rw [optAssoc_setAssoc_same] at hi
      injection hi with hl
      subst hl
      if hfold : old ≤ fl + 1 then
        simp only [hfold, ↓reduceIte]; exact hge
      else
        simp only [hfold, ↓reduceIte]; exact hcold
    else
      rw [optAssoc_setAssoc_ne lo idx i _ hieq] at hi
      exact hsat i l hi

theorem dotBoundAssoc_upper (r : Nat) (z : List Int) (alpha up : List (Nat × Int)) (db : Int)
    (hck : dotBoundAssoc alpha up = (true, db))
    (hz : z.length = r) (hs_a : isStrictSorted alpha = true) (hm_a : alpha.all (fun p => p.1 < r && p.2 ≥ 0) = true)
    (hsat : SatisfiesUpperAssoc z up) :
    dotProd z (toDenseK r alpha) ≤ db := by
  have hm' : ∀ p ∈ alpha, p.1 < r ∧ p.2 ≥ 0 := by
    intro p hp; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm_a; exact hm_a p hp
  suffices h : ∀ (hm_sub : ∀ p ∈ alpha, p.1 < r ∧ p.2 ≥ 0) (prev : Int) (acc : List Int), acc.length = r →
      isStrictSortedGt prev alpha = true →
      dotProd z (applyPairs acc alpha) ≤ dotProd z acc + db by
    have h0 := h hm' (-1) (zeroVec r) (zeroVec_length r) hs_a
    rw [dotProd_zeroVec] at h0
    change dotProd z (toDenseK r alpha) ≤ 0 + db at h0
    omega
  clear hs_a hm_a hm'
  induction alpha generalizing db with
  | nil =>
    simp only [dotBoundAssoc] at hck
    injection hck with _ hdb
    subst hdb
    intro _ prev acc _ _
    simp only [applyPairs, List.foldl_nil, Int.add_zero]
    exact Int.le_refl _
  | cons p ps ih =>
    rcases p with ⟨i, a⟩
    simp only [dotBoundAssoc] at hck
    have hokRest : (dotBoundAssoc ps up).1 = true := by
      cases hst : (dotBoundAssoc ps up).1
      · simp only [hst, Bool.not_false, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true] at hck
        exact False.elim hck.1
      · rfl
    have hck_rest : dotBoundAssoc ps up = (true, (dotBoundAssoc ps up).2) :=
      Prod.ext hokRest rfl
    have ih_ps := ih (dotBoundAssoc ps up).2 hck_rest
    rw [hck_rest] at hck
    dsimp only at hck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
    intro hm_sub prev acc hacc hsort
    simp only [isStrictSortedGt, Bool.and_eq_true, decide_eq_true_eq] at hsort
    have hi_prop := hm_sub (i, a) List.mem_cons_self
    have hps_sub : ∀ q ∈ ps, q.1 < r ∧ q.2 ≥ 0 := fun q hq => hm_sub q (List.mem_cons_of_mem (i, a) hq)
    rw [applyPairs_cons, dotProd_addAtK z (applyPairs acc ps) i a (by rw [applyPairs_length, hacc, hz]) (by omega)]
    have ih_app := ih_ps hps_sub (i : Int) acc hacc hsort.2
    if ha0 : a = 0 then
      have haz : (a == 0) = true := beq_iff_eq.mpr ha0
      subst ha0
      simp only [haz, ↓reduceIte] at hck
      injection hck with _ hdb
      subst hdb
      omega
    else
      have habeq : (a == 0) = false := beq_false_of_ne ha0
      have hanlt : ¬(a < 0) := by omega
      simp only [habeq, Bool.false_eq_true, ↓reduceIte, hanlt] at hck
      cases hopt : optAssoc i up with
      | none =>
        simp only [hopt, Prod.mk.injEq, Bool.false_eq_true] at hck
        exact False.elim hck.1
      | some b =>
        simp only [hopt] at hck
        injection hck with _ hdb
        subst hdb
        have hzb : z.getD i 0 ≤ b := hsat i b hopt
        have hmul := Int.mul_le_mul_of_nonneg_left hzb (by omega : 0 ≤ a)
        omega

theorem dotBoundAssoc_lower (r : Nat) (z : List Int) (beta lo : List (Nat × Int)) (db : Int)
    (hck : dotBoundAssoc beta lo = (true, db))
    (hz : z.length = r) (hs_b : isStrictSorted beta = true) (hm_b : beta.all (fun p => p.1 < r && p.2 ≥ 0) = true)
    (hsat : SatisfiesLowerAssoc z lo) :
    db ≤ dotProd z (toDenseK r beta) := by
  have hm' : ∀ p ∈ beta, p.1 < r ∧ p.2 ≥ 0 := by
    intro p hp; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm_b; exact hm_b p hp
  suffices h : ∀ (hm_sub : ∀ p ∈ beta, p.1 < r ∧ p.2 ≥ 0) (prev : Int) (acc : List Int), acc.length = r →
      isStrictSortedGt prev beta = true →
      dotProd z acc + db ≤ dotProd z (applyPairs acc beta) by
    have h0 := h hm' (-1) (zeroVec r) (zeroVec_length r) hs_b
    rw [dotProd_zeroVec] at h0
    change 0 + db ≤ dotProd z (toDenseK r beta) at h0
    omega
  clear hs_b hm_b hm'
  induction beta generalizing db with
  | nil =>
    simp only [dotBoundAssoc] at hck
    injection hck with _ hdb
    subst hdb
    intro _ prev acc _ _
    simp only [applyPairs, List.foldl_nil, Int.add_zero]
    exact Int.le_refl _
  | cons p ps ih =>
    rcases p with ⟨i, b⟩
    simp only [dotBoundAssoc] at hck
    have hokRest : (dotBoundAssoc ps lo).1 = true := by
      cases hst : (dotBoundAssoc ps lo).1
      · simp only [hst, Bool.not_false, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true] at hck
        exact False.elim hck.1
      · rfl
    have hck_rest : dotBoundAssoc ps lo = (true, (dotBoundAssoc ps lo).2) :=
      Prod.ext hokRest rfl
    have ih_ps := ih (dotBoundAssoc ps lo).2 hck_rest
    rw [hck_rest] at hck
    dsimp only at hck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
    intro hm_sub prev acc hacc hsort
    simp only [isStrictSortedGt, Bool.and_eq_true, decide_eq_true_eq] at hsort
    have hi_prop := hm_sub (i, b) List.mem_cons_self
    have hps_sub : ∀ q ∈ ps, q.1 < r ∧ q.2 ≥ 0 := fun q hq => hm_sub q (List.mem_cons_of_mem (i, b) hq)
    rw [applyPairs_cons, dotProd_addAtK z (applyPairs acc ps) i b (by rw [applyPairs_length, hacc, hz]) (by omega)]
    have ih_app := ih_ps hps_sub (i : Int) acc hacc hsort.2
    if hb0 : b = 0 then
      have hbz : (b == 0) = true := beq_iff_eq.mpr hb0
      subst hb0
      simp only [hbz, ↓reduceIte] at hck
      injection hck with _ hdb
      subst hdb
      omega
    else
      have hbbeq : (b == 0) = false := beq_false_of_ne hb0
      have hbnlt : ¬(b < 0) := by omega
      simp only [hbbeq, Bool.false_eq_true, ↓reduceIte, hbnlt] at hck
      cases hopt : optAssoc i lo with
      | none =>
        simp only [hopt, Prod.mk.injEq, Bool.false_eq_true] at hck
        exact False.elim hck.1
      | some bv =>
        simp only [hopt] at hck
        injection hck with _ hdb
        subst hdb
        have hbvz : bv ≤ z.getD i 0 := hsat i bv hopt
        have hmul := Int.mul_le_mul_of_nonneg_left hbvz (by omega : 0 ≤ b)
        omega

def sumFromDiff (alpha beta : List Int) (idx : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * (alpha.getD idx 0 - beta.getD idx 0) + sumFromDiff alpha beta (idx + 1) cs

theorem dotProd_comm (a b : List Int) : dotProd a b = dotProd b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [dotProd]
      rw [Int.mul_comm x y, ih ys]

theorem checkRowsDot_eq_dotProd (K r : Nat) (pi alpha beta : List (Nat × Int))
    (hpi_s : isStrictSorted pi = true) (hpi_m : pi.all (fun p => p.1 < K) = true)
    (ha_s : isStrictSorted alpha = true) (ha_m : alpha.all (fun p => p.1 < r) = true)
    (hb_s : isStrictSorted beta = true) (hb_m : beta.all (fun p => p.1 < r) = true) :
    ∀ (idx0 : Nat) (Hs : List (List (Nat × Int))),
      Hs.all (fun row => row.all (fun p => p.1 < K)) = true →
      idx0 + Hs.length ≤ r →
      checkRowsDot pi alpha beta idx0 Hs = true →
      ∀ (z : List Int), z.length = Hs.length →
        dotProd (toDenseK K pi) (matVecLeftK K z (Hs.map (toDenseK K))) =
        sumFromDiff (toDenseK r alpha) (toDenseK r beta) idx0 z := by
  intro idx0 Hs hHs hlen hck z hz
  induction Hs generalizing idx0 z with
  | nil =>
    cases z with
    | nil =>
      simp only [matVecLeftK, sumFromDiff]
      exact dotProd_zeroVec (toDenseK K pi) K
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hz; cases hz
  | cons hrow hrest ih =>
    cases z with
    | nil => simp only [List.length_nil, List.length_cons] at hz; cases hz
    | cons c cs =>
      simp only [List.length_cons] at hlen hz
      simp only [List.all_cons, Bool.and_eq_true] at hHs
      simp only [checkRowsDot, Bool.and_eq_true, beq_iff_eq] at hck
      have hHd_tail : ∀ row' ∈ hrest.map (toDenseK K), row'.length = K := by
        intro r' hr'; rcases List.mem_map.mp hr' with ⟨sp, _, rfl⟩; exact toDenseK_length K sp
      have hsc_len : (scaleVec c (toDenseK K hrow)).length = K := by rw [scaleVec_length, toDenseK_length]
      have htl_len : (matVecLeftK K cs (hrest.map (toDenseK K))).length = K :=
        matVecLeftK_length K cs (hrest.map (toDenseK K)) hHd_tail
      simp only [List.map_cons, matVecLeftK, sumFromDiff]
      rw [dotProd_vecAdd (toDenseK K pi) _ _ (by rw [hsc_len, toDenseK_length]) (by rw [htl_len, toDenseK_length])]
      rw [dotProd_scaleVec, dotProd_comm (toDenseK K hrow) (toDenseK K pi)]
      rw [← dotPairsLeft_eq_dotProd K hrow pi hHs.1 hpi_s hpi_m]
      rw [hck.1]
      rw [lookupSorted_eq_toDenseK r alpha idx0 ha_s ha_m (by omega)]
      rw [lookupSorted_eq_toDenseK r beta idx0 hb_s hb_m (by omega)]
      rw [ih (idx0 + 1) hHs.2 (by omega) hck.2 cs (by omega)]

theorem sumFromDiff_shift (a : Int) (as : List Int) (b : Int) (bs : List Int) (idx : Nat) (zs : List Int) :
    sumFromDiff (a :: as) (b :: bs) (idx + 1) zs = sumFromDiff as bs idx zs := by
  induction zs generalizing idx with
  | nil => rfl
  | cons c cs ih =>
    simp only [sumFromDiff, List.getD_cons_succ]
    rw [ih (idx + 1)]

theorem sumFromDiff_shift_nil_left (b : Int) (bs : List Int) (idx : Nat) (zs : List Int) :
    sumFromDiff [] (b :: bs) (idx + 1) zs = sumFromDiff [] bs idx zs := by
  induction zs generalizing idx with
  | nil => rfl
  | cons c cs ih =>
    simp only [sumFromDiff, List.getD_nil, List.getD_cons_succ]
    rw [ih (idx + 1)]

theorem sumFromDiff_shift_nil_right (a : Int) (as : List Int) (idx : Nat) (zs : List Int) :
    sumFromDiff (a :: as) [] (idx + 1) zs = sumFromDiff as [] idx zs := by
  induction zs generalizing idx with
  | nil => rfl
  | cons c cs ih =>
    simp only [sumFromDiff, List.getD_nil, List.getD_cons_succ]
    rw [ih (idx + 1)]

theorem sumFromDiff_nil_nil (idx : Nat) (zs : List Int) :
    sumFromDiff [] [] idx zs = 0 := by
  induction zs generalizing idx with
  | nil => rfl
  | cons c cs ih =>
    simp only [sumFromDiff, List.getD_nil, Int.sub_self, Int.mul_zero, Int.zero_add]
    exact ih (idx + 1)

theorem vecSub_nil_right (as : List Int) : vecSub as [] = as := by
  cases as <;> rfl

theorem sumFromDiff_eq_dotProd_vecSub_aux (z alpha beta : List Int) :
    sumFromDiff alpha beta 0 z = dotProd z (vecSub alpha beta) := by
  induction z generalizing alpha beta with
  | nil => cases alpha <;> cases beta <;> rfl
  | cons c cs ih =>
    cases alpha with
    | nil =>
      cases beta with
      | nil =>
        simp only [sumFromDiff, List.getD_nil, Int.sub_self, Int.mul_zero, Int.zero_add, vecSub]
        exact sumFromDiff_nil_nil 1 cs
      | cons b bs =>
        simp only [sumFromDiff, List.getD_nil, List.getD_cons_zero, vecSub, List.map_cons, dotProd]
        rw [sumFromDiff_shift_nil_left b bs 0 cs]
        have h1 := ih [] bs
        change sumFromDiff [] bs 0 cs = dotProd cs (bs.map fun y => -y) at h1
        rw [h1, Int.zero_sub]
    | cons a as =>
      cases beta with
      | nil =>
        simp only [sumFromDiff, List.getD_nil, List.getD_cons_zero, vecSub, dotProd]
        rw [sumFromDiff_shift_nil_right a as 0 cs]
        have h1 := ih as []
        rw [vecSub_nil_right] at h1
        rw [h1, Int.sub_zero]
      | cons b bs =>
        simp only [sumFromDiff, List.getD_cons_zero, vecSub, dotProd]
        rw [sumFromDiff_shift a as b bs 0 cs, ih as bs]

theorem sumFromDiff_eq_dotProd_vecSub (r : Nat) (alpha beta z : List Int)
    (ha : alpha.length = r) (hb : beta.length = r) (hz : z.length = r) :
    sumFromDiff alpha beta 0 z = dotProd z alpha - dotProd z beta := by
  rw [sumFromDiff_eq_dotProd_vecSub_aux, dotProd_vecSub z alpha beta (by rw [ha, hz]) (by rw [hb, hz])]

theorem checkSpLeaf_sound (K r : Nat) (H : List (List (Nat × Int))) (target : List (Nat × Int)) (cutoff : Int)
    (up lo : List (Nat × Int)) (D : Int) (pi alpha beta : List (Nat × Int))
    (hr : r = H.length)
    (hH : H.all (fun row => row.all (fun p => p.1 < K)) = true)
    (htarg : target.all (fun p => p.1 < K) = true)
    (hck : checkSpLeaf K r H target cutoff up lo D pi alpha beta = true) :
    ∀ (z : List Int), z.length = H.length → SatisfiesUpperAssoc z up → SatisfiesLowerAssoc z lo →
      l1Norm (vecSub (toDenseK K target) (matVecLeftK K z (H.map (toDenseK K)))) ≥ cutoff + 1 := by
  intro z hz hup hlo
  simp only [checkSpLeaf, Bool.and_eq_true, decide_eq_true_eq] at hck
  have hD : D > 0 := hck.1.1.1.1.1.1.1
  have hpi_s : isStrictSorted pi = true := hck.1.1.1.1.1.1.2
  have ha_s : isStrictSorted alpha = true := hck.1.1.1.1.1.2
  have hb_s : isStrictSorted beta = true := hck.1.1.1.1.2
  have hpi_bnd : pi.all (fun p => p.1 < K && (-D ≤ p.2) && (p.2 ≤ D)) = true := hck.1.1.1.2
  have ha_m : alpha.all (fun p => p.1 < r && p.2 ≥ 0) = true := hck.1.1.2
  have hb_m : beta.all (fun p => p.1 < r && p.2 ≥ 0) = true := hck.1.2
  have h_okA : (dotBoundAssoc alpha up).1 = true := hck.2.1.1.1
  have h_okB : (dotBoundAssoc beta lo).1 = true := hck.2.1.1.2
  have hrows : checkRowsDot pi alpha beta 0 H = true := hck.2.1.2
  have hobj : dotPairsLeft target pi - (dotBoundAssoc alpha up).2 + (dotBoundAssoc beta lo).2 > cutoff * D :=
    hck.2.2
  have hpi_m : pi.all (fun p => p.1 < K) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpi_bnd ⊢
    intro p hp; exact (hpi_bnd p hp).1.1
  have ha_m1 : alpha.all (fun p => p.1 < r) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha_m ⊢
    intro p hp; exact (ha_m p hp).1
  have hb_m1 : beta.all (fun p => p.1 < r) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb_m ⊢
    intro p hp; exact (hb_m p hp).1
  have hpi_b : ∀ x ∈ toDenseK K pi, -D ≤ x ∧ x ≤ D :=
    toDenseK_pi_bounded K D (by omega) pi hpi_s hpi_bnd
  have hHd : ∀ row ∈ H.map (toDenseK K), row.length = K := by
    intro row hrow; rcases List.mem_map.mp hrow with ⟨sp, _, rfl⟩; exact toDenseK_length K sp
  have hv_len : (matVecLeftK K z (H.map (toDenseK K))).length = K :=
    matVecLeftK_length K z (H.map (toDenseK K)) hHd
  have hpi_len : (toDenseK K pi).length = K := toDenseK_length K pi
  have ht_len : (toDenseK K target).length = K := toDenseK_length K target
  have h1 := dotProd_le_scale_l1Norm D (by omega) (toDenseK K pi)
    (vecSub (toDenseK K target) (matVecLeftK K z (H.map (toDenseK K)))) hpi_b
  have h2 := dotProd_vecSub (toDenseK K pi) (toDenseK K target) (matVecLeftK K z (H.map (toDenseK K)))
    (by omega) (by omega)
  have h_pt : dotProd (toDenseK K pi) (toDenseK K target) = dotPairsLeft target pi :=
    (dotPairsLeft_eq_dotProd K target pi htarg hpi_s hpi_m).symm
  have h3 := checkRowsDot_eq_dotProd K r pi alpha beta hpi_s hpi_m ha_s ha_m1 hb_s hb_m1
    0 H hH (by omega) hrows z hz
  have h4 := sumFromDiff_eq_dotProd_vecSub r (toDenseK r alpha) (toDenseK r beta) z
    (toDenseK_length r alpha) (toDenseK_length r beta) (by omega)
  have h_dot_eq : dotProd (toDenseK K pi) (matVecLeftK K z (H.map (toDenseK K))) =
      dotProd z (toDenseK r alpha) - dotProd z (toDenseK r beta) := by
    rw [h3, h4]
  have hA_eq : dotBoundAssoc alpha up = (true, (dotBoundAssoc alpha up).2) := Prod.ext h_okA rfl
  have hB_eq : dotBoundAssoc beta lo = (true, (dotBoundAssoc beta lo).2) := Prod.ext h_okB rfl
  have h5 := dotBoundAssoc_upper r z alpha up (dotBoundAssoc alpha up).2 hA_eq (by omega) ha_s ha_m hup
  have h6 := dotBoundAssoc_lower r z beta lo (dotBoundAssoc beta lo).2 hB_eq (by omega) hb_s hb_m hlo
  have hcomb : D * l1Norm (vecSub (toDenseK K target) (matVecLeftK K z (H.map (toDenseK K)))) > cutoff * D := by
    omega
  if hres : l1Norm (vecSub (toDenseK K target) (matVecLeftK K z (H.map (toDenseK K)))) ≥ cutoff + 1 then
    exact hres
  else
    have hbad : l1Norm (vecSub (toDenseK K target) (matVecLeftK K z (H.map (toDenseK K)))) ≤ cutoff := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hbad (by omega : 0 ≤ D)
    rw [Int.mul_comm D cutoff] at hmul
    omega

theorem checkSpAux_sound (K r : Nat) (H : List (List (Nat × Int))) (target : List (Nat × Int)) (cutoff : Int)
    (up lo : List (Nat × Int)) (t : SpFarkasTree)
    (hr : r = H.length)
    (hH : H.all (fun row => row.all (fun p => p.1 < K)) = true)
    (htarg : target.all (fun p => p.1 < K) = true)
    (hck : checkSpAux K r H target cutoff up lo t = true) :
    ∀ (z : List Int), z.length = H.length → SatisfiesUpperAssoc z up → SatisfiesLowerAssoc z lo →
      l1Norm (vecSub (toDenseK K target) (matVecLeftK K z (H.map (toDenseK K)))) ≥ cutoff + 1 := by
  induction t generalizing up lo with
  | leaf D pi alpha beta =>
    exact checkSpLeaf_sound K r H target cutoff up lo D pi alpha beta hr hH htarg hck
  | branch idx fl left right ihl ihr =>
    intro z hz hup_sat hlo_sat
    simp only [checkSpAux, Bool.and_eq_true, decide_eq_true_eq] at hck
    have hck_l := hck.2.1
    have hck_r := hck.2.2
    if hle : z.getD idx 0 ≤ fl then
      exact ihl _ lo hck_l z hz (satisfiesUpperAssoc_tighten z up idx fl hup_sat hle) hlo_sat
    else
      have hge : fl + 1 ≤ z.getD idx 0 := by omega
      exact ihr up _ hck_r z hz hup_sat (satisfiesLowerAssoc_tighten z lo idx fl hlo_sat hge)

theorem checkSpTree_sound (K : Nat) (H : List (List (Nat × Int))) (target : List (Nat × Int)) (cutoff : Int)
    (t : SpFarkasTree)
    (hck : checkSpTree K H target cutoff t = true) :
    ∀ (z : List Int), z.length = H.length →
      l1Norm (vecSub (toDenseK K target) (matVecLeftK K z (H.map (toDenseK K)))) ≥ cutoff + 1 := by
  intro z hz
  simp only [checkSpTree, Bool.and_eq_true] at hck
  exact checkSpAux_sound K H.length H target cutoff [] [] t rfl hck.1.1 hck.1.2 hck.2 z hz
    (fun _ _ h => by simp only [optAssoc] at h; cases h)
    (fun _ _ h => by simp only [optAssoc] at h; cases h)

theorem sp_gens_farkas_lower_bound (K : Nat) (H_sp SC G_sp : List (List (Nat × Int)))
    (target : List (Nat × Int)) (cutoff : Int) (t : SpFarkasTree)
    (hsc : checkSparseGensChunk H_sp SC G_sp = true)
    (hft : checkSpTree K H_sp target cutoff t = true) :
    ∀ (coeffs : List Int), coeffs.length = G_sp.length →
      l1Norm (vecSub (toDenseK K target) (matVecLeftK K coeffs (G_sp.map (toDenseK K)))) ≥ cutoff + 1 := by
  intro coeffs hlen
  rcases checkSparseGens_basis_sound K H_sp SC G_sp hsc coeffs hlen with ⟨z, hz, heq⟩
  rw [heq]
  exact checkSpTree_sound K H_sp target cutoff t hft z hz

/-! Sparse witness upper-bound & 2*xi helper theorems -/

def l1Pairs : List (Nat × Int) → Int
  | [] => 0
  | (_, v) :: ps => (if v ≥ 0 then v else -v) + l1Pairs ps

theorem l1Norm_addAtK_zero (k : Nat) (v : Int) (xs : List Int) (hk : k < xs.length) (h0 : xs.getD k 0 = 0) :
    l1Norm (addAtK k v xs) = l1Norm xs + (if v ≥ 0 then v else -v) := by
  induction xs generalizing k with
  | nil => simp only [List.length_nil] at hk; cases hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getD_cons_zero] at h0
      subst h0
      simp only [addAtK, l1Norm, Int.zero_add]
      if hx : (0 : Int) ≥ 0 then
        simp only [hx, ↓reduceIte]
        omega
      else
        omega
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.getD_cons_succ] at h0
      simp only [addAtK, l1Norm]
      rw [ih k' (by omega) h0]
      omega

theorem l1Norm_toDenseK_sorted (K : Nat) (sp : List (Nat × Int))
    (hs : isStrictSorted sp = true) (hm : sp.all (fun p => p.1 < K) = true) :
    l1Norm (toDenseK K sp) = l1Pairs sp := by
  suffices h : ∀ (prev : Int) (acc : List Int), acc.length = K →
      isStrictSortedGt prev sp = true →
      (∀ (k : Nat), (k : Int) > prev → acc.getD k 0 = 0) →
      l1Norm (applyPairs acc sp) = l1Norm acc + l1Pairs sp by
    have h0 := h (-1) (zeroVec K) (zeroVec_length K) hs (fun (k : Nat) _ => zeroVec_getD K k)
    change l1Norm (toDenseK K sp) = l1Norm (zeroVec K) + l1Pairs sp at h0
    rw [zeroVec_l1Norm K] at h0
    omega
  clear hs
  induction sp with
  | nil =>
    intro prev acc _ _ _
    simp only [applyPairs, List.foldl_nil, l1Pairs, Int.add_zero]
  | cons p ps ih =>
    rcases p with ⟨i, v⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm
    intro prev acc hacc hsort hzero
    simp only [isStrictSortedGt, Bool.and_eq_true, decide_eq_true_eq] at hsort
    rw [applyPairs_cons]
    have hap_len : (applyPairs acc ps).length = K := by rw [applyPairs_length, hacc]
    have h0_i : (applyPairs acc ps).getD i 0 = 0 := by
      rw [getD_applyPairs_not_lt ps (i : Int) i acc hsort.2 (by omega)]
      exact hzero i (by omega)
    rw [l1Norm_addAtK_zero i v (applyPairs acc ps) (by omega) h0_i]
    rw [ih hm.2 (i : Int) acc hacc hsort.2 (fun k hk => hzero k (by omega))]
    simp only [l1Pairs]
    omega

theorem l1Norm_neg (xs : List Int) : l1Norm (scaleVec (-1) xs) = l1Norm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scaleVec, l1Norm, ih]
    if hx : x ≥ 0 then
      if hnx : (-1) * x ≥ 0 then
        have hx0 : x = 0 := by omega
        subst hx0; simp
      else
        simp only [hx, hnx, ↓reduceIte]
        omega
    else
      have hnx : (-1) * x ≥ 0 := by omega
      simp only [hx, hnx, ↓reduceIte]
      omega

theorem l1Norm_vecSub_eq_vecAdd_neg (a b : List Int) (hab : a.length = b.length) :
    l1Norm (vecSub a b) = l1Norm (vecAdd (scaleVec (-1) a) b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hab; cases hab
  | cons x xs ih =>
    cases b with
    | nil => simp only [List.length_nil, List.length_cons] at hab; cases hab
    | cons y ys =>
      simp only [List.length_cons] at hab
      simp only [vecSub, scaleVec, vecAdd, l1Norm]
      rw [ih ys (by omega)]
      have heq : (if x - y ≥ 0 then x - y else -(x - y)) =
          (if (-1) * x + y ≥ 0 then (-1) * x + y else -((-1) * x + y)) := by omega
      rw [heq]

theorem sp_witness_upper_bound (K : Nat) (G_sp : List (List (Nat × Int)))
    (w_coeffs rem_sp target : List (Nat × Int))
    (hw_bnds : w_coeffs.all (fun p => p.1 < G_sp.length) = true)
    (hrem_s : isStrictSorted rem_sp = true)
    (hrem_m : rem_sp.all (fun p => p.1 < K) = true)
    (heq_res : (addScaledPairs (-1) rem_sp (addScaledPairs (-1) target (sparseCombCanon w_coeffs G_sp []))).isEmpty = true) :
    ∃ coeffs : List Int, coeffs.length = G_sp.length ∧
      l1Norm (vecSub (toDenseK K target) (matVecLeftK K coeffs (G_sp.map (toDenseK K)))) = l1Pairs rem_sp := by
  have hGd : ∀ r ∈ G_sp.map (toDenseK K), r.length = K := by
    intro r hr; rcases List.mem_map.mp hr with ⟨sp, _, rfl⟩; exact toDenseK_length K sp
  have hz0 : ∃ z0 : List Int, z0.length = G_sp.length ∧
      toDenseK K [] = matVecLeftK K z0 (G_sp.map (toDenseK K)) :=
    ⟨zeroVec G_sp.length, zeroVec_length _, by
      change zeroVec K = _
      exact (matVecLeftK_zeroVec K (zeroVec G_sp.length) (G_sp.map (toDenseK K))
        (by simp only [List.length_map]) hGd).symm⟩
  rcases sparseCombCanon_in_span K w_coeffs G_sp hw_bnds [] hz0 with ⟨coeffs, hlen, hcomb⟩
  refine ⟨coeffs, hlen, ?_⟩
  have hres := empty_addScaledPairs_neg K rem_sp
    (addScaledPairs (-1) target (sparseCombCanon w_coeffs G_sp [])) heq_res
  rw [toDenseK_addScaledPairs, hcomb] at hres
  have hcomb_len : (matVecLeftK K coeffs (G_sp.map (toDenseK K))).length = K :=
    matVecLeftK_length K coeffs _ hGd
  have hneg_t_len : (scaleVec (-1) (toDenseK K target)).length = K := by
    rw [scaleVec_length, toDenseK_length]
  rw [l1Norm_vecSub_eq_vecAdd_neg (toDenseK K target) _ (by rw [toDenseK_length, hcomb_len]), ← hres]
  exact l1Norm_toDenseK_sorted K rem_sp hrem_s hrem_m

theorem sp_two_xi_in_span (K : Nat) (G_sp : List (List (Nat × Int)))
    (t_coeffs target : List (Nat × Int))
    (ht_bnds : t_coeffs.all (fun p => p.1 < G_sp.length) = true)
    (heq_res : (addScaledPairs (-2) target (sparseCombCanon t_coeffs G_sp [])).isEmpty = true) :
    ∃ coeffs : List Int, coeffs.length = G_sp.length ∧
      vecSub (scaleVec 2 (toDenseK K target)) (matVecLeftK K coeffs (G_sp.map (toDenseK K))) = zeroVec K := by
  have hGd : ∀ r ∈ G_sp.map (toDenseK K), r.length = K := by
    intro r hr; rcases List.mem_map.mp hr with ⟨sp, _, rfl⟩; exact toDenseK_length K sp
  have hz0 : ∃ z0 : List Int, z0.length = G_sp.length ∧
      toDenseK K [] = matVecLeftK K z0 (G_sp.map (toDenseK K)) :=
    ⟨zeroVec G_sp.length, zeroVec_length _, by
      change zeroVec K = _
      exact (matVecLeftK_zeroVec K (zeroVec G_sp.length) (G_sp.map (toDenseK K))
        (by simp only [List.length_map]) hGd).symm⟩
  rcases sparseCombCanon_in_span K t_coeffs G_sp ht_bnds [] hz0 with ⟨coeffs, hlen, hcomb⟩
  refine ⟨coeffs, hlen, ?_⟩
  have hempty : addScaledPairs (-2) target (sparseCombCanon t_coeffs G_sp []) = [] :=
    list_isEmpty_eq _ heq_res
  have hdense := congrArg (toDenseK K) hempty
  rw [toDenseK_addScaledPairs] at hdense
  change vecAdd (scaleVec (-2) (toDenseK K target)) (toDenseK K (sparseCombCanon t_coeffs G_sp [])) = zeroVec K at hdense
  have hscale : scaleVec (-1) (scaleVec 2 (toDenseK K target)) = scaleVec (-2) (toDenseK K target) := by
    rw [scaleVec_scaleVec]
    rfl
  rw [← hscale] at hdense
  have heq_vecs := vecAdd_neg_eq_zero K (scaleVec 2 (toDenseK K target))
    (toDenseK K (sparseCombCanon t_coeffs G_sp [])) (by rw [scaleVec_length, toDenseK_length]) (toDenseK_length K _) hdense
  rw [← hcomb, ← heq_vecs]
  have hsub_self : ∀ xs : List Int, vecSub xs xs = zeroVec xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs' ih =>
      simp only [vecSub, List.length_cons, zeroVec]
      rw [Int.sub_self, ih]
  rw [hsub_self, scaleVec_length, toDenseK_length]


def checkSplitComb (H : List (List (Nat × Int))) (acc : List (Nat × Int)) :
    List (List (Nat × Int)) → List (List (Nat × Int)) → List (Nat × Int) → Bool
  | [p], [], target =>
    p.all (fun x => x.1 < H.length) &&
    (addScaledPairs (-1) target (sparseCombCanon p H acc)).isEmpty
  | p :: ps, m :: ms, target =>
    p.all (fun x => x.1 < H.length) &&
    (sparseCombCanon p H acc == m) &&
    checkSplitComb H m ps ms target
  | _, _, _ => false

theorem checkSplitComb_sound (H : List (List (Nat × Int)))
    (parts mids : List (List (Nat × Int))) (target : List (Nat × Int)) :
    ∀ acc : List (Nat × Int),
      checkSplitComb H acc parts mids target = true →
      parts.flatten.all (fun x => x.1 < H.length) = true ∧
      (addScaledPairs (-1) target (sparseCombCanon parts.flatten H acc)).isEmpty = true := by
  induction parts generalizing mids with
  | nil =>
    intro acc hck
    cases mids <;> exact False.elim (Bool.false_ne_true hck)
  | cons p ps ih =>
    intro acc hck
    cases ps with
    | nil =>
      cases mids with
      | nil =>
        simp only [checkSplitComb, Bool.and_eq_true] at hck
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact hck
      | cons _ _ =>
        simp only [checkSplitComb, Bool.and_false] at hck
        exact False.elim (Bool.false_ne_true hck)
    | cons p2 ps2 =>
      cases mids with
      | nil => exact False.elim (Bool.false_ne_true hck)
      | cons m ms =>
        simp only [checkSplitComb, Bool.and_eq_true, beq_iff_eq] at hck
        have hp_bnds := hck.1.1
        have hm_eq := hck.1.2
        have h_rest := ih ms m hck.2
        rw [← hm_eq] at h_rest
        refine ⟨?_, ?_⟩
        · rw [List.flatten_cons, List.all_append, Bool.and_eq_true]
          exact ⟨hp_bnds, h_rest.1⟩
        · rw [List.flatten_cons, sparseCombCanon_append]
          exact h_rest.2

theorem checkOneSplitRow_to_chunk (H : List (List (Nat × Int)))
    (parts mids : List (List (Nat × Int))) (g : List (Nat × Int))
    (hck : checkSplitComb H [] parts mids g = true) :
    checkSparseGensChunk H [parts.flatten] [g] = true := by
  have h := checkSplitComb_sound H parts mids g [] hck
  simp only [checkSparseGensChunk, Bool.and_true, Bool.and_eq_true]
  exact ⟨h.1, h.2⟩

/-! =========================================================================
    PART 3: All-Quantified Algebraic Lower Bounds & M_11 Tower Theorems
    ========================================================================= -/

def chi4 (a : Int) : Int :=
  if a % 4 == 1 then 1 else if a % 4 == 3 then -1 else 0

def chi3 (a : Int) : Int :=
  if a % 3 == 1 then 1 else if a % 3 == 2 then -1 else 0

def linEval (f : Nat → Int) (idx : Nat) : List Int → Int
  | [] => 0
  | w :: ws => f idx * w + linEval f (idx + 1) ws

theorem linEval_zeroVec (f : Nat → Int) (idx K : Nat) :
    linEval f idx (zeroVec K) = 0 := by
  induction K generalizing idx with
  | zero => rfl
  | succ k' ih =>
    simp only [zeroVec, linEval]
    rw [Int.mul_zero, ih (idx + 1), Int.zero_add]

theorem linEval_scaleVec (f : Nat → Int) (c : Int) (idx : Nat) (xs : List Int) :
    linEval f idx (scaleVec c xs) = c * linEval f idx xs := by
  induction xs generalizing idx with
  | nil => simp only [scaleVec, linEval, Int.mul_zero]
  | cons x xs' ih =>
    simp only [scaleVec, linEval]
    rw [ih (idx + 1), Int.mul_add]
    have hcomm : f idx * (c * x) = c * (f idx * x) := by
      rw [← Int.mul_assoc, Int.mul_comm (f idx) c, Int.mul_assoc]
    rw [hcomm]

theorem linEval_vecAdd (f : Nat → Int) (idx : Nat) (a b : List Int) (hab : a.length = b.length) :
    linEval f idx (vecAdd a b) = linEval f idx a + linEval f idx b := by
  induction a generalizing idx b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hab; omega
  | cons x xs ih =>
    cases b with
    | nil => simp only [List.length_nil, List.length_cons] at hab; omega
    | cons y ys =>
      simp only [List.length_cons] at hab
      simp only [vecAdd, linEval]
      rw [ih (idx + 1) ys (Nat.succ.inj hab), Int.mul_add]
      omega

theorem linEval_vecSub (f : Nat → Int) (idx : Nat) (a b : List Int) (hab : a.length = b.length) :
    linEval f idx (vecSub a b) = linEval f idx a - linEval f idx b := by
  induction a generalizing idx b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hab; omega
  | cons x xs ih =>
    cases b with
    | nil => simp only [List.length_nil, List.length_cons] at hab; omega
    | cons y ys =>
      simp only [List.length_cons] at hab
      simp only [vecSub, linEval]
      rw [ih (idx + 1) ys (Nat.succ.inj hab), Int.mul_sub]
      omega

theorem linEval_matVecLeftK_mod (f : Nat → Int) (M : Int) (_hM : M > 0) (K idx : Nat)
    (coeffs : List Int) (Gens : List (List Int))
    (hGens : ∀ g ∈ Gens, g.length = K)
    (hg : ∀ g ∈ Gens, linEval f idx g % M = 0) :
    linEval f idx (matVecLeftK K coeffs Gens) % M = 0 := by
  induction coeffs generalizing Gens with
  | nil =>
    simp only [matVecLeftK, linEval_zeroVec]
    exact Int.zero_emod M
  | cons c cs ih =>
    cases Gens with
    | nil =>
      simp only [matVecLeftK, linEval_zeroVec]
      exact Int.zero_emod M
    | cons g gs =>
      have hg_len : g.length = K := hGens g List.mem_cons_self
      have hgs_len : ∀ g' ∈ gs, g'.length = K := fun g' hg' => hGens g' (List.mem_cons_of_mem g hg')
      have hg_mod : linEval f idx g % M = 0 := hg g List.mem_cons_self
      have hgs_mod : ∀ g' ∈ gs, linEval f idx g' % M = 0 := fun g' hg' => hg g' (List.mem_cons_of_mem g hg')
      have hsc_len : (scaleVec c g).length = K := by rw [scaleVec_length, hg_len]
      have htl_len : (matVecLeftK K cs gs).length = K := matVecLeftK_length K cs gs hgs_len
      simp only [matVecLeftK]
      rw [linEval_vecAdd f idx _ _ (by rw [hsc_len, htl_len])]
      rw [linEval_scaleVec]
      have hih := ih gs hgs_len hgs_mod
      have h1 : (c * linEval f idx g) % M = 0 := by
        rw [Int.mul_emod, hg_mod, Int.mul_zero, Int.zero_emod]
      rw [Int.add_emod, h1, hih, Int.add_zero, Int.zero_emod]

theorem linEval_mod_preserved (f : Nat → Int) (M : Int) (hM : M > 0) (K : Nat)
    (target : List Int) (Gens : List (List Int)) (r0 : Int)
    (htlen : target.length = K) (hGens : ∀ g ∈ Gens, g.length = K)
    (ht : linEval f 1 target % M = r0)
    (hg : ∀ g ∈ Gens, linEval f 1 g % M = 0) :
    ∀ coeffs : List Int, linEval f 1 (vecSub target (matVecLeftK K coeffs Gens)) % M = r0 := by
  intro coeffs
  have hmv_len : (matVecLeftK K coeffs Gens).length = K := matVecLeftK_length K coeffs Gens hGens
  rw [linEval_vecSub f 1 target (matVecLeftK K coeffs Gens) (by rw [htlen, hmv_len])]
  have hm := linEval_matVecLeftK_mod f M hM K 1 coeffs Gens hGens hg
  rw [Int.sub_emod, ht, hm, Int.sub_zero]
  have hrem0 : 0 ≤ linEval f 1 target % M := Int.emod_nonneg _ (by omega)
  have hrem1 : linEval f 1 target % M < M := Int.emod_lt_of_pos _ hM
  rw [← ht]
  exact Int.emod_eq_of_lt hrem0 hrem1

theorem chi4_bound_abs (a : Int) : -1 ≤ chi4 a ∧ chi4 a ≤ 1 := by
  unfold chi4
  if h1 : a % 4 = 1 then
    have hb1 : (a % 4 == 1) = true := beq_iff_eq.mpr h1
    simp only [hb1, ↓reduceIte]; exact ⟨by omega, by omega⟩
  else
    have hb1 : (a % 4 == 1) = false := beq_false_of_ne h1
    simp only [hb1, ↓reduceIte, Bool.false_eq_true]
    if h3 : a % 4 = 3 then
      have hb3 : (a % 4 == 3) = true := beq_iff_eq.mpr h3
      simp only [hb3, ↓reduceIte]; exact ⟨by omega, by omega⟩
    else
      have hb3 : (a % 4 == 3) = false := beq_false_of_ne h3
      simp only [hb3, ↓reduceIte, Bool.false_eq_true]; exact ⟨by omega, by omega⟩

theorem chi3_bound_abs (a : Int) : -1 ≤ chi3 a ∧ chi3 a ≤ 1 := by
  unfold chi3
  if h1 : a % 3 = 1 then
    have hb1 : (a % 3 == 1) = true := beq_iff_eq.mpr h1
    simp only [hb1, ↓reduceIte]; exact ⟨by omega, by omega⟩
  else
    have hb1 : (a % 3 == 1) = false := beq_false_of_ne h1
    simp only [hb1, ↓reduceIte, Bool.false_eq_true]
    if h2 : a % 3 = 2 then
      have hb2 : (a % 3 == 2) = true := beq_iff_eq.mpr h2
      simp only [hb2, ↓reduceIte]; exact ⟨by omega, by omega⟩
    else
      have hb2 : (a % 3 == 2) = false := beq_false_of_ne h2
      simp only [hb2, ↓reduceIte, Bool.false_eq_true]; exact ⟨by omega, by omega⟩

theorem linEval_unit_bound (f : Nat → Int) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (idx : Nat) (v : List Int) :
    -l1Norm v ≤ linEval f idx v ∧ linEval f idx v ≤ l1Norm v := by
  induction v generalizing idx with
  | nil => simp only [l1Norm, linEval]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | cons x xs ih =>
    have ih' := ih (idx + 1)
    have hfi := hf idx
    simp only [l1Norm, linEval]
    if hx : x ≥ 0 then
      simp only [hx, ↓reduceIte]
      have h1 : f idx * x ≤ 1 * x := Int.mul_le_mul_of_nonneg_right hfi.2 hx
      have h2 : (-1) * x ≤ f idx * x := Int.mul_le_mul_of_nonneg_right hfi.1 hx
      exact ⟨by omega, by omega⟩
    else
      simp only [hx, ↓reduceIte]
      have hneg : x ≤ 0 := by omega
      have h1 : 1 * x ≤ f idx * x := Int.mul_le_mul_of_nonpos_right hfi.2 hneg
      have h2 : f idx * x ≤ (-1) * x := Int.mul_le_mul_of_nonpos_right hfi.1 hneg
      exact ⟨by omega, by omega⟩

theorem chi4_term_tight_pos (j : Nat) (x : Int) (heq : chi4 (j : Int) * x = (if x ≥ 0 then x else -x)) :
    ((j : Int) * x - (if x ≥ 0 then x else -x)) % 4 = 0 := by
  unfold chi4 at heq
  have hmod : (j : Int) % 4 = 0 ∨ (j : Int) % 4 = 1 ∨ (j : Int) % 4 = 2 ∨ (j : Int) % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hb1 : ((j : Int) % 4 == 1) = false := beq_false_of_ne (by omega)
    have hb3 : ((j : Int) % 4 == 3) = false := beq_false_of_ne (by omega)
    simp only [hb1, hb3, Bool.false_eq_true, ↓reduceIte] at heq
    have hx0 : x = 0 := by
      if hx : x ≥ 0 then simp only [hx, ↓reduceIte] at heq; omega
      else simp only [hx, ↓reduceIte] at heq; omega
    subst hx0; simp only [Int.mul_zero]; rfl
  · have hb1 : ((j : Int) % 4 == 1) = true := beq_iff_eq.mpr hm
    simp only [hb1, ↓reduceIte] at heq
    if hx : x ≥ 0 then
      simp only [hx, ↓reduceIte]
      have hj : ∃ q : Int, (j : Int) = 4 * q + 1 := ⟨(j : Int) / 4, by omega⟩
      rcases hj with ⟨q, hq⟩
      rw [hq]
      have hid : (4 * q + 1) * x - x = 4 * (q * x) := by
        rw [Int.add_mul, Int.one_mul, Int.mul_assoc]
        omega
      rw [hid, Int.mul_emod_right]
    else
      simp only [hx, ↓reduceIte] at heq
      have hx0 : x = 0 := by omega
      omega
  · have hb1 : ((j : Int) % 4 == 1) = false := beq_false_of_ne (by omega)
    have hb3 : ((j : Int) % 4 == 3) = false := beq_false_of_ne (by omega)
    simp only [hb1, hb3, Bool.false_eq_true, ↓reduceIte] at heq
    have hx0 : x = 0 := by
      if hx : x ≥ 0 then simp only [hx, ↓reduceIte] at heq; omega
      else simp only [hx, ↓reduceIte] at heq; omega
    subst hx0; simp only [Int.mul_zero]; rfl
  · have hb1 : ((j : Int) % 4 == 1) = false := beq_false_of_ne (by omega)
    have hb3 : ((j : Int) % 4 == 3) = true := beq_iff_eq.mpr hm
    simp only [hb1, hb3, Bool.false_eq_true, ↓reduceIte] at heq
    if hx : x ≥ 0 then
      simp only [hx, ↓reduceIte] at heq
      have hx0 : x = 0 := by omega
      subst hx0; simp only [Int.mul_zero]; rfl
    else
      simp only [hx, ↓reduceIte]
      have hj : ∃ q : Int, (j : Int) = 4 * q + 3 := ⟨(j : Int) / 4, by omega⟩
      rcases hj with ⟨q, hq⟩
      rw [hq]
      have hid : (4 * q + 3) * x - (-x) = 4 * (q * x + x) := by
        rw [Int.add_mul, Int.mul_assoc, Int.mul_add]
        omega
      rw [hid, Int.mul_emod_right]

theorem chi4_term_tight_neg (j : Nat) (x : Int) (heq : chi4 (j : Int) * x = -(if x ≥ 0 then x else -x)) :
    ((j : Int) * x + (if x ≥ 0 then x else -x)) % 4 = 0 := by
  have heq_neg : chi4 (j : Int) * (-x) = (if -x ≥ 0 then -x else -(-x)) := by
    rw [Int.mul_neg]
    if hx : x ≥ 0 then
      if hx0 : x = 0 then subst hx0; simp
      else
        have hpos : x > 0 := by omega
        have hneg : ¬(-x ≥ 0) := by omega
        simp only [hx, hneg, ↓reduceIte] at heq ⊢
        omega
    else
      have hpos : -x ≥ 0 := by omega
      simp only [hx, hpos, ↓reduceIte] at heq ⊢
      omega
  have h1 := chi4_term_tight_pos j (-x) heq_neg
  have hrew : (j : Int) * (-x) - (if -x ≥ 0 then -x else -(-x)) = -((j : Int) * x + (if x ≥ 0 then x else -x)) := by
    rw [Int.mul_neg]
    if hx : x ≥ 0 then
      if hx0 : x = 0 then subst hx0; simp
      else
        have hneg : ¬(-x ≥ 0) := by omega
        simp only [hx, hneg, ↓reduceIte]; omega
    else
      have hpos : -x ≥ 0 := by omega
      simp only [hx, hpos, ↓reduceIte]; omega
  rw [hrew] at h1
  omega

theorem chi4_tight_mod4 (idx : Nat) (v : List Int) :
    (linEval (fun i => chi4 (i : Int)) idx v = l1Norm v →
      (linEval (fun i => (i : Int)) idx v - l1Norm v) % 4 = 0) ∧
    (linEval (fun i => chi4 (i : Int)) idx v = -l1Norm v →
      (linEval (fun i => (i : Int)) idx v + l1Norm v) % 4 = 0) := by
  induction v generalizing idx with
  | nil =>
    simp only [linEval, l1Norm]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons x xs ih =>
    have ih' := ih (idx + 1)
    have hrest := linEval_unit_bound (fun i => chi4 (i : Int)) (fun i => chi4_bound_abs (i : Int)) (idx + 1) xs
    have hterm : -(if x ≥ 0 then x else -x) ≤ chi4 (idx : Int) * x ∧ chi4 (idx : Int) * x ≤ (if x ≥ 0 then x else -x) := by
      have hc := chi4_bound_abs (idx : Int)
      if hx : x ≥ 0 then
        simp only [hx, ↓reduceIte]
        have _h1 := Int.mul_le_mul_of_nonneg_right hc.2 hx
        have _h2 := Int.mul_le_mul_of_nonneg_right hc.1 hx
        exact ⟨by omega, by omega⟩
      else
        simp only [hx, ↓reduceIte]
        have hneg : x ≤ 0 := by omega
        have _h2 := Int.mul_le_mul_of_nonpos_right hc.2 hneg
        have _h3 := Int.mul_le_mul_of_nonpos_right hc.1 hneg
        exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · intro hpos
      simp only [linEval, l1Norm] at hpos ⊢
      have htx : chi4 (idx : Int) * x = (if x ≥ 0 then x else -x) := by omega
      have hxs : linEval (fun i => chi4 (i : Int)) (idx + 1) xs = l1Norm xs := by omega
      have hm1 := chi4_term_tight_pos idx x htx
      have hm2 := ih'.1 hxs
      have hsplit : (idx : Int) * x + linEval (fun i => (i : Int)) (idx + 1) xs -
          ((if x ≥ 0 then x else -x) + l1Norm xs) =
          ((idx : Int) * x - (if x ≥ 0 then x else -x)) +
          (linEval (fun i => (i : Int)) (idx + 1) xs - l1Norm xs) := by omega
      rw [hsplit, Int.add_emod, hm1, hm2]
      rfl
    · intro hneg
      simp only [linEval, l1Norm] at hneg ⊢
      have htx : chi4 (idx : Int) * x = -(if x ≥ 0 then x else -x) := by omega
      have hxs : linEval (fun i => chi4 (i : Int)) (idx + 1) xs = -l1Norm xs := by omega
      have hm1 := chi4_term_tight_neg idx x htx
      have hm2 := ih'.2 hxs
      have hsplit : (idx : Int) * x + linEval (fun i => (i : Int)) (idx + 1) xs +
          ((if x ≥ 0 then x else -x) + l1Norm xs) =
          ((idx : Int) * x + (if x ≥ 0 then x else -x)) +
          (linEval (fun i => (i : Int)) (idx + 1) xs + l1Norm xs) := by omega
      rw [hsplit, Int.add_emod, hm1, hm2]
      rfl

theorem sumInts_l1Norm_parity (idx : Nat) (v : List Int) :
    (linEval (fun _ => 1) idx v - l1Norm v) % 2 = 0 := by
  induction v generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    simp only [linEval, l1Norm, Int.one_mul]
    have ih' := ih (idx + 1)
    if hx : x ≥ 0 then
      simp only [hx, ↓reduceIte]
      have hsp : x + linEval (fun _ => 1) (idx + 1) xs - (x + l1Norm xs) =
          linEval (fun _ => 1) (idx + 1) xs - l1Norm xs := by omega
      rw [hsp]; exact ih'
    else
      simp only [hx, ↓reduceIte]
      have hsp : x + linEval (fun _ => 1) (idx + 1) xs - (-x + l1Norm xs) =
          2 * x + (linEval (fun _ => 1) (idx + 1) xs - l1Norm xs) := by omega
      rw [hsp, Int.add_emod, Int.mul_emod_right, ih']
      rfl

theorem base_chi4_t1_lb7_sound (K : Nat) (halfQ : Int) (target : List Int) (Gens : List (List Int))
    (htlen : target.length = K) (hGens : ∀ g ∈ Gens, g.length = K)
    (hhq : halfQ % 4 = 2)
    (hchi_t : linEval (fun i => chi4 (i : Int)) 1 target % 12 = 6)
    (hchi_g : ∀ g ∈ Gens, linEval (fun i => chi4 (i : Int)) 1 g % 12 = 0)
    (ht1_t : (linEval (fun i => (i : Int)) 1 target + halfQ * linEval (fun _ => 1) 1 target) % 4 = 0)
    (ht1_g : ∀ g ∈ Gens, (linEval (fun i => (i : Int)) 1 g + halfQ * linEval (fun _ => 1) 1 g) % 4 = 0) :
    ∀ coeffs : List Int, l1Norm (vecSub target (matVecLeftK K coeffs Gens)) ≥ 7 := by
  intro coeffs
  let w := vecSub target (matVecLeftK K coeffs Gens)
  have hchi_w := linEval_mod_preserved (fun i => chi4 (i : Int)) 12 (by omega) K target Gens 6
    htlen hGens hchi_t hchi_g coeffs
  change linEval (fun i => chi4 (i : Int)) 1 w % 12 = 6 at hchi_w
  have hbnd := linEval_unit_bound (fun i => chi4 (i : Int)) (fun i => chi4_bound_abs (i : Int)) 1 w
  have _hnonneg := l1Norm_nonneg w
  have hge6 : l1Norm w ≥ 6 := by
    if h6 : l1Norm w ≥ 6 then exact h6
    else
      have _hle5 : l1Norm w ≤ 5 := by omega
      have _hq : linEval (fun i => chi4 (i : Int)) 1 w =
          12 * (linEval (fun i => chi4 (i : Int)) 1 w / 12) + 6 := by omega
      omega
  if hgt6 : l1Norm w ≥ 7 then
    exact hgt6
  else
    have hl1_eq6 : l1Norm w = 6 := by omega
    have ht1_lin : ∀ xs : List Int,
        linEval (fun i => (i : Int) + halfQ) 1 xs =
        linEval (fun i => (i : Int)) 1 xs + halfQ * linEval (fun _ => 1) 1 xs := by
      intro xs
      suffices hs : ∀ idx : Nat, linEval (fun i => (i : Int) + halfQ) idx xs =
          linEval (fun i => (i : Int)) idx xs + halfQ * linEval (fun _ => 1) idx xs from hs 1
      induction xs with
      | nil => intro _; simp only [linEval, Int.mul_zero, Int.add_zero]
      | cons y ys ihy =>
        intro idx
        simp only [linEval, Int.one_mul]
        rw [ihy (idx + 1), Int.add_mul, Int.mul_add]
        omega
    have ht1_w := linEval_mod_preserved (fun i => (i : Int) + halfQ) 4 (by omega) K target Gens 0
      htlen hGens (by rw [ht1_lin]; exact ht1_t) (fun g hg => by rw [ht1_lin]; exact ht1_g g hg) coeffs
    rw [ht1_lin] at ht1_w
    change (linEval (fun i => (i : Int)) 1 w + halfQ * linEval (fun _ => 1) 1 w) % 4 = 0 at ht1_w
    have hsum_par := sumInts_l1Norm_parity 1 w
    rw [hl1_eq6] at hsum_par
    have hhq_term : (halfQ * linEval (fun _ => 1) 1 w) % 4 = 0 := by
      let m := (linEval (fun _ => 1) 1 w - 6) / 2
      have hm : linEval (fun _ => 1) 1 w = 2 * m + 6 := by omega
      let q := halfQ / 4
      have hq : halfQ = 4 * q + 2 := by omega
      have hmul_eq : halfQ * linEval (fun _ => 1) 1 w = 4 * (q * (2 * m + 6) + (m + 3)) := by
        calc halfQ * linEval (fun _ => 1) 1 w
            = (4 * q + 2) * (2 * m + 6) := by rw [hq, hm]
          _ = 4 * q * (2 * m + 6) + 2 * (2 * m + 6) := Int.add_mul (4 * q) 2 (2 * m + 6)
          _ = 4 * (q * (2 * m + 6)) + (2 * (2 * m) + 2 * 6) := by
              rw [Int.mul_assoc 4 q (2 * m + 6), Int.mul_add 2 (2 * m) 6]
          _ = 4 * (q * (2 * m + 6)) + 4 * (m + 3) := by
              have h2m : 2 * (2 * m) + 2 * 6 = 4 * (m + 3) := by omega
              rw [h2m]
          _ = 4 * (q * (2 * m + 6) + (m + 3)) := (Int.mul_add 4 _ _).symm
      rw [hmul_eq, Int.mul_emod_right]
    have _hwt_mod2 : linEval (fun i => (i : Int)) 1 w % 4 = 2 := by
      have htight := chi4_tight_mod4 1 w
      if hpos_chi : linEval (fun i => chi4 (i : Int)) 1 w ≥ 0 then
        have hpos := htight.1 (by omega)
        omega
      else
        have hneg := htight.2 (by omega)
        omega
    omega

theorem base_chi3_parity_lb10_sound (K : Nat) (target : List Int) (Gens : List (List Int))
    (htlen : target.length = K) (hGens : ∀ g ∈ Gens, g.length = K)
    (hchi_t : linEval (fun i => chi3 (i : Int)) 1 target % 18 = 9)
    (hchi_g : ∀ g ∈ Gens, linEval (fun i => chi3 (i : Int)) 1 g % 18 = 0)
    (hsum_t : linEval (fun _ => 1) 1 target % 2 = 0)
    (hsum_g : ∀ g ∈ Gens, linEval (fun _ => 1) 1 g % 2 = 0) :
    ∀ coeffs : List Int, l1Norm (vecSub target (matVecLeftK K coeffs Gens)) ≥ 10 := by
  intro coeffs
  let w := vecSub target (matVecLeftK K coeffs Gens)
  have hchi_w := linEval_mod_preserved (fun i => chi3 (i : Int)) 18 (by omega) K target Gens 9
    htlen hGens hchi_t hchi_g coeffs
  have hsum_w := linEval_mod_preserved (fun _ => 1) 2 (by omega) K target Gens 0
    htlen hGens hsum_t hsum_g coeffs
  change linEval (fun i => chi3 (i : Int)) 1 w % 18 = 9 at hchi_w
  change linEval (fun _ => 1) 1 w % 2 = 0 at hsum_w
  have hbnd := linEval_unit_bound (fun i => chi3 (i : Int)) (fun i => chi3_bound_abs (i : Int)) 1 w
  have hpar := sumInts_l1Norm_parity 1 w
  have _hnonneg := l1Norm_nonneg w
  have heven : l1Norm w % 2 = 0 := by omega
  if hge10 : l1Norm w ≥ 10 then
    exact hge10
  else
    have hle8 : l1Norm w ≤ 8 := by omega
    have _hq : linEval (fun i => chi3 (i : Int)) 1 w =
        18 * (linEval (fun i => chi3 (i : Int)) 1 w / 18) + 9 := by omega
    omega

theorem base_chi4_lb8_sound (K : Nat) (target : List Int) (Gens : List (List Int))
    (htlen : target.length = K) (hGens : ∀ g ∈ Gens, g.length = K)
    (hchi_t : linEval (fun i => chi4 (i : Int)) 1 target % 16 = 8)
    (hchi_g : ∀ g ∈ Gens, linEval (fun i => chi4 (i : Int)) 1 g % 16 = 0) :
    ∀ coeffs : List Int, l1Norm (vecSub target (matVecLeftK K coeffs Gens)) ≥ 8 := by
  intro coeffs
  let w := vecSub target (matVecLeftK K coeffs Gens)
  have hchi_w := linEval_mod_preserved (fun i => chi4 (i : Int)) 16 (by omega) K target Gens 8
    htlen hGens hchi_t hchi_g coeffs
  change linEval (fun i => chi4 (i : Int)) 1 w % 16 = 8 at hchi_w
  have hbnd := linEval_unit_bound (fun i => chi4 (i : Int)) (fun i => chi4_bound_abs (i : Int)) 1 w
  have _hnonneg := l1Norm_nonneg w
  if hge8 : l1Norm w ≥ 8 then
    exact hge8
  else
    have _hle7 : l1Norm w ≤ 7 := by omega
    have _hq : linEval (fun i => chi4 (i : Int)) 1 w =
        16 * (linEval (fun i => chi4 (i : Int)) 1 w / 16) + 8 := by omega
    omega

/-! All-k M_11 Tower Theorems for q = 44 (d = 44*k, 11 ∤ k) -/

theorem nat_dvd_sub_mul {m t x : Nat} (hm : 0 < m) (hx : x ≤ m * t) :
    (m * t - x) % m = 0 ↔ x % m = 0 := by
  constructor
  · intro hsub
    let y := m * t - x
    have hy0 : y % m = 0 := hsub
    have hy_eq : y = m * (y / m) := by
      have hdam := Nat.div_add_mod y m; rw [hy0, Nat.add_zero] at hdam; exact hdam.symm
    have hy_le : m * (y / m) ≤ m * t := by rw [← hy_eq]; exact Nat.sub_le (m * t) x
    have hq_le : y / m ≤ t := Nat.le_of_mul_le_mul_left hy_le hm
    have hx_eq : x = m * (t - y / m) := by
      rw [Nat.mul_sub_left_distrib, ← hy_eq]; omega
    rw [hx_eq, Nat.mul_mod_right]
  · intro hx0
    have hx_eq : x = m * (x / m) := by
      have hdam := Nat.div_add_mod x m; rw [hx0, Nat.add_zero] at hdam; exact hdam.symm
    have hx_le : m * (x / m) ≤ m * t := by rw [← hx_eq]; exact hx
    have hq_le : x / m ≤ t := Nat.le_of_mul_le_mul_left hx_le hm
    have hsub_eq : m * t - x = m * (t - x / m) := by
      rw [Nat.mul_sub_left_distrib, ← hx_eq]
    rw [hsub_eq, Nat.mul_mod_right]

def m11Bit (k a : Nat) : Int :=
  if a % (44 * k) != 0 && a % (4 * k) == 0 then 1 else 0

theorem m11Bit_half (k : Nat) (hk : k ≥ 1) : m11Bit k (22 * k) = 0 := by
  unfold m11Bit
  have h22_decomp : 22 * k = (4 * k) * 5 + 2 * k := by
    calc 22 * k = (4 * 5 + 2) * k := rfl
      _ = 4 * 5 * k + 2 * k := Nat.add_mul (4 * 5) 2 k
      _ = (4 * k) * 5 + 2 * k := by rw [Nat.mul_right_comm 4 5 k]
  have hmod : (22 * k) % (4 * k) ≠ 0 := by
    rw [h22_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * k < 4 * k)]
    omega
  have hb : ((22 * k) % (4 * k) == 0) = false := beq_false_of_ne hmod
  simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem m11_annihilates_D_all_k (k a : Nat) (hk : k ≥ 1) (ha0 : 0 < a) (ha1 : a < 44 * k) :
    (m11Bit k a + m11Bit k (44 * k - a)) % 2 = 0 := by
  unfold m11Bit
  have ha_ne0 : a % (44 * k) ≠ 0 := by rw [Nat.mod_eq_of_lt ha1]; omega
  have hsub_ne0 : (44 * k - a) % (44 * k) ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ha_b : (a % (44 * k) != 0) = true := by
    simp only [bne_iff_ne, ne_eq]; exact ha_ne0
  have hsub_b : ((44 * k - a) % (44 * k) != 0) = true := by
    simp only [bne_iff_ne, ne_eq]; exact hsub_ne0
  simp only [ha_b, hsub_b, Bool.true_and]
  have h44_4 : 44 * k = (4 * k) * 11 := by
    calc 44 * k = (4 * 11) * k := rfl
      _ = 4 * (11 * k) := Nat.mul_assoc 4 11 k
      _ = 4 * (k * 11) := by rw [Nat.mul_comm 11 k]
      _ = (4 * k) * 11 := (Nat.mul_assoc 4 k 11).symm
  have hiff := nat_dvd_sub_mul (by omega : 0 < 4 * k) (by rw [← h44_4]; exact Nat.le_of_lt ha1 : a ≤ (4 * k) * 11)
  rw [← h44_4] at hiff
  if hdiv : a % (4 * k) = 0 then
    have hsdiv : (44 * k - a) % (4 * k) = 0 := hiff.mpr hdiv
    have h1 : (a % (4 * k) == 0) = true := beq_iff_eq.mpr hdiv
    have h2 : ((44 * k - a) % (4 * k) == 0) = true := beq_iff_eq.mpr hsdiv
    simp only [h1, h2, ↓reduceIte]; rfl
  else
    have hsndiv : (44 * k - a) % (4 * k) ≠ 0 := fun h => hdiv (hiff.mp h)
    have h1 : (a % (4 * k) == 0) = false := beq_false_of_ne hdiv
    have h2 : ((44 * k - a) % (4 * k) == 0) = false := beq_false_of_ne hsndiv
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl

theorem m11_annihilates_s2_all_k (k i : Nat) (hk : k ≥ 1) (hi0 : 0 < i) (hi1 : i < 44 * k)
    (h2i : (2 * i) % (44 * k) ≠ 0) :
    (m11Bit k i + m11Bit k (22 * k + i) + m11Bit k (44 * k - (2 * i) % (44 * k)) + m11Bit k (22 * k)) % 2 = 0 := by
  rw [m11Bit_half k hk]
  unfold m11Bit
  have hi_ne0 : i % (44 * k) ≠ 0 := by rw [Nat.mod_eq_of_lt hi1]; omega
  have h22_ne0 : (22 * k + i) % (44 * k) ≠ 0 := by
    intro h
    let q := (22 * k + i) / (44 * k)
    have hq_eq : 22 * k + i = (44 * k) * q := by
      have hdam := Nat.div_add_mod (22 * k + i) (44 * k)
      rw [h, Nat.add_zero] at hdam
      exact hdam.symm
    have hq_ne0 : q ≠ 0 := by
      intro hq0; rw [hq0, Nat.mul_zero] at hq_eq; omega
    have hq_lt2 : q < 2 := by
      if hq2 : 2 ≤ q then
        have hle2 : 88 * k ≤ (44 * k) * q := by
          calc 88 * k = (44 * k) * 2 := by omega
            _ ≤ (44 * k) * q := Nat.mul_le_mul_left (44 * k) hq2
        rw [← hq_eq] at hle2
        exact False.elim (Nat.not_lt_of_le hle2 (by omega))
      else exact Nat.lt_of_not_le hq2
    have hq1 : q = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hq_lt2) (Nat.pos_of_ne_zero hq_ne0)
    rw [hq1, Nat.mul_one] at hq_eq
    have heq2i : 2 * i = 44 * k := by omega
    rw [heq2i, Nat.mod_self] at h2i
    exact h2i rfl
  have h44_ne0 : (44 * k - (2 * i) % (44 * k)) % (44 * k) ≠ 0 := by
    have hlt : (2 * i) % (44 * k) < 44 * k := Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hb1 : (i % (44 * k) != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact hi_ne0
  have hb2 : ((22 * k + i) % (44 * k) != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact h22_ne0
  have hb3 : ((44 * k - (2 * i) % (44 * k)) % (44 * k) != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact h44_ne0
  simp only [hb1, hb2, hb3, Bool.true_and]
  have h44_4 : 44 * k = (4 * k) * 11 := by
    calc 44 * k = (4 * 11) * k := rfl
      _ = 4 * (11 * k) := Nat.mul_assoc 4 11 k
      _ = 4 * (k * 11) := by rw [Nat.mul_comm 11 k]
      _ = (4 * k) * 11 := (Nat.mul_assoc 4 k 11).symm
  have hmod2k : (2 * i) % (44 * k) % (4 * k) = (2 * i) % (4 * k) :=
    Nat.mod_mod_of_dvd (2 * i) ⟨11, h44_4⟩
  have h4k_sub : (44 * k - (2 * i) % (44 * k)) % (4 * k) = 0 ↔ (2 * i) % (4 * k) = 0 := by
    have hlt : (2 * i) % (44 * k) < 44 * k := Nat.mod_lt _ (by omega)
    have hiff := nat_dvd_sub_mul (by omega : 0 < 4 * k)
      (by rw [← h44_4]; exact Nat.le_of_lt hlt : (2 * i) % (44 * k) ≤ (4 * k) * 11)
    rw [← h44_4, hmod2k] at hiff
    exact hiff
  have h22_decomp : (4 * k) * 5 + 2 * k = 22 * k := by
    calc (4 * k) * 5 + 2 * k = 4 * 5 * k + 2 * k := by rw [Nat.mul_right_comm 4 k 5]
      _ = (4 * 5 + 2) * k := (Nat.add_mul (4 * 5) 2 k).symm
      _ = 22 * k := rfl
  have _hr_lt : i % (4 * k) < 4 * k := Nat.mod_lt _ (by omega)
  if h0 : i % (4 * k) = 0 then
    have h22 : (22 * k + i) % (4 * k) ≠ 0 := by
      rw [← h22_decomp, Nat.add_assoc, Nat.mul_add_mod, Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : 2 * k < 4 * k)]
      omega
    have h2 : (2 * i) % (4 * k) = 0 := by
      have hi_eq : (4 * k) * (i / (4 * k)) = i := by
        have h := Nat.div_add_mod i (4 * k); rw [h0, Nat.add_zero] at h; exact h
      have h2i_eq : (4 * k) * (2 * (i / (4 * k))) = 2 * i := by
        rw [Nat.mul_left_comm, hi_eq]
      rw [← h2i_eq, Nat.mul_mod_right]
    have h3 : (44 * k - (2 * i) % (44 * k)) % (4 * k) = 0 := h4k_sub.mpr h2
    simp only [beq_iff_eq.mpr h0, beq_false_of_ne h22, beq_iff_eq.mpr h3, eq_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  else if h2k : i % (4 * k) = 2 * k then
    have h22 : (22 * k + i) % (4 * k) = 0 := by
      have hi_eq : (4 * k) * (i / (4 * k)) + 2 * k = i := by
        have h := Nat.div_add_mod i (4 * k); rw [h2k] at h; exact h
      have hsum : (4 * k) * (5 + i / (4 * k) + 1) = 22 * k + i := by
        calc (4 * k) * (5 + i / (4 * k) + 1)
            = (4 * k) * 5 + (4 * k) * (i / (4 * k)) + (4 * k) * 1 := by
                rw [Nat.mul_add (4 * k), Nat.mul_add (4 * k)]
          _ = ((4 * k) * 5 + 2 * k) + ((4 * k) * (i / (4 * k)) + 2 * k) := by
                rw [Nat.mul_one]; omega
          _ = 22 * k + i := by rw [h22_decomp, hi_eq]
      rw [← hsum, Nat.mul_mod_right]
    have h2 : (2 * i) % (4 * k) = 0 := by
      have hi_eq : (4 * k) * (i / (4 * k)) + 2 * k = i := by
        have h := Nat.div_add_mod i (4 * k); rw [h2k] at h; exact h
      have h2i_eq : (4 * k) * (2 * (i / (4 * k)) + 1) = 2 * i := by
        calc (4 * k) * (2 * (i / (4 * k)) + 1)
            = (4 * k) * (2 * (i / (4 * k))) + (4 * k) * 1 := Nat.mul_add _ _ _
          _ = 2 * ((4 * k) * (i / (4 * k))) + 2 * (2 * k) := by
                rw [Nat.mul_left_comm (4 * k) 2, Nat.mul_one]; omega
          _ = 2 * ((4 * k) * (i / (4 * k)) + 2 * k) := (Nat.mul_add 2 _ _).symm
          _ = 2 * i := by rw [hi_eq]
      rw [← h2i_eq, Nat.mul_mod_right]
    have h3 : (44 * k - (2 * i) % (44 * k)) % (4 * k) = 0 := h4k_sub.mpr h2
    simp only [beq_false_of_ne h0, beq_iff_eq.mpr h22, beq_iff_eq.mpr h3, eq_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  else
    have h22 : (22 * k + i) % (4 * k) ≠ 0 := by
      intro hc
      have hred : (2 * k + i % (4 * k)) % (4 * k) = 0 := by
        rw [← h22_decomp, Nat.add_assoc, Nat.mul_add_mod] at hc
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * k < 4 * k)] at hc
        exact hc
      if hlt : 2 * k + i % (4 * k) < 4 * k then
        rw [Nat.mod_eq_of_lt hlt] at hred; omega
      else
        have hsub_lt : 2 * k + i % (4 * k) - 4 * k < 4 * k := by omega
        have heq_sub : (2 * k + i % (4 * k)) % (4 * k) = 2 * k + i % (4 * k) - 4 * k := by
          have h1 : 4 * k + (2 * k + i % (4 * k) - 4 * k) = 2 * k + i % (4 * k) := by omega
          calc (2 * k + i % (4 * k)) % (4 * k)
              = (4 * k + (2 * k + i % (4 * k) - 4 * k)) % (4 * k) := by rw [h1]
            _ = (2 * k + i % (4 * k) - 4 * k) % (4 * k) := Nat.add_mod_left _ _
            _ = 2 * k + i % (4 * k) - 4 * k := Nat.mod_eq_of_lt hsub_lt
        rw [heq_sub] at hred
        omega
    have h2 : (2 * i) % (4 * k) ≠ 0 := by
      intro hc
      have hhi : (4 * k) * (i / (4 * k)) + i % (4 * k) = i := Nat.div_add_mod i (4 * k)
      have hred : (2 * (i % (4 * k))) % (4 * k) = 0 := by
        rw [← hhi, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (4 * k), Nat.mul_assoc, Nat.mul_add_mod] at hc
        exact hc
      if hlt : 2 * (i % (4 * k)) < 4 * k then
        rw [Nat.mod_eq_of_lt hlt] at hred; omega
      else
        have hsub_lt : 2 * (i % (4 * k)) - 4 * k < 4 * k := by omega
        have heq_sub : (2 * (i % (4 * k))) % (4 * k) = 2 * (i % (4 * k)) - 4 * k := by
          have h1 : 4 * k + (2 * (i % (4 * k)) - 4 * k) = 2 * (i % (4 * k)) := by omega
          calc (2 * (i % (4 * k))) % (4 * k)
              = (4 * k + (2 * (i % (4 * k)) - 4 * k)) % (4 * k) := by rw [h1]
            _ = (2 * (i % (4 * k)) - 4 * k) % (4 * k) := Nat.add_mod_left _ _
            _ = 2 * (i % (4 * k)) - 4 * k := Nat.mod_eq_of_lt hsub_lt
        rw [heq_sub] at hred
        omega
    have h3 : (44 * k - (2 * i) % (44 * k)) % (4 * k) ≠ 0 := fun hc => h2 (h4k_sub.mp hc)
    simp only [beq_false_of_ne h0, beq_false_of_ne h22, beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
    rfl

def inv11Factor (r : Nat) : Nat :=
  match r with
  | 1 => 10
  | 2 => 5
  | 3 => 7
  | 4 => 8
  | 5 => 2
  | 6 => 9
  | 7 => 3
  | 8 => 4
  | 9 => 6
  | 10 => 1
  | _ => 0

theorem inv11Factor_mod (r : Nat) (hr0 : r ≠ 0) (hr11 : r < 11) :
    (1 + inv11Factor r * r) % 11 = 0 := by
  match r with
  | 0 => exact False.elim (hr0 rfl)
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | _ + 11 => omega

def inv11Mod (m : Nat) : Nat := (1 + inv11Factor (m % 11) * m) / 11

theorem inv11Mod_spec (m : Nat) (hm : m ≥ 2) (hm11 : m % 11 ≠ 0) :
    (11 * inv11Mod m) % m = 1 := by
  have h11 : (1 + inv11Factor (m % 11) * m) % 11 = 0 := by
    have hdm : 11 * (m / 11) + m % 11 = m := Nat.div_add_mod m 11
    have hdec : 1 + inv11Factor (m % 11) * m =
        11 * (inv11Factor (m % 11) * (m / 11)) + (1 + inv11Factor (m % 11) * (m % 11)) := by
      calc 1 + inv11Factor (m % 11) * m
          = 1 + inv11Factor (m % 11) * (11 * (m / 11) + m % 11) := by rw [hdm]
        _ = 1 + (inv11Factor (m % 11) * (11 * (m / 11)) + inv11Factor (m % 11) * (m % 11)) := by
              rw [Nat.mul_add]
        _ = 11 * (inv11Factor (m % 11) * (m / 11)) + (1 + inv11Factor (m % 11) * (m % 11)) := by
              rw [Nat.mul_left_comm (inv11Factor (m % 11)) 11 (m / 11)]; omega
    rw [hdec, Nat.mul_add_mod]
    exact inv11Factor_mod (m % 11) hm11 (Nat.mod_lt m (by omega))
  have hdam : 11 * inv11Mod m = 1 + inv11Factor (m % 11) * m := by
    unfold inv11Mod
    have h := Nat.div_add_mod (1 + inv11Factor (m % 11) * m) 11
    rw [h11, Nat.add_zero] at h
    exact h
  rw [hdam, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem s11_hi4k (k i : Nat) (_hk : k ≥ 1)
    (hvalid : ∀ j : Nat, j < 11 → (4 * k * j + i) % (44 * k) ≠ 0) :
    i % (4 * k) ≠ 0 := by
  have h44_4 : 44 * k = (4 * k) * 11 := by
    calc 44 * k = (4 * 11) * k := rfl
      _ = 4 * (11 * k) := Nat.mul_assoc 4 11 k
      _ = 4 * (k * 11) := by rw [Nat.mul_comm 11 k]
      _ = (4 * k) * 11 := (Nat.mul_assoc 4 k 11).symm
  intro hdiv
  let q := (i / (4 * k)) % 11
  let j0 := (11 - q) % 11
  have hj0 : j0 < 11 := Nat.mod_lt _ (by omega)
  have hzero := hvalid j0 hj0
  apply hzero
  have h4k_mul : 4 * k * (i / (4 * k)) = i := by
    have hdam := Nat.div_add_mod i (4 * k); rw [hdiv, Nat.add_zero] at hdam; exact hdam
  have hsum : 4 * k * (j0 + i / (4 * k)) = 4 * k * j0 + i := by
    calc 4 * k * (j0 + i / (4 * k))
        = 4 * k * j0 + 4 * k * (i / (4 * k)) := Nat.mul_add _ _ _
      _ = 4 * k * j0 + i := by rw [h4k_mul]
  have h11 : (j0 + i / (4 * k)) % 11 = 0 := by
    dsimp [j0, q]; omega
  let t := (j0 + i / (4 * k)) / 11
  have ht : j0 + i / (4 * k) = 11 * t := by
    have hdam := Nat.div_add_mod (j0 + i / (4 * k)) 11
    rw [h11, Nat.add_zero] at hdam
    exact hdam.symm
  rw [← hsum, ht]
  have hmul : 4 * k * (11 * t) = (44 * k) * t := by
    calc 4 * k * (11 * t) = (4 * k * 11) * t := (Nat.mul_assoc (4 * k) 11 t).symm
      _ = (44 * k) * t := by rw [← h44_4]
  rw [hmul, Nat.mul_mod_right]

theorem s11_h11i_ne (k i : Nat) (hk : k ≥ 1) (hk11 : k % 11 ≠ 0) (hi4k : i % (4 * k) ≠ 0) :
    (44 * k - (11 * i) % (44 * k)) % (4 * k) ≠ 0 := by
  have h44_4 : 44 * k = (4 * k) * 11 := by
    calc 44 * k = (4 * 11) * k := rfl
      _ = 4 * (11 * k) := Nat.mul_assoc 4 11 k
      _ = 4 * (k * 11) := by rw [Nat.mul_comm 11 k]
      _ = (4 * k) * 11 := (Nat.mul_assoc 4 k 11).symm
  have hlt : (11 * i) % (44 * k) < 44 * k := Nat.mod_lt _ (by omega)
  intro hsub
  have hiff := nat_dvd_sub_mul (by omega : 0 < 4 * k)
    (by rw [← h44_4]; exact Nat.le_of_lt hlt : (11 * i) % (44 * k) ≤ (4 * k) * 11)
  rw [← h44_4, Nat.mod_mod_of_dvd (11 * i) ⟨11, h44_4⟩] at hiff
  have h11_4k : (11 * i) % (4 * k) = 0 := hiff.mp hsub
  have h4k_11 : (4 * k) % 11 ≠ 0 := by
    have hr : (4 * k) % 11 = (4 * (k % 11)) % 11 := by
      have hdm := Nat.div_add_mod k 11
      calc (4 * k) % 11
          = (4 * (11 * (k / 11) + k % 11)) % 11 := by rw [hdm]
        _ = (11 * (4 * (k / 11)) + 4 * (k % 11)) % 11 := by
              rw [Nat.mul_add, Nat.mul_left_comm 4 11 (k / 11)]
        _ = (4 * (k % 11)) % 11 := Nat.mul_add_mod _ _ _
    rw [hr]
    have _hlt11 : k % 11 < 11 := Nat.mod_lt k (by omega)
    match hrk : k % 11 with
    | 0 => exact False.elim (hk11 hrk)
    | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide | 7 => decide | 8 => decide | 9 => decide | 10 => decide
    | _ + 11 => omega
  have hc : (11 * inv11Mod (4 * k)) % (4 * k) = 1 :=
    inv11Mod_spec (4 * k) (by omega) h4k_11
  have hmul : (inv11Mod (4 * k) * (11 * i)) % (4 * k) = 0 := by
    rw [Nat.mul_mod, h11_4k, Nat.mul_zero, Nat.zero_mod]
  have hre : inv11Mod (4 * k) * (11 * i) = (11 * inv11Mod (4 * k)) * i := by
    rw [← Nat.mul_assoc, Nat.mul_comm (inv11Mod (4 * k)) 11]
  rw [hre, Nat.mul_mod, hc, Nat.one_mul, Nat.mod_mod] at hmul
  exact hi4k hmul

theorem m11_annihilates_s11_all_k (k i : Nat) (hk : k ≥ 1) (hk11 : k % 11 ≠ 0)
    (hvalid : ∀ j : Nat, j < 11 → (4 * k * j + i) % (44 * k) ≠ 0) :
    ((List.range 11).foldl (fun acc j => acc + m11Bit k (4 * k * j + i)) 0 +
      m11Bit k (44 * k - (11 * i) % (44 * k))) % 2 = 0 := by
  have hi4k : i % (4 * k) ≠ 0 := s11_hi4k k i hk hvalid
  have hall_j : ∀ j : Nat, m11Bit k (4 * k * j + i) = 0 := by
    intro j
    unfold m11Bit
    have hmod : (4 * k * j + i) % (4 * k) = i % (4 * k) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    have hne : (4 * k * j + i) % (4 * k) ≠ 0 := by rw [hmod]; exact hi4k
    have hb : ((4 * k * j + i) % (4 * k) == 0) = false := beq_false_of_ne hne
    simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hfold0 : ∀ (xs : List Nat) (acc : Int),
      (xs.foldl (fun a j => a + m11Bit k (4 * k * j + i)) acc) = acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs' ih =>
      intro acc
      simp only [List.foldl_cons, hall_j x, Int.add_zero]
      exact ih acc
  rw [hfold0]
  have h11i_ne : (44 * k - (11 * i) % (44 * k)) % (4 * k) ≠ 0 :=
    s11_h11i_ne k i hk hk11 hi4k
  unfold m11Bit
  have hb : ((44 * k - (11 * i) % (44 * k)) % (4 * k) == 0) = false := beq_false_of_ne h11i_ne
  simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! All-k xi_44 M_11 proof: xi_44_sp has ONLY index 19 (1-based a = 20) divisible by 4 -/

def xi44_base_sp : List (Nat × Int) :=
  [(0, 1), (1, -1), (2, -1), (4, 1), (5, 1), (6, -1), (9, -1), (10, -1), (12, 1), (13, 1), (17, 1), (19, 1)]

def m11SignedSum (k : Nat) (sp : List (Nat × Int)) : Int :=
  sp.foldl (fun acc (idx, w) => if (idx + 1) % (4 * k) == 0 then acc + w else acc) 0

def liftPairsSimple (k : Nat) (sp : List (Nat × Int)) : List (Nat × Int) :=
  sp.map (fun (idx, w) => (k * (idx + 1) - 1, w))

theorem m11SignedSum_liftPairsSimple (k : Nat) (hk : k ≥ 1) :
    ∀ (sp : List (Nat × Int)) (acc : Int),
      (liftPairsSimple k sp).foldl (fun a (idx, w) => if (idx + 1) % (4 * k) == 0 then a + w else a) acc =
      sp.foldl (fun a (idx, w) => if (idx + 1) % 4 == 0 then a + w else a) acc := by
  intro sp
  induction sp with
  | nil => intro acc; rfl
  | cons p ps ih =>
    intro acc
    have hstep : k * (p.1 + 1) ≥ 1 := Nat.mul_pos hk (Nat.succ_pos p.1)
    have hadd : k * (p.1 + 1) - 1 + 1 = k * (p.1 + 1) := Nat.sub_add_cancel hstep
    have hdiv : ((k * (p.1 + 1)) % (4 * k) == 0) = ((p.1 + 1) % 4 == 0) := by
      have hm : 4 * k = k * 4 := Nat.mul_comm 4 k
      rw [hm, Nat.mul_mod_mul_left]
      if hz : (p.1 + 1) % 4 = 0 then
        have hkz : k * ((p.1 + 1) % 4) = 0 := by rw [hz, Nat.mul_zero]
        rw [beq_iff_eq.mpr hkz, beq_iff_eq.mpr hz]
      else
        have hknz : k * ((p.1 + 1) % 4) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hk (Nat.pos_of_ne_zero hz))
        rw [beq_false_of_ne hknz, beq_false_of_ne hz]
    simp only [liftPairsSimple, List.map_cons, List.foldl_cons]
    rw [hadd, hdiv]
    exact ih _

theorem m11_xi44_lift_odd_all_k (k : Nat) (hk : k ≥ 1) :
    m11SignedSum k (liftPairsSimple k xi44_base_sp) % 2 = 1 := by
  unfold m11SignedSum
  rw [m11SignedSum_liftPairsSimple k hk xi44_base_sp 0]
  rfl

/-! General s_{p, i} annihilation by M_11 for k = q * p with 11 ∤ p (exact for ALL k with 11 ∤ k) -/

theorem range_foldl_zero (f : Nat → Int) (n : Nat) (hf : ∀ j < n, f j = 0) :
    ∀ acc : Int, (List.range n).foldl (fun a j => a + f j) acc = acc := by
  induction n with
  | zero => intro acc; rfl
  | succ n' ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) acc,
        List.foldl_cons, List.foldl_nil, hf n' (Nat.lt_succ_self n'), Int.add_zero]

theorem range_foldl_indicator (f : Nat → Int) (n j0 : Nat) (hj0 : j0 < n) (hfj0 : f j0 = 1)
    (hfother : ∀ j < n, j ≠ j0 → f j = 0) :
    ∀ acc : Int, (List.range n).foldl (fun a j => a + f j) acc = acc + 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j0 hj0)
  | succ n' ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    if heq : j0 = n' then
      have hz := range_foldl_zero f n' (fun j hj => hfother j (Nat.lt_succ_of_lt hj) (by omega)) acc
      rw [hz, ← heq, hfj0]
    else
      have hj0' : j0 < n' := by omega
      have hih := ih hj0' (fun j hj hne => hfother j (Nat.lt_succ_of_lt hj) hne) acc
      have hn' : f n' = 0 := hfother n' (Nat.lt_succ_self n') (fun h => heq h.symm)
      rw [hih, hn', Int.add_zero]

theorem unique_mod_add_zero {p a b S : Nat} (hp : 0 < p) (ha : a < p) (hb : b < p)
    (h1 : (a + S) % p = 0) (h2 : (b + S) % p = 0) : a = b := by
  have h1' : (a + S % p) % p = 0 := by
    calc (a + S % p) % p
        = (a % p + (S % p) % p) % p := Nat.add_mod _ _ _
      _ = (a % p + S % p) % p := by rw [Nat.mod_mod]
      _ = (a + S) % p := (Nat.add_mod _ _ _).symm
      _ = 0 := h1
  have h2' : (b + S % p) % p = 0 := by
    calc (b + S % p) % p
        = (b % p + (S % p) % p) % p := Nat.add_mod _ _ _
      _ = (b % p + S % p) % p := by rw [Nat.mod_mod]
      _ = (b + S) % p := (Nat.add_mod _ _ _).symm
      _ = 0 := h2
  have hs_lt : S % p < p := Nat.mod_lt S hp
  if hs0 : S % p = 0 then
    rw [hs0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h1'
    rw [hs0, Nat.add_zero, Nat.mod_eq_of_lt hb] at h2'
    rw [h1', h2']
  else
    have ha_sum : a + S % p = p := by
      if hlt : a + S % p < p then
        rw [Nat.mod_eq_of_lt hlt] at h1'; omega
      else
        have hlt2 : a + S % p - p < p := by omega
        have heq_s : (a + S % p) % p = a + S % p - p := by
          have hadd : p + (a + S % p - p) = a + S % p := by omega
          calc (a + S % p) % p = (p + (a + S % p - p)) % p := by rw [hadd]
            _ = (a + S % p - p) % p := Nat.add_mod_left _ _
            _ = a + S % p - p := Nat.mod_eq_of_lt hlt2
        rw [heq_s] at h1'; omega
    have hb_sum : b + S % p = p := by
      if hlt : b + S % p < p then
        rw [Nat.mod_eq_of_lt hlt] at h2'; omega
      else
        have hlt2 : b + S % p - p < p := by omega
        have heq_s : (b + S % p) % p = b + S % p - p := by
          have hadd : p + (b + S % p - p) = b + S % p := by omega
          calc (b + S % p) % p = (p + (b + S % p - p)) % p := by rw [hadd]
            _ = (b + S % p - p) % p := Nat.add_mod_left _ _
            _ = b + S % p - p := Nat.mod_eq_of_lt hlt2
        rw [heq_s] at h2'; omega
    omega

theorem m11_annihilates_sp_all_k (q p i : Nat) (hq : q ≥ 1) (hp : p ≥ 2) (hp11 : p % 11 ≠ 0)
    (hvalid : ∀ j : Nat, j < p → (44 * q * j + i) % (44 * (q * p)) ≠ 0)
    (hlast : (p * i) % (44 * (q * p)) ≠ 0) :
    ((List.range p).foldl (fun acc j => acc + m11Bit (q * p) (44 * q * j + i)) 0 +
      m11Bit (q * p) (44 * (q * p) - (p * i) % (44 * (q * p)))) % 2 = 0 := by
  have h4k_eq : 4 * (q * p) = (4 * q) * p := (Nat.mul_assoc 4 q p).symm
  have h44k_eq : 44 * (q * p) = (4 * (q * p)) * 11 := by
    calc 44 * (q * p) = (4 * 11) * (q * p) := rfl
      _ = 4 * (11 * (q * p)) := Nat.mul_assoc 4 11 (q * p)
      _ = 4 * ((q * p) * 11) := by rw [Nat.mul_comm 11 (q * p)]
      _ = (4 * (q * p)) * 11 := (Nat.mul_assoc 4 (q * p) 11).symm
  have h44q_eq : 44 * q = (4 * q) * 11 := by
    calc 44 * q = (4 * 11) * q := rfl
      _ = 4 * (11 * q) := Nat.mul_assoc 4 11 q
      _ = 4 * (q * 11) := by rw [Nat.mul_comm 11 q]
      _ = (4 * q) * 11 := (Nat.mul_assoc 4 q 11).symm
  have h4q_pos : 0 < 4 * q := by omega
  have h4qp_pos : 0 < 4 * (q * p) :=
    Nat.mul_pos (by omega : 0 < 4) (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < p))
  have h44qp_pos : 0 < 44 * (q * p) := by
    rw [h44k_eq]; exact Nat.mul_pos h4qp_pos (by omega)
  have hlast_ne0 : (44 * (q * p) - (p * i) % (44 * (q * p))) % (44 * (q * p)) ≠ 0 := by
    have hlt : (p * i) % (44 * (q * p)) < 44 * (q * p) := Nat.mod_lt _ h44qp_pos
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsub_iff : (44 * (q * p) - (p * i) % (44 * (q * p))) % (4 * (q * p)) = 0 ↔
      (p * i) % (4 * (q * p)) = 0 := by
    have hlt : (p * i) % (44 * (q * p)) < 44 * (q * p) := Nat.mod_lt _ h44qp_pos
    have hiff := nat_dvd_sub_mul h4qp_pos
      (by rw [← h44k_eq]; exact Nat.le_of_lt hlt : (p * i) % (44 * (q * p)) ≤ (4 * (q * p)) * 11)
    rw [← h44k_eq, Nat.mod_mod_of_dvd (p * i) ⟨11, h44k_eq⟩] at hiff
    exact hiff
  have hpi_iff : (p * i) % (4 * (q * p)) = 0 ↔ i % (4 * q) = 0 := by
    have hcomm : 4 * (q * p) = p * (4 * q) := by rw [h4k_eq, Nat.mul_comm]
    rw [hcomm, Nat.mul_mod_mul_left]
    constructor
    · intro h
      if hz : i % (4 * q) = 0 then exact hz
      else
        have hpos := Nat.mul_pos (by omega : 0 < p) (Nat.pos_of_ne_zero hz)
        omega
    · intro hz; rw [hz, Nat.mul_zero]
  if hdiv4q : i % (4 * q) = 0 then
    -- Case A: 4*q | i
    have hlast_div : (44 * (q * p) - (p * i) % (44 * (q * p))) % (4 * (q * p)) = 0 :=
      hsub_iff.mpr (hpi_iff.mpr hdiv4q)
    have hm_last : m11Bit (q * p) (44 * (q * p) - (p * i) % (44 * (q * p))) = 1 := by
      unfold m11Bit
      have hb1 : ((44 * (q * p) - (p * i) % (44 * (q * p))) % (44 * (q * p)) != 0) = true := by
        simp only [bne_iff_ne, ne_eq]; exact hlast_ne0
      have hb2 : ((44 * (q * p) - (p * i) % (44 * (q * p))) % (4 * (q * p)) == 0) = true :=
        beq_iff_eq.mpr hlast_div
      simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
    let r := i / (4 * q)
    have hr_eq : (4 * q) * r = i := by
      have hdam := Nat.div_add_mod i (4 * q); rw [hdiv4q, Nat.add_zero] at hdam; exact hdam
    let c := inv11Mod p
    have hc : (11 * c) % p = 1 := inv11Mod_spec p hp hp11
    let j0 := (c * (p - r % p)) % p
    have hj0_lt : j0 < p := Nat.mod_lt _ (by omega)
    have hterm_eq : ∀ j : Nat, 44 * q * j + i = (4 * q) * (11 * j + r) := by
      intro j
      calc 44 * q * j + i = (4 * q) * 11 * j + (4 * q) * r := by rw [h44q_eq, hr_eq]
        _ = (4 * q) * (11 * j) + (4 * q) * r := by rw [Nat.mul_assoc (4 * q) 11 j]
        _ = (4 * q) * (11 * j + r) := (Nat.mul_add (4 * q) (11 * j) r).symm
    have hdiv_iff : ∀ j : Nat, (44 * q * j + i) % (4 * (q * p)) = 0 ↔ (11 * j + r) % p = 0 := by
      intro j
      rw [hterm_eq j, h4k_eq, Nat.mul_mod_mul_left]
      constructor
      · intro h
        if hz : (11 * j + r) % p = 0 then exact hz
        else
          have hpos := Nat.mul_pos h4q_pos (Nat.pos_of_ne_zero hz)
          omega
      · intro hz; rw [hz, Nat.mul_zero]
    have hj0_sol : (11 * j0 + r) % p = 0 := by
      have hrp_lt : r % p < p := Nat.mod_lt r (by omega)
      calc (11 * j0 + r) % p
          = (11 * ((c * (p - r % p)) % p) + r) % p := rfl
        _ = ((11 * (c * (p - r % p))) % p + r % p) % p := by
              rw [Nat.add_mod (11 * _), Nat.mul_mod 11 ((c * (p - r % p)) % p) p,
                  Nat.mod_mod, ← Nat.mul_mod 11 (c * (p - r % p)) p]
        _ = (((11 * c) * (p - r % p)) % p + r % p) % p := by rw [Nat.mul_assoc 11 c]
        _ = (((11 * c) % p * ((p - r % p) % p)) % p + r % p) % p := by rw [Nat.mul_mod (11 * c)]
        _ = ((p - r % p) % p + r % p) % p := by rw [hc, Nat.one_mul, Nat.mod_mod]
        _ = ((p - r % p) + r % p) % p := by
              rw [← Nat.add_mod (p - r % p) r p]
              have hmod_r : (p - r % p + r % p) % p = (p - r % p + r) % p := by
                rw [Nat.add_mod (p - r % p), Nat.mod_mod, ← Nat.add_mod (p - r % p)]
              have hp0 : p - r % p + r % p = p := by omega
              rw [← hmod_r, hp0, Nat.mod_self]
        _ = 0 := by
              have hp0 : p - r % p + r % p = p := by omega
              rw [hp0, Nat.mod_self]
    have huniq : ∀ j < p, (11 * j + r) % p = 0 → j = j0 := by
      intro j hj hsol
      have hm_step : ∀ x : Nat, (11 * x + r) % p = 0 → (x + c * r) % p = 0 := by
        intro x hx
        have hcx : (c * (11 * x + r)) % p = 0 := by
          rw [Nat.mul_mod, hx, Nat.mul_zero, Nat.zero_mod]
        have heq_cx : c * (11 * x + r) = (11 * c) * x + c * r := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c 11]
        rw [heq_cx, Nat.add_mod, Nat.mul_mod (11 * c) x p, hc, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod] at hcx
        exact hcx
      exact unique_mod_add_zero (by omega : 0 < p) hj hj0_lt (hm_step j hsol) (hm_step j0 hj0_sol)
    have hbit_j0 : m11Bit (q * p) (44 * q * j0 + i) = 1 := by
      unfold m11Bit
      have hne0 := hvalid j0 hj0_lt
      have hd0 : (44 * q * j0 + i) % (4 * (q * p)) = 0 := (hdiv_iff j0).mpr hj0_sol
      have hb1 : ((44 * q * j0 + i) % (44 * (q * p)) != 0) = true := by
        simp only [bne_iff_ne, ne_eq]; exact hne0
      have hb2 : ((44 * q * j0 + i) % (4 * (q * p)) == 0) = true := beq_iff_eq.mpr hd0
      simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
    have hbit_other : ∀ j < p, j ≠ j0 → m11Bit (q * p) (44 * q * j + i) = 0 := by
      intro j hj hne
      unfold m11Bit
      have hnd0 : (44 * q * j + i) % (4 * (q * p)) ≠ 0 := by
        intro hc0
        exact hne (huniq j hj ((hdiv_iff j).mp hc0))
      have hb2 : ((44 * q * j + i) % (4 * (q * p)) == 0) = false := beq_false_of_ne hnd0
      simp only [hb2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [range_foldl_indicator (fun j => m11Bit (q * p) (44 * q * j + i)) p j0 hj0_lt hbit_j0 hbit_other 0,
        hm_last]
    rfl
  else
    -- Case B: 4*q ∤ i
    have hterm_ndiv : ∀ j < p, m11Bit (q * p) (44 * q * j + i) = 0 := by
      intro j _hj
      unfold m11Bit
      have hnd0 : (44 * q * j + i) % (4 * (q * p)) ≠ 0 := by
        intro h0
        have hm4q : (44 * q * j + i) % (4 * q) = 0 := by
          have hd : 4 * q ∣ 4 * (q * p) := ⟨p, h4k_eq⟩
          rw [← Nat.mod_mod_of_dvd (44 * q * j + i) hd, h0, Nat.zero_mod]
        have hi4q : i % (4 * q) = 0 := by
          have hadd : (44 * q * j + i) % (4 * q) = i % (4 * q) := by
            calc (44 * q * j + i) % (4 * q)
                = ((4 * q) * (11 * j) + i) % (4 * q) := by rw [h44q_eq, Nat.mul_assoc (4 * q) 11 j]
              _ = i % (4 * q) := Nat.mul_add_mod _ _ _
          rw [← hadd]; exact hm4q
        exact hdiv4q hi4q
      have hb2 : ((44 * q * j + i) % (4 * (q * p)) == 0) = false := beq_false_of_ne hnd0
      simp only [hb2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hlast_ndiv : m11Bit (q * p) (44 * (q * p) - (p * i) % (44 * (q * p))) = 0 := by
      unfold m11Bit
      have hnd : (44 * (q * p) - (p * i) % (44 * (q * p))) % (4 * (q * p)) ≠ 0 := by
        intro hc
        exact hdiv4q (hpi_iff.mp (hsub_iff.mp hc))
      have hb2 : ((44 * (q * p) - (p * i) % (44 * (q * p))) % (4 * (q * p)) == 0) = false :=
        beq_false_of_ne hnd
      simp only [hb2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [range_foldl_zero (fun j => m11Bit (q * p) (44 * q * j + i)) p hterm_ndiv 0, hlast_ndiv]
    rfl

/-! Split-Comb Witness, Two-Xi, Multi-Row Chunking, and Shioda Half Checkers -/

def checkSplitWitness (G_sp : List (List (Nat × Int))) (acc : List (Nat × Int)) :
    List (List (Nat × Int)) → List (List (Nat × Int)) → List (Nat × Int) → List (Nat × Int) → Bool
  | [p], [], rem_sp, target =>
    p.all (fun x => x.1 < G_sp.length) &&
    (addScaledPairs (-1) rem_sp (addScaledPairs (-1) target (sparseCombCanon p G_sp acc))).isEmpty
  | p :: ps, m :: ms, rem_sp, target =>
    p.all (fun x => x.1 < G_sp.length) &&
    (sparseCombCanon p G_sp acc == m) &&
    checkSplitWitness G_sp m ps ms rem_sp target
  | _, _, _, _ => false

theorem checkSplitWitness_sound (G_sp : List (List (Nat × Int)))
    (parts mids : List (List (Nat × Int))) (rem_sp target : List (Nat × Int)) :
    ∀ acc : List (Nat × Int),
      checkSplitWitness G_sp acc parts mids rem_sp target = true →
      parts.flatten.all (fun x => x.1 < G_sp.length) = true ∧
      (addScaledPairs (-1) rem_sp (addScaledPairs (-1) target (sparseCombCanon parts.flatten G_sp acc))).isEmpty = true := by
  induction parts generalizing mids with
  | nil =>
    intro acc hck
    cases mids <;> exact False.elim (Bool.false_ne_true hck)
  | cons p ps ih =>
    intro acc hck
    cases ps with
    | nil =>
      cases mids with
      | nil =>
        simp only [checkSplitWitness, Bool.and_eq_true] at hck
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact hck
      | cons _ _ =>
        simp only [checkSplitWitness, Bool.and_false] at hck
        exact False.elim (Bool.false_ne_true hck)
    | cons p2 ps2 =>
      cases mids with
      | nil => exact False.elim (Bool.false_ne_true hck)
      | cons m ms =>
        simp only [checkSplitWitness, Bool.and_eq_true, beq_iff_eq] at hck
        have hp_bnds := hck.1.1
        have hm_eq := hck.1.2
        have h_rest := ih ms m hck.2
        rw [← hm_eq] at h_rest
        refine ⟨?_, ?_⟩
        · rw [List.flatten_cons, List.all_append, Bool.and_eq_true]
          exact ⟨hp_bnds, h_rest.1⟩
        · rw [List.flatten_cons, sparseCombCanon_append]
          exact h_rest.2

theorem sp_witness_upper_bound_split (K : Nat) (G_sp : List (List (Nat × Int)))
    (parts mids : List (List (Nat × Int))) (rem_sp target : List (Nat × Int))
    (hrem_s : isStrictSorted rem_sp = true)
    (hrem_m : rem_sp.all (fun p => p.1 < K) = true)
    (hck : checkSplitWitness G_sp [] parts mids rem_sp target = true) :
    ∃ coeffs : List Int, coeffs.length = G_sp.length ∧
      l1Norm (vecSub (toDenseK K target) (matVecLeftK K coeffs (G_sp.map (toDenseK K)))) = l1Pairs rem_sp := by
  have h := checkSplitWitness_sound G_sp parts mids rem_sp target [] hck
  exact sp_witness_upper_bound K G_sp parts.flatten rem_sp target h.1 hrem_s hrem_m h.2

def checkSplitTwoXi (G_sp : List (List (Nat × Int))) (acc : List (Nat × Int)) :
    List (List (Nat × Int)) → List (List (Nat × Int)) → List (Nat × Int) → Bool
  | [p], [], target =>
    p.all (fun x => x.1 < G_sp.length) &&
    (addScaledPairs (-2) target (sparseCombCanon p G_sp acc)).isEmpty
  | p :: ps, m :: ms, target =>
    p.all (fun x => x.1 < G_sp.length) &&
    (sparseCombCanon p G_sp acc == m) &&
    checkSplitTwoXi G_sp m ps ms target
  | _, _, _ => false

theorem checkSplitTwoXi_sound (G_sp : List (List (Nat × Int)))
    (parts mids : List (List (Nat × Int))) (target : List (Nat × Int)) :
    ∀ acc : List (Nat × Int),
      checkSplitTwoXi G_sp acc parts mids target = true →
      parts.flatten.all (fun x => x.1 < G_sp.length) = true ∧
      (addScaledPairs (-2) target (sparseCombCanon parts.flatten G_sp acc)).isEmpty = true := by
  induction parts generalizing mids with
  | nil =>
    intro acc hck
    cases mids <;> exact False.elim (Bool.false_ne_true hck)
  | cons p ps ih =>
    intro acc hck
    cases ps with
    | nil =>
      cases mids with
      | nil =>
        simp only [checkSplitTwoXi, Bool.and_eq_true] at hck
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact hck
      | cons _ _ =>
        simp only [checkSplitTwoXi, Bool.and_false] at hck
        exact False.elim (Bool.false_ne_true hck)
    | cons p2 ps2 =>
      cases mids with
      | nil => exact False.elim (Bool.false_ne_true hck)
      | cons m ms =>
        simp only [checkSplitTwoXi, Bool.and_eq_true, beq_iff_eq] at hck
        have hp_bnds := hck.1.1
        have hm_eq := hck.1.2
        have h_rest := ih ms m hck.2
        rw [← hm_eq] at h_rest
        refine ⟨?_, ?_⟩
        · rw [List.flatten_cons, List.all_append, Bool.and_eq_true]
          exact ⟨hp_bnds, h_rest.1⟩
        · rw [List.flatten_cons, sparseCombCanon_append]
          exact h_rest.2

theorem sp_two_xi_in_span_split (K : Nat) (G_sp : List (List (Nat × Int)))
    (parts mids : List (List (Nat × Int))) (target : List (Nat × Int))
    (hck : checkSplitTwoXi G_sp [] parts mids target = true) :
    ∃ coeffs : List Int, coeffs.length = G_sp.length ∧
      vecSub (scaleVec 2 (toDenseK K target)) (matVecLeftK K coeffs (G_sp.map (toDenseK K))) = zeroVec K := by
  have h := checkSplitTwoXi_sound G_sp parts mids target [] hck
  exact sp_two_xi_in_span K G_sp parts.flatten target h.1 h.2

def checkSplitRowsChunk (H : List (List (Nat × Int))) :
    List (List (List (Nat × Int)) × List (List (Nat × Int))) → List (List (Nat × Int)) → Bool
  | [], [] => true
  | (parts, mids) :: rest, t :: ts =>
      checkSplitComb H [] parts mids t && checkSplitRowsChunk H rest ts
  | _, _ => false

theorem checkSplitRowsChunk_sound (H : List (List (Nat × Int))) :
    ∀ (items : List (List (List (Nat × Int)) × List (List (Nat × Int))))
      (ts : List (List (Nat × Int))),
      checkSplitRowsChunk H items ts = true →
      checkSparseGensChunk H (items.map (fun pm => pm.1.flatten)) ts = true := by
  intro items
  induction items with
  | nil =>
    intro ts hck
    cases ts with
    | nil => rfl
    | cons _ _ => exact False.elim (Bool.false_ne_true hck)
  | cons pm rest ih =>
    intro ts hck
    cases ts with
    | nil => exact False.elim (Bool.false_ne_true hck)
    | cons t ts' =>
      simp only [checkSplitRowsChunk, Bool.and_eq_true] at hck
      have h1 := checkSplitComb_sound H pm.1 pm.2 t [] hck.1
      have h2 := ih ts' hck.2
      simp only [List.map_cons, checkSparseGensChunk, Bool.and_eq_true]
      exact ⟨⟨h1.1, h1.2⟩, h2⟩

theorem checkSplitRowsChunk_append (H : List (List (Nat × Int)))
    (sc1 : List (List (Nat × Int)))
    (items2 : List (List (List (Nat × Int)) × List (List (Nat × Int))))
    (ts1 ts2 : List (List (Nat × Int)))
    (h1 : checkSparseGensChunk H sc1 ts1 = true)
    (h2 : checkSplitRowsChunk H items2 ts2 = true) :
    checkSparseGensChunk H (sc1 ++ items2.map (fun pm => pm.1.flatten)) (ts1 ++ ts2) = true :=
  checkSparseGensChunk_append H sc1 (items2.map (fun pm => pm.1.flatten)) ts1 ts2 h1
    (checkSplitRowsChunk_sound H items2 ts2 h2)

theorem list_all_iff_forall {α : Type} (p : α → Bool) (xs : List α) :
    xs.all p = true → ∀ x ∈ xs, p x = true := by
  intro hall x hx
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases hx with
    | head => exact hall.1
    | tail _ hmem => exact ih hall.2 hmem

def checkBaseChi4T1 (K : Nat) (halfQ : Int) (target : List (Nat × Int)) (G_sp : List (List (Nat × Int))) : Bool :=
  let td := toDenseK K target
  let gd := G_sp.map (toDenseK K)
  (halfQ % 4 == 2) &&
  (linEval (fun i => chi4 (i : Int)) 1 td % 12 == 6) &&
  gd.all (fun g => linEval (fun i => chi4 (i : Int)) 1 g % 12 == 0) &&
  ((linEval (fun i => (i : Int)) 1 td + halfQ * linEval (fun _ => 1) 1 td) % 4 == 0) &&
  gd.all (fun g => (linEval (fun i => (i : Int)) 1 g + halfQ * linEval (fun _ => 1) 1 g) % 4 == 0)

theorem checkBaseChi4T1_sound (K : Nat) (halfQ : Int) (target : List (Nat × Int)) (G_sp : List (List (Nat × Int)))
    (hck : checkBaseChi4T1 K halfQ target G_sp = true) :
    ∀ coeffs : List Int, l1Norm (vecSub (toDenseK K target) (matVecLeftK K coeffs (G_sp.map (toDenseK K)))) ≥ 7 := by
  unfold checkBaseChi4T1 at hck
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  have hhq : halfQ % 4 = 2 := hck.1.1.1.1
  have hchi_t : linEval (fun i => chi4 (i : Int)) 1 (toDenseK K target) % 12 = 6 := hck.1.1.1.2
  have hchi_g : ∀ g ∈ G_sp.map (toDenseK K), linEval (fun i => chi4 (i : Int)) 1 g % 12 = 0 := by
    have ha := list_all_iff_forall (fun g => linEval (fun i => chi4 (i : Int)) 1 g % 12 == 0) (G_sp.map (toDenseK K)) hck.1.1.2
    intro g hg
    exact beq_iff_eq.mp (ha g hg)
  have ht1_t : (linEval (fun i => (i : Int)) 1 (toDenseK K target) + halfQ * linEval (fun _ => 1) 1 (toDenseK K target)) % 4 = 0 := hck.1.2
  have ht1_g : ∀ g ∈ G_sp.map (toDenseK K), (linEval (fun i => (i : Int)) 1 g + halfQ * linEval (fun _ => 1) 1 g) % 4 = 0 := by
    have ha := list_all_iff_forall (fun g => (linEval (fun i => (i : Int)) 1 g + halfQ * linEval (fun _ => 1) 1 g) % 4 == 0) (G_sp.map (toDenseK K)) hck.2
    intro g hg
    exact beq_iff_eq.mp (ha g hg)
  have hGd : ∀ g ∈ G_sp.map (toDenseK K), g.length = K := by
    intro g hg; rcases List.mem_map.mp hg with ⟨sp, _, rfl⟩; exact toDenseK_length K sp
  exact base_chi4_t1_lb7_sound K halfQ (toDenseK K target) (G_sp.map (toDenseK K)) (toDenseK_length K target) hGd hhq hchi_t hchi_g ht1_t ht1_g

def checkBaseChi3Par (K : Nat) (target : List (Nat × Int)) (G_sp : List (List (Nat × Int))) : Bool :=
  let td := toDenseK K target
  let gd := G_sp.map (toDenseK K)
  (linEval (fun i => chi3 (i : Int)) 1 td % 18 == 9) &&
  gd.all (fun g => linEval (fun i => chi3 (i : Int)) 1 g % 18 == 0) &&
  (linEval (fun _ => 1) 1 td % 2 == 0) &&
  gd.all (fun g => linEval (fun _ => 1) 1 g % 2 == 0)

theorem checkBaseChi3Par_sound (K : Nat) (target : List (Nat × Int)) (G_sp : List (List (Nat × Int)))
    (hck : checkBaseChi3Par K target G_sp = true) :
    ∀ coeffs : List Int, l1Norm (vecSub (toDenseK K target) (matVecLeftK K coeffs (G_sp.map (toDenseK K)))) ≥ 10 := by
  unfold checkBaseChi3Par at hck
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  have hchi_t := hck.1.1.1
  have hchi_g : ∀ g ∈ G_sp.map (toDenseK K), linEval (fun i => chi3 (i : Int)) 1 g % 18 = 0 := by
    have ha := list_all_iff_forall _ _ hck.1.1.2
    intro g hg; exact beq_iff_eq.mp (ha g hg)
  have hsum_t := hck.1.2
  have hsum_g : ∀ g ∈ G_sp.map (toDenseK K), linEval (fun _ => 1) 1 g % 2 = 0 := by
    have ha := list_all_iff_forall _ _ hck.2
    intro g hg; exact beq_iff_eq.mp (ha g hg)
  have hGd : ∀ g ∈ G_sp.map (toDenseK K), g.length = K := by
    intro g hg; rcases List.mem_map.mp hg with ⟨sp, _, rfl⟩; exact toDenseK_length K sp
  exact base_chi3_parity_lb10_sound K (toDenseK K target) (G_sp.map (toDenseK K)) (toDenseK_length K target) hGd hchi_t hchi_g hsum_t hsum_g

def checkBaseChi4Mod16 (K : Nat) (target : List (Nat × Int)) (G_sp : List (List (Nat × Int))) : Bool :=
  let td := toDenseK K target
  let gd := G_sp.map (toDenseK K)
  (linEval (fun i => chi4 (i : Int)) 1 td % 16 == 8) &&
  gd.all (fun g => linEval (fun i => chi4 (i : Int)) 1 g % 16 == 0)

theorem checkBaseChi4Mod16_sound (K : Nat) (target : List (Nat × Int)) (G_sp : List (List (Nat × Int)))
    (hck : checkBaseChi4Mod16 K target G_sp = true) :
    ∀ coeffs : List Int, l1Norm (vecSub (toDenseK K target) (matVecLeftK K coeffs (G_sp.map (toDenseK K)))) ≥ 8 := by
  unfold checkBaseChi4Mod16 at hck
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  have hchi_t := hck.1
  have hchi_g : ∀ g ∈ G_sp.map (toDenseK K), linEval (fun i => chi4 (i : Int)) 1 g % 16 = 0 := by
    have ha := list_all_iff_forall _ _ hck.2
    intro g hg; exact beq_iff_eq.mp (ha g hg)
  have hGd : ∀ g ∈ G_sp.map (toDenseK K), g.length = K := by
    intro g hg; rcases List.mem_map.mp hg with ⟨sp, _, rfl⟩; exact toDenseK_length K sp
  exact base_chi4_lb8_sound K (toDenseK K target) (G_sp.map (toDenseK K)) (toDenseK_length K target) hGd hchi_t hchi_g

def shiodaHalfRowOk (q t : Nat) (sp : List (Nat × Int)) : Bool :=
  (sp.foldl (fun acc (idx, w) => acc + (2 * Int.ofNat ((t * (idx + 1)) % q) - Int.ofNat q) * w) 0) == 0

def checkInBHalfSp (q : Nat) (ts : List Nat) (sp : List (Nat × Int)) : Bool :=
  let sumA := sp.foldl (fun acc (idx, w) => acc + Int.ofNat (idx + 1) * w) 0
  let sumW := sp.foldl (fun acc (_, w) => acc + w) 0
  let parOk :=
    if q % 2 == 1 then (sumA % Int.ofNat q == 0) && (sumW % 2 == 0)
    else
      let eps := if sumW % 2 == 0 then (0 : Int) else 1
      ((sumA + eps * Int.ofNat (q / 2)) % Int.ofNat q == 0)
  parOk && ts.all (fun t => shiodaHalfRowOk q t sp)

/-! Balanced O(log N) basis-tree wrapper eliminating kernel maxRecDepth on large G/H -/

inductive SpVecTree where
  | leaf : List (List (Nat × Int)) → SpVecTree
  | node : Nat → Nat → SpVecTree → SpVecTree → SpVecTree

def SpVecTree.toList : SpVecTree → List (List (Nat × Int))
  | .leaf xs => xs
  | .node _ _ l r => l.toList ++ r.toList

def SpVecTree.size : SpVecTree → Nat
  | .leaf xs => xs.length
  | .node _ tot _ _ => tot

def SpVecTree.getD : SpVecTree → Nat → List (Nat × Int)
  | .leaf xs, i => xs.getD i []
  | .node lenL _ l r, i => if i < lenL then l.getD i else r.getD (i - lenL)

def SpVecTree.wellSized : SpVecTree → Bool
  | .leaf _ => true
  | .node lenL tot l r =>
      (l.size == lenL) && (l.size + r.size == tot) && l.wellSized && r.wellSized

theorem list_getD_append {α : Type} (xs ys : List α) (d : α) (i : Nat) :
    (xs ++ ys).getD i d = if i < xs.length then xs.getD i d else ys.getD (i - xs.length) d := by
  induction xs generalizing i with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  | cons x xs' ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, List.length_cons, List.getD_cons_zero, Nat.zero_lt_succ, ↓reduceIte]
    | succ i' =>
      simp only [List.cons_append, List.length_cons, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      have hilt : (i' + 1 < xs'.length + 1) ↔ (i' < xs'.length) := Nat.succ_lt_succ_iff
      if h : i' < xs'.length then
        have h' : i' + 1 < xs'.length + 1 := hilt.mpr h
        have ih' := ih i'
        simp only [h, ↓reduceIte] at ih'
        simp only [h', ↓reduceIte]
        exact ih'
      else
        have h' : ¬(i' + 1 < xs'.length + 1) := fun hc => h (hilt.mp hc)
        have ih' := ih i'
        simp only [h, ↓reduceIte] at ih'
        simp only [h', ↓reduceIte]
        exact ih'

theorem SpVecTree.size_eq (t : SpVecTree) (hw : t.wellSized = true) :
    t.size = t.toList.length := by
  induction t with
  | leaf xs => rfl
  | node lenL tot l r ihl ihr =>
    simp only [SpVecTree.wellSized, Bool.and_eq_true, beq_iff_eq] at hw
    simp only [SpVecTree.size, SpVecTree.toList, List.length_append]
    rw [← ihl hw.1.2, ← ihr hw.2, hw.1.1.2]

theorem SpVecTree.getD_eq (t : SpVecTree) (hw : t.wellSized = true) (i : Nat) :
    t.getD i = t.toList.getD i [] := by
  induction t generalizing i with
  | leaf xs => rfl
  | node lenL tot l r ihl ihr =>
    simp only [SpVecTree.wellSized, Bool.and_eq_true, beq_iff_eq] at hw
    have hl_sz : l.size = l.toList.length := SpVecTree.size_eq l hw.1.2
    have hlen : lenL = l.toList.length := by rw [← hw.1.1.1, hl_sz]
    simp only [SpVecTree.getD, SpVecTree.toList, list_getD_append, ← hlen]
    if hilt : i < lenL then
      simp only [hilt, ↓reduceIte]
      exact ihl hw.1.2 i
    else
      simp only [hilt, ↓reduceIte]
      exact ihr hw.2 (i - lenL)

def sparseCombTree : List (Nat × Int) → SpVecTree → List (Nat × Int) → List (Nat × Int)
  | [], _, acc => acc
  | (idx, c) :: ps, T, acc => sparseCombTree ps T (addScaledPairs c (T.getD idx) acc)

theorem sparseCombTree_eq (sc : List (Nat × Int)) (T : SpVecTree) (hw : T.wellSized = true)
    (acc : List (Nat × Int)) :
    sparseCombTree sc T acc = sparseCombCanon sc T.toList acc := by
  induction sc generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [sparseCombTree, sparseCombCanon, SpVecTree.getD_eq T hw p.1]
    exact ih _

def checkSplitCombT (T : SpVecTree) (acc : List (Nat × Int)) :
    List (List (Nat × Int)) → List (List (Nat × Int)) → List (Nat × Int) → Bool
  | [p], [], target =>
    p.all (fun x => x.1 < T.size) &&
    (addScaledPairs (-1) target (sparseCombTree p T acc)).isEmpty
  | p :: ps, m :: ms, target =>
    p.all (fun x => x.1 < T.size) &&
    (sparseCombTree p T acc == m) &&
    checkSplitCombT T m ps ms target
  | _, _, _ => false

theorem checkSplitCombT_eq (T : SpVecTree) (hw : T.wellSized = true)
    (parts mids : List (List (Nat × Int))) (target acc : List (Nat × Int)) :
    checkSplitCombT T acc parts mids target = checkSplitComb T.toList acc parts mids target := by
  induction parts generalizing mids acc with
  | nil =>
    cases mids <;> rfl
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases mids with
      | nil =>
        simp only [checkSplitCombT, checkSplitComb, SpVecTree.size_eq T hw, sparseCombTree_eq p T hw acc]
      | cons _ _ => simp only [checkSplitCombT, checkSplitComb, Bool.and_false]
    | cons p2 ps2 =>
      cases mids with
      | nil => rfl
      | cons m ms =>
        simp only [checkSplitCombT, checkSplitComb, SpVecTree.size_eq T hw, sparseCombTree_eq p T hw acc]
        rw [ih ms m]

def checkSplitRowsChunkT (T : SpVecTree) :
    List (List (List (Nat × Int)) × List (List (Nat × Int))) → List (List (Nat × Int)) → Bool
  | [], [] => true
  | (parts, mids) :: rest, t :: ts =>
      checkSplitCombT T [] parts mids t && checkSplitRowsChunkT T rest ts
  | _, _ => false

theorem checkSplitRowsChunkT_sound (T : SpVecTree) (hw : T.wellSized = true)
    (items : List (List (List (Nat × Int)) × List (List (Nat × Int))))
    (ts : List (List (Nat × Int)))
    (hck : checkSplitRowsChunkT T items ts = true) :
    checkSparseGensChunk T.toList (items.map (fun pm => pm.1.flatten)) ts = true := by
  have hconv : ∀ its zs, checkSplitRowsChunkT T its zs = checkSplitRowsChunk T.toList its zs := by
    intro its
    induction its with
    | nil => intro zs; cases zs <;> rfl
    | cons pm rest ih =>
      intro zs
      cases zs with
      | nil => rfl
      | cons z zs' =>
        simp only [checkSplitRowsChunkT, checkSplitRowsChunk, checkSplitCombT_eq T hw pm.1 pm.2 z []]
        rw [ih zs']
  rw [hconv] at hck
  exact checkSplitRowsChunk_sound T.toList items ts hck

theorem checkSplitRowsChunkT_append (T : SpVecTree) (hw : T.wellSized = true)
    (sc1 : List (List (Nat × Int)))
    (items2 : List (List (List (Nat × Int)) × List (List (Nat × Int))))
    (ts1 ts2 : List (List (Nat × Int)))
    (h1 : checkSparseGensChunk T.toList sc1 ts1 = true)
    (h2 : checkSplitRowsChunkT T items2 ts2 = true) :
    checkSparseGensChunk T.toList (sc1 ++ items2.map (fun pm => pm.1.flatten)) (ts1 ++ ts2) = true :=
  checkSparseGensChunk_append T.toList sc1 (items2.map (fun pm => pm.1.flatten)) ts1 ts2 h1
    (checkSplitRowsChunkT_sound T hw items2 ts2 h2)

def checkSplitWitnessT (T : SpVecTree) (acc : List (Nat × Int)) :
    List (List (Nat × Int)) → List (List (Nat × Int)) → List (Nat × Int) → List (Nat × Int) → Bool
  | [p], [], rem_sp, target =>
    p.all (fun x => x.1 < T.size) &&
    (addScaledPairs (-1) rem_sp (addScaledPairs (-1) target (sparseCombTree p T acc))).isEmpty
  | p :: ps, m :: ms, rem_sp, target =>
    p.all (fun x => x.1 < T.size) &&
    (sparseCombTree p T acc == m) &&
    checkSplitWitnessT T m ps ms rem_sp target
  | _, _, _, _ => false

theorem sp_witness_upper_bound_splitT (K : Nat) (T : SpVecTree) (hw : T.wellSized = true)
    (parts mids : List (List (Nat × Int))) (rem_sp target : List (Nat × Int))
    (hrem_s : isStrictSorted rem_sp = true)
    (hrem_m : rem_sp.all (fun p => p.1 < K) = true)
    (hck : checkSplitWitnessT T [] parts mids rem_sp target = true) :
    ∃ coeffs : List Int, coeffs.length = T.toList.length ∧
      l1Norm (vecSub (toDenseK K target) (matVecLeftK K coeffs (T.toList.map (toDenseK K)))) = l1Pairs rem_sp := by
  have hconv : ∀ ps ms acc, checkSplitWitnessT T acc ps ms rem_sp target =
      checkSplitWitness T.toList acc ps ms rem_sp target := by
    intro ps
    induction ps with
    | nil => intro ms _; cases ms <;> rfl
    | cons p ps ih =>
      intro ms acc
      cases ps with
      | nil =>
        cases ms with
        | nil =>
          simp only [checkSplitWitnessT, checkSplitWitness, SpVecTree.size_eq T hw, sparseCombTree_eq p T hw acc]
        | cons _ _ => simp only [checkSplitWitnessT, checkSplitWitness, Bool.and_false]
      | cons p2 ps2 =>
        cases ms with
        | nil => rfl
        | cons m ms' =>
          simp only [checkSplitWitnessT, checkSplitWitness, SpVecTree.size_eq T hw, sparseCombTree_eq p T hw acc]
          rw [ih ms' m]
  rw [hconv] at hck
  exact sp_witness_upper_bound_split K T.toList parts mids rem_sp target hrem_s hrem_m hck

def checkSplitTwoXiT (T : SpVecTree) (acc : List (Nat × Int)) :
    List (List (Nat × Int)) → List (List (Nat × Int)) → List (Nat × Int) → Bool
  | [p], [], target =>
    p.all (fun x => x.1 < T.size) &&
    (addScaledPairs (-2) target (sparseCombTree p T acc)).isEmpty
  | p :: ps, m :: ms, target =>
    p.all (fun x => x.1 < T.size) &&
    (sparseCombTree p T acc == m) &&
    checkSplitTwoXiT T m ps ms target
  | _, _, _ => false

theorem sp_two_xi_in_span_splitT (K : Nat) (T : SpVecTree) (hw : T.wellSized = true)
    (parts mids : List (List (Nat × Int))) (target : List (Nat × Int))
    (hck : checkSplitTwoXiT T [] parts mids target = true) :
    ∃ coeffs : List Int, coeffs.length = T.toList.length ∧
      vecSub (scaleVec 2 (toDenseK K target)) (matVecLeftK K coeffs (T.toList.map (toDenseK K))) = zeroVec K := by
  have hconv : ∀ ps ms acc, checkSplitTwoXiT T acc ps ms target =
      checkSplitTwoXi T.toList acc ps ms target := by
    intro ps
    induction ps with
    | nil => intro ms _; cases ms <;> rfl
    | cons p ps ih =>
      intro ms acc
      cases ps with
      | nil =>
        cases ms with
        | nil =>
          simp only [checkSplitTwoXiT, checkSplitTwoXi, SpVecTree.size_eq T hw, sparseCombTree_eq p T hw acc]
        | cons _ _ => simp only [checkSplitTwoXiT, checkSplitTwoXi, Bool.and_false]
      | cons p2 ps2 =>
        cases ms with
        | nil => rfl
        | cons m ms' =>
          simp only [checkSplitTwoXiT, checkSplitTwoXi, SpVecTree.size_eq T hw, sparseCombTree_eq p T hw acc]
          rw [ih ms' m]
  rw [hconv] at hck
  exact sp_two_xi_in_span_split K T.toList parts mids target hck

inductive SCChunkTree where
  | leaf : List (List (List (Nat × Int)) × List (List (Nat × Int))) → SCChunkTree
  | node : SCChunkTree → SCChunkTree → SCChunkTree

def SCChunkTree.flatSC : SCChunkTree → List (List (Nat × Int))
  | .leaf items => items.map (fun pm => pm.1.flatten)
  | .node l r => l.flatSC ++ r.flatSC

def checkSCTree (HT : SpVecTree) : SCChunkTree → SpVecTree → Bool
  | .leaf items, .leaf gs => checkSplitRowsChunkT HT items gs
  | .node sL sR, .node _ _ gL gR => checkSCTree HT sL gL && checkSCTree HT sR gR
  | _, _ => false

theorem checkSCTree_sound (HT : SpVecTree) (hwH : HT.wellSized = true) :
    ∀ (s : SCChunkTree) (g : SpVecTree),
      checkSCTree HT s g = true →
      checkSparseGensChunk HT.toList s.flatSC g.toList = true := by
  intro s
  induction s with
  | leaf items =>
    intro g hck
    cases g with
    | leaf gs => exact checkSplitRowsChunkT_sound HT hwH items gs hck
    | node _ _ _ _ => exact False.elim (Bool.false_ne_true hck)
  | node sL sR ihL ihR =>
    intro g hck
    cases g with
    | leaf _ => exact False.elim (Bool.false_ne_true hck)
    | node _ _ gL gR =>
      simp only [checkSCTree, Bool.and_eq_true] at hck
      simp only [SCChunkTree.flatSC, SpVecTree.toList]
      exact checkSparseGensChunk_append HT.toList sL.flatSC sR.flatSC gL.toList gR.toList
        (ihL gL hck.1) (ihR gR hck.2)






/-! =========================================================================
    PART 4: Calibration Certificates (10 MMRV length <= 6 controls)
    ========================================================================= -/

def calib_H_q12_d12 : List (List (Nat × Int)) := [[(0, -1), (1, 1), (4, 1)], [(1, 1), (3, -2)], [(0, -1), (2, 2), (4, -1)]]
def calib_xi_q12_d12 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (3, 1)]
def calib_rem_q12_d12 : List (Nat × Int) := [(0, -1), (2, 1), (3, 1)]
theorem calib_q12_d12_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q12_d12.length ∧
      l1Norm (vecSub (toDenseK 5 calib_xi_q12_d12) (matVecLeftK 5 coeffs (calib_H_q12_d12.map (toDenseK 5)))) = 3) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q12_d12.length ∧
      vecSub (scaleVec 2 (toDenseK 5 calib_xi_q12_d12)) (matVecLeftK 5 coeffs (calib_H_q12_d12.map (toDenseK 5))) = zeroVec 5) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 5 calib_H_q12_d12 [[(1, -1)]] [] calib_rem_q12_d12 calib_xi_q12_d12 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q12_d12 = 3 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 5 calib_H_q12_d12 [[(0, -1), (1, -1), (2, -1)]] [] calib_xi_q12_d12 (by decide)

def calib_H_q15_d15 : List (List (Nat × Int)) := [[(1, 1), (2, -1), (5, -1), (6, 1)], [(0, -1), (2, 1), (3, 1), (5, -1)], [(0, 1), (1, -1), (3, 1), (4, -2), (6, 1)]]
def calib_xi_q15_d15 : List (Nat × Int) := [(0, 1), (2, -1), (4, -1), (6, 1)]
def calib_rem_q15_d15 : List (Nat × Int) := [(0, -1), (2, 1), (4, 1), (6, -1)]
theorem calib_q15_d15_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q15_d15.length ∧
      l1Norm (vecSub (toDenseK 7 calib_xi_q15_d15) (matVecLeftK 7 coeffs (calib_H_q15_d15.map (toDenseK 7)))) = 4) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q15_d15.length ∧
      vecSub (scaleVec 2 (toDenseK 7 calib_xi_q15_d15)) (matVecLeftK 7 coeffs (calib_H_q15_d15.map (toDenseK 7))) = zeroVec 7) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 7 calib_H_q15_d15 [[]] [] calib_rem_q15_d15 calib_xi_q15_d15 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q15_d15 = 4 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 7 calib_H_q15_d15 [[(0, 1), (1, -1), (2, 1)]] [] calib_xi_q15_d15 (by decide)

def calib_H_q20_d20 : List (List (Nat × Int)) := [[(0, -1), (1, 1), (8, 1)], [(1, -1), (3, 1), (7, 1)], [(3, 1), (5, -1), (7, -1)], [(2, -1), (5, 1), (6, 1)], [(0, -1), (2, 1), (6, 1), (8, -1)]]
def calib_xi_q20_d20 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (5, 1), (7, 1)]
def calib_rem_q20_d20 : List (Nat × Int) := [(0, 1), (2, -1), (7, -1)]
theorem calib_q20_d20_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q20_d20.length ∧
      l1Norm (vecSub (toDenseK 9 calib_xi_q20_d20) (matVecLeftK 9 coeffs (calib_H_q20_d20.map (toDenseK 9)))) = 3) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q20_d20.length ∧
      vecSub (scaleVec 2 (toDenseK 9 calib_xi_q20_d20)) (matVecLeftK 9 coeffs (calib_H_q20_d20.map (toDenseK 9))) = zeroVec 9) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 9 calib_H_q20_d20 [[(0, -1), (3, 1), (4, -1)]] [] calib_rem_q20_d20 calib_xi_q20_d20 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q20_d20 = 3 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 9 calib_H_q20_d20 [[(0, -1), (1, 1), (2, -1), (3, 1), (4, -1)]] [] calib_xi_q20_d20 (by decide)

def calib_H_q21_d21 : List (List (Nat × Int)) := [[(1, 1), (4, -1), (5, -1), (8, 1)], [(0, -1), (2, 1), (5, 1), (7, -1)], [(2, -1), (3, 1), (8, 1), (9, -1)], [(0, 1), (1, -1), (3, 1), (4, -1), (7, -1), (9, 1)]]
def calib_xi_q21_d21 : List (Nat × Int) := [(0, 1), (4, -1), (5, -1), (9, 1)]
def calib_rem_q21_d21 : List (Nat × Int) := [(0, -1), (4, 1), (5, 1), (9, -1)]
theorem calib_q21_d21_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q21_d21.length ∧
      l1Norm (vecSub (toDenseK 10 calib_xi_q21_d21) (matVecLeftK 10 coeffs (calib_H_q21_d21.map (toDenseK 10)))) = 4) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q21_d21.length ∧
      vecSub (scaleVec 2 (toDenseK 10 calib_xi_q21_d21)) (matVecLeftK 10 coeffs (calib_H_q21_d21.map (toDenseK 10))) = zeroVec 10) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 10 calib_H_q21_d21 [[]] [] calib_rem_q21_d21 calib_xi_q21_d21 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q21_d21 = 4 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 10 calib_H_q21_d21 [[(0, 1), (1, -1), (2, -1), (3, 1)]] [] calib_xi_q21_d21 (by decide)

def calib_H_q28_d28 : List (List (Nat × Int)) := [[(0, -1), (1, 1), (12, 1)], [(1, -1), (3, 1), (11, 1)], [(1, -1), (5, 1), (9, 1)], [(3, 1), (7, -1), (9, -1)], [(4, 1), (8, -1), (9, -1)], [(2, 1), (5, -1), (10, -1)], [(0, -1), (2, 1), (4, -1), (6, 2), (8, -1), (10, 1), (12, -1)]]
def calib_xi_q28_d28 : List (Nat × Int) := [(0, 1), (1, -1), (5, -1), (6, -1), (7, 1), (8, 1), (9, 1), (10, -1), (11, 1)]
def calib_rem_q28_d28 : List (Nat × Int) := [(4, -1), (6, 1), (10, 1), (12, -1)]
theorem calib_q28_d28_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q28_d28.length ∧
      l1Norm (vecSub (toDenseK 13 calib_xi_q28_d28) (matVecLeftK 13 coeffs (calib_H_q28_d28.map (toDenseK 13)))) = 4) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q28_d28.length ∧
      vecSub (scaleVec 2 (toDenseK 13 calib_xi_q28_d28)) (matVecLeftK 13 coeffs (calib_H_q28_d28.map (toDenseK 13))) = zeroVec 13) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 13 calib_H_q28_d28 [[(0, -1), (1, 1), (2, -1), (3, -1), (4, -1)]] [] calib_rem_q28_d28 calib_xi_q28_d28 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q28_d28 = 4 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 13 calib_H_q28_d28 [[(0, -1), (1, 2), (2, -1), (3, -2), (4, -1), (5, 1), (6, -1)]] [] calib_xi_q28_d28 (by decide)

def calib_H_q33_d66 : List (List (Nat × Int)) := [[(0, -1), (1, 1), (31, 1)], [(1, -1), (3, 1), (30, 1)], [(3, -1), (7, 1), (28, 1)], [(2, -1), (5, 1), (29, 1)], [(5, -1), (11, 1), (26, 1)], [(2, -1), (9, 1), (26, 1), (31, 1)], [(4, 1), (9, -1), (27, -1)], [(9, -1), (19, 1), (22, 1)], [(1, -1), (19, 1), (20, 1), (26, 1)], [(1, 1), (5, -1), (19, -1), (23, 1)], [(12, 1), (19, -1), (25, -1)], [(8, 1), (12, -1), (26, -1), (30, 1)], [(3, 1), (11, -1), (17, -1), (25, 1)], [(14, -1), (17, 1), (29, 1)], [(7, 1), (13, -1), (23, -1), (29, 1)], [(0, 1), (5, -1), (6, -1), (17, 1), (22, 1), (28, -1)], [(5, -1), (15, 1), (17, 1), (27, -1)], [(3, 1), (4, -1), (5, -1), (16, 1), (25, 1), (29, 1)], [(5, -1), (7, 1), (17, 1), (24, -1), (27, -1)], [(13, -1), (18, 1), (27, 1)], [(0, -1), (4, 1), (10, 1), (12, -1), (23, 1), (24, -1), (28, 1), (29, -1)], [(10, -1), (21, 2)]]
def calib_xi_q33_d66 : List (Nat × Int) := [(1, 1), (5, -1), (7, 1), (11, -1), (21, -1), (25, 1), (27, -1), (31, 1)]
def calib_rem_q33_d66 : List (Nat × Int) := [(18, -1), (21, 1), (22, 1), (25, -1)]
theorem calib_q33_d66_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q33_d66.length ∧
      l1Norm (vecSub (toDenseK 32 calib_xi_q33_d66) (matVecLeftK 32 coeffs (calib_H_q33_d66.map (toDenseK 32)))) = 4) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q33_d66.length ∧
      vecSub (scaleVec 2 (toDenseK 32 calib_xi_q33_d66)) (matVecLeftK 32 coeffs (calib_H_q33_d66.map (toDenseK 32))) = zeroVec 32) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 32 calib_H_q33_d66 [[(3, -1), (4, -1), (5, 1), (7, 1), (9, 1), (14, 1), (19, -1)]] [] calib_rem_q33_d66 calib_xi_q33_d66 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q33_d66 = 4 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 32 calib_H_q33_d66 [[(0, 1), (2, 1), (3, -1), (4, -1), (5, 1), (6, 1), (9, 1), (10, -1), (12, 1), (18, 1)], [(20, -1), (21, -1)]] [[(0, -1), (1, 2), (4, 1), (5, -2), (7, 2), (11, -2), (12, -1), (23, 1), (24, -1), (25, 2), (27, -2), (28, 1), (29, -1), (31, 2)]] calib_xi_q33_d66 (by decide)

def calib_H_q35_d70 : List (List (Nat × Int)) := [[(0, -1), (1, 1), (33, 1)], [(1, -1), (3, 1), (32, 1)], [(3, -1), (7, 1), (30, 1)], [(2, -1), (5, 1), (31, 1)], [(5, -1), (11, 1), (28, 1)], [(11, 1), (22, -1), (23, -1)], [(7, -1), (15, 1), (26, 1)], [(15, -1), (18, 1), (31, 1)], [(16, -1), (17, 1), (33, 1)], [(8, -1), (17, 1), (25, 1)], [(4, -1), (9, 1), (29, 1)], [(4, -1), (14, 1), (24, 1)], [(9, -1), (19, 1), (24, 1)], [(10, -1), (21, 1), (23, 1)], [(12, 1), (21, -1), (25, -1)], [(8, 1), (14, -1), (18, -1), (22, 1), (32, -1)], [(2, 1), (4, -1), (10, -1), (16, 1), (30, 1)], [(6, -1), (13, 1), (27, 1)], [(1, -1), (6, 1), (7, 1), (11, -1), (17, 1), (21, -1), (31, -1)], [(3, 1), (5, -1), (15, -1), (20, 1), (23, 1), (25, -1), (33, 1)], [(13, 1), (20, -1), (27, -1)], [(3, -1), (9, 1), (17, -1), (19, 1), (23, 1), (31, -1)]]
def calib_xi_q35_d70 : List (Nat × Int) := [(1, 1), (3, 1), (7, -1), (9, -1), (25, -1), (27, -1), (31, 1), (33, 1)]
def calib_rem_q35_d70 : List (Nat × Int) := [(3, 1), (9, -1), (11, -1), (12, -1), (13, 1), (16, 1)]
theorem calib_q35_d70_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q35_d70.length ∧
      l1Norm (vecSub (toDenseK 34 calib_xi_q35_d70) (matVecLeftK 34 coeffs (calib_H_q35_d70.map (toDenseK 34)))) = 6) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q35_d70.length ∧
      vecSub (scaleVec 2 (toDenseK 34 calib_xi_q35_d70)) (matVecLeftK 34 coeffs (calib_H_q35_d70.map (toDenseK 34))) = zeroVec 34) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 34 calib_H_q35_d70 [[(1, -1), (2, -1), (3, 1), (5, -1), (7, -1), (9, -1), (11, -1), (12, 1), (13, -1), (14, -1)], [(15, -1), (16, 1), (19, 1), (20, 1), (21, -1)]] [[(1, 1), (2, -1), (4, 1), (5, 1), (7, -1), (8, 1), (9, -1), (10, 1), (11, -1), (12, -1), (14, -1), (15, 1), (17, -1), (18, -1), (19, 1), (22, 1), (30, -1), (32, -1)]] calib_rem_q35_d70 calib_xi_q35_d70 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q35_d70 = 6 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 34 calib_H_q35_d70 [[(1, -1), (2, -1), (3, 1), (5, -1), (7, -1), (8, 1), (9, -1), (11, -1), (12, 1), (13, -1)], [(15, -1), (16, 1), (17, -1), (18, -1), (19, 1), (20, 1), (21, -1)]] [[(1, 1), (2, -1), (4, 1), (5, 1), (7, -1), (8, 1), (9, -1), (10, 1), (11, -1), (14, -1), (15, 1), (16, -1), (18, -1), (19, 1), (21, -1), (22, 1), (25, -1), (30, -1), (32, -1), (33, 1)]] calib_xi_q35_d70 (by decide)

def calib_H_q39_d78 : List (List (Nat × Int)) := [[(0, -1), (1, 1), (37, 1)], [(1, -1), (3, 1), (36, 1)], [(3, -1), (7, 1), (34, 1)], [(7, 1), (15, -1), (30, -1)], [(18, -1), (19, 1), (37, 1)], [(2, -1), (5, 1), (35, 1)], [(5, -1), (11, 1), (32, 1)], [(11, 1), (13, -1), (35, -1), (37, 1)], [(6, -1), (13, 1), (31, 1)], [(5, -1), (17, 1), (19, 1), (31, -1)], [(17, -1), (20, 1), (35, 1)], [(15, -1), (22, 1), (31, 1)], [(8, -1), (17, 1), (29, 1)], [(9, -1), (15, 1), (29, 1), (35, -1)], [(15, -1), (19, 1), (28, 1), (29, -1), (35, 1)], [(3, 1), (11, -1), (21, -1), (29, 1)], [(4, -1), (9, 1), (33, 1)], [(16, -1), (21, 1), (33, 1)], [(10, -1), (21, 1), (27, 1)], [(1, -1), (7, 1), (19, 1), (27, -1), (31, -1), (33, 1)], [(7, -1), (17, 1), (23, 1), (33, -1)], [(4, -1), (14, 1), (17, 1), (30, -1), (35, -1)], [(7, 1), (11, -1), (17, -1), (26, 1), (33, 1)], [(13, -1), (24, 1), (27, 1)], [(4, -1), (6, 1), (10, -1), (18, 1), (30, 1), (36, 1)], [(12, 1), (25, -2)]]
def calib_xi_q39_d78 : List (Nat × Int) := [(1, 1), (7, 1), (9, -1), (17, -1), (21, -1), (23, -1), (29, 1), (31, 1), (35, -1), (37, 1)]
def calib_rem_q39_d78 : List (Nat × Int) := [(24, -1), (28, 1), (34, 1)]
theorem calib_q39_d78_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q39_d78.length ∧
      l1Norm (vecSub (toDenseK 38 calib_xi_q39_d78) (matVecLeftK 38 coeffs (calib_H_q39_d78.map (toDenseK 38)))) = 3) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q39_d78.length ∧
      vecSub (scaleVec 2 (toDenseK 38 calib_xi_q39_d78)) (matVecLeftK 38 coeffs (calib_H_q39_d78.map (toDenseK 38))) = zeroVec 38) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 38 calib_H_q39_d78 [[(2, 1), (7, 1), (13, 1), (14, 1), (15, 1), (19, -1), (20, -1), (23, -1)]] [] calib_rem_q39_d78 calib_xi_q39_d78 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q39_d78 = 3 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 38 calib_H_q39_d78 [[(1, -1), (3, 1), (4, 1), (7, 1), (8, 1), (13, 1), (15, 1), (16, -1), (18, -1), (19, -1)], [(20, -2), (24, 1)]] [[(1, 2), (4, 1), (6, -1), (9, -2), (10, 1), (18, -1), (21, -2), (29, 2), (30, -1), (31, 2), (33, -2), (35, -2), (36, -1), (37, 2)]] calib_xi_q39_d78 (by decide)

def calib_H_q55_d110 : List (List (Nat × Int)) := [[(0, -1), (1, 1), (53, 1)], [(1, -1), (3, 1), (52, 1)], [(3, -1), (7, 1), (50, 1)], [(7, -1), (15, 1), (46, 1)], [(2, -1), (5, 1), (51, 1)], [(5, -1), (11, 1), (48, 1)], [(4, -1), (9, 1), (49, 1)], [(6, -1), (13, 1), (47, 1)], [(17, 1), (35, -1), (36, -1)], [(8, 1), (17, -1), (45, -1)], [(18, 1), (35, -1), (37, -1)], [(11, -1), (23, 1), (42, 1)], [(26, -1), (27, 1), (53, 1)], [(13, -1), (27, 1), (40, 1)], [(23, -1), (30, 1), (47, 1)], [(25, -1), (28, 1), (51, 1)], [(12, -1), (25, 1), (41, 1)], [(9, -1), (19, 1), (44, 1)], [(24, -1), (29, 1), (49, 1)], [(14, -1), (29, 1), (39, 1)], [(21, 1), (32, -1), (43, -1)], [(10, 1), (21, -1), (43, -1)], [(3, 1), (17, -1), (19, -1), (25, 1), (39, -1), (47, 1)], [(7, 1), (13, -1), (29, 1), (35, -1), (39, -1), (51, 1)], [(2, 1), (18, -1), (39, -1), (40, -1), (46, 1), (49, 1)], [(15, -1), (31, 1), (38, 1)], [(22, 1), (31, -1), (45, -1)], [(16, -1), (33, 1), (37, 1)], [(20, -1), (33, 1), (41, 1)], [(9, -1), (16, 1), (26, -1), (29, 1), (38, 1), (48, -1)], [(8, -1), (9, 1), (12, 1), (30, -1), (39, -1), (52, -1)], [(19, -1), (34, 1), (39, 1)], [(1, -1), (2, -1), (7, 1), (17, 1), (27, 1), (31, -1), (37, 1), (41, -1), (47, 1), (48, 1)], [(3, 1), (5, -1), (13, 1), (15, -1), (23, 1), (25, -1), (33, 1), (35, -1), (45, -1), (53, 1)]]
def calib_xi_q55_d110 : List (Nat × Int) := [(1, 1), (3, 1), (5, -1), (17, -1), (19, -1), (23, 1), (27, -1), (29, 1), (31, 1), (35, -1), (39, -1), (49, -1), (51, 1), (53, 1)]
def calib_rem_q55_d110 : List (Nat × Int) := [(0, 1), (18, -1), (28, -1), (30, 1), (38, -1)]
theorem calib_q55_d110_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q55_d110.length ∧
      l1Norm (vecSub (toDenseK 54 calib_xi_q55_d110) (matVecLeftK 54 coeffs (calib_H_q55_d110.map (toDenseK 54)))) = 5) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q55_d110.length ∧
      vecSub (scaleVec 2 (toDenseK 54 calib_xi_q55_d110)) (matVecLeftK 54 coeffs (calib_H_q55_d110.map (toDenseK 54))) = zeroVec 54) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 54 calib_H_q55_d110 [[(0, -1), (1, -1), (3, 1), (9, -1), (10, -2), (12, 1), (13, -1), (15, -1), (16, -1), (22, 1)], [(23, 2), (24, -1), (27, -1), (29, -1), (30, -1), (32, -1), (33, 1)]] [[(0, 1), (7, -1), (8, -1), (12, 1), (13, 1), (15, 1), (18, -2), (19, -1), (25, 1), (26, -1), (28, -1), (35, 2), (37, 2), (39, -1), (40, -1), (41, -1), (45, 1), (46, 1), (47, 1), (51, -1), (52, -1)]] calib_rem_q55_d110 calib_xi_q55_d110 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q55_d110 = 5 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 54 calib_H_q55_d110 [[(1, -1), (3, 2), (4, -1), (9, -1), (10, -2), (12, 1), (13, -2), (14, -1), (16, -1), (22, 2)], [(23, 3), (24, -2), (25, 1), (27, -1), (29, -1), (30, -1), (32, -1), (33, 1)]] [[(1, 1), (2, 1), (3, 1), (5, -1), (7, -2), (8, -1), (12, 1), (13, 2), (15, 2), (17, -1), (18, -2), (19, -2), (23, 1), (25, 1), (26, -1), (27, -1), (30, -1), (35, 2), (37, 2), (39, -2), (40, -2), (41, -1), (45, 1), (46, 2), (47, 1), (51, -1), (52, -1), (53, 1)]] calib_xi_q55_d110 (by decide)

def calib_H_q57_d114 : List (List (Nat × Int)) := [[(0, -1), (1, 1), (55, 1)], [(1, -1), (3, 1), (54, 1)], [(3, -1), (7, 1), (52, 1)], [(7, -1), (15, 1), (48, 1)], [(2, -1), (5, 1), (53, 1)], [(5, -1), (11, 1), (50, 1)], [(11, -1), (23, 1), (44, 1)], [(23, -1), (32, 1), (47, 1)], [(8, -1), (17, 1), (47, 1)], [(4, -1), (9, 1), (51, 1)], [(9, -1), (19, 1), (46, 1)], [(17, 1), (19, -1), (53, -1), (55, 1)], [(15, -1), (21, 1), (47, 1), (53, -1)], [(10, 1), (21, -1), (45, -1)], [(7, -1), (23, 1), (29, 1), (45, -1)], [(26, 1), (29, -1), (53, -1)], [(9, -1), (27, 1), (29, 1), (47, -1)], [(9, -1), (28, 1), (29, 1), (47, -1), (55, 1)], [(14, 1), (29, -1), (41, -1)], [(4, -1), (7, 1), (41, 1), (42, -1), (45, 1), (47, -1)], [(13, 1), (23, -1), (41, -1), (51, 1)], [(14, -1), (22, 1), (44, 1), (52, -1)], [(3, -1), (11, 1), (33, 1), (41, -1)], [(3, -1), (11, 1), (16, 1), (39, -1), (41, -1)], [(1, -1), (5, 1), (35, 1), (39, -1)], [(20, 1), (35, -1), (41, -1)], [(17, 1), (35, -1), (38, -1)], [(19, 1), (36, -1), (39, -1)], [(6, -1), (23, 1), (41, 1), (49, 1), (51, -1)], [(6, -1), (30, 1), (35, 1), (41, 1), (44, -1)], [(11, -1), (25, 1), (35, 1), (49, -1)], [(15, -1), (31, 1), (40, 1)], [(24, 1), (31, -1), (49, -1)], [(5, 1), (17, -1), (31, -1), (43, 1)], [(2, -1), (8, 1), (34, 1), (40, -1)], [(1, -1), (11, 1), (12, -1), (17, 1), (31, 1), (39, -1), (49, 1)], [(1, 1), (6, 1), (10, -1), (16, -1), (28, -1), (30, 1), (40, -1), (43, 1), (46, -1), (52, -1)], [(18, 1), (37, -2)]]
def calib_xi_q57_d114 : List (Nat × Int) := [(1, 1), (5, -1), (7, 1), (9, -1), (11, -1), (13, 1), (17, 1), (21, -1), (23, -1), (25, 1), (31, 1), (33, -1), (47, -1), (55, 1)]
def calib_rem_q57_d114 : List (Nat × Int) := [(22, -1), (36, 1), (40, -1), (42, 1), (47, 1), (49, 1)]
theorem calib_q57_d114_verified :
    (∃ coeffs : List Int, coeffs.length = calib_H_q57_d114.length ∧
      l1Norm (vecSub (toDenseK 56 calib_xi_q57_d114) (matVecLeftK 56 coeffs (calib_H_q57_d114.map (toDenseK 56)))) = 6) ∧
    (∃ coeffs : List Int, coeffs.length = calib_H_q57_d114.length ∧
      vecSub (scaleVec 2 (toDenseK 56 calib_xi_q57_d114)) (matVecLeftK 56 coeffs (calib_H_q57_d114.map (toDenseK 56))) = zeroVec 56) := by
  refine ⟨?_, ?_⟩
  · have hw := sp_witness_upper_bound_split 56 calib_H_q57_d114 [[(9, 1), (10, 1), (13, 1), (14, -2), (17, 1), (18, -1), (19, -1), (20, 1), (21, -1), (22, -1)], [(23, 1), (27, -1), (28, 2), (29, -1), (30, 1), (33, -1), (36, 1)]] [[(3, 1), (7, 1), (9, -1), (10, 1), (11, -1), (13, 1), (19, 1), (21, -1), (22, -1), (23, -3), (28, 1), (33, -1), (42, 1), (44, -1), (46, 1), (51, 2), (52, 1), (55, 1)]] calib_rem_q57_d114 calib_xi_q57_d114 (by decide) (by decide) (by decide)
    have hl : l1Pairs calib_rem_q57_d114 = 6 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_split 56 calib_H_q57_d114 [[(2, 1), (6, -1), (10, 1), (11, 1), (12, -1), (13, 1), (14, -1), (17, 1), (20, 2), (22, -2)], [(23, 1), (24, -1), (28, 2), (29, -1), (30, 2), (31, 1), (33, -1), (36, 1)]] [[(3, 1), (7, 2), (9, -2), (10, 1), (11, -1), (13, 2), (15, 1), (17, 1), (21, -2), (23, -4), (28, 1), (33, -2), (44, -1), (46, 1), (47, -2), (51, 2), (52, 1), (55, 2)]] calib_xi_q57_d114 (by decide)

/-! =========================================================================
    PART 5: All 15 Unrestricted-Z Global Optimality & Farkas Certificates
    ========================================================================= -/

/-! Target q=44, d=44 (K=21, opt_ell=7) -/
def xi_q44_d44 : List (Nat × Int) := [(0, 1), (1, -1), (2, -1), (4, 1), (5, 1), (6, -1), (9, -1), (10, -1), (12, 1), (13, 1), (17, 1), (19, 1)]
def rem_q44_d44 : List (Nat × Int) := [(4, 1), (8, 1), (10, -1), (11, -1), (14, -1), (18, -1), (20, 1)]
def HT_q44_d44 : SpVecTree := (SpVecTree.node 8 11 (SpVecTree.leaf [[(0, -1), (1, 1), (20, 1)], [(1, -1), (3, 1), (19, 1)], [(9, 1), (11, -1), (19, -1)], [(5, 1), (11, -1), (15, -1)], [(2, 1), (5, -1), (18, -1)], [(7, 1), (13, -1), (15, -1)], [(3, 1), (7, -1), (17, -1)], [(6, 1), (13, -1), (14, -1)]]) (SpVecTree.leaf [[(8, 1), (12, -1), (17, -1)], [(4, 1), (9, -1), (16, -1)], [(0, -1), (2, 1), (4, -1), (6, 1), (8, -1), (10, 2), (12, -1), (14, 1), (16, -1), (18, 1), (20, -1)]]))
def H_q44_d44 : List (List (Nat × Int)) := HT_q44_d44.toList
def GT_q44_d44 : SpVecTree := (SpVecTree.node 8 22 (SpVecTree.leaf [[(1, 1), (3, -1), (19, -1)], [(5, 1), (11, -1), (15, -1)], [(9, 1), (11, -1), (19, -1)], [(7, -1), (13, 1), (15, 1)], [(3, -1), (7, 1), (17, 1)], [(3, 1), (7, -1), (17, -1)], [(7, 1), (13, -1), (15, -1)], [(9, -1), (11, 1), (19, 1)]]) (SpVecTree.node 8 14 (SpVecTree.leaf [[(5, -1), (11, 1), (15, 1)], [(1, -1), (3, 1), (19, 1)], [(0, 1), (1, -1), (20, -1)], [(2, 1), (5, -1), (18, -1)], [(4, 1), (9, -1), (16, -1)], [(6, 1), (13, -1), (14, -1)], [(8, 1), (12, -1), (17, -1)], [(8, -1), (12, 1), (17, 1)]]) (SpVecTree.leaf [[(6, -1), (13, 1), (14, 1)], [(4, -1), (9, 1), (16, 1)], [(2, -1), (5, 1), (18, 1)], [(0, -1), (1, 1), (20, 1)], [(0, 1), (2, -1), (4, 1), (6, -1), (8, 1), (10, -2), (12, 1), (14, -1), (16, 1), (18, -1), (20, 1)], [(0, -1), (2, 1), (4, -1), (6, 1), (8, -1), (10, 2), (12, -1), (14, 1), (16, -1), (18, 1), (20, -1)]])))
def G_q44_d44 : List (List (Nat × Int)) := GT_q44_d44.toList
def sc_tree_q44_d44 : SCChunkTree := (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1)]], []), ([[(3, 1)]], []), ([[(2, 1)]], []), ([[(5, -1)]], []), ([[(6, -1)]], []), ([[(6, 1)]], []), ([[(5, 1)]], []), ([[(2, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(3, -1)]], []), ([[(1, 1)]], []), ([[(0, -1)]], []), ([[(4, 1)]], []), ([[(9, 1)]], []), ([[(7, 1)]], []), ([[(8, 1)]], []), ([[(8, -1)]], [])]) (SCChunkTree.leaf [([[(7, -1)]], []), ([[(9, -1)]], []), ([[(4, -1)]], []), ([[(0, 1)]], []), ([[(10, -1)]], []), ([[(10, 1)]], [])])))
def su_tree_q44_d44 : SCChunkTree := (SCChunkTree.node (SCChunkTree.leaf [([[(19, 1)]], []), ([[(9, 1)]], []), ([[(7, -1)]], []), ([[(8, -1)]], []), ([[(18, -1)]], []), ([[(6, 1)]], []), ([[(5, 1)]], []), ([[(16, -1)]], [])]) (SCChunkTree.leaf [([[(15, -1)]], []), ([[(17, -1)]], []), ([[(21, 1)]], [])]))
def tree_q44_d44 : SpFarkasTree := (SpFarkasTree.branch 10 (-1) (SpFarkasTree.branch 9 0 (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, 1), (6, 2), (7, 1), (8, -2), (9, -2), (10, 2), (11, -1), (12, -2), (14, 2), (15, 1), (16, -2), (18, 2), (19, -1), (20, -2)] [(9, 4), (10, 22)] []) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, -1), (4, -2), (6, 2), (7, -1), (8, -2), (9, 2), (10, 2), (11, 1), (12, -2), (14, 2), (15, -1), (18, 2), (19, 1), (20, -2)] [(10, 22)] [(9, 4)])) (SpFarkasTree.branch 9 0 (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (3, 1), (4, 2), (6, -2), (7, 1), (8, 2), (9, -2), (10, -2), (11, -1), (12, 2), (14, -2), (15, 1), (18, -2), (19, -1), (20, 2)] [(9, 4)] [(10, 22)]) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (3, -1), (6, -2), (7, -1), (8, 2), (9, 2), (10, -2), (11, 1), (12, 2), (14, -2), (15, -1), (16, 2), (18, -2), (19, 1), (20, 2)] [] [(9, 4), (10, 22)])))
theorem target_q44_d44_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q44_d44.length →
      l1Norm (vecSub (toDenseK 21 xi_q44_d44) (matVecLeftK 21 coeffs (G_q44_d44.map (toDenseK 21)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d44.length ∧
      l1Norm (vecSub (toDenseK 21 xi_q44_d44) (matVecLeftK 21 coeffs (G_q44_d44.map (toDenseK 21)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d44.length ∧
      vecSub (scaleVec 2 (toDenseK 21 xi_q44_d44)) (matVecLeftK 21 coeffs (G_q44_d44.map (toDenseK 21))) = zeroVec 21) ∧
    (∀ (z : List Int), z.length = H_q44_d44.length →
      ∃ (coeffs : List Int), coeffs.length = G_q44_d44.length ∧
        matVecLeftK 21 z (H_q44_d44.map (toDenseK 21)) =
        matVecLeftK 21 coeffs (G_q44_d44.map (toDenseK 21))) := by
  have hwH : HT_q44_d44.wellSized = true := by decide
  have hwG : GT_q44_d44.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q44_d44 sc_tree_q44_d44 GT_q44_d44 = true := by decide
    have hsc := checkSCTree_sound HT_q44_d44 hwH sc_tree_q44_d44 GT_q44_d44 hsc_ok
    have hft : checkSpTree 21 H_q44_d44 xi_q44_d44 6 tree_q44_d44 = true := by decide
    exact sp_gens_farkas_lower_bound 21 H_q44_d44 _ G_q44_d44 xi_q44_d44 6 tree_q44_d44 hsc hft
  · have hw := sp_witness_upper_bound_splitT 21 GT_q44_d44 hwG [[(5, -1), (6, -1), (8, -1), (9, 1), (17, -1), (21, -1)]] [] rem_q44_d44 xi_q44_d44 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q44_d44 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 21 GT_q44_d44 hwG [[(5, -1), (6, -1), (7, 1), (8, -1), (9, 1), (15, 1), (16, 1), (17, -1), (18, 1), (19, -1)], [(21, -1)]] [[(0, 1), (1, -2), (2, -1), (4, 1), (5, 2), (6, -1), (8, -1), (9, -2), (12, 1), (13, 2), (14, 1), (16, -1), (17, 2), (18, 1), (19, 2), (20, -1)]] xi_q44_d44 (by decide)
  · have hsu_ok : checkSCTree GT_q44_d44 su_tree_q44_d44 HT_q44_d44 = true := by decide
    have hsu := checkSCTree_sound GT_q44_d44 hwG su_tree_q44_d44 HT_q44_d44 hsu_ok
    exact checkSparseGens_basis_sound 21 G_q44_d44 _ H_q44_d44 hsu

/-! Target q=44, d=88 (K=43, opt_ell=7) -/
def xi_q44_d88 : List (Nat × Int) := [(1, 1), (3, -1), (5, -1), (9, 1), (11, 1), (13, -1), (19, -1), (21, -1), (25, 1), (27, 1), (35, 1), (39, 1)]
def rem_q44_d88 : List (Nat × Int) := [(5, -1), (9, 1), (17, 1), (21, -1), (29, -1), (31, 1), (41, 1)]
def HT_q44_d88 : SpVecTree := (SpVecTree.node 8 23 (SpVecTree.leaf [[(0, -1), (1, 1), (42, 1)], [(1, -1), (3, 1), (41, 1)], [(3, -1), (7, 1), (39, 1)], [(2, -1), (5, 1), (40, 1)], [(5, -1), (11, 1), (37, 1)], [(11, 1), (23, -1), (31, -1)], [(19, 1), (23, -1), (39, -1)], [(15, 1), (27, -1), (31, -1)]]) (SpVecTree.node 8 15 (SpVecTree.leaf [[(7, 1), (15, -1), (35, -1)], [(13, 1), (27, -1), (29, -1)], [(17, 1), (25, -1), (35, -1)], [(6, 1), (13, -1), (36, -1)], [(14, 1), (28, -1), (29, -1)], [(12, 1), (25, -1), (30, -1)], [(8, 1), (17, -1), (34, -1)], [(9, 1), (19, -1), (33, -1)]]) (SpVecTree.leaf [[(18, 1), (24, -1), (37, -1)], [(4, -1), (9, 1), (38, 1)], [(16, 1), (26, -1), (33, -1)], [(20, -1), (22, 1), (41, 1)], [(10, -1), (21, 1), (32, 1)], [(0, -1), (6, 1), (8, -1), (14, 1), (16, -1), (21, 1), (22, 1), (24, -1), (30, 1), (38, 1), (40, -1)], [(2, -1), (4, 1), (12, 1), (18, -1), (20, 1), (21, -1), (26, -1), (28, 1), (34, -1), (36, 1), (42, -1)]])))
def H_q44_d88 : List (List (Nat × Int)) := HT_q44_d88.toList
def GT_q44_d88 : SpVecTree := (SpVecTree.node 22 48 (SpVecTree.node 8 22 (SpVecTree.leaf [[(10, 1), (21, -1), (32, -1)], [(10, -1), (21, 1), (32, 1)], [(3, 1), (7, -1), (39, -1)], [(11, 1), (23, -1), (31, -1)], [(19, 1), (23, -1), (39, -1)], [(15, -1), (27, 1), (31, 1)], [(7, -1), (15, 1), (35, 1)], [(7, 1), (15, -1), (35, -1)]]) (SpVecTree.node 8 14 (SpVecTree.leaf [[(15, 1), (27, -1), (31, -1)], [(19, -1), (23, 1), (39, 1)], [(11, -1), (23, 1), (31, 1)], [(3, -1), (7, 1), (39, 1)], [(1, 1), (3, -1), (41, -1)], [(5, 1), (11, -1), (37, -1)], [(9, 1), (19, -1), (33, -1)], [(13, 1), (27, -1), (29, -1)]]) (SpVecTree.leaf [[(17, 1), (25, -1), (35, -1)], [(17, -1), (25, 1), (35, 1)], [(13, -1), (27, 1), (29, 1)], [(9, -1), (19, 1), (33, 1)], [(5, -1), (11, 1), (37, 1)], [(1, -1), (3, 1), (41, 1)]]))) (SpVecTree.node 10 26 (SpVecTree.node 2 10 (SpVecTree.leaf [[(1, 1), (5, -1), (9, 1), (13, -1), (17, 1), (21, -2), (25, 1), (29, -1), (33, 1), (37, -1), (41, 1)], [(1, -1), (5, 1), (9, -1), (13, 1), (17, -1), (21, 2), (25, -1), (29, 1), (33, -1), (37, 1), (41, -1)]]) (SpVecTree.leaf [[(0, 1), (1, -1), (42, -1)], [(2, 1), (5, -1), (40, -1)], [(4, 1), (9, -1), (38, -1)], [(6, 1), (13, -1), (36, -1)], [(8, 1), (17, -1), (34, -1)], [(12, 1), (25, -1), (30, -1)], [(14, 1), (28, -1), (29, -1)], [(16, 1), (26, -1), (33, -1)]])) (SpVecTree.node 8 16 (SpVecTree.leaf [[(18, 1), (24, -1), (37, -1)], [(20, 1), (22, -1), (41, -1)], [(20, -1), (22, 1), (41, 1)], [(18, -1), (24, 1), (37, 1)], [(16, -1), (26, 1), (33, 1)], [(14, -1), (28, 1), (29, 1)], [(12, -1), (25, 1), (30, 1)], [(8, -1), (17, 1), (34, 1)]]) (SpVecTree.leaf [[(6, -1), (13, 1), (36, 1)], [(4, -1), (9, 1), (38, 1)], [(2, -1), (5, 1), (40, 1)], [(0, -1), (1, 1), (42, 1)], [(0, 1), (6, -1), (8, 1), (10, -1), (14, -1), (16, 1), (22, -1), (24, 1), (30, -1), (32, 1), (38, -1), (40, 1)], [(2, 1), (4, -1), (10, 1), (12, -1), (18, 1), (20, -1), (26, 1), (28, -1), (32, -1), (34, 1), (36, -1), (42, 1)], [(2, -1), (4, 1), (10, -1), (12, 1), (18, -1), (20, 1), (26, -1), (28, 1), (32, 1), (34, -1), (36, 1), (42, -1)], [(0, -1), (6, 1), (8, -1), (10, 1), (14, 1), (16, -1), (22, 1), (24, -1), (30, 1), (32, -1), (38, 1), (40, -1)]]))))
def G_q44_d88 : List (List (Nat × Int)) := GT_q44_d88.toList
def sc_tree_q44_d88 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(20, -1)]], []), ([[(20, 1)]], []), ([[(2, -1)]], []), ([[(5, 1)]], []), ([[(6, 1)]], []), ([[(7, -1)]], []), ([[(8, -1)]], []), ([[(8, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(7, 1)]], []), ([[(6, -1)]], []), ([[(5, -1)]], []), ([[(2, 1)]], []), ([[(1, -1)]], []), ([[(4, -1)]], []), ([[(15, 1)]], []), ([[(9, 1)]], [])]) (SCChunkTree.leaf [([[(10, 1)]], []), ([[(10, -1)]], []), ([[(9, -1)]], []), ([[(15, -1)]], []), ([[(4, 1)]], []), ([[(1, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(0, 1), (3, -1), (11, 1), (12, 1), (13, -1), (14, -1), (16, 1), (17, 1), (18, -1), (19, 1)], [(21, -1), (22, 1)]], [[(0, -1), (1, 1), (2, 1), (4, -1), (5, -1), (6, 1), (8, -1), (9, 1), (12, -1), (13, -1), (14, 1), (16, -1), (17, 1), (18, 1), (20, -1), (22, 1), (24, -1), (25, 1), (26, 1), (28, -1), (29, -1), (30, 1), (33, 1), (34, 1), (36, -1), (37, -1), (38, 1), (40, -1), (41, 1), (42, 1)]]), ([[(0, -1), (3, 1), (11, -1), (12, -1), (13, 1), (14, 1), (16, -1), (17, -1), (18, 1), (19, -1)], [(21, 1), (22, -1)]], [[(0, 1), (1, -1), (2, -1), (4, 1), (5, 1), (6, -1), (8, 1), (9, -1), (12, 1), (13, 1), (14, -1), (16, 1), (17, -1), (18, -1), (20, 1), (22, -1), (24, 1), (25, -1), (26, -1), (28, 1), (29, 1), (30, -1), (33, -1), (34, -1), (36, 1), (37, 1), (38, -1), (40, 1), (41, -1), (42, -1)]])]) (SCChunkTree.leaf [([[(0, -1)]], []), ([[(3, -1)]], []), ([[(17, -1)]], []), ([[(11, 1)]], []), ([[(14, 1)]], []), ([[(13, 1)]], []), ([[(12, 1)]], []), ([[(18, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(16, 1)]], []), ([[(19, -1)]], []), ([[(19, 1)]], []), ([[(16, -1)]], []), ([[(18, -1)]], []), ([[(12, -1)]], []), ([[(13, -1)]], []), ([[(14, -1)]], [])]) (SCChunkTree.leaf [([[(11, -1)]], []), ([[(17, 1)]], []), ([[(3, 1)]], []), ([[(0, 1)]], []), ([[(20, 1), (21, -1)]], []), ([[(20, -1), (22, -1)]], []), ([[(20, 1), (22, 1)]], []), ([[(20, -1), (21, 1)]], [])]))))
def su_tree_q44_d88 : SCChunkTree := (SCChunkTree.node (SCChunkTree.leaf [([[(43, 1)]], []), ([[(21, 1)]], []), ([[(11, 1)]], []), ([[(42, 1)]], []), ([[(20, 1)]], []), ([[(10, -1)]], []), ([[(9, -1)]], []), ([[(8, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(7, 1)]], []), ([[(18, -1)]], []), ([[(17, -1)]], []), ([[(40, -1)]], []), ([[(37, -1)]], []), ([[(38, -1)]], []), ([[(39, -1)]], []), ([[(19, -1)]], [])]) (SCChunkTree.leaf [([[(35, -1)]], []), ([[(41, 1)]], []), ([[(36, -1)]], []), ([[(34, 1)]], []), ([[(1, 1)]], []), ([[(1, 1), (47, 1)]], []), ([[(1, -1), (46, 1)]], [])])))
def tree_q44_d88 : SpFarkasTree := (SpFarkasTree.branch 22 0 (SpFarkasTree.branch 21 (-1) (SpFarkasTree.leaf 1 [(0, -1), (2, -1), (4, 1), (6, 1), (8, -1), (12, 1), (14, 1), (16, -1), (18, -1), (20, 1), (22, 1), (24, -1), (26, -1), (28, 1), (30, 1), (34, -1), (36, 1), (38, 1), (40, -1), (42, -1)] [(21, 10), (22, 10)] []) (SpFarkasTree.branch 15 0 (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (2, -2), (5, -2), (6, -2), (7, 1), (9, 2), (13, -2), (15, 1), (17, 2), (18, -2), (19, -2), (20, 2), (21, -2), (23, -1), (25, 2), (28, 2), (29, -2), (30, -2), (31, 1), (32, 2), (34, -2), (37, -2), (38, -2), (39, -1), (41, 2)] [(15, 4), (22, 12)] [(21, 10)]) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (2, -2), (5, -2), (6, -2), (7, -1), (13, -2), (15, -1), (16, 2), (17, 2), (18, -2), (19, 2), (20, 2), (21, -2), (23, 1), (25, 2), (28, 2), (29, -2), (30, -2), (31, -1), (32, 2), (33, 2), (34, -2), (37, -2), (39, 1), (41, 2)] [(22, 12)] [(15, 4), (21, 10)]))) (SpFarkasTree.branch 21 (-1) (SpFarkasTree.branch 15 0 (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (2, 2), (5, 2), (6, 2), (7, 1), (13, 2), (15, 1), (16, -2), (17, -2), (18, 2), (19, -2), (20, -2), (21, 2), (23, -1), (25, -2), (28, -2), (29, 2), (30, 2), (31, 1), (32, -2), (33, -2), (34, 2), (37, 2), (39, -1), (41, -2)] [(15, 4), (21, 10)] [(22, 12)]) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (2, 2), (5, 2), (6, 2), (7, -1), (9, -2), (13, 2), (15, -1), (17, -2), (18, 2), (19, 2), (20, -2), (21, 2), (23, 1), (25, -2), (28, -2), (29, 2), (30, 2), (31, -1), (32, -2), (34, 2), (37, 2), (38, 2), (39, 1), (41, -2)] [(21, 10)] [(15, 4), (22, 12)])) (SpFarkasTree.leaf 1 [(0, 1), (2, 1), (4, -1), (6, -1), (8, 1), (12, -1), (14, -1), (16, 1), (18, 1), (20, -1), (22, -1), (24, 1), (26, 1), (28, -1), (30, -1), (34, 1), (36, -1), (38, -1), (40, 1), (42, 1)] [] [(21, 10), (22, 10)])))
theorem target_q44_d88_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q44_d88.length →
      l1Norm (vecSub (toDenseK 43 xi_q44_d88) (matVecLeftK 43 coeffs (G_q44_d88.map (toDenseK 43)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d88.length ∧
      l1Norm (vecSub (toDenseK 43 xi_q44_d88) (matVecLeftK 43 coeffs (G_q44_d88.map (toDenseK 43)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d88.length ∧
      vecSub (scaleVec 2 (toDenseK 43 xi_q44_d88)) (matVecLeftK 43 coeffs (G_q44_d88.map (toDenseK 43))) = zeroVec 43) ∧
    (∀ (z : List Int), z.length = H_q44_d88.length →
      ∃ (coeffs : List Int), coeffs.length = G_q44_d88.length ∧
        matVecLeftK 43 z (H_q44_d88.map (toDenseK 43)) =
        matVecLeftK 43 coeffs (G_q44_d88.map (toDenseK 43))) := by
  have hwH : HT_q44_d88.wellSized = true := by decide
  have hwG : GT_q44_d88.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q44_d88 sc_tree_q44_d88 GT_q44_d88 = true := by decide
    have hsc := checkSCTree_sound HT_q44_d88 hwH sc_tree_q44_d88 GT_q44_d88 hsc_ok
    have hft : checkSpTree 43 H_q44_d88 xi_q44_d88 6 tree_q44_d88 = true := by decide
    exact sp_gens_farkas_lower_bound 43 H_q44_d88 _ G_q44_d88 xi_q44_d88 6 tree_q44_d88 hsc hft
  · have hw := sp_witness_upper_bound_splitT 43 GT_q44_d88 hwG [[(1, -2), (7, -1), (8, -1), (11, 1), (19, -1), (20, 1), (34, 1), (35, -1), (36, 1), (37, -1)], [(38, 1), (39, 1), (40, -1), (41, 1), (42, -1), (43, 1), (46, 1), (47, -1)]] [[(3, -1), (5, -1), (9, 1), (10, 2), (11, 1), (14, 1), (16, -1), (18, 1), (19, -1), (20, -1), (21, -2), (22, 1), (24, -1), (26, 1), (27, 1), (28, -1), (29, -1), (31, 1), (32, -2), (35, 1), (39, 1), (41, 1)]] rem_q44_d88 xi_q44_d88 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q44_d88 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 43 GT_q44_d88 hwG [[(1, -2), (7, -1), (8, -1), (9, 1), (10, -1), (11, 1), (17, 1), (18, 1), (19, -1), (20, 1)], [(21, -1), (34, 1), (35, -1), (36, 1), (37, -1), (38, 1), (39, 1), (40, -1), (41, 1), (42, -1)], [(43, 1), (46, 1), (47, -1)]] [[(3, -1), (5, -1), (9, 1), (10, 2), (11, 2), (13, -1), (17, -1), (19, -2), (21, -2), (25, 1), (27, 2), (29, 1), (32, -2), (33, -1), (35, 2), (37, 1), (39, 2)], [(1, 1), (2, 1), (3, -2), (4, -1), (5, -2), (6, 1), (8, -1), (9, 2), (10, 2), (11, 2), (12, -1), (13, -2), (14, 1), (16, -1), (18, 1), (19, -2), (20, -1), (21, -2), (22, 1), (24, -1), (25, 2), (26, 1), (27, 2), (28, -1), (30, 1), (32, -2), (34, 1), (35, 2), (36, -1), (38, 1), (39, 2), (40, -1)]] xi_q44_d88 (by decide)
  · have hsu_ok : checkSCTree GT_q44_d88 su_tree_q44_d88 HT_q44_d88 = true := by decide
    have hsu := checkSCTree_sound GT_q44_d88 hwG su_tree_q44_d88 HT_q44_d88 hsu_ok
    exact checkSparseGens_basis_sound 43 G_q44_d88 _ H_q44_d88 hsu

/-! Target q=44, d=132 (K=65, opt_ell=7) -/
def xi_q44_d132 : List (Nat × Int) := [(2, 1), (5, -1), (8, -1), (14, 1), (17, 1), (20, -1), (29, -1), (32, -1), (38, 1), (41, 1), (53, 1), (59, 1)]
def rem_q44_d132 : List (Nat × Int) := [(18, -1), (24, 1), (26, 1), (28, 1), (32, -1), (35, -1), (58, -1)]
def HT_q44_d132 : SpVecTree := (SpVecTree.node 24 45 (SpVecTree.node 15 24 (SpVecTree.node 8 15 (SpVecTree.node 6 8 (SpVecTree.leaf [[(0, -1), (1, 1), (64, 1)], [(1, -1), (3, 1), (63, 1)], [(3, -1), (7, 1), (61, 1)], [(7, -1), (15, 1), (57, 1)], [(2, -1), (5, 1), (62, 1)], [(5, -1), (11, 1), (59, 1)]]) (SpVecTree.leaf [[(11, -1), (23, 1), (53, 1)], [(5, -1), (19, 1), (53, 1), (63, 1)]])) (SpVecTree.node 6 7 (SpVecTree.leaf [[(9, -1), (19, 1), (55, 1)], [(19, -1), (39, 1), (45, 1)], [(4, -1), (9, 1), (60, 1)], [(25, -1), (39, 1), (51, 1)], [(17, -1), (25, 1), (53, 1), (61, -1)], [(12, 1), (25, -1), (52, -1)]]) (SpVecTree.leaf [[(29, -1), (35, 1), (59, 1)]]))) (SpVecTree.node 2 9 (SpVecTree.node 1 2 (SpVecTree.leaf [[(13, -1), (27, 1), (51, 1)]]) (SpVecTree.leaf [[(15, 1), (17, -1), (27, -1), (29, 1)]])) (SpVecTree.node 3 7 (SpVecTree.leaf [[(17, 1), (35, -1), (47, -1)], [(7, 1), (23, -1), (35, -1), (51, 1)], [(1, -1), (5, 1), (41, 1), (45, -1)]]) (SpVecTree.node 2 4 (SpVecTree.leaf [[(5, -1), (29, 1), (31, 1), (55, -1)], [(9, -1), (29, 1), (33, 1), (53, -1)]]) (SpVecTree.leaf [[(1, -1), (7, 1), (9, -1), (25, 1), (27, 1), (49, -1)], [(27, -1), (37, 1), (55, 1)]]))))) (SpVecTree.node 12 21 (SpVecTree.node 2 12 (SpVecTree.node 1 2 (SpVecTree.leaf [[(14, 1), (29, -1), (50, -1)]]) (SpVecTree.leaf [[(8, 1), (17, -1), (56, -1)]])) (SpVecTree.node 2 10 (SpVecTree.leaf [[(26, -1), (38, 1), (53, 1)], [(9, -1), (16, 1), (29, 1), (48, -1), (53, -1)]]) (SpVecTree.leaf [[(16, -1), (26, 1), (50, 1), (60, -1)], [(30, -1), (34, 1), (61, 1)], [(8, -1), (26, 1), (34, 1), (52, -1)], [(18, 1), (27, -1), (46, -1), (55, 1)], [(1, -1), (7, 1), (9, -1), (24, -1), (25, 1), (27, 1), (40, 1)], [(18, -1), (24, 1), (56, 1), (62, -1)], [(1, -1), (5, 1), (20, 1), (44, -1), (45, -1)], [(28, -1), (36, 1), (57, 1)]]))) (SpVecTree.node 5 9 (SpVecTree.node 4 5 (SpVecTree.leaf [[(6, -1), (13, 1), (58, 1)], [(22, -1), (42, 1), (45, 1)], [(20, -1), (22, 1), (62, 1), (64, -1)], [(6, -1), (20, 1), (36, 1), (50, -1)]]) (SpVecTree.leaf [[(1, -1), (7, 1), (13, -1), (21, 1), (45, 1), (49, -1), (55, 1)]])) (SpVecTree.node 1 4 (SpVecTree.leaf [[(10, -1), (21, 1), (54, 1)]]) (SpVecTree.node 2 3 (SpVecTree.leaf [[(21, -1), (43, 2)], [(10, 1), (12, -1), (16, -1), (22, 1), (28, -1), (30, 1), (40, -1), (46, 1), (54, 1), (58, 1), (60, -1), (64, -1)]]) (SpVecTree.leaf [[(10, -1), (32, 2), (54, -1)]]))))))
def H_q44_d132 : List (List (Nat × Int)) := HT_q44_d132.toList
def GT_q44_d132 : SpVecTree := (SpVecTree.node 70 116 (SpVecTree.node 36 70 (SpVecTree.node 24 36 (SpVecTree.node 8 24 (SpVecTree.leaf [[(21, 1), (43, -2)], [(21, -1), (43, 2)], [(10, 1), (21, -1), (54, -1)], [(10, -1), (21, 1), (54, 1)], [(10, 1), (32, -2), (54, 1)], [(10, -1), (32, 2), (54, -1)], [(5, 1), (11, -1), (59, -1)], [(17, 1), (35, -1), (47, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(29, 1), (35, -1), (59, -1)], [(23, -1), (41, 1), (47, 1)], [(11, -1), (23, 1), (53, 1)], [(11, 1), (23, -1), (53, -1)], [(23, 1), (41, -1), (47, -1)], [(29, -1), (35, 1), (59, 1)], [(17, -1), (35, 1), (47, 1)], [(5, -1), (11, 1), (59, 1)]]) (SpVecTree.leaf [[(3, 1), (11, -1), (39, -1), (47, 1)], [(7, 1), (23, -1), (35, -1), (51, 1)], [(15, 1), (27, -1), (47, -1), (59, 1)], [(19, 1), (23, -1), (59, -1), (63, 1)], [(15, -1), (27, 1), (47, 1), (59, -1)], [(11, -1), (31, 1), (35, 1), (55, -1)], [(3, -1), (11, 1), (39, 1), (47, -1)], [(11, 1), (31, -1), (35, -1), (55, 1)]]))) (SpVecTree.node 2 12 (SpVecTree.leaf [[(19, -1), (23, 1), (59, 1), (63, -1)], [(7, -1), (23, 1), (35, 1), (51, -1)]]) (SpVecTree.node 2 10 (SpVecTree.leaf [[(3, 1), (7, -1), (15, 1), (19, -1), (27, 1), (31, -1), (39, 1), (43, -2), (51, 1), (55, -1), (63, 1)], [(3, -1), (7, 1), (15, -1), (19, 1), (27, -1), (31, 1), (39, -1), (43, 2), (51, -1), (55, 1), (63, -1)]]) (SpVecTree.leaf [[(2, 1), (5, -1), (62, -1)], [(8, 1), (17, -1), (56, -1)], [(14, 1), (29, -1), (50, -1)], [(20, 1), (41, -1), (44, -1)], [(26, 1), (38, -1), (53, -1)], [(26, -1), (38, 1), (53, 1)], [(20, -1), (41, 1), (44, 1)], [(14, -1), (29, 1), (50, 1)]])))) (SpVecTree.node 12 34 (SpVecTree.node 2 12 (SpVecTree.leaf [[(8, -1), (17, 1), (56, 1)], [(2, -1), (5, 1), (62, 1)]]) (SpVecTree.node 2 10 (SpVecTree.leaf [[(2, 1), (8, -1), (14, 1), (20, -1), (26, 1), (32, -2), (38, 1), (44, -1), (50, 1), (56, -1), (62, 1)], [(2, -1), (8, 1), (14, -1), (20, 1), (26, -1), (32, 2), (38, -1), (44, 1), (50, -1), (56, 1), (62, -1)]]) (SpVecTree.leaf [[(1, 1), (3, -1), (63, -1)], [(9, 1), (19, -1), (55, -1)], [(13, 1), (27, -1), (51, -1)], [(25, 1), (39, -1), (51, -1)], [(31, -1), (33, 1), (63, 1)], [(27, -1), (37, 1), (55, 1)], [(19, -1), (39, 1), (45, 1)], [(15, -1), (31, 1), (49, 1)]]))) (SpVecTree.node 8 22 (SpVecTree.leaf [[(7, -1), (15, 1), (57, 1)], [(3, -1), (7, 1), (61, 1)], [(3, 1), (7, -1), (61, -1)], [(7, 1), (15, -1), (57, -1)], [(15, 1), (31, -1), (49, -1)], [(19, 1), (39, -1), (45, -1)], [(27, 1), (37, -1), (55, -1)], [(31, 1), (33, -1), (63, -1)]]) (SpVecTree.node 8 14 (SpVecTree.leaf [[(25, -1), (39, 1), (51, 1)], [(13, -1), (27, 1), (51, 1)], [(9, -1), (19, 1), (55, 1)], [(1, -1), (3, 1), (63, 1)], [(1, 1), (5, -1), (41, -1), (45, 1)], [(9, 1), (29, -1), (33, -1), (53, 1)], [(13, 1), (29, -1), (41, -1), (57, 1)], [(17, -1), (25, 1), (53, 1), (61, -1)]]) (SpVecTree.leaf [[(9, -1), (29, 1), (33, 1), (53, -1)], [(5, -1), (17, 1), (37, 1), (49, -1)], [(5, 1), (17, -1), (37, -1), (49, 1)], [(17, 1), (25, -1), (53, -1), (61, 1)], [(13, -1), (29, 1), (41, 1), (57, -1)], [(1, -1), (5, 1), (41, 1), (45, -1)]]))))) (SpVecTree.node 31 46 (SpVecTree.node 18 31 (SpVecTree.node 2 18 (SpVecTree.leaf [[(1, 1), (9, -1), (13, 1), (21, -2), (25, 1), (33, -1), (37, 1), (45, -1), (49, 1), (57, -1), (61, 1)], [(1, -1), (9, 1), (13, -1), (21, 2), (25, -1), (33, 1), (37, -1), (45, 1), (49, -1), (57, 1), (61, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(0, 1), (1, -1), (64, -1)], [(4, 1), (9, -1), (60, -1)], [(6, 1), (13, -1), (58, -1)], [(12, 1), (25, -1), (52, -1)], [(16, 1), (33, -1), (48, -1)], [(18, 1), (37, -1), (46, -1)], [(22, 1), (42, -1), (45, -1)], [(24, 1), (40, -1), (49, -1)]]) (SpVecTree.leaf [[(28, 1), (36, -1), (57, -1)], [(30, 1), (34, -1), (61, -1)], [(30, -1), (34, 1), (61, 1)], [(28, -1), (36, 1), (57, 1)], [(24, -1), (40, 1), (49, 1)], [(22, -1), (42, 1), (45, 1)], [(18, -1), (37, 1), (46, 1)], [(16, -1), (33, 1), (48, 1)]]))) (SpVecTree.node 8 13 (SpVecTree.leaf [[(12, -1), (25, 1), (52, 1)], [(6, -1), (13, 1), (58, 1)], [(4, -1), (9, 1), (60, 1)], [(0, -1), (1, 1), (64, 1)], [(0, 1), (2, -1), (42, -1), (44, 1)], [(4, 1), (14, -1), (38, -1), (48, 1)], [(6, 1), (20, -1), (36, -1), (50, 1)], [(12, 1), (30, -1), (38, -1), (56, 1)]]) (SpVecTree.node 4 5 (SpVecTree.leaf [[(16, 1), (26, -1), (50, -1), (60, 1)], [(18, 1), (24, -1), (56, -1), (62, 1)], [(20, -1), (22, 1), (62, 1), (64, -1)], [(18, -1), (24, 1), (56, 1), (62, -1)]]) (SpVecTree.leaf [[(14, -1), (28, 1), (44, 1), (58, -1)]])))) (SpVecTree.node 11 15 (SpVecTree.node 7 11 (SpVecTree.leaf [[(12, -1), (30, 1), (38, 1), (56, -1)], [(8, -1), (26, 1), (34, 1), (52, -1)], [(6, -1), (20, 1), (36, 1), (50, -1)], [(2, -1), (8, 1), (40, 1), (46, -1)], [(0, -1), (2, 1), (42, 1), (44, -1)], [(2, 1), (8, -1), (40, -1), (46, 1)], [(8, 1), (26, -1), (34, -1), (52, 1)]]) (SpVecTree.node 1 4 (SpVecTree.leaf [[(14, 1), (28, -1), (44, -1), (58, 1)]]) (SpVecTree.leaf [[(20, 1), (22, -1), (62, -1), (64, 1)], [(16, -1), (26, 1), (50, 1), (60, -1)], [(4, -1), (14, 1), (38, 1), (48, -1)]]))) (SpVecTree.node 1 4 (SpVecTree.leaf [[(0, 1), (10, -2), (12, 1), (22, -1), (24, 1), (34, -1), (36, 1), (46, -1), (48, 1), (58, -1), (60, 1)]]) (SpVecTree.node 2 3 (SpVecTree.leaf [[(4, 1), (6, -1), (16, 1), (18, -1), (28, 1), (30, -1), (40, 1), (42, -1), (52, 1), (54, -2), (64, 1)], [(4, -1), (6, 1), (16, -1), (18, 1), (28, -1), (30, 1), (40, -1), (42, 1), (52, -1), (54, 2), (64, -1)]]) (SpVecTree.leaf [[(0, -1), (10, 2), (12, -1), (22, 1), (24, -1), (34, 1), (36, -1), (46, 1), (48, -1), (58, 1), (60, -1)]]))))))
def G_q44_d132 : List (List (Nat × Int)) := GT_q44_d132.toList
def sc_tree_q44_d132 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(42, -1)]], []), ([[(42, 1)]], []), ([[(41, -1)]], []), ([[(41, 1)]], []), ([[(44, -1)]], []), ([[(44, 1)]], []), ([[(5, -1)]], []), ([[(17, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(14, -1)]], []), ([[(1, -1), (2, -1), (7, 1), (9, 1), (11, -1), (12, -1), (17, -1), (18, 1), (19, 1)]], []), ([[(6, 1)]], []), ([[(6, -1)]], []), ([[(1, 1), (2, 1), (7, -1), (9, -1), (11, 1), (12, 1), (17, 1), (18, -1), (19, -1)]], []), ([[(14, 1)]], []), ([[(17, -1)]], []), ([[(5, 1)]], [])]) (SCChunkTree.leaf [([[(2, -1), (6, 1), (11, -1), (12, -1), (17, -1), (18, 1)]], []), ([[(18, 1)]], []), ([[(14, 1), (16, 1), (17, 1)]], []), ([[(5, -1), (6, -1), (7, 1)]], []), ([[(14, -1), (16, -1), (17, -1)]], []), ([[(5, -1), (14, 1), (20, 1)]], []), ([[(2, 1), (6, -1), (11, 1), (12, 1), (17, 1), (18, -1)]], []), ([[(5, 1), (14, -1), (20, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(5, 1), (6, 1), (7, -1)]], []), ([[(18, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(2, -1), (7, 1), (8, -1), (9, 1), (12, -1), (15, 1), (16, 1), (20, -1), (22, 1), (40, -1)], [(42, -1)]], [[(3, 1), (7, -1), (15, 1), (19, -1), (21, -1), (27, 1), (31, -1), (39, 1), (51, 1), (55, -1), (63, 1)]]), ([[(2, 1), (7, -1), (8, 1), (9, -1), (12, 1), (15, -1), (16, -1), (20, 1), (22, -1), (40, 1)], [(42, 1)]], [[(3, -1), (7, 1), (15, -1), (19, 1), (21, 1), (27, -1), (31, 1), (39, -1), (51, -1), (55, 1), (63, -1)]])]) (SCChunkTree.leaf [([[(4, -1)]], []), ([[(25, 1)]], []), ([[(24, 1)]], []), ([[(19, -1), (34, 1)]], []), ([[(26, -1)]], []), ([[(26, 1)]], []), ([[(19, 1), (34, -1)]], []), ([[(24, -1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(25, -1)]], []), ([[(4, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(3, -1), (4, -1), (8, 1), (9, 1), (11, -1), (12, -1), (13, -1), (15, 1), (16, 1), (24, 1)], [(26, 1), (28, 1), (29, -1), (30, 1), (31, -1), (32, -1), (33, -1), (34, 1), (35, 1), (36, 1)], [(38, 1), (39, -1), (43, -1), (44, -1)]], [[(2, 1), (5, -1), (7, 1), (9, -1), (12, -1), (13, -1), (14, 1), (25, 1), (45, 1), (50, -1), (52, 1), (53, -1), (55, 1), (57, -1), (61, 1), (62, -1)], [(2, 1), (6, -1), (8, -1), (12, -1), (14, 1), (16, -1), (20, 1), (26, 1), (28, -1), (30, 1), (36, 1), (38, 1), (40, -1), (44, -1), (46, 1), (56, -1), (58, 1), (60, -1)]]), ([[(3, 1), (4, 1), (8, -1), (9, -1), (11, 1), (12, 1), (13, 1), (15, -1), (16, -1), (24, -1)], [(26, -1), (28, -1), (29, 1), (30, -1), (31, 1), (32, 1), (33, 1), (34, -1), (35, -1), (36, -1)], [(38, -1), (39, 1), (43, 1), (44, 1)]], [[(2, -1), (5, 1), (7, -1), (9, 1), (12, 1), (13, 1), (14, -1), (25, -1), (45, -1), (50, 1), (52, -1), (53, 1), (55, -1), (57, 1), (61, -1), (62, 1)], [(2, -1), (6, 1), (8, 1), (12, 1), (14, -1), (16, 1), (20, -1), (26, -1), (28, 1), (30, -1), (36, -1), (38, -1), (40, 1), (44, 1), (46, -1), (56, 1), (58, -1), (60, 1)]])]) (SCChunkTree.leaf [([[(1, -1)]], []), ([[(8, -1)]], []), ([[(15, -1)]], []), ([[(11, -1)]], []), ([[(7, 1), (8, -1), (20, -1), (21, 1)]], []), ([[(23, 1)]], []), ([[(9, 1)]], []), ([[(1, 1), (2, 1), (7, -1), (8, 1), (12, 1), (16, -1), (20, 1), (22, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(3, 1)]], []), ([[(2, 1)]], []), ([[(2, -1)]], []), ([[(3, -1)]], []), ([[(1, -1), (2, -1), (7, 1), (8, -1), (12, -1), (16, 1), (20, -1), (22, 1)]], []), ([[(9, -1)]], []), ([[(23, -1)]], []), ([[(7, -1), (8, 1), (20, 1), (21, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(11, 1)]], []), ([[(15, 1)]], []), ([[(8, 1)]], []), ([[(1, 1)]], []), ([[(19, -1)]], []), ([[(21, -1)]], []), ([[(1, 1), (2, 1), (3, 1), (7, -1), (9, -1), (11, 1), (12, 1), (15, -1), (16, -1), (19, -1)]], []), ([[(12, 1)]], [])]) (SCChunkTree.leaf [([[(21, 1)]], []), ([[(1, -1), (2, -1), (7, 1), (8, -1), (12, -1), (22, 1), (23, 1)]], []), ([[(1, 1), (2, 1), (7, -1), (8, 1), (12, 1), (22, -1), (23, -1)]], []), ([[(12, -1)]], []), ([[(1, -1), (2, -1), (3, -1), (7, 1), (9, 1), (11, -1), (12, -1), (15, 1), (16, 1), (19, 1)]], []), ([[(19, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(3, -1), (8, 1), (9, 1), (11, -1), (12, -1), (15, 1), (16, 1), (21, -1), (22, 1), (23, 1)], [(40, -2)]], [[(1, -1), (7, 2), (9, -1), (13, -1), (25, 1), (33, -1), (37, 1), (45, 1), (49, -1), (55, 2), (57, -1), (61, 1)]]), ([[(3, 1), (8, -1), (9, -1), (11, 1), (12, 1), (15, -1), (16, -1), (21, 1), (22, -1), (23, -1)], [(40, 2)]], [[(1, 1), (7, -2), (9, 1), (13, 1), (25, -1), (33, 1), (37, -1), (45, -1), (49, 1), (55, -2), (57, 1), (61, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1)]], []), ([[(10, -1)]], []), ([[(36, -1)]], []), ([[(13, 1)]], []), ([[(21, -1), (27, 1)]], []), ([[(23, -1), (31, 1)]], []), ([[(37, -1)]], []), ([[(22, 1), (32, -1)]], [])]) (SCChunkTree.leaf [([[(35, -1)]], []), ([[(29, -1)]], []), ([[(29, 1)]], []), ([[(35, 1)]], []), ([[(22, -1), (32, 1)]], []), ([[(37, 1)]], []), ([[(23, 1), (31, -1)]], []), ([[(21, 1), (27, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(13, -1)]], []), ([[(36, 1)]], []), ([[(10, 1)]], []), ([[(0, 1)]], []), ([[(0, -1), (4, 1), (34, -1), (37, -1), (38, -1)]], []), ([[(10, -1), (24, -1), (26, -1), (27, -1), (28, -1)]], []), ([[(39, -1)]], []), ([[(12, 1), (13, 1), (25, -1), (26, -1), (29, 1), (30, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(28, -1)]], []), ([[(33, -1)]], []), ([[(38, 1)]], []), ([[(33, 1)]], [])]) (SCChunkTree.leaf [([[(1, 1), (2, 1), (3, 1), (7, -1), (9, -1), (11, 1), (12, 1), (15, -1), (16, -1), (24, -1)], [(34, -1), (35, -1), (36, -1), (39, 1)]], [[(1, -1), (5, 1), (13, 1), (14, -1), (45, -1), (50, 1), (57, 1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(12, -1), (13, -1), (25, 1), (26, 1), (29, -1), (30, 1)]], []), ([[(30, 1)]], []), ([[(39, 1)]], []), ([[(1, -1), (2, -1), (4, 1), (7, 1), (8, -1), (12, -1), (25, 1), (31, 1), (32, 1), (33, 1)]], []), ([[(0, 1), (4, -1), (34, 1), (37, 1), (38, 1)]], []), ([[(1, 1), (2, 1), (4, -1), (7, -1), (8, 1), (12, 1), (25, -1), (31, -1), (32, -1), (33, -1)]], []), ([[(30, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1), (2, -1), (3, -1), (7, 1), (9, 1), (11, -1), (12, -1), (15, 1), (16, 1), (24, 1)], [(34, 1), (35, 1), (36, 1), (39, -1)]], [[(1, 1), (5, -1), (13, -1), (14, 1), (45, 1), (50, -1), (57, -1)]])]) (SCChunkTree.leaf [([[(38, -1)]], []), ([[(28, 1)]], []), ([[(10, 1), (24, 1), (26, 1), (27, 1), (28, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1), (3, -1), (8, 1), (9, 1), (11, -1), (12, -1), (15, 1), (16, 1), (22, 1), (27, -1)], [(29, -1), (32, -1), (35, 1), (40, -1), (41, 1), (43, -1)]], [[(0, 1), (1, -2), (7, 2), (9, -1), (13, -1), (16, -1), (25, 1), (27, 1), (45, 1), (48, 1), (49, -1), (55, 1), (57, -1), (61, 1), (64, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(10, -1), (13, -1), (22, -1), (31, -1), (36, 1), (37, -1), (40, 1), (41, -1), (43, -1)]], []), ([[(10, 1), (13, 1), (22, 1), (31, 1), (36, -1), (37, 1), (40, -1), (41, 1), (43, 1)]], [])]) (SCChunkTree.leaf [([[(0, 1), (3, 1), (8, -1), (9, -1), (11, 1), (12, 1), (15, -1), (16, -1), (22, -1), (27, 1)], [(29, 1), (32, 1), (35, -1), (40, 1), (41, -1), (43, 1)]], [[(0, -1), (1, 2), (7, -2), (9, 1), (13, 1), (16, 1), (25, -1), (27, -1), (45, -1), (48, -1), (49, 1), (55, -1), (57, 1), (61, -1), (64, 1)]])]))))))
def su_tree_q44_d132 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(91, 1)]], []), ([[(59, 1)]], []), ([[(50, -1)]], []), ([[(51, -1)]], []), ([[(37, 1)]], []), ([[(15, 1)]], [])]) (SCChunkTree.leaf [([[(15, -1), (20, -1), (22, -1), (23, 1), (25, 1), (50, -1), (52, -1), (54, 1), (56, 1), (66, -1)], [(67, -1)]], [[(11, -1), (17, 1), (23, 1), (25, -1), (61, 1)]]), ([[(20, -1), (22, -1), (23, 1), (24, -1), (25, 1), (50, -1), (52, -1), (54, 1), (56, 1), (66, -1)], [(67, -1)]], [[(5, -1), (17, 1), (19, 1), (25, -1), (61, 1), (63, 1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(58, 1)]], []), ([[(53, -1)]], []), ([[(90, 1)]], []), ([[(56, 1)]], []), ([[(67, -1)]], []), ([[(88, -1)]], [])]) (SCChunkTree.leaf [([[(15, 1), (20, 1), (22, 1), (23, -2), (24, 1), (25, -1), (50, 1), (52, 1), (54, -1), (55, -1)], [(56, -1), (58, 1), (68, -1), (69, 1), (82, 1), (83, -1), (84, 1), (85, 1), (86, -1), (87, -1)], [(88, -1), (89, -1), (90, 1), (91, 1), (99, 1), (101, 1), (103, 1), (105, -1), (106, 1), (107, 1)], [(108, 1), (109, -1), (110, 1), (111, -1)]], [[(5, -1), (19, -1), (33, 1), (35, 1), (37, 1), (39, 1), (49, -1), (51, 1), (55, -1), (59, 1), (61, -1)], [(1, -1), (9, -1), (13, 1), (16, 1), (18, 1), (22, -1), (24, -1), (25, 1), (28, 1), (29, -1), (30, -1), (34, 1), (35, 1), (36, -1), (40, 1), (42, 1), (46, -1), (48, -1), (59, 1)], [(4, -1), (16, 1), (20, 1), (22, -1), (26, -1), (28, 1), (29, -1), (35, 1), (38, 1), (44, 1), (48, -1), (50, -1), (58, -1), (59, 1), (60, 1), (62, -1), (64, 1)]])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(57, 1)]], [])]) (SCChunkTree.leaf [([[(20, -1), (22, -1), (23, 1), (24, -1), (25, 1), (50, -1), (55, 1), (56, 1), (58, -1), (66, 1)], [(68, 1), (69, -1), (82, -1), (83, 1), (84, -1), (85, -1), (86, 1), (87, 1), (88, 1), (89, 1)], [(90, -1), (91, -1), (99, -1), (101, -1), (103, -1), (105, 1), (106, -1), (107, -1), (108, -1), (109, 1)], [(110, -1), (111, 1)]], [[(5, 1), (9, 1), (15, 1), (17, -1), (25, -1), (27, -1), (33, -1), (37, -1), (49, 1), (61, 1)], [(1, 1), (6, -1), (9, 1), (12, -1), (15, 1), (16, -1), (17, -1), (18, -1), (22, 1), (24, 1), (27, -1), (28, -1), (29, 1), (30, 1), (34, -1), (36, 1), (40, -1), (42, -1), (46, 1), (48, 1), (52, 1), (58, 1)], [(4, 1), (14, -1), (15, 1), (16, -1), (17, -1), (26, 1), (27, -1), (29, 1), (38, -1), (48, 1), (50, 1), (60, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(15, -1), (20, -1), (23, 1), (52, -1), (54, 1), (66, -1)]], []), ([[(25, -1)]], []), ([[(69, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(20, -1), (22, -1), (23, 1), (24, -1), (25, 1), (50, -1), (52, -1), (54, 1), (55, 1), (56, 1)], [(58, -1), (68, 1), (69, -1), (82, -1), (83, 1), (84, -1), (85, -1), (86, 1), (87, 1), (88, 1)], [(89, 1), (90, -1), (91, -1), (99, -1), (101, -1), (103, -1), (105, 1), (106, -1), (107, -1), (108, -1)], [(109, 1), (110, -1), (111, 1)]], [[(19, 1), (25, -1), (31, 1), (33, -1), (37, -1), (49, 1), (61, 1)], [(1, 1), (5, -1), (9, 1), (12, -1), (13, -1), (16, -1), (18, -1), (22, 1), (24, 1), (28, -1), (29, 1), (30, 1), (31, 1), (34, -1), (36, 1), (40, -1), (42, -1), (46, 1), (48, 1), (52, 1), (55, -1)], [(4, 1), (5, -1), (14, -1), (16, -1), (20, -1), (22, 1), (26, 1), (29, 1), (31, 1), (38, -1), (48, 1), (50, 1), (55, -1), (60, -1), (62, 1), (64, -1)]]), ([[(66, 1), (67, 1), (68, 1), (69, -1), (82, -1), (83, 1), (84, -1), (85, -1), (86, 1), (87, 1)], [(88, 1), (89, 1), (90, -1), (91, -1), (99, -1), (101, -1), (103, -1), (105, 1), (106, -1), (107, -1)], [(108, -1), (109, 1), (110, -1), (111, 1)]], [[(1, 1), (13, -1), (16, -1), (18, -1), (22, 1), (24, 1), (25, -1), (28, -1), (29, 1), (30, 1), (33, 1), (34, -1), (36, 1), (40, -1), (42, -1), (46, 1), (48, 1), (53, -1)], [(4, 1), (9, -1), (16, -1), (20, -1), (22, 1), (26, 1), (28, -1), (29, 1), (33, 1), (38, -1), (44, -1), (48, 1), (50, 1), (53, -1), (58, 1), (60, -1), (62, 1), (64, -1)]])]) (SCChunkTree.leaf [([[(20, 1), (22, 1), (23, -1), (24, 1), (25, -1), (52, 1), (56, -1), (58, 1), (59, 1)]], []), ([[(54, -1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(37, -1), (68, -1), (69, 1), (83, -1), (85, 1), (89, -1), (91, 1), (103, 1), (105, -1), (108, 1)], [(109, -1)]], [[(14, 1), (20, 1), (22, -1), (29, -1), (50, -1), (62, -1), (64, 1)]])]) (SCChunkTree.leaf [([[(37, -1), (66, 1), (84, -1), (86, 1), (99, -1), (106, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(37, 1), (66, -1), (67, -1), (82, 1), (84, 1), (86, -1), (88, -1), (99, 1), (101, 1), (106, 1)], [(107, 1)]], [[(8, -1), (34, 1), (38, 1), (52, -1), (53, 1)]]), ([[(66, 1), (67, 1), (68, 1), (69, -1), (82, -1), (83, 1), (84, -1), (85, -1), (86, 1), (88, 1)], [(89, 1), (90, -1), (91, -1), (99, -1), (101, -1), (103, -1), (105, 1), (106, -1), (107, -1), (108, -1)], [(109, 1), (110, -1), (111, 1)]], [[(1, 1), (12, -1), (13, -1), (18, -1), (22, 1), (24, 1), (28, -1), (29, 1), (30, 1), (34, -1), (36, 1), (40, -1), (42, -1), (46, 1), (52, 1), (53, -1)], [(4, 1), (9, -1), (14, -1), (20, -1), (22, 1), (26, 1), (29, 1), (38, -1), (50, 1), (53, -1), (60, -1), (62, 1), (64, -1)]])]) (SCChunkTree.leaf [([[(110, 1)]], []), ([[(82, 1)]], []), ([[(107, -1)]], []), ([[(54, -1), (86, -1)]], []), ([[(20, 1), (22, 1), (23, -1), (24, 1), (25, -1), (52, 1), (56, -1), (58, 1), (59, 1), (84, 1)]], []), ([[(99, 1)]], []), ([[(37, 1), (85, -1), (91, -1), (105, 1), (109, 1)]], []), ([[(83, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(89, 1)]], []), ([[(85, 1)]], []), ([[(109, -1)]], []), ([[(103, 1)]], [])]) (SCChunkTree.leaf [([[(3, 1), (5, 1), (20, -1), (22, -1), (23, 1), (24, -1), (25, 1), (39, -1), (50, -1), (51, 1)], [(53, -1), (55, 1), (57, 1), (82, -1), (83, 1), (84, -1), (87, 1), (91, -1), (101, -1), (106, -1)], [(108, -1), (109, 1), (110, -1), (115, 1)]], [[(2, 1), (7, 1), (8, -1), (10, -2), (14, 1), (19, 1), (20, -1), (21, 1), (26, 1), (27, -1), (31, -1), (38, 1), (39, -1), (44, -1), (50, 1), (51, -1), (55, 1), (56, -1), (57, -1), (61, 1), (62, 1), (63, 1)], [(0, 1), (1, -1), (7, 1), (10, -2), (12, 1), (13, -1), (14, 1), (16, -1), (20, -1), (21, 1), (24, 1), (26, 1), (28, -1), (34, -1), (36, 1), (44, -1), (45, 1), (46, -1), (48, 1), (49, -1), (50, 1), (55, 1), (62, 1), (64, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(3, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(3, -1), (5, -1), (20, 1), (22, 1), (23, -1), (24, 1), (25, -1), (27, 1), (39, 1), (50, 1)], [(51, -1), (52, 1), (55, -1), (59, 1), (82, 1), (83, -1), (84, 1), (87, -1), (91, 1), (101, 1)], [(106, 1), (108, 1), (109, -1), (110, 1), (115, -1)]], [[(2, -1), (3, -1), (7, 1), (8, 1), (10, 2), (14, -1), (15, -2), (20, 1), (21, -1), (26, -1), (31, 2), (38, -1), (43, 2), (44, 1), (50, -1), (56, 1), (61, -1), (62, -1), (63, -2)], [(0, -1), (2, -1), (8, 1), (10, 2), (12, -1), (14, -1), (16, 1), (20, 1), (21, -1), (24, -1), (26, -1), (28, 1), (34, 1), (36, -1), (40, 1), (43, 2), (44, 1), (48, -1), (50, -1), (62, -1), (64, 1)]]), ([[(5, 1), (20, -2), (22, -2), (23, 2), (24, -2), (25, 2), (39, -1), (50, -1), (51, 1), (52, -1)], [(53, -1), (54, 1), (55, 1), (56, 1), (57, 1), (58, -1), (59, -1), (82, -1), (83, 1), (84, -1)], [(85, -1), (86, 1), (87, 1), (88, 1), (89, 1), (90, -1), (91, -1), (101, -1), (106, -1), (108, -1)], [(109, 1), (110, -1), (114, 1), (115, 1)]], [[(2, 1), (3, 1), (8, -1), (10, -1), (14, 1), (19, 2), (20, -1), (26, 1), (27, -2), (31, -1), (38, 1), (39, -2), (44, -1), (49, 1), (50, 1), (51, -2), (54, -1), (55, 2), (56, -1), (57, -1), (61, 1), (62, 1), (63, 2)], [(1, 1), (2, 1), (8, -1), (9, 1), (10, -1), (13, -1), (14, 1), (20, -1), (24, 1), (25, -1), (26, 1), (28, -1), (30, 1), (33, -1), (34, -1), (36, 1), (37, -1), (38, 1), (40, -1), (44, -1), (45, 1), (50, 1), (54, -1), (56, -1), (62, 1)], [(0, 1), (4, 1), (6, -1), (10, -1), (16, -1), (18, -1), (20, -1), (22, 1), (24, 1), (26, 1), (34, -1), (36, 1), (42, -1), (48, 1), (50, 1), (52, 1), (54, -1), (60, -1), (62, 1), (64, -1)]])]) (SCChunkTree.leaf [([[(5, -1), (39, 2), (99, -1), (101, 1), (103, -1), (105, 1), (106, 1), (107, -1), (108, 1), (109, -1)], [(110, 1), (111, 1), (114, -1), (115, -1)]], [[(0, -1), (6, 1), (10, 1), (12, -1), (14, -1), (18, 1), (22, 1), (24, -1), (26, -1), (28, -1), (30, 1), (32, 2), (34, 1), (36, -1), (38, -1), (40, -1), (42, 1), (46, 1), (50, -1), (52, -1), (54, 1), (58, 1), (64, -1)]])]))))))
def tree_q44_d132 : SpFarkasTree := (SpFarkasTree.branch 44 (-1) (SpFarkasTree.branch 43 (-1) (SpFarkasTree.branch 39 (-1) (SpFarkasTree.branch 34 0 (SpFarkasTree.branch 38 0 (SpFarkasTree.branch 37 (-1) (SpFarkasTree.leaf 2 [(0, -2), (4, -2), (6, 2), (8, 2), (11, 1), (12, -2), (13, 2), (14, -2), (16, -2), (23, 1), (24, -2), (26, -2), (30, 2), (32, 2), (34, 2), (35, 1), (38, -2), (39, -2), (40, -2), (41, 2), (42, 2), (44, -2), (45, 2), (47, -1), (48, -2), (50, -2), (51, 2), (52, -2), (56, 2), (59, -1), (60, -2), (64, -2)] [(37, 4), (38, 2), (43, 12), (44, 4)] []) (SpFarkasTree.leaf 2 [(0, -2), (4, -2), (6, -2), (8, 2), (11, -1), (12, -2), (13, -2), (14, -2), (16, -2), (22, 2), (23, -1), (24, -2), (26, -2), (30, 2), (32, 2), (34, 2), (35, -1), (38, -2), (39, 2), (40, -2), (41, -2), (42, -2), (44, -2), (45, -2), (47, 1), (48, -2), (50, -2), (51, -2), (52, -2), (56, 2), (59, 1), (60, -2), (64, -2)] [(34, 4), (38, 4), (39, 4), (43, 14), (44, 4)] [(37, 6)])) (SpFarkasTree.leaf 2 [(2, -2), (4, -2), (6, -2), (8, 2), (11, -1), (12, -2), (13, -2), (14, -2), (16, -2), (18, 2), (20, 2), (23, -1), (24, -2), (26, -2), (30, 2), (32, 2), (34, 2), (35, -1), (38, -2), (39, 2), (40, -2), (41, -2), (42, 2), (44, -2), (45, -2), (46, 2), (47, 1), (48, -2), (50, -2), (51, -2), (52, -2), (56, 2), (59, 1), (60, -2), (62, -2)] [(34, 6), (39, 6), (43, 12), (44, 4)] [(38, 4)])) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (2, -2), (3, 2), (4, -2), (7, 2), (8, 2), (11, 1), (12, -2), (14, -2), (16, -2), (18, 2), (20, -2), (23, 1), (24, -2), (26, -2), (28, 2), (30, 2), (32, 2), (34, 2), (35, 1), (38, -2), (40, -2), (41, 2), (44, 2), (46, 2), (47, -1), (48, -2), (50, -2), (52, -2), (56, 2), (57, 2), (59, -1), (60, -2), (62, -2)] [(43, 10), (44, 4)] [(34, 6)])) (SpFarkasTree.branch 36 0 (SpFarkasTree.leaf 2 [(0, -2), (2, -2), (4, -1), (8, 2), (9, 1), (12, -2), (13, 2), (14, 1), (18, 2), (24, -2), (26, -2), (27, 1), (28, -2), (29, 1), (30, 2), (32, 2), (34, 2), (35, 1), (36, -2), (38, -2), (39, -1), (40, -2), (41, 1), (42, -1), (44, -1), (45, 1), (46, 2), (47, -1), (51, 1), (52, -2), (55, 1), (56, 2), (58, 2), (60, -2), (62, -2), (64, -2)] [(36, 4), (43, 16), (44, 4)] [(39, 2)]) (SpFarkasTree.leaf 2 [(2, -2), (4, -2), (6, 2), (8, 2), (11, -1), (12, -2), (13, -2), (18, 2), (20, -2), (23, -1), (24, -2), (26, -2), (28, -2), (30, 2), (32, 2), (34, 2), (35, -1), (36, -2), (38, -2), (39, 2), (40, -2), (41, -2), (42, 2), (45, -2), (46, 2), (47, 1), (51, -2), (52, -2), (56, 2), (59, 1), (60, -2), (62, -2)] [(43, 12), (44, 4)] [(36, 4), (39, 6)]))) (SpFarkasTree.leaf 1 [(0, 1), (2, 1), (4, 1), (6, -1), (8, -1), (10, -1), (12, 1), (14, 1), (16, 1), (18, -1), (20, -1), (22, -1), (24, 1), (26, 1), (28, 1), (30, -1), (32, 1), (34, -1), (36, 1), (38, 1), (40, 1), (42, -1), (44, -1), (46, -1), (48, 1), (50, 1), (52, 1), (54, -1), (56, -1), (58, -1), (60, 1), (62, 1), (64, 1)] [(44, 4)] [(43, 12)])) (SpFarkasTree.branch 43 (-1) (SpFarkasTree.leaf 1 [(0, -1), (2, -1), (4, -1), (6, 1), (8, 1), (10, 1), (12, -1), (14, -1), (16, -1), (18, 1), (20, 1), (22, 1), (24, -1), (26, -1), (28, -1), (30, 1), (32, -1), (34, 1), (36, -1), (38, -1), (40, -1), (42, 1), (44, 1), (46, 1), (48, -1), (50, -1), (52, -1), (54, 1), (56, 1), (58, 1), (60, -1), (62, -1), (64, -1)] [(43, 12)] [(44, 4)]) (SpFarkasTree.branch 36 0 (SpFarkasTree.branch 39 (-1) (SpFarkasTree.leaf 2 [(2, 2), (4, 2), (6, -2), (8, -2), (11, 1), (12, 2), (13, 2), (18, -2), (20, 2), (23, 1), (24, 2), (26, 2), (28, 2), (30, -2), (32, -2), (34, -2), (35, 1), (36, 2), (38, 2), (39, -2), (40, 2), (41, 2), (42, -2), (45, 2), (46, -2), (47, -1), (51, 2), (52, 2), (56, -2), (59, -1), (60, 2), (62, 2)] [(36, 4), (39, 6)] [(43, 12), (44, 4)]) (SpFarkasTree.branch 37 0 (SpFarkasTree.branch 34 (-1) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (2, 2), (3, -2), (4, 2), (7, -2), (8, -2), (11, -1), (12, 2), (14, 2), (16, 2), (18, -2), (22, -2), (23, -1), (24, 2), (26, 2), (28, -2), (30, -2), (32, -2), (34, -2), (35, -1), (38, 2), (40, 2), (41, -2), (42, 2), (44, -2), (46, -2), (47, 1), (48, 2), (50, 2), (52, 2), (56, -2), (57, -2), (59, 1), (60, 2), (62, 2)] [(34, 4), (37, 4)] [(39, 2), (43, 12), (44, 4)]) (SpFarkasTree.leaf 2 [(0, 2), (2, 2), (4, 2), (8, -2), (11, 1), (12, 2), (13, 2), (14, 2), (16, 2), (18, -2), (20, -2), (22, -2), (23, 1), (24, 2), (26, 2), (30, -2), (32, -2), (34, -2), (35, 1), (38, 2), (39, -2), (40, 2), (41, 2), (42, 2), (44, 2), (45, 2), (46, -2), (47, -1), (48, 2), (50, 2), (51, 2), (52, 2), (56, -2), (59, -1), (60, 2), (62, 2), (64, 2)] [(36, 2), (37, 6)] [(34, 6), (39, 4), (43, 16), (44, 4)])) (SpFarkasTree.leaf 2 [(0, 2), (4, 2), (5, -2), (8, -2), (11, -1), (12, 2), (14, 2), (16, 2), (18, -2), (19, -2), (23, -1), (24, 2), (26, 2), (30, -2), (32, -2), (34, -2), (35, 1), (37, -2), (38, 2), (40, 2), (42, -2), (45, -2), (47, -1), (48, 2), (50, 2), (52, 2), (55, 2), (56, -2), (59, -1), (60, 2), (62, 2), (64, 2)] [] [(37, 4), (39, 2), (43, 12), (44, 4)]))) (SpFarkasTree.leaf 2 [(2, 2), (4, 1), (6, 1), (8, -2), (9, -1), (12, 2), (13, -2), (14, 1), (16, 2), (18, -2), (20, 1), (22, -1), (24, 2), (26, 2), (27, -1), (28, 2), (29, -1), (30, -2), (32, -2), (34, -2), (35, -1), (36, 2), (38, 2), (39, 1), (40, 2), (41, -1), (44, 2), (45, -1), (46, -2), (47, 1), (48, 2), (50, 2), (51, -1), (52, 2), (55, -1), (56, -2), (58, -2), (60, 2), (62, 2)] [] [(36, 5), (43, 17), (44, 4)]))))
theorem target_q44_d132_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q44_d132.length →
      l1Norm (vecSub (toDenseK 65 xi_q44_d132) (matVecLeftK 65 coeffs (G_q44_d132.map (toDenseK 65)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d132.length ∧
      l1Norm (vecSub (toDenseK 65 xi_q44_d132) (matVecLeftK 65 coeffs (G_q44_d132.map (toDenseK 65)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d132.length ∧
      vecSub (scaleVec 2 (toDenseK 65 xi_q44_d132)) (matVecLeftK 65 coeffs (G_q44_d132.map (toDenseK 65))) = zeroVec 65) ∧
    (∀ (z : List Int), z.length = H_q44_d132.length →
      ∃ (coeffs : List Int), coeffs.length = G_q44_d132.length ∧
        matVecLeftK 65 z (H_q44_d132.map (toDenseK 65)) =
        matVecLeftK 65 coeffs (G_q44_d132.map (toDenseK 65))) := by
  have hwH : HT_q44_d132.wellSized = true := by decide
  have hwG : GT_q44_d132.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q44_d132 sc_tree_q44_d132 GT_q44_d132 = true := by decide
    have hsc := checkSCTree_sound HT_q44_d132 hwH sc_tree_q44_d132 GT_q44_d132 hsc_ok
    have hft : checkSpTree 65 H_q44_d132 xi_q44_d132 6 tree_q44_d132 = true := by decide
    exact sp_gens_farkas_lower_bound 65 H_q44_d132 _ G_q44_d132 xi_q44_d132 6 tree_q44_d132 hsc hft
  · have hw := sp_witness_upper_bound_splitT 65 GT_q44_d132 hwG [[(24, 1), (25, -1), (37, -1), (39, -1), (51, -1), (52, -1), (54, 1), (55, -1), (57, -1), (58, 1)], [(66, -2), (67, -1), (68, -1), (69, 2), (82, 1), (83, -2), (84, 1), (85, 2), (86, -1), (87, -1)], [(88, -1), (89, -2), (90, 1), (91, 2), (99, 2), (101, 1), (103, 2), (105, -2), (106, 1), (107, 1)], [(108, 1), (109, -2), (110, 1), (111, -1)]] [[(2, 2), (5, -1), (8, -1), (9, -1), (13, 1), (14, 1), (20, -1), (26, 1), (32, -2), (33, 1), (35, -1), (37, -1), (38, 1), (44, -1), (49, 1), (50, 1), (56, -1), (57, 1), (59, 1)], [(1, -2), (2, 2), (5, -1), (8, -1), (9, -1), (13, 2), (14, 1), (16, 1), (17, 1), (18, 1), (20, -1), (22, -2), (24, -1), (25, 1), (26, 1), (28, 2), (29, -1), (30, -1), (32, -2), (34, 1), (35, -1), (36, -2), (38, 1), (40, 1), (41, 1), (42, 2), (44, -1), (46, -1), (48, -1), (50, 1), (53, 1), (56, -1), (59, 1)], [(2, 1), (4, -1), (5, -1), (8, -1), (14, 1), (16, 1), (17, 1), (18, -1), (20, 1), (22, -2), (24, 1), (28, 2), (29, -1), (32, -2), (35, -1), (38, 2), (41, 1), (44, 1), (48, -1), (50, -1), (53, 1), (58, -2), (59, 1), (60, 1), (62, -2), (64, 2)]] rem_q44_d132 xi_q44_d132 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q44_d132 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 65 GT_q44_d132 hwG [[(15, 1), (20, -1), (22, -1), (37, -1), (39, -1), (52, -1), (53, -1), (54, 1), (55, -1), (58, 1)], [(59, -1), (66, -4), (67, -2), (68, -2), (69, 4), (82, 2), (83, -2), (84, 3), (85, 3), (86, -3)], [(87, -1), (88, -2), (89, -2), (90, 1), (91, 3), (99, 3), (101, 2), (103, 2), (105, -3), (106, 3)], [(107, 2), (108, 2), (109, -3), (110, 1), (111, -1)]] [[(2, 2), (3, 1), (5, -2), (8, -1), (9, -1), (14, 1), (20, -1), (26, 1), (32, -2), (33, 1), (37, -1), (38, 1), (44, -1), (45, 1), (49, 1), (50, 1), (56, -1), (59, 2), (63, 1)], [(1, -3), (2, 2), (5, -2), (8, -1), (9, -1), (13, 2), (14, 1), (17, 2), (18, 3), (20, -1), (22, -3), (24, -3), (25, 2), (26, 1), (28, 2), (29, -2), (30, -2), (32, -2), (33, 1), (34, 2), (36, -2), (38, 1), (40, 3), (41, 2), (42, 3), (44, -1), (46, -3), (50, 1), (53, 2), (56, -1), (59, 2)], [(2, 2), (4, -1), (5, -2), (8, -4), (14, 1), (16, 1), (17, 2), (20, 1), (22, -3), (26, 1), (28, 2), (29, -2), (32, -2), (34, 2), (38, 3), (41, 2), (44, 2), (48, -1), (50, -1), (52, -2), (53, 2), (58, -2), (59, 2), (60, 1), (62, -3), (64, 3)]] xi_q44_d132 (by decide)
  · have hsu_ok : checkSCTree GT_q44_d132 su_tree_q44_d132 HT_q44_d132 = true := by decide
    have hsu := checkSCTree_sound GT_q44_d132 hwG su_tree_q44_d132 HT_q44_d132 hsu_ok
    exact checkSparseGens_basis_sound 65 G_q44_d132 _ H_q44_d132 hsu

/-! Target q=44, d=176 (K=87, opt_ell=7) -/
def xi_q44_d176 : List (Nat × Int) := [(3, 1), (7, -1), (11, -1), (19, 1), (23, 1), (27, -1), (39, -1), (43, -1), (51, 1), (55, 1), (71, 1), (79, 1)]
def rem_q44_d176 : List (Nat × Int) := [(11, -1), (19, 1), (35, 1), (43, -1), (59, -1), (63, 1), (83, 1)]
def HT_q44_d176 : SpVecTree := (SpVecTree.node 32 47 (SpVecTree.node 16 32 (SpVecTree.node 8 16 (SpVecTree.leaf [[(0, -1), (1, 1), (86, 1)], [(1, -1), (3, 1), (85, 1)], [(3, -1), (7, 1), (83, 1)], [(7, -1), (15, 1), (79, 1)], [(2, -1), (5, 1), (84, 1)], [(5, -1), (11, 1), (81, 1)], [(11, -1), (23, 1), (75, 1)], [(23, 1), (47, -1), (63, -1)]]) (SpVecTree.leaf [[(39, 1), (47, -1), (79, -1)], [(31, 1), (55, -1), (63, -1)], [(15, 1), (31, -1), (71, -1)], [(27, 1), (55, -1), (59, -1)], [(35, 1), (51, -1), (71, -1)], [(13, -1), (27, 1), (73, 1)], [(29, 1), (57, -1), (59, -1)], [(6, -1), (13, 1), (80, 1)]])) (SpVecTree.node 8 16 (SpVecTree.leaf [[(28, 1), (57, -1), (58, -1)], [(14, 1), (29, -1), (72, -1)], [(25, 1), (51, -1), (61, -1)], [(17, 1), (35, -1), (69, -1)], [(19, 1), (39, -1), (67, -1)], [(12, 1), (25, -1), (74, -1)], [(30, 1), (56, -1), (61, -1)], [(9, -1), (19, 1), (77, 1)]]) (SpVecTree.leaf [[(33, 1), (53, -1), (67, -1)], [(4, -1), (9, 1), (82, 1)], [(26, 1), (53, -1), (60, -1)], [(16, 1), (33, -1), (70, -1)], [(8, -1), (17, 1), (78, 1)], [(34, 1), (52, -1), (69, -1)], [(36, 1), (50, -1), (73, -1)], [(37, 1), (49, -1), (75, -1)]]))) (SpVecTree.node 10 15 (SpVecTree.node 8 10 (SpVecTree.leaf [[(24, 1), (49, -1), (62, -1)], [(18, 1), (37, -1), (68, -1)], [(38, 1), (48, -1), (77, -1)], [(41, -1), (45, 1), (83, 1)], [(42, -1), (44, 1), (85, 1)], [(20, -1), (41, 1), (66, 1)], [(22, 1), (45, -1), (64, -1)], [(40, -1), (46, 1), (81, 1)]]) (SpVecTree.leaf [[(10, -1), (21, 1), (76, 1)], [(21, -1), (43, 1), (65, 1)]])) (SpVecTree.node 2 5 (SpVecTree.leaf [[(32, 1), (54, -1), (65, -1)], [(5, -1), (9, 1), (25, 1), (37, -1), (41, 1), (43, -1), (53, -1), (57, 1), (69, -1), (73, 1), (85, -1)]]) (SpVecTree.leaf [[(1, 1), (13, -1), (17, 1), (29, -1), (33, 1), (43, -1), (45, -1), (49, 1), (61, -1), (77, -1), (81, 1)], [(0, -1), (10, 1), (14, 1), (16, -1), (30, 1), (32, -1), (46, 1), (48, -1), (62, 1), (64, -1), (78, 1), (80, -1)], [(4, -1), (10, 1), (20, -1), (26, 1), (36, -1), (42, 1), (52, -1), (54, 1), (58, 1), (68, -1), (74, 1), (84, -1)]]))))
def H_q44_d176 : List (List (Nat × Int)) := HT_q44_d176.toList
def GT_q44_d176 : SpVecTree := (SpVecTree.node 60 100 (SpVecTree.node 26 60 (SpVecTree.node 16 26 (SpVecTree.node 8 16 (SpVecTree.leaf [[(21, 1), (43, -1), (65, -1)], [(21, -1), (43, 1), (65, 1)], [(10, 1), (21, -1), (76, -1)], [(32, 1), (54, -1), (65, -1)], [(32, -1), (54, 1), (65, 1)], [(10, -1), (21, 1), (76, 1)], [(7, 1), (15, -1), (79, -1)], [(23, 1), (47, -1), (63, -1)]]) (SpVecTree.leaf [[(39, 1), (47, -1), (79, -1)], [(31, -1), (55, 1), (63, 1)], [(15, -1), (31, 1), (71, 1)], [(15, 1), (31, -1), (71, -1)], [(31, 1), (55, -1), (63, -1)], [(39, -1), (47, 1), (79, 1)], [(23, -1), (47, 1), (63, 1)], [(7, -1), (15, 1), (79, 1)]])) (SpVecTree.node 8 10 (SpVecTree.leaf [[(3, 1), (7, -1), (83, -1)], [(11, 1), (23, -1), (75, -1)], [(19, 1), (39, -1), (67, -1)], [(27, 1), (55, -1), (59, -1)], [(35, 1), (51, -1), (71, -1)], [(35, -1), (51, 1), (71, 1)], [(27, -1), (55, 1), (59, 1)], [(19, -1), (39, 1), (67, 1)]]) (SpVecTree.leaf [[(11, -1), (23, 1), (75, 1)], [(3, -1), (7, 1), (83, 1)]]))) (SpVecTree.node 10 34 (SpVecTree.node 2 10 (SpVecTree.leaf [[(3, 1), (11, -1), (19, 1), (27, -1), (35, 1), (43, -2), (51, 1), (59, -1), (67, 1), (75, -1), (83, 1)], [(3, -1), (11, 1), (19, -1), (27, 1), (35, -1), (43, 2), (51, -1), (59, 1), (67, -1), (75, 1), (83, -1)]]) (SpVecTree.leaf [[(1, 1), (3, -1), (85, -1)], [(5, 1), (11, -1), (81, -1)], [(9, 1), (19, -1), (77, -1)], [(13, 1), (27, -1), (73, -1)], [(17, 1), (35, -1), (69, -1)], [(25, 1), (51, -1), (61, -1)], [(29, 1), (57, -1), (59, -1)], [(33, 1), (53, -1), (67, -1)]])) (SpVecTree.node 8 24 (SpVecTree.leaf [[(37, 1), (49, -1), (75, -1)], [(41, 1), (45, -1), (83, -1)], [(41, -1), (45, 1), (83, 1)], [(37, -1), (49, 1), (75, 1)], [(33, -1), (53, 1), (67, 1)], [(29, -1), (57, 1), (59, 1)], [(25, -1), (51, 1), (61, 1)], [(17, -1), (35, 1), (69, 1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(13, -1), (27, 1), (73, 1)], [(9, -1), (19, 1), (77, 1)], [(5, -1), (11, 1), (81, 1)], [(1, -1), (3, 1), (85, 1)], [(1, 1), (13, -1), (17, 1), (21, -1), (29, -1), (33, 1), (45, -1), (49, 1), (61, -1), (65, 1), (77, -1), (81, 1)], [(5, 1), (9, -1), (21, 1), (25, -1), (37, 1), (41, -1), (53, 1), (57, -1), (65, -1), (69, 1), (73, -1), (85, 1)], [(5, -1), (9, 1), (21, -1), (25, 1), (37, -1), (41, 1), (53, -1), (57, 1), (65, 1), (69, -1), (73, 1), (85, -1)], [(1, -1), (13, 1), (17, -1), (21, 1), (29, 1), (33, -1), (45, 1), (49, -1), (61, 1), (65, -1), (77, 1), (81, -1)]]) (SpVecTree.leaf [[(0, 1), (1, -1), (86, -1)], [(2, 1), (5, -1), (84, -1)], [(4, 1), (9, -1), (82, -1)], [(6, 1), (13, -1), (80, -1)], [(8, 1), (17, -1), (78, -1)], [(12, 1), (25, -1), (74, -1)], [(14, 1), (29, -1), (72, -1)], [(16, 1), (33, -1), (70, -1)]]))))) (SpVecTree.node 33 40 (SpVecTree.node 16 33 (SpVecTree.node 8 16 (SpVecTree.leaf [[(18, 1), (37, -1), (68, -1)], [(20, 1), (41, -1), (66, -1)], [(22, 1), (45, -1), (64, -1)], [(24, 1), (49, -1), (62, -1)], [(26, 1), (53, -1), (60, -1)], [(28, 1), (57, -1), (58, -1)], [(30, 1), (56, -1), (61, -1)], [(34, 1), (52, -1), (69, -1)]]) (SpVecTree.leaf [[(36, 1), (50, -1), (73, -1)], [(38, 1), (48, -1), (77, -1)], [(40, 1), (46, -1), (81, -1)], [(42, 1), (44, -1), (85, -1)], [(42, -1), (44, 1), (85, 1)], [(40, -1), (46, 1), (81, 1)], [(38, -1), (48, 1), (77, 1)], [(36, -1), (50, 1), (73, 1)]])) (SpVecTree.node 8 17 (SpVecTree.leaf [[(34, -1), (52, 1), (69, 1)], [(30, -1), (56, 1), (61, 1)], [(28, -1), (57, 1), (58, 1)], [(26, -1), (53, 1), (60, 1)], [(24, -1), (49, 1), (62, 1)], [(22, -1), (45, 1), (64, 1)], [(20, -1), (41, 1), (66, 1)], [(18, -1), (37, 1), (68, 1)]]) (SpVecTree.node 8 9 (SpVecTree.leaf [[(16, -1), (33, 1), (70, 1)], [(14, -1), (29, 1), (72, 1)], [(12, -1), (25, 1), (74, 1)], [(8, -1), (17, 1), (78, 1)], [(6, -1), (13, 1), (80, 1)], [(4, -1), (9, 1), (82, 1)], [(2, -1), (5, 1), (84, 1)], [(0, -1), (1, 1), (86, 1)]]) (SpVecTree.leaf [[(0, 1), (10, -1), (14, -1), (16, 1), (30, -1), (32, 1), (46, -1), (48, 1), (62, -1), (64, 1), (78, -1), (80, 1)]])))) (SpVecTree.node 2 7 (SpVecTree.node 1 2 (SpVecTree.leaf [[(2, 1), (12, -1), (18, 1), (28, -1), (32, -1), (34, 1), (44, -1), (50, 1), (60, -1), (66, 1), (76, -1), (82, 1)]]) (SpVecTree.leaf [[(4, 1), (10, -1), (20, 1), (26, -1), (36, 1), (42, -1), (52, 1), (54, -1), (58, -1), (68, 1), (74, -1), (84, 1)]])) (SpVecTree.node 2 5 (SpVecTree.leaf [[(6, 1), (8, -1), (22, 1), (24, -1), (38, 1), (40, -1), (54, 1), (56, -1), (70, 1), (72, -1), (76, -1), (86, 1)], [(6, -1), (8, 1), (22, -1), (24, 1), (38, -1), (40, 1), (54, -1), (56, 1), (70, -1), (72, 1), (76, 1), (86, -1)]]) (SpVecTree.node 1 3 (SpVecTree.leaf [[(2, -1), (12, 1), (18, -1), (28, 1), (32, 1), (34, -1), (44, 1), (50, -1), (60, 1), (66, -1), (76, 1), (82, -1)]]) (SpVecTree.leaf [[(0, -1), (10, 1), (14, 1), (16, -1), (30, 1), (32, -1), (46, 1), (48, -1), (62, 1), (64, -1), (78, 1), (80, -1)], [(4, -1), (10, 1), (20, -1), (26, 1), (36, -1), (42, 1), (52, -1), (54, 1), (58, 1), (68, -1), (74, 1), (84, -1)]]))))))
def G_q44_d176 : List (List (Nat × Int)) := GT_q44_d176.toList
def sc_tree_q44_d176 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(41, -1)]], []), ([[(41, 1)]], []), ([[(40, -1)]], []), ([[(42, 1)]], []), ([[(42, -1)]], []), ([[(40, 1)]], []), ([[(3, -1)]], []), ([[(7, 1)]], [])]) (SCChunkTree.leaf [([[(8, 1)]], []), ([[(9, -1)]], []), ([[(10, -1)]], []), ([[(10, 1)]], []), ([[(9, 1)]], []), ([[(8, -1)]], []), ([[(7, -1)]], []), ([[(3, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(2, -1)]], []), ([[(6, -1)]], []), ([[(20, 1)]], []), ([[(11, 1)]], []), ([[(12, 1)]], []), ([[(12, -1)]], []), ([[(11, -1)]], []), ([[(20, -1)]], [])]) (SCChunkTree.leaf [([[(6, 1)]], []), ([[(2, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (5, -1), (13, -1), (14, 1), (18, -1), (19, -1), (23, 1), (24, -1), (31, 1), (35, 1)], [(43, 1), (44, 1)]], [[(1, -1), (3, 1), (5, 1), (9, -1), (11, -1), (13, 1), (17, -1), (19, 1), (25, -1), (27, -1), (29, 1), (33, -1), (35, 1), (37, 1), (41, -1), (45, 1), (49, -1), (51, 1), (53, 1), (57, -1), (59, -1), (61, 1), (67, 1), (69, 1), (73, -1), (75, -1), (77, 1), (81, -1), (83, 1), (85, 1)]]), ([[(1, -1), (5, 1), (13, 1), (14, -1), (18, 1), (19, 1), (23, -1), (24, 1), (31, -1), (35, -1)], [(43, -1), (44, -1)]], [[(1, 1), (3, -1), (5, -1), (9, 1), (11, 1), (13, -1), (17, 1), (19, -1), (25, 1), (27, 1), (29, -1), (33, 1), (35, -1), (37, -1), (41, 1), (45, -1), (49, 1), (51, -1), (53, -1), (57, 1), (59, 1), (61, -1), (67, -1), (69, -1), (73, 1), (75, 1), (77, -1), (81, 1), (83, -1), (85, -1)]])]) (SCChunkTree.leaf [([[(1, -1)]], []), ([[(5, -1)]], []), ([[(23, -1)]], []), ([[(13, -1)]], []), ([[(19, 1)]], []), ([[(18, 1)]], []), ([[(14, 1)]], []), ([[(24, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(31, 1)]], []), ([[(35, -1)]], []), ([[(35, 1)]], []), ([[(31, -1)]], []), ([[(24, -1)]], []), ([[(14, -1)]], []), ([[(18, -1)]], []), ([[(19, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(13, 1)]], []), ([[(23, 1)]], []), ([[(5, 1)]], []), ([[(1, 1)]], []), ([[(41, 1), (44, 1)]], []), ([[(41, -1), (43, -1)]], []), ([[(41, 1), (43, 1)]], []), ([[(41, -1), (44, -1)]], [])]) (SCChunkTree.leaf [([[(0, -1)]], []), ([[(4, -1)]], []), ([[(25, -1)]], []), ([[(15, -1)]], []), ([[(28, -1)]], []), ([[(21, 1)]], []), ([[(17, 1)]], []), ([[(27, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(33, 1)]], []), ([[(37, -1)]], []), ([[(38, 1)]], []), ([[(32, 1)]], []), ([[(26, 1)]], []), ([[(16, 1)]], []), ([[(22, 1)]], []), ([[(29, 1)]], [])]) (SCChunkTree.leaf [([[(30, 1)]], []), ([[(34, 1)]], []), ([[(39, -1)]], []), ([[(36, -1)]], []), ([[(36, 1)]], []), ([[(39, 1)]], []), ([[(34, -1)]], []), ([[(30, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(29, -1)]], []), ([[(22, -1)]], []), ([[(16, -1)]], []), ([[(26, -1)]], []), ([[(32, -1)]], []), ([[(38, -1)]], []), ([[(37, 1)]], []), ([[(33, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(27, -1)]], []), ([[(17, -1)]], []), ([[(21, -1)]], []), ([[(28, 1)]], []), ([[(15, 1)]], []), ([[(25, 1)]], []), ([[(4, 1)]], []), ([[(0, 1)]], [])]) (SCChunkTree.leaf [([[(45, -1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(4, -1), (16, -1), (21, -1), (25, 1), (26, 1), (29, 1), (30, -1), (33, 1), (36, -1), (37, 1)], [(40, -1), (41, -1), (42, -1), (43, -1), (46, -1)]], [[(2, 1), (4, -1), (5, -1), (9, 1), (12, -1), (18, 1), (20, -1), (25, 1), (26, 1), (28, -1), (34, 1), (36, -1), (37, -1), (41, 1), (42, 1), (44, -1), (50, 1), (52, -1), (53, -1), (57, 1), (58, 1), (60, -1), (66, 1), (68, -1), (69, -1), (73, 1), (74, 1), (82, 1), (84, -1), (85, -1)]])]) (SCChunkTree.leaf [([[(46, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(0, 1), (15, -1), (17, 1), (22, 1), (27, -1), (28, 1), (32, -1), (34, 1), (38, 1), (39, 1)], [(40, -1), (41, -1), (42, -1), (44, -1), (45, -1)]], [[(0, -1), (1, 1), (6, 1), (8, -1), (13, -1), (14, 1), (16, -1), (17, 1), (22, 1), (24, -1), (29, -1), (30, 1), (33, 1), (38, 1), (40, -1), (45, -1), (46, 1), (48, -1), (49, 1), (56, -1), (61, -1), (62, 1), (64, -1), (70, 1), (72, -1), (77, -1), (78, 1), (80, -1), (81, 1), (86, 1)]]), ([[(0, -1), (15, 1), (17, -1), (22, -1), (27, 1), (28, -1), (32, 1), (34, -1), (38, -1), (39, -1)], [(40, 1), (41, 1), (42, 1), (44, 1), (45, 1)]], [[(0, 1), (1, -1), (6, -1), (8, 1), (13, 1), (14, -1), (16, 1), (17, -1), (22, -1), (24, 1), (29, 1), (30, -1), (33, -1), (38, -1), (40, 1), (45, 1), (46, -1), (48, 1), (49, -1), (56, 1), (61, 1), (62, -1), (64, 1), (70, -1), (72, 1), (77, 1), (78, -1), (80, 1), (81, -1), (86, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(4, 1), (16, 1), (21, 1), (25, -1), (26, -1), (29, -1), (30, 1), (33, -1), (36, 1), (37, -1)], [(40, 1), (41, 1), (42, 1), (43, 1), (46, 1)]], [[(2, -1), (4, 1), (5, 1), (9, -1), (12, 1), (18, -1), (20, 1), (25, -1), (26, -1), (28, 1), (34, -1), (36, 1), (37, 1), (41, -1), (42, -1), (44, 1), (50, -1), (52, 1), (53, 1), (57, -1), (58, -1), (60, 1), (66, -1), (68, 1), (69, 1), (73, -1), (74, -1), (82, -1), (84, 1), (85, 1)]])]) (SCChunkTree.leaf [([[(45, 1)]], []), ([[(46, 1)]], [])]))))))
def su_tree_q44_d176 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(91, 1)]], []), ([[(47, 1)]], []), ([[(25, 1)]], []), ([[(15, 1)]], []), ([[(90, 1)]], []), ([[(46, 1)]], []), ([[(24, 1)]], []), ([[(14, -1)]], [])]) (SCChunkTree.leaf [([[(13, -1)]], []), ([[(12, 1)]], []), ([[(11, 1)]], []), ([[(22, -1)]], []), ([[(21, -1)]], []), ([[(44, 1)]], []), ([[(41, -1)]], []), ([[(88, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(78, -1)]], []), ([[(85, -1)]], []), ([[(42, -1)]], []), ([[(43, -1)]], []), ([[(23, -1)]], []), ([[(86, -1)]], []), ([[(77, -1)]], []), ([[(45, 1)]], [])]) (SCChunkTree.leaf [([[(40, -1)]], []), ([[(89, 1)]], []), ([[(79, -1)]], []), ([[(84, -1)]], []), ([[(87, 1)]], []), ([[(76, -1)]], []), ([[(75, -1)]], []), ([[(39, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(80, -1)]], []), ([[(83, -1)]], []), ([[(74, -1)]], []), ([[(38, 1)]], []), ([[(72, 1)]], []), ([[(82, 1)]], []), ([[(81, -1)]], []), ([[(73, 1)]], [])]) (SCChunkTree.leaf [([[(5, 1)]], []), ([[(1, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(5, -1), (51, 1), (73, 1), (74, -1), (77, -1), (80, 1), (81, -1), (84, 1), (85, -1), (87, 1)], [(88, -1), (91, 1), (96, 1), (98, -1)]], [[(1, -1), (8, -1), (10, 1), (13, 1), (14, 1), (16, -1), (22, 1), (24, -1), (30, 1), (38, 1), (40, -1), (46, 1), (48, -1), (56, -1), (62, 1), (64, -1), (65, -1), (70, 1), (72, -1), (76, -1), (78, 1)]]), ([[(1, -1), (51, -1), (72, -1), (73, -1), (74, 1), (75, 1), (76, -1), (77, 1), (78, 1), (79, -1)], [(80, -1), (81, 1), (82, 1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, 1)], [(90, -1), (91, -1), (96, -1), (97, 1), (98, 1), (99, -1)]], [[(1, 1), (13, -1), (17, 1), (26, 1), (28, -1), (29, -1), (30, -1), (33, 1), (34, 1), (36, -1), (38, -1), (40, 1), (42, 1), (43, -1), (44, -1), (45, -1), (46, -1), (48, 1), (49, 1), (50, 1), (52, -1), (53, -1), (56, 1), (57, 1), (58, 1), (60, -1), (69, -1), (73, 1), (85, -1)], [(1, 1), (4, -1), (6, -1), (8, 1), (9, 1), (12, -1), (14, -1), (16, 1), (18, 1), (20, -1), (22, -1), (24, 1), (25, 1), (26, 1), (28, -1), (30, -1), (34, 1), (36, -1), (37, -1), (38, -1), (40, 1), (41, 1), (42, 1), (43, -1), (44, -1), (46, -1), (48, 1), (50, 1), (52, -1), (53, -1), (56, 1), (57, 1), (58, 1), (60, -1), (62, -1), (64, 1), (66, 1), (68, -1), (69, -1), (70, -1), (72, 1), (73, 1), (74, 1), (78, -1), (80, 1), (82, 1), (85, -1)]])]) (SCChunkTree.leaf [([[(1, -1), (51, -1)]], []), ([[(98, 1)]], []), ([[(99, 1)]], [])]))))
def tree_q44_d176 : SpFarkasTree := (SpFarkasTree.branch 44 0 (SpFarkasTree.branch 43 0 (SpFarkasTree.branch 20 0 (SpFarkasTree.leaf 2 [(2, -2), (3, 2), (5, -2), (6, -2), (8, 2), (11, -2), (12, 2), (13, -2), (15, 1), (17, 2), (18, -2), (19, 2), (25, 2), (26, 2), (27, -2), (28, 2), (31, 1), (35, 2), (37, -2), (38, -2), (39, -2), (41, 2), (43, -2), (44, 2), (47, -1), (51, 2), (54, -2), (57, 2), (59, -2), (60, 2), (63, 1), (65, 2), (66, -2), (75, -2), (77, -2), (79, -1), (83, 2), (85, -2)] [(20, 4), (43, 14), (44, 8)] []) (SpFarkasTree.leaf 2 [(3, 2), (6, -2), (8, 2), (11, -2), (13, -2), (15, -1), (17, 2), (18, -2), (27, -2), (28, 2), (29, -2), (31, -1), (35, 2), (37, -2), (39, 2), (40, 2), (41, 2), (43, -2), (44, 2), (47, 1), (51, 2), (53, -2), (54, -2), (56, 2), (58, 2), (59, -2), (60, 2), (61, -2), (63, -1), (65, 2), (66, -2), (67, 2), (72, 2), (75, -2), (79, 1), (81, 2), (83, 2), (85, -2)] [(43, 10), (44, 12)] [(20, 4)])) (SpFarkasTree.leaf 1 [(1, 1), (2, 1), (5, 1), (6, -1), (8, 1), (9, -1), (12, -1), (13, -1), (17, 1), (18, 1), (22, -1), (24, 1), (25, -1), (28, -1), (29, -1), (33, 1), (34, 1), (37, 1), (38, -1), (40, 1), (41, -1), (44, -1), (45, -1), (49, 1), (50, 1), (53, 1), (56, 1), (57, -1), (60, -1), (61, -1), (66, 1), (69, 1), (70, -1), (72, 1), (73, -1), (77, -1), (81, 1), (82, 1), (85, 1), (86, -1)] [(44, 10)] [(43, 10)])) (SpFarkasTree.branch 43 0 (SpFarkasTree.leaf 1 [(1, -1), (2, -1), (5, -1), (6, 1), (8, -1), (9, 1), (12, 1), (13, 1), (17, -1), (18, -1), (22, 1), (24, -1), (25, 1), (28, 1), (29, 1), (33, -1), (34, -1), (37, -1), (38, 1), (40, -1), (41, 1), (44, 1), (45, 1), (49, -1), (50, -1), (53, -1), (56, -1), (57, 1), (60, 1), (61, 1), (66, -1), (69, -1), (70, 1), (72, -1), (73, 1), (77, 1), (81, -1), (82, -1), (85, -1), (86, 1)] [(43, 10)] [(44, 10)]) (SpFarkasTree.branch 20 0 (SpFarkasTree.leaf 2 [(3, -2), (6, 2), (11, 2), (12, -2), (13, 2), (15, 1), (18, 2), (25, -2), (27, 2), (28, -2), (31, 1), (34, 2), (35, -2), (36, 2), (37, 2), (39, -2), (40, -2), (41, -2), (43, 2), (44, -2), (47, -1), (50, 2), (51, -2), (53, 2), (54, 2), (57, -2), (59, 2), (60, -2), (63, 1), (65, -2), (66, 2), (67, -2), (69, 2), (75, 2), (79, -1), (81, -2), (83, -2), (85, 2)] [(20, 4)] [(43, 16), (44, 6)]) (SpFarkasTree.leaf 2 [(2, 2), (3, -2), (5, 2), (6, 2), (11, 2), (13, 2), (15, -1), (18, 2), (19, -2), (27, 2), (28, -2), (31, -1), (34, 2), (35, -2), (36, 2), (37, 2), (38, 2), (39, 2), (41, -2), (43, 2), (44, -2), (47, 1), (50, 2), (51, -2), (54, 2), (56, -2), (57, -2), (59, 2), (61, 2), (63, -1), (65, -2), (66, 2), (69, 2), (75, 2), (77, 2), (79, 1), (83, -2), (85, 2)] [] [(20, 4), (43, 14), (44, 8)]))))
theorem target_q44_d176_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q44_d176.length →
      l1Norm (vecSub (toDenseK 87 xi_q44_d176) (matVecLeftK 87 coeffs (G_q44_d176.map (toDenseK 87)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d176.length ∧
      l1Norm (vecSub (toDenseK 87 xi_q44_d176) (matVecLeftK 87 coeffs (G_q44_d176.map (toDenseK 87)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d176.length ∧
      vecSub (scaleVec 2 (toDenseK 87 xi_q44_d176)) (matVecLeftK 87 coeffs (G_q44_d176.map (toDenseK 87))) = zeroVec 87) ∧
    (∀ (z : List Int), z.length = H_q44_d176.length →
      ∃ (coeffs : List Int), coeffs.length = G_q44_d176.length ∧
        matVecLeftK 87 z (H_q44_d176.map (toDenseK 87)) =
        matVecLeftK 87 coeffs (G_q44_d176.map (toDenseK 87))) := by
  have hwH : HT_q44_d176.wellSized = true := by decide
  have hwG : GT_q44_d176.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q44_d176 sc_tree_q44_d176 GT_q44_d176 = true := by decide
    have hsc := checkSCTree_sound HT_q44_d176 hwH sc_tree_q44_d176 GT_q44_d176 hsc_ok
    have hft : checkSpTree 87 H_q44_d176 xi_q44_d176 6 tree_q44_d176 = true := by decide
    exact sp_gens_farkas_lower_bound 87 H_q44_d176 _ G_q44_d176 xi_q44_d176 6 tree_q44_d176 hsc hft
  · have hw := sp_witness_upper_bound_splitT 87 GT_q44_d176 hwG [[(1, -2), (11, -1), (12, -1), (15, 1), (23, -1), (24, 1), (38, 1), (39, -1), (40, 1), (41, -1)], [(42, 1), (43, 1), (44, -1), (45, 1), (46, -1), (47, 1), (51, -2), (72, -1), (73, -1), (74, 1)], [(75, 1), (76, -1), (77, 1), (78, 1), (79, -1), (80, -1), (81, 1), (82, 1), (83, -1), (84, -1)], [(85, 1), (86, 1), (87, -1), (88, 1), (89, 1), (90, -1), (91, -1), (96, -1), (97, 1), (98, 1)], [(99, -1)]] [[(7, -1), (11, -1), (19, 1), (21, 2), (23, 1), (29, 1), (33, -1), (37, 1), (39, -1), (41, -1), (43, -2), (45, 1), (49, -1), (53, 1), (55, 1), (57, -1), (59, -1), (63, 1), (65, -2), (71, 1), (79, 1), (83, 1)], [(1, 1), (3, 1), (5, 1), (7, -1), (9, -1), (11, -2), (13, -1), (17, 1), (19, 2), (23, 1), (25, -1), (27, -1), (29, -1), (33, 1), (35, 1), (37, 1), (38, -1), (39, -1), (40, 1), (41, -1), (42, 1), (43, -2), (44, -1), (45, -1), (46, -1), (48, 1), (49, 1), (51, 1), (53, 1), (55, 1), (57, -1), (59, -1), (61, -1), (63, 1), (69, 1), (71, 1), (73, -1), (79, 1), (83, 1)], [(1, 1), (3, 1), (5, 1), (7, -1), (9, -1), (11, -2), (13, -1), (16, 1), (17, 1), (18, 1), (19, 2), (20, -1), (22, -1), (23, 1), (24, 1), (25, -1), (26, 1), (27, -1), (28, -1), (29, -1), (30, -1), (34, 1), (35, 1), (36, -1), (38, -1), (39, -1), (40, 1), (42, 1), (43, -2), (44, -1), (46, -1), (48, 1), (50, 1), (51, 1), (52, -1), (55, 1), (56, 1), (58, 1), (59, -1), (60, -1), (62, -1), (63, 1), (64, 1), (66, 1), (68, -1), (70, -1), (71, 1), (79, 1), (83, 1)], [(3, 1), (4, -1), (7, -1), (10, 1), (11, -2), (19, 2), (20, -1), (23, 1), (26, 1), (27, -1), (35, 1), (36, -1), (39, -1), (42, 1), (43, -2), (51, 1), (52, -1), (54, 1), (55, 1), (58, 1), (59, -1), (63, 1), (68, -1), (71, 1), (74, 1), (79, 1), (83, 1), (84, -1)]] rem_q44_d176 xi_q44_d176 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q44_d176 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 87 GT_q44_d176 hwG [[(1, -2), (11, -1), (12, -1), (13, 1), (14, -1), (15, 1), (21, 1), (22, 1), (23, -1), (24, 1)], [(25, -1), (38, 1), (39, -1), (40, 1), (41, -1), (42, 1), (43, 1), (44, -1), (45, 1), (46, -1)], [(47, 1), (51, -2), (72, -1), (73, -1), (74, 1), (75, 1), (76, -1), (77, 1), (78, 1), (79, -1)], [(80, -1), (81, 1), (82, 1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, 1)], [(90, -1), (91, -1), (96, -1), (97, 1), (98, 1), (99, -1)]] [[(7, -1), (11, -1), (19, 1), (21, 2), (23, 2), (27, -1), (35, -1), (39, -2), (43, -2), (51, 1), (55, 2), (59, 1), (65, -2), (67, -1), (71, 2), (75, 1), (79, 2)], [(3, 1), (5, 1), (7, -2), (9, -1), (11, -2), (13, 1), (17, -1), (19, 2), (21, 2), (23, 2), (25, -1), (27, -2), (29, 1), (33, -1), (37, 1), (39, -2), (41, -1), (43, -2), (45, 1), (49, -1), (51, 2), (53, 1), (55, 2), (57, -1), (61, 1), (65, -2), (69, 1), (71, 2), (73, -1), (77, 1), (79, 2), (81, -1)], [(1, 1), (3, 2), (5, 1), (7, -2), (9, -1), (11, -2), (13, -1), (17, 1), (19, 2), (23, 2), (25, -1), (26, 1), (27, -2), (28, -1), (29, -1), (30, -1), (33, 1), (34, 1), (36, -1), (37, 1), (38, -1), (39, -2), (40, 1), (41, -1), (42, 1), (43, -2), (44, -1), (45, -1), (46, -1), (48, 1), (49, 1), (50, 1), (51, 2), (52, -1), (55, 2), (56, 1), (58, 1), (60, -1), (71, 2), (79, 2)], [(1, 1), (3, 2), (4, -1), (5, 1), (6, -1), (7, -2), (8, 1), (11, -2), (12, -1), (14, -1), (16, 1), (18, 1), (19, 2), (20, -1), (22, -1), (23, 2), (24, 1), (26, 1), (27, -2), (28, -1), (30, -1), (34, 1), (36, -1), (38, -1), (39, -2), (40, 1), (42, 1), (43, -2), (44, -1), (46, -1), (48, 1), (50, 1), (51, 2), (52, -1), (55, 2), (56, 1), (58, 1), (60, -1), (62, -1), (64, 1), (66, 1), (68, -1), (70, -1), (71, 2), (72, 1), (74, 1), (78, -1), (79, 2), (80, 1), (82, 1)]] xi_q44_d176 (by decide)
  · have hsu_ok : checkSCTree GT_q44_d176 su_tree_q44_d176 HT_q44_d176 = true := by decide
    have hsu := checkSCTree_sound GT_q44_d176 hwG su_tree_q44_d176 HT_q44_d176 hsu_ok
    exact checkSparseGens_basis_sound 87 G_q44_d176 _ H_q44_d176 hsu

/-! Target q=44, d=220 (K=109, opt_ell=7) -/
def xi_q44_d220 : List (Nat × Int) := [(4, 1), (9, -1), (14, -1), (24, 1), (29, 1), (34, -1), (49, -1), (54, -1), (64, 1), (69, 1), (89, 1), (99, 1)]
def rem_q44_d220 : List (Nat × Int) := [(24, -1), (44, -1), (54, 1), (59, 1), (74, 1), (94, 1), (104, -1)]
def HT_q44_d220 : SpVecTree := (SpVecTree.node 42 69 (SpVecTree.node 30 42 (SpVecTree.node 16 30 (SpVecTree.node 8 16 (SpVecTree.leaf [[(0, -1), (1, 1), (108, 1)], [(1, -1), (3, 1), (107, 1)], [(3, -1), (7, 1), (105, 1)], [(7, -1), (15, 1), (101, 1)], [(2, -1), (5, 1), (106, 1)], [(5, -1), (11, 1), (103, 1)], [(11, -1), (23, 1), (97, 1)], [(15, -1), (31, 1), (93, 1)]]) (SpVecTree.leaf [[(4, -1), (9, 1), (104, 1)], [(9, -1), (19, 1), (99, 1)], [(6, -1), (13, 1), (102, 1)], [(13, -1), (27, 1), (95, 1)], [(8, -1), (17, 1), (100, 1)], [(17, -1), (35, 1), (91, 1)], [(35, 1), (71, -1), (73, -1)], [(36, 1), (72, -1), (73, -1)]])) (SpVecTree.node 8 14 (SpVecTree.leaf [[(37, 1), (71, -1), (75, -1)], [(53, 1), (55, -1), (107, -1)], [(27, -1), (55, 1), (81, 1)], [(40, 1), (68, -1), (81, -1)], [(47, -1), (61, 1), (95, 1)], [(23, -1), (47, 1), (85, 1)], [(51, -1), (57, 1), (103, 1)], [(42, 1), (66, -1), (85, -1)]]) (SpVecTree.leaf [[(18, 1), (37, -1), (90, -1)], [(19, -1), (39, 1), (89, 1)], [(49, -1), (59, 1), (99, 1)], [(25, -1), (51, 1), (83, 1)], [(12, -1), (25, 1), (96, 1)], [(24, 1), (49, -1), (84, -1)]]))) (SpVecTree.node 4 12 (SpVecTree.node 2 4 (SpVecTree.leaf [[(29, -1), (59, 1), (79, 1)], [(14, -1), (29, 1), (94, 1)]]) (SpVecTree.leaf [[(10, -1), (21, 1), (98, 1)], [(21, -1), (43, 1), (87, 1)]])) (SpVecTree.node 2 8 (SpVecTree.leaf [[(5, 1), (37, -1), (79, -1), (81, -1), (93, 1), (99, 1)], [(11, -1), (31, 1), (55, -1), (59, 1), (75, 1), (99, -1)]]) (SpVecTree.leaf [[(7, 1), (35, -1), (39, -1), (51, 1), (79, -1), (95, 1)], [(31, -1), (63, 1), (77, 1)], [(45, 1), (63, -1), (91, -1)], [(33, -1), (67, 1), (75, 1)], [(41, -1), (67, 1), (83, 1)], [(19, -1), (33, 1), (53, -1), (59, 1), (77, 1), (97, -1)]])))) (SpVecTree.node 13 27 (SpVecTree.node 10 13 (SpVecTree.node 2 10 (SpVecTree.leaf [[(1, -1), (7, 1), (17, -1), (23, 1), (25, 1), (61, -1), (63, -1), (67, 1), (79, -1), (99, 1)], [(39, -1), (69, 1), (79, 1)]]) (SpVecTree.leaf [[(22, 1), (45, -1), (86, -1)], [(46, -1), (62, 1), (93, 1)], [(28, 1), (57, -1), (80, -1)], [(50, -1), (58, 1), (101, 1)], [(38, 1), (70, -1), (77, -1)], [(26, 1), (53, -1), (82, -1)], [(52, -1), (56, 1), (105, 1)], [(48, -1), (60, 1), (97, 1)]])) (SpVecTree.node 2 3 (SpVecTree.leaf [[(30, 1), (61, -1), (78, -1)], [(44, -1), (64, 1), (89, 1)]]) (SpVecTree.leaf [[(34, 1), (39, -1), (74, -1), (79, 1)]]))) (SpVecTree.node 5 14 (SpVecTree.node 3 5 (SpVecTree.leaf [[(20, 1), (41, -1), (88, -1)], [(16, 1), (33, -1), (92, -1)], [(3, -1), (5, -1), (15, 1), (35, 1), (55, 1), (63, -1), (75, 1), (83, -1), (95, 1), (97, 1)]]) (SpVecTree.leaf [[(1, 1), (11, -1), (17, -1), (27, 1), (31, -1), (47, 1), (51, -1), (67, 1), (73, 1), (105, -1)], [(6, 1), (34, -1), (36, -1), (50, 1), (80, -1), (94, 1)]])) (SpVecTree.node 6 9 (SpVecTree.leaf [[(2, 1), (14, -1), (40, -1), (46, 1), (84, -1), (90, 1)], [(16, 1), (26, -1), (60, 1), (70, -1), (84, -1), (104, 1)], [(0, 1), (4, -1), (42, -1), (44, 1), (86, -1), (88, 1)], [(12, 1), (30, -1), (56, 1), (64, -1), (74, -1), (100, 1)], [(43, -1), (65, 1), (87, 1)], [(32, -1), (65, 1), (76, 1)]]) (SpVecTree.node 1 3 (SpVecTree.leaf [[(10, -1), (32, 1), (76, 1), (98, -1)]]) (SpVecTree.leaf [[(8, -1), (10, 1), (28, -1), (30, 1), (48, -1), (50, 1), (68, -1), (70, 1), (88, -1), (90, 1), (98, 1), (108, -1)], [(4, -1), (14, 1), (24, -1), (34, 1), (44, -1), (54, 2), (64, -1), (74, 1), (84, -1), (94, 1), (104, -1)]]))))))
def H_q44_d220 : List (List (Nat × Int)) := HT_q44_d220.toList
def GT_q44_d220 : SpVecTree := (SpVecTree.node 100 168 (SpVecTree.node 58 100 (SpVecTree.node 32 58 (SpVecTree.node 16 32 (SpVecTree.node 8 16 (SpVecTree.leaf [[(21, 1), (43, -1), (87, -1)], [(43, -1), (65, 1), (87, 1)], [(43, 1), (65, -1), (87, -1)], [(21, -1), (43, 1), (87, 1)], [(10, 1), (21, -1), (98, -1)], [(32, 1), (65, -1), (76, -1)], [(32, -1), (65, 1), (76, 1)], [(10, -1), (21, 1), (98, 1)]]) (SpVecTree.leaf [[(10, 1), (32, -1), (76, -1), (98, 1)], [(10, -1), (32, 1), (76, 1), (98, -1)], [(9, 1), (19, -1), (99, -1)], [(29, 1), (59, -1), (79, -1)], [(49, 1), (59, -1), (99, -1)], [(39, -1), (69, 1), (79, 1)], [(19, -1), (39, 1), (89, 1)], [(19, 1), (39, -1), (89, -1)]])) (SpVecTree.node 8 16 (SpVecTree.leaf [[(39, 1), (69, -1), (79, -1)], [(49, -1), (59, 1), (99, 1)], [(29, -1), (59, 1), (79, 1)], [(9, -1), (19, 1), (99, 1)], [(4, 1), (9, -1), (104, -1)], [(14, 1), (29, -1), (94, -1)], [(24, 1), (49, -1), (84, -1)], [(34, 1), (69, -1), (74, -1)]]) (SpVecTree.leaf [[(44, 1), (64, -1), (89, -1)], [(44, -1), (64, 1), (89, 1)], [(34, -1), (69, 1), (74, 1)], [(24, -1), (49, 1), (84, 1)], [(14, -1), (29, 1), (94, 1)], [(4, -1), (9, 1), (104, 1)], [(4, 1), (14, -1), (24, 1), (34, -1), (44, 1), (54, -2), (64, 1), (74, -1), (84, 1), (94, -1), (104, 1)], [(4, -1), (14, 1), (24, -1), (34, 1), (44, -1), (54, 2), (64, -1), (74, 1), (84, -1), (94, 1), (104, -1)]]))) (SpVecTree.node 9 26 (SpVecTree.node 1 9 (SpVecTree.leaf [[(3, 1), (19, -1), (39, -1), (47, 1), (83, -1), (91, 1)]]) (SpVecTree.leaf [[(7, 1), (35, -1), (39, -1), (51, 1), (79, -1), (95, 1)], [(11, 1), (31, -1), (55, 1), (59, -1), (75, -1), (99, 1)], [(15, 1), (27, -1), (59, 1), (71, -1), (79, -1), (103, 1)], [(19, -1), (23, 1), (63, -1), (67, 1), (99, 1), (107, -1)], [(15, -1), (27, 1), (59, -1), (71, 1), (79, 1), (103, -1)], [(11, -1), (31, 1), (55, -1), (59, 1), (75, 1), (99, -1)], [(7, -1), (35, 1), (39, 1), (51, -1), (79, 1), (95, -1)], [(19, 1), (23, -1), (63, 1), (67, -1), (99, -1), (107, 1)]])) (SpVecTree.node 1 17 (SpVecTree.leaf [[(3, -1), (19, 1), (39, 1), (47, -1), (83, 1), (91, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(3, 1), (15, -1), (23, 1), (35, -1), (55, -1), (63, 1), (75, -1), (83, 1), (95, -1), (103, 1)], [(7, 1), (11, -1), (27, 1), (31, -1), (47, 1), (51, -1), (67, 1), (71, -1), (91, -1), (107, 1)], [(7, -1), (11, 1), (27, -1), (31, 1), (47, -1), (51, 1), (67, -1), (71, 1), (91, 1), (107, -1)], [(3, -1), (15, 1), (23, -1), (35, 1), (55, 1), (63, -1), (75, 1), (83, -1), (95, 1), (103, -1)], [(1, 1), (3, -1), (107, -1)], [(5, 1), (11, -1), (103, -1)], [(13, 1), (27, -1), (95, -1)], [(17, 1), (35, -1), (91, -1)]]) (SpVecTree.leaf [[(25, 1), (51, -1), (83, -1)], [(33, 1), (67, -1), (75, -1)], [(37, 1), (71, -1), (75, -1)], [(41, 1), (67, -1), (83, -1)], [(45, 1), (63, -1), (91, -1)], [(53, 1), (55, -1), (107, -1)], [(51, -1), (57, 1), (103, 1)], [(47, -1), (61, 1), (95, 1)]]))))) (SpVecTree.node 32 42 (SpVecTree.node 16 32 (SpVecTree.node 8 16 (SpVecTree.leaf [[(35, -1), (71, 1), (73, 1)], [(31, -1), (63, 1), (77, 1)], [(27, -1), (55, 1), (81, 1)], [(23, -1), (47, 1), (85, 1)], [(15, -1), (31, 1), (93, 1)], [(11, -1), (23, 1), (97, 1)], [(7, -1), (15, 1), (101, 1)], [(3, -1), (7, 1), (105, 1)]]) (SpVecTree.leaf [[(3, 1), (7, -1), (105, -1)], [(7, 1), (15, -1), (101, -1)], [(11, 1), (23, -1), (97, -1)], [(15, 1), (31, -1), (93, -1)], [(23, 1), (47, -1), (85, -1)], [(27, 1), (55, -1), (81, -1)], [(31, 1), (63, -1), (77, -1)], [(35, 1), (71, -1), (73, -1)]])) (SpVecTree.node 8 16 (SpVecTree.leaf [[(47, 1), (61, -1), (95, -1)], [(51, 1), (57, -1), (103, -1)], [(53, -1), (55, 1), (107, 1)], [(45, -1), (63, 1), (91, 1)], [(41, -1), (67, 1), (83, 1)], [(37, -1), (71, 1), (75, 1)], [(33, -1), (67, 1), (75, 1)], [(25, -1), (51, 1), (83, 1)]]) (SpVecTree.node 6 8 (SpVecTree.leaf [[(17, -1), (35, 1), (91, 1)], [(13, -1), (27, 1), (95, 1)], [(5, -1), (11, 1), (103, 1)], [(1, -1), (3, 1), (107, 1)], [(1, 1), (9, -1), (41, -1), (45, 1), (85, -1), (89, 1)], [(5, 1), (29, -1), (37, -1), (49, 1), (81, -1), (93, 1)]]) (SpVecTree.leaf [[(13, 1), (29, -1), (57, 1), (69, -1), (73, -1), (101, 1)], [(17, 1), (25, -1), (61, 1), (69, -1), (89, -1), (105, 1)]])))) (SpVecTree.node 5 10 (SpVecTree.node 1 5 (SpVecTree.leaf [[(17, -1), (25, 1), (61, -1), (69, 1), (89, 1), (105, -1)]]) (SpVecTree.leaf [[(9, -1), (33, 1), (49, 1), (53, -1), (77, 1), (97, -1)], [(5, -1), (29, 1), (37, 1), (49, -1), (81, 1), (93, -1)], [(1, -1), (9, 1), (41, 1), (45, -1), (85, 1), (89, -1)], [(9, 1), (33, -1), (49, -1), (53, 1), (77, -1), (97, 1)]])) (SpVecTree.node 2 5 (SpVecTree.leaf [[(13, -1), (29, 1), (57, -1), (69, 1), (73, 1), (101, -1)], [(1, 1), (17, -1), (37, -1), (41, 1), (57, -1), (61, 1), (77, -1), (81, 1), (97, -1), (101, 1)]]) (SpVecTree.node 2 3 (SpVecTree.leaf [[(5, 1), (13, -1), (25, 1), (33, -1), (45, 1), (53, -1), (73, -1), (85, 1), (93, -1), (105, 1)], [(5, -1), (13, 1), (25, -1), (33, 1), (45, -1), (53, 1), (73, 1), (85, -1), (93, 1), (105, -1)]]) (SpVecTree.leaf [[(1, -1), (17, 1), (37, 1), (41, -1), (57, 1), (61, -1), (77, 1), (81, -1), (97, 1), (101, -1)]])))))) (SpVecTree.node 50 68 (SpVecTree.node 40 50 (SpVecTree.node 16 40 (SpVecTree.node 8 16 (SpVecTree.leaf [[(0, 1), (1, -1), (108, -1)], [(2, 1), (5, -1), (106, -1)], [(6, 1), (13, -1), (102, -1)], [(8, 1), (17, -1), (100, -1)], [(12, 1), (25, -1), (96, -1)], [(16, 1), (33, -1), (92, -1)], [(18, 1), (37, -1), (90, -1)], [(20, 1), (41, -1), (88, -1)]]) (SpVecTree.leaf [[(22, 1), (45, -1), (86, -1)], [(26, 1), (53, -1), (82, -1)], [(28, 1), (57, -1), (80, -1)], [(30, 1), (61, -1), (78, -1)], [(36, 1), (72, -1), (73, -1)], [(38, 1), (70, -1), (77, -1)], [(40, 1), (68, -1), (81, -1)], [(42, 1), (66, -1), (85, -1)]])) (SpVecTree.node 8 24 (SpVecTree.leaf [[(46, 1), (62, -1), (93, -1)], [(48, 1), (60, -1), (97, -1)], [(50, 1), (58, -1), (101, -1)], [(52, 1), (56, -1), (105, -1)], [(52, -1), (56, 1), (105, 1)], [(50, -1), (58, 1), (101, 1)], [(48, -1), (60, 1), (97, 1)], [(46, -1), (62, 1), (93, 1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(42, -1), (66, 1), (85, 1)], [(40, -1), (68, 1), (81, 1)], [(38, -1), (70, 1), (77, 1)], [(36, -1), (72, 1), (73, 1)], [(30, -1), (61, 1), (78, 1)], [(28, -1), (57, 1), (80, 1)], [(26, -1), (53, 1), (82, 1)], [(22, -1), (45, 1), (86, 1)]]) (SpVecTree.leaf [[(20, -1), (41, 1), (88, 1)], [(18, -1), (37, 1), (90, 1)], [(16, -1), (33, 1), (92, 1)], [(12, -1), (25, 1), (96, 1)], [(8, -1), (17, 1), (100, 1)], [(6, -1), (13, 1), (102, 1)], [(2, -1), (5, 1), (106, 1)], [(0, -1), (1, 1), (108, 1)]])))) (SpVecTree.node 4 10 (SpVecTree.node 3 4 (SpVecTree.leaf [[(0, 1), (4, -1), (42, -1), (44, 1), (86, -1), (88, 1)], [(2, 1), (14, -1), (40, -1), (46, 1), (84, -1), (90, 1)], [(6, 1), (34, -1), (36, -1), (50, 1), (80, -1), (94, 1)]]) (SpVecTree.leaf [[(8, 1), (34, -1), (44, -1), (52, 1), (78, -1), (96, 1)]])) (SpVecTree.node 3 6 (SpVecTree.leaf [[(12, 1), (30, -1), (56, 1), (64, -1), (74, -1), (100, 1)], [(16, 1), (26, -1), (60, 1), (70, -1), (84, -1), (104, 1)], [(18, 1), (24, -1), (62, 1), (68, -1), (94, -1), (106, 1)]]) (SpVecTree.node 2 3 (SpVecTree.leaf [[(20, 1), (22, -1), (64, 1), (66, -1), (104, -1), (108, 1)], [(20, -1), (22, 1), (64, -1), (66, 1), (104, 1), (108, -1)]]) (SpVecTree.leaf [[(16, -1), (26, 1), (60, -1), (70, 1), (84, 1), (104, -1)]]))))) (SpVecTree.node 11 18 (SpVecTree.node 7 11 (SpVecTree.node 1 7 (SpVecTree.leaf [[(14, -1), (28, 1), (58, -1), (72, 1), (74, 1), (102, -1)]]) (SpVecTree.leaf [[(12, -1), (30, 1), (56, -1), (64, 1), (74, 1), (100, -1)], [(6, -1), (34, 1), (36, 1), (50, -1), (80, 1), (94, -1)], [(4, -1), (24, 1), (38, 1), (48, -1), (82, 1), (92, -1)], [(2, -1), (14, 1), (40, 1), (46, -1), (84, 1), (90, -1)], [(0, -1), (4, 1), (42, 1), (44, -1), (86, 1), (88, -1)], [(4, 1), (24, -1), (38, -1), (48, 1), (82, -1), (92, 1)]])) (SpVecTree.node 1 4 (SpVecTree.leaf [[(14, 1), (28, -1), (58, 1), (72, -1), (74, -1), (102, 1)]]) (SpVecTree.node 1 3 (SpVecTree.leaf [[(18, -1), (24, 1), (62, -1), (68, 1), (94, 1), (106, -1)]]) (SpVecTree.leaf [[(8, -1), (34, 1), (44, 1), (52, -1), (78, 1), (96, -1)], [(0, 1), (10, -1), (18, -1), (20, 1), (38, -1), (40, 1), (58, -1), (60, 1), (78, -1), (80, 1), (98, -1), (100, 1)]])))) (SpVecTree.node 3 7 (SpVecTree.node 2 3 (SpVecTree.leaf [[(2, 1), (16, -1), (22, 1), (32, -1), (36, -1), (42, 1), (56, -1), (62, 1), (76, -1), (82, 1), (96, -1), (102, 1)], [(6, 1), (12, -1), (26, 1), (32, -1), (46, 1), (52, -1), (66, 1), (72, -1), (76, -1), (86, 1), (92, -1), (106, 1)]]) (SpVecTree.leaf [[(8, 1), (10, -1), (28, 1), (30, -1), (48, 1), (50, -1), (68, 1), (70, -1), (88, 1), (90, -1), (98, -1), (108, 1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(6, -1), (12, 1), (26, -1), (32, 1), (46, -1), (52, 1), (66, -1), (72, 1), (76, 1), (86, -1), (92, 1), (106, -1)], [(2, -1), (16, 1), (22, -1), (32, 1), (36, 1), (42, -1), (56, 1), (62, -1), (76, 1), (82, -1), (96, 1), (102, -1)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(0, -1), (10, 1), (18, 1), (20, -1), (38, 1), (40, -1), (58, 1), (60, -1), (78, 1), (80, -1), (98, 1), (100, -1)]]) (SpVecTree.leaf [[(8, -1), (10, 1), (28, -1), (30, 1), (48, -1), (50, 1), (68, -1), (70, 1), (88, -1), (90, 1), (98, 1), (108, -1)]])))))))
def G_q44_d220 : List (List (Nat × Int)) := GT_q44_d220.toList
def sc_tree_q44_d220 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(33, -1)]], []), ([[(64, 1)]], []), ([[(64, -1)]], []), ([[(33, 1)]], []), ([[(32, -1)]], []), ([[(65, -1)]], []), ([[(65, 1)]], []), ([[(32, 1)]], [])]) (SCChunkTree.leaf [([[(66, -1)]], []), ([[(66, 1)]], []), ([[(9, -1)]], []), ([[(30, -1)]], []), ([[(26, -1)]], []), ([[(43, 1)]], []), ([[(25, 1)]], []), ([[(25, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(43, -1)]], []), ([[(26, 1)]], []), ([[(30, 1)]], []), ([[(9, 1)]], []), ([[(8, -1)]], []), ([[(31, -1)]], []), ([[(29, 1)]], []), ([[(43, -1), (54, 1)]], [])]) (SCChunkTree.leaf [([[(53, -1)]], []), ([[(53, 1)]], []), ([[(43, 1), (54, -1)]], []), ([[(29, -1)]], []), ([[(31, 1)]], []), ([[(8, 1)]], []), ([[(68, -1)]], []), ([[(68, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (6, 1), (13, 1), (17, 1), (20, -1), (27, -1), (35, -1), (36, 1), (37, -1), (39, 1)], [(41, 1), (42, -1)]], [[(1, -1), (3, 1), (7, 1), (17, -1), (23, 1), (25, 1), (33, -1), (39, -1), (47, 1), (53, 1), (59, -1), (61, -1), (63, -1), (67, 1), (77, -1), (79, -1), (83, -1), (91, 1), (97, 1), (99, 1)]])]) (SCChunkTree.leaf [([[(36, 1)]], []), ([[(35, -1)]], []), ([[(5, 1), (7, -1), (16, 1), (18, 1), (34, 1), (35, 1)]], []), ([[(6, 1), (17, 1), (35, -1), (37, -1), (39, 1), (41, 1)]], []), ([[(5, -1), (7, 1), (16, -1), (18, -1), (34, -1), (35, -1)]], []), ([[(35, 1)]], []), ([[(36, -1)]], []), ([[(6, -1), (17, -1), (35, 1), (37, 1), (39, -1), (41, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1), (6, -1), (13, -1), (17, -1), (20, 1), (27, 1), (35, 1), (36, -1), (37, 1), (39, -1)], [(41, -1), (42, 1)]], [[(1, 1), (3, -1), (7, -1), (17, 1), (23, -1), (25, -1), (33, 1), (39, 1), (47, -1), (53, -1), (59, 1), (61, 1), (63, 1), (67, -1), (77, 1), (79, 1), (83, 1), (91, -1), (97, -1), (99, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(5, 1), (6, 1), (57, -1)]], []), ([[(1, 1), (2, 1), (13, -1), (14, 1), (58, 1)]], []), ([[(1, -1), (2, -1), (13, 1), (14, -1), (58, -1)]], []), ([[(5, -1), (6, -1), (57, 1)]], []), ([[(1, -1)]], []), ([[(5, -1)]], []), ([[(11, -1)]], []), ([[(13, -1)]], [])]) (SCChunkTree.leaf [([[(27, -1)]], []), ([[(39, -1)]], []), ([[(16, 1)]], []), ([[(40, -1)]], []), ([[(38, 1)]], []), ([[(17, 1)]], []), ([[(22, 1)]], []), ([[(20, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(14, -1)]], []), ([[(37, 1)]], []), ([[(18, 1)]], []), ([[(21, 1)]], []), ([[(7, 1)]], []), ([[(6, 1)]], []), ([[(3, 1)]], []), ([[(2, 1)]], [])]) (SCChunkTree.leaf [([[(2, -1)]], []), ([[(3, -1)]], []), ([[(6, -1)]], []), ([[(7, -1)]], []), ([[(21, -1)]], []), ([[(18, -1)]], []), ([[(37, -1)]], []), ([[(14, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(20, -1)]], []), ([[(22, -1)]], []), ([[(17, -1)]], []), ([[(38, -1)]], []), ([[(40, 1)]], []), ([[(16, -1)]], []), ([[(39, 1)]], []), ([[(27, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(13, 1)]], []), ([[(11, 1)]], []), ([[(5, 1)]], []), ([[(1, 1)]], []), ([[(9, 1), (13, 1), (20, -1), (21, -1), (25, 1), (27, -1), (36, 1), (38, 1), (40, 1), (42, -1)]], []), ([[(26, -1), (30, 1), (34, 1)]], [])]) (SCChunkTree.leaf [([[(3, 1), (5, -1), (7, 1), (11, -1), (14, 1), (16, -1), (18, -1), (22, 1), (30, 1), (34, -1)], [(35, -1), (36, 1), (43, -1)]], [[(7, -1), (11, -1), (13, 1), (29, -1), (31, 1), (35, 1), (51, -1), (55, -1), (57, 1), (59, 1), (73, -1), (75, 1), (79, 2), (95, -1), (99, -1), (101, 1)]]), ([[(1, 1), (2, 1), (6, 1), (17, 1), (25, -1), (35, -1), (37, -1), (39, 1), (41, 1), (42, -1)], [(43, -1)]], [[(17, 1), (25, -1), (39, -1), (61, 1), (79, 1), (89, -1), (105, 1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1), (2, -1), (6, -1), (17, -1), (25, 1), (35, 1), (37, 1), (39, -1), (41, -1), (42, 1)], [(43, 1)]], [[(17, -1), (25, 1), (39, 1), (61, -1), (79, -1), (89, 1), (105, -1)]])]) (SCChunkTree.leaf [([[(9, 1), (26, -1), (41, 1)]], []), ([[(26, 1), (30, -1), (34, -1)]], []), ([[(9, -1), (13, -1), (20, 1), (21, 1), (25, -1), (27, 1), (36, -1), (38, -1), (40, -1), (42, 1)]], []), ([[(9, -1), (26, 1), (41, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(3, -1), (5, 1), (7, -1), (11, 1), (14, -1), (16, 1), (18, 1), (22, -1), (30, -1), (34, 1)], [(35, 1), (36, -1), (43, 1)]], [[(7, 1), (11, 1), (13, -1), (29, 1), (31, -1), (35, -1), (51, 1), (55, 1), (57, -1), (59, -1), (73, 1), (75, -1), (79, -2), (95, 1), (99, 1), (101, -1)]]), ([[(2, 1), (3, 1), (5, 1), (14, 1), (16, -1), (18, 1), (20, 1), (22, -1), (37, -1), (40, -1)], [(57, -1), (58, 1)]], [[(3, -1), (5, -1), (11, 1), (15, 1), (27, -1), (31, 1), (35, 1), (37, -1), (41, 1), (47, -1), (51, 1), (55, 1), (57, -1), (61, 1), (63, -1), (67, -1), (73, -1), (75, 1), (77, -1), (81, 1), (83, -1), (95, 1), (101, 1), (105, 1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1), (6, 1), (7, -1), (11, 1), (13, 1), (17, -1), (21, 1), (27, -1), (38, 1), (39, 1)], [(57, -1), (58, -1)]], [[(1, 1), (3, -1), (11, -1), (13, -1), (15, 1), (17, -1), (25, 1), (27, 1), (31, -1), (33, -1), (35, 1), (45, 1), (47, 1), (51, -1), (53, -1), (55, 1), (63, -1), (67, 1), (75, 1), (83, -1), (85, 1), (93, -1), (95, 1), (97, 1)]]), ([[(1, 1), (6, -1), (7, 1), (11, -1), (13, -1), (17, 1), (21, -1), (27, 1), (38, -1), (39, -1)], [(57, 1), (58, 1)]], [[(1, -1), (3, 1), (11, 1), (13, 1), (15, -1), (17, 1), (25, -1), (27, -1), (31, 1), (33, 1), (35, -1), (45, -1), (47, -1), (51, 1), (53, 1), (55, -1), (63, 1), (67, -1), (75, -1), (83, 1), (85, -1), (93, 1), (95, -1), (97, -1)]])]) (SCChunkTree.leaf [([[(2, -1), (3, -1), (5, -1), (14, -1), (16, 1), (18, -1), (20, -1), (22, 1), (37, 1), (40, 1)], [(57, 1), (58, -1)]], [[(3, 1), (5, 1), (11, -1), (15, -1), (27, 1), (31, -1), (35, -1), (37, 1), (41, -1), (47, 1), (51, -1), (55, -1), (57, 1), (61, -1), (63, 1), (67, 1), (73, 1), (75, -1), (77, 1), (81, -1), (83, 1), (95, -1), (101, -1), (105, -1)]])])))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1)]], []), ([[(4, -1)]], []), ([[(10, -1)]], []), ([[(12, -1)]], []), ([[(28, -1)]], []), ([[(56, 1)]], []), ([[(24, 1)]], []), ([[(55, 1)]], [])]) (SCChunkTree.leaf [([[(44, 1)]], []), ([[(49, 1)]], []), ([[(46, 1)]], []), ([[(52, 1)]], []), ([[(15, 1)]], []), ([[(48, 1)]], []), ([[(19, 1)]], []), ([[(23, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(45, -1)]], []), ([[(51, -1)]], []), ([[(47, -1)]], []), ([[(50, -1)]], []), ([[(50, 1)]], []), ([[(47, 1)]], []), ([[(51, 1)]], []), ([[(45, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(23, -1)]], []), ([[(19, -1)]], []), ([[(48, -1)]], []), ([[(15, -1)]], []), ([[(52, -1)]], []), ([[(46, -1)]], []), ([[(49, -1)]], []), ([[(44, -1)]], [])]) (SCChunkTree.leaf [([[(55, -1)]], []), ([[(24, -1)]], []), ([[(56, -1)]], []), ([[(28, 1)]], []), ([[(12, 1)]], []), ([[(10, 1)]], []), ([[(4, 1)]], []), ([[(0, 1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(62, 1)]], []), ([[(60, 1)]], []), ([[(59, 1)]], [])]) (SCChunkTree.leaf [([[(1, 1), (2, 1), (6, 1), (12, -1), (17, 1), (25, -1), (28, 1), (35, -1), (37, -1), (39, 1)], [(41, 1), (42, -1), (50, -1), (52, 1), (53, 1), (54, -1), (63, 1)]], [[(1, -1), (7, 1), (8, 1), (12, -1), (17, -1), (19, 1), (23, 1), (25, 1), (33, -1), (39, -1), (53, 1), (59, -1), (63, -1), (67, 1), (77, -1), (89, -1), (96, 1), (97, 1), (99, 1), (100, -1), (105, 1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(63, 1)]], []), ([[(61, 1)]], []), ([[(4, 1), (19, 1), (24, 1), (26, 1), (29, -1), (30, -1), (31, -1), (34, -1), (45, 1), (60, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, 1), (8, -1), (9, -1), (13, -1), (20, 1), (21, 1), (23, 1), (25, -1), (27, 1), (36, -1)], [(38, -1), (40, -1), (42, 1), (44, -1), (53, 1), (55, 1), (62, 1)]], [[(0, -1), (1, 1), (4, 1), (7, -1), (17, 1), (23, -1), (25, -1), (42, 1), (61, 1), (66, -1), (79, 1), (83, 1), (89, -1), (91, -1), (99, -1), (104, -1), (108, 1)]]), ([[(0, -1), (8, 1), (9, 1), (13, 1), (20, -1), (21, -1), (23, -1), (25, 1), (27, -1), (36, 1)], [(38, 1), (40, 1), (42, -1), (44, 1), (53, -1), (55, -1), (62, -1)]], [[(0, 1), (1, -1), (4, -1), (7, 1), (17, -1), (23, 1), (25, 1), (42, -1), (61, -1), (66, 1), (79, -1), (83, -1), (89, 1), (91, 1), (99, 1), (104, 1), (108, -1)]])]) (SCChunkTree.leaf [([[(61, -1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(3, 1), (5, -1), (7, 1), (10, -1), (11, -1), (14, 1), (15, -1), (16, -1), (18, -1), (22, 1)], [(30, 1), (31, 1), (34, -1), (35, -1), (36, 1), (46, 1), (47, -1), (54, -1), (59, -1)]], [[(5, 1), (6, 1), (7, -1), (11, -1), (31, 1), (35, 1), (36, -1), (37, -1), (51, -1), (55, -1), (57, 1), (72, 1), (75, 1), (81, -1), (93, 1), (95, -1), (101, 1), (102, -1)]])]) (SCChunkTree.leaf [([[(63, -1)]], []), ([[(59, -1)]], []), ([[(8, 1), (9, 1), (26, -1), (29, 1), (41, 1), (48, 1), (49, -1), (51, 1), (56, 1), (61, -1)]], []), ([[(60, -1)]], []), ([[(62, -1)]], []), ([[(8, -1), (9, -1), (26, 1), (29, -1), (41, -1), (48, -1), (49, 1), (51, -1), (56, -1), (61, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(3, -1), (5, 1), (7, -1), (10, 1), (11, 1), (14, -1), (15, 1), (16, 1), (18, 1), (22, -1)], [(30, -1), (31, -1), (34, 1), (35, 1), (36, -1), (46, -1), (47, 1), (54, 1), (59, 1)]], [[(5, -1), (6, -1), (7, 1), (11, 1), (31, -1), (35, -1), (36, 1), (37, 1), (51, 1), (55, 1), (57, -1), (72, -1), (75, -1), (81, 1), (93, -1), (95, 1), (101, -1), (102, 1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(4, -1), (19, -1), (24, -1), (26, -1), (29, 1), (30, 1), (31, 1), (34, 1), (45, -1), (60, -1)]], [])]) (SCChunkTree.leaf [([[(1, -1), (2, -1), (6, -1), (12, 1), (17, -1), (25, 1), (28, -1), (35, 1), (37, 1), (39, -1)], [(41, -1), (42, 1), (50, 1), (52, -1), (53, -1), (54, 1), (63, -1)]], [[(1, 1), (7, -1), (8, -1), (12, 1), (17, 1), (19, -1), (23, -1), (25, -1), (33, 1), (39, 1), (53, -1), (59, 1), (63, 1), (67, -1), (77, 1), (89, 1), (96, -1), (97, -1), (99, -1), (100, 1), (105, -1)]]), ([[(0, -1), (2, 1), (3, 1), (5, 1), (12, 1), (14, 1), (16, -1), (18, 1), (19, 1), (20, 1)], [(22, -1), (24, -1), (37, -1), (40, -1), (46, -1), (47, -1), (48, -1), (51, 1), (52, 1), (55, 1)], [(57, -1), (58, 1), (67, -1)]], [[(0, 1), (1, -1), (3, -1), (5, -1), (8, -1), (11, 1), (15, 1), (17, 1), (27, -1), (35, 1), (37, -1), (40, 1), (47, -1), (55, 1), (61, 1), (68, -1), (73, -1), (75, 1), (95, 1), (100, 1), (101, 1), (103, 1), (105, 1), (108, -1)], [(0, 1), (1, -1), (3, -1), (5, -1), (8, -1), (11, 1), (15, 1), (17, 1), (18, -1), (20, 1), (27, -1), (28, -1), (30, 1), (31, 1), (35, 1), (38, -1), (40, 1), (47, -1), (48, -1), (50, 1), (51, 1), (55, 1), (58, -1), (60, 1), (63, -1), (67, -1), (68, -1), (70, 1), (73, -1), (75, 1), (78, -1), (80, 1), (83, -1), (88, -1), (90, 1), (95, 1), (97, 1), (100, 1), (105, 1), (108, -1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1), (1, -1), (5, 1), (7, -1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1)], [(17, -1), (18, 1), (19, 1), (22, -1), (25, 1), (27, -1), (28, -1), (30, -1), (31, -1), (35, 1)], [(38, 1), (44, 1), (45, 1), (46, -1), (49, -1), (51, 1), (53, -1), (54, 1), (57, -1), (59, 1)], [(60, 1), (61, -1), (62, -1), (63, -1), (66, -1), (67, -1)]], [[(0, 1), (3, -1), (4, -1), (5, -1), (6, -1), (8, -1), (11, 1), (15, 1), (19, 1), (27, 1), (31, -1), (35, 1), (91, 1), (93, -1), (95, 1), (99, 1), (100, 1), (102, 1), (103, 1), (104, 1), (107, -1), (108, -1)], [(0, 1), (3, -1), (4, -1), (5, -1), (6, -1), (8, -1), (12, 1), (14, 1), (15, 1), (35, 1), (39, 1), (40, 1), (53, -1), (55, 1), (57, -1), (68, -1), (75, 1), (79, -1), (83, -1), (89, 1), (91, 1), (93, -1), (94, -1), (95, 1), (96, -1), (100, 1), (102, 1), (104, 1), (108, -1)], [(0, 1), (4, -1), (8, -1), (12, 1), (14, 1), (22, 1), (26, -1), (28, -1), (36, -1), (40, 1), (44, 1), (46, -1), (48, -1), (50, 1), (60, 1), (62, 1), (64, -1), (68, -1), (74, -1), (82, 1), (86, -1), (96, -1), (100, 1), (102, 1), (104, 1), (108, -1)]]), ([[(0, -1), (4, 1), (5, 1), (6, -1), (8, 1), (9, 1), (12, 1), (15, 1), (18, 1), (19, 1)], [(21, -1), (22, -1), (23, -1), (25, 1), (30, -1), (31, -1), (35, 1), (39, -1), (46, -1), (50, 1)], [(51, 1), (53, -1), (54, 1), (56, 1), (58, 1), (59, 1), (60, 1), (61, -1), (62, -1), (63, -1)], [(66, -1), (67, -1)]], [[(0, 1), (1, -1), (2, -1), (4, -1), (8, -1), (11, 2), (17, 1), (19, 1), (23, -1), (27, -1), (36, 1), (40, 1), (55, 1), (68, -1), (72, -1), (73, -1), (97, -1), (99, 1), (100, 1), (103, 1), (104, 1), (106, 1), (108, -1)], [(0, 1), (1, -1), (2, -1), (4, -1), (8, -1), (11, 1), (14, 1), (17, 1), (27, -1), (28, -1), (31, 1), (33, 1), (36, 1), (39, 1), (40, 1), (42, -1), (47, -1), (51, 1), (52, -1), (56, 1), (66, 1), (67, -1), (68, -1), (72, -1), (73, -1), (79, -1), (80, 1), (89, 1), (94, -1), (97, -1), (100, 1), (104, 1), (105, 1), (106, 1), (108, -1)], [(6, 1), (8, -1), (12, -1), (26, 1), (28, -1), (30, 1), (46, 1), (48, -1), (50, 1), (52, -1), (66, 1), (68, -1), (70, 1), (72, -1), (86, 1), (88, -1), (90, 1), (92, -1), (106, 1), (108, -1)]])]) (SCChunkTree.leaf [([[(67, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(0, 1), (4, -1), (5, -1), (6, 1), (8, -1), (9, -1), (12, -1), (15, -1), (18, -1), (19, -1)], [(21, 1), (22, 1), (23, 1), (25, -1), (30, 1), (31, 1), (35, -1), (39, 1), (46, 1), (50, -1)], [(51, -1), (53, 1), (54, -1), (56, -1), (58, -1), (59, -1), (60, -1), (61, 1), (62, 1), (63, 1)], [(66, 1), (67, 1)]], [[(0, -1), (1, 1), (2, 1), (4, 1), (8, 1), (11, -2), (17, -1), (19, -1), (23, 1), (27, 1), (36, -1), (40, -1), (55, -1), (68, 1), (72, 1), (73, 1), (97, 1), (99, -1), (100, -1), (103, -1), (104, -1), (106, -1), (108, 1)], [(0, -1), (1, 1), (2, 1), (4, 1), (8, 1), (11, -1), (14, -1), (17, -1), (27, 1), (28, 1), (31, -1), (33, -1), (36, -1), (39, -1), (40, -1), (42, 1), (47, 1), (51, -1), (52, 1), (56, -1), (66, -1), (67, 1), (68, 1), (72, 1), (73, 1), (79, 1), (80, -1), (89, -1), (94, 1), (97, 1), (100, -1), (104, -1), (105, -1), (106, -1), (108, 1)], [(6, -1), (8, 1), (12, 1), (26, -1), (28, 1), (30, -1), (46, -1), (48, 1), (50, -1), (52, 1), (66, -1), (68, 1), (70, -1), (72, 1), (86, -1), (88, 1), (90, -1), (92, 1), (106, -1), (108, 1)]]), ([[(0, 1), (1, 1), (5, -1), (7, 1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1)], [(17, 1), (18, -1), (19, -1), (22, 1), (25, -1), (27, 1), (28, 1), (30, 1), (31, 1), (35, -1)], [(38, -1), (44, -1), (45, -1), (46, 1), (49, 1), (51, -1), (53, 1), (54, -1), (57, 1), (59, -1)], [(60, -1), (61, 1), (62, 1), (63, 1), (66, 1), (67, 1)]], [[(0, -1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (11, -1), (15, -1), (19, -1), (27, -1), (31, 1), (35, -1), (91, -1), (93, 1), (95, -1), (99, -1), (100, -1), (102, -1), (103, -1), (104, -1), (107, 1), (108, 1)], [(0, -1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (12, -1), (14, -1), (15, -1), (35, -1), (39, -1), (40, -1), (53, 1), (55, -1), (57, 1), (68, 1), (75, -1), (79, 1), (83, 1), (89, -1), (91, -1), (93, 1), (94, 1), (95, -1), (96, 1), (100, -1), (102, -1), (104, -1), (108, 1)], [(0, -1), (4, 1), (8, 1), (12, -1), (14, -1), (22, -1), (26, 1), (28, 1), (36, 1), (40, -1), (44, -1), (46, 1), (48, 1), (50, -1), (60, -1), (62, -1), (64, 1), (68, 1), (74, 1), (82, -1), (86, 1), (96, 1), (100, -1), (102, -1), (104, -1), (108, 1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, 1), (2, -1), (3, -1), (5, -1), (12, -1), (14, -1), (16, 1), (18, -1), (19, -1), (20, -1)], [(22, 1), (24, 1), (37, 1), (40, 1), (46, 1), (47, 1), (48, 1), (51, -1), (52, -1), (55, -1)], [(57, 1), (58, -1), (67, 1)]], [[(0, -1), (1, 1), (3, 1), (5, 1), (8, 1), (11, -1), (15, -1), (17, -1), (27, 1), (35, -1), (37, 1), (40, -1), (47, 1), (55, -1), (61, -1), (68, 1), (73, 1), (75, -1), (95, -1), (100, -1), (101, -1), (103, -1), (105, -1), (108, 1)], [(0, -1), (1, 1), (3, 1), (5, 1), (8, 1), (11, -1), (15, -1), (17, -1), (18, 1), (20, -1), (27, 1), (28, 1), (30, -1), (31, -1), (35, -1), (38, 1), (40, -1), (47, 1), (48, 1), (50, -1), (51, -1), (55, -1), (58, 1), (60, -1), (63, 1), (67, 1), (68, 1), (70, -1), (73, 1), (75, -1), (78, 1), (80, -1), (83, 1), (88, 1), (90, -1), (95, -1), (97, -1), (100, -1), (105, -1), (108, 1)]])]) (SCChunkTree.leaf [([[(67, 1)]], [])])))))))
def su_tree_q44_d220 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(139, 1)]], []), ([[(85, 1)]], []), ([[(66, -1)]], []), ([[(67, -1)]], []), ([[(138, 1)]], []), ([[(84, 1)]], []), ([[(68, -1)]], []), ([[(69, -1)]], [])]) (SCChunkTree.leaf [([[(29, 1)]], []), ([[(19, 1)]], []), ([[(137, 1)]], []), ([[(83, 1)]], []), ([[(136, 1)]], []), ([[(82, 1)]], []), ([[(73, 1)]], []), ([[(127, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(79, -1)]], []), ([[(76, -1)]], []), ([[(71, -1)]], []), ([[(125, -1)]], []), ([[(74, -1)]], []), ([[(70, -1)]], []), ([[(75, -1)]], []), ([[(124, -1)]], [])]) (SCChunkTree.leaf [([[(133, -1)]], []), ([[(19, -1), (40, -1), (41, 1), (70, -1), (77, 1), (78, -1), (85, 1), (93, -1)]], []), ([[(19, 1), (38, 1), (40, -1), (68, 1), (72, -1), (76, 1), (80, -1), (94, 1)]], []), ([[(81, 1)]], []), ([[(135, 1)]], []), ([[(29, -1), (94, 1), (122, -1), (126, 1), (130, -1), (134, 1), (149, -1), (156, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(19, 1), (37, -1), (39, 2), (40, 1), (41, -2), (66, -1), (67, 1), (70, 1), (73, -1), (74, -1)], [(75, 1), (77, -1), (78, 1), (81, 1), (82, -1), (83, 1), (85, -1), (92, -1), (94, 1), (120, -1)], [(121, 1), (122, -1), (123, -1), (124, 1), (125, 1), (126, 1), (127, -1), (128, -1), (129, 1), (130, -1)], [(131, -1), (132, 1), (133, 1), (134, 1), (135, 1), (136, -1), (137, 1), (138, -1), (139, -1), (148, -1)], [(149, -1), (151, -1), (152, -1), (154, 1), (155, 1), (156, -1), (157, -1), (158, -1), (159, 1)]], [[(3, 1), (9, -1), (27, -1), (35, 1), (51, -2), (59, 1), (61, 1), (63, 1), (67, -1), (73, 1), (79, 1), (83, -2), (85, -1), (91, 2), (95, -1), (101, -1), (103, 1), (105, 1), (107, 1)], [(1, 1), (5, 1), (13, -1), (17, 1), (25, -1), (29, -1), (33, -1), (37, -1), (41, -1), (45, 1), (52, 1), (53, 1), (56, -1), (57, -1), (59, 1), (61, 1), (73, 1), (77, -1), (79, 1), (81, -1), (85, -1), (93, 1), (97, 1), (101, -1)], [(1, 1), (5, 1), (13, -1), (17, 1), (25, -1), (26, 1), (28, -1), (29, -1), (30, 1), (33, -1), (36, 1), (37, -1), (38, -1), (40, -1), (41, -1), (42, -1), (45, 1), (46, 1), (48, 1), (50, -1), (52, 1), (56, -1), (58, 1), (59, 1), (60, -1), (62, -1), (66, 1), (68, 1), (70, 1), (72, -1), (78, -1), (79, 1), (80, 1), (82, -1)], [(0, 1), (2, 1), (6, -1), (8, 1), (12, -1), (16, -1), (18, -1), (26, 1), (28, -1), (29, -1), (30, 1), (36, 1), (38, -1), (40, -1), (42, -1), (46, 1), (48, 1), (50, -1), (52, 1), (56, -1), (58, 1), (59, 1), (60, -1), (62, -1), (64, 1), (68, 1), (70, 1), (72, -1), (78, -1), (79, 1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (92, 1), (96, 1), (100, -1), (102, 1), (104, -1), (106, -1)]]), ([[(29, 1), (92, 1), (94, -1), (122, 1), (123, 1), (125, -1), (126, -1), (130, 1), (133, -1), (134, -1)], [(138, 1), (149, 1), (154, -1), (156, 1), (158, 1)]], [[(4, -1), (5, -1), (16, 1), (18, 1), (26, -1), (29, 1), (38, 1), (40, 1), (46, -1), (48, -1), (60, 1), (62, 1), (68, -1), (70, -1), (82, 1), (90, -1), (92, -1), (104, 1)]])]) (SCChunkTree.leaf [([[(7, 1)]], []), ([[(3, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(37, 1), (38, 1), (39, -2), (40, -2), (41, 2), (66, 1), (67, -1), (68, 1), (70, -1), (72, -1)], [(73, 1), (74, 1), (75, -1), (76, 1), (77, 1), (78, -1), (80, -1), (81, -1), (82, 1), (83, -1)], [(85, 1), (120, 1), (121, -1), (122, 1), (123, 1), (124, -1), (125, -1), (126, -1), (127, 1), (128, 1)], [(129, -1), (130, 1), (131, 1), (132, -1), (133, -1), (134, -1), (135, -1), (136, 1), (137, -1), (138, 1)], [(139, 1), (148, 1), (149, 1), (151, 1), (152, 1), (154, -1), (155, -1), (156, 1), (157, 1), (158, 1)], [(159, -1)]], [[(3, -1), (27, 1), (35, -2), (47, -1), (51, 2), (55, -1), (63, -1), (67, 2), (71, 1), (75, 1), (77, 1), (79, -1), (83, 2), (85, 1), (91, -2), (95, 2), (97, -1), (99, 1), (101, 1), (103, -1), (105, -1), (107, -2)], [(3, -1), (13, 1), (17, -1), (25, 1), (33, 1), (41, 1), (45, -1), (53, -1), (57, 1), (61, -1), (73, -1), (77, 1), (79, -1), (85, 1), (97, -1), (99, 1), (101, 1), (105, -1), (107, -1)], [(1, -1), (13, 1), (17, -1), (25, 1), (30, -1), (33, 1), (36, -1), (38, 1), (40, 1), (41, 1), (42, 1), (45, -1), (46, -1), (48, -1), (50, 1), (52, -1), (53, -1), (56, 1), (57, 1), (58, -1), (60, 1), (62, 1), (66, -1), (68, -1), (70, -1), (72, 1), (78, 1), (79, -1), (81, -1), (93, 1), (99, 1)], [(1, -1), (2, -1), (5, 1), (6, 1), (8, -1), (12, 1), (16, 1), (18, 1), (20, 1), (22, -1), (26, -1), (28, 1), (30, -1), (36, -1), (37, -1), (38, 1), (40, 1), (42, 1), (46, -1), (48, -1), (50, 1), (52, -1), (56, 1), (58, -1), (60, 1), (62, 1), (66, -1), (68, -1), (70, -1), (72, 1), (78, 1), (79, -1), (80, -1), (81, -1), (82, 1), (86, 1), (88, -1), (90, -1), (92, -1), (93, 1), (96, -1), (99, 1), (100, 1), (102, -1), (106, 1)], [(5, 1), (8, -1), (34, 1), (37, -1), (44, 1), (52, -1), (78, 1), (79, -1), (81, -1), (93, 1), (96, -1), (99, 1)]]), ([[(37, -2), (38, -1), (39, 2), (40, 2), (41, -2), (66, -1), (67, 1), (68, -1), (69, -1), (70, 1)], [(71, 1), (72, 1), (73, -1), (74, -1), (75, 1), (76, -1), (77, -1), (78, 1), (79, 1), (80, 1)], [(81, 1), (82, -1), (83, 1), (84, -1), (85, -1), (120, -1), (121, 1), (122, -1), (123, -1), (124, 1)], [(125, 1), (126, 1), (127, -1), (128, -1), (129, 1), (130, -1), (131, -1), (132, 1), (133, 1), (134, 1)], [(135, 1), (136, -1), (137, 1), (138, -1), (139, -1), (148, -1), (149, -1), (151, -1), (152, -1), (154, 1)], [(155, 1), (156, -1), (157, -1), (158, -1), (159, 1)]], [[(3, 1), (27, -2), (35, 2), (47, 1), (51, -2), (55, 1), (59, 1), (63, 2), (67, -2), (71, -2), (75, -1), (83, -2), (85, -1), (91, 2), (93, 1), (95, -2), (97, 1), (99, -1), (101, -1), (103, 2), (105, 1), (107, 2)], [(3, 1), (27, -1), (31, 1), (33, -1), (35, 1), (37, -1), (41, -1), (45, 1), (51, -1), (53, 1), (55, -1), (57, -1), (59, 1), (61, 1), (73, 1), (75, 1), (77, -1), (81, -1), (83, -1), (85, -1), (91, 1), (93, 1), (95, -1), (97, 1), (99, -1), (101, -1), (103, 1), (105, 1), (107, 1)], [(1, 1), (5, 1), (11, -1), (13, -1), (17, 1), (25, -1), (31, 1), (33, -1), (37, -1), (41, -1), (42, -1), (45, 1), (46, 1), (48, 1), (50, -1), (52, 1), (53, 1), (55, -1), (56, -1), (57, -1), (58, 1), (59, 1), (60, -1), (61, 1), (62, -1), (66, 1), (73, 1), (75, 1), (77, -1), (81, -1), (99, -1)], [(1, 1), (5, 1), (11, -1), (13, -1), (16, -1), (17, 1), (18, -1), (20, -1), (22, 1), (25, -1), (26, 1), (28, -1), (30, 1), (31, 1), (36, 1), (38, -1), (40, -1), (42, -1), (46, 1), (48, 1), (50, -1), (52, 1), (55, -1), (56, -1), (58, 1), (59, 1), (60, -1), (62, -1), (66, 1), (68, 1), (70, 1), (72, -1), (75, 1), (78, -1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (92, 1), (99, -1)], [(0, 1), (8, 1), (11, -1), (14, 1), (18, -1), (28, -1), (31, 1), (34, -1), (38, -1), (42, -1), (48, 1), (52, 1), (55, -1), (58, 1), (59, 1), (62, -1), (68, 1), (72, -1), (74, -1), (75, 1), (78, -1), (82, -1), (86, -1), (88, 1), (92, 1), (94, 1), (96, 1), (99, -1), (102, 1), (106, -1)]])]) (SCChunkTree.leaf [([[(39, -1)]], []), ([[(72, -1)]], []), ([[(77, -1)]], []), ([[(80, 1)]], []), ([[(78, 1)]], []), ([[(38, 1), (40, -1), (68, 1), (72, -1), (76, 1), (80, -1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(37, 2), (38, 2), (39, -3), (40, -3), (41, 3), (66, 1), (67, -1), (68, 1), (69, 1), (70, -1)], [(71, -1), (72, -1), (73, 1), (74, 2), (75, -1), (76, 1), (77, 1), (78, -1), (79, -1), (80, -1)], [(81, -2), (82, 2), (83, -1), (84, 1), (85, 2), (120, 1), (121, -1), (122, 1), (123, 1), (124, -1)], [(125, -1), (126, -1), (127, 1), (128, 1), (129, -1), (130, 1), (131, 1), (132, -1), (133, -1), (134, -1)], [(135, -1), (136, 1), (137, -1), (138, 1), (139, 1), (148, 1), (149, 1), (151, 1), (152, 1), (154, -1)], [(155, -1), (156, 1), (157, 1), (158, 1), (159, -1)]], [[(3, -2), (7, 1), (11, -1), (23, 1), (27, 2), (31, 1), (35, -3), (47, -2), (51, 3), (55, -2), (63, -3), (67, 3), (71, 2), (75, 2), (79, -1), (83, 3), (85, 1), (91, -3), (93, -1), (95, 3), (97, -1), (99, 1), (101, 1), (103, -2), (105, -1), (107, -3)], [(3, -2), (7, 1), (11, -1), (23, 1), (27, 1), (33, 1), (35, -2), (37, 1), (41, 1), (45, -1), (51, 2), (53, -1), (57, 1), (61, -2), (63, -1), (67, 1), (73, -1), (77, 1), (79, -1), (81, 1), (83, 2), (85, 1), (91, -2), (93, -1), (95, 1), (97, -1), (99, 1), (101, 1), (103, -1), (105, -1), (107, -2)], [(1, -2), (5, -1), (7, 1), (13, 1), (17, -2), (23, 1), (25, 2), (33, 1), (37, 1), (41, 1), (42, 1), (45, -1), (46, -1), (48, -1), (50, 1), (52, -1), (53, -1), (56, 1), (57, 1), (58, -1), (60, 1), (61, -2), (62, 1), (63, -1), (66, -1), (67, 1), (73, -1), (77, 1), (79, -1), (81, 1), (99, 1)], [(1, -2), (5, -1), (7, 1), (13, 1), (16, 1), (17, -2), (18, 1), (20, 1), (22, -1), (23, 1), (25, 2), (26, -1), (28, 1), (30, -1), (36, -1), (38, 1), (40, 1), (42, 1), (46, -1), (48, -1), (50, 1), (52, -1), (56, 1), (58, -1), (60, 1), (61, -1), (62, 1), (63, -1), (66, -1), (67, 1), (68, -1), (70, -1), (72, 1), (78, 1), (79, -1), (80, -1), (82, 1), (86, 1), (88, -1), (90, -1), (92, -1), (99, 1)], [(0, -1), (1, -1), (7, 1), (8, -1), (14, -1), (17, -1), (18, 1), (23, 1), (25, 1), (28, 1), (34, 1), (38, 1), (42, 1), (48, -1), (52, -1), (58, -1), (61, -1), (62, 1), (63, -1), (67, 1), (68, -1), (72, 1), (74, 1), (78, 1), (79, -1), (82, 1), (86, 1), (88, -1), (92, -1), (94, -1), (96, -1), (99, 1), (102, -1), (106, 1)]]), ([[(19, 1), (39, 1), (40, 1), (41, -2), (66, -1), (70, 1), (74, -1), (77, -1), (78, 1), (81, 1)], [(82, -1), (85, -1), (92, -1), (94, 1), (95, 1), (120, -1), (121, 1), (122, -1), (123, -1), (124, 1)], [(125, 1), (126, 1), (127, -1), (128, -1), (129, 1), (130, -1), (131, -1), (132, 1), (133, 1), (134, 1)], [(135, 1), (136, -1), (137, 1), (138, -1), (139, -1), (148, -1), (149, -1), (151, -1), (152, -1), (154, 1)], [(155, 1), (156, -1), (157, -1), (158, -1), (159, 1)]], [[(3, 1), (9, -1), (25, -1), (35, 1), (39, -1), (41, -1), (45, 1), (61, 1), (79, 1), (85, -1), (91, 1), (105, 1), (107, 1)], [(1, 1), (5, 1), (13, -1), (17, 1), (25, -1), (33, -1), (37, -1), (39, -1), (41, -1), (42, -1), (45, 1), (46, 1), (48, 1), (50, -1), (52, 1), (53, 1), (56, -1), (57, -1), (58, 1), (60, -1), (61, 1), (62, -1), (66, 1), (69, 1), (73, 1), (77, -1), (79, 1), (81, -1)], [(1, 1), (5, 1), (13, -1), (16, -1), (17, 1), (18, -1), (20, -1), (22, 1), (25, -1), (26, 1), (28, -1), (30, 1), (36, 1), (38, -1), (39, -1), (40, -1), (42, -1), (46, 1), (48, 1), (50, -1), (52, 1), (56, -1), (58, 1), (60, -1), (62, -1), (66, 1), (68, 1), (69, 1), (70, 1), (72, -1), (78, -1), (79, 1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (92, 1)], [(0, 1), (8, 1), (14, 1), (18, -1), (28, -1), (34, -1), (38, -1), (39, -1), (42, -1), (48, 1), (52, 1), (58, 1), (62, -1), (68, 1), (69, 1), (72, -1), (74, -1), (78, -1), (79, 1), (82, -1), (86, -1), (88, 1), (92, 1), (94, 1), (96, 1), (102, 1), (106, -1)]])]) (SCChunkTree.leaf [([[(131, -1)]], []), ([[(123, 1)]], []), ([[(129, -1)]], []), ([[(121, 1)]], []), ([[(126, -1)]], []), ([[(130, -1)]], []), ([[(120, 1)]], []), ([[(122, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(128, -1)]], []), ([[(29, 1), (93, -1), (124, 1), (131, -1), (132, 1), (139, -1), (148, -1), (155, 1)]], [])]) (SCChunkTree.leaf [([[(19, 1), (29, 1), (39, 1), (40, 1), (41, -2), (66, -1), (70, 1), (74, -1), (77, -1), (78, 1)], [(81, 1), (82, -1), (85, -1), (120, -1), (124, 1), (128, -1), (131, -1), (132, 1), (135, 1), (136, -1)], [(139, -1), (148, -1), (151, -1), (155, 1), (159, 1)]], [[(3, 1), (4, -1), (35, 1), (39, -1), (41, -1), (45, 1), (51, -1), (61, 1), (79, 1), (83, -1), (85, -1), (91, 1), (104, 1), (105, 1), (107, 1)], [(1, 1), (4, -1), (8, 1), (12, -1), (20, -1), (22, 1), (30, 1), (39, -1), (42, -1), (52, 1), (56, -1), (66, 1), (78, -1), (79, 1), (86, -1), (88, 1), (96, 1), (100, -1), (104, 1)]])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(132, -1)]], []), ([[(134, -1)]], []), ([[(45, 1), (68, -1), (84, 1)]], [])]) (SCChunkTree.leaf [([[(45, 1), (66, 1), (67, 1), (68, -1), (71, 1), (72, -1), (73, -1), (74, 1), (75, -1), (78, 1)], [(79, -1), (121, 1), (122, -1), (125, 1), (126, -1), (128, 1), (129, -1), (132, 1), (133, -1), (136, -1)], [(139, 1), (166, -1), (167, 1)]], [[(11, -1), (27, 1), (31, -1), (41, -1), (47, 1), (51, -1), (57, 1), (61, -1), (67, 1), (71, 1), (73, 1), (75, 1), (77, 1), (81, -1), (97, 1), (101, -1), (105, -1)], [(8, 1), (11, -1), (17, -1), (18, 1), (20, -1), (27, 1), (28, 1), (30, -1), (31, -1), (38, 1), (40, -1), (47, 1), (48, 1), (50, -1), (51, -1), (58, 1), (60, -1), (67, 1), (68, 1), (70, -1), (73, 1), (78, 1), (80, -1), (88, 1), (90, -1), (100, -1), (105, -1)]]), ([[(45, 2), (66, 1), (67, 1), (68, -1), (69, -1), (70, 1), (71, 1), (72, -1), (73, -1), (74, 1)], [(75, -1), (76, -1), (77, 1), (78, 1), (79, -1), (80, -1), (81, 1), (82, -1), (83, -1), (84, 1)], [(85, 1), (120, 1), (121, 1), (122, -1), (123, -1), (124, 1), (125, 1), (126, -1), (127, -1), (128, 1)], [(129, -1), (130, -1), (131, 1), (132, 1), (133, -1), (134, -1), (135, 1), (136, -1), (137, -1), (138, 1)], [(139, 1), (152, -1), (164, 1), (165, -1), (166, -1), (167, 1)]], [[(3, -1), (11, -1), (27, 1), (35, 1), (55, 1), (61, -1), (63, -1), (71, 1), (73, 1), (75, 2), (77, 1), (81, -1), (83, -2), (85, -1), (93, 1), (95, 1), (97, 1), (101, -1), (103, -2), (105, -1)], [(3, -1), (5, -1), (13, 1), (17, 1), (25, -1), (33, 1), (37, 1), (41, -1), (45, -1), (53, 1), (57, 1), (61, -1), (73, 1), (77, 1), (81, -1), (85, -1), (93, 1), (97, 1), (101, -1), (105, -1), (107, -1)], [(1, -1), (5, -1), (13, 1), (17, 1), (25, -1), (30, -1), (33, 1), (36, 1), (37, 1), (38, 1), (40, -1), (41, -1), (42, -1), (45, -1), (46, 1), (48, 1), (50, -1), (52, -1), (53, 1), (56, 1), (57, 1), (58, 1), (60, -1), (62, -1), (66, 1), (68, 1), (70, -1), (72, -1), (78, 1)], [(1, -1), (2, -1), (6, 1), (8, 1), (12, -1), (16, 1), (18, 1), (20, -1), (22, -1), (26, 1), (28, 1), (30, -1), (36, 1), (38, 1), (40, -1), (42, -1), (46, 1), (48, 1), (50, -1), (52, -1), (56, 1), (58, 1), (60, -1), (62, -1), (66, 1), (68, 1), (70, -1), (72, -1), (78, 1), (80, -1), (82, -1), (86, 1), (88, 1), (90, -1), (92, -1), (96, 1), (100, -1), (102, -1), (106, 1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(154, -1)]], []), ([[(149, -1)]], []), ([[(155, -1)]], []), ([[(151, -1)]], []), ([[(2, -1)]], []), ([[(6, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(37, 1), (38, 1), (39, -1), (40, -1), (41, 1), (45, 1), (66, 1), (72, -1), (74, 1), (75, -1)], [(77, 1), (79, -1), (80, -1), (83, -1), (84, 1), (85, 1), (120, 1), (126, -1), (128, 1), (129, -1)], [(131, 1), (133, -1), (134, -1), (137, -1), (138, 1), (139, 1), (148, 1), (149, 1), (151, 1), (154, -1)], [(157, 1), (164, 1), (166, -1)]], [[(3, -1), (11, -1), (27, 1), (57, 1), (61, -1), (63, -1), (67, 1), (71, 1), (75, 2), (77, 1), (91, -1), (95, 1), (103, -1), (105, -1), (107, -1)], [(1, -1), (5, -1), (13, 1), (28, 1), (30, -1), (33, 1), (37, 1), (38, 1), (45, -1), (52, -1), (56, 1), (70, -1), (78, 1), (80, -1)], [(0, -1), (6, 1), (12, -1), (14, -1), (18, 1), (20, -1), (26, 1), (28, 1), (38, 1), (40, -1), (46, 1), (52, -1), (60, -1), (66, 1), (74, 1), (78, 1), (80, -1), (86, 1), (92, -1), (100, -1), (102, -1), (106, 1)]])]) (SCChunkTree.leaf [([[(167, 1)]], []), ([[(31, 1)]], [])]))))))
def tree_q44_d220 : SpFarkasTree := (SpFarkasTree.branch 68 (-1) (SpFarkasTree.branch 54 (-1) (SpFarkasTree.leaf 2 [(4, -2), (14, 2), (19, -1), (22, 2), (24, -2), (33, 2), (34, 2), (38, -2), (39, -1), (44, -2), (45, 2), (47, -2), (52, -2), (54, 2), (56, -2), (59, -1), (61, -2), (63, 2), (64, -2), (66, -2), (69, -2), (71, -2), (72, -2), (73, 2), (75, 2), (77, -2), (78, 2), (79, 1), (84, -2), (85, 2), (92, -2), (94, 2), (99, 1), (104, -2)] [(54, 4), (68, 22)] []) (SpFarkasTree.leaf 6 [(3, 2), (4, -6), (5, 2), (7, 2), (11, 4), (13, 2), (14, 6), (15, -2), (19, 3), (20, -4), (23, 4), (24, -6), (25, -6), (27, 2), (34, 6), (39, 3), (41, -4), (44, -6), (51, -2), (54, 6), (55, 2), (58, -4), (59, 3), (62, 2), (64, -6), (66, -4), (69, 6), (74, 6), (79, -3), (83, -4), (84, -6), (85, 4), (93, -2), (94, 6), (96, 6), (99, -3), (101, 4), (102, -2), (103, -2), (104, -6), (106, -2), (107, -2)] [(68, 72)] [(54, 6)])) (SpFarkasTree.branch 54 (-1) (SpFarkasTree.leaf 2 [(3, -1), (4, 2), (14, -2), (18, -2), (19, -1), (22, 1), (24, 2), (31, 2), (34, -2), (37, -2), (38, 1), (39, -1), (44, 2), (45, 1), (47, -1), (52, -1), (53, 1), (54, -2), (59, -1), (61, -1), (62, 2), (63, 1), (64, 2), (66, -1), (69, -2), (71, -2), (72, -2), (73, 2), (74, -2), (77, 1), (78, 1), (79, 1), (82, -1), (84, 2), (85, 1), (93, -2), (94, -2), (99, 1), (104, 2), (105, -1), (107, 1)] [(54, 2)] [(68, 24)]) (SpFarkasTree.leaf 6 [(4, 6), (5, 2), (8, -2), (11, 4), (12, 6), (14, -6), (15, -4), (19, 3), (20, -4), (22, -6), (23, 4), (24, 6), (31, -2), (33, -4), (34, -6), (38, 4), (39, 3), (41, -4), (44, 6), (45, -6), (47, 6), (50, -2), (52, 2), (54, -6), (56, 2), (57, 2), (58, -6), (59, 3), (61, 6), (62, 2), (63, -6), (64, 6), (66, 2), (67, -4), (69, 6), (77, 4), (78, -6), (79, -3), (80, -2), (84, 6), (85, -2), (92, 4), (93, -2), (94, -6), (96, 6), (99, -3), (100, -2), (101, 4), (103, -2), (104, 6), (106, -2)] [] [(54, 12), (68, 66)])))
theorem target_q44_d220_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q44_d220.length →
      l1Norm (vecSub (toDenseK 109 xi_q44_d220) (matVecLeftK 109 coeffs (G_q44_d220.map (toDenseK 109)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d220.length ∧
      l1Norm (vecSub (toDenseK 109 xi_q44_d220) (matVecLeftK 109 coeffs (G_q44_d220.map (toDenseK 109)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q44_d220.length ∧
      vecSub (scaleVec 2 (toDenseK 109 xi_q44_d220)) (matVecLeftK 109 coeffs (G_q44_d220.map (toDenseK 109))) = zeroVec 109) ∧
    (∀ (z : List Int), z.length = H_q44_d220.length →
      ∃ (coeffs : List Int), coeffs.length = G_q44_d220.length ∧
        matVecLeftK 109 z (H_q44_d220.map (toDenseK 109)) =
        matVecLeftK 109 coeffs (G_q44_d220.map (toDenseK 109))) := by
  have hwH : HT_q44_d220.wellSized = true := by decide
  have hwG : GT_q44_d220.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q44_d220 sc_tree_q44_d220 GT_q44_d220 = true := by decide
    have hsc := checkSCTree_sound HT_q44_d220 hwH sc_tree_q44_d220 GT_q44_d220 hsc_ok
    have hft : checkSpTree 109 H_q44_d220 xi_q44_d220 6 tree_q44_d220 = true := by decide
    exact sp_gens_farkas_lower_bound 109 H_q44_d220 _ G_q44_d220 xi_q44_d220 6 tree_q44_d220 hsc hft
  · have hw := sp_witness_upper_bound_splitT 109 GT_q44_d220 hwG [[(19, 1), (38, 1), (40, -1), (68, 1), (72, -1), (76, 1), (80, -1), (93, -1), (94, 1), (95, 1)], [(121, 1), (124, 1), (127, -1), (129, 1), (131, -1), (132, 1), (137, 1), (139, -1), (148, -1), (152, -1)], [(155, 1), (157, -1)]] [[(1, 1), (9, -1), (13, -1), (29, 1), (41, -1), (45, 1), (49, -1), (57, -1), (59, 1), (69, 1), (73, 1), (85, -1), (89, 1), (99, 1), (101, -1)], [(0, 1), (9, -1), (28, -1), (29, 1), (34, -1), (42, -1), (49, -1), (58, 1), (59, 1), (64, 1), (69, 1), (72, -1), (86, -1), (88, 1), (89, 1), (94, 1), (99, 1), (102, 1), (104, -1)]] rem_q44_d220 xi_q44_d220 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q44_d220 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 109 GT_q44_d220 hwG [[(19, 1), (29, -1), (31, -1), (37, 1), (38, 1), (39, -1), (40, -2), (41, 1), (67, -1), (68, 1)], [(70, -1), (72, -1), (73, 1), (75, -1), (76, 1), (77, 1), (78, -1), (80, -1), (83, -1), (85, 1)], [(93, -2), (94, 2), (95, 2), (121, 1), (122, -1), (124, 1), (126, 1), (127, -1), (129, 1), (130, -1)], [(131, -1), (132, 1), (134, 1), (137, 1), (139, -1), (148, -1), (149, -1), (152, -1), (155, 1), (156, -1)], [(157, -1)]] [[(3, -1), (4, 2), (9, -2), (14, -1), (23, 1), (24, 1), (27, 1), (31, 1), (34, -1), (35, -1), (44, 1), (47, -1), (51, 1), (54, -2), (55, -1), (63, -2), (64, 1), (67, 2), (71, 1), (74, -1), (75, 1), (83, 1), (84, 1), (91, -1), (94, -1), (95, 1), (97, -1), (99, 2), (101, 1), (103, -1), (107, -2)], [(1, -1), (4, 2), (9, -2), (13, 1), (14, -1), (24, 1), (33, 1), (34, -1), (41, 1), (44, 1), (45, -1), (53, -1), (54, -2), (57, 1), (64, 1), (73, -1), (74, -1), (77, 1), (84, 1), (85, 1), (94, -1), (97, -1), (99, 2), (101, 1)], [(1, 1), (4, 2), (9, -2), (13, -1), (14, -1), (24, 1), (26, 1), (28, -1), (29, 2), (33, -1), (34, -1), (36, 1), (38, -1), (41, -1), (42, -1), (44, 1), (45, 1), (48, 1), (49, -2), (50, -1), (54, -2), (58, 1), (60, -1), (64, 1), (66, 1), (69, 2), (70, 1), (72, -1), (74, -1), (80, 1), (82, -1), (84, 1), (89, 2), (94, -1), (99, 2)], [(4, 2), (9, -2), (14, -1), (24, 2), (28, -1), (29, 2), (34, -2), (49, -2), (54, -2), (58, 1), (64, 2), (69, 2), (72, -1), (74, -1), (89, 2), (99, 2), (102, 1)]] xi_q44_d220 (by decide)
  · have hsu_ok : checkSCTree GT_q44_d220 su_tree_q44_d220 HT_q44_d220 = true := by decide
    have hsu := checkSCTree_sound GT_q44_d220 hwG su_tree_q44_d220 HT_q44_d220 hsu_ok
    exact checkSparseGens_basis_sound 109 G_q44_d220 _ H_q44_d220 hsu

/-! Target q=51, d=51 (K=25, opt_ell=10) -/
def xi_q51_d51 : List (Nat × Int) := [(0, 1), (1, -1), (7, -1), (9, 1), (12, 1), (13, -1), (16, -1), (17, 1), (21, 1), (22, -1)]
def rem_q51_d51 : List (Nat × Int) := [(0, 1), (3, 1), (4, -1), (7, -1), (9, 1), (10, -1), (13, -1), (16, -1), (18, 1), (20, 1)]
def HT_q51_d51 : SpVecTree := (SpVecTree.node 8 9 (SpVecTree.leaf [[(2, 1), (8, -1), (13, -1), (19, 1)], [(0, 1), (2, -1), (15, -1), (17, 1)], [(3, 1), (11, -1), (12, -1), (20, 1)], [(4, 1), (11, -1), (14, -1), (21, 1)], [(5, 1), (10, -1), (17, -1), (22, 1)], [(1, 1), (5, -1), (14, -1), (18, 1)], [(7, 1), (8, -1), (23, -1), (24, 1)], [(6, -1), (9, 1), (20, 1), (23, -1)]]) (SpVecTree.leaf [[(0, 1), (1, -1), (3, 1), (4, -1), (6, 1), (7, -1), (9, 1), (10, -1), (12, 1), (13, -1), (15, 1), (16, -2), (18, 1), (19, -1), (21, 1), (22, -1), (24, 1)]]))
def H_q51_d51 : List (List (Nat × Int)) := HT_q51_d51.toList
def GT_q51_d51 : SpVecTree := (SpVecTree.node 8 18 (SpVecTree.leaf [[(0, 1), (2, -1), (15, -1), (17, 1)], [(1, 1), (5, -1), (14, -1), (18, 1)], [(3, 1), (11, -1), (12, -1), (20, 1)], [(4, 1), (11, -1), (14, -1), (21, 1)], [(6, 1), (9, -1), (20, -1), (23, 1)], [(7, 1), (8, -1), (23, -1), (24, 1)], [(6, -1), (9, 1), (20, 1), (23, -1)], [(5, -1), (10, 1), (17, 1), (22, -1)]]) (SpVecTree.node 8 10 (SpVecTree.leaf [[(3, -1), (11, 1), (12, 1), (20, -1)], [(2, -1), (8, 1), (13, 1), (19, -1)], [(0, -1), (2, 1), (15, 1), (17, -1)], [(2, 1), (8, -1), (13, -1), (19, 1)], [(5, 1), (10, -1), (17, -1), (22, 1)], [(7, -1), (8, 1), (23, 1), (24, -1)], [(4, -1), (11, 1), (14, 1), (21, -1)], [(1, -1), (5, 1), (14, 1), (18, -1)]]) (SpVecTree.leaf [[(0, 1), (1, -1), (3, 1), (4, -1), (6, 1), (7, -1), (9, 1), (10, -1), (12, 1), (13, -1), (15, 1), (16, -2), (18, 1), (19, -1), (21, 1), (22, -1), (24, 1)], [(0, -1), (1, 1), (3, -1), (4, 1), (6, -1), (7, 1), (9, -1), (10, 1), (12, -1), (13, 1), (15, -1), (16, 2), (18, -1), (19, 1), (21, -1), (22, 1), (24, -1)]])))
def G_q51_d51 : List (List (Nat × Int)) := GT_q51_d51.toList
def sc_tree_q51_d51 : SCChunkTree := (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1)]], []), ([[(5, 1)]], []), ([[(2, 1)]], []), ([[(3, 1)]], []), ([[(7, -1)]], []), ([[(6, 1)]], []), ([[(7, 1)]], []), ([[(4, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(2, -1)]], []), ([[(0, -1)]], []), ([[(1, -1)]], []), ([[(0, 1)]], []), ([[(4, 1)]], []), ([[(6, -1)]], []), ([[(3, -1)]], []), ([[(5, -1)]], [])]) (SCChunkTree.leaf [([[(8, 1)]], []), ([[(8, -1)]], [])])))
def su_tree_q51_d51 : SCChunkTree := (SCChunkTree.node (SCChunkTree.leaf [([[(11, 1)]], []), ([[(10, -1)]], []), ([[(8, -1)]], []), ([[(14, -1)]], []), ([[(12, 1)]], []), ([[(15, -1)]], []), ([[(13, -1)]], []), ([[(6, 1)]], [])]) (SCChunkTree.leaf [([[(17, -1)]], [])]))
def tree_q51_d51 : SpFarkasTree := (SpFarkasTree.branch 8 0 (SpFarkasTree.branch 7 0 (SpFarkasTree.leaf 1 [(0, 1), (1, -1), (2, 1), (3, 1), (4, -1), (5, 1), (7, -1), (8, 1), (9, 1), (10, -1), (11, 1), (12, 1), (13, -1), (14, -1), (15, 1), (16, -1), (17, 1), (18, 1), (19, -1), (20, 1), (21, 1), (22, -1), (23, -1), (24, 1)] [(7, 3), (8, 17)] []) (SpFarkasTree.leaf 1 [(0, 1), (1, -1), (2, -1), (3, 1), (4, -1), (5, -1), (6, 1), (7, -1), (8, -1), (10, -1), (11, -1), (12, 1), (13, -1), (14, 1), (15, 1), (16, -1), (17, -1), (18, 1), (19, -1), (20, -1), (21, 1), (22, -1), (23, 1), (24, 1)] [(8, 17)] [(7, 3)])) (SpFarkasTree.branch 7 0 (SpFarkasTree.leaf 1 [(0, -1), (1, 1), (2, 1), (3, -1), (4, 1), (5, 1), (6, -1), (7, 1), (8, 1), (10, 1), (11, 1), (12, -1), (13, 1), (14, -1), (15, -1), (16, 1), (17, 1), (18, -1), (19, 1), (20, 1), (21, -1), (22, 1), (23, -1), (24, -1)] [(7, 3)] [(8, 17)]) (SpFarkasTree.leaf 1 [(0, -1), (1, 1), (2, -1), (3, -1), (4, 1), (5, -1), (7, 1), (8, -1), (9, -1), (10, 1), (11, -1), (12, -1), (13, 1), (14, 1), (15, -1), (16, 1), (17, -1), (18, -1), (19, 1), (20, -1), (21, -1), (22, 1), (23, 1), (24, -1)] [] [(7, 3), (8, 17)])))
theorem target_q51_d51_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q51_d51.length →
      l1Norm (vecSub (toDenseK 25 xi_q51_d51) (matVecLeftK 25 coeffs (G_q51_d51.map (toDenseK 25)))) ≥ 10) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q51_d51.length ∧
      l1Norm (vecSub (toDenseK 25 xi_q51_d51) (matVecLeftK 25 coeffs (G_q51_d51.map (toDenseK 25)))) = 10) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q51_d51.length ∧
      vecSub (scaleVec 2 (toDenseK 25 xi_q51_d51)) (matVecLeftK 25 coeffs (G_q51_d51.map (toDenseK 25))) = zeroVec 25) ∧
    (∀ (z : List Int), z.length = H_q51_d51.length →
      ∃ (coeffs : List Int), coeffs.length = G_q51_d51.length ∧
        matVecLeftK 25 z (H_q51_d51.map (toDenseK 25)) =
        matVecLeftK 25 coeffs (G_q51_d51.map (toDenseK 25))) := by
  have hwH : HT_q51_d51.wellSized = true := by decide
  have hwG : GT_q51_d51.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q51_d51 sc_tree_q51_d51 GT_q51_d51 = true := by decide
    have hsc := checkSCTree_sound HT_q51_d51 hwH sc_tree_q51_d51 GT_q51_d51 hsc_ok
    have hft : checkSpTree 25 H_q51_d51 xi_q51_d51 9 tree_q51_d51 = true := by decide
    exact sp_gens_farkas_lower_bound 25 H_q51_d51 _ G_q51_d51 xi_q51_d51 9 tree_q51_d51 hsc hft
  · have hw := sp_witness_upper_bound_splitT 25 GT_q51_d51 hwG [[(6, 1), (10, -1), (11, 1), (13, 1), (17, -1)]] [] rem_q51_d51 xi_q51_d51 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q51_d51 = 10 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 25 GT_q51_d51 hwG [[(6, 1), (8, 1), (10, -1), (11, 1), (12, -1), (13, 1), (14, -1), (15, 1), (17, -1)]] [] xi_q51_d51 (by decide)
  · have hsu_ok : checkSCTree GT_q51_d51 su_tree_q51_d51 HT_q51_d51 = true := by decide
    have hsu := checkSCTree_sound GT_q51_d51 hwG su_tree_q51_d51 HT_q51_d51 hsu_ok
    exact checkSparseGens_basis_sound 25 G_q51_d51 _ H_q51_d51 hsu

/-! Target q=51, d=102 (K=50, opt_ell=7) -/
def xi_q51_d102 : List (Nat × Int) := [(1, 1), (3, -1), (15, -1), (19, 1), (25, 1), (27, -1), (33, -1), (35, 1), (43, 1), (45, -1)]
def rem_q51_d102 : List (Nat × Int) := [(5, -1), (6, -1), (22, 1), (26, 1), (33, 1), (34, 1), (46, 1)]
def HT_q51_d102 : SpVecTree := (SpVecTree.node 16 34 (SpVecTree.node 10 16 (SpVecTree.node 5 10 (SpVecTree.leaf [[(0, -1), (1, 1), (49, 1)], [(1, -1), (3, 1), (48, 1)], [(3, -1), (7, 1), (46, 1)], [(7, -1), (15, 1), (42, 1)], [(15, -1), (31, 1), (34, 1)]]) (SpVecTree.node 2 5 (SpVecTree.leaf [[(2, -1), (5, 1), (47, 1)], [(5, -1), (11, 1), (44, 1)]]) (SpVecTree.leaf [[(1, -1), (5, 1), (31, 1), (35, -1)], [(18, 1), (31, -1), (37, -1)], [(15, -1), (17, 1), (47, 1), (49, -1)]]))) (SpVecTree.node 2 6 (SpVecTree.node 1 2 (SpVecTree.leaf [[(3, -1), (11, 1), (29, 1), (37, -1)]]) (SpVecTree.leaf [[(14, 1), (18, -1), (44, -1), (48, 1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(20, 1), (29, -1), (41, -1)], [(8, 1), (17, -1), (41, -1)]]) (SpVecTree.leaf [[(23, -1), (26, 1), (47, 1)], [(11, -1), (23, 1), (38, 1)]])))) (SpVecTree.node 10 18 (SpVecTree.node 5 10 (SpVecTree.leaf [[(13, 1), (19, -1), (41, -1), (47, 1)], [(6, -1), (13, 1), (43, 1)], [(9, 1), (23, -1), (29, -1), (43, 1)], [(6, 1), (20, -1), (26, -1), (40, 1)], [(7, -1), (23, 1), (25, 1), (41, -1)]]) (SpVecTree.node 1 5 (SpVecTree.leaf [[(7, -1), (24, 1), (26, 1), (41, -1), (47, 1), (49, -1)]]) (SpVecTree.leaf [[(7, -1), (12, 1), (23, 1), (37, -1), (41, -1)], [(17, -1), (32, 1), (35, 1)], [(4, -1), (9, 1), (45, 1)], [(11, -1), (21, 1), (35, 1), (45, -1)]]))) (SpVecTree.node 5 8 (SpVecTree.node 1 5 (SpVecTree.leaf [[(4, -1), (28, 1), (29, 1), (35, 1), (38, -1)]]) (SpVecTree.leaf [[(13, -1), (27, 1), (36, 1)], [(22, 1), (27, -1), (45, -1)], [(5, 1), (17, -1), (27, -1), (39, 1)], [(2, -1), (8, 1), (30, 1), (36, -1)]])) (SpVecTree.node 2 3 (SpVecTree.leaf [[(0, -1), (2, 1), (10, 1), (27, -1), (34, -1), (44, 1), (45, -1)], [(0, -1), (4, 1), (16, 1), (18, -1), (19, -1), (23, 1), (28, 1), (36, -1), (39, 1), (41, -1), (42, -1), (46, 1)]]) (SpVecTree.leaf [[(16, -1), (33, 2)]])))))
def H_q51_d102 : List (List (Nat × Int)) := HT_q51_d102.toList
def GT_q51_d102 : SpVecTree := (SpVecTree.node 36 86 (SpVecTree.node 24 36 (SpVecTree.node 8 24 (SpVecTree.leaf [[(16, 1), (33, -2)], [(16, -1), (33, 2)], [(2, 1), (5, -1), (47, -1)], [(8, 1), (17, -1), (41, -1)], [(14, 1), (29, -1), (35, -1)], [(20, 1), (29, -1), (41, -1)], [(23, -1), (26, 1), (47, 1)], [(17, -1), (32, 1), (35, 1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(11, -1), (23, 1), (38, 1)], [(5, -1), (11, 1), (44, 1)], [(5, 1), (11, -1), (44, -1)], [(11, 1), (23, -1), (38, -1)], [(17, 1), (32, -1), (35, -1)], [(23, 1), (26, -1), (47, -1)], [(20, -1), (29, 1), (41, 1)], [(14, -1), (29, 1), (35, 1)]]) (SpVecTree.leaf [[(8, -1), (17, 1), (41, 1)], [(2, -1), (5, 1), (47, 1)], [(1, 1), (5, -1), (31, -1), (35, 1)], [(3, 1), (11, -1), (29, -1), (37, 1)], [(7, 1), (23, -1), (25, -1), (41, 1)], [(9, 1), (23, -1), (29, -1), (43, 1)], [(13, 1), (19, -1), (41, -1), (47, 1)], [(15, 1), (17, -1), (47, -1), (49, 1)]]))) (SpVecTree.node 8 12 (SpVecTree.leaf [[(13, -1), (19, 1), (41, 1), (47, -1)], [(11, -1), (21, 1), (35, 1), (45, -1)], [(7, -1), (23, 1), (25, 1), (41, -1)], [(5, -1), (17, 1), (27, 1), (39, -1)], [(1, -1), (5, 1), (31, 1), (35, -1)], [(5, 1), (17, -1), (27, -1), (39, 1)], [(11, 1), (21, -1), (35, -1), (45, 1)], [(15, -1), (17, 1), (47, 1), (49, -1)]]) (SpVecTree.node 2 4 (SpVecTree.leaf [[(9, -1), (23, 1), (29, 1), (43, -1)], [(3, -1), (11, 1), (29, 1), (37, -1)]]) (SpVecTree.leaf [[(1, 1), (3, -1), (7, 1), (9, -1), (13, 1), (15, -1), (19, 1), (21, -1), (25, 1), (27, -1), (31, 1), (33, -2), (37, 1), (39, -1), (43, 1), (45, -1), (49, 1)], [(1, -1), (3, 1), (7, -1), (9, 1), (13, -1), (15, 1), (19, -1), (21, 1), (25, -1), (27, 1), (31, -1), (33, 2), (37, -1), (39, 1), (43, -1), (45, 1), (49, -1)]])))) (SpVecTree.node 24 50 (SpVecTree.node 8 24 (SpVecTree.leaf [[(0, 1), (1, -1), (49, -1)], [(4, 1), (9, -1), (45, -1)], [(6, 1), (13, -1), (43, -1)], [(10, 1), (21, -1), (39, -1)], [(12, 1), (25, -1), (37, -1)], [(18, 1), (31, -1), (37, -1)], [(22, 1), (27, -1), (45, -1)], [(24, 1), (25, -1), (49, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(21, -1), (28, 1), (43, 1)], [(19, -1), (30, 1), (39, 1)], [(15, -1), (31, 1), (34, 1)], [(13, -1), (27, 1), (36, 1)], [(9, -1), (19, 1), (40, 1)], [(7, -1), (15, 1), (42, 1)], [(3, -1), (7, 1), (46, 1)], [(1, -1), (3, 1), (48, 1)]]) (SpVecTree.leaf [[(1, 1), (3, -1), (48, -1)], [(3, 1), (7, -1), (46, -1)], [(7, 1), (15, -1), (42, -1)], [(9, 1), (19, -1), (40, -1)], [(13, 1), (27, -1), (36, -1)], [(15, 1), (31, -1), (34, -1)], [(19, 1), (30, -1), (39, -1)], [(21, 1), (28, -1), (43, -1)]]))) (SpVecTree.node 16 26 (SpVecTree.node 8 16 (SpVecTree.leaf [[(24, -1), (25, 1), (49, 1)], [(22, -1), (27, 1), (45, 1)], [(18, -1), (31, 1), (37, 1)], [(12, -1), (25, 1), (37, 1)], [(10, -1), (21, 1), (39, 1)], [(6, -1), (13, 1), (43, 1)], [(4, -1), (9, 1), (45, 1)], [(0, -1), (1, 1), (49, 1)]]) (SpVecTree.leaf [[(0, 1), (2, -1), (32, -1), (34, 1)], [(4, 1), (14, -1), (28, -1), (38, 1)], [(6, 1), (20, -1), (26, -1), (40, 1)], [(10, 1), (22, -1), (32, -1), (44, 1)], [(12, 1), (20, -1), (38, -1), (46, 1)], [(14, -1), (18, 1), (44, 1), (48, -1)], [(10, -1), (22, 1), (32, 1), (44, -1)], [(8, -1), (24, 1), (26, 1), (42, -1)]])) (SpVecTree.node 8 10 (SpVecTree.leaf [[(4, -1), (14, 1), (28, 1), (38, -1)], [(2, -1), (8, 1), (30, 1), (36, -1)], [(2, 1), (8, -1), (30, -1), (36, 1)], [(8, 1), (24, -1), (26, -1), (42, 1)], [(14, 1), (18, -1), (44, -1), (48, 1)], [(12, -1), (20, 1), (38, 1), (46, -1)], [(6, -1), (20, 1), (26, 1), (40, -1)], [(0, -1), (2, 1), (32, 1), (34, -1)]]) (SpVecTree.leaf [[(0, 1), (4, -1), (6, 1), (10, -1), (12, 1), (16, -2), (18, 1), (22, -1), (24, 1), (28, -1), (30, 1), (34, -1), (36, 1), (40, -1), (42, 1), (46, -1), (48, 1)], [(0, -1), (4, 1), (6, -1), (10, 1), (12, -1), (16, 2), (18, -1), (22, 1), (24, -1), (28, 1), (30, -1), (34, 1), (36, -1), (40, 1), (42, -1), (46, 1), (48, -1)]])))))
def G_q51_d102 : List (List (Nat × Int)) := GT_q51_d102.toList
def sc_tree_q51_d102 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(33, -1)]], []), ([[(33, 1)]], []), ([[(5, -1)]], []), ([[(13, 1)]], []), ([[(1, -1), (6, 1), (7, 1), (8, 1), (10, -1), (11, 1)]], []), ([[(12, 1)]], []), ([[(14, 1)]], []), ([[(23, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(15, 1)]], []), ([[(6, 1)]], []), ([[(6, -1)]], []), ([[(15, -1)]], []), ([[(23, -1)]], []), ([[(14, -1)]], []), ([[(12, -1)]], []), ([[(1, 1), (6, -1), (7, -1), (8, -1), (10, 1), (11, -1)]], [])]) (SCChunkTree.leaf [([[(13, -1)]], []), ([[(5, 1)]], []), ([[(7, -1)]], []), ([[(10, -1)]], []), ([[(20, -1)]], []), ([[(18, 1)]], []), ([[(16, 1)]], []), ([[(9, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(16, -1)]], []), ([[(25, 1)]], []), ([[(20, 1)]], []), ([[(29, -1)]], []), ([[(7, 1)]], []), ([[(29, 1)]], []), ([[(25, -1)]], []), ([[(9, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(18, -1)]], []), ([[(10, 1)]], [])]) (SCChunkTree.leaf [([[(0, 1), (2, 1), (3, -1), (8, -1), (15, 1), (18, 1), (20, 1), (24, -2), (25, -1), (26, 1)], [(27, -1), (32, -1), (33, -1)]], [[(0, -1), (1, 1), (3, -1), (4, 1), (7, 1), (9, -1), (15, -1), (18, -1), (21, -1), (23, 1), (25, 1), (28, 1), (31, 1), (37, 1), (41, -1), (42, -1), (43, 1), (45, -1), (46, 1), (49, 1)]]), ([[(0, -1), (2, -1), (3, 1), (8, 1), (15, -1), (18, -1), (20, -1), (24, 2), (25, 1), (26, -1)], [(27, 1), (32, 1), (33, 1)]], [[(0, 1), (1, -1), (3, 1), (4, -1), (7, -1), (9, 1), (15, 1), (18, 1), (21, 1), (23, -1), (25, -1), (28, -1), (31, -1), (37, -1), (41, 1), (42, 1), (43, -1), (45, 1), (46, -1), (49, -1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1)]], []), ([[(24, -1)]], []), ([[(17, -1)]], []), ([[(0, -1), (4, 1), (5, 1), (6, -1), (7, -1), (9, -1), (25, -1), (29, -1), (31, 1)]], []), ([[(20, -1), (22, 1)]], []), ([[(8, 1)]], []), ([[(28, 1)]], []), ([[(14, -1), (20, -1), (21, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(15, 1), (18, 1), (24, -1), (25, -1), (26, 1)]], []), ([[(5, -1), (13, -1), (16, 1), (27, 1), (29, 1), (30, 1)]], []), ([[(4, 1)]], []), ([[(27, 1)]], []), ([[(12, 1), (14, 1), (16, -1), (17, 1), (18, -1), (19, 1)]], []), ([[(3, 1)]], []), ([[(2, 1)]], []), ([[(1, 1)]], [])]) (SCChunkTree.leaf [([[(1, -1)]], []), ([[(2, -1)]], []), ([[(3, -1)]], []), ([[(12, -1), (14, -1), (16, 1), (17, -1), (18, 1), (19, -1)]], []), ([[(27, -1)]], []), ([[(4, -1)]], []), ([[(5, 1), (13, 1), (16, -1), (27, -1), (29, -1), (30, -1)]], []), ([[(15, -1), (18, -1), (24, 1), (25, 1), (26, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(14, 1), (20, 1), (21, -1)]], []), ([[(28, -1)]], []), ([[(8, -1)]], []), ([[(20, 1), (22, -1)]], []), ([[(0, 1), (4, -1), (5, -1), (6, 1), (7, 1), (9, 1), (25, 1), (29, 1), (31, -1)]], []), ([[(17, 1)]], []), ([[(24, 1)]], []), ([[(0, 1)]], [])]) (SCChunkTree.leaf [([[(0, -1), (4, 1), (5, 1), (7, -1), (9, -1), (23, -1)]], []), ([[(1, 1), (6, -1), (7, -1), (8, -1), (10, 1), (11, -1), (26, -1)]], []), ([[(19, 1)]], []), ([[(0, -1), (4, 1), (5, 1), (7, -1), (9, -1), (23, -1), (28, -1), (31, 1)]], []), ([[(2, 1), (10, -1), (12, -1), (15, -1), (22, 1)]], []), ([[(11, -1)]], []), ([[(0, 1), (4, -1), (5, -1), (7, 1), (9, 1), (23, 1), (28, 1), (31, -1)]], []), ([[(3, -1), (9, -1), (13, -1), (21, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1), (6, 1), (7, 1), (8, 1), (10, -1), (11, 1), (26, 1)]], []), ([[(30, 1)]], []), ([[(30, -1)]], []), ([[(3, 1), (9, 1), (13, 1), (21, -1)]], []), ([[(11, 1)]], []), ([[(2, -1), (10, 1), (12, 1), (15, 1), (22, -1)]], []), ([[(19, -1)]], []), ([[(0, 1), (4, -1), (5, -1), (7, 1), (9, 1), (23, 1)]], [])]) (SCChunkTree.leaf [([[(0, 2), (1, 1), (2, 1), (3, -1), (4, -2), (5, -2), (6, 1), (7, 1), (8, -1), (9, 1)], [(12, -1), (13, -1), (14, -2), (15, 1), (16, 2), (17, -2), (18, 2), (19, -1), (21, 1), (22, 1)], [(24, -2), (26, 1), (28, -1), (29, 2), (30, 1), (31, -1), (32, -2)]], [[(0, -2), (2, 2), (5, -2), (7, 2), (11, 1), (17, 1), (18, -1), (34, -2), (35, -1), (37, 1), (42, -1), (44, 1), (46, 1), (47, -1), (48, 1), (49, 1)], [(0, -2), (2, 2), (5, -2), (6, 1), (8, -1), (9, 2), (12, 1), (17, 2), (18, -1), (19, -2), (23, 2), (24, 1), (29, -1), (34, -2), (35, -1), (38, 1), (40, -1), (41, -2), (42, -1), (44, 1), (46, 1), (48, 1)]]), ([[(0, -2), (1, -1), (2, -1), (3, 1), (4, 2), (5, 2), (6, -1), (7, -1), (8, 1), (9, -1)], [(12, 1), (13, 1), (14, 2), (15, -1), (16, -2), (17, 2), (18, -2), (19, 1), (21, -1), (22, -1)], [(24, 2), (26, -1), (28, 1), (29, -2), (30, -1), (31, 1), (32, 2)]], [[(0, 2), (2, -2), (5, 2), (7, -2), (11, -1), (17, -1), (18, 1), (34, 2), (35, 1), (37, -1), (42, 1), (44, -1), (46, -1), (47, 1), (48, -1), (49, -1)], [(0, 2), (2, -2), (5, 2), (6, -1), (8, 1), (9, -2), (12, -1), (17, -2), (18, 1), (19, 2), (23, -2), (24, -1), (29, 1), (34, 2), (35, 1), (38, -1), (40, 1), (41, 2), (42, 1), (44, -1), (46, -1), (48, -1)]])])))))
def su_tree_q51_d102 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(67, 1)]], []), ([[(52, -1)]], []), ([[(53, -1)]], []), ([[(54, -1)]], []), ([[(57, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(17, -1), (29, 2), (31, 2), (52, -1), (53, -1), (54, -1), (55, 1), (56, -1), (57, 1), (58, 1)], [(59, 1), (60, 1), (61, 1), (62, 1), (63, -1), (64, -1), (65, 1), (66, -1), (67, 1), (74, 1)], [(76, 1), (78, -1), (79, -1), (80, -1), (81, 1), (82, -1), (83, -1)]], [[(1, -1), (2, 1), (5, 1), (9, 1), (13, -1), (27, -1), (30, -1), (31, -1), (34, -1), (36, 1), (39, 1), (40, -1), (42, 1), (46, 1), (47, 1), (48, 1), (49, -2)], [(0, -1), (2, 1), (4, 1), (5, 1), (6, -1), (12, 1), (18, -1), (24, -1), (28, -1), (30, -1), (32, 1), (34, -1), (36, 1), (40, -1), (42, 1), (44, -1), (46, 1), (47, 1), (48, 1)]]), ([[(17, 1), (28, -1), (29, -1), (30, 1), (31, -1), (57, -1), (61, -1), (64, 1), (67, -1), (74, -1)], [(83, 1)]], [[(0, 1), (2, -1), (5, -1), (11, 1), (32, -1), (34, 1), (44, 1)]])]) (SCChunkTree.leaf [([[(28, 1)]], []), ([[(62, -1)]], []), ([[(31, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(17, 2), (29, -2), (31, -2), (33, 1), (52, 1), (53, 1), (54, 1), (55, -1), (56, 1), (57, -1)], [(58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, 1), (64, 1), (65, -1), (66, 1), (67, -1)], [(74, -1), (76, -1), (78, 1), (79, 1), (80, 1), (81, -1), (82, 1), (83, 1)]], [[(1, 1), (2, -2), (3, -1), (9, -1), (11, 1), (13, 1), (19, 1), (27, 1), (29, 1), (31, 1), (34, 1), (36, -1), (37, -1), (39, -2), (40, 1), (42, -1), (46, -1), (48, -1), (49, 2)], [(0, 1), (2, -2), (3, -1), (4, -1), (6, 1), (10, -1), (11, 1), (12, -1), (18, 1), (22, 1), (24, 1), (28, 1), (29, 1), (30, 1), (34, 1), (36, -1), (37, -1), (40, 1), (42, -1), (46, -1), (48, -1)]])]) (SCChunkTree.leaf [([[(80, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(17, -1), (26, 1), (29, 1), (31, 1), (32, -1), (52, -1), (53, -1), (57, 1), (59, 1), (61, 1)], [(62, 1), (63, -1), (64, -1), (66, -1), (67, 1), (74, 1), (76, 1), (80, -1), (81, 1), (83, -1)]], [[(1, -1), (2, 1), (9, 1), (21, 1), (22, -1), (25, 1), (28, -1), (29, -1), (31, -1), (34, -1), (39, 1), (41, -1), (45, 1), (46, 1), (48, 1), (49, -1)]]), ([[(17, 1), (24, -1), (29, -1), (31, -2), (52, 1), (53, 1), (54, 1), (55, -1), (57, -1), (59, -1)], [(60, -1), (61, -1), (62, -1), (63, 1), (64, 1), (65, -1), (66, 1), (67, -1), (74, -1), (76, -1)], [(79, 1), (80, 1), (81, -1), (82, 1), (83, 1)]], [[(1, 1), (2, -1), (9, -1), (13, 1), (17, -1), (21, -1), (27, 1), (28, 1), (31, 1), (34, 1), (39, -1), (40, 1), (41, -1), (42, -1), (43, 1), (46, -1), (48, -1), (49, 2)], [(0, 1), (2, -1), (6, 1), (12, -1), (14, -1), (17, -1), (18, 1), (24, 1), (32, -1), (34, 1), (38, 1), (40, 1), (41, -1), (42, -1), (44, 1), (46, -1), (48, -1)]])]) (SCChunkTree.leaf [([[(17, 1), (24, -1), (26, -1), (29, -1), (31, -1), (52, 1), (53, 1), (55, -1), (57, -1), (59, -1)], [(61, -1), (62, -1), (63, 1), (64, 1), (65, -1), (66, 1), (67, -1), (74, -1), (76, -1), (80, 1)], [(81, -1), (82, 1), (83, 1)]], [[(1, 1), (2, -1), (9, -1), (13, 1), (21, -1), (23, -1), (25, -1), (27, 1), (28, 1), (31, 1), (34, 1), (39, -1), (40, 1), (43, 1), (46, -1), (47, 1), (48, -1), (49, 1)], [(0, 1), (2, -1), (6, 1), (12, -1), (23, -1), (32, -1), (34, 1), (38, 1), (40, 1), (46, -1), (47, 1)]]), ([[(17, -1), (29, 1), (31, 1), (32, 1), (33, -1), (53, -1), (54, -1), (55, 1), (56, -1), (58, 1)], [(60, 1), (63, -1), (65, 1), (78, -1), (79, -1), (81, 1), (82, -1)]], [[(2, 1), (11, -1), (13, -1), (23, 1), (30, -1), (36, 1), (37, 1), (40, -1), (42, 1), (43, -1), (46, 1), (49, -1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(24, -1)]], []), ([[(65, 1)]], []), ([[(32, -1)]], []), ([[(82, -1)]], []), ([[(26, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(17, 1), (24, -1), (29, -1), (31, -1), (52, 1), (53, 1), (55, -1), (57, -1), (59, -1), (60, -1)], [(61, -1), (62, -1), (63, 1), (64, 1), (65, -1), (66, 1), (67, -1), (74, -1), (76, -1), (80, 1)], [(81, -1), (82, 1), (83, 1)]], [[(1, 1), (2, -1), (7, -1), (9, -1), (13, 1), (21, -1), (24, 1), (25, -1), (27, 1), (28, 1), (31, 1), (34, 1), (39, -1), (40, 1), (41, -1), (43, 1), (46, -1), (47, 1), (48, -1)], [(0, 1), (2, -1), (6, 1), (7, -1), (12, -1), (24, 1), (32, -1), (34, 1), (38, 1), (40, 1), (41, -1), (46, -1), (47, 1), (49, -1)]])]) (SCChunkTree.leaf [([[(26, 1), (63, -1)]], []), ([[(17, 1), (28, -1), (31, -1), (57, -1), (67, -1), (83, 1)]], []), ([[(66, 1)]], []), ([[(30, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(17, 1), (29, -1), (30, -1), (31, -1), (33, 1), (53, 1), (54, 1), (55, -1), (56, 1), (58, -1)], [(59, -1), (60, -1), (63, 1), (65, -1), (66, 1), (78, 1), (79, 1), (81, -1), (82, 1)]], [[(2, -1), (9, -1), (13, 1), (21, 1), (29, 1), (30, 1), (35, 1), (36, -1), (37, -1), (40, 1), (42, -1), (45, -1), (46, -1), (49, 1)]])]) (SCChunkTree.leaf [([[(56, -1)]], []), ([[(61, -1)]], []), ([[(29, 1)]], []), ([[(78, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(17, 2), (29, -2), (31, -2), (52, 1), (53, 1), (54, 1), (55, -1), (56, 1), (57, -1), (58, -1)], [(59, -1), (60, -1), (61, -2), (62, -1), (63, 1), (64, 1), (65, -1), (66, 1), (67, -1), (74, -2)], [(76, -1), (78, 1), (79, 1), (80, 1), (81, -1), (82, 1), (83, 2)]], [[(1, 1), (2, -2), (9, -1), (13, 1), (27, 1), (30, 1), (31, 1), (34, 1), (36, -1), (39, -1), (40, 1), (42, -1), (46, -1), (48, -1), (49, 2)], [(0, 1), (2, -2), (4, -1), (6, 1), (10, 1), (12, -1), (18, 1), (24, 1), (27, -1), (28, 1), (30, 1), (32, -2), (34, 1), (36, -1), (40, 1), (42, -1), (44, 2), (45, -1), (46, -1), (48, -1)]]), ([[(1, 1), (17, 2), (26, 1), (29, -2), (31, -2), (35, -1), (53, 1), (54, 1), (56, 1), (58, -2)], [(59, -1), (60, -2), (62, -1), (64, 2), (65, -2), (66, 1), (67, -1), (74, -1), (76, -1), (78, 1)], [(79, 1), (80, 1), (81, -1), (82, 1), (83, 1), (85, 1)]], [[(1, 1), (2, -2), (9, -1), (13, 2), (16, -1), (19, -1), (21, -1), (23, 1), (25, 2), (30, 2), (31, 1), (36, -1), (37, 1), (39, -1), (41, -1), (42, -1), (43, 1), (45, -1), (46, -1), (49, 3)], [(0, 1), (2, -1), (6, 2), (8, -1), (10, -1), (14, -1), (16, -1), (18, 1), (19, -1), (22, -1), (23, 1), (24, 2), (30, 1), (32, -1), (38, 1), (39, 1), (41, -1), (42, -1), (44, 1), (46, -1)]])]) (SCChunkTree.leaf [([[(1, -1), (35, 2), (52, 1), (53, -1), (54, 1), (55, -1), (56, 1), (57, -1), (58, 1), (59, -1)], [(60, 1), (61, -1), (62, 1), (63, 1), (64, -1), (65, 1), (66, -1), (67, 1), (85, -1)]], [[(1, -1), (9, 1), (13, -1), (16, 1), (21, 1), (25, -2), (27, 1), (28, 1), (30, -1), (31, -1), (33, 2), (34, 1), (36, -1), (37, -2), (39, 1), (40, 1), (42, -1), (43, -1), (45, 2), (46, 1), (48, -1), (49, -2)]])])))))
def tree_q51_d102 : SpFarkasTree := (SpFarkasTree.branch 33 (-1) (SpFarkasTree.branch 32 (-1) (SpFarkasTree.branch 30 0 (SpFarkasTree.branch 31 (-1) (SpFarkasTree.branch 23 0 (SpFarkasTree.branch 22 0 (SpFarkasTree.leaf 3 [(0, -3), (1, -3), (2, 3), (4, 3), (5, 1), (6, -3), (7, -3), (8, -1), (9, 1), (10, 3), (11, -2), (12, 3), (13, -3), (14, 3), (16, 3), (17, -2), (18, -3), (19, -2), (20, 1), (21, -3), (22, 2), (23, 1), (24, -3), (25, -3), (26, -1), (28, -3), (30, 3), (31, -1), (32, 3), (33, 3), (34, 1), (35, 3), (36, -3), (37, -2), (38, -3), (39, -3), (40, 3), (41, 1), (42, -3), (44, 3), (45, 2), (46, 3), (47, 2), (48, -3)] [(22, 8), (23, 8), (30, 2), (31, 9), (32, 17), (33, 3)] []) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (5, 2), (6, -2), (7, -1), (10, 2), (12, -2), (13, -1), (14, 2), (15, 1), (16, 2), (17, -1), (19, -2), (20, 2), (21, -1), (22, 1), (23, -2), (25, 2), (26, -2), (27, 1), (29, 1), (30, 2), (31, -1), (32, 2), (33, 2), (34, 2), (35, 1), (36, -2), (37, 1), (38, 2), (39, -2), (40, 2), (41, 1), (42, -2), (43, -1), (44, 2), (46, 1), (49, -2)] [(23, 4), (30, 2), (31, 5), (32, 6), (33, 2)] [(22, 5)])) (SpFarkasTree.leaf 1 [(0, -1), (2, -1), (3, 1), (6, -1), (10, 1), (11, -1), (12, -1), (13, -1), (14, 1), (15, 1), (16, 1), (17, 1), (18, -1), (19, -1), (21, -1), (23, -1), (24, -1), (28, -1), (29, 1), (30, 1), (32, -1), (33, 1), (34, 1), (36, -1), (37, -1), (39, 1), (40, 1), (41, -1), (42, -1), (44, 1), (46, 1), (47, -1), (48, -1), (49, -1)] [(30, 3), (31, 1), (32, 7), (33, 1)] [(23, 2)])) (SpFarkasTree.branch 29 0 (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, 2), (4, 2), (5, 2), (6, -2), (8, -1), (10, -2), (11, 1), (12, -1), (13, -2), (14, 1), (15, 1), (16, 2), (17, -1), (18, -2), (19, -2), (21, 2), (22, 2), (24, -2), (28, 2), (30, 2), (31, -1), (32, -2), (33, 2), (34, 2), (35, 1), (36, -2), (37, -1), (38, 1), (39, 2), (40, 2), (42, -1), (44, 1), (45, 2), (46, 2), (48, -2), (49, -2)] [(29, 5), (30, 1), (32, 19), (33, 2)] [(31, 1)]) (SpFarkasTree.branch 28 (-1) (SpFarkasTree.branch 22 0 (SpFarkasTree.branch 23 (-1) (SpFarkasTree.leaf 1 [(0, -1), (2, 1), (3, 1), (6, -1), (9, 1), (10, -1), (11, 1), (12, 1), (14, -1), (15, 1), (16, 1), (17, -1), (18, -1), (22, 1), (23, 1), (24, -1), (28, 1), (29, -1), (30, 1), (32, 1), (33, 1), (34, 1), (37, -1), (39, -1), (40, 1), (41, 1), (42, -1), (43, -1), (44, -1), (45, -1), (46, 1), (47, 1), (48, -1), (49, -1)] [(22, 2), (23, 2), (28, 2), (32, 5), (33, 1)] []) (SpFarkasTree.leaf 2 [(2, -2), (3, 2), (4, 1), (5, -2), (6, -2), (8, 1), (9, 1), (10, -2), (12, 2), (13, -2), (14, -2), (15, 2), (16, 2), (17, 2), (18, -2), (19, -1), (20, -1), (21, 2), (22, 2), (23, 1), (24, -2), (25, -2), (26, 1), (27, -2), (28, 2), (30, 2), (32, -2), (33, 2), (34, 2), (35, -2), (37, -2), (38, -1), (40, 2), (41, -1), (42, -2), (44, -2), (46, 2), (48, -2)] [(22, 6), (28, 4), (30, 5), (32, 14), (33, 2)] [(23, 6), (29, 2), (31, 6)])) (SpFarkasTree.leaf 1 [(0, -1), (1, -1), (2, -1), (4, 1), (5, -1), (6, -1), (8, 1), (10, -1), (12, -1), (13, -1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, -1), (20, 1), (21, 1), (22, 1), (23, -1), (24, 1), (25, 1), (26, -1), (28, 1), (29, 1), (30, 1), (32, 1), (33, 1), (34, 1), (36, -1), (37, 1), (38, 1), (40, 1), (42, -1), (44, -1), (45, 1), (48, -1)] [(30, 4), (32, 5), (33, 1)] [(22, 3), (29, 2), (31, 4)])) (SpFarkasTree.branch 27 (-1) (SpFarkasTree.leaf 2 [(0, -2), (1, -1), (2, -2), (3, 1), (4, 2), (5, -1), (6, -2), (8, 1), (10, -2), (12, -2), (13, -2), (15, 2), (16, 2), (17, 2), (18, -1), (19, -2), (20, -1), (21, 2), (22, -2), (24, -2), (25, -1), (26, 1), (27, 2), (28, 2), (30, 2), (32, 2), (33, 2), (34, 2), (37, -1), (40, 2), (41, -1), (42, -2), (44, -1), (45, 2), (46, 1), (47, -1), (48, -2), (49, -1)] [(27, 4), (30, 5), (32, 15), (33, 2)] [(28, 6), (29, 5), (31, 9)]) (SpFarkasTree.branch 26 0 (SpFarkasTree.leaf 1 [(0, -1), (2, -1), (3, 1), (6, 1), (8, 1), (10, -1), (11, -1), (12, -1), (14, 1), (15, 1), (16, 1), (17, 1), (18, -1), (19, -1), (20, 1), (21, -1), (22, -1), (24, -1), (26, 1), (28, 1), (29, 1), (30, 1), (32, 1), (33, 1), (34, 1), (36, -1), (37, -1), (38, -1), (40, 1), (42, -1), (43, 1), (44, 1), (46, 1), (47, -1), (48, -1), (49, -1)] [(26, 3), (30, 4), (32, 8), (33, 1)] [(27, 1), (28, 1), (29, 1), (31, 1)]) (SpFarkasTree.leaf 2 [(0, -2), (2, -2), (3, 2), (4, 2), (5, -1), (8, 2), (9, 2), (10, -2), (11, 1), (12, -2), (13, 2), (14, -2), (15, 2), (16, 2), (17, 1), (18, -2), (21, 2), (22, -2), (23, 1), (24, -2), (26, 2), (29, -1), (30, 2), (32, 2), (33, 2), (34, 2), (35, -1), (36, -2), (37, -2), (40, 2), (41, 1), (42, -2), (43, -2), (44, -2), (46, 2), (47, -1), (48, -2), (49, -2)] [(30, 8), (32, 14), (33, 2)] [(26, 4), (27, 4), (28, 2), (29, 2), (31, 6)])))))) (SpFarkasTree.branch 26 0 (SpFarkasTree.leaf 1 [(0, -1), (2, 1), (3, 1), (4, 1), (8, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, 1), (15, 1), (16, 1), (17, -1), (18, -1), (20, 1), (22, 1), (24, -1), (26, -1), (28, 1), (29, 1), (30, -1), (32, -1), (33, 1), (34, 1), (36, -1), (37, -1), (38, -1), (39, -1), (42, -1), (43, 1), (44, 1), (45, 1), (46, 1), (47, 1), (48, -1), (49, -1)] [(26, 2), (32, 7), (33, 1)] [(30, 2)]) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, 2), (4, 2), (6, -2), (8, -2), (9, 1), (11, 1), (12, -2), (14, -1), (15, 2), (16, 2), (17, -2), (18, -2), (19, 2), (20, -1), (21, 2), (22, 1), (24, -2), (26, -2), (29, -1), (30, -2), (32, -2), (33, 2), (34, 2), (37, -2), (38, 1), (39, -2), (40, -1), (42, -2), (43, -2), (44, -1), (45, 1), (46, 2), (47, 2), (48, -2), (49, -2)] [(32, 8), (33, 2)] [(26, 4), (30, 6)]))) (SpFarkasTree.branch 31 0 (SpFarkasTree.branch 30 (-1) (SpFarkasTree.leaf 1 [(0, 1), (2, -1), (3, -1), (4, -1), (6, 1), (8, 1), (9, -1), (10, 1), (12, 1), (15, -1), (16, -1), (17, 1), (18, 1), (19, -1), (24, 1), (26, 1), (28, -1), (30, 1), (32, 1), (33, 1), (34, -1), (37, 1), (39, 1), (42, 1), (43, 1), (46, -1), (47, -1), (48, 1), (49, 1)] [(30, 3), (33, 3)] [(32, 5)]) (SpFarkasTree.leaf 2 [(0, 2), (2, 2), (3, -2), (4, -2), (5, 1), (6, 2), (10, 2), (11, 1), (12, 2), (13, 2), (15, -2), (16, -2), (17, -1), (18, 2), (19, 2), (21, -2), (22, -2), (23, 1), (24, 2), (28, -2), (29, -1), (30, -2), (32, -2), (33, 2), (34, -2), (35, 1), (36, 2), (37, 2), (39, -2), (40, -2), (41, 1), (42, 2), (45, -2), (46, -2), (47, 1), (48, 2), (49, 2)] [(31, 6), (33, 6)] [(30, 6), (32, 20)])) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (2, -1), (4, -1), (5, -1), (6, 1), (7, 1), (9, -1), (10, -1), (12, 1), (14, -1), (16, -1), (18, 1), (21, 1), (24, 1), (25, 1), (30, -1), (31, 1), (32, 1), (33, 1), (34, -1), (35, -1), (39, 1), (40, -1), (42, 1), (43, 1), (44, -1), (46, -1), (48, 1)] [(33, 3)] [(31, 3), (32, 5)]))) (SpFarkasTree.branch 32 (-1) (SpFarkasTree.branch 30 0 (SpFarkasTree.branch 31 (-1) (SpFarkasTree.leaf 1 [(0, -1), (2, 1), (3, 1), (4, 1), (5, 1), (6, -1), (9, 1), (10, 1), (12, -1), (14, 1), (15, 1), (16, 1), (18, -1), (21, -1), (24, -1), (30, 1), (32, -1), (33, -1), (34, 1), (35, 1), (37, -1), (39, -1), (40, 1), (42, -1), (43, -1), (44, 1), (46, 1), (48, -1), (49, -1)] [(31, 3), (32, 5)] [(33, 3)]) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (2, -2), (4, 2), (5, -1), (6, -2), (7, -2), (10, -2), (11, -1), (12, -2), (13, -2), (16, 2), (17, 1), (18, -2), (19, -2), (21, 2), (22, 2), (23, -1), (24, -2), (25, -2), (28, 2), (29, 1), (30, 2), (31, -2), (32, 2), (33, -2), (34, 2), (35, -1), (36, -2), (39, 2), (40, 2), (41, -1), (42, -2), (45, 2), (46, 2), (47, -1), (48, -2)] [(30, 6), (32, 20)] [(31, 6), (33, 6)])) (SpFarkasTree.leaf 1 [(0, -1), (1, -1), (2, 1), (4, 1), (7, -1), (8, -1), (12, -1), (16, 1), (17, -1), (18, -1), (19, 1), (21, 1), (22, 1), (24, -1), (25, -1), (26, -1), (28, 1), (30, -1), (31, -1), (32, -1), (33, -1), (34, 1), (39, -1), (40, -1), (42, -1), (45, 1), (46, 1), (47, 1), (48, -1)] [(32, 5)] [(30, 3), (33, 3)])) (SpFarkasTree.branch 31 0 (SpFarkasTree.branch 30 (-1) (SpFarkasTree.branch 26 0 (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (2, -2), (4, -2), (6, 2), (7, 2), (8, 2), (9, -1), (10, 2), (11, -1), (12, 2), (14, 1), (16, -2), (17, 2), (18, 2), (19, -2), (20, 1), (21, -2), (22, -1), (24, 2), (25, 2), (26, 2), (29, 1), (30, 2), (31, 2), (32, 2), (33, -2), (34, -2), (38, -1), (39, 2), (40, 1), (42, 2), (43, 2), (44, 1), (45, -1), (46, -2), (47, -2), (48, 2)] [(26, 4), (30, 6), (31, 2)] [(32, 8), (33, 2)]) (SpFarkasTree.leaf 1 [(0, 1), (2, -1), (3, -1), (4, -1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (14, -1), (15, -1), (16, -1), (17, 1), (18, 1), (19, -1), (20, -1), (21, 1), (22, -1), (24, 1), (26, 1), (27, -1), (28, -1), (29, -1), (30, 1), (32, 1), (33, -1), (34, -1), (36, 1), (37, 1), (38, 1), (42, 1), (44, -1), (46, -1), (47, -1), (48, 1), (49, 1)] [(30, 2)] [(26, 2), (32, 7), (33, 1)])) (SpFarkasTree.branch 29 0 (SpFarkasTree.branch 28 0 (SpFarkasTree.branch 27 (-1) (SpFarkasTree.branch 26 0 (SpFarkasTree.leaf 2 [(0, 2), (2, 2), (3, -2), (4, -2), (5, 1), (8, -2), (9, -2), (10, 2), (11, -1), (12, 2), (13, -2), (14, 2), (15, -2), (16, -2), (17, -1), (18, 2), (21, -2), (22, 2), (23, -1), (24, 2), (26, -2), (29, 1), (30, -2), (32, -2), (33, -2), (34, -2), (35, 1), (36, 2), (37, 2), (40, -2), (41, -1), (42, 2), (43, 2), (44, 2), (46, -2), (47, 1), (48, 2), (49, 2)] [(26, 4), (27, 4), (28, 2), (29, 2), (31, 6)] [(30, 8), (32, 14), (33, 2)]) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (2, 1), (6, -1), (7, 1), (8, -1), (10, 1), (11, 1), (12, 1), (14, -1), (16, -1), (17, -1), (18, 1), (19, 1), (20, -1), (21, 1), (22, 1), (24, 1), (25, 1), (26, -1), (28, -1), (29, -1), (30, -1), (31, 1), (32, -1), (33, -1), (34, -1), (36, 1), (38, 1), (40, -1), (42, 1), (43, -1), (44, -1), (46, -1), (47, 1), (48, 1)] [(27, 1), (28, 1), (29, 1), (31, 1)] [(26, 3), (30, 4), (32, 8), (33, 1)])) (SpFarkasTree.leaf 2 [(0, 2), (1, 1), (2, 2), (3, -1), (4, -2), (5, 2), (6, 2), (8, -1), (10, 2), (11, 1), (12, 2), (13, 2), (14, 1), (15, -2), (16, -2), (17, -1), (18, 2), (19, 2), (21, -2), (22, 2), (24, 1), (27, -2), (28, -2), (30, -2), (32, -2), (33, -2), (34, -2), (35, 1), (37, 2), (38, 1), (40, -2), (42, 2), (44, 1), (45, -2), (46, -1), (48, 2), (49, 1)] [(28, 6), (29, 5), (31, 9)] [(27, 4), (30, 5), (32, 15), (33, 2)])) (SpFarkasTree.branch 23 0 (SpFarkasTree.branch 22 (-1) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, -1), (10, 1), (12, 1), (14, 1), (16, -1), (18, 1), (19, 1), (20, -1), (22, -1), (23, 1), (24, -1), (25, -1), (26, 1), (28, -1), (30, -1), (31, 1), (32, 1), (33, -1), (34, -1), (35, 1), (38, -1), (40, -1), (41, -1), (42, 1), (43, 1), (44, 1), (45, 1), (46, -1), (48, 1)] [(22, 2), (23, 2), (29, 1), (31, 2)] [(28, 2), (30, 3), (32, 4), (33, 1)]) (SpFarkasTree.leaf 2 [(2, 2), (3, -2), (4, -1), (5, 2), (6, 2), (8, -1), (9, -1), (10, 2), (12, -2), (13, 2), (14, 2), (15, -2), (16, -2), (17, -2), (18, 2), (19, 1), (20, 1), (21, -2), (22, -2), (23, -1), (24, 2), (25, 2), (26, -1), (28, -2), (30, -2), (32, 2), (33, -2), (34, -2), (35, 2), (36, 2), (37, 2), (38, 1), (40, -2), (41, 1), (42, 2), (44, 2), (46, -2), (48, 2)] [(23, 6), (29, 4), (31, 8)] [(22, 6), (28, 2), (30, 7), (32, 16), (33, 2)])) (SpFarkasTree.leaf 1 [(0, 1), (2, -1), (3, -1), (6, 1), (9, -1), (10, 1), (11, -1), (12, 1), (14, 1), (15, -1), (16, -1), (17, 1), (18, 1), (22, -1), (23, -1), (24, 1), (28, -1), (29, 1), (30, -1), (32, -1), (33, -1), (34, -1), (37, 1), (39, 1), (40, -1), (41, -1), (42, 1), (43, 1), (44, 1), (45, 1), (46, -1), (47, -1), (48, 1), (49, 1)] [] [(23, 2), (28, 2), (32, 5), (33, 1)]))) (SpFarkasTree.leaf 2 [(0, 2), (1, 1), (2, -2), (3, -1), (4, -2), (5, -2), (6, 2), (7, 1), (8, 1), (10, 2), (11, -1), (12, 1), (13, 2), (14, -1), (16, -2), (17, 1), (18, 2), (19, 2), (21, -2), (22, -2), (24, 2), (25, 1), (28, -2), (30, -2), (31, 2), (32, 2), (33, -2), (34, -2), (35, -1), (36, 2), (38, -1), (39, -2), (40, -2), (42, 1), (44, -1), (45, -2), (46, -2), (48, 2), (49, 1)] [(31, 1)] [(29, 5), (30, 1), (32, 19), (33, 2)]))) (SpFarkasTree.branch 22 (-1) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (2, -1), (5, -1), (6, 1), (7, 1), (8, -1), (10, -1), (12, 1), (14, -1), (16, -1), (18, 1), (19, 1), (20, -1), (21, 1), (23, 1), (24, -1), (25, -1), (26, 1), (31, 1), (32, 1), (33, -1), (34, -1), (35, -1), (38, -1), (39, 1), (40, -1), (41, -1), (42, 1), (43, 1), (44, -1), (46, -1), (48, 1)] [(22, 2)] [(31, 3), (32, 3), (33, 1)]) (SpFarkasTree.branch 23 (-1) (SpFarkasTree.leaf 1 [(0, 1), (2, 1), (3, -1), (6, 1), (10, -1), (11, 1), (12, -1), (13, 1), (14, -1), (15, -1), (16, -1), (17, -1), (18, 1), (19, 1), (21, 1), (22, 1), (23, 1), (24, 1), (27, 1), (28, 1), (29, -1), (30, 1), (32, 1), (33, -1), (34, -1), (37, 1), (40, -1), (41, 1), (42, 1), (44, -1), (46, -1), (47, 1), (48, 1), (49, 1)] [(23, 2)] [(22, 2), (31, 2), (32, 5), (33, 1)]) (SpFarkasTree.leaf 3 [(0, 3), (1, 2), (2, -3), (3, -1), (4, -3), (5, -1), (6, 3), (7, 2), (8, 1), (9, -1), (10, -3), (11, 2), (12, -3), (13, 3), (14, -3), (15, -1), (16, -3), (17, 2), (18, 3), (19, 2), (20, -1), (21, 3), (22, -2), (23, -1), (24, 3), (25, 2), (26, 1), (28, 3), (30, -1), (32, -3), (33, -3), (34, -1), (35, -3), (36, 3), (37, 3), (38, 3), (39, 3), (40, -3), (41, -1), (42, 3), (44, -3), (45, -2), (46, -3), (47, -2), (48, 3), (49, 1)] [] [(22, 8), (23, 8), (31, 9), (32, 17), (33, 3)]))))))
theorem target_q51_d102_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q51_d102.length →
      l1Norm (vecSub (toDenseK 50 xi_q51_d102) (matVecLeftK 50 coeffs (G_q51_d102.map (toDenseK 50)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q51_d102.length ∧
      l1Norm (vecSub (toDenseK 50 xi_q51_d102) (matVecLeftK 50 coeffs (G_q51_d102.map (toDenseK 50)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q51_d102.length ∧
      vecSub (scaleVec 2 (toDenseK 50 xi_q51_d102)) (matVecLeftK 50 coeffs (G_q51_d102.map (toDenseK 50))) = zeroVec 50) ∧
    (∀ (z : List Int), z.length = H_q51_d102.length →
      ∃ (coeffs : List Int), coeffs.length = G_q51_d102.length ∧
        matVecLeftK 50 z (H_q51_d102.map (toDenseK 50)) =
        matVecLeftK 50 coeffs (G_q51_d102.map (toDenseK 50))) := by
  have hwH : HT_q51_d102.wellSized = true := by decide
  have hwG : GT_q51_d102.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q51_d102 sc_tree_q51_d102 GT_q51_d102 = true := by decide
    have hsc := checkSCTree_sound HT_q51_d102 hwH sc_tree_q51_d102 GT_q51_d102 hsc_ok
    have hft : checkSpTree 50 H_q51_d102 xi_q51_d102 6 tree_q51_d102 = true := by decide
    exact sp_gens_farkas_lower_bound 50 H_q51_d102 _ G_q51_d102 xi_q51_d102 6 tree_q51_d102 hsc hft
  · have hw := sp_witness_upper_bound_splitT 50 GT_q51_d102 hwG [[(17, 1), (28, -1), (29, -1), (31, -1), (52, 1), (55, -1), (57, -2), (59, -1), (61, -2), (62, -1)], [(63, 1), (64, 1), (66, 1), (67, -1), (74, -1), (76, -1), (80, 1), (81, -1), (82, 1), (83, 1)]] [[(1, 2), (2, -1), (3, -1), (5, -1), (9, -1), (15, -1), (18, 1), (19, 1), (21, -1), (22, 2), (27, -1), (28, 1), (34, 2), (35, 1), (37, -1), (39, -1), (40, 1), (43, 1), (45, -2), (48, -1), (49, 1)]] rem_q51_d102 xi_q51_d102 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q51_d102 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 50 GT_q51_d102 hwG [[(24, 1), (26, 1), (28, -1), (29, 1), (30, -1), (31, 1), (32, -1), (33, 1), (35, -1)]] [] xi_q51_d102 (by decide)
  · have hsu_ok : checkSCTree GT_q51_d102 su_tree_q51_d102 HT_q51_d102 = true := by decide
    have hsu := checkSCTree_sound GT_q51_d102 hwG su_tree_q51_d102 HT_q51_d102 hsu_ok
    exact checkSparseGens_basis_sound 50 G_q51_d102 _ H_q51_d102 hsu

/-! Target q=51, d=153 (K=76, opt_ell=10) -/
def xi_q51_d153 : List (Nat × Int) := [(2, 1), (5, -1), (23, -1), (29, 1), (38, 1), (41, -1), (50, -1), (53, 1), (65, 1), (68, -1)]
def rem_q51_d153 : List (Nat × Int) := [(2, 1), (5, -1), (23, -1), (29, 1), (38, 1), (41, -1), (50, -1), (53, 1), (65, 1), (68, -1)]
def HT_q51_d153 : SpVecTree := (SpVecTree.node 16 28 (SpVecTree.node 8 16 (SpVecTree.leaf [[(0, -1), (2, 1), (49, 1), (51, -1)], [(2, -1), (8, 1), (47, 1), (53, -1)], [(8, 1), (26, -1), (41, -1), (59, 1)], [(17, 1), (32, -1), (53, -1), (68, 1)], [(15, 1), (34, -1), (47, -1), (66, 1)], [(10, 1), (32, -1), (39, -1), (61, 1)], [(5, 1), (17, -1), (44, -1), (56, 1)], [(1, -1), (5, 1), (48, 1), (52, -1)]]) (SpVecTree.leaf [[(14, 1), (35, -1), (44, -1), (65, 1)], [(18, 1), (31, -1), (56, -1), (69, 1)], [(11, 1), (35, -1), (38, -1), (62, 1)], [(3, 1), (11, -1), (46, -1), (54, 1)], [(12, 1), (37, -1), (38, -1), (63, 1)], [(4, 1), (14, -1), (45, -1), (55, 1)], [(21, 1), (28, -1), (65, -1), (72, 1)], [(13, 1), (36, -1), (41, -1), (64, 1)]])) (SpVecTree.node 8 12 (SpVecTree.leaf [[(19, 1), (30, -1), (59, -1), (70, 1)], [(23, 1), (26, -1), (71, -1), (74, 1)], [(20, -1), (29, 1), (62, 1), (71, -1)], [(22, -1), (27, 1), (68, 1), (73, -1)], [(7, 1), (23, -1), (42, -1), (58, 1)], [(24, -1), (25, 1), (74, 1), (75, -1)], [(6, -1), (20, 1), (43, 1), (57, -1)], [(9, 1), (29, -1), (40, -1), (60, 1)]]) (SpVecTree.node 1 4 (SpVecTree.leaf [[(16, 1), (33, -1), (50, -1), (67, 1)]]) (SpVecTree.leaf [[(3, -1), (4, 1), (12, -1), (13, 1), (21, -1), (22, 1), (30, -1), (31, 1), (39, -1), (40, 1), (48, -1), (49, 1), (57, -1), (58, 1), (66, -1), (67, 2), (75, -1)], [(2, 1), (5, -1), (11, 1), (14, -1), (20, 1), (23, -1), (29, 1), (32, -1), (38, 1), (41, -1), (47, 1), (50, -2), (56, 1), (59, -1), (65, 1), (68, -1), (74, 1)], [(0, -1), (7, 1), (9, -1), (16, 1), (18, -1), (25, 1), (27, -1), (33, 1), (34, 1), (36, -1), (43, 1), (45, -1), (50, 1), (52, 1), (54, -1), (61, 1), (63, -1), (67, -1), (70, 1), (72, -1)]]))))
def H_q51_d153 : List (List (Nat × Int)) := HT_q51_d153.toList
def GT_q51_d153 : SpVecTree := (SpVecTree.node 40 58 (SpVecTree.node 16 40 (SpVecTree.node 8 16 (SpVecTree.leaf [[(16, 1), (33, -1), (50, -1), (67, 1)], [(16, -1), (33, 1), (50, 1), (67, -1)], [(2, 1), (8, -1), (47, -1), (53, 1)], [(5, 1), (17, -1), (44, -1), (56, 1)], [(11, 1), (35, -1), (38, -1), (62, 1)], [(14, 1), (35, -1), (44, -1), (65, 1)], [(20, 1), (29, -1), (62, -1), (71, 1)], [(23, 1), (26, -1), (71, -1), (74, 1)]]) (SpVecTree.leaf [[(20, -1), (29, 1), (62, 1), (71, -1)], [(17, -1), (32, 1), (53, 1), (68, -1)], [(11, -1), (35, 1), (38, 1), (62, -1)], [(8, -1), (26, 1), (41, 1), (59, -1)], [(2, -1), (8, 1), (47, 1), (53, -1)], [(8, 1), (26, -1), (41, -1), (59, 1)], [(17, 1), (32, -1), (53, -1), (68, 1)], [(23, -1), (26, 1), (71, 1), (74, -1)]])) (SpVecTree.node 8 24 (SpVecTree.leaf [[(14, -1), (35, 1), (44, 1), (65, -1)], [(5, -1), (17, 1), (44, 1), (56, -1)], [(2, 1), (5, -1), (11, 1), (14, -1), (20, 1), (23, -1), (29, 1), (32, -1), (38, 1), (41, -1), (47, 1), (50, -2), (56, 1), (59, -1), (65, 1), (68, -1), (74, 1)], [(2, -1), (5, 1), (11, -1), (14, 1), (20, -1), (23, 1), (29, -1), (32, 1), (38, -1), (41, 1), (47, -1), (50, 2), (56, -1), (59, 1), (65, -1), (68, 1), (74, -1)], [(0, 1), (2, -1), (49, -1), (51, 1)], [(1, 1), (5, -1), (48, -1), (52, 1)], [(3, 1), (11, -1), (46, -1), (54, 1)], [(4, 1), (14, -1), (45, -1), (55, 1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(6, 1), (20, -1), (43, -1), (57, 1)], [(7, 1), (23, -1), (42, -1), (58, 1)], [(9, 1), (29, -1), (40, -1), (60, 1)], [(10, 1), (32, -1), (39, -1), (61, 1)], [(12, 1), (37, -1), (38, -1), (63, 1)], [(13, 1), (36, -1), (41, -1), (64, 1)], [(15, 1), (34, -1), (47, -1), (66, 1)], [(18, 1), (31, -1), (56, -1), (69, 1)]]) (SpVecTree.leaf [[(19, 1), (30, -1), (59, -1), (70, 1)], [(21, 1), (28, -1), (65, -1), (72, 1)], [(22, 1), (27, -1), (68, -1), (73, 1)], [(24, 1), (25, -1), (74, -1), (75, 1)], [(24, -1), (25, 1), (74, 1), (75, -1)], [(22, -1), (27, 1), (68, 1), (73, -1)], [(21, -1), (28, 1), (65, 1), (72, -1)], [(19, -1), (30, 1), (59, 1), (70, -1)]])))) (SpVecTree.node 14 18 (SpVecTree.node 8 14 (SpVecTree.leaf [[(18, -1), (31, 1), (56, 1), (69, -1)], [(15, -1), (34, 1), (47, 1), (66, -1)], [(13, -1), (36, 1), (41, 1), (64, -1)], [(12, -1), (37, 1), (38, 1), (63, -1)], [(10, -1), (32, 1), (39, 1), (61, -1)], [(9, -1), (29, 1), (40, 1), (60, -1)], [(7, -1), (23, 1), (42, 1), (58, -1)], [(6, -1), (20, 1), (43, 1), (57, -1)]]) (SpVecTree.node 5 6 (SpVecTree.leaf [[(4, -1), (14, 1), (45, 1), (55, -1)], [(3, -1), (11, 1), (46, 1), (54, -1)], [(1, -1), (5, 1), (48, 1), (52, -1)], [(0, -1), (2, 1), (49, 1), (51, -1)], [(0, 1), (7, -1), (9, 1), (16, -2), (18, 1), (25, -1), (27, 1), (34, -1), (36, 1), (43, -1), (45, 1), (52, -1), (54, 1), (61, -1), (63, 1), (70, -1), (72, 1)]]) (SpVecTree.leaf [[(1, 1), (6, -1), (10, 1), (15, -1), (19, 1), (24, -1), (28, 1), (33, -2), (37, 1), (42, -1), (46, 1), (51, -1), (55, 1), (60, -1), (64, 1), (69, -1), (73, 1)]]))) (SpVecTree.node 2 4 (SpVecTree.leaf [[(3, 1), (4, -1), (12, 1), (13, -1), (21, 1), (22, -1), (30, 1), (31, -1), (39, 1), (40, -1), (48, 1), (49, -1), (57, 1), (58, -1), (66, 1), (67, -2), (75, 1)], [(3, -1), (4, 1), (12, -1), (13, 1), (21, -1), (22, 1), (30, -1), (31, 1), (39, -1), (40, 1), (48, -1), (49, 1), (57, -1), (58, 1), (66, -1), (67, 2), (75, -1)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(1, -1), (6, 1), (10, -1), (15, 1), (19, -1), (24, 1), (28, -1), (33, 2), (37, -1), (42, 1), (46, -1), (51, 1), (55, -1), (60, 1), (64, -1), (69, 1), (73, -1)]]) (SpVecTree.leaf [[(0, -1), (7, 1), (9, -1), (16, 2), (18, -1), (25, 1), (27, -1), (34, 1), (36, -1), (43, 1), (45, -1), (52, 1), (54, -1), (61, 1), (63, -1), (70, 1), (72, -1)]])))))
def G_q51_d153 : List (List (Nat × Int)) := GT_q51_d153.toList
def sc_tree_q51_d153 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(24, 1)]], []), ([[(24, -1)]], []), ([[(1, -1)]], []), ([[(6, 1)]], []), ([[(10, 1)]], []), ([[(8, 1)]], []), ([[(18, -1)]], []), ([[(17, 1)]], [])]) (SCChunkTree.leaf [([[(18, 1)]], []), ([[(3, -1)]], []), ([[(10, -1)]], []), ([[(2, -1)]], []), ([[(1, 1)]], []), ([[(2, 1)]], []), ([[(3, 1)]], []), ([[(17, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(8, -1)]], []), ([[(6, -1)]], []), ([[(26, 1)]], []), ([[(26, -1)]], []), ([[(0, -1)]], []), ([[(7, -1)]], []), ([[(11, 1)]], []), ([[(13, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(22, -1)]], []), ([[(20, 1)]], []), ([[(23, 1)]], []), ([[(5, 1)]], []), ([[(12, 1)]], []), ([[(15, 1)]], []), ([[(4, 1)]], []), ([[(9, 1)]], [])]) (SCChunkTree.leaf [([[(16, 1)]], []), ([[(14, 1)]], []), ([[(19, -1)]], []), ([[(21, -1)]], []), ([[(21, 1)]], []), ([[(19, 1)]], []), ([[(14, -1)]], []), ([[(16, -1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(9, -1)]], []), ([[(4, -1)]], []), ([[(15, -1)]], []), ([[(12, -1)]], []), ([[(5, -1)]], []), ([[(23, -1)]], []), ([[(20, -1)]], []), ([[(22, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(13, -1)]], []), ([[(11, -1)]], []), ([[(7, 1)]], []), ([[(0, 1)]], []), ([[(24, -1), (27, -1)]], [])]) (SCChunkTree.leaf [([[(0, 1), (4, -1), (5, 1), (7, -1), (9, -1), (11, -1), (12, -1), (13, 1), (14, -1), (15, 1)], [(16, 1), (19, -1), (20, 1), (21, 1), (22, 1), (23, -1), (24, 1), (25, -1), (26, -1), (27, -1)]], [[(0, -1), (1, 1), (2, 1), (3, -1), (4, 1), (5, -1), (10, 1), (11, 1), (12, -1), (13, 1), (14, -1), (15, -1), (18, -1), (21, -1), (28, 1), (31, 1), (32, -1), (34, 1), (36, -1), (37, 1), (38, 1), (39, -1), (41, -1), (45, -1), (46, 1), (47, 1), (48, -1), (49, 1), (51, -1), (52, 1), (54, -1), (55, 1), (56, 1), (61, 1), (63, -1), (64, 1), (65, 1), (66, -1), (69, -1), (72, -1)]])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(25, -1)]], []), ([[(25, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1), (4, 1), (5, -1), (7, 1), (9, 1), (11, 1), (12, 1), (13, -1), (14, 1), (15, -1)], [(16, -1), (19, 1), (20, -1), (21, -1), (22, -1), (23, 1), (24, -1), (25, 1), (26, 1), (27, 1)]], [[(0, 1), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (10, -1), (11, -1), (12, 1), (13, -1), (14, 1), (15, 1), (18, 1), (21, 1), (28, -1), (31, -1), (32, 1), (34, -1), (36, 1), (37, -1), (38, -1), (39, 1), (41, 1), (45, 1), (46, -1), (47, -1), (48, 1), (49, -1), (51, 1), (52, -1), (54, 1), (55, -1), (56, -1), (61, -1), (63, 1), (64, -1), (65, -1), (66, 1), (69, 1), (72, 1)]])]) (SCChunkTree.leaf [([[(24, 1), (27, 1)]], [])])))))
def su_tree_q51_d153 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(51, 1)]], []), ([[(12, 1)]], []), ([[(13, 1)]], []), ([[(14, 1)]], []), ([[(41, -1)]], []), ([[(44, -1)]], []), ([[(17, -1)]], []), ([[(50, 1)]], [])]) (SCChunkTree.leaf [([[(16, -1)]], []), ([[(40, -1)]], []), ([[(10, -1)]], []), ([[(49, -1)]], []), ([[(43, -1)]], []), ([[(48, -1)]], []), ([[(38, -1)]], []), ([[(42, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(39, -1)]], []), ([[(15, -1)]], []), ([[(8, 1)]], []), ([[(37, 1)]], []), ([[(46, -1)]], []), ([[(36, 1)]], []), ([[(47, 1)]], []), ([[(45, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (19, -1), (36, -1), (37, 1), (38, -1), (39, 1), (40, -1), (41, -1), (42, 1), (43, -1)], [(44, 1), (45, -1), (46, 1), (47, -1), (48, 1), (49, -1), (50, 1), (51, -1), (55, 1), (56, -1)], [(57, 1)]], [[(2, 1), (5, -1), (11, 1), (12, 1), (13, -1), (14, -1), (15, 1), (16, -1), (18, 1), (19, -1), (20, 1), (21, 1), (22, -1), (23, -1), (24, 1), (25, -1), (27, 1), (28, -1), (29, 1), (30, 1), (31, -1), (32, -1), (33, 1), (34, -1), (36, 1), (37, -1), (50, -1), (63, 1), (64, -1), (66, 1), (67, -1), (69, 1), (70, -1), (72, 1), (73, -1), (75, 1)], [(0, 1), (7, -1), (9, 1), (16, -1), (18, 1), (25, -1), (27, 1), (33, -1), (34, -1), (36, 1), (43, -1), (45, 1), (50, -1), (52, -1), (54, 1), (61, -1), (63, 1), (67, 1), (70, -1), (72, 1)]])]) (SCChunkTree.leaf [([[(55, 1)]], []), ([[(19, -1)]], []), ([[(1, 1), (57, 1)]], [])]))))
def tree_q51_d153 : SpFarkasTree := (SpFarkasTree.branch 26 0 (SpFarkasTree.branch 27 (-1) (SpFarkasTree.leaf 1 [(0, -1), (1, -1), (6, 1), (7, 1), (9, -1), (10, -1), (15, 1), (16, 1), (18, -1), (19, -1), (24, 1), (25, 1), (27, -1), (28, -1), (33, 1), (34, 1), (36, -1), (37, -1), (42, 1), (43, 1), (45, -1), (46, -1), (51, 1), (52, 1), (54, -1), (55, -1), (60, 1), (61, 1), (63, -1), (64, -1), (69, 1), (70, 1), (72, -1), (73, -1)] [(27, 18)] []) (SpFarkasTree.branch 18 0 (SpFarkasTree.leaf 1 [(1, -1), (2, 1), (5, -1), (8, 1), (10, -1), (11, 1), (14, -1), (15, 1), (16, -1), (17, 1), (19, -1), (23, -1), (24, 1), (26, 1), (28, -1), (29, 1), (32, -1), (35, 1), (37, -1), (38, 1), (41, -1), (42, 1), (44, -1), (46, -1), (47, 1), (50, -1), (51, 1), (53, 1), (55, -1), (56, 1), (59, -1), (60, 1), (62, 1), (64, -1), (65, 1), (68, -1), (69, 1), (71, -1), (73, -1), (74, 1)] [(18, 3), (26, 17)] [(27, 2)]) (SpFarkasTree.leaf 1 [(1, -1), (2, 1), (5, -1), (6, 1), (8, -1), (10, -1), (11, 1), (14, -1), (15, 1), (16, -1), (17, -1), (19, -1), (20, 1), (23, -1), (24, 1), (26, -1), (28, -1), (32, -1), (35, -1), (37, -1), (38, 1), (41, -1), (42, 1), (44, 1), (46, -1), (47, 1), (50, -1), (51, 1), (53, -1), (55, -1), (56, 1), (59, -1), (62, -1), (64, -1), (65, 1), (68, -1), (69, 1), (71, 1), (73, -1), (74, 1)] [(26, 17)] [(18, 3), (27, 2)]))) (SpFarkasTree.branch 27 0 (SpFarkasTree.branch 18 0 (SpFarkasTree.leaf 1 [(1, 1), (2, -1), (5, 1), (6, -1), (8, 1), (10, 1), (11, -1), (14, 1), (15, -1), (16, 1), (17, 1), (19, 1), (20, -1), (23, 1), (24, -1), (26, 1), (28, 1), (32, 1), (35, 1), (37, 1), (38, -1), (41, 1), (42, -1), (44, -1), (46, 1), (47, -1), (50, 1), (51, -1), (53, 1), (55, 1), (56, -1), (59, 1), (62, 1), (64, 1), (65, -1), (68, 1), (69, -1), (71, -1), (73, 1), (74, -1)] [(18, 3), (27, 2)] [(26, 17)]) (SpFarkasTree.leaf 1 [(1, 1), (2, -1), (5, 1), (8, -1), (10, 1), (11, -1), (14, 1), (15, -1), (16, 1), (17, -1), (19, 1), (23, 1), (24, -1), (26, -1), (28, 1), (29, -1), (32, 1), (35, -1), (37, 1), (38, -1), (41, 1), (42, -1), (44, 1), (46, 1), (47, -1), (50, 1), (51, -1), (53, -1), (55, 1), (56, -1), (59, 1), (60, -1), (62, -1), (64, 1), (65, -1), (68, 1), (69, -1), (71, 1), (73, 1), (74, -1)] [(27, 2)] [(18, 3), (26, 17)])) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (6, -1), (7, -1), (9, 1), (10, 1), (15, -1), (16, -1), (18, 1), (19, 1), (24, -1), (25, -1), (27, 1), (28, 1), (33, -1), (34, -1), (36, 1), (37, 1), (42, -1), (43, -1), (45, 1), (46, 1), (51, -1), (52, -1), (54, 1), (55, 1), (60, -1), (61, -1), (63, 1), (64, 1), (69, -1), (70, -1), (72, 1), (73, 1)] [] [(27, 18)])))
theorem target_q51_d153_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q51_d153.length →
      l1Norm (vecSub (toDenseK 76 xi_q51_d153) (matVecLeftK 76 coeffs (G_q51_d153.map (toDenseK 76)))) ≥ 10) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q51_d153.length ∧
      l1Norm (vecSub (toDenseK 76 xi_q51_d153) (matVecLeftK 76 coeffs (G_q51_d153.map (toDenseK 76)))) = 10) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q51_d153.length ∧
      vecSub (scaleVec 2 (toDenseK 76 xi_q51_d153)) (matVecLeftK 76 coeffs (G_q51_d153.map (toDenseK 76))) = zeroVec 76) ∧
    (∀ (z : List Int), z.length = H_q51_d153.length →
      ∃ (coeffs : List Int), coeffs.length = G_q51_d153.length ∧
        matVecLeftK 76 z (H_q51_d153.map (toDenseK 76)) =
        matVecLeftK 76 coeffs (G_q51_d153.map (toDenseK 76))) := by
  have hwH : HT_q51_d153.wellSized = true := by decide
  have hwG : GT_q51_d153.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q51_d153 sc_tree_q51_d153 GT_q51_d153 = true := by decide
    have hsc := checkSCTree_sound HT_q51_d153 hwH sc_tree_q51_d153 GT_q51_d153 hsc_ok
    have hft : checkSpTree 76 H_q51_d153 xi_q51_d153 9 tree_q51_d153 = true := by decide
    exact sp_gens_farkas_lower_bound 76 H_q51_d153 _ G_q51_d153 xi_q51_d153 9 tree_q51_d153 hsc hft
  · have hw := sp_witness_upper_bound_splitT 76 GT_q51_d153 hwG [[(8, 1), (10, 1), (12, -1), (13, 1), (14, -1), (15, 1), (16, -1), (17, 1), (19, -1)]] [] rem_q51_d153 xi_q51_d153 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q51_d153 = 10 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 76 GT_q51_d153 hwG [[(8, 1), (10, 1), (12, -1), (13, 1), (14, -1), (15, 1), (16, -1), (17, 1), (19, -1)]] [] xi_q51_d153 (by decide)
  · have hsu_ok : checkSCTree GT_q51_d153 su_tree_q51_d153 HT_q51_d153 = true := by decide
    have hsu := checkSCTree_sound GT_q51_d153 hwG su_tree_q51_d153 HT_q51_d153 hsu_ok
    exact checkSparseGens_basis_sound 76 G_q51_d153 _ H_q51_d153 hsu

/-! Target q=51, d=204 (K=101, opt_ell=7) -/
def xi_q51_d204 : List (Nat × Int) := [(3, 1), (7, -1), (31, -1), (39, 1), (51, 1), (55, -1), (67, -1), (71, 1), (87, 1), (91, -1)]
def rem_q51_d204 : List (Nat × Int) := [(11, 1), (13, 1), (45, -1), (53, -1), (67, -1), (69, -1), (93, -1)]
def HT_q51_d204 : SpVecTree := (SpVecTree.node 43 69 (SpVecTree.node 23 43 (SpVecTree.node 13 23 (SpVecTree.node 6 13 (SpVecTree.node 4 6 (SpVecTree.leaf [[(0, -1), (1, 1), (100, 1)], [(1, -1), (3, 1), (99, 1)], [(3, -1), (7, 1), (97, 1)], [(7, -1), (15, 1), (93, 1)]]) (SpVecTree.leaf [[(2, -1), (5, 1), (98, 1)], [(5, -1), (11, 1), (95, 1)]])) (SpVecTree.node 1 7 (SpVecTree.leaf [[(11, -1), (23, 1), (89, 1)]]) (SpVecTree.leaf [[(15, -1), (31, 1), (85, 1)], [(4, -1), (9, 1), (96, 1)], [(9, -1), (19, 1), (91, 1)], [(6, -1), (13, 1), (94, 1)], [(13, -1), (27, 1), (87, 1)], [(8, -1), (17, 1), (92, 1)]]))) (SpVecTree.node 4 10 (SpVecTree.node 1 4 (SpVecTree.leaf [[(17, -1), (35, 1), (83, 1)]]) (SpVecTree.leaf [[(31, -1), (35, 1), (95, 1), (99, -1)], [(27, -1), (39, 1), (83, 1), (95, -1)], [(19, -1), (39, 1), (81, 1)]])) (SpVecTree.node 2 6 (SpVecTree.leaf [[(47, -1), (53, 1), (95, 1)], [(23, -1), (47, 1), (77, 1)]]) (SpVecTree.node 1 4 (SpVecTree.leaf [[(15, 1), (51, -1), (53, -1), (83, 1), (95, -1)]]) (SpVecTree.leaf [[(17, -1), (49, 1), (53, 1), (85, -1)], [(19, -1), (41, 1), (53, 1), (83, -1), (87, -1), (95, 1)], [(19, -1), (47, 1), (59, 1), (87, -1)]]))))) (SpVecTree.node 8 20 (SpVecTree.node 5 8 (SpVecTree.node 1 5 (SpVecTree.leaf [[(7, -1), (19, 1), (75, -1), (77, 1), (87, 1)]]) (SpVecTree.leaf [[(25, -1), (41, 1), (77, 1), (93, -1)], [(31, -1), (63, 1), (69, 1)], [(37, 1), (63, -1), (75, -1)], [(3, 1), (11, -1), (63, -1), (71, 1)]])) (SpVecTree.node 2 3 (SpVecTree.leaf [[(1, -1), (5, 1), (65, 1), (69, -1)], [(3, -1), (11, 1), (19, 1), (29, -1), (47, -1), (63, 1), (87, 1)]]) (SpVecTree.leaf [[(20, -1), (41, 1), (80, 1)]]))) (SpVecTree.node 8 12 (SpVecTree.node 6 8 (SpVecTree.leaf [[(12, -1), (41, 1), (77, 1), (88, 1), (93, -1)], [(48, -1), (52, 1), (97, 1)], [(27, -1), (55, 1), (73, 1)], [(45, 1), (55, -1), (91, -1)], [(3, -1), (43, 1), (63, 1), (89, 1), (91, -1)], [(3, -1), (57, 1), (63, 1), (87, 1), (89, 1), (91, -1)]]) (SpVecTree.leaf [[(11, 1), (35, -1), (55, -1), (79, 1)], [(5, -1), (17, 1), (61, 1), (73, -1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(21, 1), (35, -1), (55, -1), (71, 1), (89, 1), (91, -1)], [(3, -1), (11, 1), (14, -1), (19, 1), (47, -1), (63, 1), (86, 1), (87, 1)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(44, -1), (56, 1), (89, 1)]]) (SpVecTree.leaf [[(18, -1), (63, 1), (75, 1), (82, 1)]])))))) (SpVecTree.node 11 26 (SpVecTree.node 6 11 (SpVecTree.node 3 6 (SpVecTree.node 2 3 (SpVecTree.leaf [[(14, -1), (44, 1), (52, 1), (82, -1)], [(1, -1), (5, 1), (32, 1), (68, -1), (69, -1)]]) (SpVecTree.leaf [[(26, 1), (53, -1), (74, -1)]])) (SpVecTree.node 2 3 (SpVecTree.leaf [[(17, -1), (24, 1), (53, 1), (76, -1), (85, -1)], [(22, 1), (45, -1), (78, -1)]]) (SpVecTree.leaf [[(10, -1), (35, 1), (55, 1), (71, -1), (89, -1), (90, 1), (91, 1)]]))) (SpVecTree.node 2 5 (SpVecTree.node 1 2 (SpVecTree.leaf [[(22, -1), (44, 1), (68, 1), (90, -1)]]) (SpVecTree.leaf [[(38, -1), (62, 1), (77, 1)]])) (SpVecTree.node 1 3 (SpVecTree.leaf [[(46, -1), (54, 1), (93, 1)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(3, -1), (28, 1), (63, 1), (72, -1), (87, 1), (89, 1), (91, -1)]]) (SpVecTree.leaf [[(28, -1), (38, 1), (86, 1), (96, -1)]]))))) (SpVecTree.node 9 15 (SpVecTree.node 5 9 (SpVecTree.node 1 5 (SpVecTree.leaf [[(12, -1), (38, 1), (54, 1), (80, -1)]]) (SpVecTree.leaf [[(42, -1), (58, 1), (85, 1)], [(24, -1), (42, 1), (74, 1), (92, -1)], [(26, -1), (40, 1), (80, 1), (94, -1)], [(40, -1), (60, 1), (81, 1)]])) (SpVecTree.node 1 4 (SpVecTree.leaf [[(5, -1), (17, 1), (30, 1), (70, -1), (73, -1)]]) (SpVecTree.leaf [[(36, -1), (64, 1), (73, 1)], [(30, -1), (36, 1), (92, 1), (98, -1)], [(32, -1), (34, 1), (98, 1), (100, -1)]]))) (SpVecTree.node 2 6 (SpVecTree.node 1 2 (SpVecTree.leaf [[(0, -1), (2, 1), (66, 1), (68, -1)]]) (SpVecTree.leaf [[(16, -1), (33, 1), (84, 1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(1, -1), (9, 1), (25, -1), (33, 1), (39, -1), (43, 1), (69, 1), (73, -1), (79, 1), (87, -1), (93, 1)], [(33, -1), (67, 2)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(0, 1), (6, -1), (12, 1), (17, -1), (18, -1), (22, -1), (24, 1), (27, 1), (34, -1), (40, 1), (42, -1), (46, -1), (48, 1), (53, 1), (64, 1), (70, -1), (72, 1), (85, -1), (90, -1), (91, 1), (96, 1), (97, -1)]]) (SpVecTree.leaf [[(16, -1), (50, 2), (84, -1)]])))))))
def H_q51_d204 : List (List (Nat × Int)) := HT_q51_d204.toList
def GT_q51_d204 : SpVecTree := (SpVecTree.node 106 176 (SpVecTree.node 48 106 (SpVecTree.node 24 48 (SpVecTree.node 8 24 (SpVecTree.leaf [[(33, 1), (67, -2)], [(33, -1), (67, 2)], [(16, 1), (33, -1), (84, -1)], [(16, -1), (33, 1), (84, 1)], [(16, 1), (50, -2), (84, 1)], [(16, -1), (50, 2), (84, -1)], [(5, 1), (11, -1), (95, -1)], [(17, 1), (35, -1), (83, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(29, 1), (59, -1), (71, -1)], [(41, 1), (59, -1), (83, -1)], [(47, -1), (53, 1), (95, 1)], [(35, -1), (65, 1), (71, 1)], [(23, -1), (47, 1), (77, 1)], [(11, -1), (23, 1), (89, 1)], [(11, 1), (23, -1), (89, -1)], [(23, 1), (47, -1), (77, -1)]]) (SpVecTree.leaf [[(35, 1), (65, -1), (71, -1)], [(47, 1), (53, -1), (95, -1)], [(41, -1), (59, 1), (83, 1)], [(29, -1), (59, 1), (71, 1)], [(17, -1), (35, 1), (83, 1)], [(5, -1), (11, 1), (95, 1)], [(3, 1), (11, -1), (63, -1), (71, 1)], [(7, 1), (23, -1), (59, -1), (75, 1)]]))) (SpVecTree.node 14 24 (SpVecTree.node 8 14 (SpVecTree.leaf [[(15, 1), (47, -1), (51, -1), (83, 1)], [(19, 1), (47, -1), (59, -1), (87, 1)], [(27, 1), (39, -1), (83, -1), (95, 1)], [(31, 1), (35, -1), (95, -1), (99, 1)], [(27, -1), (39, 1), (83, 1), (95, -1)], [(23, -1), (43, 1), (71, 1), (91, -1)], [(15, -1), (47, 1), (51, 1), (83, -1)], [(11, -1), (35, 1), (55, 1), (79, -1)]]) (SpVecTree.leaf [[(3, -1), (11, 1), (63, 1), (71, -1)], [(11, 1), (35, -1), (55, -1), (79, 1)], [(23, 1), (43, -1), (71, -1), (91, 1)], [(31, -1), (35, 1), (95, 1), (99, -1)], [(19, -1), (47, 1), (59, 1), (87, -1)], [(7, -1), (23, 1), (59, 1), (75, -1)]])) (SpVecTree.node 2 10 (SpVecTree.leaf [[(3, 1), (7, -1), (15, 1), (19, -1), (27, 1), (31, -1), (39, 1), (43, -1), (51, 1), (55, -1), (63, 1), (67, -2), (75, 1), (79, -1), (87, 1), (91, -1), (99, 1)], [(3, -1), (7, 1), (15, -1), (19, 1), (27, -1), (31, 1), (39, -1), (43, 1), (51, -1), (55, 1), (63, -1), (67, 2), (75, -1), (79, 1), (87, -1), (91, 1), (99, -1)]]) (SpVecTree.leaf [[(2, 1), (5, -1), (98, -1)], [(8, 1), (17, -1), (92, -1)], [(14, 1), (29, -1), (86, -1)], [(20, 1), (41, -1), (80, -1)], [(26, 1), (53, -1), (74, -1)], [(32, 1), (65, -1), (68, -1)], [(38, 1), (62, -1), (77, -1)], [(44, 1), (56, -1), (89, -1)]])))) (SpVecTree.node 26 58 (SpVecTree.node 10 26 (SpVecTree.node 8 10 (SpVecTree.leaf [[(44, -1), (56, 1), (89, 1)], [(38, -1), (62, 1), (77, 1)], [(32, -1), (65, 1), (68, 1)], [(26, -1), (53, 1), (74, 1)], [(20, -1), (41, 1), (80, 1)], [(14, -1), (29, 1), (86, 1)], [(8, -1), (17, 1), (92, 1)], [(2, -1), (5, 1), (98, 1)]]) (SpVecTree.leaf [[(2, 1), (8, -1), (14, 1), (20, -1), (26, 1), (32, -1), (38, 1), (44, -1), (56, -1), (62, 1), (68, -1), (74, 1), (80, -1), (86, 1), (92, -1), (98, 1)], [(2, -1), (8, 1), (14, -1), (20, 1), (26, -1), (32, 1), (38, -1), (44, 1), (56, 1), (62, -1), (68, 1), (74, -1), (80, 1), (86, -1), (92, 1), (98, -1)]])) (SpVecTree.node 8 16 (SpVecTree.leaf [[(1, 1), (3, -1), (99, -1)], [(9, 1), (19, -1), (91, -1)], [(13, 1), (27, -1), (87, -1)], [(21, 1), (43, -1), (79, -1)], [(25, 1), (51, -1), (75, -1)], [(37, 1), (63, -1), (75, -1)], [(45, 1), (55, -1), (91, -1)], [(49, 1), (51, -1), (99, -1)]]) (SpVecTree.leaf [[(43, -1), (57, 1), (87, 1)], [(39, -1), (61, 1), (79, 1)], [(31, -1), (63, 1), (69, 1)], [(27, -1), (55, 1), (73, 1)], [(19, -1), (39, 1), (81, 1)], [(15, -1), (31, 1), (85, 1)], [(7, -1), (15, 1), (93, 1)], [(3, -1), (7, 1), (97, 1)]]))) (SpVecTree.node 16 32 (SpVecTree.node 8 16 (SpVecTree.leaf [[(3, 1), (7, -1), (97, -1)], [(7, 1), (15, -1), (93, -1)], [(15, 1), (31, -1), (85, -1)], [(19, 1), (39, -1), (81, -1)], [(27, 1), (55, -1), (73, -1)], [(31, 1), (63, -1), (69, -1)], [(39, 1), (61, -1), (79, -1)], [(43, 1), (57, -1), (87, -1)]]) (SpVecTree.leaf [[(49, -1), (51, 1), (99, 1)], [(45, -1), (55, 1), (91, 1)], [(37, -1), (63, 1), (75, 1)], [(25, -1), (51, 1), (75, 1)], [(21, -1), (43, 1), (79, 1)], [(13, -1), (27, 1), (87, 1)], [(9, -1), (19, 1), (91, 1)], [(1, -1), (3, 1), (99, 1)]])) (SpVecTree.node 8 16 (SpVecTree.leaf [[(1, 1), (5, -1), (65, -1), (69, 1)], [(9, 1), (29, -1), (57, -1), (77, 1)], [(13, 1), (41, -1), (53, -1), (81, 1)], [(21, 1), (45, -1), (65, -1), (89, 1)], [(25, 1), (41, -1), (77, -1), (93, 1)], [(29, -1), (37, 1), (89, 1), (97, -1)], [(21, -1), (45, 1), (65, 1), (89, -1)], [(17, -1), (49, 1), (53, 1), (85, -1)]]) (SpVecTree.leaf [[(9, -1), (29, 1), (57, 1), (77, -1)], [(5, -1), (17, 1), (61, 1), (73, -1)], [(5, 1), (17, -1), (61, -1), (73, 1)], [(17, 1), (49, -1), (53, -1), (85, 1)], [(29, 1), (37, -1), (89, -1), (97, 1)], [(25, -1), (41, 1), (77, 1), (93, -1)], [(13, -1), (41, 1), (53, 1), (81, -1)], [(1, -1), (5, 1), (65, 1), (69, -1)]]))))) (SpVecTree.node 38 70 (SpVecTree.node 18 38 (SpVecTree.node 2 18 (SpVecTree.leaf [[(1, 1), (9, -1), (13, 1), (21, -1), (25, 1), (33, -2), (37, 1), (45, -1), (49, 1), (57, -1), (61, 1), (69, -1), (73, 1), (81, -1), (85, 1), (93, -1), (97, 1)], [(1, -1), (9, 1), (13, -1), (21, 1), (25, -1), (33, 2), (37, -1), (45, 1), (49, -1), (57, 1), (61, -1), (69, 1), (73, -1), (81, 1), (85, -1), (93, 1), (97, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(0, 1), (1, -1), (100, -1)], [(4, 1), (9, -1), (96, -1)], [(6, 1), (13, -1), (94, -1)], [(10, 1), (21, -1), (90, -1)], [(12, 1), (25, -1), (88, -1)], [(18, 1), (37, -1), (82, -1)], [(22, 1), (45, -1), (78, -1)], [(24, 1), (49, -1), (76, -1)]]) (SpVecTree.leaf [[(28, 1), (57, -1), (72, -1)], [(30, 1), (61, -1), (70, -1)], [(34, 1), (66, -1), (69, -1)], [(36, 1), (64, -1), (73, -1)], [(40, 1), (60, -1), (81, -1)], [(42, 1), (58, -1), (85, -1)], [(46, 1), (54, -1), (93, -1)], [(48, 1), (52, -1), (97, -1)]]))) (SpVecTree.node 16 20 (SpVecTree.node 8 16 (SpVecTree.leaf [[(48, -1), (52, 1), (97, 1)], [(46, -1), (54, 1), (93, 1)], [(42, -1), (58, 1), (85, 1)], [(40, -1), (60, 1), (81, 1)], [(36, -1), (64, 1), (73, 1)], [(34, -1), (66, 1), (69, 1)], [(30, -1), (61, 1), (70, 1)], [(28, -1), (57, 1), (72, 1)]]) (SpVecTree.leaf [[(24, -1), (49, 1), (76, 1)], [(22, -1), (45, 1), (78, 1)], [(18, -1), (37, 1), (82, 1)], [(12, -1), (25, 1), (88, 1)], [(10, -1), (21, 1), (90, 1)], [(6, -1), (13, 1), (94, 1)], [(4, -1), (9, 1), (96, 1)], [(0, -1), (1, 1), (100, 1)]])) (SpVecTree.node 3 4 (SpVecTree.leaf [[(0, 1), (2, -1), (66, -1), (68, 1)], [(4, 1), (14, -1), (62, -1), (72, 1)], [(6, 1), (20, -1), (60, -1), (74, 1)]]) (SpVecTree.leaf [[(10, 1), (32, -1), (56, -1), (78, 1)]])))) (SpVecTree.node 26 32 (SpVecTree.node 16 26 (SpVecTree.node 8 16 (SpVecTree.leaf [[(12, 1), (38, -1), (54, -1), (80, 1)], [(18, 1), (48, -1), (56, -1), (86, 1)], [(22, 1), (44, -1), (68, -1), (90, 1)], [(24, 1), (42, -1), (74, -1), (92, 1)], [(28, 1), (38, -1), (86, -1), (96, 1)], [(30, 1), (36, -1), (92, -1), (98, 1)], [(32, -1), (34, 1), (98, 1), (100, -1)], [(30, -1), (36, 1), (92, 1), (98, -1)]]) (SpVecTree.leaf [[(26, -1), (40, 1), (80, 1), (94, -1)], [(24, -1), (42, 1), (74, 1), (92, -1)], [(20, -1), (46, 1), (62, 1), (88, -1)], [(18, -1), (48, 1), (56, 1), (86, -1)], [(14, -1), (44, 1), (52, 1), (82, -1)], [(12, -1), (38, 1), (54, 1), (80, -1)], [(8, -1), (26, 1), (58, 1), (76, -1)], [(6, -1), (20, 1), (60, 1), (74, -1)]])) (SpVecTree.node 8 10 (SpVecTree.leaf [[(2, -1), (8, 1), (64, 1), (70, -1)], [(0, -1), (2, 1), (66, 1), (68, -1)], [(2, 1), (8, -1), (64, -1), (70, 1)], [(8, 1), (26, -1), (58, -1), (76, 1)], [(14, 1), (44, -1), (52, -1), (82, 1)], [(20, 1), (46, -1), (62, -1), (88, 1)], [(26, 1), (40, -1), (80, -1), (94, 1)], [(32, 1), (34, -1), (98, -1), (100, 1)]]) (SpVecTree.leaf [[(28, -1), (38, 1), (86, 1), (96, -1)], [(22, -1), (44, 1), (68, 1), (90, -1)]]))) (SpVecTree.node 2 6 (SpVecTree.node 1 2 (SpVecTree.leaf [[(10, -1), (32, 1), (56, 1), (78, -1)]]) (SpVecTree.leaf [[(4, -1), (14, 1), (62, 1), (72, -1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(0, 1), (10, -1), (12, 1), (16, -1), (22, -1), (24, 1), (34, -1), (36, 1), (46, -1), (48, 1), (58, -1), (60, 1), (70, -1), (72, 1), (82, -1), (84, 1), (94, -1), (96, 1)], [(4, 1), (6, -1), (16, 1), (18, -1), (28, 1), (30, -1), (40, 1), (42, -1), (52, 1), (54, -1), (64, 1), (66, -1), (76, 1), (78, -1), (84, -1), (88, 1), (90, -1), (100, 1)]]) (SpVecTree.leaf [[(4, -1), (6, 1), (16, -1), (18, 1), (28, -1), (30, 1), (40, -1), (42, 1), (52, -1), (54, 1), (64, -1), (66, 1), (76, -1), (78, 1), (84, 1), (88, -1), (90, 1), (100, -1)], [(0, -1), (10, 1), (12, -1), (16, 1), (22, 1), (24, -1), (34, 1), (36, -1), (46, 1), (48, -1), (58, 1), (60, -1), (70, 1), (72, -1), (82, 1), (84, -1), (94, 1), (96, -1)]]))))))
def G_q51_d204 : List (List (Nat × Int)) := GT_q51_d204.toList
def sc_tree_q51_d204 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(66, -1)]], []), ([[(66, 1)]], []), ([[(64, -1)]], []), ([[(64, 1)]], []), ([[(68, -1)]], []), ([[(68, 1)]], []), ([[(5, -1)]], []), ([[(13, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(22, -1), (27, -1), (29, -1)]], []), ([[(17, -1), (21, 1), (22, -1)]], []), ([[(17, 1)]], []), ([[(1, -1), (5, 1), (14, -1), (25, 1), (27, 1), (28, 1)]], []), ([[(18, 1)]], []), ([[(6, 1)]], []), ([[(6, -1)]], []), ([[(18, -1)]], [])]) (SCChunkTree.leaf [([[(1, 1), (5, -1), (14, 1), (25, -1), (27, -1), (28, -1)]], []), ([[(17, -1)]], []), ([[(17, 1), (21, -1), (22, 1)]], []), ([[(22, 1), (27, 1), (29, 1)]], []), ([[(13, 1)]], []), ([[(5, 1)]], []), ([[(27, 1)]], []), ([[(18, 1), (22, -1), (23, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(17, 1), (19, 1)]], []), ([[(22, -1)]], []), ([[(15, -1)]], []), ([[(14, -1)]], []), ([[(15, 1)]], []), ([[(6, -1), (27, 1), (35, 1)]], []), ([[(17, -1), (19, -1)]], []), ([[(37, -1)]], [])]) (SCChunkTree.leaf [([[(27, -1)]], []), ([[(37, 1)]], []), ([[(6, 1), (27, -1), (35, -1)]], []), ([[(14, 1)]], []), ([[(22, 1)]], []), ([[(18, -1), (22, 1), (23, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (3, 2), (9, -1), (19, -1), (21, -1), (23, -1), (24, 1), (25, 1), (33, -1), (65, -1)], [(66, -1)]], [[(3, 1), (7, -1), (15, 1), (19, -1), (27, 1), (31, -1), (33, -1), (39, 1), (43, -1), (51, 1), (55, -1), (63, 1), (75, 1), (79, -1), (87, 1), (91, -1), (99, 1)]]), ([[(1, -1), (3, -2), (9, 1), (19, 1), (21, 1), (23, 1), (24, -1), (25, -1), (33, 1), (65, 1)], [(66, 1)]], [[(3, -1), (7, 1), (15, -1), (19, 1), (27, -1), (31, 1), (33, 1), (39, -1), (43, 1), (51, -1), (55, 1), (63, -1), (75, -1), (79, 1), (87, -1), (91, 1), (99, -1)]])]) (SCChunkTree.leaf [([[(4, -1)]], []), ([[(12, -1)]], []), ([[(29, 1), (40, -1)]], []), ([[(30, -1)]], []), ([[(45, 1)]], []), ([[(28, -1), (44, 1)]], []), ([[(50, -1)]], []), ([[(41, -1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(41, 1)]], []), ([[(50, 1)]], []), ([[(28, 1), (44, -1)]], []), ([[(45, -1)]], []), ([[(30, 1)]], []), ([[(29, -1), (40, 1)]], []), ([[(12, 1)]], []), ([[(4, 1)]], [])]) (SCChunkTree.leaf [([[(0, 1), (1, 1), (3, 1), (4, -1), (7, 1), (10, -1), (11, -1), (12, 1), (13, -1), (14, 1)], [(21, -1), (23, -1), (30, 1), (32, 1), (41, -1), (42, -1), (43, -1), (49, -1), (50, 1), (51, -1)], [(52, 1), (53, 1), (54, 1), (56, 1), (57, -1), (59, -1), (60, -1), (61, -1), (62, 1), (67, 1)]], [[(0, -1), (2, 1), (3, 1), (5, -1), (6, 1), (7, -1), (8, -1), (17, 2), (27, -1), (83, -1), (85, 1), (87, -1), (92, 1), (93, 1), (94, -1), (95, 1), (98, -1), (100, 1)], [(0, -1), (2, 1), (3, 1), (5, -1), (6, 1), (8, -1), (14, 1), (17, 2), (18, 1), (20, -1), (22, 1), (27, -1), (38, -1), (44, -1), (46, 1), (48, -1), (53, -1), (54, -1), (56, -1), (62, 1), (63, -1), (68, -1), (80, 1), (85, 1), (87, -1), (89, -1), (90, 1), (92, 1), (94, -1), (97, 1), (98, -1), (100, 1)]]), ([[(0, -1), (1, -1), (3, -1), (4, 1), (7, -1), (10, 1), (11, 1), (12, -1), (13, 1), (14, -1)], [(21, 1), (23, 1), (30, -1), (32, -1), (41, 1), (42, 1), (43, 1), (49, 1), (50, -1), (51, 1)], [(52, -1), (53, -1), (54, -1), (56, -1), (57, 1), (59, 1), (60, 1), (61, 1), (62, -1), (67, -1)]], [[(0, 1), (2, -1), (3, -1), (5, 1), (6, -1), (7, 1), (8, 1), (17, -2), (27, 1), (83, 1), (85, -1), (87, 1), (92, -1), (93, -1), (94, 1), (95, -1), (98, 1), (100, -1)], [(0, 1), (2, -1), (3, -1), (5, 1), (6, -1), (8, 1), (14, -1), (17, -2), (18, -1), (20, 1), (22, -1), (27, 1), (38, 1), (44, 1), (46, -1), (48, 1), (53, 1), (54, 1), (56, 1), (62, -1), (63, 1), (68, 1), (80, -1), (85, -1), (87, 1), (89, 1), (90, -1), (92, -1), (94, 1), (97, -1), (98, 1), (100, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1)]], []), ([[(9, -1)]], []), ([[(11, -1)]], []), ([[(27, -1), (35, -1), (37, -1), (39, 1)]], []), ([[(3, -1), (19, 1), (21, 1), (23, 1), (24, -1)]], []), ([[(26, 1)]], []), ([[(34, 1)]], []), ([[(7, 1), (13, -1), (14, 1), (19, 1), (20, 1)]], [])]) (SCChunkTree.leaf [([[(35, -1), (36, 1)]], []), ([[(5, -1), (13, 1), (15, -1), (33, 1), (37, 1), (38, 1)]], []), ([[(25, 1)]], []), ([[(33, 1)]], []), ([[(16, 1)]], []), ([[(7, 1)]], []), ([[(3, 1)]], []), ([[(2, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(2, -1)]], []), ([[(3, -1)]], []), ([[(7, -1)]], []), ([[(16, -1)]], []), ([[(33, -1)]], []), ([[(25, -1)]], []), ([[(5, 1), (13, -1), (15, 1), (33, -1), (37, -1), (38, -1)]], []), ([[(35, 1), (36, -1)]], [])]) (SCChunkTree.leaf [([[(7, -1), (13, 1), (14, -1), (19, -1), (20, -1)]], []), ([[(34, -1)]], []), ([[(26, -1)]], []), ([[(3, 1), (19, -1), (21, -1), (23, -1), (24, 1)]], []), ([[(27, 1), (35, 1), (37, 1), (39, -1)]], []), ([[(11, 1)]], []), ([[(9, 1)]], []), ([[(1, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(28, -1)]], []), ([[(6, 1), (9, -1), (18, 1), (29, 1), (36, -1)]], []), ([[(11, -1), (15, -1), (16, 1), (21, -1)]], []), ([[(1, 1), (5, -1), (14, 1), (25, -1), (27, -1), (28, -1), (34, -1), (39, 1)]], []), ([[(24, -1)]], []), ([[(2, -1), (6, 1), (18, 1), (23, -1), (26, 1), (29, 1)]], []), ([[(1, -1), (5, 1), (14, -1), (25, 1), (27, 1), (28, 1), (34, 1), (39, -1)]], []), ([[(20, 1)]], [])]) (SCChunkTree.leaf [([[(6, -1), (9, 1), (18, -1), (29, -1), (36, 1)]], []), ([[(38, 1)]], []), ([[(38, -1)]], []), ([[(20, -1)]], []), ([[(2, 1), (6, -1), (18, -1), (23, 1), (26, -1), (29, -1)]], []), ([[(24, 1)]], []), ([[(11, 1), (15, 1), (16, -1), (21, 1)]], []), ([[(28, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (2, 1), (3, 2), (5, -1), (7, 2), (9, -1), (11, -1), (14, 1), (15, -1), (16, -1)], [(20, 1), (21, -1), (23, -1), (24, 1), (25, 1), (26, 1), (27, 1), (34, -1), (35, 2), (36, -1)], [(37, 2), (38, 1), (39, -1), (65, -2)]], [[(1, -1), (5, 1), (7, -1), (9, 1), (11, -1), (13, 1), (31, 1), (35, 1), (39, -2), (81, -1), (83, -1), (85, 2), (87, -1), (91, -1), (93, 2), (95, 1), (97, 1)], [(1, -1), (5, 1), (9, 1), (11, -2), (13, 1), (17, -1), (25, -1), (35, 1), (37, 1), (39, -2), (43, 2), (45, -1), (49, 1), (55, 1), (57, -1), (69, 1), (71, 1), (81, -1), (85, 1), (87, -2), (89, 1), (91, -1), (93, 1), (97, 1)]]), ([[(1, -1), (2, -1), (3, -2), (5, 1), (7, -2), (9, 1), (11, 1), (14, -1), (15, 1), (16, 1)], [(20, -1), (21, 1), (23, 1), (24, -1), (25, -1), (26, -1), (27, -1), (34, 1), (35, -2), (36, 1)], [(37, -2), (38, -1), (39, 1), (65, 2)]], [[(1, 1), (5, -1), (7, 1), (9, -1), (11, 1), (13, -1), (31, -1), (35, -1), (39, 2), (81, 1), (83, 1), (85, -2), (87, 1), (91, 1), (93, -2), (95, -1), (97, -1)], [(1, 1), (5, -1), (9, -1), (11, 2), (13, -1), (17, 1), (25, 1), (35, -1), (37, -1), (39, 2), (43, -2), (45, 1), (49, -1), (55, -1), (57, 1), (69, -1), (71, -1), (81, 1), (85, -1), (87, 2), (89, -1), (91, 1), (93, -1), (97, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1)]], []), ([[(8, -1)]], []), ([[(10, -1)]], []), ([[(39, -1), (48, -1)]], []), ([[(24, 1), (31, -1)]], []), ([[(26, -1), (42, -1)]], []), ([[(47, 1)]], []), ([[(20, -1), (46, 1)]], [])]) (SCChunkTree.leaf [([[(36, -1), (52, 1)]], []), ([[(38, -1), (59, 1)]], []), ([[(0, 1), (4, -1), (44, 1), (62, 1), (63, -1)]], []), ([[(60, -1)]], []), ([[(58, -1)]], []), ([[(55, -1)]], []), ([[(51, -1)]], []), ([[(32, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(32, 1)]], []), ([[(51, 1)]], []), ([[(55, 1)]], []), ([[(58, 1)]], []), ([[(60, 1)]], []), ([[(0, -1), (4, 1), (44, -1), (62, -1), (63, 1)]], []), ([[(38, 1), (59, -1)]], []), ([[(36, 1), (52, -1)]], [])]) (SCChunkTree.leaf [([[(20, 1), (46, -1)]], []), ([[(47, -1)]], []), ([[(26, 1), (42, 1)]], []), ([[(24, -1), (31, 1)]], []), ([[(39, 1), (48, 1)]], []), ([[(10, 1)]], []), ([[(8, 1)]], []), ([[(0, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(63, -1)]], []), ([[(6, 1), (8, -1), (9, -1), (18, 1), (40, 1), (50, -1), (52, -1), (53, -1)]], []), ([[(10, -1), (11, -1), (15, -1), (16, 1), (21, -1), (30, 1), (45, -1), (57, -1), (58, -1)]], [])]) (SCChunkTree.leaf [([[(1, 1), (5, -1), (14, 1), (25, -1), (27, -1), (34, -1), (41, -1), (44, -1), (47, -1), (48, -1)], [(49, -1)]], [[(10, 1), (22, -1), (32, -1), (44, 1), (56, -1), (68, 1), (78, 1), (90, -1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(54, -1)]], []), ([[(2, -1), (6, 1), (18, 1), (23, -1), (32, 1), (40, 1), (41, -1), (42, -1), (43, -1)]], []), ([[(49, -1)]], []), ([[(56, -1)]], []), ([[(53, -1)]], []), ([[(61, -1)]], []), ([[(62, 1)]], []), ([[(61, 1)]], [])]) (SCChunkTree.leaf [([[(57, 1)]], []), ([[(56, 1)]], []), ([[(30, 1), (31, -1), (50, 1), (51, -1), (54, 1)]], []), ([[(2, 1), (6, -1), (18, -1), (23, 1), (32, -1), (40, -1), (41, 1), (42, 1), (43, 1)]], []), ([[(43, 1)]], []), ([[(54, 1)]], []), ([[(12, 1), (45, 1), (46, 1), (55, 1), (56, 1)]], []), ([[(10, 1), (11, 1), (15, 1), (16, -1), (21, 1), (30, -1), (45, 1), (57, 1), (58, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(4, 1), (12, -1), (59, 1), (60, 1), (61, 1)]], []), ([[(63, 1)]], []), ([[(4, -1), (12, 1), (59, -1), (60, -1), (61, -1)]], []), ([[(12, -1), (45, -1), (46, -1), (55, -1), (56, -1)]], []), ([[(43, -1)]], []), ([[(30, -1), (31, 1), (50, -1), (51, 1), (54, -1)]], []), ([[(57, -1)]], []), ([[(62, -1)]], [])]) (SCChunkTree.leaf [([[(53, 1)]], []), ([[(49, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1), (5, 1), (14, -1), (25, 1), (27, 1), (34, 1), (41, 1), (44, 1), (47, 1), (48, 1)], [(49, 1)]], [[(10, -1), (22, 1), (32, 1), (44, -1), (56, 1), (68, -1), (78, -1), (90, 1)]])]) (SCChunkTree.leaf [([[(6, -1), (8, 1), (9, 1), (18, -1), (40, -1), (50, 1), (52, 1), (53, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (2, 1), (3, 2), (7, 2), (9, -1), (10, -1), (11, -1), (13, -1), (14, 1), (16, -1)], [(21, -1), (23, -1), (24, 1), (25, 1), (27, 1), (35, 1), (37, 1), (42, -1), (48, 1), (55, -1)], [(58, 1), (60, -1), (64, 1), (65, -1), (67, 1)]], [[(1, -1), (6, 1), (7, -1), (9, 1), (17, 1), (27, -1), (31, 1), (39, -1), (81, -1), (83, -1), (85, 2), (87, -1), (91, -1), (93, 2), (94, -1), (95, 1), (97, 1)], [(1, -1), (6, 1), (9, 1), (10, -1), (17, 1), (18, 1), (25, -1), (27, -1), (39, -1), (42, 1), (43, 1), (53, -1), (58, -1), (69, 1), (79, 1), (81, -1), (82, -1), (85, 1), (87, -1), (90, 1), (91, -1), (93, 1), (94, -1), (97, 1)]]), ([[(0, 2), (4, -1), (5, 1), (8, -1), (13, -1), (15, 1), (24, -1), (31, 1), (32, 1), (34, 1)], [(35, -1), (37, -1), (44, 1), (46, -1), (47, 1), (51, -1), (52, 1), (59, -1), (62, 1), (63, -1)], [(64, -1), (65, 1), (67, 1)]], [[(0, -2), (1, 2), (2, 1), (4, 1), (5, -2), (9, -1), (11, 1), (12, -1), (17, 1), (25, 1), (27, -1), (35, -1), (39, 1), (45, 1), (48, -1), (52, 1), (55, -1), (88, 1), (91, -1), (96, -1), (97, 1), (98, -1), (100, 2)], [(0, -1), (1, 1), (4, 1), (9, -1), (12, -1), (17, 1), (22, 1), (24, -1), (25, 1), (27, -1), (28, 1), (30, -1), (34, 1), (39, 1), (43, -1), (46, 1), (48, -1), (52, 1), (53, -1), (54, -1), (66, -1), (69, -1), (70, 1), (72, -1), (73, 1), (76, 1), (78, -1), (79, -1), (85, 1), (87, 1), (88, 1), (91, -1), (93, -1), (96, -1), (97, 1), (100, 1)]])]) (SCChunkTree.leaf [([[(0, -2), (4, 1), (5, -1), (8, 1), (13, 1), (15, -1), (24, 1), (31, -1), (32, -1), (34, -1)], [(35, 1), (37, 1), (44, -1), (46, 1), (47, -1), (51, 1), (52, -1), (59, 1), (62, -1), (63, 1)], [(64, 1), (65, -1), (67, -1)]], [[(0, 2), (1, -2), (2, -1), (4, -1), (5, 2), (9, 1), (11, -1), (12, 1), (17, -1), (25, -1), (27, 1), (35, 1), (39, -1), (45, -1), (48, 1), (52, -1), (55, 1), (88, -1), (91, 1), (96, 1), (97, -1), (98, 1), (100, -2)], [(0, 1), (1, -1), (4, -1), (9, 1), (12, 1), (17, -1), (22, -1), (24, 1), (25, -1), (27, 1), (28, -1), (30, 1), (34, -1), (39, -1), (43, 1), (46, -1), (48, 1), (52, -1), (53, 1), (54, 1), (66, 1), (69, 1), (70, -1), (72, 1), (73, -1), (76, -1), (78, 1), (79, 1), (85, -1), (87, -1), (88, -1), (91, 1), (93, 1), (96, 1), (97, -1), (100, -1)]]), ([[(1, -1), (2, -1), (3, -2), (7, -2), (9, 1), (10, 1), (11, 1), (13, 1), (14, -1), (16, 1)], [(21, 1), (23, 1), (24, -1), (25, -1), (27, -1), (35, -1), (37, -1), (42, 1), (48, -1), (55, 1)], [(58, -1), (60, 1), (64, -1), (65, 1), (67, -1)]], [[(1, 1), (6, -1), (7, 1), (9, -1), (17, -1), (27, 1), (31, -1), (39, 1), (81, 1), (83, 1), (85, -2), (87, 1), (91, 1), (93, -2), (94, 1), (95, -1), (97, -1)], [(1, 1), (6, -1), (9, -1), (10, 1), (17, -1), (18, -1), (25, 1), (27, 1), (39, 1), (42, -1), (43, -1), (53, 1), (58, 1), (69, -1), (79, -1), (81, 1), (82, 1), (85, -1), (87, 1), (90, -1), (91, 1), (93, -1), (94, 1), (97, -1)]])]))))))
def su_tree_q51_d204 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(139, 1)]], []), ([[(89, 1)]], []), ([[(74, -1)]], []), ([[(75, -1)]], [])]) (SCChunkTree.leaf [([[(55, -1), (96, -1), (98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 1), (124, -1)], [(125, -1), (126, -1), (127, 1), (128, -1), (129, 1), (130, 1), (131, 1), (132, 1), (133, 1), (134, 1)], [(135, -1), (136, -1), (137, 1), (138, -1), (139, 1), (151, -1), (153, -1), (155, -1), (157, 1), (159, -1)], [(161, -1), (162, -1), (163, -1), (164, -1), (165, 1), (166, -1), (167, -1), (168, -1), (169, -1), (170, 1)], [(171, 1)]], [[(1, -1), (2, 1), (5, 1), (9, 1), (13, -1), (21, 1), (25, 1), (37, -1), (45, -1), (48, 1), (49, -1), (52, -1), (57, -1), (61, -1), (69, -1), (73, 1), (81, -1), (85, 1), (93, 1), (98, -1)], [(1, -1), (2, 1), (5, 1), (9, 1), (13, -1), (18, -1), (21, 1), (22, -1), (24, -1), (25, 1), (28, -1), (30, -1), (34, -1), (36, 1), (40, -1), (42, 1), (46, 1), (48, 1), (52, -1), (54, -1), (58, -1), (60, 1), (64, -1), (66, 1), (70, 1), (72, 1), (76, 1), (78, 1), (82, 1), (98, -1)], [(0, -1), (2, 1), (4, 1), (5, 1), (10, 1), (20, -1), (22, -1), (28, -1), (34, -1), (38, 1), (40, -1), (46, 1), (52, -1), (56, -1), (58, -1), (64, -1), (66, 1), (70, 1), (72, 1), (76, 1), (78, 1), (80, -1), (82, 1), (86, 1), (88, -1), (90, -1), (94, 1), (96, -1), (100, 1)], [(2, -1), (4, 1), (5, 1), (14, -1), (62, -1), (72, 1), (98, 1)]]), ([[(21, -1), (33, 2), (35, 2), (74, -1), (75, -1), (76, -1), (77, 1), (78, -1), (79, 1), (80, 1)], [(81, 1), (82, 1), (83, 1), (84, 1), (85, -1), (86, -1), (87, 1), (88, -1), (89, 1), (96, 1)], [(98, 1), (100, -1), (101, -1), (102, -1), (103, 1), (104, -1), (105, -1)]], [[(3, -1), (5, 1), (11, 1), (19, 1), (27, -1), (55, -1), (61, -1), (63, -1), (69, -1), (73, 1), (79, 1), (81, -1), (85, 1), (93, 1), (95, 1), (97, 1), (99, -2)], [(1, -1), (5, 1), (9, 1), (11, 1), (13, -1), (25, 1), (37, -1), (49, -1), (57, -1), (61, -1), (65, 1), (69, -1), (73, 1), (81, -1), (85, 1), (89, -1), (93, 1), (95, 1), (97, 1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (32, -1), (33, -1), (34, 1), (35, -1), (79, -1), (83, -1), (86, 1), (89, -1), (96, -1)], [(105, 1)]], [[(1, 1), (5, -1), (11, -1), (23, 1), (65, -1), (69, 1), (89, 1)]])]) (SCChunkTree.leaf [([[(76, -1)]], []), ([[(138, 1)]], []), ([[(88, 1)]], []), ([[(137, 1)]], []), ([[(87, 1)]], []), ([[(55, 1), (100, -1), (128, 1), (130, -1), (151, 1), (162, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, -1), (28, 1), (33, 1), (35, 2), (74, -1), (75, -1), (76, -1), (77, 1), (79, 1), (81, 1)], [(82, 1), (83, 1), (84, 1), (85, -1), (86, -1), (87, 1), (88, -1), (89, 1), (96, 1), (98, 1)], [(101, -1), (102, -1), (103, 1), (104, -1), (105, -1)]], [[(3, -1), (5, 1), (19, 1), (27, -1), (35, 1), (43, 1), (55, -1), (57, -1), (63, -1), (69, -1), (79, 1), (81, -1), (83, 1), (85, 1), (87, -1), (93, 1), (97, 1), (99, -2)], [(1, -1), (5, 1), (13, -1), (25, 1), (29, 1), (35, 1), (37, -1), (49, -1), (65, 1), (69, -1), (77, -1), (81, -1), (83, 1), (85, 1), (89, -1), (93, 1), (97, 1)]])]) (SCChunkTree.leaf [([[(35, 1)]], []), ([[(28, 1)]], []), ([[(77, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (28, -1), (30, -1), (33, -1), (35, -1), (74, 1), (75, 1), (77, -1), (79, -1), (81, -1)], [(83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1), (96, -1), (98, -1), (102, 1)], [(103, -1), (104, 1), (105, 1)]], [[(3, 1), (5, -1), (19, -1), (27, 1), (43, -1), (47, -1), (51, -1), (55, 1), (57, 1), (63, 1), (69, 1), (79, -1), (81, 1), (87, 1), (93, -1), (95, 1), (97, -1), (99, 1)], [(1, 1), (5, -1), (13, 1), (25, -1), (47, -1), (65, -1), (69, 1), (77, 1), (81, 1), (93, -1), (95, 1)]]), ([[(21, -1), (33, 1), (35, 1), (36, 1), (37, -1), (75, -1), (76, -1), (77, 1), (78, -1), (80, 1)], [(82, 1), (85, -1), (87, 1), (100, -1), (101, -1), (103, 1), (104, -1)]], [[(5, 1), (23, -1), (27, -1), (47, 1), (61, -1), (73, 1), (75, 1), (81, -1), (85, 1), (87, -1), (93, 1), (99, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(21, -1), (28, 1), (33, 1), (35, 1), (74, -1), (75, -1), (77, 1), (79, 1), (81, 1), (83, 1)], [(84, 1), (85, -1), (86, -1), (87, 1), (88, -1), (89, 1), (96, 1), (98, 1), (102, -1), (103, 1)], [(104, -1), (105, -1)]], [[(3, -1), (5, 1), (15, 1), (19, 1), (27, -1), (43, 1), (45, -1), (57, -1), (63, -1), (69, -1), (79, 1), (81, -1), (83, 1), (87, -1), (91, 1), (93, 1), (95, -1), (97, 1), (99, -1)], [(1, -1), (5, 1), (13, -1), (15, 1), (41, 1), (51, -1), (65, 1), (69, -1), (81, -1), (83, 1), (95, -1)]])]) (SCChunkTree.leaf [([[(101, -1)]], []), ([[(28, -1), (77, -1), (87, -1), (104, 1)]], []), ([[(36, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (33, -1), (35, -1), (74, 1), (79, -1), (81, -1), (83, -1), (84, -1), (86, 1), (88, 1)], [(89, -1), (96, -1), (98, -1), (102, 1), (105, 1)]], [[(3, 1), (5, -1), (7, -1), (9, -1), (19, 1), (21, -1), (37, 1), (45, 1), (57, 1), (69, 1), (75, -1), (87, 1), (97, -1), (99, 1)]])]) (SCChunkTree.leaf [([[(103, 1)]], []), ([[(79, -1)]], []), ([[(84, -1)]], []), ([[(32, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 2), (33, -2), (35, -2), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1), (80, -1)], [(81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1), (96, -1)], [(98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 2)]], [[(3, 1), (5, -2), (19, -1), (27, 1), (55, 1), (61, 1), (63, 1), (69, 1), (73, -1), (79, -1), (81, 1), (85, -1), (93, -1), (97, -1), (99, 2)], [(1, 1), (5, -2), (9, -1), (13, 1), (25, -1), (37, 1), (49, 1), (57, 1), (61, 1), (65, -1), (69, 1), (73, -1), (81, 1), (85, -1), (89, 1), (93, -1), (97, -1)]]), ([[(21, 1), (32, 1), (33, -1), (34, -1), (35, -1), (36, -1), (37, 1), (75, 1), (76, 1), (77, -1)], [(78, 1), (80, -1), (81, -1), (82, -1), (85, 1), (87, -1), (88, 1), (98, -1), (100, 1), (101, 1)], [(103, -1), (104, 1)]], [[(3, -1), (5, -1), (11, 1), (39, 1), (43, 1), (47, -1), (55, 1), (63, 1), (75, -1), (79, -1), (81, 1), (85, -1), (87, 1), (91, -1), (93, -1), (99, 1)], [(3, -1), (11, 1), (13, 1), (19, 1), (25, -1), (29, -1), (47, -1), (53, -1), (63, 1), (77, 1), (81, 1), (87, 1), (93, -1)]])]) (SCChunkTree.leaf [([[(55, 1), (96, 1), (98, 1), (102, -1), (103, 1), (105, -1), (124, 1), (125, 1), (129, -1), (131, -1)], [(133, -1), (134, -1), (135, 1), (136, 1), (138, 1), (139, -1), (155, 1), (157, -1), (161, 1), (164, 1)], [(165, -1), (167, 1), (168, 1), (169, 1), (170, -1), (171, -1)]], [[(1, 1), (2, -1), (9, -1), (21, -1), (25, -1), (28, 1), (34, 1), (37, 1), (41, 1), (45, 1), (46, -1), (48, -1), (52, 1), (54, 1), (66, -1), (72, -1), (98, 1)], [(4, -1), (10, -1), (14, 1), (22, 1), (28, 1), (34, 1), (38, -1), (41, 1), (44, -1), (46, -1), (56, 1), (68, -1), (72, -1), (78, -1), (80, 1), (86, -1), (88, 1), (90, 1), (96, 1), (98, 1), (100, -1)]])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(103, 1), (135, 1)]], []), ([[(124, 1)]], []), ([[(78, -1)]], []), ([[(83, -1)]], []), ([[(21, 1), (33, -1), (35, -1), (79, -1), (83, -1), (86, 1), (89, -1), (96, -1), (105, 1)]], []), ([[(21, 1), (33, -1), (35, -1), (79, -1), (81, -1), (83, -1), (86, 1), (89, -1), (96, -1), (105, 1)]], [])]) (SCChunkTree.leaf [([[(33, 1), (55, -2), (96, -1), (98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 1)], [(124, -1), (125, -1), (126, -1), (127, 1), (128, -1), (129, 1), (130, 1), (131, 1), (132, 1), (133, 1)], [(134, 1), (135, -1), (136, -1), (137, 1), (138, -1), (139, 1), (151, -1), (153, -1), (155, -1), (157, 1)], [(159, -1), (161, -1), (162, -1), (163, -1), (164, -1), (165, 1), (166, -1), (167, -1), (168, -1), (169, -1)], [(170, 1), (171, 1)]], [[(1, -1), (2, 2), (9, 1), (11, 1), (13, -1), (21, 1), (25, 1), (35, -1), (37, -1), (45, -1), (49, -1), (55, -1), (57, -1), (61, -1), (69, -1), (73, 1), (79, 1), (81, -1), (85, 1), (93, 1), (97, 1), (98, -2)], [(1, -1), (2, 2), (9, 1), (11, 1), (13, -1), (21, 1), (22, -1), (24, -1), (25, 1), (28, -1), (30, -1), (34, -1), (35, -1), (36, 1), (37, -1), (40, -1), (42, 1), (46, 1), (48, 1), (52, -1), (54, -1), (55, -1), (58, -1), (60, 1), (64, -1), (66, 1), (70, 1), (72, 1), (76, 1), (78, 1), (79, 1), (98, -2)], [(0, -1), (2, 2), (4, 1), (6, -1), (10, 1), (11, 1), (22, -1), (28, -1), (34, -1), (35, -1), (38, 1), (40, -1), (46, 1), (52, -1), (55, -1), (56, -1), (58, -1), (60, 1), (64, -1), (66, 1), (70, 1), (72, 1), (74, -1), (76, 1), (78, 1), (79, 1), (80, -1), (82, 1), (86, 1), (88, -1), (90, -1), (94, 1), (96, -1), (98, -1), (100, 1)], [(4, 1), (10, 1), (11, 1), (14, -1), (32, -1), (35, -1), (55, -1), (56, -1), (62, -1), (72, 1), (78, 1), (79, 1)]]), ([[(55, 2), (96, 1), (98, 1), (100, -2), (101, -1), (102, -1), (103, 1), (104, -1), (105, -1), (124, 1)], [(125, 1), (126, 1), (127, -1), (128, 1), (129, -1), (130, -1), (131, -1), (132, -1), (133, -1), (134, -1)], [(135, 1), (136, 1), (137, -1), (138, 1), (139, -1), (151, 1), (153, 1), (155, 1), (157, -1), (159, 1)], [(161, 1), (162, 1), (163, 1), (164, 1), (165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1)], [(171, -1)]], [[(1, 1), (2, -2), (5, -1), (9, -1), (13, 1), (17, 1), (21, -1), (25, -1), (37, 1), (45, 1), (48, -1), (49, 1), (52, 1), (57, 1), (61, 2), (69, 1), (73, -2), (81, 1), (85, -1), (93, -1), (98, 2)], [(1, 1), (2, -2), (5, -1), (9, -1), (13, 1), (17, 1), (18, 1), (21, -1), (22, 1), (24, 1), (25, -1), (28, 1), (30, 1), (34, 1), (36, -1), (40, 1), (42, -1), (46, -1), (48, -1), (52, 1), (54, 1), (58, 1), (60, -1), (61, 1), (64, 1), (66, -1), (70, -1), (72, -1), (73, -1), (76, -1), (78, -1), (82, -1), (98, 2)], [(0, 1), (2, -2), (4, -1), (5, -1), (10, -1), (17, 1), (20, 1), (22, 1), (28, 1), (34, 1), (38, -1), (40, 1), (46, -1), (52, 1), (56, 1), (58, 1), (61, 1), (64, 1), (66, -1), (70, -1), (72, -1), (73, -1), (76, -1), (78, -1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (94, -1), (96, 1), (98, 1), (100, -1)], [(4, -1), (5, -1), (14, 1), (17, 1), (61, 1), (62, 1), (72, -1), (73, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (32, -1), (35, -1), (55, -2), (79, -1), (83, -1), (89, -1), (96, -2), (98, -1), (100, 1)], [(101, 1), (102, 1), (103, -1), (104, 1), (105, 2), (124, -1), (125, -1), (126, -1), (127, 1), (128, -1)], [(129, 1), (130, 1), (131, 1), (132, 1), (133, 1), (134, 1), (135, -1), (136, -1), (137, 1), (138, -1)], [(139, 1), (151, -1), (153, -1), (155, -1), (157, 1), (159, -1), (161, -1), (162, -1), (163, -1), (164, -1)], [(165, 1), (166, -1), (167, -1), (168, -1), (169, -1), (170, 1), (171, 1)]], [[(1, 1), (2, 2), (5, -2), (9, 1), (17, -1), (21, 2), (29, -1), (35, -1), (45, -1), (55, -1), (57, -1), (61, -1), (65, -2), (69, 1), (71, 1), (73, 1), (77, 1), (89, 2), (91, -1), (98, -2)], [(1, -1), (2, 2), (9, 1), (13, -1), (21, 2), (25, 1), (35, -1), (36, 1), (37, -1), (40, -1), (42, 1), (45, -1), (46, 1), (48, 1), (49, -1), (52, -1), (54, -1), (55, -1), (57, -1), (58, -1), (60, 1), (61, -1), (64, -1), (69, -1), (71, 1), (89, 1), (91, -1), (98, -2)], [(1, -1), (2, 2), (4, 1), (6, -1), (10, 1), (12, 1), (18, -1), (21, 1), (22, -1), (24, -1), (28, -1), (30, -1), (34, -1), (35, -1), (36, 1), (40, -1), (42, 1), (46, 1), (48, 1), (52, -1), (54, -1), (55, -1), (58, -1), (60, 1), (64, -1), (66, 1), (70, 1), (71, 1), (72, 1), (76, 1), (78, 1), (82, 1), (88, -1), (89, 1), (90, -1), (91, -1), (94, 1), (96, -1), (98, -2)], [(4, 1), (10, 1), (14, -1), (20, -1), (21, 1), (22, -1), (26, 1), (28, -1), (34, -1), (35, -1), (38, 1), (40, -1), (44, 1), (46, 1), (55, -1), (56, -1), (68, 1), (71, 1), (72, 1), (78, 1), (80, -1), (86, 1), (88, -1), (89, 1), (90, -1), (91, -1), (94, 1), (96, -1), (98, -1), (100, 1)]]), ([[(21, 1), (32, 1), (33, -1), (34, -1), (35, -1), (36, -1), (37, 1), (55, 1), (75, 1), (76, 1)], [(77, -1), (78, 1), (80, -1), (81, -1), (82, -1), (85, 1), (87, -1), (88, 1), (125, 1), (126, 1)], [(127, -1), (128, 1), (130, -1), (131, -1), (132, -1), (135, 1), (137, -1), (138, 1), (151, 1), (153, 1)], [(157, -1), (159, 1), (162, 1), (163, 1), (165, -1), (166, 1), (168, 1), (171, -1)]], [[(2, -1), (3, -1), (11, 1), (19, 1), (43, 1), (47, -1), (55, 1), (63, 1), (75, -1), (79, -1), (85, -1), (87, 1), (91, -1), (93, -1), (98, 1), (99, 1)], [(2, -1), (3, -1), (9, -1), (11, 1), (13, 1), (19, 1), (25, -1), (42, -1), (46, -1), (47, -1), (49, 1), (54, 1), (57, 1), (58, 1), (61, 1), (63, 1), (73, -1), (81, 1), (87, 1), (98, 1)], [(2, -1), (3, -1), (4, -1), (6, 1), (11, 1), (12, -1), (19, 1), (28, 1), (40, 1), (46, -1), (47, -1), (54, 1), (58, 1), (60, -1), (63, 1), (64, 1), (70, -1), (72, -1), (74, 1), (76, -1), (87, 1), (88, 1), (94, -1), (96, 1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(55, -1), (96, -1), (105, 1), (129, 1), (133, 1), (136, -1), (139, 1), (161, -1), (167, -1), (169, -1)], [(170, 1)]], [[(10, 1), (32, -1), (44, -1), (78, 1), (89, 1)]])]) (SCChunkTree.leaf [([[(84, 1), (134, 1)]], [])])))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, 2), (33, -2), (35, -2), (55, 2), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1)], [(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1)], [(124, 1), (125, 1), (126, 1), (127, -1), (128, 1), (129, -1), (130, -1), (131, -1), (132, -1), (133, -1)], [(134, -1), (135, 1), (136, 1), (137, -1), (138, 1), (139, -1), (151, 1), (153, 1), (155, 1), (157, -1)], [(159, 1), (161, 1), (162, 1), (163, 1), (165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1)], [(171, -1)]], [[(2, -2), (3, 1), (19, -1), (27, 1), (39, 1), (55, 1), (63, 1), (69, 1), (73, -1), (79, -2), (81, 1), (85, -1), (93, -1), (97, -1), (98, 2), (99, 2)], [(1, 1), (2, -2), (9, -1), (13, 1), (21, -1), (25, -1), (37, 1), (45, 1), (49, 1), (57, 1), (61, 1), (69, 1), (73, -1), (81, 1), (85, -1), (93, -1), (97, -1), (98, 2)], [(1, 1), (2, -2), (9, -1), (13, 1), (21, -1), (22, 1), (24, 1), (25, -1), (28, 1), (30, 1), (34, 1), (36, -1), (37, 1), (40, 1), (42, -1), (46, -1), (48, -1), (52, 1), (54, 1), (58, 1), (60, -1), (64, 1), (66, -1), (70, -1), (72, -1), (76, -1), (78, -1), (98, 2)], [(0, 1), (2, -2), (4, -1), (6, 1), (10, -1), (22, 1), (28, 1), (34, 1), (38, -1), (40, 1), (46, -1), (52, 1), (56, 1), (58, 1), (60, -1), (64, 1), (66, -1), (70, -1), (72, -1), (74, 1), (76, -1), (78, -1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (94, -1), (96, 1), (98, 1), (100, -1)], [(4, -1), (44, 1), (52, 1), (62, 1), (72, -1), (82, -1)]]), ([[(21, 2), (33, -2), (35, -2), (55, -1), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1)], [(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1)], [(96, -2), (98, -2), (100, 2), (101, 2), (102, 2), (103, -2), (104, 2), (105, 2), (124, -1), (125, -1)], [(126, -1), (127, 1), (128, -1), (130, 1), (131, 1), (132, 1), (133, 1), (134, 1), (135, -1), (136, -1)], [(137, 1), (138, -1), (151, -1), (153, -1), (155, -1), (157, 1), (159, -1), (162, -1), (163, -1), (164, -1)], [(165, 1), (166, -1), (168, -1), (169, -1), (170, 1), (171, 1)]], [[(2, 1), (3, 1), (5, -3), (19, -1), (27, 1), (39, 1), (55, 1), (63, 1), (69, 1), (73, -1), (79, -2), (81, 1), (85, -1), (93, -1), (97, -1), (98, -1), (99, 2)], [(1, 1), (2, 1), (5, -3), (9, -1), (13, 1), (21, -1), (25, -1), (37, 1), (45, 1), (49, 1), (57, 1), (61, 1), (69, 1), (73, -1), (81, 1), (85, -1), (93, -1), (97, -1), (98, -1)], [(1, -1), (2, 1), (5, 1), (9, 1), (13, -1), (21, 1), (25, 1), (37, -1), (45, -1), (46, 1), (48, 1), (49, -1), (52, -1), (54, -1), (57, -1), (61, -1), (69, -1), (73, 1), (81, -1), (85, 1), (98, -1)], [(1, -1), (2, 1), (5, 1), (9, 1), (10, 1), (12, 1), (13, -1), (18, -1), (22, -1), (24, -1), (28, -1), (30, -1), (36, 1), (40, -1), (42, 1), (46, 1), (48, 1), (52, -1), (54, -1), (58, -1), (60, 1), (64, -1), (69, -1), (70, 1), (72, 1), (76, 1), (78, 1), (82, 1), (88, -1), (90, -1), (98, -1)], [(1, -1), (4, 1), (5, 1), (10, 1), (14, -1), (20, -1), (22, -1), (26, 1), (28, -1), (38, 1), (40, -1), (44, 1), (46, 1), (56, -1), (69, -1), (72, 1), (78, 1), (80, -1), (86, 1), (88, -1), (90, -1), (94, 1), (96, -1)]])]) (SCChunkTree.leaf [([[(55, 1), (96, 1), (98, 1), (102, -1), (103, 1), (104, -1), (105, -1), (124, 1), (125, 1), (127, -1)], [(129, -1), (131, -1), (133, -1), (134, -1), (135, 1), (136, 1), (137, -1), (138, 1), (139, -1), (155, 1)], [(157, -1), (159, 1), (161, 1), (164, 1), (165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1)], [(171, -1)]], [[(1, 1), (2, -1), (9, -1), (13, 1), (21, -1), (25, -1), (37, 1), (40, 1), (45, 1), (46, -1), (48, -1), (52, 1), (53, -1), (54, 1), (57, 1), (60, -1), (69, 1), (98, 1)], [(0, 1), (2, -1), (4, -1), (6, 1), (10, -1), (12, -1), (22, 1), (28, 1), (34, 1), (40, 1), (46, -1), (52, 1), (53, -1), (54, 1), (56, 1), (60, -1), (66, -1), (72, -1), (78, -1), (82, -1), (86, -1), (88, 1), (90, 1), (94, -1), (96, 1), (98, 1), (100, -1)], [(4, -1), (14, 1), (26, 1), (53, -1), (62, 1), (72, -1), (74, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(101, -1), (132, -1)]], []), ([[(133, -1)]], [])]) (SCChunkTree.leaf [([[(21, -1), (32, 1), (35, 1), (55, 2), (79, 1), (83, 1), (89, 1), (96, 2), (98, 1), (100, -1)], [(101, -1), (102, -1), (103, 1), (104, -1), (105, -2), (124, 1), (125, 1), (126, 1), (127, -1), (128, 1)], [(129, -1), (130, -1), (131, -1), (132, -1), (133, -1), (134, -1), (135, 1), (136, 2), (137, -1), (138, 1)], [(139, -1), (151, 1), (153, 1), (155, 1), (157, -1), (159, 1), (161, 1), (162, 1), (163, 1), (164, 1)], [(165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1), (171, -1)]], [[(1, -1), (2, -2), (5, 2), (9, -1), (17, 1), (21, -2), (29, 1), (35, 1), (45, 1), (55, 1), (57, 1), (61, 1), (65, 2), (69, -1), (71, -1), (73, -1), (77, -1), (89, -2), (91, 1), (98, 2)], [(1, 1), (2, -2), (9, -1), (13, 1), (21, -2), (25, -1), (35, 1), (36, -1), (37, 1), (40, 1), (42, -1), (45, 1), (46, -1), (48, -1), (49, 1), (52, 1), (54, 1), (55, 1), (57, 1), (58, 1), (60, -1), (61, 1), (64, 1), (69, 1), (71, -1), (89, -1), (91, 1), (98, 2)], [(1, 1), (2, -2), (4, -1), (6, 1), (10, -2), (12, -1), (18, 1), (22, 1), (24, 1), (28, 1), (30, 1), (34, 1), (35, 1), (36, -1), (40, 1), (42, -1), (46, -1), (48, -1), (52, 1), (54, 1), (55, 1), (58, 1), (60, -1), (64, 1), (66, -1), (70, -1), (71, -1), (72, -1), (76, -1), (78, -1), (82, -1), (88, 1), (89, -1), (90, 2), (91, 1), (94, -1), (96, 1), (98, 2)], [(4, -1), (10, -2), (14, 1), (20, 1), (22, 1), (26, -1), (28, 1), (34, 1), (35, 1), (38, -1), (40, 1), (44, -1), (46, -1), (55, 1), (56, 1), (68, -1), (71, -1), (72, -1), (78, -1), (80, 1), (86, -1), (88, 1), (89, -1), (90, 2), (91, 1), (94, -1), (96, 1), (98, 1), (100, -1)]])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(169, 1)]], [])]) (SCChunkTree.leaf [([[(55, 1), (100, -1), (101, -1), (103, 1), (104, -1), (125, 1), (126, 1), (127, -1), (128, 1), (130, -1)], [(132, -1), (135, 1), (137, -1), (151, 1), (153, 1), (157, -1), (159, 1), (162, 1), (163, 1), (165, -1)], [(166, 1)]], [[(2, -1), (13, 1), (25, -1), (30, 1), (36, -1), (40, 1), (42, -1), (46, -1), (49, 1), (54, 1), (58, 1), (60, -1), (64, 1), (70, -1), (77, 1), (98, 1)], [(26, -1), (38, -1), (40, 1), (62, 1), (77, 1), (80, 1), (94, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(125, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (33, -1), (35, -1), (79, -1), (81, -1), (83, -1), (86, 1), (89, -1), (96, -1), (105, 1)], [(131, -1)]], [[(3, -1), (57, 1), (63, 1), (87, 1), (89, 1), (91, -1)]])]) (SCChunkTree.leaf [([[(168, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, 2), (33, -2), (35, -2), (57, 2), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1)], [(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1)], [(96, -1), (98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 1), (151, -1), (153, 1)], [(155, -1), (157, 2), (159, -1), (161, 1), (162, 1), (163, -1), (164, 1), (165, -1), (166, 1), (167, -1)], [(168, 1), (169, -1), (170, -1), (171, 1), (174, -1), (175, -1)]], [[(2, -2), (3, 1), (5, -2), (8, 2), (14, -2), (19, -1), (20, 2), (26, -2), (27, 1), (32, 2), (38, -2), (39, 1), (44, 2), (55, 1), (56, 2), (62, -2), (63, 1), (68, 2), (69, 1), (73, -1), (74, -2), (79, -2), (80, 2), (81, 1), (85, -1), (86, -2), (92, 2), (93, -1), (97, -1), (98, -2), (99, 2)], [(1, 1), (2, -2), (5, -2), (8, 2), (9, -1), (13, 1), (14, -2), (20, 2), (21, -1), (25, -1), (26, -2), (32, 2), (37, 1), (38, -2), (44, 2), (45, 1), (49, 1), (56, 2), (57, 1), (61, 1), (62, -2), (68, 2), (69, 1), (73, -1), (74, -2), (80, 2), (81, 1), (85, -1), (86, -2), (92, 2), (93, -1), (97, -1), (98, -2)], [(2, -2), (8, 2), (14, -2), (20, 2), (24, -1), (26, -2), (30, 1), (32, 2), (36, -1), (38, -2), (42, 1), (44, 2), (56, 2), (62, -2), (68, 2), (74, -1), (80, 2), (86, -2), (98, -1)], [(0, -1), (6, 1), (12, -2), (14, -1), (18, 1), (24, -1), (30, 1), (32, 1), (34, 1), (36, -1), (40, -1), (42, 1), (44, 1), (46, 1), (48, -1), (52, -1), (54, 2), (56, 1), (58, 1), (60, -1), (62, -1), (64, -1), (66, 1), (68, 1), (70, 1), (76, -1), (80, -1), (82, 1), (86, -1), (88, -1), (94, 1), (100, -1)]])]) (SCChunkTree.leaf [([[(126, 1)]], []), ([[(153, 1)]], []), ([[(166, -1)]], []), ([[(127, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(55, 2), (96, 1), (98, 1), (100, -2), (101, -1), (102, -1), (103, 1), (104, -1), (105, -1), (124, 1)], [(125, 1), (126, 1), (127, -1), (128, 1), (129, -1), (130, -2), (131, -1), (132, -1), (133, -1), (134, -1)], [(135, 1), (136, 1), (137, -1), (138, 1), (139, -1), (151, 1), (153, 1), (155, 1), (157, -1), (159, 1)], [(161, 1), (162, 1), (163, 1), (164, 1), (165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1)], [(171, -1)]], [[(1, 1), (2, -2), (5, -1), (9, -1), (13, 1), (17, 1), (21, -1), (25, -1), (37, 1), (45, 1), (48, -1), (49, 1), (52, 1), (57, 1), (61, 2), (69, 1), (73, -2), (81, 1), (85, -1), (93, -1), (98, 2)], [(1, 1), (2, -2), (5, -1), (9, -1), (13, 1), (17, 1), (18, 1), (21, -1), (22, 1), (24, 1), (25, -1), (28, 1), (30, 2), (34, 1), (36, -1), (40, 1), (42, -1), (46, -1), (48, -1), (52, 1), (54, 1), (58, 1), (60, -1), (64, 1), (66, -1), (70, -2), (72, -1), (73, -1), (76, -1), (78, -1), (82, -1), (98, 2)], [(0, 1), (2, -2), (4, -1), (5, -1), (10, -1), (17, 1), (20, 1), (22, 1), (28, 1), (30, 1), (34, 1), (38, -1), (40, 1), (46, -1), (52, 1), (56, 1), (58, 1), (64, 1), (66, -1), (70, -2), (72, -1), (73, -1), (76, -1), (78, -1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (94, -1), (96, 1), (98, 1), (100, -1)], [(4, -1), (5, -1), (14, 1), (17, 1), (30, 1), (62, 1), (70, -1), (72, -1), (73, -1)]])]) (SCChunkTree.leaf [([[(128, 1)]], []), ([[(151, 1)]], []), ([[(167, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, 2), (33, -2), (35, -2), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1), (80, -1)], [(81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1), (96, -1)], [(98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 1), (161, 1)]], [[(3, 1), (5, -2), (19, -1), (27, 1), (55, 1), (61, 1), (63, 1), (69, 1), (73, -1), (79, -1), (81, 1), (85, -1), (93, -1), (97, -1), (99, 2)], [(1, 1), (5, -2), (9, -1), (13, 1), (25, -1), (37, 1), (49, 1), (57, 1), (61, 1), (65, -1), (69, 1), (73, -1), (81, 1), (85, -1), (89, 1), (93, -1), (97, -1)]])]) (SCChunkTree.leaf [([[(3, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(3, 1), (21, 3), (33, -3), (35, -3), (55, -1), (57, 1), (74, 1), (75, 1), (76, 1), (77, -1)], [(78, 2), (79, -2), (80, -2), (81, -1), (82, -2), (83, -1), (84, -2), (85, 2), (86, 2), (87, -2)], [(88, 1), (89, -1), (96, -2), (98, -2), (100, 2), (101, 2), (102, 2), (103, -2), (104, 2), (105, 2)], [(124, -1), (126, -1), (127, 1), (128, -1), (129, 1), (131, 1), (133, 1), (135, -1), (151, -1), (155, -1)], [(157, 1), (159, -1), (163, -1), (167, -1), (169, -1), (171, 1), (174, -1)]], [[(3, 1), (5, -4), (8, 1), (14, -1), (16, -1), (19, -1), (20, 1), (26, -1), (31, 2), (32, 1), (33, 1), (38, -1), (39, 1), (44, 1), (55, 3), (56, 1), (62, -1), (68, 1), (74, -1), (79, -3), (80, 1), (81, 1), (84, 1), (85, -1), (86, -1), (92, 1), (93, -1), (97, -1), (98, -2), (99, 3)], [(3, 1), (5, -4), (8, 1), (13, 2), (14, -1), (16, -1), (19, -1), (20, 1), (21, -2), (25, -2), (26, -1), (32, 1), (33, 1), (37, 2), (38, -1), (39, -1), (43, 1), (44, 1), (45, 1), (49, 2), (56, 1), (57, 1), (61, 2), (62, -1), (68, 1), (69, 2), (73, -2), (74, -1), (79, 1), (80, 1), (81, 1), (84, 1), (85, -1), (86, -1), (87, -1), (91, -1), (92, 1), (93, -1), (97, -1), (98, -2), (99, 1)], [(1, -1), (8, 1), (9, 1), (14, -1), (16, -1), (20, 1), (26, -1), (32, 1), (33, 1), (38, -1), (39, -1), (43, 1), (44, 1), (45, -1), (56, 1), (57, -1), (62, -1), (68, 1), (74, -1), (79, 1), (80, 1), (81, -1), (84, 1), (85, 1), (86, -1), (87, -1), (92, 1), (93, 1), (97, 1), (98, -2)], [(1, -1), (8, 1), (9, 1), (12, 1), (14, -1), (16, -1), (18, 1), (20, 1), (22, -1), (25, -1), (26, -1), (28, -1), (30, 1), (32, 1), (33, 1), (34, -1), (38, -1), (39, -1), (40, -1), (42, 1), (43, 1), (44, 1), (52, -1), (58, -1), (60, 1), (62, -1), (64, -1), (66, 1), (68, 1), (69, 1), (72, 1), (73, -1), (74, -1), (78, 1), (79, 1), (80, 1), (84, 1), (87, -1), (88, -1), (93, 1), (98, -1)]]), ([[(3, -1), (21, -1), (33, 1), (35, 1), (39, 1), (55, -1), (57, 1), (75, -1), (80, 1), (82, 1)], [(84, 1), (86, -1), (87, 1), (88, -1), (89, 1), (125, -1), (130, 1), (132, 1), (134, 1), (136, -1)], [(137, 1), (138, -1), (139, 1), (151, -1), (155, -1), (157, 1), (159, -1), (163, -1), (167, -1), (169, -1)], [(171, 1), (175, -1)]], [[(3, -1), (8, 1), (14, -1), (16, 1), (19, 1), (20, 1), (26, -1), (27, -1), (32, 1), (33, -1), (38, -1), (43, 1), (44, 1), (49, -1), (56, 1), (61, -1), (62, -1), (63, -1), (67, 2), (68, 1), (74, -1), (75, -1), (79, 1), (80, 1), (84, -1), (86, -1), (87, -1), (91, 1), (92, 1), (93, 1), (98, -2), (99, -1)], [(1, -1), (8, 1), (9, 1), (10, 1), (13, -1), (14, -1), (16, 1), (18, -1), (20, 1), (24, -1), (26, -1), (30, -1), (32, 1), (33, -1), (38, -1), (44, 1), (46, 1), (54, -1), (56, 1), (62, -1), (67, 2), (68, 1), (70, 1), (74, -1), (76, 1), (80, 1), (82, 1), (84, -1), (86, -1), (90, -1), (92, 1), (98, -2)], [(0, -1), (4, 1), (10, 1), (12, -1), (14, -1), (16, 1), (22, 1), (24, -1), (33, -1), (34, 1), (36, -1), (46, 1), (48, -1), (58, 1), (60, -1), (62, -1), (67, 2), (70, 1), (82, 1), (84, -1), (94, 1), (96, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (33, -1), (35, -1), (55, 1), (57, -1), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1)], [(80, -1), (88, 1), (89, -1), (101, -1), (125, 1), (126, 1), (127, -1), (128, 1), (130, -1), (132, -1)], [(138, 1), (139, -1), (151, 1), (155, 1), (157, -1), (159, 1), (163, 1), (167, 1), (169, 1), (171, -1)]], [[(3, 1), (8, -1), (14, 1), (19, -1), (20, -1), (26, 1), (27, 1), (32, -1), (38, 1), (39, 1), (44, -1), (56, -1), (62, 1), (68, -1), (73, -1), (74, 1), (79, -1), (80, -1), (81, 1), (85, -1), (86, 1), (92, -1), (93, -1), (97, -1), (98, 2), (99, 1)], [(1, 1), (8, -1), (9, -1), (14, 1), (17, -1), (20, -1), (24, 1), (26, 1), (27, 1), (30, 1), (32, -1), (36, -1), (38, 1), (40, 1), (42, -1), (44, -1), (46, -1), (53, 1), (54, 1), (56, -1), (58, 1), (60, -1), (62, 1), (64, 1), (68, -1), (70, -1), (74, 1), (76, -1), (80, -1), (85, -1), (86, 1), (91, 1), (92, -1), (97, -1), (98, 2)]])]) (SCChunkTree.leaf [([[(5, 1)]], [])])))))))
def tree_q51_d204 : SpFarkasTree := (SpFarkasTree.branch 66 (-1) (SpFarkasTree.branch 65 (-1) (SpFarkasTree.branch 38 0 (SpFarkasTree.branch 39 (-1) (SpFarkasTree.branch 29 0 (SpFarkasTree.branch 28 0 (SpFarkasTree.branch 24 0 (SpFarkasTree.leaf 1 [(1, -1), (2, 1), (4, 1), (5, 1), (7, 1), (9, 1), (10, -1), (11, 1), (13, -1), (14, 1), (20, 1), (21, 1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, 1), (32, -1), (36, -1), (39, -1), (41, 1), (45, 1), (46, 1), (47, -1), (51, 1), (52, 1), (53, -1), (56, -1), (58, 1), (59, 1), (60, -1), (61, 1), (62, -1), (65, 1), (66, -1), (67, 1), (69, 1), (70, -1), (71, 1), (72, -1), (73, -1), (77, 1), (78, -1), (79, -1), (81, 1), (85, -1), (86, -1), (88, -1), (89, 1), (91, 1), (93, 1), (94, 1), (97, -1), (99, -1), (100, 1)] [(24, 2), (28, 2), (29, 3), (38, 1), (39, 2), (65, 6), (66, 2)] []) (SpFarkasTree.leaf 3 [(1, -3), (2, 3), (3, -2), (4, 3), (5, 3), (7, 1), (9, 3), (10, -3), (11, 1), (12, -3), (13, -3), (14, 1), (15, -2), (17, -1), (18, -3), (19, 1), (20, 1), (21, 3), (23, -2), (24, -3), (26, -3), (27, -3), (28, -2), (29, -3), (30, -2), (31, 1), (32, -3), (35, -2), (36, -3), (37, -3), (39, -2), (41, 1), (43, -3), (44, 1), (45, 2), (47, 1), (48, -3), (49, -3), (51, -2), (53, -1), (54, -3), (56, -2), (57, -3), (58, 3), (60, -3), (61, 3), (62, 3), (65, 3), (66, -1), (67, 3), (68, 2), (69, 1), (70, -3), (71, 3), (72, 1), (73, -3), (74, -2), (75, -3), (77, -3), (78, -2), (79, -3), (81, 3), (83, 1), (85, -3), (86, -2), (88, 2), (89, 3), (90, 3), (91, 2), (92, 1), (93, 3), (94, 3), (95, 2), (97, -3), (99, -1), (100, 3)] [(28, 8), (29, 6), (38, 2), (39, 9), (65, 9), (66, 6)] [(24, 5)])) (SpFarkasTree.leaf 1 [(1, -1), (2, -1), (5, -1), (6, -1), (7, 1), (10, -1), (13, -1), (18, -1), (21, 1), (23, -1), (25, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, 1), (34, 1), (35, 1), (36, -1), (37, -1), (39, -1), (43, -1), (46, 1), (47, -1), (48, -1), (49, -1), (56, -1), (57, -1), (58, 1), (59, 1), (60, -1), (61, 1), (65, -1), (67, 1), (68, -1), (69, 1), (70, 1), (73, -1), (75, -1), (76, 1), (79, 1), (81, 1), (83, -1), (85, -1), (86, -1), (88, 1), (89, 1), (90, -1), (93, 1), (95, -1), (97, -1), (99, -1), (100, 1)] [(29, 2), (38, 3), (39, 1), (65, 6), (66, 2)] [(28, 2)])) (SpFarkasTree.leaf 1 [(1, -1), (2, 1), (5, 1), (10, -1), (13, -1), (14, -1), (21, 1), (24, -1), (25, -1), (26, -1), (27, -1), (29, 1), (30, -1), (31, 1), (32, -1), (35, -1), (36, -1), (37, -1), (39, -1), (47, 1), (49, -1), (58, 1), (59, -1), (60, -1), (61, 1), (62, 1), (65, -1), (66, -1), (67, 1), (69, 1), (70, -1), (73, -1), (74, -1), (75, -1), (77, -1), (79, -1), (81, 1), (82, 1), (83, 1), (85, -1), (88, 1), (94, 1), (95, 1), (99, -1), (100, 1)] [(38, 1), (39, 2), (65, 4), (66, 2)] [(29, 2)])) (SpFarkasTree.branch 37 0 (SpFarkasTree.leaf 2 [(1, -2), (2, 2), (3, -2), (4, 2), (5, 2), (6, -2), (9, 2), (10, 2), (11, 1), (12, -2), (13, -2), (15, -2), (21, -2), (23, 1), (25, -2), (27, -2), (30, -2), (32, -2), (35, -1), (36, -2), (37, -2), (39, -2), (43, 2), (44, 2), (45, 2), (47, 1), (48, -2), (49, -2), (51, -2), (54, -2), (56, 2), (57, 2), (58, 2), (59, -1), (60, -2), (61, 2), (63, -2), (65, -2), (66, -2), (67, 2), (69, 2), (70, -2), (71, 1), (72, -2), (73, -2), (76, 2), (78, -2), (79, 2), (81, 2), (82, 2), (83, 1), (85, -2), (90, 2), (91, 2), (93, 2), (95, 1), (97, -2), (100, 2)] [(37, 4), (38, 2), (65, 18), (66, 4)] [(39, 2)]) (SpFarkasTree.branch 48 0 (SpFarkasTree.branch 36 (-1) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (7, 2), (8, 2), (10, -2), (11, 1), (13, 2), (17, 2), (18, -2), (21, -2), (23, -1), (24, -2), (25, -2), (28, -2), (29, 2), (30, -2), (31, 2), (35, 1), (36, -2), (37, -2), (39, -2), (41, 2), (43, -2), (45, 2), (47, 1), (48, -2), (49, -2), (53, 2), (54, -2), (55, 2), (56, -2), (57, 2), (58, 2), (59, 1), (60, -2), (61, 2), (62, 2), (66, -2), (67, 2), (69, 2), (70, 2), (71, 1), (72, 2), (73, -2), (74, -2), (75, -2), (77, -2), (78, -2), (80, -2), (81, 2), (83, 1), (85, -2), (86, -2), (87, 2), (88, 2), (89, 2), (93, 2), (94, -2), (95, -1), (97, -2), (99, -2)] [(36, 6), (38, 6), (48, 2), (65, 8), (66, 4)] [(37, 2), (39, 2)]) (SpFarkasTree.branch 59 0 (SpFarkasTree.branch 29 (-1) (SpFarkasTree.leaf 2 [(0, -1), (1, -2), (2, -2), (4, 2), (5, -2), (7, 2), (9, 2), (10, -2), (12, -2), (13, -2), (14, 2), (19, 2), (20, 2), (21, -2), (28, 2), (29, -2), (30, -2), (31, 2), (32, 1), (34, 2), (35, 2), (36, -2), (38, 2), (45, 2), (47, -2), (49, -2), (52, 2), (54, -2), (55, 2), (57, -2), (58, 2), (59, 2), (60, -2), (61, 2), (65, 2), (67, 2), (68, -1), (69, 2), (73, -2), (76, 2), (77, 2), (78, -2), (80, 2), (81, 2), (83, -2), (85, -2), (87, -2), (88, -2), (90, -1), (93, 2), (94, 2), (95, -2), (97, -2), (99, -2), (100, 1)] [(29, 4), (38, 6), (48, 5), (59, 2), (65, 12), (66, 4)] [(36, 4), (37, 4), (39, 6)]) (SpFarkasTree.branch 28 (-1) (SpFarkasTree.leaf 1 [(1, -1), (2, 1), (3, -1), (4, 1), (5, 1), (6, -1), (9, 1), (10, -1), (13, -1), (15, -1), (21, -1), (23, 1), (25, -1), (27, -1), (29, 1), (30, -1), (32, -1), (35, -1), (36, -1), (39, -1), (43, 1), (45, 1), (46, 1), (47, 1), (48, -1), (49, -1), (51, -1), (56, 1), (57, -1), (58, 1), (59, -1), (60, -1), (61, 1), (65, 1), (67, 1), (68, 1), (70, -1), (71, 1), (72, -1), (73, -1), (76, 1), (78, -1), (79, -1), (81, 1), (83, 1), (85, -1), (88, 1), (89, -1), (90, 1), (91, 1), (93, 1), (95, 1), (97, -1), (100, 1)] [(28, 3), (38, 1), (48, 2), (65, 6), (66, 2)] [(29, 1), (36, 2), (39, 1)]) (SpFarkasTree.branch 24 0 (SpFarkasTree.leaf 2 [(1, -2), (4, 2), (5, -2), (7, 2), (9, 2), (10, -2), (11, -2), (13, -2), (19, 2), (20, 2), (21, -2), (25, -2), (26, -2), (28, 2), (29, 2), (30, -2), (31, 2), (32, 1), (34, 1), (38, 2), (41, 2), (43, 2), (45, 2), (47, -2), (48, -2), (51, 2), (53, -2), (54, -2), (55, 2), (56, 2), (57, -2), (58, 2), (59, 2), (60, -2), (61, 2), (64, 2), (65, -2), (66, -1), (67, 2), (68, -1), (69, 2), (71, -2), (72, -2), (73, -2), (77, 2), (78, -2), (81, 2), (85, -2), (87, -2), (88, -2), (89, -2), (90, -1), (93, 2), (94, 2), (97, -2), (98, 2), (99, -2), (100, 2)] [(24, 4), (38, 6), (48, 7), (59, 2), (65, 16), (66, 4)] [(28, 4), (29, 2), (36, 6), (37, 4), (39, 8)]) (SpFarkasTree.leaf 6 [(0, -2), (1, -2), (2, -6), (4, 6), (5, -6), (6, -1), (7, 6), (8, 4), (9, 6), (10, -6), (11, -4), (12, -4), (13, -6), (14, -5), (17, 4), (19, 6), (20, -1), (21, -6), (23, 2), (26, 4), (28, 6), (29, 6), (30, -6), (31, 6), (32, 6), (34, 6), (35, 6), (36, -6), (37, -6), (38, 5), (40, 6), (41, -4), (43, 6), (45, 6), (47, 2), (48, -5), (49, -6), (51, -4), (52, 1), (53, 4), (54, -6), (55, 6), (56, 6), (57, -6), (58, 6), (59, -2), (61, 6), (62, 5), (65, -6), (67, 6), (68, -4), (69, 6), (71, -4), (72, -6), (73, -6), (75, -6), (76, 6), (78, -6), (80, 3), (81, 6), (82, 6), (83, -2), (85, -6), (86, 1), (87, -6), (88, 6), (89, -6), (90, -4), (93, 6), (94, 5), (95, -2), (97, -6), (99, -2)] [(38, 22), (48, 24), (59, 10), (65, 38), (66, 12)] [(24, 10), (28, 16), (29, 12), (36, 18), (37, 16), (39, 28)])))) (SpFarkasTree.leaf 6 [(1, -4), (2, 6), (4, 3), (5, 6), (6, -6), (7, 6), (8, -6), (9, 6), (10, -6), (13, -6), (14, -1), (17, -6), (18, -5), (19, 6), (20, -2), (21, -6), (23, 4), (25, -6), (28, 6), (29, -4), (30, -6), (31, 4), (32, -4), (35, -6), (36, -6), (37, -6), (39, 6), (41, -2), (42, -4), (43, 6), (45, 6), (46, 6), (47, 2), (48, -6), (49, -6), (51, -2), (53, -4), (55, 6), (56, 4), (57, -6), (59, -2), (61, 6), (62, -2), (63, -2), (65, -4), (66, -6), (67, 6), (69, 6), (70, 6), (71, -2), (72, -6), (73, -6), (74, 4), (75, -4), (76, 6), (77, 2), (78, -6), (82, 1), (85, -4), (86, 3), (87, -6), (88, 6), (89, -4), (93, 6), (95, 6), (96, -3), (97, -6), (99, -4), (100, 4)] [(48, 12), (65, 40), (66, 12)] [(36, 18), (39, 12), (59, 18)]))) (SpFarkasTree.leaf 1 [(1, -1), (2, 1), (4, 1), (5, 1), (7, 1), (9, 1), (10, 1), (11, 1), (13, -1), (18, -1), (21, -1), (22, 1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, 1), (30, -1), (31, 1), (32, -1), (36, -1), (37, -1), (39, -1), (45, 1), (46, 1), (48, -1), (49, -1), (56, -1), (58, 1), (60, -1), (61, 1), (65, -1), (66, -1), (67, 1), (69, 1), (70, -1), (71, 1), (72, -1), (73, -1), (74, -1), (75, -1), (79, -1), (81, 1), (85, -1), (86, -1), (88, 1), (89, 1), (90, -1), (91, 1), (93, 1), (94, 1), (97, -1), (99, -1), (100, 1)] [(38, 1), (65, 6), (66, 2)] [(48, 3)])))) (SpFarkasTree.branch 36 (-1) (SpFarkasTree.leaf 1 [(1, -1), (2, 1), (5, 1), (7, 1), (9, 1), (10, -1), (12, -1), (17, -1), (20, 1), (21, -1), (23, -1), (25, -1), (27, -1), (28, -1), (29, 1), (30, 1), (31, 1), (32, -1), (35, -1), (37, -1), (38, -1), (41, 1), (45, 1), (46, 1), (49, -1), (52, 1), (53, -1), (56, -1), (57, 1), (58, 1), (59, 1), (61, -1), (64, 1), (65, -1), (66, -1), (67, 1), (69, 1), (73, -1), (74, 1), (75, -1), (76, 1), (77, -1), (78, -1), (79, -1), (82, 1), (85, -1), (86, -1), (87, 1), (89, 1), (91, 1), (92, 1), (93, 1), (95, 1), (96, -1), (97, -1), (99, -1), (100, 1)] [(36, 2), (65, 4), (66, 2)] [(38, 2)]) (SpFarkasTree.leaf 2 [(1, -2), (2, 2), (3, -2), (5, 2), (9, 2), (11, 1), (13, -2), (15, -2), (17, -2), (20, -2), (23, 1), (24, -2), (25, -2), (26, -2), (28, 2), (30, 2), (32, -2), (35, -1), (37, -2), (39, 2), (41, -2), (43, 2), (45, 2), (46, 2), (47, -1), (49, -2), (51, -2), (52, 2), (53, -2), (57, -2), (58, 2), (59, -1), (60, 2), (61, -2), (62, -2), (63, -2), (65, -2), (66, -2), (67, 2), (69, 2), (70, -2), (71, 1), (72, -2), (77, 2), (78, -2), (79, -2), (81, -2), (82, 2), (83, -1), (85, -2), (87, -2), (88, 2), (91, 2), (92, 2), (93, 2), (94, 2), (95, 1), (96, -2), (97, -2), (100, 2)] [(65, 10), (66, 4)] [(36, 6), (38, 6)]))) (SpFarkasTree.branch 38 (-1) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (3, 2), (4, -2), (5, -2), (8, 2), (9, -2), (13, 2), (15, 2), (17, 2), (18, 2), (25, 2), (26, 2), (27, 2), (32, 2), (33, -2), (35, 2), (36, 2), (37, 2), (43, -2), (45, -2), (46, -2), (48, 2), (49, 2), (50, 1), (51, 2), (53, 2), (57, -2), (58, -2), (61, 2), (63, 2), (65, 2), (66, 2), (67, 2), (69, -2), (70, 2), (72, 2), (73, 2), (76, -2), (78, 2), (79, 2), (84, 2), (85, 2), (88, -2), (91, -2), (93, -2), (94, -2), (95, -2), (97, 2), (98, 2)] [(38, 4), (66, 6)] [(65, 14)]) (SpFarkasTree.branch 39 0 (SpFarkasTree.leaf 2 [(1, 2), (2, 2), (4, -2), (5, 2), (6, 2), (7, -2), (9, -2), (10, -2), (11, 1), (13, 2), (16, -2), (21, 2), (23, 1), (25, 2), (27, 2), (30, 2), (31, -2), (33, -2), (34, -2), (35, -1), (36, 2), (37, 2), (39, 2), (43, -2), (45, -2), (46, -2), (47, 1), (49, 2), (50, -1), (52, -2), (57, -2), (58, -2), (59, -1), (60, 2), (61, -2), (65, -2), (67, 2), (68, 2), (69, -2), (70, -2), (71, 1), (72, 2), (73, 2), (75, 2), (76, -2), (78, 2), (79, -2), (81, -2), (82, -2), (83, 1), (85, 2), (88, -2), (90, 2), (91, -2), (93, -2), (95, 1), (97, 2), (99, 2), (100, -2)] [(39, 6), (66, 6)] [(38, 6), (65, 20)]) (SpFarkasTree.leaf 2 [(1, 2), (2, -2), (4, -2), (5, -2), (7, -2), (9, -2), (10, 2), (11, -2), (13, 2), (16, -2), (21, -2), (24, 2), (25, 2), (26, 2), (27, 2), (28, 2), (29, -2), (31, -2), (32, 2), (33, -2), (37, 2), (39, 2), (45, -2), (46, -2), (49, 2), (50, -1), (52, -2), (56, 2), (58, -2), (60, 2), (61, -2), (64, -2), (65, 2), (66, 2), (67, 2), (69, -2), (71, -2), (72, 2), (73, 2), (74, 2), (75, 2), (78, 2), (79, 2), (81, -2), (82, -2), (85, 2), (86, 2), (88, -2), (89, -2), (91, -2), (93, -2), (94, -2), (97, 2), (99, 2), (100, -2)] [(66, 6)] [(38, 2), (39, 4), (65, 14)])))) (SpFarkasTree.branch 65 (-1) (SpFarkasTree.branch 38 0 (SpFarkasTree.branch 39 (-1) (SpFarkasTree.leaf 2 [(1, -2), (2, 2), (4, 2), (5, 2), (7, 2), (9, 2), (10, -2), (11, 2), (13, -2), (16, 2), (21, 2), (24, -2), (25, -2), (26, -2), (27, -2), (28, -2), (29, 2), (31, 2), (32, -2), (33, 2), (37, -2), (39, -2), (45, 2), (46, 2), (49, -2), (50, 1), (52, 2), (56, -2), (58, 2), (60, -2), (61, 2), (64, 2), (65, -2), (66, -2), (67, -2), (69, 2), (71, 2), (72, -2), (73, -2), (74, -2), (75, -2), (78, -2), (79, -2), (81, 2), (82, 2), (85, -2), (86, -2), (88, 2), (89, 2), (91, 2), (93, 2), (94, 2), (97, -2), (99, -2), (100, 2)] [(38, 2), (39, 4), (65, 14)] [(66, 6)]) (SpFarkasTree.leaf 2 [(1, -2), (4, 2), (5, -2), (7, 2), (9, 2), (10, 2), (11, -1), (13, -2), (16, 2), (21, -2), (23, -1), (24, -2), (25, -2), (26, -2), (27, -2), (30, -2), (31, 2), (33, 2), (35, 1), (37, -2), (39, -2), (43, 2), (45, 2), (46, 2), (47, -1), (49, -2), (50, 1), (52, 2), (57, 2), (58, 2), (59, 1), (60, -2), (61, 2), (64, 2), (65, 2), (66, -2), (67, -2), (68, -2), (69, 2), (70, 2), (71, -1), (72, -2), (73, -2), (74, -2), (75, -2), (78, -2), (79, 2), (81, 2), (82, 2), (83, -1), (85, -2), (88, 2), (90, -2), (91, 2), (93, 2), (94, 2), (95, -1), (97, -2), (98, 2), (99, -2), (100, 2)] [(38, 6), (65, 20)] [(39, 6), (66, 6)])) (SpFarkasTree.leaf 2 [(1, -2), (2, 2), (4, 2), (5, 2), (7, 2), (9, 2), (11, 2), (12, -2), (13, -2), (14, 2), (17, -2), (18, -2), (21, -2), (25, -2), (29, 2), (30, 2), (31, 2), (32, -2), (33, 2), (37, -2), (39, 2), (41, -2), (44, 2), (45, 2), (46, 2), (47, -2), (48, -2), (49, -2), (50, -1), (53, -2), (57, 2), (58, 2), (60, 2), (61, -2), (62, -2), (65, -2), (66, -2), (67, -2), (69, 2), (70, -2), (71, 2), (72, -2), (74, 2), (75, -2), (76, 2), (77, 2), (78, -2), (79, -2), (80, 2), (81, -2), (83, -2), (84, -2), (85, -2), (87, -2), (89, 2), (90, 2), (91, 2), (92, 2), (93, 2), (94, 2), (97, -2), (99, -2), (100, 2)] [(65, 10)] [(38, 6), (66, 6)])) (SpFarkasTree.branch 38 (-1) (SpFarkasTree.branch 36 0 (SpFarkasTree.leaf 2 [(1, 2), (2, -2), (5, -2), (7, -2), (9, -2), (11, -1), (13, 2), (17, 2), (20, 2), (23, -1), (24, 2), (25, 2), (26, 2), (28, -2), (30, -2), (31, -2), (32, 2), (35, 1), (37, 2), (39, -2), (41, 2), (43, -2), (45, -2), (46, -2), (47, 1), (49, 2), (52, -2), (53, 2), (57, 2), (58, -2), (59, 1), (60, -2), (61, 2), (62, 2), (65, 2), (66, 2), (67, -2), (69, -2), (70, 2), (71, -1), (72, 2), (75, 2), (77, -2), (78, 2), (79, 2), (81, 2), (82, -2), (83, 1), (85, 2), (87, 2), (88, -2), (91, -2), (92, -2), (93, -2), (94, -2), (95, -1), (96, 2), (97, 2), (99, 2), (100, -2)] [(36, 6), (38, 6)] [(65, 10), (66, 4)]) (SpFarkasTree.leaf 1 [(1, 1), (2, -1), (4, -1), (5, -1), (6, -1), (7, -1), (9, -1), (10, 1), (17, 1), (19, -1), (20, -1), (21, 1), (23, 1), (24, 1), (25, 1), (26, 1), (28, 1), (29, -1), (30, -1), (31, -1), (32, 1), (35, 1), (37, 1), (39, -1), (41, -1), (43, 1), (45, -1), (46, -1), (49, 1), (52, -1), (53, 1), (55, -1), (56, 1), (57, -1), (58, -1), (59, -1), (61, 1), (62, -1), (64, -1), (65, 1), (66, 1), (67, -1), (69, -1), (73, 1), (75, 1), (77, 1), (78, 1), (82, -1), (85, 1), (86, 1), (88, -1), (89, -1), (92, -1), (93, -1), (94, -1), (95, -1), (97, 1), (99, 1), (100, -1)] [(38, 2)] [(36, 2), (65, 4), (66, 2)])) (SpFarkasTree.branch 39 0 (SpFarkasTree.branch 37 0 (SpFarkasTree.branch 59 (-1) (SpFarkasTree.leaf 2 [(1, 2), (2, -2), (4, -2), (5, -2), (6, 2), (7, -2), (8, 2), (9, -2), (10, -2), (13, 2), (14, -1), (17, 2), (18, 2), (19, -2), (21, 2), (25, 2), (28, -1), (30, 2), (31, -2), (34, -2), (35, 2), (36, 2), (37, 2), (39, -2), (42, 2), (45, -2), (46, -2), (48, 1), (49, 2), (52, -1), (53, 2), (55, -2), (57, -2), (61, -2), (65, 2), (67, -2), (68, -2), (69, -2), (70, -2), (72, 1), (73, 2), (74, -2), (75, 2), (76, -2), (78, 2), (85, 2), (86, -1), (87, 2), (88, -2), (90, -2), (93, -2), (95, -2), (97, 2), (99, 2), (100, -2)] [(39, 2), (59, 6)] [(65, 12), (66, 4)]) (SpFarkasTree.branch 36 0 (SpFarkasTree.branch 48 (-1) (SpFarkasTree.leaf 1 [(1, 1), (2, -1), (4, -1), (5, -1), (6, 1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (13, 1), (18, 1), (21, 1), (22, -1), (24, 1), (25, 1), (27, 1), (28, 1), (29, -1), (31, -1), (32, 1), (36, 1), (37, 1), (39, 1), (45, -1), (46, -1), (48, 1), (49, 1), (56, 1), (57, 1), (58, -1), (60, 1), (61, -1), (65, 1), (66, 1), (67, -1), (69, -1), (71, -1), (72, 1), (73, 1), (75, 1), (79, 1), (81, -1), (85, 1), (86, 1), (88, -1), (89, -1), (90, 1), (91, -1), (92, -1), (93, -1), (97, 1), (99, 1), (100, -1)] [(36, 1), (48, 3)] [(38, 1), (65, 6), (66, 2)]) (SpFarkasTree.branch 29 0 (SpFarkasTree.branch 35 0 (SpFarkasTree.branch 28 0 (SpFarkasTree.branch 24 0 (SpFarkasTree.leaf 6 [(1, 2), (2, 1), (4, -6), (5, 6), (7, -6), (8, -4), (9, -6), (10, 6), (11, 4), (12, 6), (13, 6), (17, -4), (18, 6), (20, -2), (21, 6), (23, -2), (24, 4), (27, 6), (28, -6), (29, -6), (30, 6), (31, -6), (32, -4), (34, -1), (35, -6), (36, 1), (37, 6), (39, 6), (41, 4), (45, -6), (46, -6), (47, -2), (48, 6), (49, 6), (51, 4), (53, -4), (56, -6), (57, 6), (58, -6), (59, 2), (60, 6), (61, -6), (64, -5), (65, 6), (66, 5), (67, -6), (68, 6), (69, -6), (71, 4), (72, 6), (73, 6), (74, 4), (75, 6), (76, -2), (78, 6), (80, -6), (81, -6), (83, 2), (85, 6), (86, -6), (88, -4), (89, 6), (90, 6), (91, -6), (93, -6), (94, -6), (95, 2), (97, 6), (98, -5), (99, 2), (100, -2)] [(24, 10), (28, 16), (29, 12), (35, 12), (36, 18), (37, 10), (39, 28)] [(38, 22), (48, 22), (59, 10), (65, 32), (66, 12)]) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (2, 2), (4, -1), (5, 2), (6, 2), (7, -2), (9, -2), (10, 2), (11, 2), (13, 2), (14, -1), (20, -2), (21, 2), (25, 2), (27, 2), (28, -2), (29, -2), (30, 2), (31, -2), (36, 2), (39, 2), (41, -2), (42, 2), (45, -2), (46, -2), (47, 2), (48, 1), (51, -2), (52, -1), (53, 2), (56, -2), (57, 2), (59, -2), (60, 2), (61, -2), (62, 2), (65, 2), (66, 2), (67, -2), (68, 2), (69, -2), (71, 2), (72, 2), (73, 2), (74, -2), (77, -2), (78, 2), (81, -2), (85, 2), (86, -1), (88, 2), (89, 2), (90, 2), (91, -2), (93, -2), (96, 1), (97, 2), (99, 2)] [(28, 4), (29, 2), (35, 4), (36, 6), (37, 2), (39, 8)] [(24, 4), (38, 6), (48, 6), (59, 2), (65, 14), (66, 4)])) (SpFarkasTree.leaf 1 [(1, 1), (2, -1), (3, 1), (4, -1), (5, -1), (9, -1), (10, 1), (13, 1), (15, 1), (21, 1), (22, -1), (23, -1), (24, 1), (25, 1), (26, 1), (27, 1), (28, -1), (29, -1), (32, 1), (35, 1), (38, -1), (39, 1), (45, -1), (47, -1), (48, 1), (49, 1), (51, 1), (54, 1), (56, -1), (57, 1), (58, -1), (59, 1), (60, 1), (61, -1), (62, -1), (64, -1), (65, -1), (67, -1), (68, -1), (71, -1), (73, 1), (74, 1), (79, 1), (81, -1), (83, -1), (85, 1), (88, -1), (89, 1), (91, -1), (93, -1), (94, -1), (95, -1), (97, 1), (100, -1)] [(29, 1), (35, 1), (36, 2), (39, 1)] [(28, 3), (38, 1), (48, 1), (65, 5), (66, 2)])) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (8, -1), (10, 1), (13, 1), (14, -1), (15, 1), (17, -1), (18, 1), (21, 1), (23, 1), (25, 1), (29, -1), (30, 1), (35, -1), (36, 1), (37, 1), (39, 1), (43, -1), (44, -1), (45, -1), (46, -1), (47, 1), (48, 1), (55, -1), (57, 1), (58, -1), (60, 1), (61, -1), (67, -1), (71, -1), (72, -1), (73, 1), (75, 1), (78, 1), (81, -1), (85, 1), (87, 1), (88, -1), (89, -1), (90, -1), (93, -1), (95, 1), (97, 1)] [(37, 2), (39, 1)] [(35, 3), (38, 4), (48, 2), (59, 2), (65, 7), (66, 2)])) (SpFarkasTree.leaf 3 [(0, 3), (1, 3), (2, 2), (3, 2), (4, -3), (5, 2), (7, -1), (9, -3), (10, 3), (11, -1), (12, 3), (13, 3), (14, -3), (15, 2), (20, -3), (21, 3), (23, 2), (25, 2), (27, 3), (28, 3), (29, 3), (30, 3), (31, -1), (32, 2), (34, 2), (35, -3), (36, 3), (39, 3), (43, 2), (45, -3), (46, -3), (47, 3), (49, 3), (51, 2), (52, -3), (56, 3), (57, 3), (58, -3), (59, -3), (60, 3), (61, -3), (62, 1), (66, 3), (67, -3), (68, 2), (69, -1), (71, -3), (72, 1), (73, 3), (76, -3), (77, -1), (78, 3), (80, -3), (81, -3), (83, 3), (85, 3), (86, 3), (88, 1), (89, -3), (90, 2), (91, -3), (93, -3), (94, -3), (95, 3), (97, 3), (99, 1)] [(36, 1), (37, 2), (39, 3)] [(29, 9), (38, 8), (48, 1), (59, 2), (65, 16), (66, 6)]))) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (2, 1), (5, 1), (7, -1), (8, -1), (10, -1), (13, -1), (17, -1), (21, 1), (23, 1), (24, 1), (25, 1), (28, 1), (29, -1), (30, 1), (31, -1), (32, -1), (34, -1), (35, -1), (36, 1), (37, 1), (39, 1), (41, -1), (43, 1), (45, -1), (49, 1), (52, -1), (53, -1), (54, 1), (55, -1), (56, 1), (57, -1), (58, -1), (59, -1), (60, 1), (61, -1), (62, -1), (65, -1), (67, -1), (69, -1), (72, -1), (73, 1), (74, 1), (75, 1), (77, 1), (78, 1), (80, 1), (81, -1), (82, -1), (85, 1), (86, 1), (87, -1), (88, -1), (89, -1), (93, -1), (94, 1), (95, 1), (97, 1), (99, 1)] [(37, 2), (39, 2)] [(36, 3), (38, 4), (59, 2), (65, 4), (66, 2)]))) (SpFarkasTree.leaf 2 [(1, 2), (2, -2), (4, -2), (5, -2), (6, 2), (7, -2), (9, -2), (11, -1), (12, 2), (13, 2), (21, 2), (23, -1), (25, 2), (27, 2), (31, -2), (32, 2), (35, 1), (37, 2), (39, 2), (43, -2), (44, -2), (47, -1), (48, 2), (49, 2), (54, 2), (55, 2), (56, -2), (57, -2), (58, -2), (59, 1), (60, 2), (61, -2), (65, 2), (66, 2), (67, -2), (69, -2), (70, 2), (71, -1), (72, 2), (75, 2), (76, -2), (79, -2), (81, -2), (82, -2), (83, -1), (85, 2), (90, -2), (91, -2), (93, -2), (95, -1), (97, 2), (99, 2), (100, -2)] [] [(37, 6), (65, 16), (66, 4)])) (SpFarkasTree.branch 24 0 (SpFarkasTree.branch 28 (-1) (SpFarkasTree.leaf 1 [(2, 1), (4, -1), (5, 1), (6, 1), (7, -1), (9, -1), (11, 1), (12, 1), (13, 1), (18, 1), (19, -1), (21, -1), (23, 1), (27, 1), (31, -1), (32, -1), (34, -1), (35, -1), (37, 1), (45, 1), (48, 1), (49, 1), (51, 1), (54, 1), (55, 1), (58, -1), (59, -1), (60, 1), (61, -1), (62, -1), (65, 1), (67, -1), (68, 1), (69, -1), (70, -1), (71, 1), (75, 1), (76, -1), (77, 1), (78, -1), (79, -1), (81, -1), (83, 1), (85, 1), (88, -1), (90, 1), (93, -1), (97, 1)] [(24, 2), (28, 3)] [(38, 2), (65, 4), (66, 2)]) (SpFarkasTree.leaf 3 [(1, 3), (2, -1), (3, 2), (4, -3), (5, -3), (6, 2), (7, -1), (8, 1), (9, -3), (10, 3), (11, -1), (12, 2), (13, 3), (15, 2), (17, 1), (18, 3), (19, -1), (20, -1), (21, -3), (23, 2), (26, 1), (27, 3), (28, 3), (29, -3), (30, 1), (31, -1), (32, 2), (34, -3), (35, 2), (36, 3), (37, 3), (39, 2), (41, -1), (43, 3), (45, -2), (46, -1), (47, -1), (48, 3), (49, 3), (51, 2), (53, 1), (54, 2), (56, 3), (57, 3), (58, -3), (60, 3), (61, -3), (62, -3), (65, -3), (66, -2), (67, -3), (68, -3), (69, -1), (70, 2), (71, -3), (73, 3), (75, 3), (76, -3), (77, 3), (78, 2), (79, 3), (81, -3), (83, -1), (85, 3), (86, 3), (88, -3), (89, -3), (90, -3), (91, -2), (93, -3), (94, -1), (95, -2), (97, 3), (98, 2), (99, 1), (100, -3)] [(24, 5)] [(28, 8), (38, 2), (39, 9), (65, 9), (66, 6)])) (SpFarkasTree.leaf 2 [(1, 2), (2, -2), (3, 1), (4, -1), (5, -2), (7, 1), (9, -1), (10, 2), (11, -2), (12, -2), (13, 2), (14, -2), (15, 1), (18, 1), (19, -1), (20, -2), (21, -2), (25, 2), (26, 2), (29, -2), (30, 1), (32, 2), (35, 1), (36, 1), (39, 1), (41, -2), (43, 1), (44, -1), (45, -1), (46, -2), (47, 2), (49, -1), (51, -2), (53, 2), (54, -2), (55, -1), (56, 1), (57, -1), (58, -1), (59, -1), (60, 2), (61, -2), (62, 2), (63, 2), (65, 2), (66, 2), (67, -2), (69, -2), (70, 2), (71, -1), (72, 1), (73, 1), (75, -2), (76, 1), (77, -2), (78, 1), (79, 2), (81, -2), (82, 1), (83, -1), (85, 1), (87, 2), (88, 2), (89, -2), (90, -1), (94, -2), (99, 1), (100, -2)] [] [(24, 6), (38, 1), (39, 5), (65, 8), (66, 4)]))))))
theorem target_q51_d204_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q51_d204.length →
      l1Norm (vecSub (toDenseK 101 xi_q51_d204) (matVecLeftK 101 coeffs (G_q51_d204.map (toDenseK 101)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q51_d204.length ∧
      l1Norm (vecSub (toDenseK 101 xi_q51_d204) (matVecLeftK 101 coeffs (G_q51_d204.map (toDenseK 101)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q51_d204.length ∧
      vecSub (scaleVec 2 (toDenseK 101 xi_q51_d204)) (matVecLeftK 101 coeffs (G_q51_d204.map (toDenseK 101))) = zeroVec 101) ∧
    (∀ (z : List Int), z.length = H_q51_d204.length →
      ∃ (coeffs : List Int), coeffs.length = G_q51_d204.length ∧
        matVecLeftK 101 z (H_q51_d204.map (toDenseK 101)) =
        matVecLeftK 101 coeffs (G_q51_d204.map (toDenseK 101))) := by
  have hwH : HT_q51_d204.wellSized = true := by decide
  have hwG : GT_q51_d204.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q51_d204 sc_tree_q51_d204 GT_q51_d204 = true := by decide
    have hsc := checkSCTree_sound HT_q51_d204 hwH sc_tree_q51_d204 GT_q51_d204 hsc_ok
    have hft : checkSpTree 101 H_q51_d204 xi_q51_d204 6 tree_q51_d204 = true := by decide
    exact sp_gens_farkas_lower_bound 101 H_q51_d204 _ G_q51_d204 xi_q51_d204 6 tree_q51_d204 hsc hft
  · have hw := sp_witness_upper_bound_splitT 101 GT_q51_d204 hwG [[(21, -1), (28, 1), (30, 1), (33, 2), (34, -1), (35, 2), (36, -1), (37, 1), (39, -1), (57, -2)], [(74, -1), (77, 1), (79, 2), (81, 1), (83, 2), (84, 1), (85, -1), (86, -1), (88, -1), (89, 1)], [(96, 1), (98, 1), (102, -1), (103, 1), (104, -1), (105, -1), (151, 1), (153, -1), (155, 1), (157, -1)], [(159, 1), (161, -1), (162, -1), (163, 1), (164, -1), (165, 1), (166, -1), (167, 1), (168, -1), (169, 1)], [(170, 1), (171, -1), (174, 1), (175, 1)]] [[(2, 2), (3, 1), (5, 1), (7, -2), (8, -2), (11, 1), (14, 2), (20, -2), (26, 2), (31, -3), (32, -2), (38, 2), (39, 2), (44, -2), (51, 2), (55, -3), (56, -2), (62, 2), (63, 1), (67, -2), (68, -2), (71, 1), (74, 2), (79, 1), (80, -2), (86, 2), (87, 2), (91, -2), (92, -2), (98, 2), (99, -1)], [(1, -1), (2, 2), (3, 1), (5, 1), (7, -1), (8, -2), (9, 1), (11, 1), (14, 2), (20, -2), (21, 1), (25, 1), (26, 2), (31, -1), (32, -2), (37, -1), (38, 2), (39, 1), (44, -2), (45, -2), (51, 1), (55, -1), (56, -2), (57, -1), (62, 2), (67, -2), (68, -2), (69, -2), (71, 1), (74, 2), (80, -2), (81, -1), (86, 2), (87, 1), (91, -1), (92, -2), (97, 1), (98, 2)], [(2, 2), (3, 1), (7, -1), (8, -2), (11, 1), (12, 1), (13, 1), (14, 2), (18, -1), (20, -2), (24, 1), (26, 2), (30, -1), (31, -1), (32, -2), (36, 1), (38, 1), (39, 1), (42, -1), (44, -2), (45, -1), (48, 1), (51, 1), (53, -1), (54, -1), (55, -1), (56, -1), (62, 2), (67, -2), (68, -2), (69, -1), (71, 1), (74, 1), (80, -1), (86, 1), (87, 1), (91, -1), (93, -1), (98, 1)], [(0, 1), (3, 1), (6, -1), (7, -1), (11, 1), (12, 1), (13, 1), (14, 1), (18, -1), (22, -1), (24, 1), (28, 1), (30, -1), (31, -1), (32, -1), (34, -1), (36, 1), (39, 1), (40, 1), (42, -1), (45, -1), (46, -1), (48, 1), (51, 1), (52, 1), (53, -1), (54, -1), (55, -1), (56, -1), (58, -1), (60, 1), (62, 1), (64, 1), (66, -1), (67, -2), (69, -1), (70, -1), (71, 1), (76, 1), (82, -1), (87, 1), (88, 1), (90, -1), (91, -1), (93, -1), (94, -1), (96, 1), (100, 1)]] rem_q51_d204 xi_q51_d204 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q51_d204 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 101 GT_q51_d204 hwG [[(28, 1), (30, 1), (32, -1), (33, 1), (34, -1), (35, 1), (36, -1), (37, 1), (39, -1), (57, -2)], [(151, 1), (153, -1), (155, 1), (157, -1), (159, 1), (161, -1), (162, -1), (163, 1), (164, -1), (165, 1)], [(166, -1), (167, 1), (168, -1), (169, 1), (170, 1), (171, -1), (174, 1), (175, 1)]] [[(2, 2), (3, 2), (7, -2), (8, -2), (14, 2), (20, -2), (26, 2), (31, -2), (32, -2), (38, 2), (39, 2), (44, -2), (51, 2), (55, -2), (56, -2), (62, 2), (67, -2), (68, -2), (71, 2), (74, 2), (80, -2), (86, 2), (87, 2), (91, -2), (92, -2), (98, 2)], [(0, 1), (3, 2), (6, -1), (7, -2), (12, 1), (14, 1), (18, -1), (24, 1), (26, 1), (30, -1), (31, -2), (32, -2), (36, 1), (38, 1), (39, 2), (42, -1), (44, -1), (46, -1), (48, 1), (51, 2), (52, 1), (54, -1), (55, -2), (56, -1), (58, -1), (60, 1), (62, 1), (64, 1), (66, -1), (67, -2), (68, -1), (70, -1), (71, 2), (76, 1), (80, -1), (82, -1), (86, 1), (87, 2), (88, 1), (91, -2), (98, 1)]] xi_q51_d204 (by decide)
  · have hsu_ok : checkSCTree GT_q51_d204 su_tree_q51_d204 HT_q51_d204 = true := by decide
    have hsu := checkSCTree_sound GT_q51_d204 hwG su_tree_q51_d204 HT_q51_d204 hsu_ok
    exact checkSparseGens_basis_sound 101 G_q51_d204 _ H_q51_d204 hsu

/-! Target q=52, d=52 (K=25, opt_ell=7) -/
def xi_q52_d52 : List (Nat × Int) := [(0, 1), (1, -1), (5, -1), (6, -1), (9, 1), (10, -1), (13, 1), (16, 1), (17, 1), (20, 1), (21, 1), (22, -1), (23, 1)]
def rem_q52_d52 : List (Nat × Int) := [(2, -1), (4, 1), (8, 1), (14, -1), (18, -1), (23, 1), (24, 1)]
def HT_q52_d52 : SpVecTree := (SpVecTree.node 8 13 (SpVecTree.leaf [[(0, -1), (1, 1), (24, 1)], [(1, -1), (3, 1), (23, 1)], [(3, -1), (7, 1), (21, 1)], [(7, 1), (15, -1), (17, -1)], [(8, 1), (16, -1), (17, -1)], [(9, 1), (15, -1), (19, -1)], [(10, 1), (14, -1), (21, -1)], [(4, 1), (9, -1), (20, -1)]]) (SpVecTree.leaf [[(5, -1), (11, 1), (19, 1)], [(11, -1), (13, 1), (23, 1)], [(2, -1), (5, 1), (22, 1)], [(6, 1), (13, -1), (18, -1)], [(0, -1), (2, 1), (4, -1), (6, 1), (8, -1), (10, 1), (14, 1), (16, -1), (18, 1), (20, -1), (22, 1), (24, -1)]]))
def H_q52_d52 : List (List (Nat × Int)) := HT_q52_d52.toList
def GT_q52_d52 : SpVecTree := (SpVecTree.node 16 26 (SpVecTree.node 8 16 (SpVecTree.leaf [[(1, 1), (3, -1), (23, -1)], [(5, 1), (11, -1), (19, -1)], [(9, 1), (15, -1), (19, -1)], [(11, -1), (13, 1), (23, 1)], [(7, -1), (15, 1), (17, 1)], [(3, -1), (7, 1), (21, 1)], [(3, 1), (7, -1), (21, -1)], [(7, 1), (15, -1), (17, -1)]]) (SpVecTree.leaf [[(11, 1), (13, -1), (23, -1)], [(9, -1), (15, 1), (19, 1)], [(5, -1), (11, 1), (19, 1)], [(1, -1), (3, 1), (23, 1)], [(0, 1), (1, -1), (24, -1)], [(2, 1), (5, -1), (22, -1)], [(4, 1), (9, -1), (20, -1)], [(6, 1), (13, -1), (18, -1)]])) (SpVecTree.node 8 10 (SpVecTree.leaf [[(8, 1), (16, -1), (17, -1)], [(10, 1), (14, -1), (21, -1)], [(10, -1), (14, 1), (21, 1)], [(8, -1), (16, 1), (17, 1)], [(6, -1), (13, 1), (18, 1)], [(4, -1), (9, 1), (20, 1)], [(2, -1), (5, 1), (22, 1)], [(0, -1), (1, 1), (24, 1)]]) (SpVecTree.leaf [[(0, 1), (2, -1), (4, 1), (6, -1), (8, 1), (10, -1), (14, -1), (16, 1), (18, -1), (20, 1), (22, -1), (24, 1)], [(0, -1), (2, 1), (4, -1), (6, 1), (8, -1), (10, 1), (14, 1), (16, -1), (18, 1), (20, -1), (22, 1), (24, -1)]])))
def G_q52_d52 : List (List (Nat × Int)) := GT_q52_d52.toList
def sc_tree_q52_d52 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1)]], []), ([[(8, -1)]], []), ([[(5, 1)]], []), ([[(9, 1)]], []), ([[(3, -1)]], []), ([[(2, 1)]], []), ([[(2, -1)]], []), ([[(3, 1)]], [])]) (SCChunkTree.leaf [([[(9, -1)]], []), ([[(5, -1)]], []), ([[(8, 1)]], []), ([[(1, 1)]], []), ([[(0, -1)]], []), ([[(10, -1)]], []), ([[(7, 1)]], []), ([[(11, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(4, 1)]], []), ([[(6, 1)]], []), ([[(6, -1)]], []), ([[(4, -1)]], []), ([[(11, -1)]], []), ([[(7, -1)]], []), ([[(10, 1)]], []), ([[(0, 1)]], [])]) (SCChunkTree.leaf [([[(12, -1)]], []), ([[(12, 1)]], [])])))
def su_tree_q52_d52 : SCChunkTree := (SCChunkTree.node (SCChunkTree.leaf [([[(23, 1)]], []), ([[(11, 1)]], []), ([[(6, -1)]], []), ([[(7, 1)]], []), ([[(19, -1)]], []), ([[(9, -1)]], []), ([[(18, -1)]], []), ([[(21, -1)]], [])]) (SCChunkTree.leaf [([[(10, 1)]], []), ([[(8, -1)]], []), ([[(22, 1)]], []), ([[(20, -1)]], []), ([[(25, 1)]], [])]))
def tree_q52_d52 : SpFarkasTree := (SpFarkasTree.branch 12 (-1) (SpFarkasTree.branch 11 (-1) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, -1), (4, -2), (6, 2), (7, -1), (8, -2), (10, 2), (11, -1), (12, -2), (13, -2), (14, 2), (15, -1), (16, -2), (19, 1), (20, -2), (22, 2), (23, 1), (24, -2)] [(11, 4), (12, 22)] []) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, 1), (4, -2), (7, 1), (8, -2), (10, 2), (11, 1), (12, -2), (13, 2), (14, 2), (15, 1), (16, -2), (18, 2), (19, -1), (20, -2), (22, 2), (23, -1), (24, -2)] [(12, 22)] [(11, 4)])) (SpFarkasTree.branch 11 (-1) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (3, -1), (4, 2), (7, -1), (8, 2), (10, -2), (11, -1), (12, -2), (13, -2), (14, -2), (15, -1), (16, 2), (18, -2), (19, 1), (20, 2), (22, -2), (23, 1), (24, 2)] [(11, 4)] [(12, 22)]) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (3, 1), (4, 2), (6, -2), (7, 1), (8, 2), (10, -2), (11, 1), (12, -2), (13, 2), (14, -2), (15, 1), (16, 2), (19, -1), (20, 2), (22, -2), (23, -1), (24, 2)] [] [(11, 4), (12, 22)])))
theorem target_q52_d52_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q52_d52.length →
      l1Norm (vecSub (toDenseK 25 xi_q52_d52) (matVecLeftK 25 coeffs (G_q52_d52.map (toDenseK 25)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q52_d52.length ∧
      l1Norm (vecSub (toDenseK 25 xi_q52_d52) (matVecLeftK 25 coeffs (G_q52_d52.map (toDenseK 25)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q52_d52.length ∧
      vecSub (scaleVec 2 (toDenseK 25 xi_q52_d52)) (matVecLeftK 25 coeffs (G_q52_d52.map (toDenseK 25))) = zeroVec 25) ∧
    (∀ (z : List Int), z.length = H_q52_d52.length →
      ∃ (coeffs : List Int), coeffs.length = G_q52_d52.length ∧
        matVecLeftK 25 z (H_q52_d52.map (toDenseK 25)) =
        matVecLeftK 25 coeffs (G_q52_d52.map (toDenseK 25))) := by
  have hwH : HT_q52_d52.wellSized = true := by decide
  have hwG : GT_q52_d52.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q52_d52 sc_tree_q52_d52 GT_q52_d52 = true := by decide
    have hsc := checkSCTree_sound HT_q52_d52 hwH sc_tree_q52_d52 GT_q52_d52 hsc_ok
    have hft : checkSpTree 25 H_q52_d52 xi_q52_d52 6 tree_q52_d52 = true := by decide
    exact sp_gens_farkas_lower_bound 25 H_q52_d52 _ G_q52_d52 xi_q52_d52 6 tree_q52_d52 hsc hft
  · have hw := sp_witness_upper_bound_splitT 25 GT_q52_d52 hwG [[(6, -1), (7, -1), (8, -1), (9, -1), (10, 1), (11, 1), (25, -1)]] [] rem_q52_d52 xi_q52_d52 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q52_d52 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 25 GT_q52_d52 hwG [[(6, -1), (7, -1), (8, -1), (9, -1), (10, 1), (11, 1), (18, 1), (19, 1), (20, 1), (21, 1)], [(22, -1), (23, -1), (25, -1)]] [[(1, -1), (4, -1), (5, -1), (6, -1), (8, -1), (9, 2), (10, -1), (13, 2), (14, 1), (16, 1), (17, 2), (18, 1), (20, 1), (21, 2), (23, 2)]] xi_q52_d52 (by decide)
  · have hsu_ok : checkSCTree GT_q52_d52 su_tree_q52_d52 HT_q52_d52 = true := by decide
    have hsu := checkSCTree_sound GT_q52_d52 hwG su_tree_q52_d52 HT_q52_d52 hsu_ok
    exact checkSparseGens_basis_sound 25 G_q52_d52 _ H_q52_d52 hsu

/-! Target q=52, d=104 (K=51, opt_ell=7) -/
def xi_q52_d104 : List (Nat × Int) := [(1, 1), (3, -1), (11, -1), (13, -1), (19, 1), (21, -1), (27, 1), (33, 1), (35, 1), (41, 1), (43, 1), (45, -1), (47, 1)]
def rem_q52_d104 : List (Nat × Int) := [(1, -1), (13, 1), (21, 1), (33, -1), (41, -1), (45, 1), (47, 1)]
def HT_q52_d104 : SpVecTree := (SpVecTree.node 24 27 (SpVecTree.node 8 24 (SpVecTree.leaf [[(0, -1), (1, 1), (50, 1)], [(1, -1), (3, 1), (49, 1)], [(3, -1), (7, 1), (47, 1)], [(7, -1), (15, 1), (43, 1)], [(15, 1), (31, -1), (35, -1)], [(17, 1), (33, -1), (35, -1)], [(16, 1), (33, -1), (34, -1)], [(8, 1), (17, -1), (42, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(19, 1), (31, -1), (39, -1)], [(21, 1), (29, -1), (43, -1)], [(9, 1), (19, -1), (41, -1)], [(11, -1), (23, 1), (39, 1)], [(23, -1), (27, 1), (47, 1)], [(4, -1), (9, 1), (46, 1)], [(20, 1), (30, -1), (41, -1)], [(14, 1), (29, -1), (36, -1)]]) (SpVecTree.leaf [[(10, 1), (21, -1), (40, -1)], [(5, -1), (11, 1), (45, 1)], [(13, 1), (27, -1), (37, -1)], [(2, -1), (5, 1), (48, 1)], [(22, 1), (28, -1), (45, -1)], [(24, 1), (26, -1), (49, -1)], [(6, -1), (13, 1), (44, 1)], [(18, 1), (32, -1), (37, -1)]]))) (SpVecTree.node 1 3 (SpVecTree.leaf [[(12, -1), (25, 1), (38, 1)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(1, -1), (5, 1), (9, -1), (13, 1), (17, -1), (21, 1), (29, 1), (33, -1), (37, 1), (41, -1), (45, 1), (49, -1)]]) (SpVecTree.leaf [[(2, -1), (4, 1), (10, -1), (12, 1), (18, -1), (20, 1), (26, -1), (28, 1), (34, -1), (36, 1), (38, 1), (42, -1), (44, 1), (50, -1)]]))))
def H_q52_d104 : List (List (Nat × Int)) := HT_q52_d104.toList
def GT_q52_d104 : SpVecTree := (SpVecTree.node 40 56 (SpVecTree.node 16 40 (SpVecTree.node 8 16 (SpVecTree.leaf [[(12, 1), (25, -1), (38, -1)], [(12, -1), (25, 1), (38, 1)], [(3, 1), (7, -1), (47, -1)], [(11, 1), (23, -1), (39, -1)], [(19, 1), (31, -1), (39, -1)], [(23, -1), (27, 1), (47, 1)], [(15, -1), (31, 1), (35, 1)], [(7, -1), (15, 1), (43, 1)]]) (SpVecTree.leaf [[(7, 1), (15, -1), (43, -1)], [(15, 1), (31, -1), (35, -1)], [(23, 1), (27, -1), (47, -1)], [(19, -1), (31, 1), (39, 1)], [(11, -1), (23, 1), (39, 1)], [(3, -1), (7, 1), (47, 1)], [(1, 1), (3, -1), (49, -1)], [(5, 1), (11, -1), (45, -1)]])) (SpVecTree.node 8 24 (SpVecTree.leaf [[(9, 1), (19, -1), (41, -1)], [(13, 1), (27, -1), (37, -1)], [(17, 1), (33, -1), (35, -1)], [(21, 1), (29, -1), (43, -1)], [(21, -1), (29, 1), (43, 1)], [(17, -1), (33, 1), (35, 1)], [(13, -1), (27, 1), (37, 1)], [(9, -1), (19, 1), (41, 1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(5, -1), (11, 1), (45, 1)], [(1, -1), (3, 1), (49, 1)], [(1, 1), (5, -1), (9, 1), (13, -1), (17, 1), (21, -1), (29, -1), (33, 1), (37, -1), (41, 1), (45, -1), (49, 1)], [(1, -1), (5, 1), (9, -1), (13, 1), (17, -1), (21, 1), (29, 1), (33, -1), (37, 1), (41, -1), (45, 1), (49, -1)], [(0, 1), (1, -1), (50, -1)], [(2, 1), (5, -1), (48, -1)], [(4, 1), (9, -1), (46, -1)], [(6, 1), (13, -1), (44, -1)]]) (SpVecTree.leaf [[(8, 1), (17, -1), (42, -1)], [(10, 1), (21, -1), (40, -1)], [(14, 1), (29, -1), (36, -1)], [(16, 1), (33, -1), (34, -1)], [(18, 1), (32, -1), (37, -1)], [(20, 1), (30, -1), (41, -1)], [(22, 1), (28, -1), (45, -1)], [(24, 1), (26, -1), (49, -1)]])))) (SpVecTree.node 12 16 (SpVecTree.node 8 12 (SpVecTree.leaf [[(24, -1), (26, 1), (49, 1)], [(22, -1), (28, 1), (45, 1)], [(20, -1), (30, 1), (41, 1)], [(18, -1), (32, 1), (37, 1)], [(16, -1), (33, 1), (34, 1)], [(14, -1), (29, 1), (36, 1)], [(10, -1), (21, 1), (40, 1)], [(8, -1), (17, 1), (42, 1)]]) (SpVecTree.leaf [[(6, -1), (13, 1), (44, 1)], [(4, -1), (9, 1), (46, 1)], [(2, -1), (5, 1), (48, 1)], [(0, -1), (1, 1), (50, 1)]])) (SpVecTree.node 1 4 (SpVecTree.leaf [[(0, 1), (6, -1), (8, 1), (12, -1), (14, -1), (16, 1), (22, -1), (24, 1), (30, -1), (32, 1), (38, -1), (40, 1), (46, -1), (48, 1)]]) (SpVecTree.node 2 3 (SpVecTree.leaf [[(2, 1), (4, -1), (10, 1), (12, -1), (18, 1), (20, -1), (26, 1), (28, -1), (34, 1), (36, -1), (38, -1), (42, 1), (44, -1), (50, 1)], [(2, -1), (4, 1), (10, -1), (12, 1), (18, -1), (20, 1), (26, -1), (28, 1), (34, -1), (36, 1), (38, 1), (42, -1), (44, 1), (50, -1)]]) (SpVecTree.leaf [[(0, -1), (6, 1), (8, -1), (12, 1), (14, 1), (16, -1), (22, 1), (24, -1), (30, 1), (32, -1), (38, 1), (40, -1), (46, 1), (48, -1)]])))))
def G_q52_d104 : List (List (Nat × Int)) := GT_q52_d104.toList
def sc_tree_q52_d104 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(24, -1)]], []), ([[(24, 1)]], []), ([[(2, -1)]], []), ([[(11, -1)]], []), ([[(8, 1)]], []), ([[(12, 1)]], []), ([[(4, -1)]], []), ([[(3, 1)]], [])]) (SCChunkTree.leaf [([[(3, -1)]], []), ([[(4, 1)]], []), ([[(12, -1)]], []), ([[(8, -1)]], []), ([[(11, 1)]], []), ([[(2, 1)]], []), ([[(1, -1)]], []), ([[(17, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(10, 1)]], []), ([[(18, 1)]], []), ([[(5, 1)]], []), ([[(9, 1)]], []), ([[(9, -1)]], []), ([[(5, -1)]], []), ([[(18, -1)]], []), ([[(10, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(17, 1)]], []), ([[(1, 1)]], []), ([[(25, -1)]], []), ([[(25, 1)]], []), ([[(0, -1)]], []), ([[(19, -1)]], []), ([[(13, -1)]], []), ([[(22, -1)]], [])]) (SCChunkTree.leaf [([[(7, 1)]], []), ([[(16, 1)]], []), ([[(15, 1)]], []), ([[(6, 1)]], []), ([[(23, 1)]], []), ([[(14, 1)]], []), ([[(20, 1)]], []), ([[(21, 1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, -1)]], []), ([[(20, -1)]], []), ([[(14, -1)]], []), ([[(23, -1)]], []), ([[(6, -1)]], []), ([[(15, -1)]], []), ([[(16, -1)]], []), ([[(7, -1)]], [])]) (SCChunkTree.leaf [([[(22, 1)]], []), ([[(13, 1)]], []), ([[(19, 1)]], []), ([[(0, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1), (6, 1), (7, 1), (13, -1), (14, 1), (15, -1), (16, -1), (19, 1), (20, -1), (21, 1)], [(22, 1), (23, -1), (25, -1), (26, -1)]], [[(0, 1), (1, -1), (2, -1), (4, 1), (5, 1), (8, 1), (9, -1), (10, -1), (14, -1), (16, 1), (17, -1), (20, 1), (21, 1), (22, -1), (24, 1), (26, -1), (28, 1), (29, 1), (30, -1), (33, -1), (34, -1), (36, 1), (40, 1), (41, -1), (42, -1), (45, 1), (46, -1), (48, 1), (49, -1), (50, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(26, -1)]], []), ([[(26, 1)]], [])]) (SCChunkTree.leaf [([[(0, 1), (6, -1), (7, -1), (13, 1), (14, -1), (15, 1), (16, 1), (19, -1), (20, 1), (21, -1)], [(22, -1), (23, 1), (25, 1), (26, 1)]], [[(0, -1), (1, 1), (2, 1), (4, -1), (5, -1), (8, -1), (9, 1), (10, 1), (14, 1), (16, -1), (17, 1), (20, -1), (21, -1), (22, 1), (24, -1), (26, 1), (28, -1), (29, -1), (30, 1), (33, 1), (34, 1), (36, -1), (40, -1), (41, 1), (42, 1), (45, -1), (46, 1), (48, -1), (49, 1), (50, 1)]])])))))
def su_tree_q52_d104 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(51, 1)]], []), ([[(25, 1)]], []), ([[(13, 1)]], []), ([[(8, -1)]], []), ([[(9, 1)]], []), ([[(21, -1)]], []), ([[(44, -1)]], []), ([[(47, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(11, -1)]], []), ([[(20, -1)]], []), ([[(23, -1)]], []), ([[(12, 1)]], []), ([[(10, -1)]], []), ([[(49, 1)]], []), ([[(42, -1)]], []), ([[(45, -1)]], [])]) (SCChunkTree.leaf [([[(46, -1)]], []), ([[(24, 1)]], []), ([[(22, -1)]], []), ([[(50, 1)]], []), ([[(41, -1)]], []), ([[(40, -1)]], []), ([[(48, 1)]], []), ([[(43, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(40, -1), (41, 1), (42, -1), (43, 1), (44, -1), (45, 1), (46, 1), (47, -1), (48, 1), (49, -1)], [(50, 1), (51, -1), (54, -1), (55, 1)]], [[(4, 1), (6, -1), (8, 1), (9, -1), (10, -1), (13, 1), (14, -1), (16, 1), (17, -1), (18, -1), (20, 1), (21, 1), (22, -1), (24, 1), (26, -1), (28, 1), (29, 1), (30, -1), (32, 1), (33, -1), (34, -1), (36, 1), (37, 1), (40, 1), (41, -1), (42, -1), (44, 1), (45, 1), (46, -1), (49, -1)]])]) (SCChunkTree.leaf [([[(54, 1)]], [])]))))
def tree_q52_d104 : SpFarkasTree := (SpFarkasTree.branch 25 (-1) (SpFarkasTree.branch 18 (-1) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (6, 2), (7, -1), (8, -2), (9, -2), (13, 2), (14, 2), (15, -1), (16, -2), (17, -2), (21, 2), (22, 2), (23, -1), (24, -2), (27, -2), (29, 2), (30, 2), (31, -1), (33, -2), (39, 1), (40, -2), (41, -2), (45, 2), (46, 2), (47, 1), (48, -2), (49, -2)] [(18, 4), (25, 22)] []) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (7, 1), (8, -2), (9, -2), (14, 2), (15, 1), (16, -2), (17, -2), (21, 2), (22, 2), (23, 1), (24, -2), (27, 2), (29, 2), (30, 2), (31, 1), (32, -2), (33, -2), (37, 2), (39, -1), (40, -2), (41, -2), (45, 2), (46, 2), (47, -1), (48, -2), (49, -2)] [(25, 22)] [(18, 4)])) (SpFarkasTree.branch 18 (-1) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (5, -2), (7, -1), (8, 2), (9, 2), (14, -2), (15, -1), (16, 2), (17, 2), (21, -2), (22, -2), (23, -1), (24, 2), (27, -2), (29, -2), (30, -2), (31, -1), (32, 2), (33, 2), (37, -2), (39, 1), (40, 2), (41, 2), (45, -2), (46, -2), (47, 1), (48, 2), (49, 2)] [(18, 4)] [(25, 22)]) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (5, -2), (6, -2), (7, 1), (8, 2), (9, 2), (13, -2), (14, -2), (15, 1), (16, 2), (17, 2), (21, -2), (22, -2), (23, 1), (24, 2), (27, 2), (29, -2), (30, -2), (31, 1), (33, 2), (39, -1), (40, 2), (41, 2), (45, -2), (46, -2), (47, -1), (48, 2), (49, 2)] [] [(18, 4), (25, 22)])))
theorem target_q52_d104_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q52_d104.length →
      l1Norm (vecSub (toDenseK 51 xi_q52_d104) (matVecLeftK 51 coeffs (G_q52_d104.map (toDenseK 51)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q52_d104.length ∧
      l1Norm (vecSub (toDenseK 51 xi_q52_d104) (matVecLeftK 51 coeffs (G_q52_d104.map (toDenseK 51)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q52_d104.length ∧
      vecSub (scaleVec 2 (toDenseK 51 xi_q52_d104)) (matVecLeftK 51 coeffs (G_q52_d104.map (toDenseK 51))) = zeroVec 51) ∧
    (∀ (z : List Int), z.length = H_q52_d104.length →
      ∃ (coeffs : List Int), coeffs.length = G_q52_d104.length ∧
        matVecLeftK 51 z (H_q52_d104.map (toDenseK 51)) =
        matVecLeftK 51 coeffs (G_q52_d104.map (toDenseK 51))) := by
  have hwH : HT_q52_d104.wellSized = true := by decide
  have hwG : GT_q52_d104.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q52_d104 sc_tree_q52_d104 GT_q52_d104 = true := by decide
    have hsc := checkSCTree_sound HT_q52_d104 hwH sc_tree_q52_d104 GT_q52_d104 hsc_ok
    have hft : checkSpTree 51 H_q52_d104 xi_q52_d104 6 tree_q52_d104 = true := by decide
    exact sp_gens_farkas_lower_bound 51 H_q52_d104 _ G_q52_d104 xi_q52_d104 6 tree_q52_d104 hsc hft
  · have hw := sp_witness_upper_bound_splitT 51 GT_q52_d104 hwG [[(8, -1), (9, -1), (10, -1), (11, -1), (12, 1), (13, 1)]] [] rem_q52_d104 xi_q52_d104 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q52_d104 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 51 GT_q52_d104 hwG [[(8, -1), (9, -1), (10, -1), (11, -1), (12, 1), (13, 1), (20, 1), (21, 1), (22, 1), (23, 1)], [(24, -1), (25, -1), (40, 1), (41, -1), (42, 1), (43, -1), (44, 1), (45, -1), (46, -1), (47, 1)], [(48, -1), (49, 1), (50, -1), (51, 1), (54, 1), (55, -1)]] [[(3, -1), (9, -1), (11, -1), (13, -1), (17, -1), (19, 2), (21, -1), (27, 2), (29, 1), (33, 1), (35, 2), (37, 1), (41, 1), (43, 2), (47, 2)], [(1, 1), (3, -2), (5, 1), (8, -1), (9, -1), (10, 1), (11, -2), (13, -1), (14, 1), (16, -1), (18, 1), (19, 2), (20, -1), (21, -2), (22, 1), (24, -1), (26, 1), (27, 2), (28, -1), (30, 1), (32, -1), (33, 2), (34, 1), (35, 2), (36, -1), (40, -1), (41, 2), (42, 1), (43, 2), (45, -2), (47, 2)]] xi_q52_d104 (by decide)
  · have hsu_ok : checkSCTree GT_q52_d104 su_tree_q52_d104 HT_q52_d104 = true := by decide
    have hsu := checkSCTree_sound GT_q52_d104 hwG su_tree_q52_d104 HT_q52_d104 hsu_ok
    exact checkSparseGens_basis_sound 51 G_q52_d104 _ H_q52_d104 hsu

/-! Target q=52, d=156 (K=77, opt_ell=7) -/
def xi_q52_d156 : List (Nat × Int) := [(2, 1), (5, -1), (17, -1), (20, -1), (29, 1), (32, -1), (41, 1), (50, 1), (53, 1), (62, 1), (65, 1), (68, -1), (71, 1)]
def rem_q52_d156 : List (Nat × Int) := [(14, 1), (32, -1), (47, -1), (48, 1), (50, 1), (54, -1), (56, -1)]
def HT_q52_d156 : SpVecTree := (SpVecTree.node 30 53 (SpVecTree.node 17 30 (SpVecTree.node 13 17 (SpVecTree.node 8 13 (SpVecTree.leaf [[(0, -1), (1, 1), (76, 1)], [(1, -1), (3, 1), (75, 1)], [(3, -1), (7, 1), (73, 1)], [(7, -1), (15, 1), (69, 1)], [(2, -1), (5, 1), (74, 1)], [(5, -1), (11, 1), (71, 1)], [(11, -1), (23, 1), (65, 1)], [(15, -1), (31, 1), (61, 1)]]) (SpVecTree.leaf [[(4, -1), (9, 1), (72, 1)], [(9, -1), (19, 1), (67, 1)], [(6, -1), (13, 1), (70, 1)], [(13, -1), (27, 1), (63, 1)], [(23, -1), (27, 1), (71, 1), (75, -1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(19, -1), (31, 1), (59, 1), (71, -1)], [(17, -1), (35, 1), (59, 1)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(11, -1), (35, 1), (39, 1), (63, -1)]]) (SpVecTree.leaf [[(37, 1), (39, -1), (75, -1)]])))) (SpVecTree.node 8 13 (SpVecTree.node 1 8 (SpVecTree.leaf [[(35, -1), (41, 1), (71, 1)]]) (SpVecTree.node 5 7 (SpVecTree.leaf [[(31, -1), (45, 1), (63, 1)], [(19, 1), (39, -1), (57, -1)], [(15, -1), (35, 1), (47, 1), (67, -1)], [(3, 1), (11, -1), (15, -1), (35, 1), (55, 1), (67, -1)], [(1, -1), (5, 1), (15, 1), (23, -1), (35, -1), (49, 1), (67, 1)]]) (SpVecTree.leaf [[(15, 1), (23, -1), (35, -1), (53, 1), (67, 1)], [(9, -1), (29, 1), (35, 1), (61, -1), (71, -1)]]))) (SpVecTree.node 1 5 (SpVecTree.leaf [[(7, 1), (23, -1), (43, -1), (59, 1)]]) (SpVecTree.node 2 4 (SpVecTree.leaf [[(1, 1), (9, 1), (27, -1), (31, -1), (33, -1), (73, -1)], [(5, 1), (9, 1), (21, -1), (23, -1), (35, -1), (61, 1), (73, -1)]]) (SpVecTree.leaf [[(18, 1), (39, -1), (58, -1), (75, -1)], [(32, -1), (44, 1), (65, 1)]]))))) (SpVecTree.node 8 23 (SpVecTree.node 4 8 (SpVecTree.node 1 4 (SpVecTree.leaf [[(20, 1), (35, -1), (56, -1), (71, 1)]]) (SpVecTree.leaf [[(18, -1), (32, 1), (56, 1), (70, -1)], [(9, 1), (13, -1), (37, -1), (43, 1), (55, 1), (61, -1), (73, -1)], [(36, -1), (40, 1), (73, 1)]])) (SpVecTree.node 1 4 (SpVecTree.leaf [[(5, 1), (9, 1), (10, -1), (23, -1), (35, -1), (61, 1), (66, 1), (73, -1)]]) (SpVecTree.node 1 3 (SpVecTree.leaf [[(22, 1), (31, -1), (54, -1), (63, 1)]]) (SpVecTree.leaf [[(1, -1), (9, -1), (16, 1), (27, 1), (31, 1), (60, -1), (73, 1)], [(9, -1), (14, 1), (35, 1), (61, -1), (62, -1), (71, -1)]])))) (SpVecTree.node 9 15 (SpVecTree.node 1 9 (SpVecTree.leaf [[(10, -1), (32, 1), (40, 1), (62, -1)]]) (SpVecTree.node 7 8 (SpVecTree.leaf [[(30, -1), (46, 1), (61, 1)], [(20, -1), (30, 1), (62, 1), (72, -1)], [(19, 1), (28, -1), (39, -1), (48, 1)], [(34, -1), (42, 1), (69, 1)], [(8, -1), (17, 1), (68, 1)], [(22, -1), (28, 1), (68, 1), (74, -1)], [(1, -1), (5, 1), (15, 1), (23, -1), (24, 1), (35, -1), (52, -1), (67, 1)]]) (SpVecTree.leaf [[(15, -1), (23, 1), (26, -1), (35, 1), (50, 1), (67, -1)]]))) (SpVecTree.node 3 6 (SpVecTree.leaf [[(8, -1), (26, 1), (42, 1), (60, -1)], [(24, -1), (26, 1), (74, 1), (76, -1)], [(12, -1), (25, 1), (64, 1)]]) (SpVecTree.node 1 3 (SpVecTree.leaf [[(16, 1), (18, -1), (24, 1), (30, -1), (34, -1), (36, 1), (48, 1), (54, -1), (66, -1), (70, -1), (72, 1), (76, 1)]]) (SpVecTree.leaf [[(25, 1), (51, -2)], [(12, -1), (38, 2), (64, -1)]]))))))
def H_q52_d156 : List (List (Nat × Int)) := HT_q52_d156.toList
def GT_q52_d156 : SpVecTree := (SpVecTree.node 82 136 (SpVecTree.node 44 82 (SpVecTree.node 24 44 (SpVecTree.node 8 24 (SpVecTree.leaf [[(25, 1), (51, -2)], [(25, -1), (51, 2)], [(12, 1), (25, -1), (64, -1)], [(12, -1), (25, 1), (64, 1)], [(12, 1), (38, -2), (64, 1)], [(12, -1), (38, 2), (64, -1)], [(5, 1), (11, -1), (71, -1)], [(17, 1), (35, -1), (59, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(29, 1), (47, -1), (59, -1)], [(35, -1), (41, 1), (71, 1)], [(23, -1), (47, 1), (53, 1)], [(11, -1), (23, 1), (65, 1)], [(11, 1), (23, -1), (65, -1)], [(23, 1), (47, -1), (53, -1)], [(35, 1), (41, -1), (71, -1)], [(29, -1), (47, 1), (59, 1)]]) (SpVecTree.leaf [[(17, -1), (35, 1), (59, 1)], [(5, -1), (11, 1), (71, 1)], [(3, 1), (11, -1), (47, -1), (55, 1)], [(7, 1), (23, -1), (43, -1), (59, 1)], [(15, 1), (35, -1), (47, -1), (67, 1)], [(19, 1), (31, -1), (59, -1), (71, 1)], [(23, -1), (27, 1), (71, 1), (75, -1)], [(19, -1), (31, 1), (59, 1), (71, -1)]]))) (SpVecTree.node 8 20 (SpVecTree.leaf [[(11, -1), (35, 1), (39, 1), (63, -1)], [(7, -1), (23, 1), (43, 1), (59, -1)], [(11, 1), (35, -1), (39, -1), (63, 1)], [(23, 1), (27, -1), (71, -1), (75, 1)], [(15, -1), (35, 1), (47, 1), (67, -1)], [(3, -1), (11, 1), (47, 1), (55, -1)], [(3, 1), (7, -1), (15, 1), (19, -1), (27, 1), (31, -1), (39, 1), (43, -1), (55, -1), (63, 1), (67, -1), (75, 1)], [(3, -1), (7, 1), (15, -1), (19, 1), (27, -1), (31, 1), (39, -1), (43, 1), (55, 1), (63, -1), (67, 1), (75, -1)]]) (SpVecTree.node 8 12 (SpVecTree.leaf [[(2, 1), (5, -1), (74, -1)], [(8, 1), (17, -1), (68, -1)], [(14, 1), (29, -1), (62, -1)], [(20, 1), (41, -1), (56, -1)], [(26, 1), (50, -1), (53, -1)], [(32, 1), (44, -1), (65, -1)], [(32, -1), (44, 1), (65, 1)], [(26, -1), (50, 1), (53, 1)]]) (SpVecTree.leaf [[(20, -1), (41, 1), (56, 1)], [(14, -1), (29, 1), (62, 1)], [(8, -1), (17, 1), (68, 1)], [(2, -1), (5, 1), (74, 1)]])))) (SpVecTree.node 18 38 (SpVecTree.node 2 18 (SpVecTree.leaf [[(2, 1), (8, -1), (14, 1), (20, -1), (26, 1), (32, -1), (44, -1), (50, 1), (56, -1), (62, 1), (68, -1), (74, 1)], [(2, -1), (8, 1), (14, -1), (20, 1), (26, -1), (32, 1), (44, 1), (50, -1), (56, 1), (62, -1), (68, 1), (74, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(1, 1), (3, -1), (75, -1)], [(9, 1), (19, -1), (67, -1)], [(13, 1), (27, -1), (63, -1)], [(21, 1), (43, -1), (55, -1)], [(33, 1), (43, -1), (67, -1)], [(37, 1), (39, -1), (75, -1)], [(31, -1), (45, 1), (63, 1)], [(27, -1), (49, 1), (55, 1)]]) (SpVecTree.leaf [[(19, -1), (39, 1), (57, 1)], [(15, -1), (31, 1), (61, 1)], [(7, -1), (15, 1), (69, 1)], [(3, -1), (7, 1), (73, 1)], [(3, 1), (7, -1), (73, -1)], [(7, 1), (15, -1), (69, -1)], [(15, 1), (31, -1), (61, -1)], [(19, 1), (39, -1), (57, -1)]]))) (SpVecTree.node 8 20 (SpVecTree.leaf [[(27, 1), (49, -1), (55, -1)], [(31, 1), (45, -1), (63, -1)], [(37, -1), (39, 1), (75, 1)], [(33, -1), (43, 1), (67, 1)], [(21, -1), (43, 1), (55, 1)], [(13, -1), (27, 1), (63, 1)], [(9, -1), (19, 1), (67, 1)], [(1, -1), (3, 1), (75, 1)]]) (SpVecTree.node 8 12 (SpVecTree.leaf [[(1, 1), (5, -1), (49, -1), (53, 1)], [(9, 1), (29, -1), (41, -1), (61, 1)], [(13, 1), (37, -1), (41, -1), (65, 1)], [(21, 1), (29, -1), (65, -1), (73, 1)], [(17, -1), (33, 1), (53, 1), (69, -1)], [(13, -1), (37, 1), (41, 1), (65, -1)], [(5, -1), (17, 1), (45, 1), (57, -1)], [(1, -1), (5, 1), (49, 1), (53, -1)]]) (SpVecTree.leaf [[(5, 1), (17, -1), (45, -1), (57, 1)], [(17, 1), (33, -1), (53, -1), (69, 1)], [(21, -1), (29, 1), (65, 1), (73, -1)], [(9, -1), (29, 1), (41, 1), (61, -1)]]))))) (SpVecTree.node 31 54 (SpVecTree.node 18 31 (SpVecTree.node 2 18 (SpVecTree.leaf [[(1, 1), (9, -1), (13, 1), (21, -1), (33, -1), (37, 1), (45, -1), (49, 1), (57, -1), (61, 1), (69, -1), (73, 1)], [(1, -1), (9, 1), (13, -1), (21, 1), (33, 1), (37, -1), (45, 1), (49, -1), (57, 1), (61, -1), (69, 1), (73, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(0, 1), (1, -1), (76, -1)], [(4, 1), (9, -1), (72, -1)], [(6, 1), (13, -1), (70, -1)], [(10, 1), (21, -1), (66, -1)], [(16, 1), (33, -1), (60, -1)], [(18, 1), (37, -1), (58, -1)], [(22, 1), (45, -1), (54, -1)], [(24, 1), (49, -1), (52, -1)]]) (SpVecTree.leaf [[(28, 1), (48, -1), (57, -1)], [(30, 1), (46, -1), (61, -1)], [(34, 1), (42, -1), (69, -1)], [(36, 1), (40, -1), (73, -1)], [(36, -1), (40, 1), (73, 1)], [(34, -1), (42, 1), (69, 1)], [(30, -1), (46, 1), (61, 1)], [(28, -1), (48, 1), (57, 1)]]))) (SpVecTree.node 8 13 (SpVecTree.leaf [[(24, -1), (49, 1), (52, 1)], [(22, -1), (45, 1), (54, 1)], [(18, -1), (37, 1), (58, 1)], [(16, -1), (33, 1), (60, 1)], [(10, -1), (21, 1), (66, 1)], [(6, -1), (13, 1), (70, 1)], [(4, -1), (9, 1), (72, 1)], [(0, -1), (1, 1), (76, 1)]]) (SpVecTree.node 4 5 (SpVecTree.leaf [[(0, 1), (2, -1), (50, -1), (52, 1)], [(4, 1), (14, -1), (46, -1), (56, 1)], [(6, 1), (20, -1), (44, -1), (58, 1)], [(10, 1), (32, -1), (40, -1), (62, 1)]]) (SpVecTree.leaf [[(16, 1), (34, -1), (50, -1), (68, 1)]])))) (SpVecTree.node 14 23 (SpVecTree.node 5 14 (SpVecTree.leaf [[(18, 1), (32, -1), (56, -1), (70, 1)], [(22, 1), (28, -1), (68, -1), (74, 1)], [(24, 1), (26, -1), (74, -1), (76, 1)], [(22, -1), (28, 1), (68, 1), (74, -1)], [(20, -1), (30, 1), (62, 1), (72, -1)]]) (SpVecTree.node 1 9 (SpVecTree.leaf [[(16, -1), (34, 1), (50, 1), (68, -1)]]) (SpVecTree.leaf [[(14, -1), (36, 1), (44, 1), (66, -1)], [(10, -1), (32, 1), (40, 1), (62, -1)], [(8, -1), (26, 1), (42, 1), (60, -1)], [(4, -1), (14, 1), (46, 1), (56, -1)], [(2, -1), (8, 1), (48, 1), (54, -1)], [(2, 1), (8, -1), (48, -1), (54, 1)], [(8, 1), (26, -1), (42, -1), (60, 1)], [(14, 1), (36, -1), (44, -1), (66, 1)]]))) (SpVecTree.node 5 9 (SpVecTree.leaf [[(20, 1), (30, -1), (62, -1), (72, 1)], [(24, -1), (26, 1), (74, 1), (76, -1)], [(18, -1), (32, 1), (56, 1), (70, -1)], [(6, -1), (20, 1), (44, 1), (58, -1)], [(0, -1), (2, 1), (50, 1), (52, -1)]]) (SpVecTree.node 2 4 (SpVecTree.leaf [[(0, 1), (10, -1), (22, -1), (24, 1), (34, -1), (36, 1), (46, -1), (48, 1), (58, -1), (60, 1), (70, -1), (72, 1)], [(4, 1), (6, -1), (16, 1), (18, -1), (28, 1), (30, -1), (40, 1), (42, -1), (52, 1), (54, -1), (66, -1), (76, 1)]]) (SpVecTree.leaf [[(4, -1), (6, 1), (16, -1), (18, 1), (28, -1), (30, 1), (40, -1), (42, 1), (52, -1), (54, 1), (66, 1), (76, -1)], [(0, -1), (10, 1), (22, 1), (24, -1), (34, 1), (36, -1), (46, 1), (48, -1), (58, 1), (60, -1), (70, 1), (72, -1)]]))))))
def G_q52_d156 : List (List (Nat × Int)) := GT_q52_d156.toList
def sc_tree_q52_d156 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(51, 1)]], []), ([[(51, -1)]], []), ([[(49, -1)]], []), ([[(49, 1)]], []), ([[(52, -1)]], []), ([[(52, 1)]], []), ([[(5, -1)]], []), ([[(14, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(7, 1), (9, -1), (13, -1), (20, -1), (24, 1)]], []), ([[(17, 1)]], []), ([[(20, 1), (23, 1)]], []), ([[(6, 1)]], []), ([[(6, -1)]], []), ([[(20, -1), (23, -1)]], []), ([[(17, -1)]], []), ([[(7, -1), (9, 1), (13, 1), (20, 1), (24, -1)]], [])]) (SCChunkTree.leaf [([[(14, 1)]], []), ([[(5, 1)]], []), ([[(20, -1), (21, 1)]], []), ([[(25, 1)]], []), ([[(20, -1)]], []), ([[(13, -1)]], []), ([[(12, 1)]], []), ([[(13, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(15, 1)]], []), ([[(25, -1)]], []), ([[(15, -1)]], []), ([[(12, -1)]], []), ([[(20, 1)]], []), ([[(20, 1), (21, -1)]], []), ([[(2, -1), (7, -1), (9, -1), (11, 1), (16, -1), (32, -1)]], []), ([[(2, 1), (7, 1), (9, 1), (11, -1), (16, 1), (32, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(4, -1)]], []), ([[(43, -1)]], []), ([[(24, -1), (37, 1)]], []), ([[(17, -1), (30, 1)]], []), ([[(23, -1), (46, -1)]], []), ([[(29, -1)]], []), ([[(29, 1)]], []), ([[(23, 1), (46, 1)]], [])]) (SCChunkTree.leaf [([[(17, 1), (30, -1)]], []), ([[(24, 1), (37, -1)]], []), ([[(43, 1)]], []), ([[(4, 1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (2, 1), (3, 1), (4, -1), (6, 1), (9, 1), (12, 1), (15, -1), (29, -1), (31, -1)], [(33, 1), (34, 1), (35, -1), (36, -1), (37, 1), (38, -1), (40, 1), (41, -1), (42, -1), (44, -1)], [(46, 1), (47, 1), (48, 1), (50, 1)]], [[(1, -1), (2, 1), (5, -1), (9, -1), (15, 1), (18, 1), (19, 1), (27, 1), (35, -1), (39, -1), (44, -1), (56, -1), (63, 1), (67, 1), (69, 1), (70, 1), (71, 1), (73, 1), (74, -1)], [(2, 1), (14, 1), (15, 1), (16, -1), (18, 1), (20, -1), (23, -1), (30, 1), (32, -1), (34, 1), (35, -1), (36, -1), (42, -1), (44, -1), (48, -1), (54, 1), (56, -1), (60, 1), (62, 1), (66, 1), (67, 1), (68, -1), (70, 1), (72, -1)]]), ([[(1, -1), (2, -1), (3, -1), (4, 1), (6, -1), (9, -1), (12, -1), (15, 1), (29, 1), (31, 1)], [(33, -1), (34, -1), (35, 1), (36, 1), (37, -1), (38, 1), (40, -1), (41, 1), (42, 1), (44, 1)], [(46, -1), (47, -1), (48, -1), (50, -1)]], [[(1, 1), (2, -1), (5, 1), (9, 1), (15, -1), (18, -1), (19, -1), (27, -1), (35, 1), (39, 1), (44, 1), (56, 1), (63, -1), (67, -1), (69, -1), (70, -1), (71, -1), (73, -1), (74, 1)], [(2, -1), (14, -1), (15, -1), (16, 1), (18, -1), (20, 1), (23, 1), (30, -1), (32, 1), (34, -1), (35, 1), (36, 1), (42, 1), (44, 1), (48, 1), (54, -1), (56, 1), (60, -1), (62, -1), (66, -1), (67, -1), (68, 1), (70, -1), (72, 1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1)]], []), ([[(9, -1)]], []), ([[(11, -1)]], []), ([[(2, -1), (5, -1), (7, 1), (9, -1), (13, -1), (21, -1), (25, 1), (27, -1)]], []), ([[(1, -1), (2, -1), (9, -1), (12, -1), (13, -1), (25, 1), (26, -1)]], []), ([[(16, 1)]], []), ([[(18, 1)]], []), ([[(1, -1), (5, 1), (12, -1), (21, 1), (22, 1)]], [])]) (SCChunkTree.leaf [([[(19, -1)]], []), ([[(7, 1)]], []), ([[(3, 1)]], []), ([[(2, 1)]], []), ([[(2, -1)]], []), ([[(3, -1)]], []), ([[(7, -1)]], []), ([[(19, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (5, -1), (12, 1), (21, -1), (22, -1)]], []), ([[(18, -1)]], []), ([[(16, -1)]], []), ([[(1, 1), (2, 1), (9, 1), (12, 1), (13, 1), (25, -1), (26, 1)]], []), ([[(2, 1), (5, 1), (7, -1), (9, 1), (13, 1), (21, 1), (25, -1), (27, 1)]], []), ([[(11, 1)]], []), ([[(9, 1)]], []), ([[(1, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(22, -1), (23, 1)]], []), ([[(17, -1), (24, -1)]], []), ([[(6, 1), (11, -1), (12, 1), (15, -1), (16, -1), (17, -1)]], []), ([[(5, -1), (6, -1), (24, -1), (27, -1)]], []), ([[(1, -1), (2, -1), (3, -1), (9, -1), (12, -1), (13, -1), (14, 1), (23, 1), (26, -1)]], []), ([[(6, -1), (11, 1), (12, -1), (15, 1), (16, 1), (17, 1)]], []), ([[(5, 1), (13, 1), (14, -1), (15, 1), (18, 1), (19, 1)]], []), ([[(22, 1), (23, -1)]], [])]) (SCChunkTree.leaf [([[(5, -1), (13, -1), (14, 1), (15, -1), (18, -1), (19, -1)]], []), ([[(1, 1), (2, 1), (3, 1), (9, 1), (12, 1), (13, 1), (14, -1), (23, -1), (26, 1)]], []), ([[(5, 1), (6, 1), (24, 1), (27, 1)]], []), ([[(17, 1), (24, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1), (2, 1), (3, -1), (5, 2), (7, -2), (9, 1), (11, 1), (13, 2), (16, -1), (18, -1)], [(19, 1), (21, 2), (22, 1), (25, -2), (26, 1), (27, 1), (32, -2)]], [[(1, 1), (3, -2), (5, -2), (7, 2), (9, -1), (11, 2), (13, -1), (15, 1), (19, -1), (27, 1), (31, 1), (37, -1), (39, 1), (45, -1), (59, 2), (61, -2), (67, 1), (69, -1), (73, 1)]]), ([[(1, 1), (2, -1), (3, 1), (5, -2), (7, 2), (9, -1), (11, -1), (13, -2), (16, 1), (18, 1)], [(19, -1), (21, -2), (22, -1), (25, 2), (26, -1), (27, -1), (32, 2)]], [[(1, -1), (3, 2), (5, 2), (7, -2), (9, 1), (11, -2), (13, 1), (15, -1), (19, 1), (27, -1), (31, -1), (37, 1), (39, -1), (45, 1), (59, -2), (61, 2), (67, -1), (69, 1), (73, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1)]], []), ([[(8, -1)]], []), ([[(10, -1)]], []), ([[(27, 1), (34, -1)]], []), ([[(26, 1), (36, 1)]], []), ([[(16, -1), (28, 1)]], []), ([[(18, -1), (35, 1)]], []), ([[(22, -1), (45, 1)]], [])]) (SCChunkTree.leaf [([[(19, 1), (41, -1)]], []), ([[(39, -1)]], []), ([[(42, -1)]], []), ([[(33, -1)]], []), ([[(33, 1)]], []), ([[(42, 1)]], []), ([[(39, 1)]], []), ([[(19, -1), (41, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(22, 1), (45, -1)]], []), ([[(18, 1), (35, -1)]], []), ([[(16, 1), (28, -1)]], []), ([[(26, -1), (36, -1)]], []), ([[(27, -1), (34, 1)]], []), ([[(10, 1)]], []), ([[(8, 1)]], []), ([[(0, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1), (4, 1), (45, -1), (46, -1), (48, -1)]], []), ([[(8, -1), (30, -1), (37, -1), (39, -1), (40, -1)]], []), ([[(6, 1), (10, -1), (11, -1), (12, 1), (15, -1), (28, -1), (29, -1), (30, -1), (31, -1)]], []), ([[(38, -1)]], [])]) (SCChunkTree.leaf [([[(1, -1), (2, -1), (3, -1), (9, -1), (12, -1), (13, -1), (14, 1), (36, 1), (42, 1), (43, 1)], [(46, -1), (47, -1)]], [[(8, -1), (15, -1), (16, 1), (23, 1), (34, -1), (35, 1), (42, 1), (60, -1), (67, -1), (68, 1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(31, -1)]], []), ([[(44, -1)]], []), ([[(48, -1)]], []), ([[(44, 1)]], []), ([[(40, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (2, 1), (3, 1), (9, 1), (12, 1), (13, 1), (14, -1), (36, -1), (42, -1), (43, -1)], [(46, 1), (47, 1)]], [[(8, 1), (15, 1), (16, -1), (23, -1), (34, 1), (35, -1), (42, -1), (60, 1), (67, 1), (68, -1)]])]) (SCChunkTree.leaf [([[(5, -1), (6, -1), (29, 1), (33, -1), (34, -1), (37, -1), (38, 1)]], []), ([[(38, 1)]], []), ([[(47, 1)]], []), ([[(8, 1), (30, 1), (37, 1), (39, 1), (40, 1)]], []), ([[(4, 1), (5, 1), (13, 1), (14, -1), (15, 1), (35, 1), (41, 1), (43, -1), (44, 1)]], []), ([[(4, -1), (5, -1), (13, -1), (14, 1), (15, -1), (35, -1), (41, -1), (43, 1), (44, -1)]], []), ([[(47, -1)]], []), ([[(5, 1), (6, 1), (29, -1), (33, 1), (34, 1), (37, 1), (38, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(40, -1)]], []), ([[(48, 1)]], []), ([[(31, 1)]], []), ([[(6, -1), (10, 1), (11, 1), (12, -1), (15, 1), (28, 1), (29, 1), (30, 1), (31, 1)]], []), ([[(0, 1), (4, -1), (45, 1), (46, 1), (48, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1), (2, 1), (5, 1), (7, -1), (9, 1), (11, 1), (13, 1), (16, -1), (21, 1), (25, -1)], [(28, 1), (32, -1), (34, 1), (35, -1), (36, -1), (39, -1), (50, 1)]], [[(0, 1), (1, -1), (5, -1), (9, -1), (13, -1), (23, 1), (27, 1), (35, 1), (37, -1), (39, 1), (43, 1), (55, 1), (61, -1), (63, 1), (73, 1), (75, 1), (76, -1)]]), ([[(1, 1), (3, 1), (5, -1), (7, 1), (8, -1), (10, 1), (13, -1), (16, 1), (21, -1), (25, 1)], [(32, 1), (33, 1), (41, -1), (42, -1), (45, -1), (50, 1)]], [[(1, -1), (4, 1), (5, 1), (6, -1), (9, -1), (13, 1), (15, 1), (19, 1), (23, -1), (35, -1), (37, 1), (39, -1), (43, -1), (55, -1), (61, 1), (67, 1), (69, 1), (70, 1), (72, -1)]])]) (SCChunkTree.leaf [([[(1, -1), (3, -1), (5, 1), (7, -1), (8, 1), (10, -1), (13, 1), (16, -1), (21, 1), (25, -1)], [(32, -1), (33, -1), (41, 1), (42, 1), (45, 1), (50, -1)]], [[(1, 1), (4, -1), (5, -1), (6, 1), (9, 1), (13, -1), (15, -1), (19, -1), (23, 1), (35, 1), (37, -1), (39, 1), (43, 1), (55, 1), (61, -1), (67, -1), (69, -1), (70, -1), (72, 1)]]), ([[(0, 1), (2, -1), (5, -1), (7, 1), (9, -1), (11, -1), (13, -1), (16, 1), (21, -1), (25, 1)], [(28, -1), (32, 1), (34, -1), (35, 1), (36, 1), (39, 1), (50, -1)]], [[(0, -1), (1, 1), (5, 1), (9, 1), (13, 1), (23, -1), (27, -1), (35, -1), (37, 1), (39, -1), (43, -1), (55, -1), (61, 1), (63, -1), (73, -1), (75, -1), (76, 1)]])]))))))
def su_tree_q52_d156 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(107, 1)]], []), ([[(69, 1)]], []), ([[(58, -1)]], []), ([[(59, -1)]], []), ([[(43, 1)]], []), ([[(17, 1)]], []), ([[(15, 1), (25, 1), (29, -1), (58, -1), (66, -1), (80, 1)]], []), ([[(60, -1)]], [])]) (SCChunkTree.leaf [([[(106, 1)]], []), ([[(68, 1)]], []), ([[(105, 1)]], []), ([[(67, 1)]], []), ([[(27, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(25, -1), (27, 1), (31, -1), (45, -1), (60, -1), (63, 1), (64, -1), (65, 1), (66, 1), (69, -1)], [(98, -1), (101, 1), (102, -1), (103, 1), (104, 1), (107, -1), (118, -1), (124, -1), (126, -1), (127, 1)], [(128, -1), (129, 1), (135, 1)]], [[(1, 1), (2, 1), (8, -1), (14, 1), (19, -1), (20, -1), (21, -1), (26, 1), (31, 1), (32, -1), (33, -1), (37, 1), (44, -1), (45, -1), (50, 1), (56, -1), (59, 1), (61, 1), (62, 1), (68, -1), (71, -1), (74, 1)], [(0, 1), (10, -1), (18, 1), (19, -1), (22, -1), (26, 1), (31, 1), (32, -1), (34, -1), (36, 1), (46, -1), (48, 1), (56, -1), (58, -1), (59, 1), (60, 1), (71, -1), (72, 1), (74, 1), (76, -1)]]), ([[(17, 1), (25, -1), (27, 1), (28, 1), (29, -1), (59, -1), (62, 1), (65, 1), (69, -1), (78, 1)], [(97, -1), (99, -1), (100, 1), (101, 1), (103, 1), (107, -1), (116, -1), (118, -1), (124, -1), (125, -1)], [(128, -1), (131, 1)]], [[(1, 1), (17, -1), (33, -1), (35, 1), (45, -1), (49, -1), (57, 1), (59, 1), (69, 1)], [(0, 1), (2, -1), (17, -1), (24, -1), (26, 1), (35, 1), (50, -1), (52, 1), (59, 1), (74, 1), (76, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(28, 1), (29, -1), (31, 1), (45, 1), (59, -1), (60, 1), (61, -1), (62, 1), (64, 1), (66, -1)], [(97, -1), (98, 1), (99, -1), (100, 1), (102, 1), (104, -1), (116, -1), (125, -1), (126, 1), (127, -1)], [(129, -1), (131, 1), (135, -1)]], [[(2, -1), (8, 1), (11, -1), (14, -1), (20, 1), (21, 1), (26, -1), (32, 1), (35, 1), (37, -1), (39, 1), (44, 1), (49, -1), (50, -1), (56, 1), (57, 1), (61, -1), (62, -1), (63, -1), (68, 1), (69, 1), (74, -1)], [(2, -1), (10, 1), (11, -1), (18, -1), (22, 1), (24, -1), (32, 1), (34, 1), (35, 1), (36, -1), (39, 1), (46, 1), (48, -1), (50, -1), (52, 1), (56, 1), (58, 1), (60, -1), (63, -1), (72, -1)]])]) (SCChunkTree.leaf [([[(64, -1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(15, 1), (25, 1), (27, -1), (28, -1), (31, 1), (45, 1), (63, -1), (64, 1), (65, -1), (66, -1)], [(68, -1), (69, 1), (81, 1), (98, 1), (101, -1), (102, 1), (103, -1), (104, -1), (107, 1), (118, 1)], [(124, 1), (126, 1), (127, -1), (128, 1), (129, -1), (135, -1)]], [[(2, -1), (3, -1), (8, 1), (14, -1), (19, 1), (20, 1), (21, 1), (26, -1), (29, -1), (32, 1), (33, 1), (35, -1), (37, -1), (44, 1), (45, 1), (50, -1), (56, 1), (62, -1), (67, 1), (68, 1), (71, 1), (74, -1), (75, -1)], [(0, -1), (2, -1), (8, 1), (10, 1), (14, -1), (18, -1), (20, 1), (22, 1), (26, -1), (30, -1), (32, 1), (34, 1), (35, -1), (41, 1), (44, 1), (46, 1), (54, -1), (56, 1), (58, 1), (60, -1), (62, -1), (66, -1), (71, 1), (74, -1), (76, 1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(63, -1)]], []), ([[(61, 1)]], []), ([[(28, 1)]], []), ([[(28, 1), (29, -1)]], []), ([[(17, -1), (27, -1), (28, -1), (29, 1), (62, -1), (69, 1)]], [])]) (SCChunkTree.leaf [([[(17, -1), (27, -1), (28, -1), (29, 1), (31, 2), (58, 1), (59, -1), (60, 1), (61, -1), (63, -1)], [(64, 1), (65, -1), (66, -1), (67, 1), (68, -1), (69, 2), (78, -1), (79, -1), (96, 1), (98, 1)], [(101, -2), (102, 1), (103, -2), (104, -1), (105, 1), (106, -1), (107, 2), (116, 1), (118, 1), (124, 1)], [(125, 1), (128, 1), (131, -1), (134, 1), (135, -1)]], [[(3, -2), (5, 1), (15, 1), (19, 1), (23, -1), (27, -1), (35, -1), (39, -1), (43, 2), (45, 1), (55, 1), (57, 1), (61, -1), (63, -1), (67, 3), (69, 1), (73, -1), (75, -3)], [(1, -2), (9, 1), (13, -1), (15, 1), (21, 1), (23, -1), (30, -1), (33, 2), (35, -1), (36, -1), (37, -1), (40, 1), (45, 2), (46, 1), (53, 1), (67, 1)], [(0, -2), (2, 1), (4, 1), (6, -1), (8, -1), (10, 1), (15, 1), (16, 1), (18, -1), (22, 1), (23, -1), (28, 1), (30, -1), (34, 1), (35, -1), (36, -1), (40, 1), (46, 1), (48, -1), (50, 1), (53, 1), (54, -1), (58, 1), (60, -2), (66, -1), (67, 1), (70, 1), (72, -1), (74, -1), (76, 2)]]), ([[(15, -1), (25, -1), (27, 1), (28, 1), (31, -1), (45, -1), (63, 1), (64, -1), (65, 1), (66, 1)], [(68, 1), (69, -1), (98, -1), (101, 1), (102, -1), (103, 1), (104, 1), (107, -1), (118, -1), (124, -1)], [(126, -1), (127, 1), (128, -1), (129, 1), (135, 1)]], [[(2, 1), (3, 1), (8, -1), (14, 1), (19, -1), (20, -1), (21, -1), (26, 1), (29, 1), (32, -1), (33, -1), (35, 1), (37, 1), (44, -1), (45, -1), (50, 1), (56, -1), (62, 1), (67, -1), (68, -1), (71, -1), (74, 1), (75, 1)], [(0, 1), (9, -1), (10, -1), (14, 1), (18, 1), (20, -1), (22, -1), (26, 1), (29, 1), (30, 1), (32, -1), (34, -1), (35, 1), (44, -1), (46, -1), (48, 1), (56, -1), (58, -1), (60, 1), (61, -1), (62, 1), (66, 1), (71, -1), (74, 1), (76, -1)]])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(25, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(31, 1), (45, 1), (58, 1), (60, 1), (63, -1), (64, 1), (66, -1), (68, -1), (98, 1), (101, -1)], [(102, 1), (103, -1), (104, -1), (107, 1), (118, 1), (124, 1), (126, 1), (127, -1), (128, 1), (129, -1)], [(135, -1)]], [[(2, -1), (8, 1), (9, 1), (14, -1), (20, 1), (21, 1), (22, 1), (26, -1), (27, -1), (30, -1), (31, -1), (32, 1), (37, -1), (44, 1), (46, 1), (50, -1), (54, -1), (56, 1), (62, -1), (68, 1), (73, -1), (74, -1)], [(0, -1), (1, 1), (9, 1), (10, 1), (22, 1), (24, -1), (27, -1), (31, -1), (33, -1), (34, 1), (36, -1), (46, 1), (48, -1), (58, 1), (60, -1), (70, 1), (72, -1), (73, -1)]]), ([[(17, -1), (27, -1), (28, -1), (29, 1), (31, 1), (45, 1), (58, 1), (63, -1), (64, 1), (65, -1)], [(68, -1), (69, 1), (98, 1), (101, -1), (102, 1), (103, -1), (104, -1), (107, 1), (118, 1), (124, 1)], [(126, 1), (127, -1), (128, 1), (129, -1), (135, -1)]], [[(2, -1), (3, -1), (5, 1), (8, 1), (14, -1), (19, 1), (20, 1), (23, -1), (26, -1), (32, 1), (33, 1), (35, -1), (37, -1), (44, 1), (45, 1), (50, -1), (56, 1), (62, -1), (67, 1), (68, 1), (73, -1), (74, -1), (75, -1)], [(0, -1), (5, 1), (9, 1), (10, 1), (14, -1), (18, -1), (20, 1), (21, -1), (22, 1), (23, -1), (26, -1), (30, -1), (32, 1), (34, 1), (35, -1), (44, 1), (46, 1), (48, -1), (56, 1), (58, 1), (60, -1), (61, 1), (62, -1), (66, -1), (73, -1), (74, -1), (76, 1)]])]) (SCChunkTree.leaf [([[(64, -1), (102, -1)]], []), ([[(41, -1), (80, 1), (96, 1), (104, 1), (120, -1), (126, -1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(15, 1), (25, 1), (27, -1), (28, -1), (31, 1), (41, 1), (45, 1), (63, -1), (64, 1), (65, -1)], [(66, -1), (68, -1), (69, 1), (101, -1), (102, 1), (103, -1), (104, -1), (106, -1), (107, 1), (118, 1)], [(122, 1), (124, 1), (126, 1), (128, 1), (129, -1), (135, -1)]], [[(2, -1), (3, -1), (8, 1), (14, -2), (19, 1), (20, 1), (26, -1), (32, 1), (33, 1), (35, -1), (37, -1), (43, 1), (44, 1), (45, 1), (50, -1), (55, 1), (56, 1), (67, 1), (68, 1), (71, 1), (74, -1), (75, -1)], [(0, -1), (2, -1), (4, 1), (8, 1), (10, 1), (14, -2), (18, -1), (20, 1), (22, 1), (26, -1), (32, 1), (34, 1), (35, -1), (44, 1), (54, -1), (56, 1), (58, 1), (60, -1), (66, -1), (71, 1), (72, -1), (74, -1), (76, 1)]])]) (SCChunkTree.leaf [([[(129, 1)]], []), ([[(31, 1), (58, 1), (60, 1), (64, 1), (67, 1), (68, -1)]], []), ([[(96, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(17, -1), (27, -1), (28, -1), (29, 1), (31, 1), (45, 1), (58, 1), (63, -1), (64, 1), (65, -1)], [(68, -1), (69, 1), (98, 1), (101, -1), (102, 1), (103, -1), (107, 1), (118, 1), (124, 1), (126, 1)], [(127, -1), (128, 1), (129, -1), (135, -1)]], [[(2, -1), (3, -1), (5, 1), (8, 1), (14, -1), (19, 1), (20, 1), (23, -1), (26, -1), (32, 1), (33, 1), (35, -1), (37, -1), (44, 1), (45, 1), (50, -1), (56, 1), (62, -1), (67, 1), (68, 1), (73, -1), (74, -1), (75, -1)], [(0, -1), (5, 1), (9, 1), (18, -1), (20, 1), (22, 1), (23, -1), (26, -1), (30, -1), (32, 1), (34, 1), (35, -1), (36, -1), (46, 1), (48, -1), (56, 1), (58, 1), (60, -1), (61, 1), (62, -1), (66, 1), (73, -1), (74, -1), (76, 1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(63, -1), (101, -1)]], [])]) (SCChunkTree.leaf [([[(31, -1), (45, -1), (58, -1), (60, -1), (63, 1), (64, -1), (66, 1), (68, 1), (98, -1), (101, 1)], [(102, -1), (104, 1), (107, -1), (118, -1), (124, -1), (126, -1), (127, 1), (128, -1), (129, 1), (135, 1)]], [[(2, 1), (8, -1), (9, -1), (14, 1), (20, -1), (21, -1), (22, -1), (26, 1), (27, 1), (30, 1), (31, 1), (32, -1), (37, 1), (44, -1), (46, -1), (50, 1), (54, 1), (56, -1), (62, 1), (68, -1), (73, 1), (74, 1)]]), ([[(15, -1), (25, -1), (27, 1), (28, 1), (31, -1), (41, -1), (45, -1), (63, 1), (64, -1), (65, 1)], [(66, 1), (68, 1), (69, -1), (98, -1), (101, 1), (102, -1), (103, 1), (104, 1), (107, -1), (118, -1)], [(124, -1), (126, -1), (127, 1), (128, -1), (129, 1), (135, 1)]], [[(2, 1), (3, 1), (8, -1), (14, 2), (19, -1), (20, -1), (26, 1), (32, -1), (33, -1), (35, 1), (37, 1), (43, -1), (44, -1), (45, -1), (50, 1), (55, -1), (56, -1), (67, -1), (68, -1), (71, -1), (74, 1), (75, 1)], [(0, 1), (2, 1), (8, -1), (9, -1), (10, -1), (14, 2), (18, 1), (20, -1), (22, -1), (26, 1), (30, 1), (32, -1), (34, -1), (35, 1), (44, -1), (46, -1), (54, 1), (56, -1), (58, -1), (60, 1), (61, -1), (66, 1), (71, -1), (74, 1), (76, -1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(45, 2), (116, -1), (118, 1), (122, 1), (124, 1), (125, -1), (126, 1), (127, -1), (128, 1), (129, -1)], [(130, -1), (131, 1), (134, -1), (135, -1)]], [[(2, -1), (4, -1), (16, -1), (18, 1), (20, 1), (22, 1), (24, -1), (28, -1), (30, 1), (32, 1), (34, 1), (36, -1), (42, 1), (44, 1), (46, 1), (48, -1), (50, -1), (54, 1), (60, -1), (62, -1), (66, 1), (70, 1), (72, -1), (76, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(98, 1)]], []), ([[(127, -1)]], []), ([[(61, 1), (99, 1)]], []), ([[(97, 1)]], []), ([[(43, 1), (78, -1), (99, 1), (101, -1), (116, 1), (124, 1)]], []), ([[(116, 1)]], []), ([[(17, -1), (27, -1), (28, -1), (29, 1), (62, -1), (69, 1), (100, -1)]], [])]) (SCChunkTree.leaf [([[(17, 1), (27, 1), (28, 1), (29, -1), (43, 1), (62, 1), (69, -1), (100, 1), (107, -1), (128, -1)], [(131, 1)]], [[(0, 1), (2, -1), (15, -1), (23, 1), (26, -1), (35, 1), (52, 1), (67, -1)]])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(125, -1)]], []), ([[(128, 1)]], []), ([[(3, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(31, -2), (45, -1), (58, -1), (59, 1), (60, -1), (61, 1), (62, -1), (63, 1), (64, -1), (65, 1)], [(66, 1), (67, -1), (68, 1), (69, -1), (96, -1), (97, 1), (98, -1), (99, 1), (100, -1), (101, 1)], [(102, -1), (103, 1), (104, 1), (105, -1), (106, 1), (107, -1), (118, -1), (124, -1), (126, -1), (127, 1)], [(128, -1), (129, 1), (134, -1), (135, 1)]], [[(2, 1), (3, 1), (8, -1), (14, 1), (19, -1), (20, -1), (26, 1), (27, 1), (32, -1), (33, -1), (37, 1), (43, -1), (44, -1), (45, -1), (49, 1), (50, 1), (55, -1), (56, -1), (57, -1), (61, 1), (62, 1), (63, 1), (67, -1), (68, -1), (69, -1), (73, 1), (74, 1), (75, 1)], [(1, 1), (2, 1), (8, -1), (9, -1), (13, 1), (14, 1), (20, -1), (21, -1), (22, -1), (24, 1), (26, 1), (28, -1), (30, 1), (32, -1), (33, -1), (34, -1), (36, 1), (37, 1), (40, -1), (42, 1), (44, -1), (46, -1), (48, 1), (50, 1), (52, -1), (54, 1), (56, -1), (62, 1), (68, -1), (74, 1)], [(0, 1), (4, -1), (6, 1), (10, -1), (18, 1), (22, -1), (24, 1), (26, 1), (28, -1), (32, -1), (34, -2), (36, 2), (40, -1), (42, 1), (46, -1), (48, 2), (52, -1), (56, -1), (58, -1), (60, 1), (70, -1), (72, 2), (74, 1), (76, -1)]])]) (SCChunkTree.leaf [([[(1, -1)]], []), ([[(5, 1)]], [])]))))))
def tree_q52_d156 : SpFarkasTree := (SpFarkasTree.branch 50 0 (SpFarkasTree.branch 48 0 (SpFarkasTree.branch 47 0 (SpFarkasTree.branch 46 0 (SpFarkasTree.leaf 2 [(2, 2), (4, 2), (6, -2), (8, -2), (10, -2), (11, 1), (14, 2), (15, -2), (18, -2), (20, -2), (22, -2), (23, 1), (27, 2), (28, 2), (30, -2), (31, -2), (32, -2), (35, -1), (36, 2), (40, 2), (42, -2), (44, -2), (46, -2), (47, -1), (48, 2), (49, 2), (50, 2), (52, -2), (53, 2), (54, -2), (56, -2), (58, -2), (59, 1), (62, 2), (63, -2), (66, -2), (68, -2), (69, 2), (70, -2), (71, -1), (72, 2), (74, 2)] [(46, 4), (48, 2), (50, 16)] []) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (2, 2), (4, 2), (6, -2), (8, -2), (10, -2), (11, -1), (14, 2), (16, 2), (18, -2), (19, -2), (20, -2), (22, -2), (23, -1), (26, 2), (28, 2), (30, -2), (32, -2), (33, 2), (35, 1), (36, 2), (39, -2), (40, 2), (44, -2), (46, -2), (47, 1), (48, 2), (50, -2), (53, -2), (54, -2), (56, -2), (58, -2), (59, -1), (62, 2), (66, -2), (67, 2), (68, -2), (70, -2), (71, 1), (72, 2), (74, 2), (75, 2)] [(47, 4), (48, 4), (50, 18)] [(46, 6)])) (SpFarkasTree.branch 42 (-1) (SpFarkasTree.leaf 2 [(2, 2), (3, 2), (4, 2), (6, -2), (7, 2), (10, -2), (11, 1), (14, 2), (16, 2), (17, -2), (18, -2), (20, -2), (23, 1), (30, -2), (32, -2), (34, -2), (35, -1), (36, 2), (39, 2), (40, 2), (44, -2), (46, -2), (47, 1), (48, 2), (56, -2), (57, -2), (58, -2), (59, -1), (60, 2), (62, 2), (66, -2), (68, 2), (69, 2), (70, -2), (71, -1), (72, 2), (74, 2), (75, -2)] [(42, 4), (48, 2), (50, 18)] [(47, 2)]) (SpFarkasTree.leaf 2 [(2, 2), (3, -2), (4, 2), (6, -2), (7, -2), (8, 2), (10, -2), (11, -1), (14, 2), (16, 2), (17, 1), (18, -2), (19, -1), (20, -2), (22, -1), (23, -1), (30, -2), (32, -2), (35, 1), (36, 2), (39, -2), (40, 2), (42, -2), (43, -1), (44, -2), (46, -2), (48, -1), (49, -1), (50, 1), (52, 1), (53, -1), (54, -1), (55, 1), (56, -2), (57, 1), (58, -2), (60, 2), (62, 2), (66, -2), (67, 1), (68, 1), (69, -2), (70, -2), (71, 1), (72, 2), (74, 2), (75, 2)] [(48, 2), (50, 14)] [(42, 4), (47, 6)]))) (SpFarkasTree.branch 45 0 (SpFarkasTree.leaf 2 [(0, 2), (4, 2), (5, 2), (6, -2), (8, -2), (10, -2), (11, 1), (14, 2), (15, 2), (18, -2), (20, -2), (22, 2), (23, 1), (24, 2), (28, 2), (30, -2), (31, 2), (32, -2), (33, -2), (34, -2), (35, 1), (36, 2), (40, 2), (43, -2), (44, -2), (45, 2), (46, -2), (47, 1), (48, 2), (49, -2), (52, -2), (55, 2), (56, -2), (58, -2), (59, -1), (60, 2), (62, 2), (66, -2), (68, -2), (69, -2), (70, -2), (71, 1), (72, 2), (74, -2), (76, 2)] [(45, 6), (50, 20)] [(48, 6)]) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (4, 2), (5, -2), (6, -2), (8, -2), (10, -2), (11, -1), (14, 2), (16, 2), (18, -2), (19, 2), (20, -2), (23, -1), (28, 2), (30, -2), (32, -2), (35, -1), (36, 2), (40, 2), (43, 2), (44, -2), (46, -2), (47, -1), (49, 2), (52, 2), (55, -2), (56, -2), (57, 2), (58, -2), (59, 1), (60, 2), (62, 2), (66, -2), (67, -2), (68, -2), (70, -2), (71, -1), (72, 2), (76, 2)] [(50, 16)] [(45, 4), (48, 2)]))) (SpFarkasTree.branch 48 0 (SpFarkasTree.branch 45 (-1) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (4, -2), (5, 2), (6, 2), (8, 2), (10, 2), (11, 1), (14, -2), (18, 2), (19, -2), (20, 2), (23, 1), (26, 2), (28, -2), (30, 2), (32, 2), (35, 1), (36, -2), (40, -2), (43, -2), (44, 2), (46, 2), (47, 1), (49, -2), (50, 2), (52, -2), (55, 2), (56, 2), (57, -2), (58, 2), (59, -1), (62, -2), (66, 2), (67, 2), (68, 2), (70, 2), (71, 1), (72, -2), (76, -2)] [(45, 4), (48, 4)] [(50, 14)]) (SpFarkasTree.leaf 2 [(0, -2), (4, -2), (5, -2), (6, 2), (8, 2), (10, 2), (11, -1), (14, -2), (18, 2), (19, 2), (20, 2), (23, -1), (24, -2), (26, 2), (30, 2), (32, 2), (35, -1), (36, -2), (40, -2), (43, 2), (44, 2), (46, 2), (47, -1), (48, -2), (49, 2), (50, 2), (52, 2), (55, -2), (56, 2), (57, 2), (58, 2), (59, 1), (62, -2), (66, 2), (67, -2), (68, 2), (70, 2), (71, -1), (72, -2), (74, 2), (76, -2)] [(48, 8)] [(45, 6), (50, 18)])) (SpFarkasTree.branch 46 1 (SpFarkasTree.branch 42 (-1) (SpFarkasTree.leaf 2 [(2, -2), (4, -2), (6, 2), (8, 2), (10, 2), (11, 1), (14, -2), (15, -2), (16, -2), (18, 2), (20, 2), (22, 2), (23, 1), (26, -2), (27, 2), (28, -2), (30, 2), (31, -2), (32, 2), (35, -1), (36, -2), (40, -2), (42, 2), (44, 2), (46, 2), (47, -1), (48, -2), (49, 2), (50, 2), (52, -2), (53, 2), (54, 2), (56, 2), (58, 2), (59, 1), (60, -2), (62, -2), (63, -2), (66, 2), (68, 2), (69, 2), (70, 2), (71, -1), (72, -2), (74, -2)] [(42, 4), (46, 6)] [(48, 4), (50, 18)]) (SpFarkasTree.leaf 2 [(2, -2), (4, -2), (6, 2), (8, -1), (10, 2), (11, -1), (14, -2), (15, 2), (16, -2), (17, 1), (18, 2), (19, 1), (20, 2), (23, -1), (26, -1), (27, -2), (30, 2), (31, 2), (32, 2), (34, 2), (35, 1), (36, -2), (40, -2), (42, -2), (43, 1), (44, 2), (46, 2), (48, -1), (49, -1), (50, 2), (52, 1), (53, -1), (55, -1), (56, 2), (57, 1), (58, 2), (60, -2), (62, -2), (63, 2), (66, 2), (67, -1), (68, -2), (69, -2), (70, 2), (71, 1), (72, -2), (74, -2)] [(46, 2)] [(42, 6), (48, 3), (50, 17)])) (SpFarkasTree.leaf 2 [(2, -2), (3, -2), (4, -2), (6, 2), (7, -2), (8, 2), (10, 2), (11, -1), (14, -2), (18, 2), (19, -2), (20, 2), (22, 2), (23, -1), (28, -2), (30, 2), (32, 2), (35, 1), (36, -2), (39, -2), (40, -2), (42, 2), (43, -2), (44, 2), (46, 2), (47, 1), (48, -2), (49, -2), (50, -2), (52, 2), (53, -2), (54, 2), (55, 2), (56, 2), (58, 2), (59, -1), (62, -2), (66, 2), (67, 2), (68, 2), (69, -2), (70, 2), (71, 1), (72, -2), (74, -2), (75, 2)] [] [(46, 4), (48, 2), (50, 16)]))))
theorem target_q52_d156_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q52_d156.length →
      l1Norm (vecSub (toDenseK 77 xi_q52_d156) (matVecLeftK 77 coeffs (G_q52_d156.map (toDenseK 77)))) ≥ 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q52_d156.length ∧
      l1Norm (vecSub (toDenseK 77 xi_q52_d156) (matVecLeftK 77 coeffs (G_q52_d156.map (toDenseK 77)))) = 7) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q52_d156.length ∧
      vecSub (scaleVec 2 (toDenseK 77 xi_q52_d156)) (matVecLeftK 77 coeffs (G_q52_d156.map (toDenseK 77))) = zeroVec 77) ∧
    (∀ (z : List Int), z.length = H_q52_d156.length →
      ∃ (coeffs : List Int), coeffs.length = G_q52_d156.length ∧
        matVecLeftK 77 z (H_q52_d156.map (toDenseK 77)) =
        matVecLeftK 77 coeffs (G_q52_d156.map (toDenseK 77))) := by
  have hwH : HT_q52_d156.wellSized = true := by decide
  have hwG : GT_q52_d156.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q52_d156 sc_tree_q52_d156 GT_q52_d156 = true := by decide
    have hsc := checkSCTree_sound HT_q52_d156 hwH sc_tree_q52_d156 GT_q52_d156 hsc_ok
    have hft : checkSpTree 77 H_q52_d156 xi_q52_d156 6 tree_q52_d156 = true := by decide
    exact sp_gens_farkas_lower_bound 77 H_q52_d156 _ G_q52_d156 xi_q52_d156 6 tree_q52_d156 hsc hft
  · have hw := sp_witness_upper_bound_splitT 77 GT_q52_d156 hwG [[(17, 1), (29, -1), (31, 1), (41, -1), (45, -2), (59, -1), (62, 1), (63, -1), (64, 1), (66, -1)], [(68, -1), (79, -1), (80, 1), (81, 1), (96, 1), (98, 1), (100, 1), (101, -1), (102, 1), (103, -1)], [(116, 1), (122, -1), (124, -1), (125, 1), (126, -1), (128, -1), (130, 1), (134, 1)]] [[(2, 2), (5, -1), (8, -2), (14, 3), (19, 1), (20, -2), (21, 1), (26, 2), (29, -1), (32, -2), (37, -1), (44, -2), (45, 1), (47, -1), (49, -1), (50, 2), (56, -2), (62, 1), (67, 1), (68, -2), (69, 1), (71, 1), (74, 2)], [(2, 2), (5, -1), (8, -2), (14, 3), (16, 1), (17, -1), (18, -1), (20, -2), (22, 1), (24, -1), (26, 2), (29, 1), (30, -1), (32, -2), (36, -1), (40, 1), (41, 1), (44, -2), (46, 1), (47, -1), (50, 2), (52, 1), (53, 1), (54, -1), (56, -2), (58, 1), (60, -1), (62, 1), (65, 1), (68, -2), (71, 1), (74, 2)]] rem_q52_d156 xi_q52_d156 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q52_d156 = 7 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 77 GT_q52_d156 hwG [[(15, 1), (17, 1), (25, 1), (27, -1), (29, -1), (31, 3), (41, -1), (43, -1), (45, -2), (59, -2)], [(60, 1), (61, -1), (62, 1), (63, -2), (64, 2), (65, -1), (66, -3), (67, 1), (68, -2), (69, 2)], [(79, -2), (80, 2), (81, 2), (96, 2), (98, 3), (99, -1), (100, 1), (101, -2), (102, 2), (103, -3)], [(104, -1), (105, 1), (107, 2), (116, 1), (118, 1), (122, -2), (125, 2), (126, -1), (127, -1), (130, 1)], [(131, -1), (134, 2), (135, -1)]] [[(2, 3), (3, -2), (5, -2), (8, -2), (14, 3), (15, -1), (19, 3), (20, -2), (26, 2), (27, -2), (29, -2), (31, 3), (32, -2), (39, -3), (43, 4), (44, -2), (50, 2), (55, 4), (56, -2), (62, 1), (63, -3), (67, 3), (68, -2), (69, 2), (71, 2), (74, 1), (75, -4)], [(1, -2), (2, 3), (5, -2), (8, -2), (9, 2), (13, -1), (14, 3), (20, -2), (21, 3), (26, 2), (29, -2), (32, -2), (33, 1), (37, -2), (44, -2), (45, 2), (49, -1), (50, 2), (56, -2), (57, 1), (61, -1), (62, 1), (68, -2), (69, 2), (71, 2), (74, 1)], [(1, -2), (2, 3), (5, -2), (8, -2), (13, -1), (14, 3), (16, 3), (17, -2), (18, -2), (20, -2), (21, 1), (22, 2), (24, -1), (26, 2), (28, 1), (29, 2), (30, -3), (32, -2), (36, -2), (40, 2), (41, 2), (44, -2), (46, 3), (48, -1), (50, 2), (52, 1), (53, 2), (54, -2), (56, -2), (58, 2), (60, -3), (62, 1), (65, 2), (68, -2), (71, 2), (74, 1)], [(0, -2), (2, 3), (4, 2), (5, -2), (6, -2), (10, 1), (16, 2), (17, -2), (18, -2), (20, -2), (22, 1), (24, -1), (28, 2), (29, 2), (30, -2), (32, -2), (34, 1), (36, -1), (40, 2), (41, 2), (42, -2), (46, 1), (48, -1), (50, 3), (52, 1), (53, 2), (54, -2), (58, 1), (60, -1), (62, 2), (65, 2), (66, -2), (68, -2), (70, 1), (71, 2), (72, -1), (76, 2)]] xi_q52_d156 (by decide)
  · have hsu_ok : checkSCTree GT_q52_d156 su_tree_q52_d156 HT_q52_d156 = true := by decide
    have hsu := checkSCTree_sound GT_q52_d156 hwG su_tree_q52_d156 HT_q52_d156 hsu_ok
    exact checkSparseGens_basis_sound 77 G_q52_d156 _ H_q52_d156 hsu

/-! Target q=68, d=68 (K=33, opt_ell=10) -/
def xi_q68_d68 : List (Nat × Int) := [(0, 1), (1, -1), (3, 1), (4, 1), (5, -1), (6, -1), (8, 1), (9, -1), (11, 1), (12, 1), (13, 1), (17, -1), (18, -1), (21, -1), (22, -1), (25, -1), (29, -1), (30, -1)]
def rem_q68_d68 : List (Nat × Int) := [(0, -1), (6, 1), (10, 1), (14, 1), (19, -1), (20, -1), (24, -1), (28, -1), (30, 1), (31, 1)]
def HT_q68_d68 : SpVecTree := (SpVecTree.node 8 17 (SpVecTree.leaf [[(0, -1), (1, 1), (32, 1)], [(1, -1), (3, 1), (31, 1)], [(3, -1), (7, 1), (29, 1)], [(2, -1), (5, 1), (30, 1)], [(9, 1), (19, -1), (23, -1)], [(4, 1), (9, -1), (28, -1)], [(11, 1), (21, -1), (23, -1)], [(5, 1), (11, -1), (27, -1)]]) (SpVecTree.node 8 9 (SpVecTree.leaf [[(13, 1), (19, -1), (27, -1)], [(10, 1), (21, -1), (22, -1)], [(6, 1), (13, -1), (26, -1)], [(14, 1), (18, -1), (29, -1)], [(7, -1), (15, 1), (25, 1)], [(15, -1), (17, 1), (31, 1)], [(12, 1), (20, -1), (25, -1)], [(8, 1), (17, -1), (24, -1)]]) (SpVecTree.leaf [[(0, 1), (2, -1), (4, 1), (6, -1), (8, 1), (10, -1), (12, 1), (14, -1), (18, -1), (20, 1), (22, -1), (24, 1), (26, -1), (28, 1), (30, -1), (32, 1)]])))
def H_q68_d68 : List (List (Nat × Int)) := HT_q68_d68.toList
def GT_q68_d68 : SpVecTree := (SpVecTree.node 16 34 (SpVecTree.node 8 16 (SpVecTree.leaf [[(1, 1), (3, -1), (31, -1)], [(5, 1), (11, -1), (27, -1)], [(9, 1), (19, -1), (23, -1)], [(13, 1), (19, -1), (27, -1)], [(15, -1), (17, 1), (31, 1)], [(11, -1), (21, 1), (23, 1)], [(7, -1), (15, 1), (25, 1)], [(3, -1), (7, 1), (29, 1)]]) (SpVecTree.leaf [[(3, 1), (7, -1), (29, -1)], [(7, 1), (15, -1), (25, -1)], [(11, 1), (21, -1), (23, -1)], [(15, 1), (17, -1), (31, -1)], [(13, -1), (19, 1), (27, 1)], [(9, -1), (19, 1), (23, 1)], [(5, -1), (11, 1), (27, 1)], [(1, -1), (3, 1), (31, 1)]])) (SpVecTree.node 8 18 (SpVecTree.leaf [[(0, 1), (1, -1), (32, -1)], [(2, 1), (5, -1), (30, -1)], [(4, 1), (9, -1), (28, -1)], [(6, 1), (13, -1), (26, -1)], [(8, 1), (17, -1), (24, -1)], [(10, 1), (21, -1), (22, -1)], [(12, 1), (20, -1), (25, -1)], [(14, 1), (18, -1), (29, -1)]]) (SpVecTree.node 8 10 (SpVecTree.leaf [[(14, -1), (18, 1), (29, 1)], [(12, -1), (20, 1), (25, 1)], [(10, -1), (21, 1), (22, 1)], [(8, -1), (17, 1), (24, 1)], [(6, -1), (13, 1), (26, 1)], [(4, -1), (9, 1), (28, 1)], [(2, -1), (5, 1), (30, 1)], [(0, -1), (1, 1), (32, 1)]]) (SpVecTree.leaf [[(0, 1), (2, -1), (4, 1), (6, -1), (8, 1), (10, -1), (12, 1), (14, -1), (18, -1), (20, 1), (22, -1), (24, 1), (26, -1), (28, 1), (30, -1), (32, 1)], [(0, -1), (2, 1), (4, -1), (6, 1), (8, -1), (10, 1), (12, -1), (14, 1), (18, 1), (20, -1), (22, 1), (24, -1), (26, 1), (28, -1), (30, 1), (32, -1)]]))))
def G_q68_d68 : List (List (Nat × Int)) := GT_q68_d68.toList
def sc_tree_q68_d68 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1)]], []), ([[(7, 1)]], []), ([[(4, 1)]], []), ([[(8, 1)]], []), ([[(13, 1)]], []), ([[(6, -1)]], []), ([[(12, 1)]], []), ([[(2, 1)]], [])]) (SCChunkTree.leaf [([[(2, -1)]], []), ([[(12, -1)]], []), ([[(6, 1)]], []), ([[(13, -1)]], []), ([[(8, -1)]], []), ([[(4, -1)]], []), ([[(7, -1)]], []), ([[(1, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1)]], []), ([[(3, -1)]], []), ([[(5, 1)]], []), ([[(10, 1)]], []), ([[(15, 1)]], []), ([[(9, 1)]], []), ([[(14, 1)]], []), ([[(11, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(11, -1)]], []), ([[(14, -1)]], []), ([[(9, -1)]], []), ([[(15, -1)]], []), ([[(10, -1)]], []), ([[(5, -1)]], []), ([[(3, 1)]], []), ([[(0, 1)]], [])]) (SCChunkTree.leaf [([[(16, 1)]], []), ([[(16, -1)]], [])]))))
def su_tree_q68_d68 : SCChunkTree := (SCChunkTree.node (SCChunkTree.leaf [([[(31, 1)]], []), ([[(15, 1)]], []), ([[(8, -1)]], []), ([[(30, 1)]], []), ([[(13, -1)]], []), ([[(29, -1)]], []), ([[(10, 1)]], []), ([[(14, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(12, -1)]], []), ([[(26, -1)]], []), ([[(28, -1)]], []), ([[(24, -1)]], []), ([[(9, -1)]], []), ([[(11, -1)]], []), ([[(25, -1)]], []), ([[(27, -1)]], [])]) (SCChunkTree.leaf [([[(33, -1)]], [])])))
def tree_q68_d68 : SpFarkasTree := (SpFarkasTree.branch 16 0 (SpFarkasTree.branch 15 0 (SpFarkasTree.branch 14 0 (SpFarkasTree.branch 10 (-1) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (3, -2), (4, 2), (7, -2), (8, 2), (10, -2), (11, 1), (12, 2), (13, -2), (14, -2), (16, -2), (17, -2), (18, -2), (19, -1), (22, -2), (23, 1), (25, -2), (26, -2), (27, -1), (28, 2), (30, -2), (31, 2), (32, 2)] [(10, 4), (14, 4), (15, 4), (16, 26)] []) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (3, -2), (4, 2), (6, -2), (7, -2), (8, 2), (10, -2), (11, -1), (12, 2), (13, 2), (14, -2), (16, -2), (17, -2), (18, -2), (19, 1), (22, -2), (23, -1), (25, -2), (27, 1), (28, 2), (30, -2), (31, 2), (32, 2)] [(14, 4), (15, 4), (16, 26)] [(10, 4)])) (SpFarkasTree.branch 10 (-1) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (4, 2), (8, 2), (10, -2), (11, 1), (13, -2), (14, -2), (15, -2), (16, -2), (17, -2), (18, -2), (19, -1), (20, 2), (22, -2), (23, 1), (25, 2), (26, -2), (27, -1), (28, 2), (30, -2), (32, 2)] [(10, 4), (15, 4), (16, 26)] [(14, 4)]) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (4, 2), (6, -2), (8, 2), (10, -2), (11, -1), (13, 2), (14, -2), (15, -2), (16, -2), (17, -2), (18, -2), (19, 1), (20, 2), (22, -2), (23, -1), (25, 2), (27, 1), (28, 2), (30, -2), (32, 2)] [(15, 4), (16, 26)] [(10, 4), (14, 4)]))) (SpFarkasTree.branch 14 0 (SpFarkasTree.branch 13 (-1) (SpFarkasTree.leaf 1 [(0, 1), (2, -1), (3, -1), (4, 1), (6, -1), (7, -1), (8, 1), (10, -1), (12, 1), (14, -1), (16, -1), (17, 1), (18, -1), (22, -1), (24, 1), (25, -1), (26, -1), (28, 1), (30, -1), (31, 1), (32, 1)] [(13, 2), (14, 2), (16, 15)] [(15, 1)]) (SpFarkasTree.branch 10 (-1) (SpFarkasTree.leaf 2 [(1, -2), (2, -2), (4, 2), (10, -2), (11, 1), (12, 2), (13, -2), (14, -2), (15, 2), (16, -2), (18, -2), (19, -1), (22, -2), (23, 1), (24, 2), (25, -2), (26, -2), (27, -1), (28, 2), (30, -2), (31, -2), (32, 2)] [(10, 4), (14, 4), (16, 24)] [(13, 4), (15, 2)]) (SpFarkasTree.leaf 2 [(1, -2), (2, -2), (4, 2), (6, -2), (10, -2), (11, -1), (12, 2), (13, 2), (14, -2), (15, 2), (16, -2), (18, -2), (19, 1), (22, -2), (23, -1), (24, 2), (25, -2), (27, 1), (28, 2), (30, -2), (31, -2), (32, 2)] [(14, 4), (16, 24)] [(10, 4), (13, 4), (15, 2)]))) (SpFarkasTree.branch 10 (-1) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (3, 2), (4, 2), (7, 2), (10, -2), (11, 1), (13, -2), (14, -2), (16, -2), (17, 2), (18, -2), (19, -1), (20, 2), (22, -2), (23, 1), (24, 2), (25, 2), (26, -2), (27, -1), (28, 2), (30, -2), (31, -2), (32, 2)] [(10, 4), (16, 26)] [(14, 4), (15, 4)]) (SpFarkasTree.leaf 2 [(0, 2), (2, -2), (3, 2), (4, 2), (6, -2), (7, 2), (10, -2), (11, -1), (13, 2), (14, -2), (16, -2), (17, 2), (18, -2), (19, 1), (20, 2), (22, -2), (23, -1), (24, 2), (25, 2), (27, 1), (28, 2), (30, -2), (31, -2), (32, 2)] [(16, 26)] [(10, 4), (14, 4), (15, 4)])))) (SpFarkasTree.branch 15 0 (SpFarkasTree.branch 14 0 (SpFarkasTree.branch 10 (-1) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, -2), (4, -2), (6, 2), (7, -2), (10, 2), (11, 1), (13, -2), (14, 2), (16, -2), (17, -2), (18, 2), (19, -1), (20, -2), (22, 2), (23, 1), (24, -2), (25, -2), (27, -1), (28, -2), (30, 2), (31, 2), (32, -2)] [(10, 4), (14, 4), (15, 4)] [(16, 26)]) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, -2), (4, -2), (7, -2), (10, 2), (11, -1), (13, 2), (14, 2), (16, -2), (17, -2), (18, 2), (19, 1), (20, -2), (22, 2), (23, -1), (24, -2), (25, -2), (26, 2), (27, 1), (28, -2), (30, 2), (31, 2), (32, -2)] [(14, 4), (15, 4)] [(10, 4), (16, 26)])) (SpFarkasTree.branch 10 (-1) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (4, -2), (6, 2), (10, 2), (11, 1), (12, -2), (13, -2), (14, 2), (15, -2), (16, -2), (17, -2), (18, 2), (19, -1), (22, 2), (23, 1), (24, -2), (25, 2), (27, -1), (28, -2), (30, 2), (32, -2)] [(10, 4), (15, 4)] [(14, 4), (16, 26)]) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (4, -2), (10, 2), (11, -1), (12, -2), (13, 2), (14, 2), (15, -2), (16, -2), (17, -2), (18, 2), (19, 1), (22, 2), (23, -1), (24, -2), (25, 2), (26, 2), (27, 1), (28, -2), (30, 2), (32, -2)] [(15, 4)] [(10, 4), (14, 4), (16, 26)]))) (SpFarkasTree.branch 14 0 (SpFarkasTree.branch 13 (-1) (SpFarkasTree.leaf 1 [(0, -1), (2, 1), (3, -1), (4, -1), (6, 1), (7, -1), (8, -1), (10, 1), (14, 1), (16, -1), (17, 1), (18, 1), (20, -1), (22, 1), (24, -1), (25, -1), (26, 1), (28, -1), (30, 1), (31, 1), (32, -1)] [(13, 2), (14, 2)] [(15, 1), (16, 15)]) (SpFarkasTree.branch 10 (-1) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (4, -2), (6, 2), (8, -2), (10, 2), (11, 1), (13, -2), (14, 2), (15, 2), (16, -2), (18, 2), (19, -1), (20, -2), (22, 2), (23, 1), (25, -2), (27, -1), (28, -2), (30, 2), (32, -2)] [(10, 4), (14, 4)] [(13, 2), (15, 2), (16, 26)]) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (4, -2), (8, -2), (10, 2), (11, -1), (13, 2), (14, 2), (15, 2), (16, -2), (18, 2), (19, 1), (20, -2), (22, 2), (23, -1), (25, -2), (26, 2), (27, 1), (28, -2), (30, 2), (32, -2)] [(14, 4)] [(10, 4), (13, 2), (15, 2), (16, 26)]))) (SpFarkasTree.branch 10 (-1) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, 2), (4, -2), (6, 2), (7, 2), (8, -2), (10, 2), (11, 1), (12, -2), (13, -2), (14, 2), (16, -2), (17, 2), (18, 2), (19, -1), (22, 2), (23, 1), (25, 2), (27, -1), (28, -2), (30, 2), (31, -2), (32, -2)] [(10, 4)] [(14, 4), (15, 4), (16, 26)]) (SpFarkasTree.leaf 2 [(0, -2), (2, 2), (3, 2), (4, -2), (7, 2), (8, -2), (10, 2), (11, -1), (12, -2), (13, 2), (14, 2), (16, -2), (17, 2), (18, 2), (19, 1), (22, 2), (23, -1), (25, 2), (26, 2), (27, 1), (28, -2), (30, 2), (31, -2), (32, -2)] [] [(10, 4), (14, 4), (15, 4), (16, 26)])))))
theorem target_q68_d68_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q68_d68.length →
      l1Norm (vecSub (toDenseK 33 xi_q68_d68) (matVecLeftK 33 coeffs (G_q68_d68.map (toDenseK 33)))) ≥ 10) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q68_d68.length ∧
      l1Norm (vecSub (toDenseK 33 xi_q68_d68) (matVecLeftK 33 coeffs (G_q68_d68.map (toDenseK 33)))) = 10) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q68_d68.length ∧
      vecSub (scaleVec 2 (toDenseK 33 xi_q68_d68)) (matVecLeftK 33 coeffs (G_q68_d68.map (toDenseK 33))) = zeroVec 33) ∧
    (∀ (z : List Int), z.length = H_q68_d68.length →
      ∃ (coeffs : List Int), coeffs.length = G_q68_d68.length ∧
        matVecLeftK 33 z (H_q68_d68.map (toDenseK 33)) =
        matVecLeftK 33 coeffs (G_q68_d68.map (toDenseK 33))) := by
  have hwH : HT_q68_d68.wellSized = true := by decide
  have hwG : GT_q68_d68.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q68_d68 sc_tree_q68_d68 GT_q68_d68 = true := by decide
    have hsc := checkSCTree_sound HT_q68_d68 hwH sc_tree_q68_d68 GT_q68_d68 hsc_ok
    have hft : checkSpTree 33 H_q68_d68 xi_q68_d68 9 tree_q68_d68 = true := by decide
    exact sp_gens_farkas_lower_bound 33 H_q68_d68 _ G_q68_d68 xi_q68_d68 9 tree_q68_d68 hsc hft
  · have hw := sp_witness_upper_bound_splitT 33 GT_q68_d68 hwG [[(12, -1), (14, 1), (15, 1), (24, -1), (25, -1), (26, -1), (27, -1), (29, -1)]] [] rem_q68_d68 xi_q68_d68 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q68_d68 = 10 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 33 GT_q68_d68 hwG [[(8, 1), (9, 1), (10, 1), (11, 1), (12, -1), (13, 1), (14, 1), (15, 1), (24, -1), (25, -1)], [(26, -1), (27, -1), (28, 1), (29, -1), (30, -1), (31, -1), (33, -1)]] [[(1, -1), (3, 2), (5, -1), (9, -1), (11, 2), (12, 1), (13, 1), (14, 1), (17, -1), (18, -1), (20, -1), (21, -1), (25, -2), (29, -2)]] xi_q68_d68 (by decide)
  · have hsu_ok : checkSCTree GT_q68_d68 su_tree_q68_d68 HT_q68_d68 = true := by decide
    have hsu := checkSCTree_sound GT_q68_d68 hwG su_tree_q68_d68 HT_q68_d68 hsu_ok
    exact checkSparseGens_basis_sound 33 G_q68_d68 _ H_q68_d68 hsu

/-! Target q=68, d=136 (K=67, opt_ell=10) -/
def xi_q68_d136 : List (Nat × Int) := [(1, 1), (3, -1), (7, 1), (9, 1), (11, -1), (13, -1), (17, 1), (19, -1), (23, 1), (25, 1), (27, 1), (35, -1), (37, -1), (43, -1), (45, -1), (51, -1), (59, -1), (61, -1)]
def rem_q68_d136 : List (Nat × Int) := [(5, -1), (9, 1), (13, -1), (17, 1), (25, 1), (37, -1), (45, -1), (55, 1), (63, 1), (65, 1)]
def HT_q68_d136 : SpVecTree := (SpVecTree.node 24 35 (SpVecTree.node 8 24 (SpVecTree.leaf [[(0, -1), (1, 1), (66, 1)], [(1, -1), (3, 1), (65, 1)], [(3, -1), (7, 1), (63, 1)], [(7, -1), (15, 1), (59, 1)], [(2, -1), (5, 1), (64, 1)], [(5, -1), (11, 1), (61, 1)], [(4, -1), (9, 1), (62, 1)], [(9, -1), (19, 1), (57, 1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(19, 1), (39, -1), (47, -1)], [(23, 1), (43, -1), (47, -1)], [(11, 1), (23, -1), (55, -1)], [(27, 1), (39, -1), (55, -1)], [(21, 1), (43, -1), (45, -1)], [(10, 1), (21, -1), (56, -1)], [(22, 1), (44, -1), (45, -1)], [(13, 1), (27, -1), (53, -1)]]) (SpVecTree.leaf [[(6, -1), (13, 1), (60, 1)], [(26, 1), (40, -1), (53, -1)], [(28, 1), (38, -1), (57, -1)], [(30, 1), (36, -1), (61, -1)], [(29, 1), (37, -1), (59, -1)], [(18, 1), (37, -1), (48, -1)], [(14, 1), (29, -1), (52, -1)], [(15, -1), (31, 1), (51, 1)]]))) (SpVecTree.node 8 11 (SpVecTree.leaf [[(31, -1), (35, 1), (63, 1)], [(25, 1), (41, -1), (51, -1)], [(20, 1), (41, -1), (46, -1)], [(12, 1), (25, -1), (54, -1)], [(32, -1), (34, 1), (65, 1)], [(17, 1), (35, -1), (49, -1)], [(8, -1), (17, 1), (58, 1)], [(24, 1), (42, -1), (49, -1)]]) (SpVecTree.node 2 3 (SpVecTree.leaf [[(16, 1), (33, -1), (50, -1)], [(2, 1), (4, -1), (10, 1), (12, -1), (18, 1), (20, -1), (26, 1), (28, -1), (34, 1), (36, -1), (42, 1), (44, -1), (52, -1), (58, 1), (60, -1), (66, 1)]]) (SpVecTree.leaf [[(1, 1), (5, -1), (9, 1), (13, -1), (17, 1), (21, -1), (25, 1), (29, -1), (37, -1), (41, 1), (45, -1), (49, 1), (53, -1), (57, 1), (61, -1), (65, 1)]]))))
def H_q68_d136 : List (List (Nat × Int)) := HT_q68_d136.toList
def GT_q68_d136 : SpVecTree := (SpVecTree.node 48 72 (SpVecTree.node 24 48 (SpVecTree.node 8 24 (SpVecTree.leaf [[(16, 1), (33, -1), (50, -1)], [(16, -1), (33, 1), (50, 1)], [(3, 1), (7, -1), (63, -1)], [(11, 1), (23, -1), (55, -1)], [(19, 1), (39, -1), (47, -1)], [(27, 1), (39, -1), (55, -1)], [(31, -1), (35, 1), (63, 1)], [(23, -1), (43, 1), (47, 1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(15, -1), (31, 1), (51, 1)], [(7, -1), (15, 1), (59, 1)], [(7, 1), (15, -1), (59, -1)], [(15, 1), (31, -1), (51, -1)], [(23, 1), (43, -1), (47, -1)], [(31, 1), (35, -1), (63, -1)], [(27, -1), (39, 1), (55, 1)], [(19, -1), (39, 1), (47, 1)]]) (SpVecTree.leaf [[(11, -1), (23, 1), (55, 1)], [(3, -1), (7, 1), (63, 1)], [(1, 1), (3, -1), (65, -1)], [(5, 1), (11, -1), (61, -1)], [(9, 1), (19, -1), (57, -1)], [(13, 1), (27, -1), (53, -1)], [(17, 1), (35, -1), (49, -1)], [(21, 1), (43, -1), (45, -1)]]))) (SpVecTree.node 8 24 (SpVecTree.leaf [[(25, 1), (41, -1), (51, -1)], [(29, 1), (37, -1), (59, -1)], [(29, -1), (37, 1), (59, 1)], [(25, -1), (41, 1), (51, 1)], [(21, -1), (43, 1), (45, 1)], [(17, -1), (35, 1), (49, 1)], [(13, -1), (27, 1), (53, 1)], [(9, -1), (19, 1), (57, 1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(5, -1), (11, 1), (61, 1)], [(1, -1), (3, 1), (65, 1)], [(1, 1), (5, -1), (9, 1), (13, -1), (17, 1), (21, -1), (25, 1), (29, -1), (37, -1), (41, 1), (45, -1), (49, 1), (53, -1), (57, 1), (61, -1), (65, 1)], [(1, -1), (5, 1), (9, -1), (13, 1), (17, -1), (21, 1), (25, -1), (29, 1), (37, 1), (41, -1), (45, 1), (49, -1), (53, 1), (57, -1), (61, 1), (65, -1)], [(0, 1), (1, -1), (66, -1)], [(2, 1), (5, -1), (64, -1)], [(4, 1), (9, -1), (62, -1)], [(6, 1), (13, -1), (60, -1)]]) (SpVecTree.leaf [[(8, 1), (17, -1), (58, -1)], [(10, 1), (21, -1), (56, -1)], [(12, 1), (25, -1), (54, -1)], [(14, 1), (29, -1), (52, -1)], [(18, 1), (37, -1), (48, -1)], [(20, 1), (41, -1), (46, -1)], [(22, 1), (44, -1), (45, -1)], [(24, 1), (42, -1), (49, -1)]])))) (SpVecTree.node 20 24 (SpVecTree.node 8 20 (SpVecTree.leaf [[(26, 1), (40, -1), (53, -1)], [(28, 1), (38, -1), (57, -1)], [(30, 1), (36, -1), (61, -1)], [(32, 1), (34, -1), (65, -1)], [(32, -1), (34, 1), (65, 1)], [(30, -1), (36, 1), (61, 1)], [(28, -1), (38, 1), (57, 1)], [(26, -1), (40, 1), (53, 1)]]) (SpVecTree.node 8 12 (SpVecTree.leaf [[(24, -1), (42, 1), (49, 1)], [(22, -1), (44, 1), (45, 1)], [(20, -1), (41, 1), (46, 1)], [(18, -1), (37, 1), (48, 1)], [(14, -1), (29, 1), (52, 1)], [(12, -1), (25, 1), (54, 1)], [(10, -1), (21, 1), (56, 1)], [(8, -1), (17, 1), (58, 1)]]) (SpVecTree.leaf [[(6, -1), (13, 1), (60, 1)], [(4, -1), (9, 1), (62, 1)], [(2, -1), (5, 1), (64, 1)], [(0, -1), (1, 1), (66, 1)]]))) (SpVecTree.node 1 4 (SpVecTree.leaf [[(0, 1), (6, -1), (8, 1), (14, -1), (22, -1), (24, 1), (30, -1), (32, 1), (38, -1), (40, 1), (46, -1), (48, 1), (54, -1), (56, 1), (62, -1), (64, 1)]]) (SpVecTree.node 2 3 (SpVecTree.leaf [[(2, 1), (4, -1), (10, 1), (12, -1), (18, 1), (20, -1), (26, 1), (28, -1), (34, 1), (36, -1), (42, 1), (44, -1), (52, -1), (58, 1), (60, -1), (66, 1)], [(2, -1), (4, 1), (10, -1), (12, 1), (18, -1), (20, 1), (26, -1), (28, 1), (34, -1), (36, 1), (42, -1), (44, 1), (52, 1), (58, -1), (60, 1), (66, -1)]]) (SpVecTree.leaf [[(0, -1), (6, 1), (8, -1), (14, 1), (22, 1), (24, -1), (30, 1), (32, -1), (38, 1), (40, -1), (46, 1), (48, -1), (54, 1), (56, -1), (62, 1), (64, -1)]])))))
def G_q68_d136 : List (List (Nat × Int)) := GT_q68_d136.toList
def sc_tree_q68_d136 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(32, 1)]], []), ([[(32, -1)]], []), ([[(2, -1)]], []), ([[(10, 1)]], []), ([[(8, 1)]], []), ([[(11, 1)]], []), ([[(24, 1)]], []), ([[(9, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(23, 1)]], []), ([[(3, 1)]], []), ([[(3, -1)]], []), ([[(23, -1)]], []), ([[(9, 1)]], []), ([[(24, -1)]], []), ([[(11, -1)]], []), ([[(8, -1)]], [])]) (SCChunkTree.leaf [([[(10, -1)]], []), ([[(2, 1)]], []), ([[(1, -1)]], []), ([[(5, -1)]], []), ([[(7, -1)]], []), ([[(15, 1)]], []), ([[(29, 1)]], []), ([[(12, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(25, 1)]], []), ([[(20, 1)]], []), ([[(20, -1)]], []), ([[(25, -1)]], []), ([[(12, -1)]], []), ([[(29, -1)]], []), ([[(15, -1)]], []), ([[(7, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(5, 1)]], []), ([[(1, 1)]], []), ([[(34, 1)]], []), ([[(34, -1)]], []), ([[(0, -1)]], []), ([[(4, -1)]], []), ([[(6, -1)]], []), ([[(16, -1)]], [])]) (SCChunkTree.leaf [([[(30, -1)]], []), ([[(13, 1)]], []), ([[(27, 1)]], []), ([[(22, 1)]], []), ([[(21, 1)]], []), ([[(26, 1)]], []), ([[(14, 1)]], []), ([[(31, 1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(17, 1)]], []), ([[(18, 1)]], []), ([[(19, 1)]], []), ([[(28, -1)]], []), ([[(28, 1)]], []), ([[(19, -1)]], []), ([[(18, -1)]], []), ([[(17, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(31, -1)]], []), ([[(14, -1)]], []), ([[(26, -1)]], []), ([[(21, -1)]], []), ([[(22, -1)]], []), ([[(27, -1)]], []), ([[(13, -1)]], []), ([[(30, 1)]], [])]) (SCChunkTree.leaf [([[(16, 1)]], []), ([[(6, 1)]], []), ([[(4, 1)]], []), ([[(0, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1), (4, 1), (6, -1), (13, -1), (14, -1), (16, 1), (17, -1), (18, 1), (19, -1), (21, -1)], [(22, -1), (26, 1), (27, 1), (28, -1), (30, -1), (31, 1), (33, 1), (34, 1)]], [[(0, 1), (1, -1), (2, -1), (4, 1), (5, 1), (6, -1), (9, -1), (10, -1), (13, 1), (18, -1), (21, 1), (22, -1), (26, -1), (28, 1), (30, -1), (36, 1), (37, 1), (38, -1), (40, 1), (44, 1), (45, 1), (48, 1), (53, 1), (56, 1), (57, -1), (60, 1), (61, 1), (62, -1), (64, 1), (66, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(33, 1)]], []), ([[(33, -1)]], [])]) (SCChunkTree.leaf [([[(0, 1), (4, -1), (6, 1), (13, 1), (14, 1), (16, -1), (17, 1), (18, -1), (19, 1), (21, 1)], [(22, 1), (26, -1), (27, -1), (28, 1), (30, 1), (31, -1), (33, -1), (34, -1)]], [[(0, -1), (1, 1), (2, 1), (4, -1), (5, -1), (6, 1), (9, 1), (10, 1), (13, -1), (18, 1), (21, -1), (22, 1), (26, 1), (28, -1), (30, 1), (36, -1), (37, -1), (38, 1), (40, -1), (44, -1), (45, -1), (48, -1), (53, -1), (56, -1), (57, 1), (60, -1), (61, -1), (62, 1), (64, -1), (66, 1)]])])))))
def su_tree_q68_d136 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(67, 1)]], []), ([[(33, 1)]], []), ([[(17, 1)]], []), ([[(10, -1)]], []), ([[(66, 1)]], []), ([[(32, 1)]], []), ([[(65, 1)]], []), ([[(31, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(15, -1)]], []), ([[(12, 1)]], []), ([[(16, -1)]], []), ([[(14, -1)]], []), ([[(28, -1)]], []), ([[(62, -1)]], []), ([[(57, -1)]], []), ([[(30, -1)]], [])]) (SCChunkTree.leaf [([[(64, 1)]], []), ([[(55, -1)]], []), ([[(54, -1)]], []), ([[(53, -1)]], []), ([[(26, -1)]], []), ([[(59, -1)]], []), ([[(60, -1)]], []), ([[(11, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.leaf [([[(13, -1)]], []), ([[(27, -1)]], []), ([[(58, -1)]], []), ([[(61, -1)]], []), ([[(52, 1)]], []), ([[(29, -1)]], []), ([[(63, 1)]], []), ([[(56, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1)]], []), ([[(70, -1)]], [])]) (SCChunkTree.leaf [([[(52, 1), (53, -1), (54, 1), (55, -1), (56, 1), (57, -1), (58, 1), (59, -1), (60, -1), (61, 1)], [(62, -1), (63, 1), (64, -1), (65, 1), (66, -1), (67, 1), (70, 1), (71, -1)]], [[(12, -1), (14, 1), (18, 1), (20, -1), (22, 1), (24, -1), (25, 1), (26, 1), (28, -1), (29, -1), (30, 1), (32, -1), (34, 1), (36, -1), (37, -1), (38, 1), (40, -1), (41, 1), (42, 1), (44, -1), (45, -1), (46, 1), (48, -1), (49, 1), (52, -1), (53, -1), (54, 1), (57, 1), (61, -1), (65, 1)]])]))))
def tree_q68_d136 : SpFarkasTree := (SpFarkasTree.branch 34 0 (SpFarkasTree.branch 29 0 (SpFarkasTree.branch 25 0 (SpFarkasTree.branch 15 (-1) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (5, -2), (7, -2), (8, 2), (9, 2), (14, -2), (15, -2), (17, 2), (21, -2), (22, -2), (23, 1), (25, 2), (27, -2), (29, -2), (30, -2), (32, 2), (35, -2), (37, -2), (38, -2), (39, -1), (40, 2), (45, -2), (47, 1), (48, 2), (51, -2), (53, -2), (54, -2), (55, -1), (56, 2), (57, 2), (61, -2), (62, -2), (63, 2), (64, 2), (65, 2)] [(15, 4), (25, 4), (29, 4), (34, 26)] []) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (5, -2), (6, -2), (7, -2), (8, 2), (9, 2), (13, -2), (14, -2), (15, -2), (17, 2), (21, -2), (22, -2), (23, -1), (25, 2), (27, 2), (29, -2), (30, -2), (32, 2), (35, -2), (37, -2), (38, -2), (39, 1), (45, -2), (47, -1), (48, 2), (51, -2), (54, -2), (55, 1), (56, 2), (57, 2), (61, -2), (62, -2), (63, 2), (64, 2), (65, 2)] [(25, 4), (29, 4), (34, 26)] [(15, 4)])) (SpFarkasTree.branch 24 (-1) (SpFarkasTree.branch 15 (-1) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (3, 2), (5, -2), (8, 2), (9, 2), (14, -2), (17, 2), (21, -2), (22, -2), (23, 1), (27, -2), (29, -2), (30, -2), (31, -2), (37, -2), (38, -2), (39, -1), (40, 2), (41, 2), (45, -2), (46, -2), (47, 1), (48, 2), (51, 2), (53, -2), (55, -1), (56, 2), (57, 2), (61, -2), (62, -2), (63, 2), (64, 2)] [(15, 4), (24, 4), (29, 2), (34, 24)] [(25, 4)]) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (3, 2), (5, -2), (6, -2), (8, 2), (9, 2), (13, -2), (14, -2), (17, 2), (21, -2), (22, -2), (23, -1), (27, 2), (29, -2), (30, -2), (31, -2), (37, -2), (38, -2), (39, 1), (41, 2), (45, -2), (46, -2), (47, -1), (48, 2), (51, 2), (55, 1), (56, 2), (57, 2), (61, -2), (62, -2), (63, 2), (64, 2)] [(24, 4), (29, 2), (34, 24)] [(15, 4), (25, 4)])) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (5, -1), (6, -1), (7, 1), (8, 1), (9, 1), (13, -1), (14, -1), (15, 1), (17, 1), (21, -1), (22, -1), (29, -1), (30, -1), (32, 1), (35, -1), (37, -1), (38, -1), (40, 1), (41, 1), (45, -1), (46, -1), (48, 1), (51, 1), (53, -1), (56, 1), (57, 1), (61, -1), (62, -1), (63, -1), (64, 1), (65, 1)] [(29, 2), (34, 14)] [(24, 2), (25, 2)]))) (SpFarkasTree.branch 25 0 (SpFarkasTree.branch 24 (-1) (SpFarkasTree.leaf 1 [(0, 1), (1, 1), (5, -1), (6, -1), (7, -1), (9, 1), (13, -1), (14, -1), (15, -1), (21, -1), (22, -1), (24, 1), (25, 1), (29, -1), (30, -1), (32, 1), (35, 1), (37, -1), (38, -1), (40, 1), (45, -1), (48, 1), (49, 1), (51, -1), (53, -1), (54, -1), (56, 1), (57, 1), (61, -1), (62, -1), (63, 1), (64, 1), (65, 1)] [(24, 2), (25, 2), (34, 14)] [(29, 2)]) (SpFarkasTree.branch 15 (-1) (SpFarkasTree.leaf 2 [(3, -2), (5, -2), (9, 2), (14, -2), (21, -2), (22, -2), (23, 1), (24, 2), (25, 2), (27, -2), (29, -2), (30, -2), (31, 2), (32, 2), (37, -2), (38, -2), (39, -1), (40, 2), (45, -2), (47, 1), (48, 2), (49, 2), (51, -2), (53, -2), (54, -2), (55, -1), (56, 2), (57, 2), (61, -2), (62, -2), (63, -2), (64, 2), (65, 2)] [(15, 4), (25, 4), (34, 24)] [(24, 4), (29, 2)]) (SpFarkasTree.leaf 2 [(3, -2), (5, -2), (6, -2), (9, 2), (13, -2), (14, -2), (21, -2), (22, -2), (23, -1), (24, 2), (25, 2), (27, 2), (29, -2), (30, -2), (31, 2), (32, 2), (37, -2), (38, -2), (39, 1), (45, -2), (47, -1), (48, 2), (49, 2), (51, -2), (54, -2), (55, 1), (56, 2), (57, 2), (61, -2), (62, -2), (63, -2), (64, 2), (65, 2)] [(25, 4), (34, 24)] [(15, 4), (24, 4), (29, 2)]))) (SpFarkasTree.branch 15 (-1) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (5, -2), (7, 2), (9, 2), (14, -2), (15, 2), (21, -2), (22, -2), (23, 1), (24, 2), (27, -2), (29, -2), (30, -2), (32, 2), (35, 2), (37, -2), (38, -2), (39, -1), (40, 2), (41, 2), (45, -2), (46, -2), (47, 1), (48, 2), (49, 2), (51, 2), (53, -2), (55, -1), (56, 2), (57, 2), (61, -2), (62, -2), (63, -2), (64, 2), (65, 2)] [(15, 4), (34, 26)] [(25, 4), (29, 4)]) (SpFarkasTree.leaf 2 [(0, 2), (1, 2), (5, -2), (6, -2), (7, 2), (9, 2), (13, -2), (14, -2), (15, 2), (21, -2), (22, -2), (23, -1), (24, 2), (27, 2), (29, -2), (30, -2), (32, 2), (35, 2), (37, -2), (38, -2), (39, 1), (41, 2), (45, -2), (46, -2), (47, -1), (48, 2), (49, 2), (51, 2), (55, 1), (56, 2), (57, 2), (61, -2), (62, -2), (63, -2), (64, 2), (65, 2)] [(34, 26)] [(15, 4), (25, 4), (29, 4)])))) (SpFarkasTree.branch 33 0 (SpFarkasTree.branch 29 0 (SpFarkasTree.branch 25 0 (SpFarkasTree.branch 15 (-1) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (6, 2), (7, -2), (9, -2), (13, 2), (14, 2), (15, -2), (21, 2), (22, 2), (23, 1), (24, -2), (27, -2), (29, 2), (30, 2), (32, -2), (35, -2), (37, 2), (38, 2), (39, -1), (41, -2), (45, 2), (46, 2), (47, 1), (48, -2), (49, -2), (51, -2), (55, -1), (56, -2), (57, -2), (61, 2), (62, 2), (63, 2), (64, -2), (65, -2)] [(15, 4), (25, 4), (29, 4)] [(34, 26)]) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (7, -2), (9, -2), (14, 2), (15, -2), (21, 2), (22, 2), (23, -1), (24, -2), (27, 2), (29, 2), (30, 2), (32, -2), (35, -2), (37, 2), (38, 2), (39, 1), (40, -2), (41, -2), (45, 2), (46, 2), (47, -1), (48, -2), (49, -2), (51, -2), (53, 2), (55, 1), (56, -2), (57, -2), (61, 2), (62, 2), (63, 2), (64, -2), (65, -2)] [(25, 4), (29, 4)] [(15, 4), (34, 26)])) (SpFarkasTree.branch 15 (-1) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (6, 2), (9, -2), (13, 2), (14, 2), (21, 2), (22, 2), (23, 1), (24, -2), (25, -2), (27, -2), (29, 2), (30, 2), (31, -2), (32, -2), (35, -2), (37, 2), (38, 2), (39, -1), (45, 2), (47, 1), (48, -2), (49, -2), (51, 2), (54, 2), (55, -1), (56, -2), (57, -2), (61, 2), (62, 2), (64, -2), (65, -2)] [(15, 4), (29, 4)] [(25, 4), (34, 26)]) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (9, -2), (14, 2), (21, 2), (22, 2), (23, -1), (24, -2), (25, -2), (27, 2), (29, 2), (30, 2), (31, -2), (32, -2), (35, -2), (37, 2), (38, 2), (39, 1), (40, -2), (45, 2), (47, -1), (48, -2), (49, -2), (51, 2), (53, 2), (54, 2), (55, 1), (56, -2), (57, -2), (61, 2), (62, 2), (64, -2), (65, -2)] [(29, 4)] [(15, 4), (25, 4), (34, 26)]))) (SpFarkasTree.branch 25 0 (SpFarkasTree.branch 15 (-1) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (6, 2), (8, -2), (9, -2), (13, 2), (14, 2), (17, -2), (21, 2), (22, 2), (23, 1), (27, -2), (29, 2), (30, 2), (31, 2), (32, -2), (35, 2), (37, 2), (38, 2), (39, -1), (41, -2), (45, 2), (46, 2), (47, 1), (48, -2), (51, -2), (55, -1), (56, -2), (57, -2), (61, 2), (62, 2), (64, -2), (65, -2)] [(15, 4), (25, 4)] [(29, 4), (34, 26)]) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (8, -2), (9, -2), (14, 2), (17, -2), (21, 2), (22, 2), (23, -1), (27, 2), (29, 2), (30, 2), (31, 2), (32, -2), (35, 2), (37, 2), (38, 2), (39, 1), (40, -2), (41, -2), (45, 2), (46, 2), (47, -1), (48, -2), (51, -2), (53, 2), (55, 1), (56, -2), (57, -2), (61, 2), (62, 2), (64, -2), (65, -2)] [(25, 4)] [(15, 4), (29, 4), (34, 26)])) (SpFarkasTree.branch 15 (-1) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (6, 2), (7, 2), (8, -2), (9, -2), (13, 2), (14, 2), (15, 2), (17, -2), (21, 2), (22, 2), (23, 1), (25, -2), (27, -2), (29, 2), (30, 2), (32, -2), (35, 2), (37, 2), (38, 2), (39, -1), (45, 2), (47, 1), (48, -2), (51, 2), (54, 2), (55, -1), (56, -2), (57, -2), (61, 2), (62, 2), (63, -2), (64, -2), (65, -2)] [(15, 4)] [(25, 4), (29, 4), (34, 26)]) (SpFarkasTree.leaf 2 [(0, -2), (1, -2), (5, 2), (7, 2), (8, -2), (9, -2), (14, 2), (15, 2), (17, -2), (21, 2), (22, 2), (23, -1), (25, -2), (27, 2), (29, 2), (30, 2), (32, -2), (35, 2), (37, 2), (38, 2), (39, 1), (40, -2), (45, 2), (47, -1), (48, -2), (51, 2), (53, 2), (54, 2), (55, 1), (56, -2), (57, -2), (61, 2), (62, 2), (63, -2), (64, -2), (65, -2)] [] [(15, 4), (25, 4), (29, 4), (34, 26)])))) (SpFarkasTree.leaf 1 [(0, -1), (2, -1), (4, 1), (6, 1), (8, -1), (10, -1), (12, 1), (14, 1), (18, -1), (20, 1), (22, 1), (24, -1), (26, -1), (28, 1), (30, 1), (32, -1), (34, -1), (36, 1), (38, 1), (40, -1), (42, -1), (44, 1), (46, 1), (48, -1), (52, 1), (54, 1), (56, -1), (58, -1), (60, 1), (62, 1), (64, -1), (66, -1)] [] [(33, 16)])))
theorem target_q68_d136_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q68_d136.length →
      l1Norm (vecSub (toDenseK 67 xi_q68_d136) (matVecLeftK 67 coeffs (G_q68_d136.map (toDenseK 67)))) ≥ 10) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q68_d136.length ∧
      l1Norm (vecSub (toDenseK 67 xi_q68_d136) (matVecLeftK 67 coeffs (G_q68_d136.map (toDenseK 67)))) = 10) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q68_d136.length ∧
      vecSub (scaleVec 2 (toDenseK 67 xi_q68_d136)) (matVecLeftK 67 coeffs (G_q68_d136.map (toDenseK 67))) = zeroVec 67) ∧
    (∀ (z : List Int), z.length = H_q68_d136.length →
      ∃ (coeffs : List Int), coeffs.length = G_q68_d136.length ∧
        matVecLeftK 67 z (H_q68_d136.map (toDenseK 67)) =
        matVecLeftK 67 coeffs (G_q68_d136.map (toDenseK 67))) := by
  have hwH : HT_q68_d136.wellSized = true := by decide
  have hwG : GT_q68_d136.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q68_d136 sc_tree_q68_d136 GT_q68_d136 = true := by decide
    have hsc := checkSCTree_sound HT_q68_d136 hwH sc_tree_q68_d136 GT_q68_d136 hsc_ok
    have hft : checkSpTree 67 H_q68_d136 xi_q68_d136 9 tree_q68_d136 = true := by decide
    exact sp_gens_farkas_lower_bound 67 H_q68_d136 _ G_q68_d136 xi_q68_d136 9 tree_q68_d136 hsc hft
  · have hw := sp_witness_upper_bound_splitT 67 GT_q68_d136 hwG [[(16, 1), (17, 1), (26, -1), (27, -1), (28, -1), (29, -1), (30, 1), (31, -1), (52, 1), (53, -1)], [(54, 1), (55, -1), (56, 1), (57, -1), (58, 1), (59, -1), (60, -1), (61, 1), (62, -1), (63, 1)], [(64, -1), (65, 1), (66, -1), (67, 1), (70, 1), (71, -1)]] [[(3, -1), (7, 1), (9, 1), (11, -1), (13, -1), (17, 1), (19, -1), (21, 1), (23, 1), (25, 1), (27, 1), (29, 1), (30, 1), (32, -1), (34, 1), (35, -1), (36, -1), (37, -1), (41, -1), (43, -1), (45, -1), (49, -1), (51, -1), (53, 1), (55, 1), (57, -1), (59, -1), (61, -1), (63, 1), (65, 1)], [(3, -1), (7, 1), (8, -1), (9, 1), (10, 1), (11, -1), (12, -1), (13, -1), (14, 1), (17, 2), (18, 1), (19, -1), (20, -1), (22, 1), (23, 1), (24, -1), (25, 2), (26, 1), (27, 1), (28, -1), (30, 1), (32, -1), (34, 1), (35, -1), (36, -1), (37, -2), (38, 1), (40, -1), (42, 1), (43, -1), (44, -1), (45, -2), (46, 1), (48, -1), (51, -1), (52, -1), (54, 1), (55, 1), (56, -1), (58, 1), (59, -1), (61, -1), (63, 1), (65, 1)]] rem_q68_d136 xi_q68_d136 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q68_d136 = 10 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 67 GT_q68_d136 hwG [[(10, 1), (11, 1), (12, 1), (13, 1), (14, -1), (15, 1), (16, 1), (17, 1), (26, -1), (27, -1)], [(28, -1), (29, -1), (30, 1), (31, -1), (32, -1), (33, -1), (52, 1), (53, -1), (54, 1), (55, -1)], [(56, 1), (57, -1), (58, 1), (59, -1), (60, -1), (61, 1), (62, -1), (63, 1), (64, -1), (65, 1)], [(66, -1), (67, 1), (70, 1), (71, -1)]] [[(3, -1), (7, 2), (11, -1), (19, -1), (23, 2), (25, 1), (27, 1), (29, 1), (35, -1), (37, -1), (41, -1), (43, -1), (51, -2), (59, -2)], [(1, 1), (3, -2), (5, 1), (7, 2), (9, 1), (11, -2), (13, -1), (17, 1), (19, -2), (21, 1), (23, 2), (25, 1), (26, 1), (27, 2), (28, -1), (29, 1), (30, 1), (32, -1), (34, 1), (35, -2), (36, -1), (37, -1), (38, 1), (40, -1), (41, -1), (43, -2), (45, -1), (49, -1), (51, -2), (59, -2), (61, -2)], [(1, 1), (3, -2), (4, -1), (5, 1), (6, 1), (7, 2), (8, -1), (9, 2), (10, 1), (11, -2), (12, -1), (13, -2), (14, 1), (17, 2), (18, 1), (19, -2), (20, -1), (22, 1), (23, 2), (24, -1), (25, 2), (26, 1), (27, 2), (28, -1), (30, 1), (32, -1), (34, 1), (35, -2), (36, -1), (37, -2), (38, 1), (40, -1), (42, 1), (43, -2), (44, -1), (45, -2), (46, 1), (48, -1), (51, -2), (52, -1), (54, 1), (56, -1), (58, 1), (59, -2), (60, -1), (61, -2), (62, 1)]] xi_q68_d136 (by decide)
  · have hsu_ok : checkSCTree GT_q68_d136 su_tree_q68_d136 HT_q68_d136 = true := by decide
    have hsu := checkSCTree_sound GT_q68_d136 hwG su_tree_q68_d136 HT_q68_d136 hsu_ok
    exact checkSparseGens_basis_sound 67 G_q68_d136 _ H_q68_d136 hsu

/-! Target q=68, d=204 (K=101, opt_ell=8) -/
def xi_q68_d204 : List (Nat × Int) := [(2, 1), (5, -1), (11, 1), (14, 1), (17, -1), (20, -1), (26, 1), (29, -1), (35, 1), (38, 1), (41, 1), (53, -1), (56, -1), (65, -1), (68, -1), (77, -1), (89, -1), (92, -1)]
def rem_q68_d204 : List (Nat × Int) := [(4, 1), (10, -1), (22, -1), (28, 1), (30, -1), (60, 1), (64, 1), (94, -1)]
def HT_q68_d204 : SpVecTree := (SpVecTree.node 43 69 (SpVecTree.node 23 43 (SpVecTree.node 13 23 (SpVecTree.node 6 13 (SpVecTree.node 4 6 (SpVecTree.leaf [[(0, -1), (1, 1), (100, 1)], [(1, -1), (3, 1), (99, 1)], [(3, -1), (7, 1), (97, 1)], [(7, -1), (15, 1), (93, 1)]]) (SpVecTree.leaf [[(2, -1), (5, 1), (98, 1)], [(5, -1), (11, 1), (95, 1)]])) (SpVecTree.node 1 7 (SpVecTree.leaf [[(11, -1), (23, 1), (89, 1)]]) (SpVecTree.leaf [[(15, -1), (31, 1), (85, 1)], [(4, -1), (9, 1), (96, 1)], [(9, -1), (19, 1), (91, 1)], [(6, -1), (13, 1), (94, 1)], [(13, -1), (27, 1), (87, 1)], [(8, -1), (17, 1), (92, 1)]]))) (SpVecTree.node 4 10 (SpVecTree.node 1 4 (SpVecTree.leaf [[(17, -1), (35, 1), (83, 1)]]) (SpVecTree.leaf [[(31, -1), (35, 1), (95, 1), (99, -1)], [(27, -1), (39, 1), (83, 1), (95, -1)], [(19, -1), (39, 1), (81, 1)]])) (SpVecTree.node 2 6 (SpVecTree.leaf [[(47, -1), (53, 1), (95, 1)], [(23, -1), (47, 1), (77, 1)]]) (SpVecTree.node 1 4 (SpVecTree.leaf [[(15, 1), (51, -1), (53, -1), (83, 1), (95, -1)]]) (SpVecTree.leaf [[(17, -1), (49, 1), (53, 1), (85, -1)], [(19, -1), (41, 1), (53, 1), (83, -1), (87, -1), (95, 1)], [(19, -1), (47, 1), (59, 1), (87, -1)]]))))) (SpVecTree.node 8 20 (SpVecTree.node 5 8 (SpVecTree.node 1 5 (SpVecTree.leaf [[(7, -1), (19, 1), (75, -1), (77, 1), (87, 1)]]) (SpVecTree.leaf [[(25, -1), (41, 1), (77, 1), (93, -1)], [(31, -1), (63, 1), (69, 1)], [(37, 1), (63, -1), (75, -1)], [(3, 1), (11, -1), (63, -1), (71, 1)]])) (SpVecTree.node 2 3 (SpVecTree.leaf [[(1, -1), (5, 1), (65, 1), (69, -1)], [(3, -1), (11, 1), (19, 1), (29, -1), (47, -1), (63, 1), (87, 1)]]) (SpVecTree.leaf [[(20, -1), (41, 1), (80, 1)]]))) (SpVecTree.node 8 12 (SpVecTree.node 6 8 (SpVecTree.leaf [[(12, -1), (41, 1), (77, 1), (88, 1), (93, -1)], [(48, -1), (52, 1), (97, 1)], [(27, -1), (55, 1), (73, 1)], [(45, 1), (55, -1), (91, -1)], [(3, -1), (43, 1), (63, 1), (89, 1), (91, -1)], [(3, -1), (57, 1), (63, 1), (87, 1), (89, 1), (91, -1)]]) (SpVecTree.leaf [[(11, 1), (35, -1), (55, -1), (79, 1)], [(5, -1), (17, 1), (61, 1), (73, -1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(21, 1), (35, -1), (55, -1), (71, 1), (89, 1), (91, -1)], [(3, -1), (11, 1), (14, -1), (19, 1), (47, -1), (63, 1), (86, 1), (87, 1)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(44, -1), (56, 1), (89, 1)]]) (SpVecTree.leaf [[(18, -1), (63, 1), (75, 1), (82, 1)]])))))) (SpVecTree.node 11 26 (SpVecTree.node 6 11 (SpVecTree.node 3 6 (SpVecTree.node 2 3 (SpVecTree.leaf [[(14, -1), (44, 1), (52, 1), (82, -1)], [(1, -1), (5, 1), (32, 1), (68, -1), (69, -1)]]) (SpVecTree.leaf [[(26, 1), (53, -1), (74, -1)]])) (SpVecTree.node 2 3 (SpVecTree.leaf [[(17, -1), (24, 1), (53, 1), (76, -1), (85, -1)], [(22, 1), (45, -1), (78, -1)]]) (SpVecTree.leaf [[(10, -1), (35, 1), (55, 1), (71, -1), (89, -1), (90, 1), (91, 1)]]))) (SpVecTree.node 2 5 (SpVecTree.node 1 2 (SpVecTree.leaf [[(22, -1), (44, 1), (68, 1), (90, -1)]]) (SpVecTree.leaf [[(38, -1), (62, 1), (77, 1)]])) (SpVecTree.node 1 3 (SpVecTree.leaf [[(46, -1), (54, 1), (93, 1)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(3, -1), (28, 1), (63, 1), (72, -1), (87, 1), (89, 1), (91, -1)]]) (SpVecTree.leaf [[(28, -1), (38, 1), (86, 1), (96, -1)]]))))) (SpVecTree.node 9 15 (SpVecTree.node 5 9 (SpVecTree.node 1 5 (SpVecTree.leaf [[(12, -1), (38, 1), (54, 1), (80, -1)]]) (SpVecTree.leaf [[(42, -1), (58, 1), (85, 1)], [(24, -1), (42, 1), (74, 1), (92, -1)], [(26, -1), (40, 1), (80, 1), (94, -1)], [(40, -1), (60, 1), (81, 1)]])) (SpVecTree.node 1 4 (SpVecTree.leaf [[(5, -1), (17, 1), (30, 1), (70, -1), (73, -1)]]) (SpVecTree.leaf [[(36, -1), (64, 1), (73, 1)], [(30, -1), (36, 1), (92, 1), (98, -1)], [(32, -1), (34, 1), (98, 1), (100, -1)]]))) (SpVecTree.node 2 6 (SpVecTree.node 1 2 (SpVecTree.leaf [[(0, -1), (2, 1), (66, 1), (68, -1)]]) (SpVecTree.leaf [[(16, -1), (33, 1), (84, 1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(1, -1), (9, 1), (25, -1), (33, 1), (39, -1), (43, 1), (69, 1), (73, -1), (79, 1), (87, -1), (93, 1)], [(33, -1), (67, 2)]]) (SpVecTree.node 1 2 (SpVecTree.leaf [[(0, 1), (6, -1), (12, 1), (17, -1), (18, -1), (22, -1), (24, 1), (27, 1), (34, -1), (40, 1), (42, -1), (46, -1), (48, 1), (53, 1), (64, 1), (70, -1), (72, 1), (85, -1), (90, -1), (91, 1), (96, 1), (97, -1)]]) (SpVecTree.leaf [[(16, -1), (50, 2), (84, -1)]])))))))
def H_q68_d204 : List (List (Nat × Int)) := HT_q68_d204.toList
def GT_q68_d204 : SpVecTree := (SpVecTree.node 106 176 (SpVecTree.node 48 106 (SpVecTree.node 24 48 (SpVecTree.node 8 24 (SpVecTree.leaf [[(33, 1), (67, -2)], [(33, -1), (67, 2)], [(16, 1), (33, -1), (84, -1)], [(16, -1), (33, 1), (84, 1)], [(16, 1), (50, -2), (84, 1)], [(16, -1), (50, 2), (84, -1)], [(5, 1), (11, -1), (95, -1)], [(17, 1), (35, -1), (83, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(29, 1), (59, -1), (71, -1)], [(41, 1), (59, -1), (83, -1)], [(47, -1), (53, 1), (95, 1)], [(35, -1), (65, 1), (71, 1)], [(23, -1), (47, 1), (77, 1)], [(11, -1), (23, 1), (89, 1)], [(11, 1), (23, -1), (89, -1)], [(23, 1), (47, -1), (77, -1)]]) (SpVecTree.leaf [[(35, 1), (65, -1), (71, -1)], [(47, 1), (53, -1), (95, -1)], [(41, -1), (59, 1), (83, 1)], [(29, -1), (59, 1), (71, 1)], [(17, -1), (35, 1), (83, 1)], [(5, -1), (11, 1), (95, 1)], [(3, 1), (11, -1), (63, -1), (71, 1)], [(7, 1), (23, -1), (59, -1), (75, 1)]]))) (SpVecTree.node 14 24 (SpVecTree.node 8 14 (SpVecTree.leaf [[(15, 1), (47, -1), (51, -1), (83, 1)], [(19, 1), (47, -1), (59, -1), (87, 1)], [(27, 1), (39, -1), (83, -1), (95, 1)], [(31, 1), (35, -1), (95, -1), (99, 1)], [(27, -1), (39, 1), (83, 1), (95, -1)], [(23, -1), (43, 1), (71, 1), (91, -1)], [(15, -1), (47, 1), (51, 1), (83, -1)], [(11, -1), (35, 1), (55, 1), (79, -1)]]) (SpVecTree.leaf [[(3, -1), (11, 1), (63, 1), (71, -1)], [(11, 1), (35, -1), (55, -1), (79, 1)], [(23, 1), (43, -1), (71, -1), (91, 1)], [(31, -1), (35, 1), (95, 1), (99, -1)], [(19, -1), (47, 1), (59, 1), (87, -1)], [(7, -1), (23, 1), (59, 1), (75, -1)]])) (SpVecTree.node 2 10 (SpVecTree.leaf [[(3, 1), (7, -1), (15, 1), (19, -1), (27, 1), (31, -1), (39, 1), (43, -1), (51, 1), (55, -1), (63, 1), (67, -2), (75, 1), (79, -1), (87, 1), (91, -1), (99, 1)], [(3, -1), (7, 1), (15, -1), (19, 1), (27, -1), (31, 1), (39, -1), (43, 1), (51, -1), (55, 1), (63, -1), (67, 2), (75, -1), (79, 1), (87, -1), (91, 1), (99, -1)]]) (SpVecTree.leaf [[(2, 1), (5, -1), (98, -1)], [(8, 1), (17, -1), (92, -1)], [(14, 1), (29, -1), (86, -1)], [(20, 1), (41, -1), (80, -1)], [(26, 1), (53, -1), (74, -1)], [(32, 1), (65, -1), (68, -1)], [(38, 1), (62, -1), (77, -1)], [(44, 1), (56, -1), (89, -1)]])))) (SpVecTree.node 26 58 (SpVecTree.node 10 26 (SpVecTree.node 8 10 (SpVecTree.leaf [[(44, -1), (56, 1), (89, 1)], [(38, -1), (62, 1), (77, 1)], [(32, -1), (65, 1), (68, 1)], [(26, -1), (53, 1), (74, 1)], [(20, -1), (41, 1), (80, 1)], [(14, -1), (29, 1), (86, 1)], [(8, -1), (17, 1), (92, 1)], [(2, -1), (5, 1), (98, 1)]]) (SpVecTree.leaf [[(2, 1), (8, -1), (14, 1), (20, -1), (26, 1), (32, -1), (38, 1), (44, -1), (56, -1), (62, 1), (68, -1), (74, 1), (80, -1), (86, 1), (92, -1), (98, 1)], [(2, -1), (8, 1), (14, -1), (20, 1), (26, -1), (32, 1), (38, -1), (44, 1), (56, 1), (62, -1), (68, 1), (74, -1), (80, 1), (86, -1), (92, 1), (98, -1)]])) (SpVecTree.node 8 16 (SpVecTree.leaf [[(1, 1), (3, -1), (99, -1)], [(9, 1), (19, -1), (91, -1)], [(13, 1), (27, -1), (87, -1)], [(21, 1), (43, -1), (79, -1)], [(25, 1), (51, -1), (75, -1)], [(37, 1), (63, -1), (75, -1)], [(45, 1), (55, -1), (91, -1)], [(49, 1), (51, -1), (99, -1)]]) (SpVecTree.leaf [[(43, -1), (57, 1), (87, 1)], [(39, -1), (61, 1), (79, 1)], [(31, -1), (63, 1), (69, 1)], [(27, -1), (55, 1), (73, 1)], [(19, -1), (39, 1), (81, 1)], [(15, -1), (31, 1), (85, 1)], [(7, -1), (15, 1), (93, 1)], [(3, -1), (7, 1), (97, 1)]]))) (SpVecTree.node 16 32 (SpVecTree.node 8 16 (SpVecTree.leaf [[(3, 1), (7, -1), (97, -1)], [(7, 1), (15, -1), (93, -1)], [(15, 1), (31, -1), (85, -1)], [(19, 1), (39, -1), (81, -1)], [(27, 1), (55, -1), (73, -1)], [(31, 1), (63, -1), (69, -1)], [(39, 1), (61, -1), (79, -1)], [(43, 1), (57, -1), (87, -1)]]) (SpVecTree.leaf [[(49, -1), (51, 1), (99, 1)], [(45, -1), (55, 1), (91, 1)], [(37, -1), (63, 1), (75, 1)], [(25, -1), (51, 1), (75, 1)], [(21, -1), (43, 1), (79, 1)], [(13, -1), (27, 1), (87, 1)], [(9, -1), (19, 1), (91, 1)], [(1, -1), (3, 1), (99, 1)]])) (SpVecTree.node 8 16 (SpVecTree.leaf [[(1, 1), (5, -1), (65, -1), (69, 1)], [(9, 1), (29, -1), (57, -1), (77, 1)], [(13, 1), (41, -1), (53, -1), (81, 1)], [(21, 1), (45, -1), (65, -1), (89, 1)], [(25, 1), (41, -1), (77, -1), (93, 1)], [(29, -1), (37, 1), (89, 1), (97, -1)], [(21, -1), (45, 1), (65, 1), (89, -1)], [(17, -1), (49, 1), (53, 1), (85, -1)]]) (SpVecTree.leaf [[(9, -1), (29, 1), (57, 1), (77, -1)], [(5, -1), (17, 1), (61, 1), (73, -1)], [(5, 1), (17, -1), (61, -1), (73, 1)], [(17, 1), (49, -1), (53, -1), (85, 1)], [(29, 1), (37, -1), (89, -1), (97, 1)], [(25, -1), (41, 1), (77, 1), (93, -1)], [(13, -1), (41, 1), (53, 1), (81, -1)], [(1, -1), (5, 1), (65, 1), (69, -1)]]))))) (SpVecTree.node 38 70 (SpVecTree.node 18 38 (SpVecTree.node 2 18 (SpVecTree.leaf [[(1, 1), (9, -1), (13, 1), (21, -1), (25, 1), (33, -2), (37, 1), (45, -1), (49, 1), (57, -1), (61, 1), (69, -1), (73, 1), (81, -1), (85, 1), (93, -1), (97, 1)], [(1, -1), (9, 1), (13, -1), (21, 1), (25, -1), (33, 2), (37, -1), (45, 1), (49, -1), (57, 1), (61, -1), (69, 1), (73, -1), (81, 1), (85, -1), (93, 1), (97, -1)]]) (SpVecTree.node 8 16 (SpVecTree.leaf [[(0, 1), (1, -1), (100, -1)], [(4, 1), (9, -1), (96, -1)], [(6, 1), (13, -1), (94, -1)], [(10, 1), (21, -1), (90, -1)], [(12, 1), (25, -1), (88, -1)], [(18, 1), (37, -1), (82, -1)], [(22, 1), (45, -1), (78, -1)], [(24, 1), (49, -1), (76, -1)]]) (SpVecTree.leaf [[(28, 1), (57, -1), (72, -1)], [(30, 1), (61, -1), (70, -1)], [(34, 1), (66, -1), (69, -1)], [(36, 1), (64, -1), (73, -1)], [(40, 1), (60, -1), (81, -1)], [(42, 1), (58, -1), (85, -1)], [(46, 1), (54, -1), (93, -1)], [(48, 1), (52, -1), (97, -1)]]))) (SpVecTree.node 16 20 (SpVecTree.node 8 16 (SpVecTree.leaf [[(48, -1), (52, 1), (97, 1)], [(46, -1), (54, 1), (93, 1)], [(42, -1), (58, 1), (85, 1)], [(40, -1), (60, 1), (81, 1)], [(36, -1), (64, 1), (73, 1)], [(34, -1), (66, 1), (69, 1)], [(30, -1), (61, 1), (70, 1)], [(28, -1), (57, 1), (72, 1)]]) (SpVecTree.leaf [[(24, -1), (49, 1), (76, 1)], [(22, -1), (45, 1), (78, 1)], [(18, -1), (37, 1), (82, 1)], [(12, -1), (25, 1), (88, 1)], [(10, -1), (21, 1), (90, 1)], [(6, -1), (13, 1), (94, 1)], [(4, -1), (9, 1), (96, 1)], [(0, -1), (1, 1), (100, 1)]])) (SpVecTree.node 3 4 (SpVecTree.leaf [[(0, 1), (2, -1), (66, -1), (68, 1)], [(4, 1), (14, -1), (62, -1), (72, 1)], [(6, 1), (20, -1), (60, -1), (74, 1)]]) (SpVecTree.leaf [[(10, 1), (32, -1), (56, -1), (78, 1)]])))) (SpVecTree.node 26 32 (SpVecTree.node 16 26 (SpVecTree.node 8 16 (SpVecTree.leaf [[(12, 1), (38, -1), (54, -1), (80, 1)], [(18, 1), (48, -1), (56, -1), (86, 1)], [(22, 1), (44, -1), (68, -1), (90, 1)], [(24, 1), (42, -1), (74, -1), (92, 1)], [(28, 1), (38, -1), (86, -1), (96, 1)], [(30, 1), (36, -1), (92, -1), (98, 1)], [(32, -1), (34, 1), (98, 1), (100, -1)], [(30, -1), (36, 1), (92, 1), (98, -1)]]) (SpVecTree.leaf [[(26, -1), (40, 1), (80, 1), (94, -1)], [(24, -1), (42, 1), (74, 1), (92, -1)], [(20, -1), (46, 1), (62, 1), (88, -1)], [(18, -1), (48, 1), (56, 1), (86, -1)], [(14, -1), (44, 1), (52, 1), (82, -1)], [(12, -1), (38, 1), (54, 1), (80, -1)], [(8, -1), (26, 1), (58, 1), (76, -1)], [(6, -1), (20, 1), (60, 1), (74, -1)]])) (SpVecTree.node 8 10 (SpVecTree.leaf [[(2, -1), (8, 1), (64, 1), (70, -1)], [(0, -1), (2, 1), (66, 1), (68, -1)], [(2, 1), (8, -1), (64, -1), (70, 1)], [(8, 1), (26, -1), (58, -1), (76, 1)], [(14, 1), (44, -1), (52, -1), (82, 1)], [(20, 1), (46, -1), (62, -1), (88, 1)], [(26, 1), (40, -1), (80, -1), (94, 1)], [(32, 1), (34, -1), (98, -1), (100, 1)]]) (SpVecTree.leaf [[(28, -1), (38, 1), (86, 1), (96, -1)], [(22, -1), (44, 1), (68, 1), (90, -1)]]))) (SpVecTree.node 2 6 (SpVecTree.node 1 2 (SpVecTree.leaf [[(10, -1), (32, 1), (56, 1), (78, -1)]]) (SpVecTree.leaf [[(4, -1), (14, 1), (62, 1), (72, -1)]])) (SpVecTree.node 2 4 (SpVecTree.leaf [[(0, 1), (10, -1), (12, 1), (16, -1), (22, -1), (24, 1), (34, -1), (36, 1), (46, -1), (48, 1), (58, -1), (60, 1), (70, -1), (72, 1), (82, -1), (84, 1), (94, -1), (96, 1)], [(4, 1), (6, -1), (16, 1), (18, -1), (28, 1), (30, -1), (40, 1), (42, -1), (52, 1), (54, -1), (64, 1), (66, -1), (76, 1), (78, -1), (84, -1), (88, 1), (90, -1), (100, 1)]]) (SpVecTree.leaf [[(4, -1), (6, 1), (16, -1), (18, 1), (28, -1), (30, 1), (40, -1), (42, 1), (52, -1), (54, 1), (64, -1), (66, 1), (76, -1), (78, 1), (84, 1), (88, -1), (90, 1), (100, -1)], [(0, -1), (10, 1), (12, -1), (16, 1), (22, 1), (24, -1), (34, 1), (36, -1), (46, 1), (48, -1), (58, 1), (60, -1), (70, 1), (72, -1), (82, 1), (84, -1), (94, 1), (96, -1)]]))))))
def G_q68_d204 : List (List (Nat × Int)) := GT_q68_d204.toList
def sc_tree_q68_d204 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(66, -1)]], []), ([[(66, 1)]], []), ([[(64, -1)]], []), ([[(64, 1)]], []), ([[(68, -1)]], []), ([[(68, 1)]], []), ([[(5, -1)]], []), ([[(13, -1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(22, -1), (27, -1), (29, -1)]], []), ([[(17, -1), (21, 1), (22, -1)]], []), ([[(17, 1)]], []), ([[(1, -1), (5, 1), (14, -1), (25, 1), (27, 1), (28, 1)]], []), ([[(18, 1)]], []), ([[(6, 1)]], []), ([[(6, -1)]], []), ([[(18, -1)]], [])]) (SCChunkTree.leaf [([[(1, 1), (5, -1), (14, 1), (25, -1), (27, -1), (28, -1)]], []), ([[(17, -1)]], []), ([[(17, 1), (21, -1), (22, 1)]], []), ([[(22, 1), (27, 1), (29, 1)]], []), ([[(13, 1)]], []), ([[(5, 1)]], []), ([[(27, 1)]], []), ([[(18, 1), (22, -1), (23, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(17, 1), (19, 1)]], []), ([[(22, -1)]], []), ([[(15, -1)]], []), ([[(14, -1)]], []), ([[(15, 1)]], []), ([[(6, -1), (27, 1), (35, 1)]], []), ([[(17, -1), (19, -1)]], []), ([[(37, -1)]], [])]) (SCChunkTree.leaf [([[(27, -1)]], []), ([[(37, 1)]], []), ([[(6, 1), (27, -1), (35, -1)]], []), ([[(14, 1)]], []), ([[(22, 1)]], []), ([[(18, -1), (22, 1), (23, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (3, 2), (9, -1), (19, -1), (21, -1), (23, -1), (24, 1), (25, 1), (33, -1), (65, -1)], [(66, -1)]], [[(3, 1), (7, -1), (15, 1), (19, -1), (27, 1), (31, -1), (33, -1), (39, 1), (43, -1), (51, 1), (55, -1), (63, 1), (75, 1), (79, -1), (87, 1), (91, -1), (99, 1)]]), ([[(1, -1), (3, -2), (9, 1), (19, 1), (21, 1), (23, 1), (24, -1), (25, -1), (33, 1), (65, 1)], [(66, 1)]], [[(3, -1), (7, 1), (15, -1), (19, 1), (27, -1), (31, 1), (33, 1), (39, -1), (43, 1), (51, -1), (55, 1), (63, -1), (75, -1), (79, 1), (87, -1), (91, 1), (99, -1)]])]) (SCChunkTree.leaf [([[(4, -1)]], []), ([[(12, -1)]], []), ([[(29, 1), (40, -1)]], []), ([[(30, -1)]], []), ([[(45, 1)]], []), ([[(28, -1), (44, 1)]], []), ([[(50, -1)]], []), ([[(41, -1)]], [])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(41, 1)]], []), ([[(50, 1)]], []), ([[(28, 1), (44, -1)]], []), ([[(45, -1)]], []), ([[(30, 1)]], []), ([[(29, -1), (40, 1)]], []), ([[(12, 1)]], []), ([[(4, 1)]], [])]) (SCChunkTree.leaf [([[(0, 1), (1, 1), (3, 1), (4, -1), (7, 1), (10, -1), (11, -1), (12, 1), (13, -1), (14, 1)], [(21, -1), (23, -1), (30, 1), (32, 1), (41, -1), (42, -1), (43, -1), (49, -1), (50, 1), (51, -1)], [(52, 1), (53, 1), (54, 1), (56, 1), (57, -1), (59, -1), (60, -1), (61, -1), (62, 1), (67, 1)]], [[(0, -1), (2, 1), (3, 1), (5, -1), (6, 1), (7, -1), (8, -1), (17, 2), (27, -1), (83, -1), (85, 1), (87, -1), (92, 1), (93, 1), (94, -1), (95, 1), (98, -1), (100, 1)], [(0, -1), (2, 1), (3, 1), (5, -1), (6, 1), (8, -1), (14, 1), (17, 2), (18, 1), (20, -1), (22, 1), (27, -1), (38, -1), (44, -1), (46, 1), (48, -1), (53, -1), (54, -1), (56, -1), (62, 1), (63, -1), (68, -1), (80, 1), (85, 1), (87, -1), (89, -1), (90, 1), (92, 1), (94, -1), (97, 1), (98, -1), (100, 1)]]), ([[(0, -1), (1, -1), (3, -1), (4, 1), (7, -1), (10, 1), (11, 1), (12, -1), (13, 1), (14, -1)], [(21, 1), (23, 1), (30, -1), (32, -1), (41, 1), (42, 1), (43, 1), (49, 1), (50, -1), (51, 1)], [(52, -1), (53, -1), (54, -1), (56, -1), (57, 1), (59, 1), (60, 1), (61, 1), (62, -1), (67, -1)]], [[(0, 1), (2, -1), (3, -1), (5, 1), (6, -1), (7, 1), (8, 1), (17, -2), (27, 1), (83, 1), (85, -1), (87, 1), (92, -1), (93, -1), (94, 1), (95, -1), (98, 1), (100, -1)], [(0, 1), (2, -1), (3, -1), (5, 1), (6, -1), (8, 1), (14, -1), (17, -2), (18, -1), (20, 1), (22, -1), (27, 1), (38, 1), (44, 1), (46, -1), (48, 1), (53, 1), (54, 1), (56, 1), (62, -1), (63, 1), (68, 1), (80, -1), (85, -1), (87, 1), (89, 1), (90, -1), (92, -1), (94, 1), (97, -1), (98, 1), (100, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1)]], []), ([[(9, -1)]], []), ([[(11, -1)]], []), ([[(27, -1), (35, -1), (37, -1), (39, 1)]], []), ([[(3, -1), (19, 1), (21, 1), (23, 1), (24, -1)]], []), ([[(26, 1)]], []), ([[(34, 1)]], []), ([[(7, 1), (13, -1), (14, 1), (19, 1), (20, 1)]], [])]) (SCChunkTree.leaf [([[(35, -1), (36, 1)]], []), ([[(5, -1), (13, 1), (15, -1), (33, 1), (37, 1), (38, 1)]], []), ([[(25, 1)]], []), ([[(33, 1)]], []), ([[(16, 1)]], []), ([[(7, 1)]], []), ([[(3, 1)]], []), ([[(2, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(2, -1)]], []), ([[(3, -1)]], []), ([[(7, -1)]], []), ([[(16, -1)]], []), ([[(33, -1)]], []), ([[(25, -1)]], []), ([[(5, 1), (13, -1), (15, 1), (33, -1), (37, -1), (38, -1)]], []), ([[(35, 1), (36, -1)]], [])]) (SCChunkTree.leaf [([[(7, -1), (13, 1), (14, -1), (19, -1), (20, -1)]], []), ([[(34, -1)]], []), ([[(26, -1)]], []), ([[(3, 1), (19, -1), (21, -1), (23, -1), (24, 1)]], []), ([[(27, 1), (35, 1), (37, 1), (39, -1)]], []), ([[(11, 1)]], []), ([[(9, 1)]], []), ([[(1, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(28, -1)]], []), ([[(6, 1), (9, -1), (18, 1), (29, 1), (36, -1)]], []), ([[(11, -1), (15, -1), (16, 1), (21, -1)]], []), ([[(1, 1), (5, -1), (14, 1), (25, -1), (27, -1), (28, -1), (34, -1), (39, 1)]], []), ([[(24, -1)]], []), ([[(2, -1), (6, 1), (18, 1), (23, -1), (26, 1), (29, 1)]], []), ([[(1, -1), (5, 1), (14, -1), (25, 1), (27, 1), (28, 1), (34, 1), (39, -1)]], []), ([[(20, 1)]], [])]) (SCChunkTree.leaf [([[(6, -1), (9, 1), (18, -1), (29, -1), (36, 1)]], []), ([[(38, 1)]], []), ([[(38, -1)]], []), ([[(20, -1)]], []), ([[(2, 1), (6, -1), (18, -1), (23, 1), (26, -1), (29, -1)]], []), ([[(24, 1)]], []), ([[(11, 1), (15, 1), (16, -1), (21, 1)]], []), ([[(28, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (2, 1), (3, 2), (5, -1), (7, 2), (9, -1), (11, -1), (14, 1), (15, -1), (16, -1)], [(20, 1), (21, -1), (23, -1), (24, 1), (25, 1), (26, 1), (27, 1), (34, -1), (35, 2), (36, -1)], [(37, 2), (38, 1), (39, -1), (65, -2)]], [[(1, -1), (5, 1), (7, -1), (9, 1), (11, -1), (13, 1), (31, 1), (35, 1), (39, -2), (81, -1), (83, -1), (85, 2), (87, -1), (91, -1), (93, 2), (95, 1), (97, 1)], [(1, -1), (5, 1), (9, 1), (11, -2), (13, 1), (17, -1), (25, -1), (35, 1), (37, 1), (39, -2), (43, 2), (45, -1), (49, 1), (55, 1), (57, -1), (69, 1), (71, 1), (81, -1), (85, 1), (87, -2), (89, 1), (91, -1), (93, 1), (97, 1)]]), ([[(1, -1), (2, -1), (3, -2), (5, 1), (7, -2), (9, 1), (11, 1), (14, -1), (15, 1), (16, 1)], [(20, -1), (21, 1), (23, 1), (24, -1), (25, -1), (26, -1), (27, -1), (34, 1), (35, -2), (36, 1)], [(37, -2), (38, -1), (39, 1), (65, 2)]], [[(1, 1), (5, -1), (7, 1), (9, -1), (11, 1), (13, -1), (31, -1), (35, -1), (39, 2), (81, 1), (83, 1), (85, -2), (87, 1), (91, 1), (93, -2), (95, -1), (97, -1)], [(1, 1), (5, -1), (9, -1), (11, 2), (13, -1), (17, 1), (25, 1), (35, -1), (37, -1), (39, 2), (43, -2), (45, 1), (49, -1), (55, -1), (57, 1), (69, -1), (71, -1), (81, 1), (85, -1), (87, 2), (89, -1), (91, 1), (93, -1), (97, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(0, -1)]], []), ([[(8, -1)]], []), ([[(10, -1)]], []), ([[(39, -1), (48, -1)]], []), ([[(24, 1), (31, -1)]], []), ([[(26, -1), (42, -1)]], []), ([[(47, 1)]], []), ([[(20, -1), (46, 1)]], [])]) (SCChunkTree.leaf [([[(36, -1), (52, 1)]], []), ([[(38, -1), (59, 1)]], []), ([[(0, 1), (4, -1), (44, 1), (62, 1), (63, -1)]], []), ([[(60, -1)]], []), ([[(58, -1)]], []), ([[(55, -1)]], []), ([[(51, -1)]], []), ([[(32, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(32, 1)]], []), ([[(51, 1)]], []), ([[(55, 1)]], []), ([[(58, 1)]], []), ([[(60, 1)]], []), ([[(0, -1), (4, 1), (44, -1), (62, -1), (63, 1)]], []), ([[(38, 1), (59, -1)]], []), ([[(36, 1), (52, -1)]], [])]) (SCChunkTree.leaf [([[(20, 1), (46, -1)]], []), ([[(47, -1)]], []), ([[(26, 1), (42, 1)]], []), ([[(24, -1), (31, 1)]], []), ([[(39, 1), (48, 1)]], []), ([[(10, 1)]], []), ([[(8, 1)]], []), ([[(0, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(63, -1)]], []), ([[(6, 1), (8, -1), (9, -1), (18, 1), (40, 1), (50, -1), (52, -1), (53, -1)]], []), ([[(10, -1), (11, -1), (15, -1), (16, 1), (21, -1), (30, 1), (45, -1), (57, -1), (58, -1)]], [])]) (SCChunkTree.leaf [([[(1, 1), (5, -1), (14, 1), (25, -1), (27, -1), (34, -1), (41, -1), (44, -1), (47, -1), (48, -1)], [(49, -1)]], [[(10, 1), (22, -1), (32, -1), (44, 1), (56, -1), (68, 1), (78, 1), (90, -1)]])])))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(54, -1)]], []), ([[(2, -1), (6, 1), (18, 1), (23, -1), (32, 1), (40, 1), (41, -1), (42, -1), (43, -1)]], []), ([[(49, -1)]], []), ([[(56, -1)]], []), ([[(53, -1)]], []), ([[(61, -1)]], []), ([[(62, 1)]], []), ([[(61, 1)]], [])]) (SCChunkTree.leaf [([[(57, 1)]], []), ([[(56, 1)]], []), ([[(30, 1), (31, -1), (50, 1), (51, -1), (54, 1)]], []), ([[(2, 1), (6, -1), (18, -1), (23, 1), (32, -1), (40, -1), (41, 1), (42, 1), (43, 1)]], []), ([[(43, 1)]], []), ([[(54, 1)]], []), ([[(12, 1), (45, 1), (46, 1), (55, 1), (56, 1)]], []), ([[(10, 1), (11, 1), (15, 1), (16, -1), (21, 1), (30, -1), (45, 1), (57, 1), (58, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(4, 1), (12, -1), (59, 1), (60, 1), (61, 1)]], []), ([[(63, 1)]], []), ([[(4, -1), (12, 1), (59, -1), (60, -1), (61, -1)]], []), ([[(12, -1), (45, -1), (46, -1), (55, -1), (56, -1)]], []), ([[(43, -1)]], []), ([[(30, -1), (31, 1), (50, -1), (51, 1), (54, -1)]], []), ([[(57, -1)]], []), ([[(62, -1)]], [])]) (SCChunkTree.leaf [([[(53, 1)]], []), ([[(49, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(1, -1), (5, 1), (14, -1), (25, 1), (27, 1), (34, 1), (41, 1), (44, 1), (47, 1), (48, 1)], [(49, 1)]], [[(10, -1), (22, 1), (32, 1), (44, -1), (56, 1), (68, -1), (78, -1), (90, 1)]])]) (SCChunkTree.leaf [([[(6, -1), (8, 1), (9, 1), (18, -1), (40, -1), (50, 1), (52, 1), (53, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(1, 1), (2, 1), (3, 2), (7, 2), (9, -1), (10, -1), (11, -1), (13, -1), (14, 1), (16, -1)], [(21, -1), (23, -1), (24, 1), (25, 1), (27, 1), (35, 1), (37, 1), (42, -1), (48, 1), (55, -1)], [(58, 1), (60, -1), (64, 1), (65, -1), (67, 1)]], [[(1, -1), (6, 1), (7, -1), (9, 1), (17, 1), (27, -1), (31, 1), (39, -1), (81, -1), (83, -1), (85, 2), (87, -1), (91, -1), (93, 2), (94, -1), (95, 1), (97, 1)], [(1, -1), (6, 1), (9, 1), (10, -1), (17, 1), (18, 1), (25, -1), (27, -1), (39, -1), (42, 1), (43, 1), (53, -1), (58, -1), (69, 1), (79, 1), (81, -1), (82, -1), (85, 1), (87, -1), (90, 1), (91, -1), (93, 1), (94, -1), (97, 1)]]), ([[(0, 2), (4, -1), (5, 1), (8, -1), (13, -1), (15, 1), (24, -1), (31, 1), (32, 1), (34, 1)], [(35, -1), (37, -1), (44, 1), (46, -1), (47, 1), (51, -1), (52, 1), (59, -1), (62, 1), (63, -1)], [(64, -1), (65, 1), (67, 1)]], [[(0, -2), (1, 2), (2, 1), (4, 1), (5, -2), (9, -1), (11, 1), (12, -1), (17, 1), (25, 1), (27, -1), (35, -1), (39, 1), (45, 1), (48, -1), (52, 1), (55, -1), (88, 1), (91, -1), (96, -1), (97, 1), (98, -1), (100, 2)], [(0, -1), (1, 1), (4, 1), (9, -1), (12, -1), (17, 1), (22, 1), (24, -1), (25, 1), (27, -1), (28, 1), (30, -1), (34, 1), (39, 1), (43, -1), (46, 1), (48, -1), (52, 1), (53, -1), (54, -1), (66, -1), (69, -1), (70, 1), (72, -1), (73, 1), (76, 1), (78, -1), (79, -1), (85, 1), (87, 1), (88, 1), (91, -1), (93, -1), (96, -1), (97, 1), (100, 1)]])]) (SCChunkTree.leaf [([[(0, -2), (4, 1), (5, -1), (8, 1), (13, 1), (15, -1), (24, 1), (31, -1), (32, -1), (34, -1)], [(35, 1), (37, 1), (44, -1), (46, 1), (47, -1), (51, 1), (52, -1), (59, 1), (62, -1), (63, 1)], [(64, 1), (65, -1), (67, -1)]], [[(0, 2), (1, -2), (2, -1), (4, -1), (5, 2), (9, 1), (11, -1), (12, 1), (17, -1), (25, -1), (27, 1), (35, 1), (39, -1), (45, -1), (48, 1), (52, -1), (55, 1), (88, -1), (91, 1), (96, 1), (97, -1), (98, 1), (100, -2)], [(0, 1), (1, -1), (4, -1), (9, 1), (12, 1), (17, -1), (22, -1), (24, 1), (25, -1), (27, 1), (28, -1), (30, 1), (34, -1), (39, -1), (43, 1), (46, -1), (48, 1), (52, -1), (53, 1), (54, 1), (66, 1), (69, 1), (70, -1), (72, 1), (73, -1), (76, -1), (78, 1), (79, 1), (85, -1), (87, -1), (88, -1), (91, 1), (93, 1), (96, 1), (97, -1), (100, -1)]]), ([[(1, -1), (2, -1), (3, -2), (7, -2), (9, 1), (10, 1), (11, 1), (13, 1), (14, -1), (16, 1)], [(21, 1), (23, 1), (24, -1), (25, -1), (27, -1), (35, -1), (37, -1), (42, 1), (48, -1), (55, 1)], [(58, -1), (60, 1), (64, -1), (65, 1), (67, -1)]], [[(1, 1), (6, -1), (7, 1), (9, -1), (17, -1), (27, 1), (31, -1), (39, 1), (81, 1), (83, 1), (85, -2), (87, 1), (91, 1), (93, -2), (94, 1), (95, -1), (97, -1)], [(1, 1), (6, -1), (9, -1), (10, 1), (17, -1), (18, -1), (25, 1), (27, 1), (39, 1), (42, -1), (43, -1), (53, 1), (58, 1), (69, -1), (79, -1), (81, 1), (82, 1), (85, -1), (87, 1), (90, -1), (91, 1), (93, -1), (94, 1), (97, -1)]])]))))))
def su_tree_q68_d204 : SCChunkTree := (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(139, 1)]], []), ([[(89, 1)]], []), ([[(74, -1)]], []), ([[(75, -1)]], [])]) (SCChunkTree.leaf [([[(55, -1), (96, -1), (98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 1), (124, -1)], [(125, -1), (126, -1), (127, 1), (128, -1), (129, 1), (130, 1), (131, 1), (132, 1), (133, 1), (134, 1)], [(135, -1), (136, -1), (137, 1), (138, -1), (139, 1), (151, -1), (153, -1), (155, -1), (157, 1), (159, -1)], [(161, -1), (162, -1), (163, -1), (164, -1), (165, 1), (166, -1), (167, -1), (168, -1), (169, -1), (170, 1)], [(171, 1)]], [[(1, -1), (2, 1), (5, 1), (9, 1), (13, -1), (21, 1), (25, 1), (37, -1), (45, -1), (48, 1), (49, -1), (52, -1), (57, -1), (61, -1), (69, -1), (73, 1), (81, -1), (85, 1), (93, 1), (98, -1)], [(1, -1), (2, 1), (5, 1), (9, 1), (13, -1), (18, -1), (21, 1), (22, -1), (24, -1), (25, 1), (28, -1), (30, -1), (34, -1), (36, 1), (40, -1), (42, 1), (46, 1), (48, 1), (52, -1), (54, -1), (58, -1), (60, 1), (64, -1), (66, 1), (70, 1), (72, 1), (76, 1), (78, 1), (82, 1), (98, -1)], [(0, -1), (2, 1), (4, 1), (5, 1), (10, 1), (20, -1), (22, -1), (28, -1), (34, -1), (38, 1), (40, -1), (46, 1), (52, -1), (56, -1), (58, -1), (64, -1), (66, 1), (70, 1), (72, 1), (76, 1), (78, 1), (80, -1), (82, 1), (86, 1), (88, -1), (90, -1), (94, 1), (96, -1), (100, 1)], [(2, -1), (4, 1), (5, 1), (14, -1), (62, -1), (72, 1), (98, 1)]]), ([[(21, -1), (33, 2), (35, 2), (74, -1), (75, -1), (76, -1), (77, 1), (78, -1), (79, 1), (80, 1)], [(81, 1), (82, 1), (83, 1), (84, 1), (85, -1), (86, -1), (87, 1), (88, -1), (89, 1), (96, 1)], [(98, 1), (100, -1), (101, -1), (102, -1), (103, 1), (104, -1), (105, -1)]], [[(3, -1), (5, 1), (11, 1), (19, 1), (27, -1), (55, -1), (61, -1), (63, -1), (69, -1), (73, 1), (79, 1), (81, -1), (85, 1), (93, 1), (95, 1), (97, 1), (99, -2)], [(1, -1), (5, 1), (9, 1), (11, 1), (13, -1), (25, 1), (37, -1), (49, -1), (57, -1), (61, -1), (65, 1), (69, -1), (73, 1), (81, -1), (85, 1), (89, -1), (93, 1), (95, 1), (97, 1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (32, -1), (33, -1), (34, 1), (35, -1), (79, -1), (83, -1), (86, 1), (89, -1), (96, -1)], [(105, 1)]], [[(1, 1), (5, -1), (11, -1), (23, 1), (65, -1), (69, 1), (89, 1)]])]) (SCChunkTree.leaf [([[(76, -1)]], []), ([[(138, 1)]], []), ([[(88, 1)]], []), ([[(137, 1)]], []), ([[(87, 1)]], []), ([[(55, 1), (100, -1), (128, 1), (130, -1), (151, 1), (162, 1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, -1), (28, 1), (33, 1), (35, 2), (74, -1), (75, -1), (76, -1), (77, 1), (79, 1), (81, 1)], [(82, 1), (83, 1), (84, 1), (85, -1), (86, -1), (87, 1), (88, -1), (89, 1), (96, 1), (98, 1)], [(101, -1), (102, -1), (103, 1), (104, -1), (105, -1)]], [[(3, -1), (5, 1), (19, 1), (27, -1), (35, 1), (43, 1), (55, -1), (57, -1), (63, -1), (69, -1), (79, 1), (81, -1), (83, 1), (85, 1), (87, -1), (93, 1), (97, 1), (99, -2)], [(1, -1), (5, 1), (13, -1), (25, 1), (29, 1), (35, 1), (37, -1), (49, -1), (65, 1), (69, -1), (77, -1), (81, -1), (83, 1), (85, 1), (89, -1), (93, 1), (97, 1)]])]) (SCChunkTree.leaf [([[(35, 1)]], []), ([[(28, 1)]], []), ([[(77, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (28, -1), (30, -1), (33, -1), (35, -1), (74, 1), (75, 1), (77, -1), (79, -1), (81, -1)], [(83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1), (96, -1), (98, -1), (102, 1)], [(103, -1), (104, 1), (105, 1)]], [[(3, 1), (5, -1), (19, -1), (27, 1), (43, -1), (47, -1), (51, -1), (55, 1), (57, 1), (63, 1), (69, 1), (79, -1), (81, 1), (87, 1), (93, -1), (95, 1), (97, -1), (99, 1)], [(1, 1), (5, -1), (13, 1), (25, -1), (47, -1), (65, -1), (69, 1), (77, 1), (81, 1), (93, -1), (95, 1)]]), ([[(21, -1), (33, 1), (35, 1), (36, 1), (37, -1), (75, -1), (76, -1), (77, 1), (78, -1), (80, 1)], [(82, 1), (85, -1), (87, 1), (100, -1), (101, -1), (103, 1), (104, -1)]], [[(5, 1), (23, -1), (27, -1), (47, 1), (61, -1), (73, 1), (75, 1), (81, -1), (85, 1), (87, -1), (93, 1), (99, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(21, -1), (28, 1), (33, 1), (35, 1), (74, -1), (75, -1), (77, 1), (79, 1), (81, 1), (83, 1)], [(84, 1), (85, -1), (86, -1), (87, 1), (88, -1), (89, 1), (96, 1), (98, 1), (102, -1), (103, 1)], [(104, -1), (105, -1)]], [[(3, -1), (5, 1), (15, 1), (19, 1), (27, -1), (43, 1), (45, -1), (57, -1), (63, -1), (69, -1), (79, 1), (81, -1), (83, 1), (87, -1), (91, 1), (93, 1), (95, -1), (97, 1), (99, -1)], [(1, -1), (5, 1), (13, -1), (15, 1), (41, 1), (51, -1), (65, 1), (69, -1), (81, -1), (83, 1), (95, -1)]])]) (SCChunkTree.leaf [([[(101, -1)]], []), ([[(28, -1), (77, -1), (87, -1), (104, 1)]], []), ([[(36, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (33, -1), (35, -1), (74, 1), (79, -1), (81, -1), (83, -1), (84, -1), (86, 1), (88, 1)], [(89, -1), (96, -1), (98, -1), (102, 1), (105, 1)]], [[(3, 1), (5, -1), (7, -1), (9, -1), (19, 1), (21, -1), (37, 1), (45, 1), (57, 1), (69, 1), (75, -1), (87, 1), (97, -1), (99, 1)]])]) (SCChunkTree.leaf [([[(103, 1)]], []), ([[(79, -1)]], []), ([[(84, -1)]], []), ([[(32, -1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 2), (33, -2), (35, -2), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1), (80, -1)], [(81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1), (96, -1)], [(98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 2)]], [[(3, 1), (5, -2), (19, -1), (27, 1), (55, 1), (61, 1), (63, 1), (69, 1), (73, -1), (79, -1), (81, 1), (85, -1), (93, -1), (97, -1), (99, 2)], [(1, 1), (5, -2), (9, -1), (13, 1), (25, -1), (37, 1), (49, 1), (57, 1), (61, 1), (65, -1), (69, 1), (73, -1), (81, 1), (85, -1), (89, 1), (93, -1), (97, -1)]]), ([[(21, 1), (32, 1), (33, -1), (34, -1), (35, -1), (36, -1), (37, 1), (75, 1), (76, 1), (77, -1)], [(78, 1), (80, -1), (81, -1), (82, -1), (85, 1), (87, -1), (88, 1), (98, -1), (100, 1), (101, 1)], [(103, -1), (104, 1)]], [[(3, -1), (5, -1), (11, 1), (39, 1), (43, 1), (47, -1), (55, 1), (63, 1), (75, -1), (79, -1), (81, 1), (85, -1), (87, 1), (91, -1), (93, -1), (99, 1)], [(3, -1), (11, 1), (13, 1), (19, 1), (25, -1), (29, -1), (47, -1), (53, -1), (63, 1), (77, 1), (81, 1), (87, 1), (93, -1)]])]) (SCChunkTree.leaf [([[(55, 1), (96, 1), (98, 1), (102, -1), (103, 1), (105, -1), (124, 1), (125, 1), (129, -1), (131, -1)], [(133, -1), (134, -1), (135, 1), (136, 1), (138, 1), (139, -1), (155, 1), (157, -1), (161, 1), (164, 1)], [(165, -1), (167, 1), (168, 1), (169, 1), (170, -1), (171, -1)]], [[(1, 1), (2, -1), (9, -1), (21, -1), (25, -1), (28, 1), (34, 1), (37, 1), (41, 1), (45, 1), (46, -1), (48, -1), (52, 1), (54, 1), (66, -1), (72, -1), (98, 1)], [(4, -1), (10, -1), (14, 1), (22, 1), (28, 1), (34, 1), (38, -1), (41, 1), (44, -1), (46, -1), (56, 1), (68, -1), (72, -1), (78, -1), (80, 1), (86, -1), (88, 1), (90, 1), (96, 1), (98, 1), (100, -1)]])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(103, 1), (135, 1)]], []), ([[(124, 1)]], []), ([[(78, -1)]], []), ([[(83, -1)]], []), ([[(21, 1), (33, -1), (35, -1), (79, -1), (83, -1), (86, 1), (89, -1), (96, -1), (105, 1)]], []), ([[(21, 1), (33, -1), (35, -1), (79, -1), (81, -1), (83, -1), (86, 1), (89, -1), (96, -1), (105, 1)]], [])]) (SCChunkTree.leaf [([[(33, 1), (55, -2), (96, -1), (98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 1)], [(124, -1), (125, -1), (126, -1), (127, 1), (128, -1), (129, 1), (130, 1), (131, 1), (132, 1), (133, 1)], [(134, 1), (135, -1), (136, -1), (137, 1), (138, -1), (139, 1), (151, -1), (153, -1), (155, -1), (157, 1)], [(159, -1), (161, -1), (162, -1), (163, -1), (164, -1), (165, 1), (166, -1), (167, -1), (168, -1), (169, -1)], [(170, 1), (171, 1)]], [[(1, -1), (2, 2), (9, 1), (11, 1), (13, -1), (21, 1), (25, 1), (35, -1), (37, -1), (45, -1), (49, -1), (55, -1), (57, -1), (61, -1), (69, -1), (73, 1), (79, 1), (81, -1), (85, 1), (93, 1), (97, 1), (98, -2)], [(1, -1), (2, 2), (9, 1), (11, 1), (13, -1), (21, 1), (22, -1), (24, -1), (25, 1), (28, -1), (30, -1), (34, -1), (35, -1), (36, 1), (37, -1), (40, -1), (42, 1), (46, 1), (48, 1), (52, -1), (54, -1), (55, -1), (58, -1), (60, 1), (64, -1), (66, 1), (70, 1), (72, 1), (76, 1), (78, 1), (79, 1), (98, -2)], [(0, -1), (2, 2), (4, 1), (6, -1), (10, 1), (11, 1), (22, -1), (28, -1), (34, -1), (35, -1), (38, 1), (40, -1), (46, 1), (52, -1), (55, -1), (56, -1), (58, -1), (60, 1), (64, -1), (66, 1), (70, 1), (72, 1), (74, -1), (76, 1), (78, 1), (79, 1), (80, -1), (82, 1), (86, 1), (88, -1), (90, -1), (94, 1), (96, -1), (98, -1), (100, 1)], [(4, 1), (10, 1), (11, 1), (14, -1), (32, -1), (35, -1), (55, -1), (56, -1), (62, -1), (72, 1), (78, 1), (79, 1)]]), ([[(55, 2), (96, 1), (98, 1), (100, -2), (101, -1), (102, -1), (103, 1), (104, -1), (105, -1), (124, 1)], [(125, 1), (126, 1), (127, -1), (128, 1), (129, -1), (130, -1), (131, -1), (132, -1), (133, -1), (134, -1)], [(135, 1), (136, 1), (137, -1), (138, 1), (139, -1), (151, 1), (153, 1), (155, 1), (157, -1), (159, 1)], [(161, 1), (162, 1), (163, 1), (164, 1), (165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1)], [(171, -1)]], [[(1, 1), (2, -2), (5, -1), (9, -1), (13, 1), (17, 1), (21, -1), (25, -1), (37, 1), (45, 1), (48, -1), (49, 1), (52, 1), (57, 1), (61, 2), (69, 1), (73, -2), (81, 1), (85, -1), (93, -1), (98, 2)], [(1, 1), (2, -2), (5, -1), (9, -1), (13, 1), (17, 1), (18, 1), (21, -1), (22, 1), (24, 1), (25, -1), (28, 1), (30, 1), (34, 1), (36, -1), (40, 1), (42, -1), (46, -1), (48, -1), (52, 1), (54, 1), (58, 1), (60, -1), (61, 1), (64, 1), (66, -1), (70, -1), (72, -1), (73, -1), (76, -1), (78, -1), (82, -1), (98, 2)], [(0, 1), (2, -2), (4, -1), (5, -1), (10, -1), (17, 1), (20, 1), (22, 1), (28, 1), (34, 1), (38, -1), (40, 1), (46, -1), (52, 1), (56, 1), (58, 1), (61, 1), (64, 1), (66, -1), (70, -1), (72, -1), (73, -1), (76, -1), (78, -1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (94, -1), (96, 1), (98, 1), (100, -1)], [(4, -1), (5, -1), (14, 1), (17, 1), (61, 1), (62, 1), (72, -1), (73, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (32, -1), (35, -1), (55, -2), (79, -1), (83, -1), (89, -1), (96, -2), (98, -1), (100, 1)], [(101, 1), (102, 1), (103, -1), (104, 1), (105, 2), (124, -1), (125, -1), (126, -1), (127, 1), (128, -1)], [(129, 1), (130, 1), (131, 1), (132, 1), (133, 1), (134, 1), (135, -1), (136, -1), (137, 1), (138, -1)], [(139, 1), (151, -1), (153, -1), (155, -1), (157, 1), (159, -1), (161, -1), (162, -1), (163, -1), (164, -1)], [(165, 1), (166, -1), (167, -1), (168, -1), (169, -1), (170, 1), (171, 1)]], [[(1, 1), (2, 2), (5, -2), (9, 1), (17, -1), (21, 2), (29, -1), (35, -1), (45, -1), (55, -1), (57, -1), (61, -1), (65, -2), (69, 1), (71, 1), (73, 1), (77, 1), (89, 2), (91, -1), (98, -2)], [(1, -1), (2, 2), (9, 1), (13, -1), (21, 2), (25, 1), (35, -1), (36, 1), (37, -1), (40, -1), (42, 1), (45, -1), (46, 1), (48, 1), (49, -1), (52, -1), (54, -1), (55, -1), (57, -1), (58, -1), (60, 1), (61, -1), (64, -1), (69, -1), (71, 1), (89, 1), (91, -1), (98, -2)], [(1, -1), (2, 2), (4, 1), (6, -1), (10, 1), (12, 1), (18, -1), (21, 1), (22, -1), (24, -1), (28, -1), (30, -1), (34, -1), (35, -1), (36, 1), (40, -1), (42, 1), (46, 1), (48, 1), (52, -1), (54, -1), (55, -1), (58, -1), (60, 1), (64, -1), (66, 1), (70, 1), (71, 1), (72, 1), (76, 1), (78, 1), (82, 1), (88, -1), (89, 1), (90, -1), (91, -1), (94, 1), (96, -1), (98, -2)], [(4, 1), (10, 1), (14, -1), (20, -1), (21, 1), (22, -1), (26, 1), (28, -1), (34, -1), (35, -1), (38, 1), (40, -1), (44, 1), (46, 1), (55, -1), (56, -1), (68, 1), (71, 1), (72, 1), (78, 1), (80, -1), (86, 1), (88, -1), (89, 1), (90, -1), (91, -1), (94, 1), (96, -1), (98, -1), (100, 1)]]), ([[(21, 1), (32, 1), (33, -1), (34, -1), (35, -1), (36, -1), (37, 1), (55, 1), (75, 1), (76, 1)], [(77, -1), (78, 1), (80, -1), (81, -1), (82, -1), (85, 1), (87, -1), (88, 1), (125, 1), (126, 1)], [(127, -1), (128, 1), (130, -1), (131, -1), (132, -1), (135, 1), (137, -1), (138, 1), (151, 1), (153, 1)], [(157, -1), (159, 1), (162, 1), (163, 1), (165, -1), (166, 1), (168, 1), (171, -1)]], [[(2, -1), (3, -1), (11, 1), (19, 1), (43, 1), (47, -1), (55, 1), (63, 1), (75, -1), (79, -1), (85, -1), (87, 1), (91, -1), (93, -1), (98, 1), (99, 1)], [(2, -1), (3, -1), (9, -1), (11, 1), (13, 1), (19, 1), (25, -1), (42, -1), (46, -1), (47, -1), (49, 1), (54, 1), (57, 1), (58, 1), (61, 1), (63, 1), (73, -1), (81, 1), (87, 1), (98, 1)], [(2, -1), (3, -1), (4, -1), (6, 1), (11, 1), (12, -1), (19, 1), (28, 1), (40, 1), (46, -1), (47, -1), (54, 1), (58, 1), (60, -1), (63, 1), (64, 1), (70, -1), (72, -1), (74, 1), (76, -1), (87, 1), (88, 1), (94, -1), (96, 1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(55, -1), (96, -1), (105, 1), (129, 1), (133, 1), (136, -1), (139, 1), (161, -1), (167, -1), (169, -1)], [(170, 1)]], [[(10, 1), (32, -1), (44, -1), (78, 1), (89, 1)]])]) (SCChunkTree.leaf [([[(84, 1), (134, 1)]], [])])))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, 2), (33, -2), (35, -2), (55, 2), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1)], [(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1)], [(124, 1), (125, 1), (126, 1), (127, -1), (128, 1), (129, -1), (130, -1), (131, -1), (132, -1), (133, -1)], [(134, -1), (135, 1), (136, 1), (137, -1), (138, 1), (139, -1), (151, 1), (153, 1), (155, 1), (157, -1)], [(159, 1), (161, 1), (162, 1), (163, 1), (165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1)], [(171, -1)]], [[(2, -2), (3, 1), (19, -1), (27, 1), (39, 1), (55, 1), (63, 1), (69, 1), (73, -1), (79, -2), (81, 1), (85, -1), (93, -1), (97, -1), (98, 2), (99, 2)], [(1, 1), (2, -2), (9, -1), (13, 1), (21, -1), (25, -1), (37, 1), (45, 1), (49, 1), (57, 1), (61, 1), (69, 1), (73, -1), (81, 1), (85, -1), (93, -1), (97, -1), (98, 2)], [(1, 1), (2, -2), (9, -1), (13, 1), (21, -1), (22, 1), (24, 1), (25, -1), (28, 1), (30, 1), (34, 1), (36, -1), (37, 1), (40, 1), (42, -1), (46, -1), (48, -1), (52, 1), (54, 1), (58, 1), (60, -1), (64, 1), (66, -1), (70, -1), (72, -1), (76, -1), (78, -1), (98, 2)], [(0, 1), (2, -2), (4, -1), (6, 1), (10, -1), (22, 1), (28, 1), (34, 1), (38, -1), (40, 1), (46, -1), (52, 1), (56, 1), (58, 1), (60, -1), (64, 1), (66, -1), (70, -1), (72, -1), (74, 1), (76, -1), (78, -1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (94, -1), (96, 1), (98, 1), (100, -1)], [(4, -1), (44, 1), (52, 1), (62, 1), (72, -1), (82, -1)]]), ([[(21, 2), (33, -2), (35, -2), (55, -1), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1)], [(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1)], [(96, -2), (98, -2), (100, 2), (101, 2), (102, 2), (103, -2), (104, 2), (105, 2), (124, -1), (125, -1)], [(126, -1), (127, 1), (128, -1), (130, 1), (131, 1), (132, 1), (133, 1), (134, 1), (135, -1), (136, -1)], [(137, 1), (138, -1), (151, -1), (153, -1), (155, -1), (157, 1), (159, -1), (162, -1), (163, -1), (164, -1)], [(165, 1), (166, -1), (168, -1), (169, -1), (170, 1), (171, 1)]], [[(2, 1), (3, 1), (5, -3), (19, -1), (27, 1), (39, 1), (55, 1), (63, 1), (69, 1), (73, -1), (79, -2), (81, 1), (85, -1), (93, -1), (97, -1), (98, -1), (99, 2)], [(1, 1), (2, 1), (5, -3), (9, -1), (13, 1), (21, -1), (25, -1), (37, 1), (45, 1), (49, 1), (57, 1), (61, 1), (69, 1), (73, -1), (81, 1), (85, -1), (93, -1), (97, -1), (98, -1)], [(1, -1), (2, 1), (5, 1), (9, 1), (13, -1), (21, 1), (25, 1), (37, -1), (45, -1), (46, 1), (48, 1), (49, -1), (52, -1), (54, -1), (57, -1), (61, -1), (69, -1), (73, 1), (81, -1), (85, 1), (98, -1)], [(1, -1), (2, 1), (5, 1), (9, 1), (10, 1), (12, 1), (13, -1), (18, -1), (22, -1), (24, -1), (28, -1), (30, -1), (36, 1), (40, -1), (42, 1), (46, 1), (48, 1), (52, -1), (54, -1), (58, -1), (60, 1), (64, -1), (69, -1), (70, 1), (72, 1), (76, 1), (78, 1), (82, 1), (88, -1), (90, -1), (98, -1)], [(1, -1), (4, 1), (5, 1), (10, 1), (14, -1), (20, -1), (22, -1), (26, 1), (28, -1), (38, 1), (40, -1), (44, 1), (46, 1), (56, -1), (69, -1), (72, 1), (78, 1), (80, -1), (86, 1), (88, -1), (90, -1), (94, 1), (96, -1)]])]) (SCChunkTree.leaf [([[(55, 1), (96, 1), (98, 1), (102, -1), (103, 1), (104, -1), (105, -1), (124, 1), (125, 1), (127, -1)], [(129, -1), (131, -1), (133, -1), (134, -1), (135, 1), (136, 1), (137, -1), (138, 1), (139, -1), (155, 1)], [(157, -1), (159, 1), (161, 1), (164, 1), (165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1)], [(171, -1)]], [[(1, 1), (2, -1), (9, -1), (13, 1), (21, -1), (25, -1), (37, 1), (40, 1), (45, 1), (46, -1), (48, -1), (52, 1), (53, -1), (54, 1), (57, 1), (60, -1), (69, 1), (98, 1)], [(0, 1), (2, -1), (4, -1), (6, 1), (10, -1), (12, -1), (22, 1), (28, 1), (34, 1), (40, 1), (46, -1), (52, 1), (53, -1), (54, 1), (56, 1), (60, -1), (66, -1), (72, -1), (78, -1), (82, -1), (86, -1), (88, 1), (90, 1), (94, -1), (96, 1), (98, 1), (100, -1)], [(4, -1), (14, 1), (26, 1), (53, -1), (62, 1), (72, -1), (74, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(101, -1), (132, -1)]], []), ([[(133, -1)]], [])]) (SCChunkTree.leaf [([[(21, -1), (32, 1), (35, 1), (55, 2), (79, 1), (83, 1), (89, 1), (96, 2), (98, 1), (100, -1)], [(101, -1), (102, -1), (103, 1), (104, -1), (105, -2), (124, 1), (125, 1), (126, 1), (127, -1), (128, 1)], [(129, -1), (130, -1), (131, -1), (132, -1), (133, -1), (134, -1), (135, 1), (136, 2), (137, -1), (138, 1)], [(139, -1), (151, 1), (153, 1), (155, 1), (157, -1), (159, 1), (161, 1), (162, 1), (163, 1), (164, 1)], [(165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1), (171, -1)]], [[(1, -1), (2, -2), (5, 2), (9, -1), (17, 1), (21, -2), (29, 1), (35, 1), (45, 1), (55, 1), (57, 1), (61, 1), (65, 2), (69, -1), (71, -1), (73, -1), (77, -1), (89, -2), (91, 1), (98, 2)], [(1, 1), (2, -2), (9, -1), (13, 1), (21, -2), (25, -1), (35, 1), (36, -1), (37, 1), (40, 1), (42, -1), (45, 1), (46, -1), (48, -1), (49, 1), (52, 1), (54, 1), (55, 1), (57, 1), (58, 1), (60, -1), (61, 1), (64, 1), (69, 1), (71, -1), (89, -1), (91, 1), (98, 2)], [(1, 1), (2, -2), (4, -1), (6, 1), (10, -2), (12, -1), (18, 1), (22, 1), (24, 1), (28, 1), (30, 1), (34, 1), (35, 1), (36, -1), (40, 1), (42, -1), (46, -1), (48, -1), (52, 1), (54, 1), (55, 1), (58, 1), (60, -1), (64, 1), (66, -1), (70, -1), (71, -1), (72, -1), (76, -1), (78, -1), (82, -1), (88, 1), (89, -1), (90, 2), (91, 1), (94, -1), (96, 1), (98, 2)], [(4, -1), (10, -2), (14, 1), (20, 1), (22, 1), (26, -1), (28, 1), (34, 1), (35, 1), (38, -1), (40, 1), (44, -1), (46, -1), (55, 1), (56, 1), (68, -1), (71, -1), (72, -1), (78, -1), (80, 1), (86, -1), (88, 1), (89, -1), (90, 2), (91, 1), (94, -1), (96, 1), (98, 1), (100, -1)]])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(169, 1)]], [])]) (SCChunkTree.leaf [([[(55, 1), (100, -1), (101, -1), (103, 1), (104, -1), (125, 1), (126, 1), (127, -1), (128, 1), (130, -1)], [(132, -1), (135, 1), (137, -1), (151, 1), (153, 1), (157, -1), (159, 1), (162, 1), (163, 1), (165, -1)], [(166, 1)]], [[(2, -1), (13, 1), (25, -1), (30, 1), (36, -1), (40, 1), (42, -1), (46, -1), (49, 1), (54, 1), (58, 1), (60, -1), (64, 1), (70, -1), (77, 1), (98, 1)], [(26, -1), (38, -1), (40, 1), (62, 1), (77, 1), (80, 1), (94, -1)]])])) (SCChunkTree.node (SCChunkTree.leaf [([[(125, 1)]], [])]) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (33, -1), (35, -1), (79, -1), (81, -1), (83, -1), (86, 1), (89, -1), (96, -1), (105, 1)], [(131, -1)]], [[(3, -1), (57, 1), (63, 1), (87, 1), (89, 1), (91, -1)]])]) (SCChunkTree.leaf [([[(168, 1)]], [])]))))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, 2), (33, -2), (35, -2), (57, 2), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1)], [(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1)], [(96, -1), (98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 1), (151, -1), (153, 1)], [(155, -1), (157, 2), (159, -1), (161, 1), (162, 1), (163, -1), (164, 1), (165, -1), (166, 1), (167, -1)], [(168, 1), (169, -1), (170, -1), (171, 1), (174, -1), (175, -1)]], [[(2, -2), (3, 1), (5, -2), (8, 2), (14, -2), (19, -1), (20, 2), (26, -2), (27, 1), (32, 2), (38, -2), (39, 1), (44, 2), (55, 1), (56, 2), (62, -2), (63, 1), (68, 2), (69, 1), (73, -1), (74, -2), (79, -2), (80, 2), (81, 1), (85, -1), (86, -2), (92, 2), (93, -1), (97, -1), (98, -2), (99, 2)], [(1, 1), (2, -2), (5, -2), (8, 2), (9, -1), (13, 1), (14, -2), (20, 2), (21, -1), (25, -1), (26, -2), (32, 2), (37, 1), (38, -2), (44, 2), (45, 1), (49, 1), (56, 2), (57, 1), (61, 1), (62, -2), (68, 2), (69, 1), (73, -1), (74, -2), (80, 2), (81, 1), (85, -1), (86, -2), (92, 2), (93, -1), (97, -1), (98, -2)], [(2, -2), (8, 2), (14, -2), (20, 2), (24, -1), (26, -2), (30, 1), (32, 2), (36, -1), (38, -2), (42, 1), (44, 2), (56, 2), (62, -2), (68, 2), (74, -1), (80, 2), (86, -2), (98, -1)], [(0, -1), (6, 1), (12, -2), (14, -1), (18, 1), (24, -1), (30, 1), (32, 1), (34, 1), (36, -1), (40, -1), (42, 1), (44, 1), (46, 1), (48, -1), (52, -1), (54, 2), (56, 1), (58, 1), (60, -1), (62, -1), (64, -1), (66, 1), (68, 1), (70, 1), (76, -1), (80, -1), (82, 1), (86, -1), (88, -1), (94, 1), (100, -1)]])]) (SCChunkTree.leaf [([[(126, 1)]], []), ([[(153, 1)]], []), ([[(166, -1)]], []), ([[(127, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(55, 2), (96, 1), (98, 1), (100, -2), (101, -1), (102, -1), (103, 1), (104, -1), (105, -1), (124, 1)], [(125, 1), (126, 1), (127, -1), (128, 1), (129, -1), (130, -2), (131, -1), (132, -1), (133, -1), (134, -1)], [(135, 1), (136, 1), (137, -1), (138, 1), (139, -1), (151, 1), (153, 1), (155, 1), (157, -1), (159, 1)], [(161, 1), (162, 1), (163, 1), (164, 1), (165, -1), (166, 1), (167, 1), (168, 1), (169, 1), (170, -1)], [(171, -1)]], [[(1, 1), (2, -2), (5, -1), (9, -1), (13, 1), (17, 1), (21, -1), (25, -1), (37, 1), (45, 1), (48, -1), (49, 1), (52, 1), (57, 1), (61, 2), (69, 1), (73, -2), (81, 1), (85, -1), (93, -1), (98, 2)], [(1, 1), (2, -2), (5, -1), (9, -1), (13, 1), (17, 1), (18, 1), (21, -1), (22, 1), (24, 1), (25, -1), (28, 1), (30, 2), (34, 1), (36, -1), (40, 1), (42, -1), (46, -1), (48, -1), (52, 1), (54, 1), (58, 1), (60, -1), (64, 1), (66, -1), (70, -2), (72, -1), (73, -1), (76, -1), (78, -1), (82, -1), (98, 2)], [(0, 1), (2, -2), (4, -1), (5, -1), (10, -1), (17, 1), (20, 1), (22, 1), (28, 1), (30, 1), (34, 1), (38, -1), (40, 1), (46, -1), (52, 1), (56, 1), (58, 1), (64, 1), (66, -1), (70, -2), (72, -1), (73, -1), (76, -1), (78, -1), (80, 1), (82, -1), (86, -1), (88, 1), (90, 1), (94, -1), (96, 1), (98, 1), (100, -1)], [(4, -1), (5, -1), (14, 1), (17, 1), (30, 1), (62, 1), (70, -1), (72, -1), (73, -1)]])]) (SCChunkTree.leaf [([[(128, 1)]], []), ([[(151, 1)]], []), ([[(167, -1)]], [])]))) (SCChunkTree.node (SCChunkTree.node (SCChunkTree.leaf [([[(21, 2), (33, -2), (35, -2), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1), (79, -1), (80, -1)], [(81, -1), (82, -1), (83, -1), (84, -1), (85, 1), (86, 1), (87, -1), (88, 1), (89, -1), (96, -1)], [(98, -1), (100, 1), (101, 1), (102, 1), (103, -1), (104, 1), (105, 1), (161, 1)]], [[(3, 1), (5, -2), (19, -1), (27, 1), (55, 1), (61, 1), (63, 1), (69, 1), (73, -1), (79, -1), (81, 1), (85, -1), (93, -1), (97, -1), (99, 2)], [(1, 1), (5, -2), (9, -1), (13, 1), (25, -1), (37, 1), (49, 1), (57, 1), (61, 1), (65, -1), (69, 1), (73, -1), (81, 1), (85, -1), (89, 1), (93, -1), (97, -1)]])]) (SCChunkTree.leaf [([[(3, 1)]], [])])) (SCChunkTree.node (SCChunkTree.leaf [([[(3, 1), (21, 3), (33, -3), (35, -3), (55, -1), (57, 1), (74, 1), (75, 1), (76, 1), (77, -1)], [(78, 2), (79, -2), (80, -2), (81, -1), (82, -2), (83, -1), (84, -2), (85, 2), (86, 2), (87, -2)], [(88, 1), (89, -1), (96, -2), (98, -2), (100, 2), (101, 2), (102, 2), (103, -2), (104, 2), (105, 2)], [(124, -1), (126, -1), (127, 1), (128, -1), (129, 1), (131, 1), (133, 1), (135, -1), (151, -1), (155, -1)], [(157, 1), (159, -1), (163, -1), (167, -1), (169, -1), (171, 1), (174, -1)]], [[(3, 1), (5, -4), (8, 1), (14, -1), (16, -1), (19, -1), (20, 1), (26, -1), (31, 2), (32, 1), (33, 1), (38, -1), (39, 1), (44, 1), (55, 3), (56, 1), (62, -1), (68, 1), (74, -1), (79, -3), (80, 1), (81, 1), (84, 1), (85, -1), (86, -1), (92, 1), (93, -1), (97, -1), (98, -2), (99, 3)], [(3, 1), (5, -4), (8, 1), (13, 2), (14, -1), (16, -1), (19, -1), (20, 1), (21, -2), (25, -2), (26, -1), (32, 1), (33, 1), (37, 2), (38, -1), (39, -1), (43, 1), (44, 1), (45, 1), (49, 2), (56, 1), (57, 1), (61, 2), (62, -1), (68, 1), (69, 2), (73, -2), (74, -1), (79, 1), (80, 1), (81, 1), (84, 1), (85, -1), (86, -1), (87, -1), (91, -1), (92, 1), (93, -1), (97, -1), (98, -2), (99, 1)], [(1, -1), (8, 1), (9, 1), (14, -1), (16, -1), (20, 1), (26, -1), (32, 1), (33, 1), (38, -1), (39, -1), (43, 1), (44, 1), (45, -1), (56, 1), (57, -1), (62, -1), (68, 1), (74, -1), (79, 1), (80, 1), (81, -1), (84, 1), (85, 1), (86, -1), (87, -1), (92, 1), (93, 1), (97, 1), (98, -2)], [(1, -1), (8, 1), (9, 1), (12, 1), (14, -1), (16, -1), (18, 1), (20, 1), (22, -1), (25, -1), (26, -1), (28, -1), (30, 1), (32, 1), (33, 1), (34, -1), (38, -1), (39, -1), (40, -1), (42, 1), (43, 1), (44, 1), (52, -1), (58, -1), (60, 1), (62, -1), (64, -1), (66, 1), (68, 1), (69, 1), (72, 1), (73, -1), (74, -1), (78, 1), (79, 1), (80, 1), (84, 1), (87, -1), (88, -1), (93, 1), (98, -1)]]), ([[(3, -1), (21, -1), (33, 1), (35, 1), (39, 1), (55, -1), (57, 1), (75, -1), (80, 1), (82, 1)], [(84, 1), (86, -1), (87, 1), (88, -1), (89, 1), (125, -1), (130, 1), (132, 1), (134, 1), (136, -1)], [(137, 1), (138, -1), (139, 1), (151, -1), (155, -1), (157, 1), (159, -1), (163, -1), (167, -1), (169, -1)], [(171, 1), (175, -1)]], [[(3, -1), (8, 1), (14, -1), (16, 1), (19, 1), (20, 1), (26, -1), (27, -1), (32, 1), (33, -1), (38, -1), (43, 1), (44, 1), (49, -1), (56, 1), (61, -1), (62, -1), (63, -1), (67, 2), (68, 1), (74, -1), (75, -1), (79, 1), (80, 1), (84, -1), (86, -1), (87, -1), (91, 1), (92, 1), (93, 1), (98, -2), (99, -1)], [(1, -1), (8, 1), (9, 1), (10, 1), (13, -1), (14, -1), (16, 1), (18, -1), (20, 1), (24, -1), (26, -1), (30, -1), (32, 1), (33, -1), (38, -1), (44, 1), (46, 1), (54, -1), (56, 1), (62, -1), (67, 2), (68, 1), (70, 1), (74, -1), (76, 1), (80, 1), (82, 1), (84, -1), (86, -1), (90, -1), (92, 1), (98, -2)], [(0, -1), (4, 1), (10, 1), (12, -1), (14, -1), (16, 1), (22, 1), (24, -1), (33, -1), (34, 1), (36, -1), (46, 1), (48, -1), (58, 1), (60, -1), (62, -1), (67, 2), (70, 1), (82, 1), (84, -1), (94, 1), (96, -1)]])]) (SCChunkTree.node (SCChunkTree.leaf [([[(21, 1), (33, -1), (35, -1), (55, 1), (57, -1), (74, 1), (75, 1), (76, 1), (77, -1), (78, 1)], [(80, -1), (88, 1), (89, -1), (101, -1), (125, 1), (126, 1), (127, -1), (128, 1), (130, -1), (132, -1)], [(138, 1), (139, -1), (151, 1), (155, 1), (157, -1), (159, 1), (163, 1), (167, 1), (169, 1), (171, -1)]], [[(3, 1), (8, -1), (14, 1), (19, -1), (20, -1), (26, 1), (27, 1), (32, -1), (38, 1), (39, 1), (44, -1), (56, -1), (62, 1), (68, -1), (73, -1), (74, 1), (79, -1), (80, -1), (81, 1), (85, -1), (86, 1), (92, -1), (93, -1), (97, -1), (98, 2), (99, 1)], [(1, 1), (8, -1), (9, -1), (14, 1), (17, -1), (20, -1), (24, 1), (26, 1), (27, 1), (30, 1), (32, -1), (36, -1), (38, 1), (40, 1), (42, -1), (44, -1), (46, -1), (53, 1), (54, 1), (56, -1), (58, 1), (60, -1), (62, 1), (64, 1), (68, -1), (70, -1), (74, 1), (76, -1), (80, -1), (85, -1), (86, 1), (91, 1), (92, -1), (97, -1), (98, 2)]])]) (SCChunkTree.leaf [([[(5, 1)]], [])])))))))
def tree_q68_d204 : SpFarkasTree := (SpFarkasTree.branch 67 0 (SpFarkasTree.leaf 1 [(0, 1), (2, 1), (4, 1), (6, -1), (8, -1), (10, -1), (12, 1), (14, 1), (18, -1), (20, -1), (22, -1), (24, 1), (26, 1), (28, 1), (30, -1), (32, -1), (34, -1), (36, 1), (38, 1), (40, 1), (42, -1), (44, -1), (46, -1), (48, 1), (52, 1), (54, -1), (56, -1), (58, -1), (60, 1), (62, 1), (64, 1), (66, -1), (68, -1), (70, -1), (72, 1), (74, 1), (76, 1), (78, -1), (80, -1), (82, -1), (86, 1), (88, 1), (90, -1), (92, -1), (94, -1), (96, 1), (98, 1), (100, 1)] [(67, 16)] []) (SpFarkasTree.leaf 1 [(0, -1), (2, -1), (4, -1), (6, 1), (8, 1), (10, 1), (12, -1), (14, -1), (18, 1), (20, 1), (22, 1), (24, -1), (26, -1), (28, -1), (30, 1), (32, 1), (34, 1), (36, -1), (38, -1), (40, -1), (42, 1), (44, 1), (46, 1), (48, -1), (52, -1), (54, 1), (56, 1), (58, 1), (60, -1), (62, -1), (64, -1), (66, 1), (68, 1), (70, 1), (72, -1), (74, -1), (76, -1), (78, 1), (80, 1), (82, 1), (86, -1), (88, -1), (90, 1), (92, 1), (94, 1), (96, -1), (98, -1), (100, -1)] [] [(67, 16)]))
theorem target_q68_d204_certified :
    (∀ (coeffs : List Int), coeffs.length = G_q68_d204.length →
      l1Norm (vecSub (toDenseK 101 xi_q68_d204) (matVecLeftK 101 coeffs (G_q68_d204.map (toDenseK 101)))) ≥ 8) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q68_d204.length ∧
      l1Norm (vecSub (toDenseK 101 xi_q68_d204) (matVecLeftK 101 coeffs (G_q68_d204.map (toDenseK 101)))) = 8) ∧
    (∃ (coeffs : List Int), coeffs.length = G_q68_d204.length ∧
      vecSub (scaleVec 2 (toDenseK 101 xi_q68_d204)) (matVecLeftK 101 coeffs (G_q68_d204.map (toDenseK 101))) = zeroVec 101) ∧
    (∀ (z : List Int), z.length = H_q68_d204.length →
      ∃ (coeffs : List Int), coeffs.length = G_q68_d204.length ∧
        matVecLeftK 101 z (H_q68_d204.map (toDenseK 101)) =
        matVecLeftK 101 coeffs (G_q68_d204.map (toDenseK 101))) := by
  have hwH : HT_q68_d204.wellSized = true := by decide
  have hwG : GT_q68_d204.wellSized = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsc_ok : checkSCTree HT_q68_d204 sc_tree_q68_d204 GT_q68_d204 = true := by decide
    have hsc := checkSCTree_sound HT_q68_d204 hwH sc_tree_q68_d204 GT_q68_d204 hsc_ok
    have hft : checkSpTree 101 H_q68_d204 xi_q68_d204 7 tree_q68_d204 = true := by decide
    exact sp_gens_farkas_lower_bound 101 H_q68_d204 _ G_q68_d204 xi_q68_d204 7 tree_q68_d204 hsc hft
  · have hw := sp_witness_upper_bound_splitT 101 GT_q68_d204 hwG [[(28, 1), (30, 1), (32, 1), (34, -1), (35, 1), (36, -1), (37, 1), (55, 2), (57, 1), (74, -1)], [(76, 1), (78, 2), (79, 2), (80, -1), (82, -1), (83, 2), (84, 1), (86, -1), (87, -1), (88, -1)], [(89, 2), (96, 4), (98, 2), (100, 2), (101, 1), (102, -3), (103, 1), (105, -5), (124, 2), (125, 1)], [(129, -3), (130, 1), (131, -2), (133, -2), (134, -2), (135, 1), (136, 3), (137, -1), (138, 1), (139, -3)], [(151, -1), (153, 1), (155, 1), (161, 4), (163, -1), (164, 3), (165, -2), (166, 1), (167, 2), (168, 2)], [(169, 2), (170, -3), (171, -1), (174, -1), (175, -1)]] [[(2, -3), (3, -2), (5, 2), (8, 1), (11, 1), (14, -1), (15, -1), (19, 1), (20, 1), (26, -1), (27, -1), (31, -1), (32, 1), (35, 1), (38, -1), (39, 1), (43, 1), (44, 1), (51, 1), (56, 1), (62, -1), (63, 1), (68, 1), (74, -1), (75, -1), (80, 1), (86, -1), (87, 1), (91, -1), (92, 1), (97, 1), (98, 1), (99, -1)], [(2, -3), (3, -2), (5, 2), (8, 1), (9, 1), (11, 1), (13, 1), (14, -1), (20, 1), (21, 1), (26, -1), (32, 1), (35, 1), (37, -1), (38, -1), (44, 1), (45, -2), (49, 1), (56, 1), (61, 1), (62, -1), (68, 1), (69, -2), (73, -2), (74, -1), (80, 1), (85, -1), (86, -1), (92, 1), (97, 1), (98, 1), (99, -2)], [(1, 3), (2, -3), (5, -1), (8, 1), (9, -1), (11, 1), (13, 1), (14, -1), (17, -1), (20, 1), (21, -3), (25, -1), (26, -1), (29, -1), (32, 1), (35, 1), (37, 2), (38, -1), (41, 1), (44, 1), (45, 2), (46, -1), (48, -2), (52, 2), (53, -1), (54, 1), (56, 1), (57, 2), (61, -1), (62, -1), (65, -1), (68, 1), (69, 3), (74, -1), (77, -1), (80, 1), (86, -1), (89, -1), (92, 1), (98, 1)], [(0, 3), (2, -3), (4, -1), (5, -1), (6, 1), (8, 1), (10, -3), (11, 1), (12, -1), (14, -1), (17, -1), (18, 2), (20, 1), (22, 2), (26, -1), (28, 2), (29, -1), (30, -1), (32, 1), (34, 3), (35, 1), (38, -1), (41, 1), (44, 1), (46, -1), (48, -2), (52, 2), (53, -1), (54, 1), (56, 1), (62, -1), (65, -1), (66, -3), (68, 1), (70, 1), (72, -2), (74, -1), (77, -1), (78, -2), (80, 1), (82, -2), (86, -1), (88, 1), (89, -1), (90, 3), (92, 1), (94, -1), (96, 1), (98, 1), (100, -3)], [(0, -1), (2, 1), (4, -1), (5, -1), (6, 1), (10, -3), (11, 1), (12, -1), (14, 2), (17, -1), (18, 1), (20, -1), (22, 2), (24, -1), (26, 1), (29, -1), (32, 3), (34, 1), (35, 1), (36, -1), (38, 1), (40, -1), (41, 1), (42, 1), (44, -2), (46, 1), (48, -1), (52, -1), (53, -1), (54, 1), (56, 2), (58, 1), (62, 1), (65, -1), (66, 1), (68, -3), (70, 1), (72, -2), (76, -1), (77, -1), (78, -2), (82, 1), (88, -1), (89, -1), (90, 3), (92, -1), (96, -1), (100, -1)]] rem_q68_d204 xi_q68_d204 (by decide) (by decide) (by decide)
    have hl : l1Pairs rem_q68_d204 = 8 := by decide
    rw [hl] at hw
    exact hw
  · exact sp_two_xi_in_span_splitT 101 GT_q68_d204 hwG [[(21, -2), (28, 2), (30, 2), (32, 2), (33, 2), (34, -2), (35, 4), (36, -2), (37, 2), (55, 2)], [(57, 1), (74, -3), (75, -1), (76, 1), (78, 2), (79, 5), (80, -2), (81, 2), (82, -1), (83, 4)], [(84, 3), (85, -1), (86, -4), (88, -2), (89, 5), (96, 8), (98, 4), (100, 4), (101, 2), (102, -6)], [(103, 2), (105, -10), (124, 3), (125, 1), (126, -1), (128, -2), (129, -5), (130, 2), (131, -2), (132, 1)], [(133, -4), (134, -3), (135, 1), (136, 4), (138, 2), (139, -5), (151, -3), (155, 2), (159, -1), (161, 6)], [(162, -1), (163, -2), (164, 4), (165, -2), (166, 1), (167, 4), (168, 3), (169, 3), (170, -5), (171, -1)], [(174, -1), (175, -1)]] [[(2, -2), (3, -2), (5, 4), (7, -2), (11, 2), (15, -2), (19, 2), (27, -2), (31, -4), (35, 2), (39, 2), (43, 2), (51, 2), (55, -2), (63, 2), (75, -2), (79, 2), (87, 2), (91, -2), (98, 2), (99, -4)], [(2, -3), (3, -5), (5, 4), (8, 1), (11, 2), (14, -1), (19, 2), (20, 1), (26, -1), (32, 1), (35, 2), (38, -1), (43, 4), (44, 1), (45, -4), (49, 1), (51, 1), (56, 1), (57, -2), (61, 2), (62, -1), (63, -3), (68, 1), (69, -5), (73, -2), (74, -1), (75, -2), (79, 4), (80, 1), (85, -1), (86, -1), (91, 2), (92, 1), (93, 1), (97, 3), (98, 1), (99, -5)], [(1, -5), (2, -3), (5, 8), (8, 1), (9, -2), (11, 2), (14, -1), (17, -2), (20, 1), (21, -4), (25, 1), (26, -1), (29, -2), (32, 1), (35, 2), (37, 3), (38, -1), (44, 1), (45, 4), (49, -1), (53, -2), (56, 1), (57, 2), (61, -2), (62, -1), (65, 8), (68, 1), (69, -5), (73, 2), (74, -1), (77, -4), (80, 1), (85, 1), (86, -1), (89, -2), (92, 1), (93, 1), (97, -3), (98, 1)], [(1, 5), (2, -3), (5, -2), (8, 1), (9, -2), (11, 2), (14, -1), (17, -2), (20, 1), (21, -4), (24, -1), (25, -1), (26, -1), (28, 2), (29, -2), (30, -2), (32, 1), (34, 5), (35, 2), (36, 2), (37, 3), (38, -1), (41, 2), (42, 1), (44, 1), (45, 4), (46, -1), (48, -3), (52, 3), (53, -2), (54, 1), (56, 1), (58, -1), (62, -1), (64, -2), (65, -2), (66, -5), (68, 1), (70, 2), (72, -2), (74, -1), (76, 1), (77, -2), (80, 1), (86, -1), (89, -2), (92, 1), (98, 1)], [(0, -1), (2, 3), (4, -2), (5, -2), (6, 1), (8, 1), (10, -4), (11, 2), (12, -1), (14, -1), (17, -2), (18, 1), (22, 4), (24, -1), (26, -1), (28, 2), (29, -2), (30, 1), (32, 1), (34, 5), (35, 2), (36, -1), (38, -1), (41, 2), (42, 1), (44, 1), (46, -1), (48, -1), (52, 3), (53, -2), (54, 1), (56, 3), (58, -1), (60, -1), (62, -1), (64, -2), (65, -2), (66, 1), (68, -5), (70, 2), (72, -2), (76, 1), (77, -2), (78, -4), (80, 1), (82, -3), (86, -3), (88, 1), (89, -2), (90, 4), (92, -2), (96, 2), (98, 4), (100, -5)], [(0, -1), (2, 2), (4, -1), (5, -2), (6, 1), (10, 1), (11, 2), (12, -1), (14, 2), (17, -2), (18, 1), (20, -2), (22, 1), (24, -1), (26, 2), (28, -1), (29, -2), (30, 1), (34, 1), (35, 2), (36, -1), (38, 2), (40, -1), (41, 2), (42, 1), (46, 1), (48, -1), (52, -1), (53, -2), (54, 1), (56, -2), (58, 1), (60, -1), (64, -1), (65, -2), (66, 1), (68, -2), (70, 1), (72, -1), (76, -1), (77, -2), (78, 1), (82, 1), (88, -1), (89, -2), (90, 1), (92, -2), (94, 1), (96, -1), (100, -1)]] xi_q68_d204 (by decide)
  · have hsu_ok : checkSCTree GT_q68_d204 su_tree_q68_d204 HT_q68_d204 = true := by decide
    have hsu := checkSCTree_sound GT_q68_d204 hwG su_tree_q68_d204 HT_q68_d204 hsu_ok
    exact checkSparseGens_basis_sound 101 G_q68_d204 _ H_q68_d204 hsu

/-! =========================================================================
    PART 6: Base All-Quantified Obstructions, Shioda B_q/D_q & xi_44 Lifts
    ========================================================================= -/

theorem base_algebraic_q44_lb7 :
    ∀ coeffs : List Int, l1Norm (vecSub (toDenseK 21 xi_q44_d44) (matVecLeftK 21 coeffs (G_q44_d44.map (toDenseK 21)))) ≥ 7 :=
  checkBaseChi4T1_sound 21 22 xi_q44_d44 G_q44_d44 (by decide)

theorem base_algebraic_q52_lb7 :
    ∀ coeffs : List Int, l1Norm (vecSub (toDenseK 25 xi_q52_d52) (matVecLeftK 25 coeffs (G_q52_d52.map (toDenseK 25)))) ≥ 7 :=
  checkBaseChi4T1_sound 25 26 xi_q52_d52 G_q52_d52 (by decide)

theorem base_algebraic_q51_lb10 :
    ∀ coeffs : List Int, l1Norm (vecSub (toDenseK 25 xi_q51_d51) (matVecLeftK 25 coeffs (G_q51_d51.map (toDenseK 25)))) ≥ 10 :=
  checkBaseChi3Par_sound 25 xi_q51_d51 G_q51_d51 (by decide)

theorem base_algebraic_q68_lb8 :
    ∀ coeffs : List Int, l1Norm (vecSub (toDenseK 33 xi_q68_d68) (matVecLeftK 33 coeffs (G_q68_d68.map (toDenseK 33)))) ≥ 8 :=
  checkBaseChi4Mod16_sound 33 xi_q68_d68 G_q68_d68 (by decide)

theorem shioda_in_B_base_all_verified :
    checkInBHalfSp 44 [1, 3, 5, 7, 9, 13, 15, 17, 19, 21] xi_q44_d44 = true ∧
    checkInBHalfSp 51 [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 19, 20, 22, 23, 25] xi_q51_d51 = true ∧
    checkInBHalfSp 52 [1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25] xi_q52_d52 = true ∧
    checkInBHalfSp 68 [1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33] xi_q68_d68 = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩

theorem xi44_lift_consistency_verified :
    xi_q44_d44 = liftPairsSimple 1 xi44_base_sp ∧
    xi_q44_d88 = liftPairsSimple 2 xi44_base_sp ∧
    xi_q44_d132 = liftPairsSimple 3 xi44_base_sp ∧
    xi_q44_d176 = liftPairsSimple 4 xi44_base_sp ∧
    xi_q44_d220 = liftPairsSimple 5 xi44_base_sp := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end HodgeSixfold44Certified
