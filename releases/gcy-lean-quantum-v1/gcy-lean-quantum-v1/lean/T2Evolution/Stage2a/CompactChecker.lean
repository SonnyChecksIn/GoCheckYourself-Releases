import Init
-- Sonny. Exact dense checks; every list shape and entry bound is checked.
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace T2Compact
abbrev Mat := List (List Int)
abbrev Entry := Nat × Nat
def Shape (n : Nat) (a : Mat) : Prop := a.length = n ∧ ∀ r ∈ a, r.length = n
def checkShape (n : Nat) (a : Mat) : Bool :=
  decide (a.length = n) && a.all (fun r => decide (r.length = n))
theorem shape_sound (n : Nat) (a : Mat) (h : checkShape n a = true) : Shape n a := by
  simpa [checkShape, Shape, Bool.and_eq_true, List.all_eq_true] using h
def entry (a : Mat) (i j : Nat) : Int := (a.getD i []).getD j 0
def dot (n : Nat) (a b : Mat) (i j : Nat) : Int :=
  ((List.range n).map (fun k => entry a i k * entry b k j)).foldl (fun s t => s + t) 0
def residual (d z : Int) : Bool := decide (0 ≤ z ∧ z < d)
theorem residual_sound (d z : Int) (h : residual d z = true) : 0 ≤ z ∧ z < d := by
  exact of_decide_eq_true h
def checkInitial (n : Nat) (q d : Int) (a m : Mat) (es : List Entry) : Bool :=
  checkShape n a && (checkShape n m && (decide (0 < q ∧ 0 < d) &&
    es.all (fun e => decide (e.1 < n ∧ e.2 < n) && residual d (q * entry a e.1 e.2 - d * entry m e.1 e.2))))
def checkSquare (n : Nat) (q : Int) (a b : Mat) (es : List Entry) : Bool :=
  checkShape n a && (checkShape n b && (decide (0 < q) &&
    es.all (fun e => decide (e.1 < n ∧ e.2 < n) && residual q (dot n a a e.1 e.2 - q * entry b e.1 e.2))))
def checkTaylor (n : Nat) (c next current : Mat) (a : Int) (es : List Entry) : Bool :=
  checkShape n c && (checkShape n next && (checkShape n current &&
    es.all (fun e => decide (e.1 < n ∧ e.2 < n) &&
      decide (entry current e.1 e.2 = dot n c next e.1 e.2 + if e.1 = e.2 then a else 0))))
theorem initial_sound (n : Nat) (q d : Int) (a m : Mat) (es : List Entry)
    (h : checkInitial n q d a m es = true) :
    Shape n a ∧ (Shape n m ∧ ((0 < q ∧ 0 < d) ∧ ∀ e ∈ es,
      (e.1 < n ∧ e.2 < n) ∧ (0 ≤ q * entry a e.1 e.2 - d * entry m e.1 e.2 ∧
       q * entry a e.1 e.2 - d * entry m e.1 e.2 < d))) := by
  simpa [checkInitial, checkShape, Shape, residual, Bool.and_eq_true, List.all_eq_true] using h
theorem square_sound (n : Nat) (q : Int) (a b : Mat) (es : List Entry)
    (h : checkSquare n q a b es = true) :
    Shape n a ∧ (Shape n b ∧ (0 < q ∧ ∀ e ∈ es,
      (e.1 < n ∧ e.2 < n) ∧ (0 ≤ dot n a a e.1 e.2 - q * entry b e.1 e.2 ∧
       dot n a a e.1 e.2 - q * entry b e.1 e.2 < q))) := by
  simpa [checkSquare, checkShape, Shape, residual, Bool.and_eq_true, List.all_eq_true] using h
theorem taylor_sound (n : Nat) (c next current : Mat) (a : Int) (es : List Entry)
    (h : checkTaylor n c next current a es = true) :
    Shape n c ∧ (Shape n next ∧ (Shape n current ∧ ∀ e ∈ es,
      (e.1 < n ∧ e.2 < n) ∧ (entry current e.1 e.2 = dot n c next e.1 e.2 + if e.1 = e.2 then a else 0))) := by
  simpa [checkTaylor, checkShape, Shape, Bool.and_eq_true, List.all_eq_true] using h
abbrev HeaderOK (version dimension source receiver horizon rate degree scale squares : Nat) (q : Int)
    (cases : List String) : Prop :=
  version = 1 ∧ dimension = 32 ∧ source = 0 ∧ receiver = 12 ∧ horizon = 50 ∧
  rate = 1 ∧ degree = 20 ∧ scale = 1024 ∧ squares = 10 ∧
  q = 1329227995784915872903807060280344576 ∧ cases = ["intact", "deleted"]
def checkHeader (v n s r t g d scale j : Nat) (q : Int) (cases : List String) : Bool :=
  decide (HeaderOK v n s r t g d scale j q cases)
theorem header_sound (v n s r t g d scale j : Nat) (q : Int) (cases : List String)
    (h : checkHeader v n s r t g d scale j q cases = true) :
    HeaderOK v n s r t g d scale j q cases := of_decide_eq_true h
#check @shape_sound
#print axioms shape_sound
#check @residual_sound
#print axioms residual_sound
#check @initial_sound
#print axioms initial_sound
#check @square_sound
#print axioms square_sound
#check @taylor_sound
#print axioms taylor_sound
#check @header_sound
#print axioms header_sound
end T2Compact
