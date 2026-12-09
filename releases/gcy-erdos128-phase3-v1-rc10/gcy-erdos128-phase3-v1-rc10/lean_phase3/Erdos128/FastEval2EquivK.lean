module

public import Erdos128.FastEval2Equiv

@[expose] public section

namespace Erdos128

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-!
# Algebraic Equivalence for `evalK1Fast`, `evalK2Fast`, and `evalHostFast4`
-/

/- ========================================================================= -/
/- 1. Shared Combinatorial, `perm2Code*`, and `fastLocSingle` Bridges        -/
/- ========================================================================= -/

theorem fastLocSingle_eq_subsetsQ (l : FastLoc) (q : QMat) (hq : LocQValid l q)
    (g8 : Fin 8 → Fin 8 → Bool) (roots rem1 : List (Fin 8)) :
    fastLocSingle l g8 roots rem1 =
      if (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta l.name).1 == l.typeCode) = true then
        let r0 := nthDef ⟨0, by decide⟩ roots 0
        let r1 := if (specMeta l.name).1 == 1 then r0 else nthDef ⟨0, by decide⟩ roots 1
        let mult := Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a)) * factNat l.a * factNat l.a)
        sumList (subsetsWithRem (specMeta l.name).2.1 rem1) (fun (ds, rem2) =>
          let gsum := fastRoleGapSum l.name g8 r0 r1 ds
          Int.ofNat l.weight * gsum * mult *
            sumList (subsetsWithRem l.a rem2) (fun (y, rem3) =>
              sumList (subsetsWithRem l.a rem3) (fun (z, _) =>
                qGetSym q
                  (l.fam (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) ((specMeta l.name).1 + l.a)))
                  (l.fam (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ z) ((specMeta l.name).1 + l.a))))))
      else 0 := by
  have hspec := hq.2.choose_spec
  have hfam_lt : ∀ cy, l.fam cy < 256 := fun cy => Nat.lt_of_lt_of_le (hspec.2.1 cy) hspec.1
  dsimp only [fastLocSingle]
  by_cases htc : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta l.name).1 == l.typeCode) = true
  · have htc' : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta l.name).fst == l.typeCode) = true := htc
    simp only [htc', ↓reduceIte]
    apply sumList_congr
    intro dr _
    rcases dr with ⟨ds, rem2⟩
    dsimp only
    by_cases hg : (fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
         else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = true
    · have hg0 : fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
          (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
           else nthDef ⟨0, by decide⟩ roots 1) ds = 0 := beq_iff_eq.mp hg
      simp only [hg0, beq_self_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul]
    · have hgf : (fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
          (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
           else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      rw [buildLocPairTrie_eval l g8 roots rem2 hfam_lt]
      congr 1
      apply sumList_congr
      intro yr _
      apply sumList_congr
      intro zr _
      exact locQValid_getSym l q hq _ _ (hspec.2.1 _) (hspec.2.1 _)
  · have htcf : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta l.name).1 == l.typeCode) = false :=
      Bool.eq_false_iff.mpr htc
    simp only [htcf, Bool.false_eq_true, ↓reduceIte]

theorem fastConsSingle_eq_no_ite (c : FastCons) (g8 : Fin 8 → Fin 8 → Bool)
    (roots rem1 : List (Fin 8)) :
    fastConsSingle c g8 roots rem1 =
      if (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta c.name).1 == c.typeCode) = true then
        let r0 := nthDef ⟨0, by decide⟩ roots 0
        let r1 := if (specMeta c.name).1 == 1 then r0 else nthDef ⟨0, by decide⟩ roots 1
        let mult := Int.ofNat (factNat (8 - ((specMeta c.name).1 + (specMeta c.name).2.1 + c.a)) * factNat c.a)
        sumList (subsetsWithRem (specMeta c.name).2.1 rem1) (fun (ds, rem2) =>
          let gsum := fastRoleGapSum c.name g8 r0 r1 ds
          Int.ofNat c.weight * gsum * mult *
            sumList (subsetsWithRem c.a rem2) (fun (y, _) =>
              Int.ofNat (c.lam (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) ((specMeta c.name).1 + c.a)))))
      else 0 := by
  dsimp only [fastConsSingle]
  by_cases htc : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta c.name).1 == c.typeCode) = true
  · simp only [htc, ↓reduceIte]
    apply sumList_congr
    intro dr _
    rcases dr with ⟨ds, rem2⟩
    dsimp only
    by_cases hg : (fastRoleGapSum c.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta c.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
         else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = true
    · have hg0 : fastRoleGapSum c.name g8 (nthDef ⟨0, by decide⟩ roots 0)
          (if ((specMeta c.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
           else nthDef ⟨0, by decide⟩ roots 1) ds = 0 := beq_iff_eq.mp hg
      simp only [hg0, beq_self_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul]
    · have hgf : (fastRoleGapSum c.name g8 (nthDef ⟨0, by decide⟩ roots 0)
          (if ((specMeta c.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
           else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
  · have htcf : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta c.name).1 == c.typeCode) = false :=
      Bool.eq_false_iff.mpr htc
    simp only [htcf, Bool.false_eq_true, ↓reduceIte]

theorem inducedCodeLen_k1_2_eq (code : Nat) (r0 y0 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, y0] 2 =
      (if gMatFn code r0.val y0.val then 1 else 0) :=
  inducedCodeLen_2_eq code r0 y0

theorem inducedCodeLen_k1_7_eq (code : Nat) (r0 v1 v2 v3 v4 v5 v6 : Fin 8) :
    sigKey 1 7 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, v1, v2, v3, v4, v5, v6] 7) =
      sigKey1_7 (gMatFn code) r0.val v1.val v2.val v3.val v4.val v5.val v6.val :=
  sigKey_1_7_eq code r0 v1 v2 v3 v4 v5 v6

theorem sumList_subsetsWithRem_4_7_eq_3_7 (rem : List (Fin 8)) (hlen : rem.length = 7)
    (fn : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 4 rem) (fun (ds, ys) =>
      match ds, ys with
      | [x0, x1, x2, x3], [u, v, w] => fn u.val v.val w.val x0.val x1.val x2.val x3.val
      | _, _ => 0) = sumSubs3_7 (rem.map Fin.val) fn := by
  rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨h, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs3_7]; omega

theorem sumList_subsetsWithRem_3_6_single (r6 : List (Fin 8)) (hlen : r6.length = 6)
    (h : Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 3 r6) (fun (y, _) =>
      match y with
      | [y0, y1, y2] => h y0.val y1.val y2.val
      | _ => 0) =
      sumUnord3_6 (r6.map Fin.val) (fun y0 y1 y2 z0 z1 z2 => h y0 y1 y2 + h z0 z1 z2) := by
  rcases r6 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumUnord3_6]; omega

theorem sumList_subsetsWithRem_3_6_double (r6 : List (Fin 8)) (hlen : r6.length = 6)
    (q : Nat → Nat → Int) (hq_symm : ∀ a b, q a b = q b a)
    (f : Nat → Nat → Nat → Nat) :
    sumList (subsetsWithRem 3 r6) (fun (y, rem3) =>
      sumList (subsetsWithRem 3 rem3) (fun (z, _) =>
        match y, z with
        | [y0, y1, y2], [z0, z1, z2] => q (f y0.val y1.val y2.val) (f z0.val z1.val z2.val)
        | _, _ => 0)) =
      2 * sumUnord3_6 (r6.map Fin.val) (fun y0 y1 y2 z0 z1 z2 =>
        q (f y0 y1 y2) (f z0 z1 z2)) := by
  rcases r6 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumUnord3_6]
  rw [hq_symm (f d.val e.val g.val) (f a.val b.val c.val),
      hq_symm (f c.val e.val g.val) (f a.val b.val d.val),
      hq_symm (f c.val d.val g.val) (f a.val b.val e.val),
      hq_symm (f c.val d.val e.val) (f a.val b.val g.val),
      hq_symm (f b.val e.val g.val) (f a.val c.val d.val),
      hq_symm (f b.val d.val g.val) (f a.val c.val e.val),
      hq_symm (f b.val d.val e.val) (f a.val c.val g.val),
      hq_symm (f b.val c.val g.val) (f a.val d.val e.val),
      hq_symm (f b.val c.val e.val) (f a.val d.val g.val),
      hq_symm (f b.val c.val d.val) (f a.val e.val g.val)]
  omega

theorem sumList_subsetsWithRem_1_3_double (r3 : List (Fin 8)) (hlen : r3.length = 3)
    (q : Nat → Nat → Int) (hq_symm : ∀ a b, q a b = q b a) (f : Nat → Nat) :
    sumList (subsetsWithRem 1 r3) (fun (y, rem2) =>
      sumList (subsetsWithRem 1 rem2) (fun (z, _) =>
        match y, z with
        | [y0], [z0] => q (f y0.val) (f z0.val)
        | _, _ => 0)) =
      match r3.map Fin.val with
      | [u, v, w] => 2 * (q (f u) (f v) + q (f u) (f w) + q (f v) (f w))
      | _ => 0 := by
  rcases r3 with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList]
  rw [hq_symm (f v.val) (f u.val), hq_symm (f w.val) (f u.val), hq_symm (f w.val) (f v.val)]
  rw [show (2 : Int) * (q (f u.val) (f v.val) + q (f u.val) (f w.val) + q (f v.val) (f w.val)) =
      (q (f u.val) (f v.val) + q (f u.val) (f w.val) + q (f v.val) (f w.val)) +
      (q (f u.val) (f v.val) + q (f u.val) (f w.val) + q (f v.val) (f w.val)) by omega]
  omega

theorem sumSubs1_7_add (s : List Nat) (f g : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumSubs1_7 s f + sumSubs1_7 s g =
      sumSubs1_7 s (fun a b c d e x h => f a b c d e x h + g a b c d e x h) := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | ⟨h, _ | _⟩⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs1_7]; omega

/- ========================================================================= -/
/- 2. Section 6: `evalK1Fast` Equivalence                                    -/
/- ========================================================================= -/

theorem consK1_0_4_eq (code : Nat) (r0 : Fin 8) :
    let rem7 := (List.finRange 8).erase r0
    let g := gMatFn code
    let wC : Int := 1000000000000000000000000
    fastConsSingle cert0253Cons[0] (hostAdj8 code) [r0] rem7 +
      fastConsSingle cert0253Cons[4] (hostAdj8 code) [r0] rem7 =
    wC * sumSubs1_7 (rem7.map Fin.val) (fun x0 v1 v2 v3 v4 v5 v6 =>
      let gv := gapD1 false g r0.val r0.val x0
      let r6 := [v1, v2, v3, v4, v5, v6]
      let c0s := sumUnord3_6 r6 (fun y0 y1 y2 z0 z1 z2 =>
        Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val y0 y1 y2)) +
        Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val z0 z1 z2)))
      let c4s := Int.ofNat ((consLamBST_1_7.find? (sigKey1_7 g r0.val v1 v2 v3 v4 v5 v6)).getD 0)
      gv * (36 * c0s + 720 * c4s)) := by
  intro rem7 g wC
  have hrem7 : rem7.length = 7 := by
    rw [List.length_erase_of_mem (List.mem_finRange r0), List.length_finRange]
  have hrem7_nod : rem7.Nodup := (List.nodup_finRange 8).erase r0
  have h0 : fastConsSingle cert0253Cons[0] (hostAdj8 code) [r0] rem7 =
      wC * sumSubs1_7 (rem7.map Fin.val) (fun x0 v1 v2 v3 v4 v5 v6 =>
        gapD1 false g r0.val r0.val x0 * (36 * sumUnord3_6 [v1, v2, v3, v4, v5, v6] (fun y0 y1 y2 z0 z1 z2 =>
          Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val y0 y1 y2)) +
          Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val z0 z1 z2))))) := by
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0] (specMeta cert0253Cons[0].name).1 ==
        cert0253Cons[0].typeCode) = true := rfl
    simp only [htc, ↓reduceIte]
    have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Cons[0].name).1 + (specMeta cert0253Cons[0].name).2.1 +
        cert0253Cons[0].a)) * factNat cert0253Cons[0].a) = 36 := rfl
    have hw : Int.ofNat cert0253Cons[0].weight = wC := rfl
    have hk1 : ((specMeta cert0253Cons[0].name).1 == 1) = true := rfl
    simp only [hmult, hw, hk1, ↓reduceIte]
    rw [← sumList_subsetsWithRem_1_7 rem7 hrem7]
    have hmid0 :
        sumList (subsetsWithRem (specMeta cert0253Cons[0].name).2.1 rem7) (fun x =>
          wC * fastRoleGapSum cert0253Cons[0].name (hostAdj8 code) (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0] 0) x.1 * (36 : Int) *
            sumList (subsetsWithRem cert0253Cons[0].a x.2) (fun x =>
              Int.ofNat (cert0253Cons[0].lam
                (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x.1)
                  ((specMeta cert0253Cons[0].name).1 + cert0253Cons[0].a))))) =
        sumList (subsetsWithRem 1 rem7) (fun x =>
          wC * match x with
          | (ds, r6) => match ds, r6 with
            | [x0], [v1, v2, v3, v4, v5, v6] =>
              gapD1 false g r0.val r0.val x0.val * (36 * sumUnord3_6 [v1.val, v2.val, v3.val, v4.val, v5.val, v6.val] (fun y0 y1 y2 z0 z1 z2 =>
                Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val y0 y1 y2)) +
                Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val z0 z1 z2))))
            | _, _ => 0) := by
      apply sumList_congr
      intro dr hdr
      have hsp := subsetsWithRem_spec 1 rem7 hrem7_nod dr hdr
      rcases dr with ⟨ds, r6⟩
      rcases ds with _ | ⟨x0, _ | _⟩ <;> simp at hsp
      have hr6_len : r6.length = 6 := by
        have hl := hsp.2.length_eq
        rw [hrem7] at hl
        simp at hl; omega
      rcases r6 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hr6_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum cert0253Cons[0].name (hostAdj8 code) r0 r0 [x0] =
          gapD1 false g r0.val r0.val x0.val := gapD1_Vdeg_eq code r0 x0
      have hys : sumList (subsetsWithRem cert0253Cons[0].a [v1, v2, v3, v4, v5, v6]) (fun y =>
          Int.ofNat (cert0253Cons[0].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ y.1)
            ((specMeta cert0253Cons[0].name).1 + cert0253Cons[0].a)))) =
          sumUnord3_6 [v1.val, v2.val, v3.val, v4.val, v5.val, v6.val] (fun y0 y1 y2 z0 z1 z2 =>
            Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val y0 y1 y2)) +
            Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val z0 z1 z2))) := by
        have ha0 : cert0253Cons[0].a = 3 := rfl
        rw [ha0]
        have hsub := sumList_subsetsWithRem_3_6_single [v1, v2, v3, v4, v5, v6] rfl
          (fun y0 y1 y2 => Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0.val y0 y1 y2)))
        dsimp only [List.map] at hsub
        rw [← hsub]
        apply sumList_congr
        intro yr hyr
        have hsp3 := subsetsWithRem_spec 3 [v1, v2, v3, v4, v5, v6] hsp.1 yr hyr
        rcases yr with ⟨y, _⟩
        rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hsp3
        dsimp only
        change Int.ofNat (consLamTree_0.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, y0, y1, y2] 4 >>> 0)) = _
        rw [Nat.shiftRight_zero, inducedCodeLen_k1_4_eq code r0 y0 y1 y2]
      rw [hgap, hys]
      dsimp only [g]
      simp only [Int.mul_assoc]
    rw [hmid0, ← sumList_smul]
    rfl
  have h4 : fastConsSingle cert0253Cons[4] (hostAdj8 code) [r0] rem7 =
      wC * sumSubs1_7 (rem7.map Fin.val) (fun x0 v1 v2 v3 v4 v5 v6 =>
        gapD1 false g r0.val r0.val x0 * (720 * Int.ofNat ((consLamBST_1_7.find? (sigKey1_7 g r0.val v1 v2 v3 v4 v5 v6)).getD 0))) := by
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0] (specMeta cert0253Cons[4].name).1 ==
        cert0253Cons[4].typeCode) = true := rfl
    simp only [htc, ↓reduceIte]
    have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Cons[4].name).1 + (specMeta cert0253Cons[4].name).2.1 +
        cert0253Cons[4].a)) * factNat cert0253Cons[4].a) = 720 := rfl
    have hw : Int.ofNat cert0253Cons[4].weight = wC := rfl
    have hk1 : ((specMeta cert0253Cons[4].name).1 == 1) = true := rfl
    simp only [hmult, hw, hk1, ↓reduceIte]
    rw [← sumList_subsetsWithRem_1_7 rem7 hrem7]
    have hmid4 :
        sumList (subsetsWithRem (specMeta cert0253Cons[4].name).2.1 rem7) (fun x =>
          wC * fastRoleGapSum cert0253Cons[4].name (hostAdj8 code) (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0] 0) x.1 * (720 : Int) *
            sumList (subsetsWithRem cert0253Cons[4].a x.2) (fun x =>
              Int.ofNat (cert0253Cons[4].lam
                (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x.1)
                  ((specMeta cert0253Cons[4].name).1 + cert0253Cons[4].a))))) =
        sumList (subsetsWithRem 1 rem7) (fun x =>
          wC * match x with
          | (ds, r6) => match ds, r6 with
            | [x0], [v1, v2, v3, v4, v5, v6] =>
              gapD1 false g r0.val r0.val x0.val *
                (720 * Int.ofNat ((consLamBST_1_7.find? (sigKey1_7 g r0.val v1.val v2.val v3.val v4.val v5.val v6.val)).getD 0))
            | _, _ => 0) := by
      apply sumList_congr
      intro dr hdr
      have hsp := subsetsWithRem_spec 1 rem7 hrem7_nod dr hdr
      rcases dr with ⟨ds, r6⟩
      rcases ds with _ | ⟨x0, _ | _⟩ <;> simp at hsp
      have hr6_len : r6.length = 6 := by
        have hl := hsp.2.length_eq
        rw [hrem7] at hl
        simp at hl; omega
      rcases r6 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hr6_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum cert0253Cons[4].name (hostAdj8 code) r0 r0 [x0] =
          gapD1 false g r0.val r0.val x0.val := gapD1_Vdeg_eq code r0 x0
      have hys : sumList (subsetsWithRem cert0253Cons[4].a [v1, v2, v3, v4, v5, v6]) (fun y =>
          Int.ofNat (cert0253Cons[4].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ y.1)
            ((specMeta cert0253Cons[4].name).1 + cert0253Cons[4].a)))) =
          Int.ofNat ((consLamBST_1_7.find? (sigKey1_7 g r0.val v1.val v2.val v3.val v4.val v5.val v6.val)).getD 0) := by
        have ha4 : cert0253Cons[4].a = 6 := rfl
        rw [ha4]
        have hself : subsetsWithRem 6 [v1, v2, v3, v4, v5, v6] = [([v1, v2, v3, v4, v5, v6], [])] := rfl
        rw [hself]
        simp only [sumList, Int.add_zero]
        change Int.ofNat ((consLamBST_1_7.find? (sigKey 1 7 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code)
          [r0, v1, v2, v3, v4, v5, v6] 7))).getD 0) = _
        rw [inducedCodeLen_k1_7_eq code r0 v1 v2 v3 v4 v5 v6]
      rw [hgap, hys]
      dsimp only [g]
      simp only [Int.mul_assoc]
    rw [hmid4, ← sumList_smul]
    rfl
  rw [h0, h4, ← Int.mul_add, sumSubs1_7_add]
  congr 1
  rcases (rem7.map Fin.val) with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs1_7, Int.mul_add]

theorem consK1_1_eq (code : Nat) (r0 : Fin 8) :
    let rem7 := (List.finRange 8).erase r0
    let g := gMatFn code
    let wC : Int := 1000000000000000000000000
    fastConsSingle cert0253Cons[1] (hostAdj8 code) [r0] rem7 =
    wC * sumSubs3_7 (rem7.map Fin.val) (fun u v w x0 x1 x2 x3 =>
      6 * gapV_pad g r0.val x0 x1 x2 x3 * Int.ofNat (consLamTree_1.getD 0 (codeK1Ext3 g r0.val u v w))) := by
  intro rem7 g wC
  have hrem7 : rem7.length = 7 := by
    rw [List.length_erase_of_mem (List.mem_finRange r0), List.length_finRange]
  have hrem7_nod : rem7.Nodup := (List.nodup_finRange 8).erase r0
  rw [fastConsSingle_eq_no_ite]
  have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0] (specMeta cert0253Cons[1].name).1 ==
      cert0253Cons[1].typeCode) = true := rfl
  simp only [htc, ↓reduceIte]
  have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Cons[1].name).1 + (specMeta cert0253Cons[1].name).2.1 +
      cert0253Cons[1].a)) * factNat cert0253Cons[1].a) = 6 := rfl
  have hw : Int.ofNat cert0253Cons[1].weight = wC := rfl
  have hk1 : ((specMeta cert0253Cons[1].name).1 == 1) = true := rfl
  simp only [hmult, hw, hk1, ↓reduceIte]
  rw [← sumList_subsetsWithRem_4_7_eq_3_7 rem7 hrem7]
  have hmid1 :
      sumList (subsetsWithRem (specMeta cert0253Cons[1].name).2.1 rem7) (fun x =>
        wC * fastRoleGapSum cert0253Cons[1].name (hostAdj8 code) (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0] 0)
            (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0] 0) x.1 * (6 : Int) *
          sumList (subsetsWithRem cert0253Cons[1].a x.2) (fun x =>
            Int.ofNat (cert0253Cons[1].lam
              (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x.1)
                ((specMeta cert0253Cons[1].name).1 + cert0253Cons[1].a))))) =
      sumList (subsetsWithRem 4 rem7) (fun x =>
        wC * match x with
        | (ds, ys) => match ds, ys with
          | [x0, x1, x2, x3], [u, v, w] =>
            6 * gapV_pad g r0.val x0.val x1.val x2.val x3.val *
              Int.ofNat (consLamTree_1.getD 0 (codeK1Ext3 g r0.val u.val v.val w.val))
          | _, _ => 0) := by
    apply sumList_congr
    intro dr hdr
    have hsp := subsetsWithRem_spec 4 rem7 hrem7_nod dr hdr
    rcases dr with ⟨ds, rem3⟩
    rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hsp
    have hrem3_len : rem3.length = 3 := by
      have hl := hsp.2.length_eq
      rw [hrem7] at hl
      simp at hl; omega
    rcases rem3 with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩ <;> simp at hrem3_len
    dsimp only [nthDef]
    have hgap : fastRoleGapSum cert0253Cons[1].name (hostAdj8 code) r0 r0 [x0, x1, x2, x3] =
        gapV_pad g r0.val x0.val x1.val x2.val x3.val := gapV_pad_eq code r0 x0 x1 x2 x3
    have hys : sumList (subsetsWithRem cert0253Cons[1].a [u, v, w]) (fun y =>
        Int.ofNat (cert0253Cons[1].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ y.1)
          ((specMeta cert0253Cons[1].name).1 + cert0253Cons[1].a)))) =
        Int.ofNat (consLamTree_1.getD 0 (codeK1Ext3 g r0.val u.val v.val w.val)) := by
      have ha1 : cert0253Cons[1].a = 3 := rfl
      rw [ha1]
      have hself : subsetsWithRem 3 [u, v, w] = [([u, v, w], [])] := rfl
      rw [hself]
      simp only [sumList, Int.add_zero]
      change Int.ofNat (consLamTree_1.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, u, v, w] 4 >>> 0)) = _
      rw [Nat.shiftRight_zero, inducedCodeLen_k1_4_eq code r0 u v w]
    rw [hgap, hys]
    dsimp only [g]
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (gapV_pad _ _ _ _ _ _) 6]
  rw [hmid1, ← sumList_smul]
  rfl

theorem locK1_10_eq (code : Nat) (r0 : Fin 8) :
    let rem7 := (List.finRange 8).erase r0
    let g := gMatFn code
    fastLocSingle cert0253Locs[10] (hostAdj8 code) [r0] rem7 =
      sumSubs1_7 (rem7.map Fin.val) (fun x0 v1 v2 v3 v4 v5 v6 =>
        72 * gapD1 false g r0.val r0.val x0 * sumUnord3_6 [v1, v2, v3, v4, v5, v6] (fun y0 y1 y2 z0 z1 z2 =>
          qm4_l10.getRaw (famTree_1_4_0.getD 0 (codeK1Ext3 g r0.val y0 y1 y2))
                         (famTree_1_4_0.getD 0 (codeK1Ext3 g r0.val z0 z1 z2)))) := by
  intro rem7 g
  have hrem7 : rem7.length = 7 := by
    rw [List.length_erase_of_mem (List.mem_finRange r0), List.length_finRange]
  have hrem7_nod : rem7.Nodup := (List.nodup_finRange 8).erase r0
  have hqv10 : LocQValid cert0253Locs[10] qMat_l_10 := locQValid_10
  rw [fastLocSingle_eq_subsetsQ cert0253Locs[10] qMat_l_10 hqv10 (hostAdj8 code)]
  have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0] (specMeta cert0253Locs[10].name).1 ==
      cert0253Locs[10].typeCode) = true := rfl
  simp only [htc, ↓reduceIte]
  have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Locs[10].name).1 + (specMeta cert0253Locs[10].name).2.1 +
      2 * cert0253Locs[10].a)) * factNat cert0253Locs[10].a * factNat cert0253Locs[10].a) = 36 := rfl
  have hw : Int.ofNat cert0253Locs[10].weight = 1 := rfl
  have hk1 : ((specMeta cert0253Locs[10].name).1 == 1) = true := rfl
  simp only [hmult, hw, hk1, ↓reduceIte, Int.one_mul]
  rw [← sumList_subsetsWithRem_1_7 rem7 hrem7]
  apply sumList_congr
  intro dr hdr
  have hsp := subsetsWithRem_spec 1 rem7 hrem7_nod dr hdr
  rcases dr with ⟨ds, r6⟩
  rcases ds with _ | ⟨x0, _ | _⟩ <;> simp at hsp
  have hr6_len : r6.length = 6 := by
    have hl := hsp.2.length_eq
    rw [hrem7] at hl
    simp at hl; omega
  rcases r6 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hr6_len
  dsimp only [nthDef]
  have hgap : fastRoleGapSum cert0253Locs[10].name (hostAdj8 code) r0 r0 [x0] =
      gapD1 false g r0.val r0.val x0.val := gapD1_Vdeg_eq code r0 x0
  have ha10 : cert0253Locs[10].a = 3 := rfl
  have hsum_q : sumList (subsetsWithRem cert0253Locs[10].a [v1, v2, v3, v4, v5, v6]) (fun x =>
      sumList (subsetsWithRem cert0253Locs[10].a x.2) (fun x_1 =>
        qGetSym qMat_l_10
          (cert0253Locs[10].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x.1)
            ((specMeta cert0253Locs[10].name).1 + cert0253Locs[10].a)))
          (cert0253Locs[10].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x_1.1)
            ((specMeta cert0253Locs[10].name).1 + cert0253Locs[10].a))))) =
      2 * sumUnord3_6 [v1.val, v2.val, v3.val, v4.val, v5.val, v6.val] (fun y0 y1 y2 z0 z1 z2 =>
        qm4_l10.getRaw (famTree_1_4_0.getD 0 (codeK1Ext3 g r0.val y0 y1 y2))
                       (famTree_1_4_0.getD 0 (codeK1Ext3 g r0.val z0 z1 z2))) := by
    have hdbl := sumList_subsetsWithRem_3_6_double [v1, v2, v3, v4, v5, v6] rfl
      (qGetSym qMat_l_10) (qGetSym_symm qMat_l_10)
      (fun y0 y1 y2 => famTree_1_4_0.getD 0 (codeK1Ext3 g r0.val y0 y1 y2))
    dsimp only [List.map] at hdbl
    have hcon : sumList (subsetsWithRem cert0253Locs[10].a [v1, v2, v3, v4, v5, v6]) (fun x =>
        sumList (subsetsWithRem cert0253Locs[10].a x.2) (fun x_1 =>
          qGetSym qMat_l_10
            (cert0253Locs[10].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x.1)
              ((specMeta cert0253Locs[10].name).1 + cert0253Locs[10].a)))
            (cert0253Locs[10].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x_1.1)
              ((specMeta cert0253Locs[10].name).1 + cert0253Locs[10].a))))) =
        sumList (subsetsWithRem 3 [v1, v2, v3, v4, v5, v6]) (fun yr =>
          sumList (subsetsWithRem 3 yr.2) (fun zr =>
            match yr.1, zr.1 with
            | [y0, y1, y2], [z0, z1, z2] =>
              qGetSym qMat_l_10 (famTree_1_4_0.getD 0 (codeK1Ext3 g r0.val y0.val y1.val y2.val))
                                (famTree_1_4_0.getD 0 (codeK1Ext3 g r0.val z0.val z1.val z2.val))
            | _, _ => 0)) := by
      rw [ha10]
      apply sumList_congr; intro yr hyr
      have hsp1 := subsetsWithRem_spec 3 [v1, v2, v3, v4, v5, v6] hsp.1 yr hyr
      rcases yr with ⟨y, rem3⟩
      rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hsp1
      apply sumList_congr; intro zr hzr
      have hsp2 := subsetsWithRem_spec 3 rem3 hsp1.1 zr hzr
      rcases zr with ⟨z, _⟩
      rcases z with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | _⟩⟩⟩ <;> simp at hsp2
      dsimp only
      change qGetSym qMat_l_10
        (famTree_1_4_0.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, y0, y1, y2] 4 >>> 0))
        (famTree_1_4_0.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, z0, z1, z2] 4 >>> 0)) = _
      simp only [Nat.shiftRight_zero]
      rw [inducedCodeLen_k1_4_eq code r0 y0 y1 y2,
          inducedCodeLen_k1_4_eq code r0 z0 z1 z2]
    refine Eq.trans hcon (Eq.trans hdbl ?_)
    congr 1
    simp only [sumUnord3_6]
    simp only [qm4_l10_eq _ _ (famTree_1_4_0_lt_nf_12 _) (famTree_1_4_0_lt_nf_12 _)]
  rw [hgap, hsum_q]
  dsimp only [g]
  rw [Int.mul_assoc (gapD1 false _ _ _ _) 36, ← Int.mul_assoc 36 2, show (36 : Int) * 2 = 72 by rfl]
  rw [Int.mul_left_comm (gapD1 false _ _ _ _) 72, ← Int.mul_assoc]

theorem locK1_9_eq (code : Nat) (r0 : Fin 8) :
    let rem7 := (List.finRange 8).erase r0
    let g := gMatFn code
    fastLocSingle cert0253Locs[9] (hostAdj8 code) [r0] rem7 =
      sumSubs3_7 (rem7.map Fin.val) (fun u v w x0 x1 x2 x3 =>
        let fu := famTree_1_2_0.getD 0 (if g r0.val u then 1 else 0)
        let fv := famTree_1_2_0.getD 0 (if g r0.val v then 1 else 0)
        let fw := famTree_1_2_0.getD 0 (if g r0.val w then 1 else 0)
        2 * gapV_pad g r0.val x0 x1 x2 x3 * (qm1_l9.getRaw fu fv + qm1_l9.getRaw fu fw + qm1_l9.getRaw fv fw)) := by
  intro rem7 g
  have hrem7 : rem7.length = 7 := by
    rw [List.length_erase_of_mem (List.mem_finRange r0), List.length_finRange]
  have hrem7_nod : rem7.Nodup := (List.nodup_finRange 8).erase r0
  have hqv9 : LocQValid cert0253Locs[9] qMat_l_9 := locQValid_9
  rw [fastLocSingle_eq_subsetsQ cert0253Locs[9] qMat_l_9 hqv9 (hostAdj8 code)]
  have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0] (specMeta cert0253Locs[9].name).1 ==
      cert0253Locs[9].typeCode) = true := rfl
  simp only [htc, ↓reduceIte]
  have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Locs[9].name).1 + (specMeta cert0253Locs[9].name).2.1 +
      2 * cert0253Locs[9].a)) * factNat cert0253Locs[9].a * factNat cert0253Locs[9].a) = 1 := rfl
  have hw : Int.ofNat cert0253Locs[9].weight = 1 := rfl
  have hk1 : ((specMeta cert0253Locs[9].name).1 == 1) = true := rfl
  simp only [hmult, hw, hk1, ↓reduceIte, Int.one_mul, Int.mul_one]
  rw [← sumList_subsetsWithRem_4_7_eq_3_7 rem7 hrem7]
  apply sumList_congr
  intro dr hdr
  have hsp := subsetsWithRem_spec 4 rem7 hrem7_nod dr hdr
  rcases dr with ⟨ds, r3⟩
  rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hsp
  have hr3_len : r3.length = 3 := by
    have hl := hsp.2.length_eq
    rw [hrem7] at hl
    simp at hl; omega
  rcases r3 with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩ <;> simp at hr3_len
  dsimp only [nthDef]
  have hgap : fastRoleGapSum cert0253Locs[9].name (hostAdj8 code) r0 r0 [x0, x1, x2, x3] =
      gapV_pad g r0.val x0.val x1.val x2.val x3.val := gapV_pad_eq code r0 x0 x1 x2 x3
  have ha9 : cert0253Locs[9].a = 1 := rfl
  have hsum_q : sumList (subsetsWithRem cert0253Locs[9].a [u, v, w]) (fun x =>
      sumList (subsetsWithRem cert0253Locs[9].a x.2) (fun x_1 =>
        qGetSym qMat_l_9
          (cert0253Locs[9].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x.1)
            ((specMeta cert0253Locs[9].name).1 + cert0253Locs[9].a)))
          (cert0253Locs[9].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x_1.1)
            ((specMeta cert0253Locs[9].name).1 + cert0253Locs[9].a))))) =
      2 * (qm1_l9.getRaw (famTree_1_2_0.getD 0 (if g r0.val u.val then 1 else 0))
                         (famTree_1_2_0.getD 0 (if g r0.val v.val then 1 else 0)) +
           qm1_l9.getRaw (famTree_1_2_0.getD 0 (if g r0.val u.val then 1 else 0))
                         (famTree_1_2_0.getD 0 (if g r0.val w.val then 1 else 0)) +
           qm1_l9.getRaw (famTree_1_2_0.getD 0 (if g r0.val v.val then 1 else 0))
                         (famTree_1_2_0.getD 0 (if g r0.val w.val then 1 else 0))) := by
    have hdbl := sumList_subsetsWithRem_1_3_double [u, v, w] rfl
      (qGetSym qMat_l_9) (qGetSym_symm qMat_l_9)
      (fun y0 => famTree_1_2_0.getD 0 (if g r0.val y0 then 1 else 0))
    dsimp only [List.map] at hdbl
    have hcon : sumList (subsetsWithRem cert0253Locs[9].a [u, v, w]) (fun x =>
        sumList (subsetsWithRem cert0253Locs[9].a x.2) (fun x_1 =>
          qGetSym qMat_l_9
            (cert0253Locs[9].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x.1)
              ((specMeta cert0253Locs[9].name).1 + cert0253Locs[9].a)))
            (cert0253Locs[9].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0] ++ x_1.1)
              ((specMeta cert0253Locs[9].name).1 + cert0253Locs[9].a))))) =
        sumList (subsetsWithRem 1 [u, v, w]) (fun yr =>
          sumList (subsetsWithRem 1 yr.2) (fun zr =>
            match yr.1, zr.1 with
            | [y0], [z0] =>
              qGetSym qMat_l_9 (famTree_1_2_0.getD 0 (if g r0.val y0.val then 1 else 0))
                               (famTree_1_2_0.getD 0 (if g r0.val z0.val then 1 else 0))
            | _, _ => 0)) := by
      rw [ha9]
      apply sumList_congr; intro yr hyr
      have hsp1 := subsetsWithRem_spec 1 [u, v, w] hsp.1 yr hyr
      rcases yr with ⟨y, rem2⟩
      rcases y with _ | ⟨y0, _ | _⟩ <;> simp at hsp1
      apply sumList_congr; intro zr hzr
      have hsp2 := subsetsWithRem_spec 1 rem2 hsp1.1 zr hzr
      rcases zr with ⟨z, _⟩
      rcases z with _ | ⟨z0, _ | _⟩ <;> simp at hsp2
      dsimp only
      change qGetSym qMat_l_9
        (famTree_1_2_0.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, y0] 2 >>> 0))
        (famTree_1_2_0.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, z0] 2 >>> 0)) = _
      simp only [Nat.shiftRight_zero]
      rw [inducedCodeLen_k1_2_eq code r0 y0, inducedCodeLen_k1_2_eq code r0 z0]
    refine Eq.trans hcon (Eq.trans hdbl ?_)
    rw [qm1_l9_eq _ _ (famTree_1_2_0_lt_nf_2 _) (famTree_1_2_0_lt_nf_2 _),
        qm1_l9_eq _ _ (famTree_1_2_0_lt_nf_2 _) (famTree_1_2_0_lt_nf_2 _),
        qm1_l9_eq _ _ (famTree_1_2_0_lt_nf_2 _) (famTree_1_2_0_lt_nf_2 _)]
  rw [hgap, hsum_q]
  dsimp only [g]
  rw [Int.mul_left_comm (gapV_pad _ _ _ _ _ _) 2, ← Int.mul_assoc]

theorem evalK1Fast_eq (code : Nat) :
    fastConsBaseTerm cert0253Cons[0] (hostAdj8 code) +
    fastConsBaseTerm cert0253Cons[1] (hostAdj8 code) +
    fastConsBaseTerm cert0253Cons[4] (hostAdj8 code) +
    fastLocBaseTerm cert0253Locs[9] (hostAdj8 code) +
    fastLocBaseTerm cert0253Locs[10] (hostAdj8 code) =
      evalK1Fast (gMatFn code) := by
  have hk1_0 : ((specMeta cert0253Cons[0].name).1 == 1) = true := rfl
  have hk1_1 : ((specMeta cert0253Cons[1].name).1 == 1) = true := rfl
  have hk1_4 : ((specMeta cert0253Cons[4].name).1 == 1) = true := rfl
  have hk1_9 : ((specMeta cert0253Locs[9].name).1 == 1) = true := rfl
  have hk1_10 : ((specMeta cert0253Locs[10].name).1 == 1) = true := rfl
  unfold fastConsBaseTerm fastLocBaseTerm
  simp only [hk1_0, hk1_1, hk1_4, hk1_9, hk1_10, ↓reduceIte]
  have hcons_sum :
      sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[0] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
      sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[1] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
      sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[4] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) =
      (1000000000000000000000000 : Int) * sumList stK1 (fun (r0, rem7) =>
        let d1c := sumSubs1_7 rem7 (fun x0 v1 v2 v3 v4 v5 v6 =>
          let gv := gapD1 false (gMatFn code) r0 r0 x0
          let r6 := [v1, v2, v3, v4, v5, v6]
          let c0s := sumUnord3_6 r6 (fun y0 y1 y2 z0 z1 z2 =>
            Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 (gMatFn code) r0 y0 y1 y2)) +
            Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 (gMatFn code) r0 z0 z1 z2)))
          let c4s := Int.ofNat ((consLamBST_1_7.find? (sigKey1_7 (gMatFn code) r0 v1 v2 v3 v4 v5 v6)).getD 0)
          gv * (36 * c0s + 720 * c4s))
        let d4c := sumSubs3_7 rem7 (fun u v w x0 x1 x2 x3 =>
          6 * gapV_pad (gMatFn code) r0 x0 x1 x2 x3 *
            Int.ofNat (consLamTree_1.getD 0 (codeK1Ext3 (gMatFn code) r0 u v w)))
        d1c + d4c) := by
    rw [Int.add_right_comm (sumList _ (fun r0 => fastConsSingle cert0253Cons[0] _ _ _)),
        ← sumList_add, ← sumList_add, stK1_eq_finRange, sumList_map, ← sumList_smul]
    apply sumList_congr
    intro r0 _
    rw [consK1_0_4_eq code r0, consK1_1_eq code r0, ← Int.mul_add]
  have hlocs_sum :
      sumList (List.finRange 8) (fun r0 => fastLocSingle cert0253Locs[9] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
      sumList (List.finRange 8) (fun r0 => fastLocSingle cert0253Locs[10] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) =
      sumList stK1 (fun (r0, rem7) =>
        let d1l := sumSubs1_7 rem7 (fun x0 v1 v2 v3 v4 v5 v6 =>
          72 * gapD1 false (gMatFn code) r0 r0 x0 * sumUnord3_6 [v1, v2, v3, v4, v5, v6] (fun y0 y1 y2 z0 z1 z2 =>
            qm4_l10.getRaw (famTree_1_4_0.getD 0 (codeK1Ext3 (gMatFn code) r0 y0 y1 y2))
                           (famTree_1_4_0.getD 0 (codeK1Ext3 (gMatFn code) r0 z0 z1 z2))))
        let d4l := sumSubs3_7 rem7 (fun u v w x0 x1 x2 x3 =>
          let fu := famTree_1_2_0.getD 0 (if gMatFn code r0 u then 1 else 0)
          let fv := famTree_1_2_0.getD 0 (if gMatFn code r0 v then 1 else 0)
          let fw := famTree_1_2_0.getD 0 (if gMatFn code r0 w then 1 else 0)
          2 * gapV_pad (gMatFn code) r0 x0 x1 x2 x3 * (qm1_l9.getRaw fu fv + qm1_l9.getRaw fu fw + qm1_l9.getRaw fv fw))
        d1l + d4l) := by
    rw [Int.add_comm (sumList _ (fun r0 => fastLocSingle cert0253Locs[9] _ _ _)),
        ← sumList_add, stK1_eq_finRange, sumList_map]
    apply sumList_congr
    intro r0 _
    rw [locK1_10_eq code r0, locK1_9_eq code r0]
  unfold evalK1Fast
  dsimp only
  rw [show sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[0] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
      sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[1] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
      sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[4] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
      sumList (List.finRange 8) (fun r0 => fastLocSingle cert0253Locs[9] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
      sumList (List.finRange 8) (fun r0 => fastLocSingle cert0253Locs[10] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) =
      (sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[0] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
       sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[1] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
       sumList (List.finRange 8) (fun r0 => fastConsSingle cert0253Cons[4] (hostAdj8 code) [r0] ((List.finRange 8).erase r0))) +
      (sumList (List.finRange 8) (fun r0 => fastLocSingle cert0253Locs[9] (hostAdj8 code) [r0] ((List.finRange 8).erase r0)) +
       sumList (List.finRange 8) (fun r0 => fastLocSingle cert0253Locs[10] (hostAdj8 code) [r0] ((List.finRange 8).erase r0))) by omega]
  rw [hcons_sum, hlocs_sum]

/- ========================================================================= -/
/- 3. Section 7: `evalK2Fast` Equivalence                                    -/
/- ========================================================================= -/

/- 3a. `codeExt*` Bounds, Step Identities, Swap Identities, & `gap*` Symm   -/

theorem codeExt1_lt (g : Nat → Nat → Bool) (r0 r1 y0 : Nat) : codeExt1 g r0 r1 y0 < 4 := by
  unfold codeExt1
  have h1 : (if g r0 y0 = true then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if g r1 y0 = true then 2 else 0) ≤ 2 := by split <;> omega
  omega

theorem codeExt2_lt (g : Nat → Nat → Bool) (r0 r1 y0 y1 : Nat) : codeExt2 g r0 r1 y0 y1 < 32 := by
  unfold codeExt2
  have h1 : (if g r0 y0 = true then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if g r1 y0 = true then 2 else 0) ≤ 2 := by split <;> omega
  have h3 : (if g r0 y1 = true then 4 else 0) ≤ 4 := by split <;> omega
  have h4 : (if g r1 y1 = true then 8 else 0) ≤ 8 := by split <;> omega
  have h5 : (if g y0 y1 = true then 16 else 0) ≤ 16 := by split <;> omega
  omega

theorem codeExt3_lt (g : Nat → Nat → Bool) (r0 r1 y0 y1 y2 : Nat) :
    codeExt3 g r0 r1 y0 y1 y2 < 512 := by
  unfold codeExt3
  have h1 : (if g r0 y0 = true then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if g r1 y0 = true then 2 else 0) ≤ 2 := by split <;> omega
  have h3 : (if g r0 y1 = true then 4 else 0) ≤ 4 := by split <;> omega
  have h4 : (if g r1 y1 = true then 8 else 0) ≤ 8 := by split <;> omega
  have h5 : (if g y0 y1 = true then 16 else 0) ≤ 16 := by split <;> omega
  have h6 : (if g r0 y2 = true then 32 else 0) ≤ 32 := by split <;> omega
  have h7 : (if g r1 y2 = true then 64 else 0) ≤ 64 := by split <;> omega
  have h8 : (if g y0 y2 = true then 128 else 0) ≤ 128 := by split <;> omega
  have h9 : (if g y1 y2 = true then 256 else 0) ≤ 256 := by split <;> omega
  omega

theorem codeExt2_step (g : Nat → Nat → Bool) (r0 r1 y0 y1 : Nat) :
    codeExt2 g r0 r1 y0 y1 =
      codeExt1 g r0 r1 y0 + 4 * codeExt1 g r0 r1 y1 + (if g y0 y1 then 16 else 0) := by
  unfold codeExt1 codeExt2
  cases g r0 y0 <;> cases g r1 y0 <;> cases g r0 y1 <;> cases g r1 y1 <;> cases g y0 y1 <;> rfl

theorem codeExt3_step (g : Nat → Nat → Bool) (r0 r1 y0 y1 y2 : Nat) :
    codeExt3 g r0 r1 y0 y1 y2 =
      codeExt2 g r0 r1 y0 y1 + 32 * codeExt1 g r0 r1 y2 +
        (if g y0 y2 then 128 else 0) + (if g y1 y2 then 256 else 0) := by
  simp only [codeExt1, codeExt2, codeExt3]
  have hm1 (b : Bool) : 32 * (if b then 1 else 0) = if b then 32 else 0 := by cases b <;> rfl
  have hm2 (b : Bool) : 32 * (if b then 2 else 0) = if b then 64 else 0 := by cases b <;> rfl
  rw [Nat.mul_add, hm1, hm2]
  omega

theorem codeExt1_swap (g : Nat → Nat → Bool) (i j x : Nat) :
    codeExt1 g j i x = perm2Code1 (codeExt1 g i j x) := by
  unfold codeExt1 perm2Code1
  cases g i x <;> cases g j x <;> rfl

private theorem perm2Code2_decomp (c : Nat) (hc : c < 32) :
    perm2Code2 c = perm2Code1 (c % 4) + 4 * perm2Code1 ((c / 4) % 4) + 16 * (c / 16) :=
  beq_iff_eq.mp (allNatLt_sound 32
    (fun x => perm2Code2 x == perm2Code1 (x % 4) + 4 * perm2Code1 ((x / 4) % 4) + 16 * (x / 16))
    (by decide) c hc)

theorem codeExt2_swap (g : Nat → Nat → Bool) (i j x y : Nat) :
    codeExt2 g j i x y = perm2Code2 (codeExt2 g i j x y) := by
  rw [perm2Code2_decomp _ (codeExt2_lt g i j x y)]
  have hc0 := codeExt1_lt g i j x
  have hc1 := codeExt1_lt g i j y
  have he : (if g x y = true then 1 else 0) < 2 := by split <;> omega
  have hstep : codeExt2 g i j x y =
      codeExt1 g i j x + 4 * codeExt1 g i j y + 16 * (if g x y = true then 1 else 0) := by
    rw [codeExt2_step]; split <;> omega
  rw [hstep]
  have hm1 : (codeExt1 g i j x + 4 * codeExt1 g i j y + 16 * (if g x y = true then 1 else 0)) % 4 =
      codeExt1 g i j x := by omega
  have hm2 : ((codeExt1 g i j x + 4 * codeExt1 g i j y + 16 * (if g x y = true then 1 else 0)) / 4) % 4 =
      codeExt1 g i j y := by omega
  have hm3 : (codeExt1 g i j x + 4 * codeExt1 g i j y + 16 * (if g x y = true then 1 else 0)) / 16 =
      (if g x y = true then 1 else 0) := by omega
  rw [hm1, hm2, hm3, ← codeExt1_swap g i j x, ← codeExt1_swap g i j y, codeExt2_step]
  split <;> omega

private theorem perm2Code3_decomp (c : Nat) (hc : c < 512) :
    perm2Code3 c = perm2Code2 (c % 32) + 32 * perm2Code1 ((c / 32) % 4) + 128 * (c / 128) :=
  beq_iff_eq.mp (allNatLt_sound 512
    (fun x => perm2Code3 x == perm2Code2 (x % 32) + 32 * perm2Code1 ((x / 32) % 4) + 128 * (x / 128))
    (by decide) c hc)

theorem codeExt3_swap (g : Nat → Nat → Bool) (i j x y z : Nat) :
    codeExt3 g j i x y z = perm2Code3 (codeExt3 g i j x y z) := by
  rw [perm2Code3_decomp _ (codeExt3_lt g i j x y z)]
  have hc2 := codeExt2_lt g i j x y
  have hc1 := codeExt1_lt g i j z
  let e := (if g x z = true then 1 else 0) + (if g y z = true then 2 else 0)
  have he : e < 4 := by dsimp [e]; split <;> split <;> omega
  have hstep : codeExt3 g i j x y z = codeExt2 g i j x y + 32 * codeExt1 g i j z + 128 * e := by
    rw [codeExt3_step]; dsimp [e]; split <;> split <;> omega
  rw [hstep]
  have hm1 : (codeExt2 g i j x y + 32 * codeExt1 g i j z + 128 * e) % 32 = codeExt2 g i j x y := by omega
  have hm2 : ((codeExt2 g i j x y + 32 * codeExt1 g i j z + 128 * e) / 32) % 4 = codeExt1 g i j z := by omega
  have hm3 : (codeExt2 g i j x y + 32 * codeExt1 g i j z + 128 * e) / 128 = e := by omega
  rw [hm1, hm2, hm3, ← codeExt2_swap g i j x y, ← codeExt1_swap g i j z, codeExt3_step]
  dsimp [e]; split <;> split <;> omega

theorem gapD1_symm (isC : Bool) (g : Nat → Nat → Bool) (i j x0 : Nat) :
    gapD1 isC g j i x0 = gapD1 isC g i j x0 := by
  unfold gapD1
  rw [Bool.or_comm (g j x0) (g i x0)]

theorem gapD1_false_eq_neg_true (g : Nat → Nat → Bool) (i j x0 : Nat) :
    gapD1 false g i j x0 = -gapD1 true g i j x0 := by
  simp only [gapD1, Bool.false_eq_true, ↓reduceIte]
  omega

theorem gapC_hom_symm (g : Nat → Nat → Bool) (i j x0 x1 : Nat) :
    gapC_hom g j i x0 x1 = gapC_hom g i j x0 x1 := by
  unfold gapC_hom
  rw [Bool.or_comm (g j x0) (g i x0), Bool.or_comm (g j x1) (g i x1)]

private theorem bne_bool_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

theorem gapC_shr_sym_symm (g : Nat → Nat → Bool) (i j x0 x1 x2 x3 : Nat) :
    gapC_shr_sym g j i x0 x1 x2 x3 = gapC_shr_sym g i j x0 x1 x2 x3 := by
  unfold gapC_shr_sym gap4PairSum
  have h1 : ∀ a b c d : Nat,
      (if g a b = true then
        4 * (1 - 2 * boolInt (g j c && g i c)) * (1 - 2 * boolInt (g j d && g i d)) *
          (boolInt (g j a && !(g i a)) * boolInt (g i b && !(g j b)) +
           boolInt (g j b && !(g i b)) * boolInt (g i a && !(g j a)))
      else 0) =
      (if g a b = true then
        4 * (1 - 2 * boolInt (g i c && g j c)) * (1 - 2 * boolInt (g i d && g j d)) *
          (boolInt (g i a && !(g j a)) * boolInt (g j b && !(g i b)) +
           boolInt (g i b && !(g j b)) * boolInt (g j a && !(g i a)))
      else 0) := by
    intro a b c d
    rw [Bool.and_comm (g j c) (g i c), Bool.and_comm (g j d) (g i d)]
    congr 1
    rw [Int.mul_comm (boolInt (g j a && !(g i a))) (boolInt (g i b && !(g j b))),
        Int.mul_comm (boolInt (g j b && !(g i b))) (boolInt (g i a && !(g j a))),
        Int.add_comm]
  dsimp only
  rw [h1 x0 x1 x2 x3, h1 x0 x2 x1 x3, h1 x0 x3 x1 x2, h1 x1 x2 x0 x3, h1 x1 x3 x0 x2, h1 x2 x3 x0 x1,
      bne_bool_comm (g j x0) (g i x0), bne_bool_comm (g j x1) (g i x1),
      bne_bool_comm (g j x2) (g i x2), bne_bool_comm (g j x3) (g i x3)]

theorem gapN_pad_symm (g : Nat → Nat → Bool) (i j x0 x1 x2 x3 : Nat) :
    gapN_pad g j i x0 x1 x2 x3 = gapN_pad g i j x0 x1 x2 x3 := by
  unfold gapN_pad
  dsimp only
  simp only [Bool.or_comm (g j _)]

theorem gapE_mu_true_swap (g : Nat → Nat → Bool) (i j x0 x1 x2 x3 : Nat) :
    gapE_mu true g j i x0 x1 x2 x3 = gapE_mu false g i j x0 x1 x2 x3 := by
  unfold gapE_mu
  simp only [↓reduceIte, Bool.false_eq_true, Bool.or_comm (g j _)]

theorem gapE_mu_false_swap (g : Nat → Nat → Bool) (i j x0 x1 x2 x3 : Nat) :
    gapE_mu false g j i x0 x1 x2 x3 = gapE_mu true g i j x0 x1 x2 x3 := by
  unfold gapE_mu
  simp only [↓reduceIte, Bool.false_eq_true, Bool.or_comm (g j _)]

/- 3b. `Fin 8` Pair Partition & 5/6-Element Subset Combinators               -/

theorem allPairs8_rem_eq :
    ∀ p ∈ allPairs8,
      ((List.finRange 8).erase p.1).erase p.2 = ((List.finRange 8).erase p.2).erase p.1 ∧
      (((List.finRange 8).erase p.1).erase p.2).length = 6 := by
  decide

private def allOrderedPairs8 : List (List (Fin 8) × List (Fin 8)) :=
  allPairs8.flatMap (fun (i, j) =>
    let r := ((List.finRange 8).erase i).erase j
    [([i, j], r), ([j, i], r)])

private theorem permStepList_2_perm_allOrderedPairs8 :
    (permStepList (List.finRange 8) 2 []).Perm allOrderedPairs8 := by
  refine perm_of_nodup_subset_len (permStepList (List.finRange 8) 2 []) allOrderedPairs8
    (by decide) (by decide) (by decide) ?_
  exact fun x hx => of_decide_eq_true (by
    revert x hx
    exact (List.all_eq_true.mp (by decide : (permStepList (List.finRange 8) 2 []).all (fun x => decide (x ∈ allOrderedPairs8)) = true)))

theorem sumPermStep_2_eq_allPairs8 (F : List (Fin 8) → List (Fin 8) → Int) :
    sumPermStep (List.finRange 8) 2 [] F =
      sumList allPairs8 (fun ij =>
        let r := ((List.finRange 8).erase ij.1).erase ij.2
        F [ij.1, ij.2] r + F [ij.2, ij.1] r) := by
  rw [sumPermStep_eq_sumList_permStepList]
  rw [sumList_eq_of_perm permStepList_2_perm_allOrderedPairs8]
  unfold allOrderedPairs8
  rw [sumList_concatMap]
  apply sumList_congr
  intro ij _
  simp only [sumList, Int.add_zero]

private def allFinRange8Pairs : List (Fin 8 × Fin 8 × List (Fin 8)) :=
  (List.finRange 8).flatMap (fun r0 =>
    ((List.finRange 8).erase r0).map (fun r1 =>
      (r0, r1, ((List.finRange 8).erase r0).erase r1)))

private def allOrderedTriples8 : List (Fin 8 × Fin 8 × List (Fin 8)) :=
  allPairs8.flatMap (fun (i, j) =>
    let r := ((List.finRange 8).erase i).erase j
    [(i, j, r), (j, i, r)])

private theorem allFinRange8Pairs_perm :
    allFinRange8Pairs.Perm allOrderedTriples8 := by
  refine perm_of_nodup_subset_len allFinRange8Pairs allOrderedTriples8
    (by decide) (by decide) (by decide) ?_
  exact fun x hx => of_decide_eq_true (by
    revert x hx
    exact (List.all_eq_true.mp (by decide : allFinRange8Pairs.all (fun x => decide (x ∈ allOrderedTriples8)) = true)))

theorem sumList_finRange8_pairs_eq_allPairs8 (F : Fin 8 → Fin 8 → List (Fin 8) → Int) :
    sumList (List.finRange 8) (fun r0 =>
      sumList ((List.finRange 8).erase r0) (fun r1 =>
        F r0 r1 (((List.finRange 8).erase r0).erase r1))) =
      sumList allPairs8 (fun ij =>
        let r := ((List.finRange 8).erase ij.1).erase ij.2
        F ij.1 ij.2 r + F ij.2 ij.1 r) := by
  have h1 : sumList (List.finRange 8) (fun r0 =>
      sumList ((List.finRange 8).erase r0) (fun r1 =>
        F r0 r1 (((List.finRange 8).erase r0).erase r1))) =
      sumList allFinRange8Pairs (fun x => F x.1 x.2.1 x.2.2) := by
    unfold allFinRange8Pairs
    rw [sumList_concatMap]
    apply sumList_congr
    intro r0 _
    rw [sumList_map]
  rw [h1, sumList_eq_of_perm allFinRange8Pairs_perm]
  unfold allOrderedTriples8
  rw [sumList_concatMap]
  apply sumList_congr
  intro ij _
  simp only [sumList, Int.add_zero]

theorem stPairsLt_eq_map_allPairs8 :
    stPairsLt = allPairs8.map (fun ij =>
      (ij.1.val, ij.2.val, (((List.finRange 8).erase ij.1).erase ij.2).map Fin.val)) := by
  decide

theorem sumList_subsetsWithRem_4_6_eq_2_6 (rem : List (Fin 8)) (hlen : rem.length = 6)
    (fn : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 4 rem) (fun dr =>
      match dr.1, dr.2 with
      | [x0, x1, x2, x3], [y0, y1] => fn y0.val y1.val x0.val x1.val x2.val x3.val
      | _, _ => 0) = sumSubs2_6 (rem.map Fin.val) fn := by
  rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs2_6]; omega

theorem sumList_subsetsWithRem_1_2_double (r2 : List (Fin 8)) (hlen : r2.length = 2)
    (q : Nat → Nat → Int) (hq_symm : ∀ a b, q a b = q b a) (f : Nat → Nat) :
    sumList (subsetsWithRem 1 r2) (fun yr =>
      sumList (subsetsWithRem 1 yr.2) (fun zr =>
        match yr.1, zr.1 with
        | [y0], [z0] => q (f y0.val) (f z0.val)
        | _, _ => 0)) =
      match r2.map Fin.val with
      | [u, v] => 2 * q (f u) (f v)
      | _ => 0 := by
  rcases r2 with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList]
  rw [hq_symm (f v.val) (f u.val), Int.two_mul]

theorem sumList_subsetsWithRem_2_4_double (r4 : List (Fin 8)) (hlen : r4.length = 4)
    (q : Nat → Nat → Int) (hq_symm : ∀ a b, q a b = q b a) (f : Nat → Nat → Nat) :
    sumList (subsetsWithRem 2 r4) (fun yr =>
      sumList (subsetsWithRem 2 yr.2) (fun zr =>
        match yr.1, zr.1 with
        | [y0, y1], [z0, z1] => q (f y0.val y1.val) (f z0.val z1.val)
        | _, _ => 0)) =
      2 * sumUnordPairs2_4 (r4.map Fin.val) (fun x0 x1 y0 y1 => q (f x0 x1) (f y0 y1)) := by
  rcases r4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumUnordPairs2_4]
  rw [hq_symm (f c.val d.val) (f a.val b.val),
      hq_symm (f b.val d.val) (f a.val c.val),
      hq_symm (f b.val c.val) (f a.val d.val)]
  omega

theorem sumList_subsetsWithRem_2_5_double (r5 : List (Fin 8)) (hlen : r5.length = 5)
    (q : Nat → Nat → Int) (hq_symm : ∀ a b, q a b = q b a) (f : Nat → Nat → Nat) :
    sumList (subsetsWithRem 2 r5) (fun yr =>
      sumList (subsetsWithRem 2 yr.2) (fun zr =>
        match yr.1, zr.1 with
        | [y0, y1], [z0, z1] => q (f y0.val y1.val) (f z0.val z1.val)
        | _, _ => 0)) =
      match r5.map Fin.val with
      | [v1, v2, v3, v4, v5] =>
        2 * (sumUnordPairs2_4 [v2, v3, v4, v5] (fun a b c d => q (f a b) (f c d)) +
             sumUnordPairs2_4 [v1, v3, v4, v5] (fun a b c d => q (f a b) (f c d)) +
             sumUnordPairs2_4 [v1, v2, v4, v5] (fun a b c d => q (f a b) (f c d)) +
             sumUnordPairs2_4 [v1, v2, v3, v5] (fun a b c d => q (f a b) (f c d)) +
             sumUnordPairs2_4 [v1, v2, v3, v4] (fun a b c d => q (f a b) (f c d)))
      | _ => 0 := by
  rcases r5 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumUnordPairs2_4]
  rw [hq_symm (f v4.val v5.val) (f v2.val v3.val),
      hq_symm (f v3.val v5.val) (f v2.val v4.val),
      hq_symm (f v3.val v4.val) (f v2.val v5.val),
      hq_symm (f v4.val v5.val) (f v1.val v3.val),
      hq_symm (f v3.val v5.val) (f v1.val v4.val),
      hq_symm (f v3.val v4.val) (f v1.val v5.val),
      hq_symm (f v4.val v5.val) (f v1.val v2.val),
      hq_symm (f v2.val v5.val) (f v1.val v4.val),
      hq_symm (f v2.val v4.val) (f v1.val v5.val),
      hq_symm (f v3.val v5.val) (f v1.val v2.val),
      hq_symm (f v2.val v5.val) (f v1.val v3.val),
      hq_symm (f v2.val v3.val) (f v1.val v5.val),
      hq_symm (f v3.val v4.val) (f v1.val v2.val),
      hq_symm (f v2.val v4.val) (f v1.val v3.val),
      hq_symm (f v2.val v3.val) (f v1.val v4.val)]
  rw [Int.two_mul]
  omega

theorem sumList_subsetsWithRem_3_5 (r5 : List (Fin 8)) (hlen : r5.length = 5)
    (f : Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 3 r5) (fun dr =>
      match dr.1 with
      | [y0, y1, y2] => f y0.val y1.val y2.val
      | _ => 0) = sumSubs3_5 (r5.map Fin.val) f := by
  rcases r5 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs3_5]
  omega

/- 3c. Shared `k = 2` Block/Cons/Loc Pair Lemmas & `evalK2PairTrue`          -/

theorem sumSubs1_6_add (s : List Nat) (f g : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumSubs1_6 s f + sumSubs1_6 s g =
      sumSubs1_6 s (fun a b c d e x => f a b c d e x + g a b c d e x) := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | _⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs1_6]; omega

theorem sumSubs1_6_congr (s : List Nat) (f g : Nat → Nat → Nat → Nat → Nat → Nat → Int)
    (h : ∀ a b c d e x, f a b c d e x = g a b c d e x) :
    sumSubs1_6 s f = sumSubs1_6 s g := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | _⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs1_6, h]

theorem sumSubs2_6_add (s : List Nat) (f g : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumSubs2_6 s f + sumSubs2_6 s g =
      sumSubs2_6 s (fun a b c d e x => f a b c d e x + g a b c d e x) := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | _⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs2_6]; omega

theorem sumSubs2_6_smul (k : Int) (s : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    k * sumSubs2_6 s f =
      sumSubs2_6 s (fun a b c d e x => k * f a b c d e x) := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | _⟩⟩⟩⟩⟩⟩
  any_goals simp [sumSubs2_6]
  simp only [Int.mul_add]

theorem sumSubs2_6_congr (s : List Nat) (f g : Nat → Nat → Nat → Nat → Nat → Nat → Int)
    (h : ∀ a b c d e x, f a b c d e x = g a b c d e x) :
    sumSubs2_6 s f = sumSubs2_6 s g := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | _⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs2_6, h]

theorem sumSubs3_6_add (s : List Nat) (f g : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumSubs3_6 s f + sumSubs3_6 s g =
      sumSubs3_6 s (fun a b c d e x => f a b c d e x + g a b c d e x) := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | _⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs3_6]; omega

theorem sumSubs3_6_congr (s : List Nat) (f g : Nat → Nat → Nat → Nat → Nat → Nat → Int)
    (h : ∀ a b c d e x, f a b c d e x = g a b c d e x) :
    sumSubs3_6 s f = sumSubs3_6 s g := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | _⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs3_6, h]

private theorem block_k2_pair_helper (code : Nat) (b : FastBlock) (q : QMat) (_hq : BlockQValid b q)
    (famTree : NatTree) (nf : Nat) (sig : List Nat) (qmAvg : QMat)
    (tc : Nat) (hk : b.k = 2) (ha : b.a = 3) (htc : b.typeCode = tc) (hw : b.weight = 20000)
    (hfam : b.fam = fun cy => famTree.getD 0 (cy >>> 1))
    (hbound : ∀ cy, famTree.getD 0 cy < nf)
    (hperm_sig : ∀ c, c < 512 → famTree.getD 0 (perm2Code3 c) = nthDef 0 sig (famTree.getD 0 c))
    (hqavg : ∀ fy fz, fy < nf → fz < nf →
      qGetSym qmAvg fy fz = qGetSym q fy fz + qGetSym q (nthDef 0 sig fy) (nthDef 0 sig fz))
    (i j : Fin 8) (rem : List (Fin 8)) (hrem6 : rem.length = 6) (hrem_nod : rem.Nodup) :
    let g := gMatFn code
    let f1 r0 r1 :=
      Int.ofNat (factNat b.a * factNat b.a * b.weight) *
        (if (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] b.k == b.typeCode) = true then
          sumList (subsetsWithRem b.a rem) (fun yr =>
            sumList (subsetsWithRem b.a yr.2) (fun zr =>
              qGetSym q
                (b.fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ yr.1) (b.k + b.a)))
                (b.fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ zr.1) (b.k + b.a)))))
        else 0)
    f1 i j + f1 j i =
      if ((if g i.val j.val then 1 else 0) == tc) = true then
        1440000 * sumUnord3_6 (rem.map Fin.val) (fun y0 y1 y2 z0 z1 z2 =>
          qGetSym qmAvg (famTree.getD 0 (codeExt3 g i.val j.val y0 y1 y2))
                        (famTree.getD 0 (codeExt3 g i.val j.val z0 z1 z2)))
      else 0 := by
  intro g f1
  dsimp only [g]
  have hone : ∀ r0 r1 : Fin 8,
      f1 r0 r1 =
      if ((if gMatFn code r0.val r1.val then 1 else 0) == tc) = true then
        1440000 * sumUnord3_6 (rem.map Fin.val) (fun y0 y1 y2 z0 z1 z2 =>
          qGetSym q (famTree.getD 0 (codeExt3 (gMatFn code) r0.val r1.val y0 y1 y2))
                    (famTree.getD 0 (codeExt3 (gMatFn code) r0.val r1.val z0 z1 z2)))
      else 0 := by
    intro r0 r1
    dsimp only [f1]
    rw [hk, ha, htc, hw, hfam]
    have hmult : Int.ofNat (factNat 3 * factNat 3 * 20000) = 720000 := by decide
    rw [hmult, inducedCodeLen_2_eq code r0 r1]
    by_cases hcond : ((if gMatFn code r0.val r1.val then 1 else 0) == tc) = true
    · simp only [hcond, ↓reduceIte]
      have hdbl := sumList_subsetsWithRem_3_6_double rem hrem6 (qGetSym q) (qGetSym_symm q)
        (fun y0 y1 y2 => famTree.getD 0 (codeExt3 (gMatFn code) r0.val r1.val y0 y1 y2))
      have hcon : sumList (subsetsWithRem 3 rem) (fun yr =>
          sumList (subsetsWithRem 3 yr.2) (fun zr =>
            qGetSym q
              (famTree.getD 0 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ yr.1) (2 + 3) >>> 1))
              (famTree.getD 0 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ zr.1) (2 + 3) >>> 1)))) =
          sumList (subsetsWithRem 3 rem) (fun yr =>
            sumList (subsetsWithRem 3 yr.2) (fun zr =>
              match yr.1, zr.1 with
              | [y0, y1, y2], [z0, z1, z2] =>
                qGetSym q (famTree.getD 0 (codeExt3 (gMatFn code) r0.val r1.val y0.val y1.val y2.val))
                          (famTree.getD 0 (codeExt3 (gMatFn code) r0.val r1.val z0.val z1.val z2.val))
              | _, _ => 0)) := by
        apply sumList_congr; intro yr hyr
        have hsp1 := subsetsWithRem_spec 3 rem hrem_nod yr hyr
        rcases yr with ⟨y, rem3⟩
        rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hsp1
        apply sumList_congr; intro zr hzr
        have hsp2 := subsetsWithRem_spec 3 rem3 hsp1.1 zr hzr
        rcases zr with ⟨z, _⟩
        rcases z with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | _⟩⟩⟩ <;> simp at hsp2
        dsimp only
        simp only [List.cons_append, List.nil_append, show (2 : Nat) + 3 = 5 by rfl]
        rw [inducedCodeLen_5_shift1 code r0 r1 y0 y1 y2, inducedCodeLen_5_shift1 code r0 r1 z0 z1 z2]
      rw [Eq.trans hcon hdbl, ← Int.mul_assoc, show (720000 : Int) * 2 = 1440000 by rfl]
    · have hf : ((if gMatFn code r0.val r1.val then 1 else 0) == tc) = false := Bool.eq_false_iff.mpr hcond
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
  rw [hone i j, hone j i]
  have hsym_g : gMatFn code j.val i.val = gMatFn code i.val j.val := by
    rw [gMatFn_eq_hostAdj8 code j i, gMatFn_eq_hostAdj8 code i j]
    exact hostAdj8_symm code j i
  rw [hsym_g]
  by_cases hcond : ((if gMatFn code i.val j.val then 1 else 0) == tc) = true
  · simp only [hcond, ↓reduceIte, ← Int.mul_add]
    congr 1
    rcases (rem.map Fin.val) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f', _ | _⟩⟩⟩⟩⟩⟩
    any_goals rfl
    simp only [sumUnord3_6]
    have hperm_node : ∀ y0 y1 y2,
        famTree.getD 0 (codeExt3 (gMatFn code) j.val i.val y0 y1 y2) =
          nthDef 0 sig (famTree.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2)) := by
      intro y0 y1 y2
      rw [codeExt3_swap (gMatFn code) i.val j.val y0 y1 y2]
      exact hperm_sig _ (codeExt3_lt (gMatFn code) i.val j.val y0 y1 y2)
    simp only [hperm_node]
    have hq_pair : ∀ fy fz : Nat, fy < nf → fz < nf →
        qGetSym q fy fz + qGetSym q (nthDef 0 sig fy) (nthDef 0 sig fz) = qGetSym qmAvg fy fz :=
      fun fy fz hfy hfz => (hqavg fy fz hfy hfz).symm
    simp only [← hq_pair _ _ (hbound _) (hbound _)]
    omega
  · have hf : ((if gMatFn code i.val j.val then 1 else 0) == tc) = false := Bool.eq_false_iff.mpr hcond
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Int.add_zero]

private theorem cons_2_3_pair_eq (code : Nat) (i j a b c d e f : Fin 8)
    (hrem_ij : ((List.finRange 8).erase i).erase j = [a, b, c, d, e, f])
    (hij_edge : gMatFn code i.val j.val = true) :
    let g := gMatFn code
    let wC : Int := 1000000000000000000000000
    let rem6 := [a, b, c, d, e, f]
    fastConsSingle cert0253Cons[2] (hostAdj8 code) [i, j] rem6 +
      fastConsSingle cert0253Cons[2] (hostAdj8 code) [j, i] rem6 +
      (fastConsSingle cert0253Cons[3] (hostAdj8 code) [i, j] rem6 +
       fastConsSingle cert0253Cons[3] (hostAdj8 code) [j, i] rem6) =
    sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
      2 * wC * (gapE_mu true g i.val j.val x0 x1 x2 x3 * Int.ofNat (lam23A.getD 0 (codeExt2 g i.val j.val y0 y1)) +
                gapE_mu false g i.val j.val x0 x1 x2 x3 * Int.ofNat (lam23B.getD 0 (codeExt2 g i.val j.val y0 y1)))) := by
  intro g wC rem6
  have hji_edge : g j.val i.val = true := by
    have hs := hostAdj8_symm code j i
    change (mkGMat code).get j.val i.val = true
    rw [mkGMat_get code j.val i.val j.isLt i.isLt]
    change hostAdj8 code j i = true
    rw [hs]
    change hostAdj8 code i j = true
    rw [← gMatFn_eq_hostAdj8 code i j]
    exact hij_edge
  have hrem6 : rem6.length = 6 := rfl
  have hrem_nod : rem6.Nodup := by
    have hn := ((List.nodup_finRange 8).erase i).erase j
    rw [hrem_ij] at hn
    exact hn
  have heval_2 : ∀ r0 r1 : Fin 8, g r0.val r1.val = true →
      fastConsSingle cert0253Cons[2] (hostAdj8 code) [r0, r1] rem6 =
      2 * wC * sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
        gapE_mu true g r0.val r1.val x0 x1 x2 x3 *
          Int.ofNat (consLamTree_2.getD 0 (codeExt2 g r0.val r1.val y0 y1))) := by
    intro r0 r1 hrd
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta cert0253Cons[2].name).1 ==
        cert0253Cons[2].typeCode) = true := by
      change (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] 2 == 1) = true
      dsimp only [g] at hrd
      rw [inducedCodeLen_2_eq code r0 r1, hrd]; rfl
    simp only [htc, ↓reduceIte]
    have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Cons[2].name).1 + (specMeta cert0253Cons[2].name).2.1 +
        cert0253Cons[2].a)) * factNat cert0253Cons[2].a) = 2 := rfl
    have hw : Int.ofNat cert0253Cons[2].weight = wC := rfl
    have hk1 : ((specMeta cert0253Cons[2].name).1 == 1) = false := rfl
    simp only [hmult, hw, hk1, Bool.false_eq_true, ↓reduceIte]
    have hmid :
        sumList (subsetsWithRem (specMeta cert0253Cons[2].name).2.1 rem6) (fun x =>
          wC * fastRoleGapSum cert0253Cons[2].name (hostAdj8 code) (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) x.1 * (2 : Int) *
            sumList (subsetsWithRem cert0253Cons[2].a x.2) (fun y =>
              Int.ofNat (cert0253Cons[2].lam
                (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                  ((specMeta cert0253Cons[2].name).1 + cert0253Cons[2].a))))) =
        sumList (subsetsWithRem 4 rem6) (fun x =>
          (2 * wC) * match x.1, x.2 with
            | [x0, x1, x2, x3], [y0, y1] =>
              gapE_mu true g r0.val r1.val x0.val x1.val x2.val x3.val *
                Int.ofNat (consLamTree_2.getD 0 (codeExt2 g r0.val r1.val y0.val y1.val))
            | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 4 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, ys⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hsp
      have hys_len : ys.length = 2 := by
        have hl := hsp.2.length_eq
        rw [hrem6] at hl; simp at hl; omega
      rcases ys with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩ <;> simp at hys_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum cert0253Cons[2].name (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
          gapE_mu true g r0.val r1.val x0.val x1.val x2.val x3.val := gapE_mu1_eq code r0 r1 x0 x1 x2 x3
      have hys : sumList (subsetsWithRem cert0253Cons[2].a [y0, y1]) (fun y =>
          Int.ofNat (cert0253Cons[2].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
            ((specMeta cert0253Cons[2].name).1 + cert0253Cons[2].a)))) =
          Int.ofNat (consLamTree_2.getD 0 (codeExt2 g r0.val r1.val y0.val y1.val)) := by
        have ha2 : cert0253Cons[2].a = 2 := rfl
        rw [ha2]
        have hself : subsetsWithRem 2 [y0, y1] = [([y0, y1], [])] := rfl
        rw [hself]
        simp only [sumList, Int.add_zero]
        change Int.ofNat (consLamTree_2.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code)
          ([r0, r1] ++ [y0, y1]) 4 >>> 1)) = _
        rw [List.cons_append, List.cons_append, List.nil_append, inducedCodeLen_4_shift1 code r0 r1 y0 y1]
      rw [hgap, hys]
      dsimp only [g]
      rw [Int.mul_assoc wC _ 2, Int.mul_comm (gapE_mu true _ _ _ _ _ _ _) 2, ← Int.mul_assoc wC 2,
          Int.mul_comm wC 2, Int.mul_assoc (2 * wC)]
    rw [hmid, ← sumList_subsetsWithRem_4_6_eq_2_6 rem6 hrem6, ← sumList_smul]
    rfl
  have heval_3 : ∀ r0 r1 : Fin 8, g r0.val r1.val = true →
      fastConsSingle cert0253Cons[3] (hostAdj8 code) [r0, r1] rem6 =
      2 * wC * sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
        gapE_mu false g r0.val r1.val x0 x1 x2 x3 *
          Int.ofNat (consLamTree_3.getD 0 (codeExt2 g r0.val r1.val y0 y1))) := by
    intro r0 r1 hrd
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta cert0253Cons[3].name).1 ==
        cert0253Cons[3].typeCode) = true := by
      change (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] 2 == 1) = true
      dsimp only [g] at hrd
      rw [inducedCodeLen_2_eq code r0 r1, hrd]; rfl
    simp only [htc, ↓reduceIte]
    have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Cons[3].name).1 + (specMeta cert0253Cons[3].name).2.1 +
        cert0253Cons[3].a)) * factNat cert0253Cons[3].a) = 2 := rfl
    have hw : Int.ofNat cert0253Cons[3].weight = wC := rfl
    have hk1 : ((specMeta cert0253Cons[3].name).1 == 1) = false := rfl
    simp only [hmult, hw, hk1, Bool.false_eq_true, ↓reduceIte]
    have hmid :
        sumList (subsetsWithRem (specMeta cert0253Cons[3].name).2.1 rem6) (fun x =>
          wC * fastRoleGapSum cert0253Cons[3].name (hostAdj8 code) (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) x.1 * (2 : Int) *
            sumList (subsetsWithRem cert0253Cons[3].a x.2) (fun y =>
              Int.ofNat (cert0253Cons[3].lam
                (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                  ((specMeta cert0253Cons[3].name).1 + cert0253Cons[3].a))))) =
        sumList (subsetsWithRem 4 rem6) (fun x =>
          (2 * wC) * match x.1, x.2 with
            | [x0, x1, x2, x3], [y0, y1] =>
              gapE_mu false g r0.val r1.val x0.val x1.val x2.val x3.val *
                Int.ofNat (consLamTree_3.getD 0 (codeExt2 g r0.val r1.val y0.val y1.val))
            | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 4 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, ys⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hsp
      have hys_len : ys.length = 2 := by
        have hl := hsp.2.length_eq
        rw [hrem6] at hl; simp at hl; omega
      rcases ys with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩ <;> simp at hys_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum cert0253Cons[3].name (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
          gapE_mu false g r0.val r1.val x0.val x1.val x2.val x3.val := gapE_mu2_eq code r0 r1 x0 x1 x2 x3
      have hys : sumList (subsetsWithRem cert0253Cons[3].a [y0, y1]) (fun y =>
          Int.ofNat (cert0253Cons[3].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
            ((specMeta cert0253Cons[3].name).1 + cert0253Cons[3].a)))) =
          Int.ofNat (consLamTree_3.getD 0 (codeExt2 g r0.val r1.val y0.val y1.val)) := by
        have ha3 : cert0253Cons[3].a = 2 := rfl
        rw [ha3]
        have hself : subsetsWithRem 2 [y0, y1] = [([y0, y1], [])] := rfl
        rw [hself]
        simp only [sumList, Int.add_zero]
        change Int.ofNat (consLamTree_3.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code)
          ([r0, r1] ++ [y0, y1]) 4 >>> 1)) = _
        rw [List.cons_append, List.cons_append, List.nil_append, inducedCodeLen_4_shift1 code r0 r1 y0 y1]
      rw [hgap, hys]
      dsimp only [g]
      rw [Int.mul_assoc wC _ 2, Int.mul_comm (gapE_mu false _ _ _ _ _ _ _) 2, ← Int.mul_assoc wC 2,
          Int.mul_comm wC 2, Int.mul_assoc (2 * wC)]
    rw [hmid, ← sumList_subsetsWithRem_4_6_eq_2_6 rem6 hrem6, ← sumList_smul]
    rfl
  rw [heval_2 i j hij_edge, heval_2 j i hji_edge, heval_3 i j hij_edge, heval_3 j i hji_edge]
  have hreord : ∀ u1 v1 u2 v2 : Int, (u1 + v1) + (u2 + v2) = (u1 + v2) + (u2 + v1) := by omega
  rw [hreord]
  have hlamA : ∀ x y,
      Int.ofNat (consLamTree_2.getD 0 (codeExt2 g i.val j.val x y)) +
        Int.ofNat (consLamTree_3.getD 0 (perm2Code2 (codeExt2 g i.val j.val x y))) =
      Int.ofNat (lam23A.getD 0 (codeExt2 g i.val j.val x y)) := by
    intro x y
    rw [lam23A_eq _ (codeExt2_lt g i.val j.val x y)]
    rfl
  have hlamB : ∀ x y,
      Int.ofNat (consLamTree_3.getD 0 (codeExt2 g i.val j.val x y)) +
        Int.ofNat (consLamTree_2.getD 0 (perm2Code2 (codeExt2 g i.val j.val x y))) =
      Int.ofNat (lam23B.getD 0 (codeExt2 g i.val j.val x y)) := by
    intro x y
    rw [lam23B_eq _ (codeExt2_lt g i.val j.val x y)]
    rfl
  rw [← Int.mul_add (2 * wC), ← Int.mul_add (2 * wC), ← Int.mul_add (2 * wC)]
  rw [sumSubs2_6_add, sumSubs2_6_add, sumSubs2_6_add, sumSubs2_6_smul]
  apply sumSubs2_6_congr
  intro y0 y1 x0 x1 x2 x3
  dsimp only [g] at hlamA hlamB ⊢
  rw [gapE_mu_true_swap (gMatFn code) i.val j.val, gapE_mu_false_swap (gMatFn code) i.val j.val,
      codeExt2_swap (gMatFn code) i.val j.val, ← hlamA y0 y1, ← hlamB y0 y1]
  simp only [Int.mul_add]

private theorem fastConsSingle_k2_zero (code : Nat) (c : FastCons) (r0 r1 : Fin 8) (rem6 : List (Fin 8))
    (hk2 : (specMeta c.name).1 = 2)
    (hneq : ((if gMatFn code r0.val r1.val then 1 else 0) == c.typeCode) = false) :
    fastConsSingle c (hostAdj8 code) [r0, r1] rem6 = 0 := by
  rw [fastConsSingle_eq_no_ite, hk2, inducedCodeLen_2_eq code r0 r1, hneq]
  rfl

private theorem fastLocSingle_k2_zero (code : Nat) (l : FastLoc) (r0 r1 : Fin 8) (rem6 : List (Fin 8))
    (hk2 : (specMeta l.name).1 = 2)
    (hneq : ((if gMatFn code r0.val r1.val then 1 else 0) == l.typeCode) = false) :
    fastLocSingle l (hostAdj8 code) [r0, r1] rem6 = 0 := by
  unfold fastLocSingle
  rw [hk2]
  dsimp only
  rw [inducedCodeLen_2_eq code r0 r1, hneq]
  rfl

theorem sumList_subsetsWithRem_2_4_single (r4 : List (Fin 8)) (hlen : r4.length = 4)
    (f : Nat → Nat → Int) :
    sumList (subsetsWithRem 2 r4) (fun yr =>
      match yr.1 with
      | [y0, y1] => f y0.val y1.val
      | _ => 0) =
      sumSubs2_4 (r4.map Fin.val) (fun x0 x1 _ _ => f x0 x1) := by
  rcases r4 with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs2_4]; omega

private theorem loc_7_8_pair_eq (code : Nat) (i j a b c d e f : Fin 8)
    (hrem_ij : ((List.finRange 8).erase i).erase j = [a, b, c, d, e, f])
    (hij_edge : gMatFn code i.val j.val = true) :
    let g := gMatFn code
    let rem6 := [a, b, c, d, e, f]
    fastLocSingle cert0253Locs[7] (hostAdj8 code) [i, j] rem6 +
      fastLocSingle cert0253Locs[7] (hostAdj8 code) [j, i] rem6 +
      (fastLocSingle cert0253Locs[8] (hostAdj8 code) [i, j] rem6 +
       fastLocSingle cert0253Locs[8] (hostAdj8 code) [j, i] rem6) =
    sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
      let fx := famTree_2_3_1.getD 0 (codeExt1 g i.val j.val y0)
      let fy := famTree_2_3_1.getD 0 (codeExt1 g i.val j.val y1)
      2 * (gapE_mu true g i.val j.val x0 x1 x2 x3 * qm2_l78A.getRaw fx fy +
           gapE_mu false g i.val j.val x0 x1 x2 x3 * qm2_l78B.getRaw fx fy)) := by
  intro g rem6
  have hji_edge : g j.val i.val = true := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_edge
  have hrem6 : rem6.length = 6 := rfl
  have hrem_nod : rem6.Nodup := by
    have hn := ((List.nodup_finRange 8).erase i).erase j
    rw [hrem_ij] at hn
    exact hn
  have hloc_helper : ∀ (l : FastLoc) (q : QMat) (hq : LocQValid l q) (is1 : Bool)
      (hname : l.name = if is1 then .E_mu1 else .E_mu2)
      (ha : l.a = 1) (htc_eq : l.typeCode = 1) (hw : l.weight = 1)
      (hfam : l.fam = fun cy => famTree_2_3_1.getD 0 (cy >>> 1))
      (r0 r1 : Fin 8), g r0.val r1.val = true →
      fastLocSingle l (hostAdj8 code) [r0, r1] rem6 =
      sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
        2 * (gapE_mu is1 g r0.val r1.val x0 x1 x2 x3 *
          qGetSym q (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val y0))
                    (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val y1)))) := by
    intro l q hq is1 hname ha htc_eq hw hfam r0 r1 hrd
    have hk2 : (specMeta l.name).1 = 2 := by rw [hname]; cases is1 <;> rfl
    have hd4 : (specMeta l.name).2.1 = 4 := by rw [hname]; cases is1 <;> rfl
    rw [fastLocSingle_eq_subsetsQ l q hq (hostAdj8 code)]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta l.name).1 == l.typeCode) = true := by
      rw [hk2, htc_eq, inducedCodeLen_2_eq code r0 r1]
      dsimp only [g] at hrd; rw [hrd]; rfl
    simp only [htc, ↓reduceIte]
    have hmult : Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a)) *
        factNat l.a * factNat l.a) = 1 := by
      rw [hk2, hd4, ha]; rfl
    have hk1 : ((specMeta l.name).1 == 1) = false := by rw [hk2]; rfl
    have hwi : Int.ofNat l.weight = 1 := by rw [hw]; rfl
    simp only [hmult, hwi, hk1, Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.mul_one]
    rw [hd4]
    have hmid :
        sumList (subsetsWithRem 4 rem6) (fun dr =>
          fastRoleGapSum l.name (hostAdj8 code) (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 *
            sumList (subsetsWithRem l.a dr.2) (fun x =>
              sumList (subsetsWithRem l.a x.2) (fun x_1 =>
                qGetSym q
                  (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ x.1)
                    ((specMeta l.name).1 + l.a)))
                  (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ x_1.1)
                    ((specMeta l.name).1 + l.a)))))) =
        sumList (subsetsWithRem 4 rem6) (fun dr =>
          match dr.1, dr.2 with
          | [x0, x1, x2, x3], [y0, y1] =>
            2 * (gapE_mu is1 g r0.val r1.val x0.val x1.val x2.val x3.val *
              qGetSym q (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val y0.val))
                        (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val y1.val)))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 4 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, ys⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hsp
      have hys_len : ys.length = 2 := by
        have hl := hsp.2.length_eq
        rw [hrem6] at hl; simp at hl; omega
      rcases ys with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩ <;> simp at hys_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum l.name (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
          gapE_mu is1 g r0.val r1.val x0.val x1.val x2.val x3.val := by
        rw [hname]; cases is1
        · exact gapE_mu2_eq code r0 r1 x0 x1 x2 x3
        · exact gapE_mu1_eq code r0 r1 x0 x1 x2 x3
      have hqsum : sumList (subsetsWithRem l.a [y0, y1]) (fun yr =>
          sumList (subsetsWithRem l.a yr.2) (fun zr =>
            qGetSym q
              (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ yr.1)
                ((specMeta l.name).1 + l.a)))
              (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ zr.1)
                ((specMeta l.name).1 + l.a))))) =
          2 * qGetSym q (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val y0.val))
                        (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val y1.val)) := by
        have hdbl := sumList_subsetsWithRem_1_2_double [y0, y1] rfl (qGetSym q) (qGetSym_symm q)
          (fun u => famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val u))
        dsimp only [List.map] at hdbl
        have hcon : sumList (subsetsWithRem l.a [y0, y1]) (fun yr =>
            sumList (subsetsWithRem l.a yr.2) (fun zr =>
              qGetSym q
                (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ yr.1)
                  ((specMeta l.name).1 + l.a)))
                (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ zr.1)
                  ((specMeta l.name).1 + l.a))))) =
            sumList (subsetsWithRem 1 [y0, y1]) (fun yr =>
              sumList (subsetsWithRem 1 yr.2) (fun zr =>
                match yr.1, zr.1 with
                | [z0], [z1] =>
                  qGetSym q (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val z0.val))
                            (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val z1.val))
                | _, _ => 0)) := by
          rw [ha]
          apply sumList_congr; intro yr hyr
          have hsp1 := subsetsWithRem_spec 1 [y0, y1] hsp.1 yr hyr
          rcases yr with ⟨y, rem1⟩
          rcases y with _ | ⟨z0, _ | _⟩ <;> simp at hsp1
          apply sumList_congr; intro zr hzr
          have hsp2 := subsetsWithRem_spec 1 rem1 hsp1.1 zr hzr
          rcases zr with ⟨z, _⟩
          rcases z with _ | ⟨z1, _ | _⟩ <;> simp at hsp2
          dsimp only
          rw [hfam, hk2, show (2 : Nat) + 1 = 3 by rfl]
          simp only [List.cons_append, List.nil_append]
          rw [inducedCodeLen_3_shift1 code r0 r1 z0, inducedCodeLen_3_shift1 code r0 r1 z1]
        exact Eq.trans hcon hdbl
      rw [hgap, hqsum]
      dsimp only [g]
      rw [Int.mul_left_comm _ 2]
    exact Eq.trans hmid (sumList_subsetsWithRem_4_6_eq_2_6 rem6 hrem6 (fun y0 y1 x0 x1 x2 x3 =>
      2 * (gapE_mu is1 g r0.val r1.val x0 x1 x2 x3 *
        qGetSym q (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val y0))
                  (famTree_2_3_1.getD 0 (codeExt1 g r0.val r1.val y1)))))
  have hl7 := hloc_helper cert0253Locs[7] qMat_l_7 locQValid_7 true rfl rfl rfl rfl rfl
  have hl8 := hloc_helper cert0253Locs[8] qMat_l_8 locQValid_8 false rfl rfl rfl rfl rfl
  rw [hl7 i j hij_edge, hl7 j i hji_edge, hl8 i j hij_edge, hl8 j i hji_edge]
  have hreord : ∀ u1 v1 u2 v2 : Int, (u1 + v1) + (u2 + v2) = (u1 + v2) + (u2 + v1) := by omega
  rw [hreord, sumSubs2_6_add, sumSubs2_6_add, sumSubs2_6_add]
  apply sumSubs2_6_congr
  intro y0 y1 x0 x1 x2 x3
  dsimp only [g]
  rw [gapE_mu_true_swap (gMatFn code) i.val j.val, gapE_mu_false_swap (gMatFn code) i.val j.val,
      codeExt1_swap (gMatFn code) i.val j.val y0, codeExt1_swap (gMatFn code) i.val j.val y1,
      sig_2_3_1_perm _ (codeExt1_lt (gMatFn code) i.val j.val y0),
      sig_2_3_1_perm _ (codeExt1_lt (gMatFn code) i.val j.val y1)]
  let fx := famTree_2_3_1.getD 0 (codeExt1 (gMatFn code) i.val j.val y0)
  let fy := famTree_2_3_1.getD 0 (codeExt1 (gMatFn code) i.val j.val y1)
  have hqA := qm2_l78A_eq fx fy (famTree_2_3_1_lt_nf_3 _) (famTree_2_3_1_lt_nf_3 _)
  have hqB := qm2_l78B_eq fx fy (famTree_2_3_1_lt_nf_3 _) (famTree_2_3_1_lt_nf_3 _)
  have hfac : ∀ (c1 c2 q1 q2 q3 q4 : Int),
      (2 * (c1 * q1) + 2 * (c1 * q2)) + (2 * (c2 * q3) + 2 * (c2 * q4)) =
      2 * (c1 * (q1 + q2) + c2 * (q3 + q4)) := by
    intro c1 c2 q1 q2 q3 q4; simp only [Int.mul_add]
  rw [hfac, ← hqA, ← hqB]

private theorem cons_k2_d1_pair_helper (code : Nat) (c3 c5 : FastCons)
    (lamTree : NatTree) (lamAvg : NatTree) (bst : NatBST Nat) (isC : Bool)
    (hname3 : c3.name = if isC then .C_reg else .N_reg)
    (hname5 : c5.name = if isC then .C_reg else .N_reg)
    (ha3 : c3.a = 3) (ha5 : c5.a = 5)
    (htc3 : c3.typeCode = 0) (htc5 : c5.typeCode = 0)
    (hw3 : c3.weight = 1000000000000000000000000) (hw5 : c5.weight = 1000000000000000000000000)
    (hlam3 : c3.lam = fun cy => lamTree.getD 0 (cy >>> 1))
    (hlam5 : c5.lam = fun cy => (bst.find? (sigKey 2 7 cy)).getD 0)
    (hlamAvg : ∀ c, c < 512 → lamAvg.getD 0 c = lamTree.getD 0 c + lamTree.getD 0 (perm2Code3 c))
    (i j : Fin 8) (rem6 : List (Fin 8)) (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    let wC : Int := 1000000000000000000000000
    (fastConsSingle c3 (hostAdj8 code) [i, j] rem6 + fastConsSingle c3 (hostAdj8 code) [j, i] rem6) +
    (fastConsSingle c5 (hostAdj8 code) [i, j] rem6 + fastConsSingle c5 (hostAdj8 code) [j, i] rem6) =
    wC * sumSubs1_6 (rem6.map Fin.val) (fun x0 v1 v2 v3 v4 v5 =>
      gapD1 isC g i.val j.val x0 * (12 * sumSubs3_5 [v1, v2, v3, v4, v5] (fun y0 y1 y2 =>
        Int.ofNat (lamAvg.getD 0 (codeExt3 g i.val j.val y0 y1 y2))) +
        120 * Int.ofNat ((bst.find? (sigKey2_7 g i.val j.val v1 v2 v3 v4 v5)).getD 0 +
                         (bst.find? (sigKey2_7 g j.val i.val v1 v2 v3 v4 v5)).getD 0))) := by
  intro g wC
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have he3 : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastConsSingle c3 (hostAdj8 code) [r0, r1] rem6 =
      wC * sumSubs1_6 (rem6.map Fin.val) (fun x0 v1 v2 v3 v4 v5 =>
        gapD1 isC g r0.val r1.val x0 * (12 * sumSubs3_5 [v1, v2, v3, v4, v5] (fun y0 y1 y2 =>
          Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2))))) := by
    intro r0 r1 hrd
    have hk2 : (specMeta c3.name).1 = 2 := by rw [hname3]; cases isC <;> rfl
    have hd1 : (specMeta c3.name).2.1 = 1 := by rw [hname3]; cases isC <;> rfl
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta c3.name).1 == c3.typeCode) = true := by
      rw [hk2, htc3, inducedCodeLen_2_eq code r0 r1]
      dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta c3.name).1 + (specMeta c3.name).2.1 + c3.a)) *
        factNat c3.a) = 12 := by rw [hk2, hd1, ha3]; rfl
    have hk1 : ((specMeta c3.name).1 == 1) = false := by rw [hk2]; rfl
    have hw3i : Int.ofNat c3.weight = wC := by rw [hw3]; rfl
    simp only [htc, ↓reduceIte, hmult, hw3i, hk1, Bool.false_eq_true]
    rw [hd1]
    have hmid :
        sumList (subsetsWithRem 1 rem6) (fun dr =>
          wC * fastRoleGapSum c3.name (hostAdj8 code) (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 * (12 : Int) *
            sumList (subsetsWithRem c3.a dr.2) (fun y =>
              Int.ofNat (c3.lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta c3.name).1 + c3.a))))) =
        sumList (subsetsWithRem 1 rem6) (fun dr =>
          wC * match dr.1, dr.2 with
          | [x0], [v1, v2, v3, v4, v5] =>
            gapD1 isC g r0.val r1.val x0.val * (12 * sumSubs3_5 [v1.val, v2.val, v3.val, v4.val, v5.val] (fun y0 y1 y2 =>
              Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2))))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 1 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r5⟩
      rcases ds with _ | ⟨x0, _ | _⟩ <;> simp at hsp
      have hr5_len : r5.length = 5 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r5 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩ <;> simp at hr5_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum c3.name (hostAdj8 code) r0 r1 [x0] =
          gapD1 isC g r0.val r1.val x0.val := by
        rw [hname3]; cases isC
        · exact gapD1_Nreg_eq code r0 r1 x0
        · exact gapD1_Creg_eq code r0 r1 x0
      have hys : sumList (subsetsWithRem c3.a [v1, v2, v3, v4, v5]) (fun y =>
          Int.ofNat (c3.lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
            ((specMeta c3.name).1 + c3.a)))) =
          sumSubs3_5 [v1.val, v2.val, v3.val, v4.val, v5.val] (fun y0 y1 y2 =>
            Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2))) := by
        have hsub := sumList_subsetsWithRem_3_5 [v1, v2, v3, v4, v5] rfl
          (fun y0 y1 y2 => Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2)))
        dsimp only [List.map] at hsub
        rw [← hsub, ha3]
        apply sumList_congr; intro yr hyr
        have hsp3 := subsetsWithRem_spec 3 [v1, v2, v3, v4, v5] hsp.1 yr hyr
        rcases yr with ⟨y, _⟩
        rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hsp3
        dsimp only
        rw [hlam3, hk2, show (2 : Nat) + 3 = 5 by rfl]
        simp only [List.cons_append, List.nil_append]
        rw [inducedCodeLen_5_shift1 code r0 r1 y0 y1 y2]
      rw [hgap, hys]
      dsimp only [g]
      simp only [Int.mul_assoc]
    rw [hmid, sumList_smul]
    congr 1
    exact sumList_subsetsWithRem_1_6 rem6 hrem6 (fun x0 v1 v2 v3 v4 v5 =>
      gapD1 isC g r0.val r1.val x0 * (12 * sumSubs3_5 [v1, v2, v3, v4, v5] (fun y0 y1 y2 =>
        Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2)))))
  have he5 : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastConsSingle c5 (hostAdj8 code) [r0, r1] rem6 =
      wC * sumSubs1_6 (rem6.map Fin.val) (fun x0 v1 v2 v3 v4 v5 =>
        gapD1 isC g r0.val r1.val x0 * (120 * Int.ofNat ((bst.find? (sigKey2_7 g r0.val r1.val v1 v2 v3 v4 v5)).getD 0))) := by
    intro r0 r1 hrd
    have hk2 : (specMeta c5.name).1 = 2 := by rw [hname5]; cases isC <;> rfl
    have hd1 : (specMeta c5.name).2.1 = 1 := by rw [hname5]; cases isC <;> rfl
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta c5.name).1 == c5.typeCode) = true := by
      rw [hk2, htc5, inducedCodeLen_2_eq code r0 r1]
      dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta c5.name).1 + (specMeta c5.name).2.1 + c5.a)) *
        factNat c5.a) = 120 := by rw [hk2, hd1, ha5]; rfl
    have hk1 : ((specMeta c5.name).1 == 1) = false := by rw [hk2]; rfl
    have hw5i : Int.ofNat c5.weight = wC := by rw [hw5]; rfl
    simp only [htc, ↓reduceIte, hmult, hw5i, hk1, Bool.false_eq_true]
    rw [hd1]
    have hmid :
        sumList (subsetsWithRem 1 rem6) (fun dr =>
          wC * fastRoleGapSum c5.name (hostAdj8 code) (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 * (120 : Int) *
            sumList (subsetsWithRem c5.a dr.2) (fun y =>
              Int.ofNat (c5.lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta c5.name).1 + c5.a))))) =
        sumList (subsetsWithRem 1 rem6) (fun dr =>
          wC * match dr.1, dr.2 with
          | [x0], [v1, v2, v3, v4, v5] =>
            gapD1 isC g r0.val r1.val x0.val *
              (120 * Int.ofNat ((bst.find? (sigKey2_7 g r0.val r1.val v1.val v2.val v3.val v4.val v5.val)).getD 0))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 1 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r5⟩
      rcases ds with _ | ⟨x0, _ | _⟩ <;> simp at hsp
      have hr5_len : r5.length = 5 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r5 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩ <;> simp at hr5_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum c5.name (hostAdj8 code) r0 r1 [x0] =
          gapD1 isC g r0.val r1.val x0.val := by
        rw [hname5]; cases isC
        · exact gapD1_Nreg_eq code r0 r1 x0
        · exact gapD1_Creg_eq code r0 r1 x0
      have hys : sumList (subsetsWithRem c5.a [v1, v2, v3, v4, v5]) (fun y =>
          Int.ofNat (c5.lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
            ((specMeta c5.name).1 + c5.a)))) =
          Int.ofNat ((bst.find? (sigKey2_7 g r0.val r1.val v1.val v2.val v3.val v4.val v5.val)).getD 0) := by
        rw [ha5]
        have hself : subsetsWithRem 5 [v1, v2, v3, v4, v5] = [([v1, v2, v3, v4, v5], [])] := rfl
        rw [hself]
        simp only [sumList, Int.add_zero]
        rw [hlam5, hk2, show (2 : Nat) + 5 = 7 by rfl]
        simp only [List.cons_append, List.nil_append]
        rw [sigKey_2_7_eq code r0 r1 v1 v2 v3 v4 v5]
      rw [hgap, hys]
      dsimp only [g]
      simp only [Int.mul_assoc]
    rw [hmid, sumList_smul]
    congr 1
    exact sumList_subsetsWithRem_1_6 rem6 hrem6 (fun x0 v1 v2 v3 v4 v5 =>
      gapD1 isC g r0.val r1.val x0 * (120 * Int.ofNat ((bst.find? (sigKey2_7 g r0.val r1.val v1 v2 v3 v4 v5)).getD 0)))
  rw [he3 i j hij_noedge, he3 j i hji_noedge, he5 i j hij_noedge, he5 j i hji_noedge]
  rw [← Int.mul_add wC, ← Int.mul_add wC, ← Int.mul_add wC]
  congr 1
  rw [sumSubs1_6_add, sumSubs1_6_add, sumSubs1_6_add]
  apply sumSubs1_6_congr
  intro x0 v1 v2 v3 v4 v5
  dsimp only [g]
  simp only [gapD1_symm isC (gMatFn code) i.val j.val x0, codeExt3_swap (gMatFn code) i.val j.val]
  have hsum3 :
      sumSubs3_5 [v1, v2, v3, v4, v5] (fun y0 y1 y2 =>
        Int.ofNat (lamTree.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2))) +
      sumSubs3_5 [v1, v2, v3, v4, v5] (fun y0 y1 y2 =>
        Int.ofNat (lamTree.getD 0 (perm2Code3 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2)))) =
      sumSubs3_5 [v1, v2, v3, v4, v5] (fun y0 y1 y2 =>
        Int.ofNat (lamAvg.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2))) := by
    have hcell : ∀ y0 y1 y2,
        Int.ofNat (lamTree.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2)) +
        Int.ofNat (lamTree.getD 0 (perm2Code3 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2))) =
        Int.ofNat (lamAvg.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2)) := by
      intro y0 y1 y2
      rw [hlamAvg _ (codeExt3_lt (gMatFn code) i.val j.val y0 y1 y2)]
      rfl
    simp only [sumSubs3_5]
    rw [← hcell v1 v2 v3, ← hcell v1 v2 v4, ← hcell v1 v2 v5, ← hcell v1 v3 v4, ← hcell v1 v3 v5,
        ← hcell v1 v4 v5, ← hcell v2 v3 v4, ← hcell v2 v3 v5, ← hcell v2 v4 v5, ← hcell v3 v4 v5]
    omega
  have hof : Int.ofNat ((bst.find? (sigKey2_7 (gMatFn code) i.val j.val v1 v2 v3 v4 v5)).getD 0) +
      Int.ofNat ((bst.find? (sigKey2_7 (gMatFn code) j.val i.val v1 v2 v3 v4 v5)).getD 0) =
      Int.ofNat ((bst.find? (sigKey2_7 (gMatFn code) i.val j.val v1 v2 v3 v4 v5)).getD 0 +
                 (bst.find? (sigKey2_7 (gMatFn code) j.val i.val v1 v2 v3 v4 v5)).getD 0) := rfl
  rw [← Int.mul_add (gapD1 isC (gMatFn code) i.val j.val x0),
      ← Int.mul_add (gapD1 isC (gMatFn code) i.val j.val x0),
      ← Int.mul_add (gapD1 isC (gMatFn code) i.val j.val x0)]
  congr 1
  rw [← Int.mul_add 12, ← Int.mul_add 120, hsum3, hof]

private theorem evalK2PairTrue_eq (code : Nat) (i j a b c d e f : Fin 8)
    (hrem_ij : ((List.finRange 8).erase i).erase j = [a, b, c, d, e, f])
    (hij_edge : gMatFn code i.val j.val = true) :
    let rem6 := [a, b, c, d, e, f]
    let f1b2 r0 r1 :=
      Int.ofNat (factNat cert0253Blocks[2]!.a * factNat cert0253Blocks[2]!.a * cert0253Blocks[2]!.weight) *
        (if (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] cert0253Blocks[2]!.k == cert0253Blocks[2]!.typeCode) = true then
          sumList (subsetsWithRem cert0253Blocks[2]!.a rem6) (fun yr =>
            sumList (subsetsWithRem cert0253Blocks[2]!.a yr.2) (fun zr =>
              qGetSym qMat_b_2
                (cert0253Blocks[2]!.fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ yr.1) (cert0253Blocks[2]!.k + cert0253Blocks[2]!.a)))
                (cert0253Blocks[2]!.fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ zr.1) (cert0253Blocks[2]!.k + cert0253Blocks[2]!.a)))))
        else 0)
    (f1b2 i j + f1b2 j i) +
      (fastConsSingle cert0253Cons[2] (hostAdj8 code) [i, j] rem6 +
       fastConsSingle cert0253Cons[2] (hostAdj8 code) [j, i] rem6 +
       (fastConsSingle cert0253Cons[3] (hostAdj8 code) [i, j] rem6 +
        fastConsSingle cert0253Cons[3] (hostAdj8 code) [j, i] rem6)) +
      (fastLocSingle cert0253Locs[7] (hostAdj8 code) [i, j] rem6 +
       fastLocSingle cert0253Locs[7] (hostAdj8 code) [j, i] rem6 +
       (fastLocSingle cert0253Locs[8] (hostAdj8 code) [i, j] rem6 +
        fastLocSingle cert0253Locs[8] (hostAdj8 code) [j, i] rem6)) =
      evalK2PairTrue (gMatFn code) i.val j.val a.val b.val c.val d.val e.val f.val := by
  intro rem6 f1b2
  have hnod : rem6.Nodup := by
    have hn := ((List.nodup_finRange 8).erase i).erase j
    rw [hrem_ij] at hn; exact hn
  have hb2 := block_k2_pair_helper code (cert0253Blocks[2]!) qMat_b_2 blockQValid_2
    famTree_2_5_1 34 sig_2_5_1 qm6_b2_avg 1 rfl rfl rfl rfl rfl
    famTree_2_5_1_lt_nf_34 sig_2_5_1_perm qm6_b2_avg_eq i j rem6 rfl hnod
  dsimp only at hb2
  have hcond : ((if gMatFn code i.val j.val = true then 1 else 0) == 1) = true := by
    rw [hij_edge]; rfl
  rw [hcond] at hb2
  simp only [↓reduceIte] at hb2
  have hc23 := cons_2_3_pair_eq code i j a b c d e f hrem_ij hij_edge
  have hl78 := loc_7_8_pair_eq code i j a b c d e f hrem_ij hij_edge
  have hd4 :
      (fastConsSingle cert0253Cons[2] (hostAdj8 code) [i, j] rem6 +
       fastConsSingle cert0253Cons[2] (hostAdj8 code) [j, i] rem6 +
       (fastConsSingle cert0253Cons[3] (hostAdj8 code) [i, j] rem6 +
        fastConsSingle cert0253Cons[3] (hostAdj8 code) [j, i] rem6)) +
      (fastLocSingle cert0253Locs[7] (hostAdj8 code) [i, j] rem6 +
       fastLocSingle cert0253Locs[7] (hostAdj8 code) [j, i] rem6 +
       (fastLocSingle cert0253Locs[8] (hostAdj8 code) [i, j] rem6 +
        fastLocSingle cert0253Locs[8] (hostAdj8 code) [j, i] rem6)) =
      sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
        let g := gMatFn code
        let wC : Int := 1000000000000000000000000
        let fx := famTree_2_3_1.getD 0 (codeExt1 g i.val j.val y0)
        let fy := famTree_2_3_1.getD 0 (codeExt1 g i.val j.val y1)
        let c2 := codeExt2 g i.val j.val y0 y1
        let ge1 := gapE_mu true g i.val j.val x0 x1 x2 x3
        let ge2 := gapE_mu false g i.val j.val x0 x1 x2 x3
        2 * wC * (ge1 * Int.ofNat (lam23A.getD 0 c2) + ge2 * Int.ofNat (lam23B.getD 0 c2)) +
        2 * (ge1 * qm2_l78A.getRaw fx fy + ge2 * qm2_l78B.getRaw fx fy)) := by
    rw [hc23, hl78, ← sumSubs2_6_add]
  have hrem_map : rem6.map Fin.val = [a.val, b.val, c.val, d.val, e.val, f.val] := rfl
  rw [hrem_map] at hb2 hd4
  rw [Int.add_assoc (f1b2 i j + f1b2 j i), hb2, hd4]
  unfold evalK2PairTrue
  dsimp only
  simp only [← codeExt2_step, ← codeExt3_step, sumUnord3_6, sumSubs2_6]

/- 3d. Remaining `tc = 0` Pair Lemmas, `evalK2PairFalse`, & `evalK2Fast`      -/

private theorem cons_10_14_pair_eq (code : Nat) (i j : Fin 8) (rem6 : List (Fin 8))
    (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    let wC : Int := 1000000000000000000000000
    (fastConsSingle cert0253Cons[10] (hostAdj8 code) [i, j] rem6 +
     fastConsSingle cert0253Cons[10] (hostAdj8 code) [j, i] rem6) +
    (fastConsSingle cert0253Cons[14] (hostAdj8 code) [i, j] rem6 +
     fastConsSingle cert0253Cons[14] (hostAdj8 code) [j, i] rem6) =
    wC * sumSubs2_6 (rem6.map Fin.val) (fun x0 x1 v2 v3 v4 v5 =>
      gapC_hom g i.val j.val x0 x1 * (4 * sumSubs2_4 [v2, v3, v4, v5] (fun y0 y1 _ _ =>
        Int.ofNat (lam10_avg.getD 0 (codeExt2 g i.val j.val y0 y1))) +
        24 * Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 g i.val j.val v2 v3 v4 v5)).getD 0 +
                        (consLamBST_2_6.find? (sigKey2_6 g j.val i.val v2 v3 v4 v5)).getD 0))) := by
  intro g wC
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have he10 : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastConsSingle cert0253Cons[10] (hostAdj8 code) [r0, r1] rem6 =
      wC * sumSubs2_6 (rem6.map Fin.val) (fun x0 x1 v2 v3 v4 v5 =>
        gapC_hom g r0.val r1.val x0 x1 * (4 * sumSubs2_4 [v2, v3, v4, v5] (fun y0 y1 _ _ =>
          Int.ofNat (consLamTree_10.getD 0 (codeExt2 g r0.val r1.val y0 y1))))) := by
    intro r0 r1 hrd
    have hk2 : (specMeta cert0253Cons[10].name).1 = 2 := rfl
    have hd2 : (specMeta cert0253Cons[10].name).2.1 = 2 := rfl
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1]
        (specMeta cert0253Cons[10].name).1 == cert0253Cons[10].typeCode) = true := by
      rw [hk2, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Cons[10].name).1 +
        (specMeta cert0253Cons[10].name).2.1 + cert0253Cons[10].a)) *
        factNat cert0253Cons[10].a) = 4 := rfl
    have hk1 : ((specMeta cert0253Cons[10].name).1 == 1) = false := rfl
    have hw10 : Int.ofNat cert0253Cons[10].weight = wC := rfl
    simp only [htc, ↓reduceIte, hmult, hw10, hk1, Bool.false_eq_true]
    rw [hd2]
    have hmid :
        sumList (subsetsWithRem 2 rem6) (fun dr =>
          wC * fastRoleGapSum cert0253Cons[10].name (hostAdj8 code)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 * (4 : Int) *
            sumList (subsetsWithRem cert0253Cons[10].a dr.2) (fun y =>
              Int.ofNat (cert0253Cons[10].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta cert0253Cons[10].name).1 + cert0253Cons[10].a))))) =
        sumList (subsetsWithRem 2 rem6) (fun dr =>
          wC * match dr.1, dr.2 with
          | [x0, x1], [v2, v3, v4, v5] =>
            gapC_hom g r0.val r1.val x0.val x1.val *
              (4 * sumSubs2_4 [v2.val, v3.val, v4.val, v5.val] (fun y0 y1 _ _ =>
                Int.ofNat (consLamTree_10.getD 0 (codeExt2 g r0.val r1.val y0 y1))))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 2 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r4⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hsp
      have hr4_len : r4.length = 4 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r4 with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩ <;> simp at hr4_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum cert0253Cons[10].name (hostAdj8 code) r0 r1 [x0, x1] =
          gapC_hom g r0.val r1.val x0.val x1.val := gapC_hom_eq code r0 r1 x0 x1
      have hys : sumList (subsetsWithRem cert0253Cons[10].a [v2, v3, v4, v5]) (fun y =>
          Int.ofNat (cert0253Cons[10].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
            ((specMeta cert0253Cons[10].name).1 + cert0253Cons[10].a)))) =
          sumSubs2_4 [v2.val, v3.val, v4.val, v5.val] (fun y0 y1 _ _ =>
            Int.ofNat (consLamTree_10.getD 0 (codeExt2 g r0.val r1.val y0 y1))) := by
        have ha10 : cert0253Cons[10].a = 2 := rfl
        rw [ha10]
        have hsub := sumList_subsetsWithRem_2_4_single [v2, v3, v4, v5] rfl
          (fun y0 y1 => Int.ofNat (consLamTree_10.getD 0 (codeExt2 g r0.val r1.val y0 y1)))
        dsimp only [List.map] at hsub
        rw [← hsub]
        apply sumList_congr; intro yr hyr
        have hsp2 := subsetsWithRem_spec 2 [v2, v3, v4, v5] hsp.1 yr hyr
        rcases yr with ⟨y, _⟩
        rcases y with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩ <;> simp at hsp2
        dsimp only
        change Int.ofNat (consLamTree_10.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩
          (hostAdj8 code) [r0, r1, y0, y1] (2 + 2) >>> 1)) = _
        rw [show (2 : Nat) + 2 = 4 by rfl, inducedCodeLen_4_shift1 code r0 r1 y0 y1]
      rw [hgap, hys]
      dsimp only [g]
      simp only [Int.mul_assoc]
    rw [hmid, sumList_smul]
    congr 1
    exact sumList_subsetsWithRem_2_6 rem6 hrem6 (fun x0 x1 v2 v3 v4 v5 =>
      gapC_hom g r0.val r1.val x0 x1 * (4 * sumSubs2_4 [v2, v3, v4, v5] (fun y0 y1 _ _ =>
        Int.ofNat (consLamTree_10.getD 0 (codeExt2 g r0.val r1.val y0 y1)))))
  have he14 : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastConsSingle cert0253Cons[14] (hostAdj8 code) [r0, r1] rem6 =
      wC * sumSubs2_6 (rem6.map Fin.val) (fun x0 x1 v2 v3 v4 v5 =>
        gapC_hom g r0.val r1.val x0 x1 * (24 * Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 g r0.val r1.val v2 v3 v4 v5)).getD 0))) := by
    intro r0 r1 hrd
    have hk2 : (specMeta cert0253Cons[14].name).1 = 2 := rfl
    have hd2 : (specMeta cert0253Cons[14].name).2.1 = 2 := rfl
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1]
        (specMeta cert0253Cons[14].name).1 == cert0253Cons[14].typeCode) = true := by
      rw [hk2, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Cons[14].name).1 +
        (specMeta cert0253Cons[14].name).2.1 + cert0253Cons[14].a)) *
        factNat cert0253Cons[14].a) = 24 := rfl
    have hk1 : ((specMeta cert0253Cons[14].name).1 == 1) = false := rfl
    have hw14 : Int.ofNat cert0253Cons[14].weight = wC := rfl
    simp only [htc, ↓reduceIte, hmult, hw14, hk1, Bool.false_eq_true]
    rw [hd2]
    have hmid :
        sumList (subsetsWithRem 2 rem6) (fun dr =>
          wC * fastRoleGapSum cert0253Cons[14].name (hostAdj8 code)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 * (24 : Int) *
            sumList (subsetsWithRem cert0253Cons[14].a dr.2) (fun y =>
              Int.ofNat (cert0253Cons[14].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta cert0253Cons[14].name).1 + cert0253Cons[14].a))))) =
        sumList (subsetsWithRem 2 rem6) (fun dr =>
          wC * match dr.1, dr.2 with
          | [x0, x1], [v2, v3, v4, v5] =>
            gapC_hom g r0.val r1.val x0.val x1.val *
              (24 * Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 g r0.val r1.val v2.val v3.val v4.val v5.val)).getD 0))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 2 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r4⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hsp
      have hr4_len : r4.length = 4 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r4 with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩ <;> simp at hr4_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum cert0253Cons[14].name (hostAdj8 code) r0 r1 [x0, x1] =
          gapC_hom g r0.val r1.val x0.val x1.val := gapC_hom_eq code r0 r1 x0 x1
      have hys : sumList (subsetsWithRem cert0253Cons[14].a [v2, v3, v4, v5]) (fun y =>
          Int.ofNat (cert0253Cons[14].lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
            ((specMeta cert0253Cons[14].name).1 + cert0253Cons[14].a)))) =
          Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 g r0.val r1.val v2.val v3.val v4.val v5.val)).getD 0) := by
        have ha14 : cert0253Cons[14].a = 4 := rfl
        rw [ha14]
        have hself : subsetsWithRem 4 [v2, v3, v4, v5] = [([v2, v3, v4, v5], [])] := rfl
        rw [hself]
        simp only [sumList, Int.add_zero]
        change Int.ofNat ((consLamBST_2_6.find? (sigKey 2 6
          (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, r1, v2, v3, v4, v5] (2 + 4)))).getD 0) = _
        rw [show (2 : Nat) + 4 = 6 by rfl, sigKey_2_6_eq code r0 r1 v2 v3 v4 v5]
      rw [hgap, hys]
      dsimp only [g]
      simp only [Int.mul_assoc]
    rw [hmid, sumList_smul]
    congr 1
    exact sumList_subsetsWithRem_2_6 rem6 hrem6 (fun x0 x1 v2 v3 v4 v5 =>
      gapC_hom g r0.val r1.val x0 x1 * (24 * Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 g r0.val r1.val v2 v3 v4 v5)).getD 0)))
  rw [he10 i j hij_noedge, he10 j i hji_noedge, he14 i j hij_noedge, he14 j i hji_noedge]
  rw [← Int.mul_add wC, ← Int.mul_add wC, ← Int.mul_add wC]
  congr 1
  rw [sumSubs2_6_add, sumSubs2_6_add, sumSubs2_6_add]
  apply sumSubs2_6_congr
  intro x0 x1 v2 v3 v4 v5
  dsimp only [g]
  simp only [gapC_hom_symm (gMatFn code) i.val j.val x0 x1, codeExt2_swap (gMatFn code) i.val j.val]
  have hsum2 :
      sumSubs2_4 [v2, v3, v4, v5] (fun y0 y1 _ _ =>
        Int.ofNat (consLamTree_10.getD 0 (codeExt2 (gMatFn code) i.val j.val y0 y1))) +
      sumSubs2_4 [v2, v3, v4, v5] (fun y0 y1 _ _ =>
        Int.ofNat (consLamTree_10.getD 0 (perm2Code2 (codeExt2 (gMatFn code) i.val j.val y0 y1)))) =
      sumSubs2_4 [v2, v3, v4, v5] (fun y0 y1 _ _ =>
        Int.ofNat (lam10_avg.getD 0 (codeExt2 (gMatFn code) i.val j.val y0 y1))) := by
    have hcell : ∀ y0 y1,
        Int.ofNat (consLamTree_10.getD 0 (codeExt2 (gMatFn code) i.val j.val y0 y1)) +
        Int.ofNat (consLamTree_10.getD 0 (perm2Code2 (codeExt2 (gMatFn code) i.val j.val y0 y1))) =
        Int.ofNat (lam10_avg.getD 0 (codeExt2 (gMatFn code) i.val j.val y0 y1)) := by
      intro y0 y1
      rw [lam10_avg_eq _ (codeExt2_lt (gMatFn code) i.val j.val y0 y1)]
      rfl
    simp only [sumSubs2_4]
    rw [← hcell v2 v3, ← hcell v2 v4, ← hcell v2 v5, ← hcell v3 v4, ← hcell v3 v5, ← hcell v4 v5]
    omega
  have hof : Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 (gMatFn code) i.val j.val v2 v3 v4 v5)).getD 0) +
      Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 (gMatFn code) j.val i.val v2 v3 v4 v5)).getD 0) =
      Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 (gMatFn code) i.val j.val v2 v3 v4 v5)).getD 0 +
                 (consLamBST_2_6.find? (sigKey2_6 (gMatFn code) j.val i.val v2 v3 v4 v5)).getD 0) := rfl
  rw [← Int.mul_add (gapC_hom (gMatFn code) i.val j.val x0 x1),
      ← Int.mul_add (gapC_hom (gMatFn code) i.val j.val x0 x1),
      ← Int.mul_add (gapC_hom (gMatFn code) i.val j.val x0 x1)]
  congr 1
  rw [← Int.mul_add 4, ← Int.mul_add 24, hsum2, hof]

private theorem cons_7_8_pair_eq (code : Nat) (i j : Fin 8) (rem6 : List (Fin 8))
    (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    let wC : Int := 1000000000000000000000000
    (fastConsSingle cert0253Cons[7] (hostAdj8 code) [i, j] rem6 +
     fastConsSingle cert0253Cons[7] (hostAdj8 code) [j, i] rem6) +
    (fastConsSingle cert0253Cons[8] (hostAdj8 code) [i, j] rem6 +
     fastConsSingle cert0253Cons[8] (hostAdj8 code) [j, i] rem6) =
    wC * sumSubs3_6 (rem6.map Fin.val) (fun x0 x1 x2 y0 y1 y2 =>
      6 * (gapC_shr_u g i.val j.val x0 x1 x2 * Int.ofNat (lam78A.getD 0 (codeExt3 g i.val j.val y0 y1 y2)) +
           gapC_shr_u g j.val i.val x0 x1 x2 * Int.ofNat (lam78B.getD 0 (codeExt3 g i.val j.val y0 y1 y2)))) := by
  intro g wC
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have hhelper : ∀ (c : FastCons) (lamTree : NatTree) (is7 : Bool),
      c.name = (if is7 then .C_shr_u else .C_shr_w) →
      c.a = 3 → c.typeCode = 0 → c.weight = 1000000000000000000000000 →
      c.lam = (fun cy => lamTree.getD 0 (cy >>> 1)) →
      ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastConsSingle c (hostAdj8 code) [r0, r1] rem6 =
      wC * sumSubs3_6 (rem6.map Fin.val) (fun x0 x1 x2 y0 y1 y2 =>
        6 * ((if is7 then gapC_shr_u g r0.val r1.val x0 x1 x2 else gapC_shr_u g r1.val r0.val x0 x1 x2) *
          Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2)))) := by
    intro c lamTree is7 hname ha htc_eq hw hlam r0 r1 hrd
    have hk2 : (specMeta c.name).1 = 2 := by rw [hname]; cases is7 <;> rfl
    have hd3 : (specMeta c.name).2.1 = 3 := by rw [hname]; cases is7 <;> rfl
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta c.name).1 == c.typeCode) = true := by
      rw [hk2, htc_eq, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta c.name).1 + (specMeta c.name).2.1 + c.a)) *
        factNat c.a) = 6 := by rw [hk2, hd3, ha]; rfl
    have hk1 : ((specMeta c.name).1 == 1) = false := by rw [hk2]; rfl
    have hwi : Int.ofNat c.weight = wC := by rw [hw]; rfl
    simp only [htc, ↓reduceIte, hmult, hwi, hk1, Bool.false_eq_true]
    rw [hd3]
    have hmid :
        sumList (subsetsWithRem 3 rem6) (fun dr =>
          wC * fastRoleGapSum c.name (hostAdj8 code)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 * (6 : Int) *
            sumList (subsetsWithRem c.a dr.2) (fun y =>
              Int.ofNat (c.lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta c.name).1 + c.a))))) =
        sumList (subsetsWithRem 3 rem6) (fun dr =>
          wC * match dr.1, dr.2 with
          | [x0, x1, x2], [y0, y1, y2] =>
            6 * ((if is7 then gapC_shr_u g r0.val r1.val x0.val x1.val x2.val
                  else gapC_shr_u g r1.val r0.val x0.val x1.val x2.val) *
              Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0.val y1.val y2.val)))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 3 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r3⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hsp
      have hr3_len : r3.length = 3 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r3 with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hr3_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum c.name (hostAdj8 code) r0 r1 [x0, x1, x2] =
          (if is7 then gapC_shr_u g r0.val r1.val x0.val x1.val x2.val
           else gapC_shr_u g r1.val r0.val x0.val x1.val x2.val) := by
        rw [hname]; cases is7
        · exact gapC_shr_w_eq code r0 r1 x0 x1 x2
        · exact gapC_shr_u_eq code r0 r1 x0 x1 x2
      have hys : sumList (subsetsWithRem c.a [y0, y1, y2]) (fun y =>
          Int.ofNat (c.lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
            ((specMeta c.name).1 + c.a)))) =
          Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0.val y1.val y2.val)) := by
        rw [ha]
        have hself : subsetsWithRem 3 [y0, y1, y2] = [([y0, y1, y2], [])] := rfl
        rw [hself]
        simp only [sumList, Int.add_zero]
        rw [hlam, hk2, show (2 : Nat) + 3 = 5 by rfl]
        simp only [List.cons_append, List.nil_append]
        rw [inducedCodeLen_5_shift1 code r0 r1 y0 y1 y2]
      rw [hgap, hys]
      dsimp only [g]
      have hmul : ∀ a b : Int, wC * a * 6 * b = wC * (6 * (a * b)) := by
        intro a b; simp only [Int.mul_assoc]; rw [Int.mul_left_comm a 6 b]
      exact hmul _ _
    rw [hmid, sumList_smul]
    congr 1
    exact sumList_subsetsWithRem_3_6 rem6 hrem6 (fun x0 x1 x2 y0 y1 y2 =>
      6 * ((if is7 then gapC_shr_u g r0.val r1.val x0 x1 x2 else gapC_shr_u g r1.val r0.val x0 x1 x2) *
        Int.ofNat (lamTree.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2))))
  have hc7 := hhelper cert0253Cons[7] consLamTree_7 true rfl rfl rfl rfl rfl
  have hc8 := hhelper cert0253Cons[8] consLamTree_8 false rfl rfl rfl rfl rfl
  rw [hc7 i j hij_noedge, hc7 j i hji_noedge, hc8 i j hij_noedge, hc8 j i hji_noedge]
  have hreord : ∀ u1 v1 u2 v2 : Int, (u1 + v1) + (u2 + v2) = (u1 + v2) + (u2 + v1) := by omega
  rw [hreord, ← Int.mul_add wC, ← Int.mul_add wC, ← Int.mul_add wC]
  congr 1
  rw [sumSubs3_6_add, sumSubs3_6_add, sumSubs3_6_add]
  apply sumSubs3_6_congr
  intro x0 x1 x2 y0 y1 y2
  dsimp only [g]
  simp only [↓reduceIte, Bool.false_eq_true, codeExt3_swap (gMatFn code) i.val j.val y0 y1 y2]
  have ha := lam78A_eq _ (codeExt3_lt (gMatFn code) i.val j.val y0 y1 y2)
  have hb := lam78B_eq _ (codeExt3_lt (gMatFn code) i.val j.val y0 y1 y2)
  have ha' : Int.ofNat (consLamTree_7.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2)) +
      Int.ofNat (consLamTree_8.getD 0 (perm2Code3 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2))) =
      Int.ofNat (lam78A.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2)) := by rw [ha]; rfl
  have hb' : Int.ofNat (consLamTree_8.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2)) +
      Int.ofNat (consLamTree_7.getD 0 (perm2Code3 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2))) =
      Int.ofNat (lam78B.getD 0 (codeExt3 (gMatFn code) i.val j.val y0 y1 y2)) := by rw [hb]; rfl
  have hfac : ∀ (c1 c2 l1 l2 l3 l4 : Int),
      (6 * (c1 * l1) + 6 * (c1 * l2)) + (6 * (c2 * l3) + 6 * (c2 * l4)) =
      6 * (c1 * (l1 + l2) + c2 * (l3 + l4)) := by
    intro c1 c2 l1 l2 l3 l4; simp only [Int.mul_add]
  rw [hfac, ha', hb']

private theorem cons_k2_d4_pair_helper (code : Nat) (c : FastCons) (lamTree lamAvg : NatTree)
    (isC : Bool)
    (hname : c.name = if isC then .C_shr_sym else .N_pad)
    (ha : c.a = 2) (htc_eq : c.typeCode = 0) (hw : c.weight = 1000000000000000000000000)
    (hlam : c.lam = fun cy => lamTree.getD 0 (cy >>> 1))
    (hlamAvg : ∀ ck, ck < 32 → lamAvg.getD 0 ck = lamTree.getD 0 ck + lamTree.getD 0 (perm2Code2 ck))
    (i j : Fin 8) (rem6 : List (Fin 8)) (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    let wC : Int := 1000000000000000000000000
    fastConsSingle c (hostAdj8 code) [i, j] rem6 +
      fastConsSingle c (hostAdj8 code) [j, i] rem6 =
    wC * sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
      2 * (if isC then gapC_shr_sym g i.val j.val x0 x1 x2 x3 else gapN_pad g i.val j.val x0 x1 x2 x3) *
        Int.ofNat (lamAvg.getD 0 (codeExt2 g i.val j.val y0 y1))) := by
  intro g wC
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have hone : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastConsSingle c (hostAdj8 code) [r0, r1] rem6 =
      wC * sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
        2 * (if isC then gapC_shr_sym g r0.val r1.val x0 x1 x2 x3 else gapN_pad g r0.val r1.val x0 x1 x2 x3) *
          Int.ofNat (lamTree.getD 0 (codeExt2 g r0.val r1.val y0 y1))) := by
    intro r0 r1 hrd
    have hk2 : (specMeta c.name).1 = 2 := by rw [hname]; cases isC <;> rfl
    have hd4 : (specMeta c.name).2.1 = 4 := by rw [hname]; cases isC <;> rfl
    rw [fastConsSingle_eq_no_ite]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta c.name).1 == c.typeCode) = true := by
      rw [hk2, htc_eq, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta c.name).1 + (specMeta c.name).2.1 + c.a)) *
        factNat c.a) = 2 := by rw [hk2, hd4, ha]; rfl
    have hk1 : ((specMeta c.name).1 == 1) = false := by rw [hk2]; rfl
    have hwi : Int.ofNat c.weight = wC := by rw [hw]; rfl
    simp only [htc, ↓reduceIte, hmult, hwi, hk1, Bool.false_eq_true]
    rw [hd4]
    have hmid :
        sumList (subsetsWithRem 4 rem6) (fun dr =>
          wC * fastRoleGapSum c.name (hostAdj8 code)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 * (2 : Int) *
            sumList (subsetsWithRem c.a dr.2) (fun y =>
              Int.ofNat (c.lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta c.name).1 + c.a))))) =
        sumList (subsetsWithRem 4 rem6) (fun dr =>
          wC * match dr.1, dr.2 with
          | [x0, x1, x2, x3], [y0, y1] =>
            2 * (if isC then gapC_shr_sym g r0.val r1.val x0.val x1.val x2.val x3.val
                 else gapN_pad g r0.val r1.val x0.val x1.val x2.val x3.val) *
              Int.ofNat (lamTree.getD 0 (codeExt2 g r0.val r1.val y0.val y1.val))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 4 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r2⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hsp
      have hr2_len : r2.length = 2 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r2 with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩ <;> simp at hr2_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum c.name (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
          (if isC then gapC_shr_sym g r0.val r1.val x0.val x1.val x2.val x3.val
           else gapN_pad g r0.val r1.val x0.val x1.val x2.val x3.val) := by
        rw [hname]; cases isC
        · exact gapN_pad_eq code r0 r1 x0 x1 x2 x3
        · exact gapC_shr_sym_eq code r0 r1 x0 x1 x2 x3
      have hys : sumList (subsetsWithRem c.a [y0, y1]) (fun y =>
          Int.ofNat (c.lam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
            ((specMeta c.name).1 + c.a)))) =
          Int.ofNat (lamTree.getD 0 (codeExt2 g r0.val r1.val y0.val y1.val)) := by
        rw [ha]
        have hself : subsetsWithRem 2 [y0, y1] = [([y0, y1], [])] := rfl
        rw [hself]
        simp only [sumList, Int.add_zero]
        rw [hlam, hk2, show (2 : Nat) + 2 = 4 by rfl]
        simp only [List.cons_append, List.nil_append]
        rw [inducedCodeLen_4_shift1 code r0 r1 y0 y1]
      rw [hgap, hys]
      dsimp only [g]
      have hmul : ∀ a b : Int, wC * a * 2 * b = wC * (2 * a * b) := by
        intro a b; simp only [Int.mul_assoc]; rw [Int.mul_left_comm a 2 b]
      exact hmul _ _
    rw [hmid, sumList_smul]
    congr 1
    exact sumList_subsetsWithRem_4_6_eq_2_6 rem6 hrem6 (fun y0 y1 x0 x1 x2 x3 =>
      2 * (if isC then gapC_shr_sym g r0.val r1.val x0 x1 x2 x3 else gapN_pad g r0.val r1.val x0 x1 x2 x3) *
        Int.ofNat (lamTree.getD 0 (codeExt2 g r0.val r1.val y0 y1)))
  rw [hone i j hij_noedge, hone j i hji_noedge, ← Int.mul_add wC]
  congr 1
  rw [sumSubs2_6_add]
  apply sumSubs2_6_congr
  intro y0 y1 x0 x1 x2 x3
  dsimp only [g]
  have hgs : (if isC = true then gapC_shr_sym (gMatFn code) j.val i.val x0 x1 x2 x3
              else gapN_pad (gMatFn code) j.val i.val x0 x1 x2 x3) =
      (if isC = true then gapC_shr_sym (gMatFn code) i.val j.val x0 x1 x2 x3
       else gapN_pad (gMatFn code) i.val j.val x0 x1 x2 x3) := by
    cases isC
    · exact gapN_pad_symm (gMatFn code) i.val j.val x0 x1 x2 x3
    · exact gapC_shr_sym_symm (gMatFn code) i.val j.val x0 x1 x2 x3
  rw [hgs, codeExt2_swap (gMatFn code) i.val j.val y0 y1]
  have hl : Int.ofNat (lamTree.getD 0 (codeExt2 (gMatFn code) i.val j.val y0 y1)) +
      Int.ofNat (lamTree.getD 0 (perm2Code2 (codeExt2 (gMatFn code) i.val j.val y0 y1))) =
      Int.ofNat (lamAvg.getD 0 (codeExt2 (gMatFn code) i.val j.val y0 y1)) := by
    rw [hlamAvg _ (codeExt2_lt (gMatFn code) i.val j.val y0 y1)]; rfl
  rw [← Int.mul_add, hl]

private theorem loc_k2_d1_pair_helper (code : Nat) (l : FastLoc) (q qAvg : QMat)
    (hq : LocQValid l q) (isC : Bool)
    (hname : l.name = if isC then .C_reg else .N_reg)
    (ha : l.a = 2) (htc_eq : l.typeCode = 0) (hw : l.weight = 1)
    (hfam : l.fam = fun cy => famTree_2_4_0.getD 0 (cy >>> 1))
    (hqavg : ∀ fy fz, fy < 15 → fz < 15 →
      QMat.getRaw qAvg fy fz = qGetSym q fy fz + qGetSym q (nthDef 0 sig_2_4_0 fy) (nthDef 0 sig_2_4_0 fz))
    (i j : Fin 8) (rem6 : List (Fin 8)) (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    fastLocSingle l (hostAdj8 code) [i, j] rem6 + fastLocSingle l (hostAdj8 code) [j, i] rem6 =
    sumSubs1_6 (rem6.map Fin.val) (fun x0 v1 v2 v3 v4 v5 =>
      let p12 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v1 v2)
      let p13 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v1 v3)
      let p14 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v1 v4)
      let p15 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v1 v5)
      let p23 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v2 v3)
      let p24 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v2 v4)
      let p25 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v2 v5)
      let p34 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v3 v4)
      let p35 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v3 v5)
      let p45 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v4 v5)
      let qf p q' := qAvg.getRaw p q'
      let u2_4 x12 x13 x14 x23 x24 x34 := qf x12 x34 + qf x13 x24 + qf x14 x23
      8 * gapD1 isC g i.val j.val x0 *
        (u2_4 p23 p24 p25 p34 p35 p45 + u2_4 p13 p14 p15 p34 p35 p45 +
         u2_4 p12 p14 p15 p24 p25 p45 + u2_4 p12 p13 p15 p23 p25 p35 +
         u2_4 p12 p13 p14 p23 p24 p34)) := by
  intro g
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have hone : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastLocSingle l (hostAdj8 code) [r0, r1] rem6 =
      sumSubs1_6 (rem6.map Fin.val) (fun x0 v1 v2 v3 v4 v5 =>
        let p12 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1 v2)
        let p13 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1 v3)
        let p14 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1 v4)
        let p15 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1 v5)
        let p23 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v3)
        let p24 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v4)
        let p25 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v5)
        let p34 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3 v4)
        let p35 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3 v5)
        let p45 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v4 v5)
        let qf := qGetSym q
        let u2_4 x12 x13 x14 x23 x24 x34 := qf x12 x34 + qf x13 x24 + qf x14 x23
        8 * gapD1 isC g r0.val r1.val x0 *
          (u2_4 p23 p24 p25 p34 p35 p45 + u2_4 p13 p14 p15 p34 p35 p45 +
           u2_4 p12 p14 p15 p24 p25 p45 + u2_4 p12 p13 p15 p23 p25 p35 +
           u2_4 p12 p13 p14 p23 p24 p34)) := by
    intro r0 r1 hrd
    have hk2 : (specMeta l.name).1 = 2 := by rw [hname]; cases isC <;> rfl
    have hd1 : (specMeta l.name).2.1 = 1 := by rw [hname]; cases isC <;> rfl
    rw [fastLocSingle_eq_subsetsQ l q hq]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta l.name).1 == l.typeCode) = true := by
      rw [hk2, htc_eq, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a)) *
        factNat l.a * factNat l.a) = 4 := by rw [hk2, hd1, ha]; rfl
    have hk1 : ((specMeta l.name).1 == 1) = false := by rw [hk2]; rfl
    have hwi : Int.ofNat l.weight = 1 := by rw [hw]; rfl
    simp only [htc, ↓reduceIte, hmult, hwi, hk1, Bool.false_eq_true, Int.one_mul]
    rw [hd1]
    have hmid :
        sumList (subsetsWithRem 1 rem6) (fun dr =>
          fastRoleGapSum l.name (hostAdj8 code)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 * (4 : Int) *
            sumList (subsetsWithRem l.a dr.2) (fun y =>
              sumList (subsetsWithRem l.a y.2) (fun z =>
                qGetSym q
                  (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                    ((specMeta l.name).1 + l.a)))
                  (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
                    ((specMeta l.name).1 + l.a)))))) =
        sumList (subsetsWithRem 1 rem6) (fun dr =>
          match dr.1, dr.2 with
          | [x0], [v1, v2, v3, v4, v5] =>
            let p12 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1.val v2.val)
            let p13 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1.val v3.val)
            let p14 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1.val v4.val)
            let p15 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1.val v5.val)
            let p23 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2.val v3.val)
            let p24 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2.val v4.val)
            let p25 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2.val v5.val)
            let p34 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3.val v4.val)
            let p35 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3.val v5.val)
            let p45 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v4.val v5.val)
            let qf := qGetSym q
            let u2_4 x12 x13 x14 x23 x24 x34 := qf x12 x34 + qf x13 x24 + qf x14 x23
            8 * gapD1 isC g r0.val r1.val x0.val *
              (u2_4 p23 p24 p25 p34 p35 p45 + u2_4 p13 p14 p15 p34 p35 p45 +
               u2_4 p12 p14 p15 p24 p25 p45 + u2_4 p12 p13 p15 p23 p25 p35 +
               u2_4 p12 p13 p14 p23 p24 p34)
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 1 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r5⟩
      rcases ds with _ | ⟨x0, _ | _⟩ <;> simp at hsp
      have hr5_len : r5.length = 5 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r5 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩ <;> simp at hr5_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum l.name (hostAdj8 code) r0 r1 [x0] =
          gapD1 isC g r0.val r1.val x0.val := by
        rw [hname]; cases isC
        · exact gapD1_Nreg_eq code r0 r1 x0
        · exact gapD1_Creg_eq code r0 r1 x0
      have hdbl := sumList_subsetsWithRem_2_5_double [v1, v2, v3, v4, v5] rfl (qGetSym q) (qGetSym_symm q)
        (fun a b => famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val a b))
      dsimp only [List.map] at hdbl
      have hqsum : sumList (subsetsWithRem l.a [v1, v2, v3, v4, v5]) (fun y =>
          sumList (subsetsWithRem l.a y.2) (fun z =>
            qGetSym q
              (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta l.name).1 + l.a)))
              (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
                ((specMeta l.name).1 + l.a))))) =
          sumList (subsetsWithRem 2 [v1, v2, v3, v4, v5]) (fun yr =>
            sumList (subsetsWithRem 2 yr.2) (fun zr =>
              match yr.1, zr.1 with
              | [y0, y1], [z0, z1] =>
                qGetSym q (famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val y0.val y1.val))
                          (famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val z0.val z1.val))
              | _, _ => 0)) := by
        rw [ha]
        apply sumList_congr; intro yr hyr
        have hsp1 := subsetsWithRem_spec 2 [v1, v2, v3, v4, v5] hsp.1 yr hyr
        rcases yr with ⟨y, rem3⟩
        rcases y with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩ <;> simp at hsp1
        apply sumList_congr; intro zr hzr
        have hsp2 := subsetsWithRem_spec 2 rem3 hsp1.1 zr hzr
        rcases zr with ⟨z, _⟩
        rcases z with _ | ⟨z0, _ | ⟨z1, _ | _⟩⟩ <;> simp at hsp2
        dsimp only
        rw [hfam, hk2, show (2 : Nat) + 2 = 4 by rfl]
        simp only [List.cons_append, List.nil_append]
        rw [inducedCodeLen_4_shift1 code r0 r1 y0 y1, inducedCodeLen_4_shift1 code r0 r1 z0 z1]
      rw [hgap, Eq.trans hqsum hdbl]
      dsimp only [g, sumUnordPairs2_4]
      have hmul : ∀ a b : Int, a * 4 * (2 * b) = 8 * a * b := by
        intro a b
        rw [Int.mul_assoc a 4, ← Int.mul_assoc 4 2, show (4 : Int) * 2 = 8 by rfl,
            Int.mul_left_comm a 8 b, ← Int.mul_assoc 8 a b]
      exact hmul _ _
    exact Eq.trans hmid (sumList_subsetsWithRem_1_6 rem6 hrem6 (fun x0 v1 v2 v3 v4 v5 =>
      let p12 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1 v2)
      let p13 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1 v3)
      let p14 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1 v4)
      let p15 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v1 v5)
      let p23 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v3)
      let p24 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v4)
      let p25 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v5)
      let p34 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3 v4)
      let p35 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3 v5)
      let p45 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v4 v5)
      let qf := qGetSym q
      let u2_4 x12 x13 x14 x23 x24 x34 := qf x12 x34 + qf x13 x24 + qf x14 x23
      8 * gapD1 isC g r0.val r1.val x0 *
        (u2_4 p23 p24 p25 p34 p35 p45 + u2_4 p13 p14 p15 p34 p35 p45 +
         u2_4 p12 p14 p15 p24 p25 p45 + u2_4 p12 p13 p15 p23 p25 p35 +
         u2_4 p12 p13 p14 p23 p24 p34)))
  rw [hone i j hij_noedge, hone j i hji_noedge, sumSubs1_6_add]
  apply sumSubs1_6_congr
  intro x0 v1 v2 v3 v4 v5
  dsimp only [g]
  simp only [gapD1_symm isC (gMatFn code) i.val j.val x0, codeExt2_swap (gMatFn code) i.val j.val,
    sig_2_4_0_perm _ (codeExt2_lt (gMatFn code) i.val j.val _ _)]
  have hcell : ∀ a b c d : Nat,
      qGetSym q (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val a b))
                (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val c d)) +
      qGetSym q (nthDef 0 sig_2_4_0 (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val a b)))
                (nthDef 0 sig_2_4_0 (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val c d))) =
      qAvg.getRaw (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val a b))
                  (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val c d)) :=
    fun _ _ _ _ => (hqavg _ _ (famTree_2_4_0_lt_nf_15 _) (famTree_2_4_0_lt_nf_15 _)).symm
  rw [← Int.mul_add]
  congr 1
  simp only [← hcell]
  omega

private theorem loc_6_pair_eq (code : Nat) (i j : Fin 8) (rem6 : List (Fin 8))
    (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    fastLocSingle cert0253Locs[6] (hostAdj8 code) [i, j] rem6 +
      fastLocSingle cert0253Locs[6] (hostAdj8 code) [j, i] rem6 =
    sumSubs2_6 (rem6.map Fin.val) (fun x0 x1 v2 v3 v4 v5 =>
      let p23 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v2 v3)
      let p24 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v2 v4)
      let p25 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v2 v5)
      let p34 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v3 v4)
      let p35 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v3 v5)
      let p45 := famTree_2_4_0.getD 0 (codeExt2 g i.val j.val v4 v5)
      let qf := qm4_l6_avg.getRaw
      8 * gapC_hom g i.val j.val x0 x1 * (qf p23 p45 + qf p24 p35 + qf p25 p34)) := by
  intro g
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have hone : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastLocSingle cert0253Locs[6] (hostAdj8 code) [r0, r1] rem6 =
      sumSubs2_6 (rem6.map Fin.val) (fun x0 x1 v2 v3 v4 v5 =>
        let p23 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v3)
        let p24 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v4)
        let p25 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v5)
        let p34 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3 v4)
        let p35 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3 v5)
        let p45 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v4 v5)
        let qf := qGetSym qMat_l_6
        8 * gapC_hom g r0.val r1.val x0 x1 * (qf p23 p45 + qf p24 p35 + qf p25 p34)) := by
    intro r0 r1 hrd
    have hk2 : (specMeta cert0253Locs[6].name).1 = 2 := rfl
    have hd2 : (specMeta cert0253Locs[6].name).2.1 = 2 := rfl
    rw [fastLocSingle_eq_subsetsQ cert0253Locs[6] qMat_l_6 locQValid_6]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1]
        (specMeta cert0253Locs[6].name).1 == cert0253Locs[6].typeCode) = true := by
      rw [hk2, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta cert0253Locs[6].name).1 +
        (specMeta cert0253Locs[6].name).2.1 + 2 * cert0253Locs[6].a)) *
        factNat cert0253Locs[6].a * factNat cert0253Locs[6].a) = 4 := rfl
    have hk1 : ((specMeta cert0253Locs[6].name).1 == 1) = false := rfl
    have hw6 : Int.ofNat cert0253Locs[6].weight = 1 := rfl
    simp only [htc, ↓reduceIte, hmult, hw6, hk1, Bool.false_eq_true, Int.one_mul]
    rw [hd2]
    have hmid :
        sumList (subsetsWithRem 2 rem6) (fun dr =>
          fastRoleGapSum cert0253Locs[6].name (hostAdj8 code)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 * (4 : Int) *
            sumList (subsetsWithRem cert0253Locs[6].a dr.2) (fun y =>
              sumList (subsetsWithRem cert0253Locs[6].a y.2) (fun z =>
                qGetSym qMat_l_6
                  (cert0253Locs[6].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                    ((specMeta cert0253Locs[6].name).1 + cert0253Locs[6].a)))
                  (cert0253Locs[6].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
                    ((specMeta cert0253Locs[6].name).1 + cert0253Locs[6].a)))))) =
        sumList (subsetsWithRem 2 rem6) (fun dr =>
          match dr.1, dr.2 with
          | [x0, x1], [v2, v3, v4, v5] =>
            let p23 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2.val v3.val)
            let p24 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2.val v4.val)
            let p25 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2.val v5.val)
            let p34 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3.val v4.val)
            let p35 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3.val v5.val)
            let p45 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v4.val v5.val)
            let qf := qGetSym qMat_l_6
            8 * gapC_hom g r0.val r1.val x0.val x1.val * (qf p23 p45 + qf p24 p35 + qf p25 p34)
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 2 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r4⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hsp
      have hr4_len : r4.length = 4 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r4 with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩ <;> simp at hr4_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum cert0253Locs[6].name (hostAdj8 code) r0 r1 [x0, x1] =
          gapC_hom g r0.val r1.val x0.val x1.val := gapC_hom_eq code r0 r1 x0 x1
      have hdbl := sumList_subsetsWithRem_2_4_double [v2, v3, v4, v5] rfl (qGetSym qMat_l_6) (qGetSym_symm qMat_l_6)
        (fun a b => famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val a b))
      dsimp only [List.map, sumUnordPairs2_4] at hdbl
      have hqsum : sumList (subsetsWithRem cert0253Locs[6].a [v2, v3, v4, v5]) (fun y =>
          sumList (subsetsWithRem cert0253Locs[6].a y.2) (fun z =>
            qGetSym qMat_l_6
              (cert0253Locs[6].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta cert0253Locs[6].name).1 + cert0253Locs[6].a)))
              (cert0253Locs[6].fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
                ((specMeta cert0253Locs[6].name).1 + cert0253Locs[6].a))))) =
          sumList (subsetsWithRem 2 [v2, v3, v4, v5]) (fun yr =>
            sumList (subsetsWithRem 2 yr.2) (fun zr =>
              match yr.1, zr.1 with
              | [y0, y1], [z0, z1] =>
                qGetSym qMat_l_6 (famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val y0.val y1.val))
                                  (famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val z0.val z1.val))
              | _, _ => 0)) := by
        have ha6 : cert0253Locs[6].a = 2 := rfl
        rw [ha6]
        apply sumList_congr; intro yr hyr
        have hsp1 := subsetsWithRem_spec 2 [v2, v3, v4, v5] hsp.1 yr hyr
        rcases yr with ⟨y, rem2⟩
        rcases y with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩ <;> simp at hsp1
        apply sumList_congr; intro zr hzr
        have hsp2 := subsetsWithRem_spec 2 rem2 hsp1.1 zr hzr
        rcases zr with ⟨z, _⟩
        rcases z with _ | ⟨z0, _ | ⟨z1, _ | _⟩⟩ <;> simp at hsp2
        dsimp only
        change qGetSym qMat_l_6
          (famTree_2_4_0.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, r1, y0, y1] (2 + 2) >>> 1))
          (famTree_2_4_0.getD 0 (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) [r0, r1, z0, z1] (2 + 2) >>> 1)) = _
        rw [show (2 : Nat) + 2 = 4 by rfl, inducedCodeLen_4_shift1 code r0 r1 y0 y1,
            inducedCodeLen_4_shift1 code r0 r1 z0 z1]
      rw [hgap, Eq.trans hqsum hdbl]
      dsimp only [g]
      have hmul : ∀ a b : Int, a * 4 * (2 * b) = 8 * a * b := by
        intro a b
        rw [Int.mul_assoc a 4, ← Int.mul_assoc 4 2, show (4 : Int) * 2 = 8 by rfl,
            Int.mul_left_comm a 8 b, ← Int.mul_assoc 8 a b]
      exact hmul _ _
    exact Eq.trans hmid (sumList_subsetsWithRem_2_6 rem6 hrem6 (fun x0 x1 v2 v3 v4 v5 =>
      let p23 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v3)
      let p24 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v4)
      let p25 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v2 v5)
      let p34 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3 v4)
      let p35 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v3 v5)
      let p45 := famTree_2_4_0.getD 0 (codeExt2 g r0.val r1.val v4 v5)
      let qf := qGetSym qMat_l_6
      8 * gapC_hom g r0.val r1.val x0 x1 * (qf p23 p45 + qf p24 p35 + qf p25 p34)))
  rw [hone i j hij_noedge, hone j i hji_noedge, sumSubs2_6_add]
  apply sumSubs2_6_congr
  intro x0 x1 v2 v3 v4 v5
  dsimp only [g]
  simp only [gapC_hom_symm (gMatFn code) i.val j.val x0 x1, codeExt2_swap (gMatFn code) i.val j.val,
    sig_2_4_0_perm _ (codeExt2_lt (gMatFn code) i.val j.val _ _)]
  have hcell : ∀ a b c d : Nat,
      qGetSym qMat_l_6 (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val a b))
                       (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val c d)) +
      qGetSym qMat_l_6 (nthDef 0 sig_2_4_0 (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val a b)))
                       (nthDef 0 sig_2_4_0 (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val c d))) =
      qm4_l6_avg.getRaw (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val a b))
                        (famTree_2_4_0.getD 0 (codeExt2 (gMatFn code) i.val j.val c d)) :=
    fun _ _ _ _ => (qm4_l6_avg_eq _ _ (famTree_2_4_0_lt_nf_15 _) (famTree_2_4_0_lt_nf_15 _)).symm
  rw [← Int.mul_add]
  congr 1
  rw [← hcell v2 v3 v4 v5, ← hcell v2 v4 v3 v5, ← hcell v2 v5 v3 v4]
  omega

private theorem loc_2_3_pair_eq (code : Nat) (i j : Fin 8) (rem6 : List (Fin 8))
    (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    (fastLocSingle cert0253Locs[2] (hostAdj8 code) [i, j] rem6 +
     fastLocSingle cert0253Locs[2] (hostAdj8 code) [j, i] rem6) +
    (fastLocSingle cert0253Locs[3] (hostAdj8 code) [i, j] rem6 +
     fastLocSingle cert0253Locs[3] (hostAdj8 code) [j, i] rem6) =
    sumSubs3_6 (rem6.map Fin.val) (fun x0 x1 x2 y0 y1 y2 =>
      let fu := famTree_2_3_0.getD 0 (codeExt1 g i.val j.val y0)
      let fv := famTree_2_3_0.getD 0 (codeExt1 g i.val j.val y1)
      let fw := famTree_2_3_0.getD 0 (codeExt1 g i.val j.val y2)
      2 * (gapC_shr_u g i.val j.val x0 x1 x2 *
             (qm2_l23A.getRaw fu fv + qm2_l23A.getRaw fu fw + qm2_l23A.getRaw fv fw) +
           gapC_shr_u g j.val i.val x0 x1 x2 *
             (qm2_l23B.getRaw fu fv + qm2_l23B.getRaw fu fw + qm2_l23B.getRaw fv fw))) := by
  intro g
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have hhelper : ∀ (l : FastLoc) (q : QMat) (hq : LocQValid l q) (is2 : Bool),
      l.name = (if is2 then .C_shr_u else .C_shr_w) →
      l.a = 1 → l.typeCode = 0 → l.weight = 1 →
      l.fam = (fun cy => famTree_2_3_0.getD 0 (cy >>> 1)) →
      ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastLocSingle l (hostAdj8 code) [r0, r1] rem6 =
      sumSubs3_6 (rem6.map Fin.val) (fun x0 x1 x2 y0 y1 y2 =>
        let fu := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y0)
        let fv := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y1)
        let fw := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y2)
        2 * ((if is2 then gapC_shr_u g r0.val r1.val x0 x1 x2 else gapC_shr_u g r1.val r0.val x0 x1 x2) *
          (qGetSym q fu fv + qGetSym q fu fw + qGetSym q fv fw))) := by
    intro l q hq is2 hname ha htc_eq hw hfam r0 r1 hrd
    have hk2 : (specMeta l.name).1 = 2 := by rw [hname]; cases is2 <;> rfl
    have hd3 : (specMeta l.name).2.1 = 3 := by rw [hname]; cases is2 <;> rfl
    rw [fastLocSingle_eq_subsetsQ l q hq]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta l.name).1 == l.typeCode) = true := by
      rw [hk2, htc_eq, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a)) *
        factNat l.a * factNat l.a) = 1 := by rw [hk2, hd3, ha]; rfl
    have hk1 : ((specMeta l.name).1 == 1) = false := by rw [hk2]; rfl
    have hwi : Int.ofNat l.weight = 1 := by rw [hw]; rfl
    simp only [htc, ↓reduceIte, hmult, hwi, hk1, Bool.false_eq_true, Int.one_mul, Int.mul_one]
    rw [hd3]
    have hmid :
        sumList (subsetsWithRem 3 rem6) (fun dr =>
          fastRoleGapSum l.name (hostAdj8 code)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 *
            sumList (subsetsWithRem l.a dr.2) (fun y =>
              sumList (subsetsWithRem l.a y.2) (fun z =>
                qGetSym q
                  (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                    ((specMeta l.name).1 + l.a)))
                  (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
                    ((specMeta l.name).1 + l.a)))))) =
        sumList (subsetsWithRem 3 rem6) (fun dr =>
          match dr.1, dr.2 with
          | [x0, x1, x2], [y0, y1, y2] =>
            let fu := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y0.val)
            let fv := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y1.val)
            let fw := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y2.val)
            2 * ((if is2 then gapC_shr_u g r0.val r1.val x0.val x1.val x2.val
                  else gapC_shr_u g r1.val r0.val x0.val x1.val x2.val) *
              (qGetSym q fu fv + qGetSym q fu fw + qGetSym q fv fw))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 3 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r3⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hsp
      have hr3_len : r3.length = 3 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r3 with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hr3_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum l.name (hostAdj8 code) r0 r1 [x0, x1, x2] =
          (if is2 then gapC_shr_u g r0.val r1.val x0.val x1.val x2.val
           else gapC_shr_u g r1.val r0.val x0.val x1.val x2.val) := by
        rw [hname]; cases is2
        · exact gapC_shr_w_eq code r0 r1 x0 x1 x2
        · exact gapC_shr_u_eq code r0 r1 x0 x1 x2
      have hdbl := sumList_subsetsWithRem_1_3_double [y0, y1, y2] rfl (qGetSym q) (qGetSym_symm q)
        (fun a => famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val a))
      dsimp only [List.map] at hdbl
      have hqsum : sumList (subsetsWithRem l.a [y0, y1, y2]) (fun y =>
          sumList (subsetsWithRem l.a y.2) (fun z =>
            qGetSym q
              (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta l.name).1 + l.a)))
              (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
                ((specMeta l.name).1 + l.a))))) =
          sumList (subsetsWithRem 1 [y0, y1, y2]) (fun (y, rem2) =>
            sumList (subsetsWithRem 1 rem2) (fun (z, _) =>
              match y, z with
              | [u0], [v0] =>
                qGetSym q (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val u0.val))
                          (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val v0.val))
              | _, _ => 0)) := by
        rw [ha]
        apply sumList_congr; intro yr hyr
        have hsp1 := subsetsWithRem_spec 1 [y0, y1, y2] hsp.1 yr hyr
        rcases yr with ⟨y, rem2⟩
        rcases y with _ | ⟨u0, _ | _⟩ <;> simp at hsp1
        apply sumList_congr; intro zr hzr
        have hsp2 := subsetsWithRem_spec 1 rem2 hsp1.1 zr hzr
        rcases zr with ⟨z, _⟩
        rcases z with _ | ⟨v0, _ | _⟩ <;> simp at hsp2
        dsimp only
        rw [hfam, hk2, show (2 : Nat) + 1 = 3 by rfl]
        simp only [List.cons_append, List.nil_append]
        rw [inducedCodeLen_3_shift1 code r0 r1 u0, inducedCodeLen_3_shift1 code r0 r1 v0]
      rw [hgap, Eq.trans hqsum hdbl]
      dsimp only [g]
      exact Int.mul_left_comm _ 2 _
    exact Eq.trans hmid (sumList_subsetsWithRem_3_6 rem6 hrem6 (fun x0 x1 x2 y0 y1 y2 =>
      let fu := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y0)
      let fv := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y1)
      let fw := famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y2)
      2 * ((if is2 then gapC_shr_u g r0.val r1.val x0 x1 x2 else gapC_shr_u g r1.val r0.val x0 x1 x2) *
        (qGetSym q fu fv + qGetSym q fu fw + qGetSym q fv fw))))
  have hl2 := hhelper cert0253Locs[2] qMat_l_2 locQValid_2 true rfl rfl rfl rfl rfl
  have hl3 := hhelper cert0253Locs[3] qMat_l_3 locQValid_3 false rfl rfl rfl rfl rfl
  rw [hl2 i j hij_noedge, hl2 j i hji_noedge, hl3 i j hij_noedge, hl3 j i hji_noedge]
  have hreord : ∀ u1 v1 u2 v2 : Int, (u1 + v1) + (u2 + v2) = (u1 + v2) + (u2 + v1) := by omega
  rw [hreord, sumSubs3_6_add, sumSubs3_6_add, sumSubs3_6_add]
  apply sumSubs3_6_congr
  intro x0 x1 x2 y0 y1 y2
  dsimp only [g]
  simp only [↓reduceIte, Bool.false_eq_true, codeExt1_swap (gMatFn code) i.val j.val,
    sig_2_3_0_perm _ (codeExt1_lt (gMatFn code) i.val j.val _)]
  have hqA := fun cx cy => (qm2_l23A_eq (famTree_2_3_0.getD 0 cx) (famTree_2_3_0.getD 0 cy) (famTree_2_3_0_lt_nf_4 _) (famTree_2_3_0_lt_nf_4 _)).symm
  have hqB := fun cx cy => (qm2_l23B_eq (famTree_2_3_0.getD 0 cx) (famTree_2_3_0.getD 0 cy) (famTree_2_3_0_lt_nf_4 _) (famTree_2_3_0_lt_nf_4 _)).symm
  let fu := famTree_2_3_0.getD 0 (codeExt1 (gMatFn code) i.val j.val y0)
  let fv := famTree_2_3_0.getD 0 (codeExt1 (gMatFn code) i.val j.val y1)
  let fw := famTree_2_3_0.getD 0 (codeExt1 (gMatFn code) i.val j.val y2)
  have hA1 := hqA (codeExt1 (gMatFn code) i.val j.val y0) (codeExt1 (gMatFn code) i.val j.val y1)
  have hA2 := hqA (codeExt1 (gMatFn code) i.val j.val y0) (codeExt1 (gMatFn code) i.val j.val y2)
  have hA3 := hqA (codeExt1 (gMatFn code) i.val j.val y1) (codeExt1 (gMatFn code) i.val j.val y2)
  have hB1 := hqB (codeExt1 (gMatFn code) i.val j.val y0) (codeExt1 (gMatFn code) i.val j.val y1)
  have hB2 := hqB (codeExt1 (gMatFn code) i.val j.val y0) (codeExt1 (gMatFn code) i.val j.val y2)
  have hB3 := hqB (codeExt1 (gMatFn code) i.val j.val y1) (codeExt1 (gMatFn code) i.val j.val y2)
  have hfac : ∀ (c1 c2 q1 q2 q3 q4 : Int),
      (2 * (c1 * q1) + 2 * (c1 * q2)) + (2 * (c2 * q3) + 2 * (c2 * q4)) =
      2 * (c1 * (q1 + q2) + c2 * (q3 + q4)) := by
    intro c1 c2 q1 q2 q3 q4; simp only [Int.mul_add]
  rw [hfac]
  congr 1
  rw [← hA1, ← hA2, ← hA3, ← hB1, ← hB2, ← hB3]
  have hsum : ∀ x1 y1 z1 x2 y2 z2 : Int,
      (x1 + y1 + z1) + (x2 + y2 + z2) = (x1 + x2) + (y1 + y2) + (z1 + z2) := by omega
  rw [hsum (qGetSym qMat_l_2 fu fv), hsum (qGetSym qMat_l_3 fu fv)]

private theorem loc_k2_d4_pair_helper (code : Nat) (l : FastLoc) (q qAvg : QMat)
    (hq : LocQValid l q) (isC : Bool)
    (hname : l.name = if isC then .C_shr_sym else .N_pad)
    (ha : l.a = 1) (htc_eq : l.typeCode = 0) (hw : l.weight = 1)
    (hfam : l.fam = fun cy => famTree_2_3_0.getD 0 (cy >>> 1))
    (hqavg : ∀ fy fz, fy < 4 → fz < 4 →
      QMat.getRaw qAvg fy fz = qGetSym q fy fz + qGetSym q (nthDef 0 sig_2_3_0 fy) (nthDef 0 sig_2_3_0 fz))
    (i j : Fin 8) (rem6 : List (Fin 8)) (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    fastLocSingle l (hostAdj8 code) [i, j] rem6 + fastLocSingle l (hostAdj8 code) [j, i] rem6 =
    sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
      2 * (if isC then gapC_shr_sym g i.val j.val x0 x1 x2 x3 else gapN_pad g i.val j.val x0 x1 x2 x3) *
        qAvg.getRaw (famTree_2_3_0.getD 0 (codeExt1 g i.val j.val y0))
                    (famTree_2_3_0.getD 0 (codeExt1 g i.val j.val y1))) := by
  intro g
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have hone : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastLocSingle l (hostAdj8 code) [r0, r1] rem6 =
      sumSubs2_6 (rem6.map Fin.val) (fun y0 y1 x0 x1 x2 x3 =>
        2 * (if isC then gapC_shr_sym g r0.val r1.val x0 x1 x2 x3 else gapN_pad g r0.val r1.val x0 x1 x2 x3) *
          qGetSym q (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y0))
                    (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y1))) := by
    intro r0 r1 hrd
    have hk2 : (specMeta l.name).1 = 2 := by rw [hname]; cases isC <;> rfl
    have hd4 : (specMeta l.name).2.1 = 4 := by rw [hname]; cases isC <;> rfl
    rw [fastLocSingle_eq_subsetsQ l q hq]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta l.name).1 == l.typeCode) = true := by
      rw [hk2, htc_eq, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a)) *
        factNat l.a * factNat l.a) = 1 := by rw [hk2, hd4, ha]; rfl
    have hk1 : ((specMeta l.name).1 == 1) = false := by rw [hk2]; rfl
    have hwi : Int.ofNat l.weight = 1 := by rw [hw]; rfl
    simp only [htc, ↓reduceIte, hmult, hwi, hk1, Bool.false_eq_true, Int.one_mul, Int.mul_one]
    rw [hd4]
    have hmid :
        sumList (subsetsWithRem 4 rem6) (fun dr =>
          fastRoleGapSum l.name (hostAdj8 code)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
              (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) dr.1 *
            sumList (subsetsWithRem l.a dr.2) (fun y =>
              sumList (subsetsWithRem l.a y.2) (fun z =>
                qGetSym q
                  (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                    ((specMeta l.name).1 + l.a)))
                  (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
                    ((specMeta l.name).1 + l.a)))))) =
        sumList (subsetsWithRem 4 rem6) (fun dr =>
          match dr.1, dr.2 with
          | [x0, x1, x2, x3], [y0, y1] =>
            2 * (if isC then gapC_shr_sym g r0.val r1.val x0.val x1.val x2.val x3.val
                 else gapN_pad g r0.val r1.val x0.val x1.val x2.val x3.val) *
              qGetSym q (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y0.val))
                        (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y1.val))
          | _, _ => 0) := by
      apply sumList_congr; intro dr hdr
      have hsp := subsetsWithRem_spec 4 rem6 hrem_nod dr hdr
      rcases dr with ⟨ds, r2⟩
      rcases ds with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hsp
      have hr2_len : r2.length = 2 := by
        have hl := hsp.2.length_eq; rw [hrem6] at hl; simp at hl; omega
      rcases r2 with _ | ⟨y0, _ | ⟨y1, _ | _⟩⟩ <;> simp at hr2_len
      dsimp only [nthDef]
      have hgap : fastRoleGapSum l.name (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
          (if isC then gapC_shr_sym g r0.val r1.val x0.val x1.val x2.val x3.val
           else gapN_pad g r0.val r1.val x0.val x1.val x2.val x3.val) := by
        rw [hname]; cases isC
        · exact gapN_pad_eq code r0 r1 x0 x1 x2 x3
        · exact gapC_shr_sym_eq code r0 r1 x0 x1 x2 x3
      have hdbl := sumList_subsetsWithRem_1_2_double [y0, y1] rfl (qGetSym q) (qGetSym_symm q)
        (fun a => famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val a))
      dsimp only [List.map] at hdbl
      have hqsum : sumList (subsetsWithRem l.a [y0, y1]) (fun y =>
          sumList (subsetsWithRem l.a y.2) (fun z =>
            qGetSym q
              (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
                ((specMeta l.name).1 + l.a)))
              (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
                ((specMeta l.name).1 + l.a))))) =
          sumList (subsetsWithRem 1 [y0, y1]) (fun yr =>
            sumList (subsetsWithRem 1 yr.2) (fun zr =>
              match yr.1, zr.1 with
              | [z0], [z1] =>
                qGetSym q (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val z0.val))
                          (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val z1.val))
              | _, _ => 0)) := by
        rw [ha]
        apply sumList_congr; intro yr hyr
        have hsp1 := subsetsWithRem_spec 1 [y0, y1] hsp.1 yr hyr
        rcases yr with ⟨y, rem1⟩
        rcases y with _ | ⟨z0, _ | _⟩ <;> simp at hsp1
        apply sumList_congr; intro zr hzr
        have hsp2 := subsetsWithRem_spec 1 rem1 hsp1.1 zr hzr
        rcases zr with ⟨z, _⟩
        rcases z with _ | ⟨z1, _ | _⟩ <;> simp at hsp2
        dsimp only
        rw [hfam, hk2, show (2 : Nat) + 1 = 3 by rfl]
        simp only [List.cons_append, List.nil_append]
        rw [inducedCodeLen_3_shift1 code r0 r1 z0, inducedCodeLen_3_shift1 code r0 r1 z1]
      rw [hgap, Eq.trans hqsum hdbl]
      dsimp only [g]
      rw [Int.mul_left_comm _ 2, ← Int.mul_assoc]
    exact Eq.trans hmid (sumList_subsetsWithRem_4_6_eq_2_6 rem6 hrem6 (fun y0 y1 x0 x1 x2 x3 =>
      2 * (if isC then gapC_shr_sym g r0.val r1.val x0 x1 x2 x3 else gapN_pad g r0.val r1.val x0 x1 x2 x3) *
        qGetSym q (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y0))
                  (famTree_2_3_0.getD 0 (codeExt1 g r0.val r1.val y1))))
  rw [hone i j hij_noedge, hone j i hji_noedge, sumSubs2_6_add]
  apply sumSubs2_6_congr
  intro y0 y1 x0 x1 x2 x3
  dsimp only [g]
  have hgs : (if isC = true then gapC_shr_sym (gMatFn code) j.val i.val x0 x1 x2 x3
              else gapN_pad (gMatFn code) j.val i.val x0 x1 x2 x3) =
      (if isC = true then gapC_shr_sym (gMatFn code) i.val j.val x0 x1 x2 x3
       else gapN_pad (gMatFn code) i.val j.val x0 x1 x2 x3) := by
    cases isC
    · exact gapN_pad_symm (gMatFn code) i.val j.val x0 x1 x2 x3
    · exact gapC_shr_sym_symm (gMatFn code) i.val j.val x0 x1 x2 x3
  rw [hgs, codeExt1_swap (gMatFn code) i.val j.val y0, codeExt1_swap (gMatFn code) i.val j.val y1,
      sig_2_3_0_perm _ (codeExt1_lt (gMatFn code) i.val j.val y0),
      sig_2_3_0_perm _ (codeExt1_lt (gMatFn code) i.val j.val y1)]
  rw [← Int.mul_add, ← hqavg _ _ (famTree_2_3_0_lt_nf_4 _) (famTree_2_3_0_lt_nf_4 _)]

private theorem loc_k2_d0_pair_helper (code : Nat) (l : FastLoc) (q qAvg : QMat)
    (hq : LocQValid l q) (isC : Bool)
    (hname : l.name = if isC then .C_sq else .N_sq)
    (ha : l.a = 3) (htc_eq : l.typeCode = 0) (hw : l.weight = 1)
    (hfam : l.fam = fun cy => famTree_2_5_0.getD 0 (cy >>> 1))
    (hqavg : ∀ fy fz, fy < 57 → fz < 57 →
      qGetSym qAvg fy fz = qGetSym q fy fz + qGetSym q (nthDef 0 sig_2_5_0 fy) (nthDef 0 sig_2_5_0 fz))
    (i j : Fin 8) (rem6 : List (Fin 8)) (hrem6 : rem6.length = 6) (hrem_nod : rem6.Nodup)
    (hij_noedge : gMatFn code i.val j.val = false) :
    let g := gMatFn code
    fastLocSingle l (hostAdj8 code) [i, j] rem6 + fastLocSingle l (hostAdj8 code) [j, i] rem6 =
    1440000 * sumUnord3_6 (rem6.map Fin.val) (fun y0 y1 y2 z0 z1 z2 =>
      qGetSym qAvg (famTree_2_5_0.getD 0 (codeExt3 g i.val j.val y0 y1 y2))
                   (famTree_2_5_0.getD 0 (codeExt3 g i.val j.val z0 z1 z2))) := by
  intro g
  have hji_noedge : g j.val i.val = false := by
    dsimp only [g]
    rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
    exact hij_noedge
  have hone : ∀ r0 r1 : Fin 8, g r0.val r1.val = false →
      fastLocSingle l (hostAdj8 code) [r0, r1] rem6 =
      1440000 * sumUnord3_6 (rem6.map Fin.val) (fun y0 y1 y2 z0 z1 z2 =>
        qGetSym q (famTree_2_5_0.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2))
                  (famTree_2_5_0.getD 0 (codeExt3 g r0.val r1.val z0 z1 z2))) := by
    intro r0 r1 hrd
    have hk2 : (specMeta l.name).1 = 2 := by rw [hname]; cases isC <;> rfl
    have hd0 : (specMeta l.name).2.1 = 0 := by rw [hname]; cases isC <;> rfl
    rw [fastLocSingle_eq_subsetsQ l q hq]
    have htc : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] (specMeta l.name).1 == l.typeCode) = true := by
      rw [hk2, htc_eq, inducedCodeLen_2_eq code r0 r1]; dsimp only [g] at hrd; rw [hrd]; rfl
    have hmult : Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a)) *
        factNat l.a * factNat l.a) = 36 := by rw [hk2, hd0, ha]; rfl
    have hk1 : ((specMeta l.name).1 == 1) = false := by rw [hk2]; rfl
    have hwi : Int.ofNat l.weight = 1 := by rw [hw]; rfl
    simp only [htc, ↓reduceIte, hmult, hwi, hk1, Bool.false_eq_true, Int.one_mul]
    rw [hd0]
    have hsub0 : subsetsWithRem 0 rem6 = [([], rem6)] := by cases rem6 <;> rfl
    rw [hsub0]
    simp only [sumList, Int.add_zero]
    have hgap : fastRoleGapSum l.name (hostAdj8 code)
        (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 0)
        (nthDef ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ [r0, r1] 1) [] = 20000 := by
      rw [hname]; cases isC <;> rfl
    rw [hgap]
    have hdbl := sumList_subsetsWithRem_3_6_double rem6 hrem6 (qGetSym q) (qGetSym_symm q)
      (fun y0 y1 y2 => famTree_2_5_0.getD 0 (codeExt3 g r0.val r1.val y0 y1 y2))
    have hqsum : sumList (subsetsWithRem l.a rem6) (fun y =>
        sumList (subsetsWithRem l.a y.2) (fun z =>
          qGetSym q
            (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ y.1)
              ((specMeta l.name).1 + l.a)))
            (l.fam (inducedCodeLen ⟨0, fastLocSingle_eq_subsetsQ._proof_3⟩ (hostAdj8 code) ([r0, r1] ++ z.1)
              ((specMeta l.name).1 + l.a))))) =
        sumList (subsetsWithRem 3 rem6) (fun (y, rem3) =>
          sumList (subsetsWithRem 3 rem3) (fun (z, _) =>
            match y, z with
            | [y0, y1, y2], [z0, z1, z2] =>
              qGetSym q (famTree_2_5_0.getD 0 (codeExt3 g r0.val r1.val y0.val y1.val y2.val))
                        (famTree_2_5_0.getD 0 (codeExt3 g r0.val r1.val z0.val z1.val z2.val))
            | _, _ => 0)) := by
      rw [ha]
      apply sumList_congr; intro yr hyr
      have hsp1 := subsetsWithRem_spec 3 rem6 hrem_nod yr hyr
      rcases yr with ⟨y, rem3⟩
      rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hsp1
      apply sumList_congr; intro zr hzr
      have hsp2 := subsetsWithRem_spec 3 rem3 hsp1.1 zr hzr
      rcases zr with ⟨z, _⟩
      rcases z with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | _⟩⟩⟩ <;> simp at hsp2
      dsimp only
      rw [hfam, hk2, show (2 : Nat) + 3 = 5 by rfl]
      simp only [List.cons_append, List.nil_append]
      rw [inducedCodeLen_5_shift1 code r0 r1 y0 y1 y2, inducedCodeLen_5_shift1 code r0 r1 z0 z1 z2]
    rw [Eq.trans hqsum hdbl, ← Int.mul_assoc, show (20000 : Int) * 36 * 2 = 1440000 by rfl]
  rw [hone i j hij_noedge, hone j i hji_noedge, ← Int.mul_add]
  congr 1
  rcases (rem6.map Fin.val) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f', _ | _⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumUnord3_6]
  have hperm_node : ∀ y0 y1 y2,
      famTree_2_5_0.getD 0 (codeExt3 g j.val i.val y0 y1 y2) =
        nthDef 0 sig_2_5_0 (famTree_2_5_0.getD 0 (codeExt3 g i.val j.val y0 y1 y2)) := by
    intro y0 y1 y2
    dsimp only [g]
    rw [codeExt3_swap (gMatFn code) i.val j.val y0 y1 y2]
    exact sig_2_5_0_perm _ (codeExt3_lt (gMatFn code) i.val j.val y0 y1 y2)
  simp only [hperm_node]
  have hq_pair : ∀ fy fz : Nat, fy < 57 → fz < 57 →
      qGetSym q fy fz + qGetSym q (nthDef 0 sig_2_5_0 fy) (nthDef 0 sig_2_5_0 fz) = qGetSym qAvg fy fz :=
    fun fy fz hfy hfz => (hqavg fy fz hfy hfz).symm
  simp only [← hq_pair _ _ (famTree_2_5_0_lt_nf_57 _) (famTree_2_5_0_lt_nf_57 _)]
  omega

private theorem evalK2PairFalse_eq (code : Nat) (i j a b c d e f : Fin 8)
    (hrem_ij : ((List.finRange 8).erase i).erase j = [a, b, c, d, e, f])
    (hrem_ji : ((List.finRange 8).erase j).erase i = [a, b, c, d, e, f])
    (hij_noedge : gMatFn code i.val j.val = false) :
    let rem6 := [a, b, c, d, e, f]
    let f1b1 r0 r1 :=
      Int.ofNat (factNat cert0253Blocks[1]!.a * factNat cert0253Blocks[1]!.a * cert0253Blocks[1]!.weight) *
        (if (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] cert0253Blocks[1]!.k == cert0253Blocks[1]!.typeCode) = true then
          sumList (subsetsWithRem cert0253Blocks[1]!.a rem6) (fun yr =>
            sumList (subsetsWithRem cert0253Blocks[1]!.a yr.2) (fun zr =>
              qGetSym qMat_b_1
                (cert0253Blocks[1]!.fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ yr.1) (cert0253Blocks[1]!.k + cert0253Blocks[1]!.a)))
                (cert0253Blocks[1]!.fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ zr.1) (cert0253Blocks[1]!.k + cert0253Blocks[1]!.a)))))
        else 0)
    let consC := cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some true)
    let locsC := cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some true)
    let consN := cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some false)
    let locsN := cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some false)
    (f1b1 i j + f1b1 j i) +
      bucketMax { cVal := fastPairBucketFromLists consC locsC (hostAdj8 code) i j
                  nVal := fastPairBucketFromLists consN locsN (hostAdj8 code) i j
                  chooseC := false } =
      evalK2PairFalse (gMatFn code) i.val j.val a.val b.val c.val d.val e.val f.val := by
  intro rem6 f1b1 consC locsC consN locsN
  have hnod : rem6.Nodup := by
    have hn := ((List.nodup_finRange 8).erase i).erase j
    rw [hrem_ij] at hn; exact hn
  have hrem_map : rem6.map Fin.val = [a.val, b.val, c.val, d.val, e.val, f.val] := rfl
  have hb1 := block_k2_pair_helper code (cert0253Blocks[1]!) qMat_b_1 blockQValid_1
    famTree_2_5_0 57 sig_2_5_0 qm6_b1_avg 0 rfl rfl rfl rfl rfl
    famTree_2_5_0_lt_nf_57 sig_2_5_0_perm qm6_b1_avg_eq i j rem6 rfl hnod
  dsimp only at hb1
  have hcond : ((if gMatFn code i.val j.val = true then 1 else 0) == 0) = true := by
    rw [hij_noedge]; rfl
  rw [hcond, hrem_map] at hb1
  simp only [↓reduceIte, sumUnord3_6] at hb1
  have hconsC_list : consC = [cert0253Cons[5], cert0253Cons[7], cert0253Cons[8], cert0253Cons[9],
      cert0253Cons[10], cert0253Cons[12], cert0253Cons[14]] := rfl
  have hlocsC_list : locsC = [cert0253Locs[0], cert0253Locs[2], cert0253Locs[3], cert0253Locs[4],
      cert0253Locs[6], cert0253Locs[11]] := rfl
  have hconsN_list : consN = [cert0253Cons[6], cert0253Cons[11], cert0253Cons[13]] := rfl
  have hlocsN_list : locsN = [cert0253Locs[1], cert0253Locs[5], cert0253Locs[12]] := rfl
  have hc1C := cons_k2_d1_pair_helper code cert0253Cons[5] cert0253Cons[12] consLamTree_5 lam5_avg
    consLamBST_2_7_C true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl lam5_avg_eq i j rem6 rfl hnod hij_noedge
  have hc2C := cons_10_14_pair_eq code i j rem6 rfl hnod hij_noedge
  have hc3C := cons_7_8_pair_eq code i j rem6 rfl hnod hij_noedge
  have hc4C := cons_k2_d4_pair_helper code cert0253Cons[9] consLamTree_9 lam9_avg true rfl rfl rfl rfl rfl
    lam9_avg_eq i j rem6 rfl hnod hij_noedge
  have hl1C := loc_k2_d1_pair_helper code cert0253Locs[0] qMat_l_0 qm4_l0_avg locQValid_0 true rfl rfl rfl rfl rfl
    qm4_l0_avg_eq i j rem6 rfl hnod hij_noedge
  have hl2C := loc_6_pair_eq code i j rem6 rfl hnod hij_noedge
  have hl3C := loc_2_3_pair_eq code i j rem6 rfl hnod hij_noedge
  have hl4C := loc_k2_d4_pair_helper code cert0253Locs[4] qMat_l_4 qm2_l4_avg locQValid_4 true rfl rfl rfl rfl rfl
    qm2_l4_avg_eq i j rem6 rfl hnod hij_noedge
  have hl11 := loc_k2_d0_pair_helper code cert0253Locs[11] qMat_l_11 qm6_l11_avg locQValid_11 true rfl rfl rfl rfl rfl
    qm6_l11_avg_eq i j rem6 rfl hnod hij_noedge
  have hc1N := cons_k2_d1_pair_helper code cert0253Cons[6] cert0253Cons[13] consLamTree_6 lam6_avg
    consLamBST_2_7_N false rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl lam6_avg_eq i j rem6 rfl hnod hij_noedge
  have hc4N := cons_k2_d4_pair_helper code cert0253Cons[11] consLamTree_11 lam11_avg false rfl rfl rfl rfl rfl
    lam11_avg_eq i j rem6 rfl hnod hij_noedge
  have hl1N := loc_k2_d1_pair_helper code cert0253Locs[1] qMat_l_1 qm4_l1_avg locQValid_1 false rfl rfl rfl rfl rfl
    qm4_l1_avg_eq i j rem6 rfl hnod hij_noedge
  have hl4N := loc_k2_d4_pair_helper code cert0253Locs[5] qMat_l_5 qm2_l5_avg locQValid_5 false rfl rfl rfl rfl rfl
    qm2_l5_avg_eq i j rem6 rfl hnod hij_noedge
  have hl12 := loc_k2_d0_pair_helper code cert0253Locs[12] qMat_l_12 qm6_l12_avg locQValid_12 false rfl rfl rfl rfl rfl
    qm6_l12_avg_eq i j rem6 rfl hnod hij_noedge
  rw [hrem_map] at hc1C hc2C hc3C hc4C hl1C hl2C hl3C hl4C hl11 hc1N hc4N hl1N hl4N hl12
  have hcVal : fastPairBucketFromLists consC locsC (hostAdj8 code) i j =
      (let g := gMatFn code
       let wC : Int := 1000000000000000000000000
       let ca := codeExt1 g i.val j.val a.val; let cb := codeExt1 g i.val j.val b.val; let cc := codeExt1 g i.val j.val c.val
       let cd := codeExt1 g i.val j.val d.val; let ce := codeExt1 g i.val j.val e.val; let cf := codeExt1 g i.val j.val f.val
       let fa := famTree_2_3_0.getD 0 ca; let fb := famTree_2_3_0.getD 0 cb
       let fc := famTree_2_3_0.getD 0 cc; let fd := famTree_2_3_0.getD 0 cd
       let fe := famTree_2_3_0.getD 0 ce; let ff := famTree_2_3_0.getD 0 cf
       let c2ab := ca + 4 * cb + (if g a.val b.val then 16 else 0)
       let c2ac := ca + 4 * cc + (if g a.val c.val then 16 else 0)
       let c2ad := ca + 4 * cd + (if g a.val d.val then 16 else 0)
       let c2ae := ca + 4 * ce + (if g a.val e.val then 16 else 0)
       let c2af := ca + 4 * cf + (if g a.val f.val then 16 else 0)
       let c2bc := cb + 4 * cc + (if g b.val c.val then 16 else 0)
       let c2bd := cb + 4 * cd + (if g b.val d.val then 16 else 0)
       let c2be := cb + 4 * ce + (if g b.val e.val then 16 else 0)
       let c2bf := cb + 4 * cf + (if g b.val f.val then 16 else 0)
       let c2cd := cc + 4 * cd + (if g c.val d.val then 16 else 0)
       let c2ce := cc + 4 * ce + (if g c.val e.val then 16 else 0)
       let c2cf := cc + 4 * cf + (if g c.val f.val then 16 else 0)
       let c2de := cd + 4 * ce + (if g d.val e.val then 16 else 0)
       let c2df := cd + 4 * cf + (if g d.val f.val then 16 else 0)
       let c2ef := ce + 4 * cf + (if g e.val f.val then 16 else 0)
       let p4ab := famTree_2_4_0.getD 0 c2ab; let p4ac := famTree_2_4_0.getD 0 c2ac
       let p4ad := famTree_2_4_0.getD 0 c2ad; let p4ae := famTree_2_4_0.getD 0 c2ae
       let p4af := famTree_2_4_0.getD 0 c2af; let p4bc := famTree_2_4_0.getD 0 c2bc
       let p4bd := famTree_2_4_0.getD 0 c2bd; let p4be := famTree_2_4_0.getD 0 c2be
       let p4bf := famTree_2_4_0.getD 0 c2bf; let p4cd := famTree_2_4_0.getD 0 c2cd
       let p4ce := famTree_2_4_0.getD 0 c2ce; let p4cf := famTree_2_4_0.getD 0 c2cf
       let p4de := famTree_2_4_0.getD 0 c2de; let p4df := famTree_2_4_0.getD 0 c2df
       let p4ef := famTree_2_4_0.getD 0 c2ef
       let c3abc := c2ab + 32 * cc + (if g a.val c.val then 128 else 0) + (if g b.val c.val then 256 else 0)
       let c3abd := c2ab + 32 * cd + (if g a.val d.val then 128 else 0) + (if g b.val d.val then 256 else 0)
       let c3abe := c2ab + 32 * ce + (if g a.val e.val then 128 else 0) + (if g b.val e.val then 256 else 0)
       let c3abf := c2ab + 32 * cf + (if g a.val f.val then 128 else 0) + (if g b.val f.val then 256 else 0)
       let c3acd := c2ac + 32 * cd + (if g a.val d.val then 128 else 0) + (if g c.val d.val then 256 else 0)
       let c3ace := c2ac + 32 * ce + (if g a.val e.val then 128 else 0) + (if g c.val e.val then 256 else 0)
       let c3acf := c2ac + 32 * cf + (if g a.val f.val then 128 else 0) + (if g c.val f.val then 256 else 0)
       let c3ade := c2ad + 32 * ce + (if g a.val e.val then 128 else 0) + (if g d.val e.val then 256 else 0)
       let c3adf := c2ad + 32 * cf + (if g a.val f.val then 128 else 0) + (if g d.val f.val then 256 else 0)
       let c3aef := c2ae + 32 * cf + (if g a.val f.val then 128 else 0) + (if g e.val f.val then 256 else 0)
       let c3bcd := c2bc + 32 * cd + (if g b.val d.val then 128 else 0) + (if g c.val d.val then 256 else 0)
       let c3bce := c2bc + 32 * ce + (if g b.val e.val then 128 else 0) + (if g c.val e.val then 256 else 0)
       let c3bcf := c2bc + 32 * cf + (if g b.val f.val then 128 else 0) + (if g c.val f.val then 256 else 0)
       let c3bde := c2bd + 32 * ce + (if g b.val e.val then 128 else 0) + (if g d.val e.val then 256 else 0)
       let c3bdf := c2bd + 32 * cf + (if g b.val f.val then 128 else 0) + (if g d.val f.val then 256 else 0)
       let c3bef := c2be + 32 * cf + (if g b.val f.val then 128 else 0) + (if g e.val f.val then 256 else 0)
       let c3cde := c2cd + 32 * ce + (if g c.val e.val then 128 else 0) + (if g d.val e.val then 256 else 0)
       let c3cdf := c2cd + 32 * cf + (if g c.val f.val then 128 else 0) + (if g d.val f.val then 256 else 0)
       let c3cef := c2ce + 32 * cf + (if g c.val f.val then 128 else 0) + (if g e.val f.val then 256 else 0)
       let c3def := c2de + 32 * cf + (if g d.val f.val then 128 else 0) + (if g e.val f.val then 256 else 0)
       let p5abc := famTree_2_5_0.getD 0 c3abc; let p5abd := famTree_2_5_0.getD 0 c3abd
       let p5abe := famTree_2_5_0.getD 0 c3abe; let p5abf := famTree_2_5_0.getD 0 c3abf
       let p5acd := famTree_2_5_0.getD 0 c3acd; let p5ace := famTree_2_5_0.getD 0 c3ace
       let p5acf := famTree_2_5_0.getD 0 c3acf; let p5ade := famTree_2_5_0.getD 0 c3ade
       let p5adf := famTree_2_5_0.getD 0 c3adf; let p5aef := famTree_2_5_0.getD 0 c3aef
       let p5bcd := famTree_2_5_0.getD 0 c3bcd; let p5bce := famTree_2_5_0.getD 0 c3bce
       let p5bcf := famTree_2_5_0.getD 0 c3bcf; let p5bde := famTree_2_5_0.getD 0 c3bde
       let p5bdf := famTree_2_5_0.getD 0 c3bdf; let p5bef := famTree_2_5_0.getD 0 c3bef
       let p5cde := famTree_2_5_0.getD 0 c3cde; let p5cdf := famTree_2_5_0.getD 0 c3cdf
       let p5cef := famTree_2_5_0.getD 0 c3cef; let p5def := famTree_2_5_0.getD 0 c3def
       let l5abc := Int.ofNat (lam5_avg.getD 0 c3abc); let l5abd := Int.ofNat (lam5_avg.getD 0 c3abd)
       let l5abe := Int.ofNat (lam5_avg.getD 0 c3abe); let l5abf := Int.ofNat (lam5_avg.getD 0 c3abf)
       let l5acd := Int.ofNat (lam5_avg.getD 0 c3acd); let l5ace := Int.ofNat (lam5_avg.getD 0 c3ace)
       let l5acf := Int.ofNat (lam5_avg.getD 0 c3acf); let l5ade := Int.ofNat (lam5_avg.getD 0 c3ade)
       let l5adf := Int.ofNat (lam5_avg.getD 0 c3adf); let l5aef := Int.ofNat (lam5_avg.getD 0 c3aef)
       let l5bcd := Int.ofNat (lam5_avg.getD 0 c3bcd); let l5bce := Int.ofNat (lam5_avg.getD 0 c3bce)
       let l5bcf := Int.ofNat (lam5_avg.getD 0 c3bcf); let l5bde := Int.ofNat (lam5_avg.getD 0 c3bde)
       let l5bdf := Int.ofNat (lam5_avg.getD 0 c3bdf); let l5bef := Int.ofNat (lam5_avg.getD 0 c3bef)
       let l5cde := Int.ofNat (lam5_avg.getD 0 c3cde); let l5cdf := Int.ofNat (lam5_avg.getD 0 c3cdf)
       let l5cef := Int.ofNat (lam5_avg.getD 0 c3cef); let l5def := Int.ofNat (lam5_avg.getD 0 c3def)
       let dca := gapD1 true g i.val j.val a.val; let dcb := gapD1 true g i.val j.val b.val; let dcc := gapD1 true g i.val j.val c.val
       let dcd := gapD1 true g i.val j.val d.val; let dce := gapD1 true g i.val j.val e.val; let dcf := gapD1 true g i.val j.val f.val
       let k2a_1 := sigKey2_7 g i.val j.val b.val c.val d.val e.val f.val; let k2a_2 := sigKey2_7 g j.val i.val b.val c.val d.val e.val f.val
       let k2b_1 := sigKey2_7 g i.val j.val a.val c.val d.val e.val f.val; let k2b_2 := sigKey2_7 g j.val i.val a.val c.val d.val e.val f.val
       let k2c_1 := sigKey2_7 g i.val j.val a.val b.val d.val e.val f.val; let k2c_2 := sigKey2_7 g j.val i.val a.val b.val d.val e.val f.val
       let k2d_1 := sigKey2_7 g i.val j.val a.val b.val c.val e.val f.val; let k2d_2 := sigKey2_7 g j.val i.val a.val b.val c.val e.val f.val
       let k2e_1 := sigKey2_7 g i.val j.val a.val b.val c.val d.val f.val; let k2e_2 := sigKey2_7 g j.val i.val a.val b.val c.val d.val f.val
       let k2f_1 := sigKey2_7 g i.val j.val a.val b.val c.val d.val e.val; let k2f_2 := sigKey2_7 g j.val i.val a.val b.val c.val d.val e.val
       let bst12 k1 k2 := Int.ofNat ((consLamBST_2_7_C.find? k1).getD 0 + (consLamBST_2_7_C.find? k2).getD 0)
       let sum5_l5_na := l5bcd + l5bce + l5bcf + l5bde + l5bdf + l5bef + l5cde + l5cdf + l5cef + l5def
       let sum5_l5_nb := l5acd + l5ace + l5acf + l5ade + l5adf + l5aef + l5cde + l5cdf + l5cef + l5def
       let sum5_l5_nc := l5abd + l5abe + l5abf + l5ade + l5adf + l5aef + l5bde + l5bdf + l5bef + l5def
       let sum5_l5_nd := l5abc + l5abe + l5abf + l5ace + l5acf + l5aef + l5bce + l5bcf + l5bef + l5cef
       let sum5_l5_ne := l5abc + l5abd + l5abf + l5acd + l5acf + l5adf + l5bcd + l5bcf + l5bdf + l5cdf
       let sum5_l5_nf := l5abc + l5abd + l5abe + l5acd + l5ace + l5ade + l5bcd + l5bce + l5bde + l5cde
       let c1_C :=
         dca * (12 * sum5_l5_na + 120 * bst12 k2a_1 k2a_2) + dcb * (12 * sum5_l5_nb + 120 * bst12 k2b_1 k2b_2) +
         dcc * (12 * sum5_l5_nc + 120 * bst12 k2c_1 k2c_2) + dcd * (12 * sum5_l5_nd + 120 * bst12 k2d_1 k2d_2) +
         dce * (12 * sum5_l5_ne + 120 * bst12 k2e_1 k2e_2) + dcf * (12 * sum5_l5_nf + 120 * bst12 k2f_1 k2f_2)
       let l10 x := Int.ofNat (lam10_avg.getD 0 x)
       let l10ab := l10 c2ab; let l10ac := l10 c2ac; let l10ad := l10 c2ad; let l10ae := l10 c2ae; let l10af := l10 c2af
       let l10bc := l10 c2bc; let l10bd := l10 c2bd; let l10be := l10 c2be; let l10bf := l10 c2bf
       let l10cd := l10 c2cd; let l10ce := l10 c2ce; let l10cf := l10 c2cf
       let l10de := l10 c2de; let l10df := l10 c2df; let l10ef := l10 c2ef
       let homC x0 x1 s4 v2 v3 v4 v5 :=
         let gc := gapC_hom g i.val j.val x0 x1
         let c14 := Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 g i.val j.val v2 v3 v4 v5)).getD 0 +
                               (consLamBST_2_6.find? (sigKey2_6 g j.val i.val v2 v3 v4 v5)).getD 0)
         gc * (4 * s4 + 24 * c14)
       let c2_C :=
         homC a.val b.val (l10cd + l10ce + l10cf + l10de + l10df + l10ef) c.val d.val e.val f.val +
         homC a.val c.val (l10bd + l10be + l10bf + l10de + l10df + l10ef) b.val d.val e.val f.val +
         homC a.val d.val (l10bc + l10be + l10bf + l10ce + l10cf + l10ef) b.val c.val e.val f.val +
         homC a.val e.val (l10bc + l10bd + l10bf + l10cd + l10cf + l10df) b.val c.val d.val f.val +
         homC a.val f.val (l10bc + l10bd + l10be + l10cd + l10ce + l10de) b.val c.val d.val e.val +
         homC b.val c.val (l10ad + l10ae + l10af + l10de + l10df + l10ef) a.val d.val e.val f.val +
         homC b.val d.val (l10ac + l10ae + l10af + l10ce + l10cf + l10ef) a.val c.val e.val f.val +
         homC b.val e.val (l10ac + l10ad + l10af + l10cd + l10cf + l10df) a.val c.val d.val f.val +
         homC b.val f.val (l10ac + l10ad + l10ae + l10cd + l10ce + l10de) a.val c.val d.val e.val +
         homC c.val d.val (l10ab + l10ae + l10af + l10be + l10bf + l10ef) a.val b.val e.val f.val +
         homC c.val e.val (l10ab + l10ad + l10af + l10bd + l10bf + l10df) a.val b.val d.val f.val +
         homC c.val f.val (l10ab + l10ad + l10ae + l10bd + l10be + l10de) a.val b.val d.val e.val +
         homC d.val e.val (l10ab + l10ac + l10af + l10bc + l10bf + l10cf) a.val b.val c.val f.val +
         homC d.val f.val (l10ab + l10ac + l10ae + l10bc + l10be + l10ce) a.val b.val c.val e.val +
         homC e.val f.val (l10ab + l10ac + l10ad + l10bc + l10bd + l10cd) a.val b.val c.val d.val
       let shru x0 x1 x2 c3 :=
         6 * (gapC_shr_u g i.val j.val x0 x1 x2 * Int.ofNat (lam78A.getD 0 c3) +
              gapC_shr_u g j.val i.val x0 x1 x2 * Int.ofNat (lam78B.getD 0 c3))
       let c3_C :=
         shru a.val b.val c.val c3def + shru a.val b.val d.val c3cef + shru a.val b.val e.val c3cdf + shru a.val b.val f.val c3cde +
         shru a.val c.val d.val c3bef + shru a.val c.val e.val c3bdf + shru a.val c.val f.val c3bde +
         shru a.val d.val e.val c3bcf + shru a.val d.val f.val c3bce + shru a.val e.val f.val c3bcd +
         shru b.val c.val d.val c3aef + shru b.val c.val e.val c3adf + shru b.val c.val f.val c3ade +
         shru b.val d.val e.val c3acf + shru b.val d.val f.val c3ace + shru b.val e.val f.val c3acd +
         shru c.val d.val e.val c3abf + shru c.val d.val f.val c3abe + shru c.val e.val f.val c3abd +
         shru d.val e.val f.val c3abc
       let shrsym c2 x0 x1 x2 x3 := 2 * gapC_shr_sym g i.val j.val x0 x1 x2 x3 * Int.ofNat (lam9_avg.getD 0 c2)
       let c4_C :=
         shrsym c2ab c.val d.val e.val f.val + shrsym c2ac b.val d.val e.val f.val + shrsym c2ad b.val c.val e.val f.val +
         shrsym c2ae b.val c.val d.val f.val + shrsym c2af b.val c.val d.val e.val + shrsym c2bc a.val d.val e.val f.val +
         shrsym c2bd a.val c.val e.val f.val + shrsym c2be a.val c.val d.val f.val + shrsym c2bf a.val c.val d.val e.val +
         shrsym c2cd a.val b.val e.val f.val + shrsym c2ce a.val b.val d.val f.val + shrsym c2cf a.val b.val d.val e.val +
         shrsym c2de a.val b.val c.val f.val + shrsym c2df a.val b.val c.val e.val + shrsym c2ef a.val b.val c.val d.val
       let q0 p q := qm4_l0_avg.getRaw p q
       let q6 p q := qm4_l6_avg.getRaw p q
       let u2_4 q x12 x13 x14 x23 x24 x34 := q x12 x34 + q x13 x24 + q x14 x23
       let u2_5 q p12 p13 p14 p15 p23 p24 p25 p34 p35 p45 :=
         u2_4 q p23 p24 p25 p34 p35 p45 + u2_4 q p13 p14 p15 p34 p35 p45 +
         u2_4 q p12 p14 p15 p24 p25 p45 + u2_4 q p12 p13 p15 p23 p25 p35 +
         u2_4 q p12 p13 p14 p23 p24 p34
       let l1_C :=
         8 * dca * u2_5 q0 p4bc p4bd p4be p4bf p4cd p4ce p4cf p4de p4df p4ef +
         8 * dcb * u2_5 q0 p4ac p4ad p4ae p4af p4cd p4ce p4cf p4de p4df p4ef +
         8 * dcc * u2_5 q0 p4ab p4ad p4ae p4af p4bd p4be p4bf p4de p4df p4ef +
         8 * dcd * u2_5 q0 p4ab p4ac p4ae p4af p4bc p4be p4bf p4ce p4cf p4ef +
         8 * dce * u2_5 q0 p4ab p4ac p4ad p4af p4bc p4bd p4bf p4cd p4cf p4df +
         8 * dcf * u2_5 q0 p4ab p4ac p4ad p4ae p4bc p4bd p4be p4cd p4ce p4de
       let l2_C :=
         8 * gapC_hom g i.val j.val a.val b.val * u2_4 q6 p4cd p4ce p4cf p4de p4df p4ef +
         8 * gapC_hom g i.val j.val a.val c.val * u2_4 q6 p4bd p4be p4bf p4de p4df p4ef +
         8 * gapC_hom g i.val j.val a.val d.val * u2_4 q6 p4bc p4be p4bf p4ce p4cf p4ef +
         8 * gapC_hom g i.val j.val a.val e.val * u2_4 q6 p4bc p4bd p4bf p4cd p4cf p4df +
         8 * gapC_hom g i.val j.val a.val f.val * u2_4 q6 p4bc p4bd p4be p4cd p4ce p4de +
         8 * gapC_hom g i.val j.val b.val c.val * u2_4 q6 p4ad p4ae p4af p4de p4df p4ef +
         8 * gapC_hom g i.val j.val b.val d.val * u2_4 q6 p4ac p4ae p4af p4ce p4cf p4ef +
         8 * gapC_hom g i.val j.val b.val e.val * u2_4 q6 p4ac p4ad p4af p4cd p4cf p4df +
         8 * gapC_hom g i.val j.val b.val f.val * u2_4 q6 p4ac p4ad p4ae p4cd p4ce p4de +
         8 * gapC_hom g i.val j.val c.val d.val * u2_4 q6 p4ab p4ae p4af p4be p4bf p4ef +
         8 * gapC_hom g i.val j.val c.val e.val * u2_4 q6 p4ab p4ad p4af p4bd p4bf p4df +
         8 * gapC_hom g i.val j.val c.val f.val * u2_4 q6 p4ab p4ad p4ae p4bd p4be p4de +
         8 * gapC_hom g i.val j.val d.val e.val * u2_4 q6 p4ab p4ac p4af p4bc p4bf p4cf +
         8 * gapC_hom g i.val j.val d.val f.val * u2_4 q6 p4ab p4ac p4ae p4bc p4be p4ce +
         8 * gapC_hom g i.val j.val e.val f.val * u2_4 q6 p4ab p4ac p4ad p4bc p4bd p4cd
       let l23t x0 x1 x2 u v w :=
         let l23a := qm2_l23A.getRaw u v + qm2_l23A.getRaw u w + qm2_l23A.getRaw v w
         let l23b := qm2_l23B.getRaw u v + qm2_l23B.getRaw u w + qm2_l23B.getRaw v w
         2 * (gapC_shr_u g i.val j.val x0 x1 x2 * l23a + gapC_shr_u g j.val i.val x0 x1 x2 * l23b)
       let l3_C :=
         l23t a.val b.val c.val fd fe ff + l23t a.val b.val d.val fc fe ff + l23t a.val b.val e.val fc fd ff + l23t a.val b.val f.val fc fd fe +
         l23t a.val c.val d.val fb fe ff + l23t a.val c.val e.val fb fd ff + l23t a.val c.val f.val fb fd fe +
         l23t a.val d.val e.val fb fc ff + l23t a.val d.val f.val fb fc fe + l23t a.val e.val f.val fb fc fd +
         l23t b.val c.val d.val fa fe ff + l23t b.val c.val e.val fa fd ff + l23t b.val c.val f.val fa fd fe +
         l23t b.val d.val e.val fa fc ff + l23t b.val d.val f.val fa fc fe + l23t b.val e.val f.val fa fc fd +
         l23t c.val d.val e.val fa fb ff + l23t c.val d.val f.val fa fb fe + l23t c.val e.val f.val fa fb fd +
         l23t d.val e.val f.val fa fb fc
       let l4t fu fv x0 x1 x2 x3 := 2 * gapC_shr_sym g i.val j.val x0 x1 x2 x3 * qm2_l4_avg.getRaw fu fv
       let l4_C :=
         l4t fa fb c.val d.val e.val f.val + l4t fa fc b.val d.val e.val f.val + l4t fa fd b.val c.val e.val f.val + l4t fa fe b.val c.val d.val f.val + l4t fa ff b.val c.val d.val e.val +
         l4t fb fc a.val d.val e.val f.val + l4t fb fd a.val c.val e.val f.val + l4t fb fe a.val c.val d.val f.val + l4t fb ff a.val c.val d.val e.val +
         l4t fc fd a.val b.val e.val f.val + l4t fc fe a.val b.val d.val f.val + l4t fc ff a.val b.val d.val e.val +
         l4t fd fe a.val b.val c.val f.val + l4t fd ff a.val b.val c.val e.val + l4t fe ff a.val b.val c.val d.val
       let su q :=
         q p5abc p5def + q p5abd p5cef + q p5abe p5cdf + q p5abf p5cde +
         q p5acd p5bef + q p5ace p5bdf + q p5acf p5bde +
         q p5ade p5bcf + q p5adf p5bce + q p5aef p5bcd
       let l11 := 1440000 * su (qGetSym qm6_l11_avg)
       wC * (c1_C + c2_C + c3_C + c4_C) + (l1_C + l2_C + l3_C + l4_C + l11)) := by
    unfold fastPairBucketFromLists
    dsimp only
    rw [hrem_ij, hrem_ji, hconsC_list, hlocsC_list]
    simp only [sumList, Int.add_zero]
    have hreordC : ∀ s5 s7 s8 s9 s10 s12 s14 r0 r2 r3 r4 r6 r11 : Int,
        (s5 + (s7 + (s8 + (s9 + (s10 + (s12 + s14)))))) + (r0 + (r2 + (r3 + (r4 + (r6 + r11))))) =
        (((s5 + s12) + (s10 + s14) + (s7 + s8) + s9) + (r0 + r6 + (r2 + r3) + r4 + r11)) := by omega
    rw [hreordC, hc1C, hc2C, hc3C, hc4C, hl1C, hl2C, hl3C, hl4C, hl11]
    rw [← Int.mul_add (1000000000000000000000000 : Int),
        ← Int.mul_add (1000000000000000000000000 : Int),
        ← Int.mul_add (1000000000000000000000000 : Int)]
    dsimp only
    simp only [← codeExt2_step, ← codeExt3_step, sumUnord3_6, sumSubs1_6, sumSubs2_6, sumSubs3_6,
      sumSubs3_5, sumSubs2_4]
    repeat (first | rfl | congr 1)
  have hnVal : fastPairBucketFromLists consN locsN (hostAdj8 code) i j =
      (let g := gMatFn code
       let wC : Int := 1000000000000000000000000
       let ca := codeExt1 g i.val j.val a.val; let cb := codeExt1 g i.val j.val b.val; let cc := codeExt1 g i.val j.val c.val
       let cd := codeExt1 g i.val j.val d.val; let ce := codeExt1 g i.val j.val e.val; let cf := codeExt1 g i.val j.val f.val
       let fa := famTree_2_3_0.getD 0 ca; let fb := famTree_2_3_0.getD 0 cb
       let fc := famTree_2_3_0.getD 0 cc; let fd := famTree_2_3_0.getD 0 cd
       let fe := famTree_2_3_0.getD 0 ce; let ff := famTree_2_3_0.getD 0 cf
       let c2ab := ca + 4 * cb + (if g a.val b.val then 16 else 0)
       let c2ac := ca + 4 * cc + (if g a.val c.val then 16 else 0)
       let c2ad := ca + 4 * cd + (if g a.val d.val then 16 else 0)
       let c2ae := ca + 4 * ce + (if g a.val e.val then 16 else 0)
       let c2af := ca + 4 * cf + (if g a.val f.val then 16 else 0)
       let c2bc := cb + 4 * cc + (if g b.val c.val then 16 else 0)
       let c2bd := cb + 4 * cd + (if g b.val d.val then 16 else 0)
       let c2be := cb + 4 * ce + (if g b.val e.val then 16 else 0)
       let c2bf := cb + 4 * cf + (if g b.val f.val then 16 else 0)
       let c2cd := cc + 4 * cd + (if g c.val d.val then 16 else 0)
       let c2ce := cc + 4 * ce + (if g c.val e.val then 16 else 0)
       let c2cf := cc + 4 * cf + (if g c.val f.val then 16 else 0)
       let c2de := cd + 4 * ce + (if g d.val e.val then 16 else 0)
       let c2df := cd + 4 * cf + (if g d.val f.val then 16 else 0)
       let c2ef := ce + 4 * cf + (if g e.val f.val then 16 else 0)
       let p4ab := famTree_2_4_0.getD 0 c2ab; let p4ac := famTree_2_4_0.getD 0 c2ac
       let p4ad := famTree_2_4_0.getD 0 c2ad; let p4ae := famTree_2_4_0.getD 0 c2ae
       let p4af := famTree_2_4_0.getD 0 c2af; let p4bc := famTree_2_4_0.getD 0 c2bc
       let p4bd := famTree_2_4_0.getD 0 c2bd; let p4be := famTree_2_4_0.getD 0 c2be
       let p4bf := famTree_2_4_0.getD 0 c2bf; let p4cd := famTree_2_4_0.getD 0 c2cd
       let p4ce := famTree_2_4_0.getD 0 c2ce; let p4cf := famTree_2_4_0.getD 0 c2cf
       let p4de := famTree_2_4_0.getD 0 c2de; let p4df := famTree_2_4_0.getD 0 c2df
       let p4ef := famTree_2_4_0.getD 0 c2ef
       let c3abc := c2ab + 32 * cc + (if g a.val c.val then 128 else 0) + (if g b.val c.val then 256 else 0)
       let c3abd := c2ab + 32 * cd + (if g a.val d.val then 128 else 0) + (if g b.val d.val then 256 else 0)
       let c3abe := c2ab + 32 * ce + (if g a.val e.val then 128 else 0) + (if g b.val e.val then 256 else 0)
       let c3abf := c2ab + 32 * cf + (if g a.val f.val then 128 else 0) + (if g b.val f.val then 256 else 0)
       let c3acd := c2ac + 32 * cd + (if g a.val d.val then 128 else 0) + (if g c.val d.val then 256 else 0)
       let c3ace := c2ac + 32 * ce + (if g a.val e.val then 128 else 0) + (if g c.val e.val then 256 else 0)
       let c3acf := c2ac + 32 * cf + (if g a.val f.val then 128 else 0) + (if g c.val f.val then 256 else 0)
       let c3ade := c2ad + 32 * ce + (if g a.val e.val then 128 else 0) + (if g d.val e.val then 256 else 0)
       let c3adf := c2ad + 32 * cf + (if g a.val f.val then 128 else 0) + (if g d.val f.val then 256 else 0)
       let c3aef := c2ae + 32 * cf + (if g a.val f.val then 128 else 0) + (if g e.val f.val then 256 else 0)
       let c3bcd := c2bc + 32 * cd + (if g b.val d.val then 128 else 0) + (if g c.val d.val then 256 else 0)
       let c3bce := c2bc + 32 * ce + (if g b.val e.val then 128 else 0) + (if g c.val e.val then 256 else 0)
       let c3bcf := c2bc + 32 * cf + (if g b.val f.val then 128 else 0) + (if g c.val f.val then 256 else 0)
       let c3bde := c2bd + 32 * ce + (if g b.val e.val then 128 else 0) + (if g d.val e.val then 256 else 0)
       let c3bdf := c2bd + 32 * cf + (if g b.val f.val then 128 else 0) + (if g d.val f.val then 256 else 0)
       let c3bef := c2be + 32 * cf + (if g b.val f.val then 128 else 0) + (if g e.val f.val then 256 else 0)
       let c3cde := c2cd + 32 * ce + (if g c.val e.val then 128 else 0) + (if g d.val e.val then 256 else 0)
       let c3cdf := c2cd + 32 * cf + (if g c.val f.val then 128 else 0) + (if g d.val f.val then 256 else 0)
       let c3cef := c2ce + 32 * cf + (if g c.val f.val then 128 else 0) + (if g e.val f.val then 256 else 0)
       let c3def := c2de + 32 * cf + (if g d.val f.val then 128 else 0) + (if g e.val f.val then 256 else 0)
       let p5abc := famTree_2_5_0.getD 0 c3abc; let p5abd := famTree_2_5_0.getD 0 c3abd
       let p5abe := famTree_2_5_0.getD 0 c3abe; let p5abf := famTree_2_5_0.getD 0 c3abf
       let p5acd := famTree_2_5_0.getD 0 c3acd; let p5ace := famTree_2_5_0.getD 0 c3ace
       let p5acf := famTree_2_5_0.getD 0 c3acf; let p5ade := famTree_2_5_0.getD 0 c3ade
       let p5adf := famTree_2_5_0.getD 0 c3adf; let p5aef := famTree_2_5_0.getD 0 c3aef
       let p5bcd := famTree_2_5_0.getD 0 c3bcd; let p5bce := famTree_2_5_0.getD 0 c3bce
       let p5bcf := famTree_2_5_0.getD 0 c3bcf; let p5bde := famTree_2_5_0.getD 0 c3bde
       let p5bdf := famTree_2_5_0.getD 0 c3bdf; let p5bef := famTree_2_5_0.getD 0 c3bef
       let p5cde := famTree_2_5_0.getD 0 c3cde; let p5cdf := famTree_2_5_0.getD 0 c3cdf
       let p5cef := famTree_2_5_0.getD 0 c3cef; let p5def := famTree_2_5_0.getD 0 c3def
       let l6abc := Int.ofNat (lam6_avg.getD 0 c3abc); let l6abd := Int.ofNat (lam6_avg.getD 0 c3abd)
       let l6abe := Int.ofNat (lam6_avg.getD 0 c3abe); let l6abf := Int.ofNat (lam6_avg.getD 0 c3abf)
       let l6acd := Int.ofNat (lam6_avg.getD 0 c3acd); let l6ace := Int.ofNat (lam6_avg.getD 0 c3ace)
       let l6acf := Int.ofNat (lam6_avg.getD 0 c3acf); let l6ade := Int.ofNat (lam6_avg.getD 0 c3ade)
       let l6adf := Int.ofNat (lam6_avg.getD 0 c3adf); let l6aef := Int.ofNat (lam6_avg.getD 0 c3aef)
       let l6bcd := Int.ofNat (lam6_avg.getD 0 c3bcd); let l6bce := Int.ofNat (lam6_avg.getD 0 c3bce)
       let l6bcf := Int.ofNat (lam6_avg.getD 0 c3bcf); let l6bde := Int.ofNat (lam6_avg.getD 0 c3bde)
       let l6bdf := Int.ofNat (lam6_avg.getD 0 c3bdf); let l6bef := Int.ofNat (lam6_avg.getD 0 c3bef)
       let l6cde := Int.ofNat (lam6_avg.getD 0 c3cde); let l6cdf := Int.ofNat (lam6_avg.getD 0 c3cdf)
       let l6cef := Int.ofNat (lam6_avg.getD 0 c3cef); let l6def := Int.ofNat (lam6_avg.getD 0 c3def)
       let dna := -gapD1 true g i.val j.val a.val; let dnb := -gapD1 true g i.val j.val b.val; let dnc := -gapD1 true g i.val j.val c.val
       let dnd := -gapD1 true g i.val j.val d.val; let dne := -gapD1 true g i.val j.val e.val; let dnf := -gapD1 true g i.val j.val f.val
       let k2a_1 := sigKey2_7 g i.val j.val b.val c.val d.val e.val f.val; let k2a_2 := sigKey2_7 g j.val i.val b.val c.val d.val e.val f.val
       let k2b_1 := sigKey2_7 g i.val j.val a.val c.val d.val e.val f.val; let k2b_2 := sigKey2_7 g j.val i.val a.val c.val d.val e.val f.val
       let k2c_1 := sigKey2_7 g i.val j.val a.val b.val d.val e.val f.val; let k2c_2 := sigKey2_7 g j.val i.val a.val b.val d.val e.val f.val
       let k2d_1 := sigKey2_7 g i.val j.val a.val b.val c.val e.val f.val; let k2d_2 := sigKey2_7 g j.val i.val a.val b.val c.val e.val f.val
       let k2e_1 := sigKey2_7 g i.val j.val a.val b.val c.val d.val f.val; let k2e_2 := sigKey2_7 g j.val i.val a.val b.val c.val d.val f.val
       let k2f_1 := sigKey2_7 g i.val j.val a.val b.val c.val d.val e.val; let k2f_2 := sigKey2_7 g j.val i.val a.val b.val c.val d.val e.val
       let bst13 k1 k2 := Int.ofNat ((consLamBST_2_7_N.find? k1).getD 0 + (consLamBST_2_7_N.find? k2).getD 0)
       let sum5_l6_na := l6bcd + l6bce + l6bcf + l6bde + l6bdf + l6bef + l6cde + l6cdf + l6cef + l6def
       let sum5_l6_nb := l6acd + l6ace + l6acf + l6ade + l6adf + l6aef + l6cde + l6cdf + l6cef + l6def
       let sum5_l6_nc := l6abd + l6abe + l6abf + l6ade + l6adf + l6aef + l6bde + l6bdf + l6bef + l6def
       let sum5_l6_nd := l6abc + l6abe + l6abf + l6ace + l6acf + l6aef + l6bce + l6bcf + l6bef + l6cef
       let sum5_l6_ne := l6abc + l6abd + l6abf + l6acd + l6acf + l6adf + l6bcd + l6bcf + l6bdf + l6cdf
       let sum5_l6_nf := l6abc + l6abd + l6abe + l6acd + l6ace + l6ade + l6bcd + l6bce + l6bde + l6cde
       let c1_N :=
         dna * (12 * sum5_l6_na + 120 * bst13 k2a_1 k2a_2) + dnb * (12 * sum5_l6_nb + 120 * bst13 k2b_1 k2b_2) +
         dnc * (12 * sum5_l6_nc + 120 * bst13 k2c_1 k2c_2) + dnd * (12 * sum5_l6_nd + 120 * bst13 k2d_1 k2d_2) +
         dne * (12 * sum5_l6_ne + 120 * bst13 k2e_1 k2e_2) + dnf * (12 * sum5_l6_nf + 120 * bst13 k2f_1 k2f_2)
       let npad c2 x0 x1 x2 x3 := 2 * gapN_pad g i.val j.val x0 x1 x2 x3 * Int.ofNat (lam11_avg.getD 0 c2)
       let c4_N :=
         npad c2ab c.val d.val e.val f.val + npad c2ac b.val d.val e.val f.val + npad c2ad b.val c.val e.val f.val +
         npad c2ae b.val c.val d.val f.val + npad c2af b.val c.val d.val e.val + npad c2bc a.val d.val e.val f.val +
         npad c2bd a.val c.val e.val f.val + npad c2be a.val c.val d.val f.val + npad c2bf a.val c.val d.val e.val +
         npad c2cd a.val b.val e.val f.val + npad c2ce a.val b.val d.val f.val + npad c2cf a.val b.val d.val e.val +
         npad c2de a.val b.val c.val f.val + npad c2df a.val b.val c.val e.val + npad c2ef a.val b.val c.val d.val
       let q1 p q := qm4_l1_avg.getRaw p q
       let u2_4 q x12 x13 x14 x23 x24 x34 := q x12 x34 + q x13 x24 + q x14 x23
       let u2_5 q p12 p13 p14 p15 p23 p24 p25 p34 p35 p45 :=
         u2_4 q p23 p24 p25 p34 p35 p45 + u2_4 q p13 p14 p15 p34 p35 p45 +
         u2_4 q p12 p14 p15 p24 p25 p45 + u2_4 q p12 p13 p15 p23 p25 p35 +
         u2_4 q p12 p13 p14 p23 p24 p34
       let l1_N :=
         8 * dna * u2_5 q1 p4bc p4bd p4be p4bf p4cd p4ce p4cf p4de p4df p4ef +
         8 * dnb * u2_5 q1 p4ac p4ad p4ae p4af p4cd p4ce p4cf p4de p4df p4ef +
         8 * dnc * u2_5 q1 p4ab p4ad p4ae p4af p4bd p4be p4bf p4de p4df p4ef +
         8 * dnd * u2_5 q1 p4ab p4ac p4ae p4af p4bc p4be p4bf p4ce p4cf p4ef +
         8 * dne * u2_5 q1 p4ab p4ac p4ad p4af p4bc p4bd p4bf p4cd p4cf p4df +
         8 * dnf * u2_5 q1 p4ab p4ac p4ad p4ae p4bc p4bd p4be p4cd p4ce p4de
       let l5t fu fv x0 x1 x2 x3 := 2 * gapN_pad g i.val j.val x0 x1 x2 x3 * qm2_l5_avg.getRaw fu fv
       let l4_N :=
         l5t fa fb c.val d.val e.val f.val + l5t fa fc b.val d.val e.val f.val + l5t fa fd b.val c.val e.val f.val + l5t fa fe b.val c.val d.val f.val + l5t fa ff b.val c.val d.val e.val +
         l5t fb fc a.val d.val e.val f.val + l5t fb fd a.val c.val e.val f.val + l5t fb fe a.val c.val d.val f.val + l5t fb ff a.val c.val d.val e.val +
         l5t fc fd a.val b.val e.val f.val + l5t fc fe a.val b.val d.val f.val + l5t fc ff a.val b.val d.val e.val +
         l5t fd fe a.val b.val c.val f.val + l5t fd ff a.val b.val c.val e.val + l5t fe ff a.val b.val c.val d.val
       let su q :=
         q p5abc p5def + q p5abd p5cef + q p5abe p5cdf + q p5abf p5cde +
         q p5acd p5bef + q p5ace p5bdf + q p5acf p5bde +
         q p5ade p5bcf + q p5adf p5bce + q p5aef p5bcd
       let l12 := 1440000 * su (qGetSym qm6_l12_avg)
       wC * (c1_N + c4_N) + (l1_N + l4_N + l12)) := by
    unfold fastPairBucketFromLists
    dsimp only
    rw [hrem_ij, hrem_ji, hconsN_list, hlocsN_list]
    simp only [sumList, Int.add_zero]
    have hreordN : ∀ s6 s11 s13 r1 r5 r12 : Int,
        (s6 + (s11 + s13)) + (r1 + (r5 + r12)) = ((s6 + s13) + s11) + (r1 + r5 + r12) := by omega
    rw [hreordN, hc1N, hc4N, hl1N, hl4N, hl12]
    rw [← Int.mul_add (1000000000000000000000000 : Int)]
    dsimp only
    simp only [gapD1_false_eq_neg_true, ← codeExt2_step, ← codeExt3_step,
      sumUnord3_6, sumSubs1_6, sumSubs2_6, sumSubs3_5]
    repeat (first | rfl | congr 1)
  change (f1b1 i j + f1b1 j i) + intMax (fastPairBucketFromLists consC locsC (hostAdj8 code) i j)
      (fastPairBucketFromLists consN locsN (hostAdj8 code) i j) = _
  rw [hb1, hcVal, hnVal]
  unfold evalK2PairFalse
  dsimp only
  simp only [← codeExt2_step, ← codeExt3_step]

private theorem sumBucketMax_map {α : Type} (xs : List α) (f : α → PairBucket) :
    sumBucketMax (xs.map f) = sumList xs (fun x => bucketMax (f x)) := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, sumBucketMax, sumList, ih]

private theorem block_k2_eq_sumAllPairs (code : Nat) (b : FastBlock) (q : QMat) (hq : BlockQValid b q)
    (hk : b.k = 2) (hinv : b.k + 2 * b.a = 8 ∧ FamPermInv b.k b.a b.typeCode b.fam) :
    sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) b.toBlockTerm8 (fun i => i)) =
      sumList allPairs8 (fun ij =>
        let r := ((List.finRange 8).erase ij.1).erase ij.2
        let f1 r0 r1 :=
          Int.ofNat (factNat b.a * factNat b.a * b.weight) *
            (if (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] b.k == b.typeCode) = true then
              sumList (subsetsWithRem b.a r) (fun yr =>
                sumList (subsetsWithRem b.a yr.2) (fun zr =>
                  qGetSym q
                    (b.fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ yr.1) (b.k + b.a)))
                    (b.fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([r0, r1] ++ zr.1) (b.k + b.a)))))
            else 0)
        f1 ij.1 ij.2 + f1 ij.2 ij.1) := by
  rw [block_sumS8_eq_sumPermStep b q hq hinv.1 hinv.2 (hostAdj8 code) (hostAdj8_irrefl code) (hostAdj8_symm code),
      hk, sumPermStep_2_eq_allPairs8, ← sumList_smul]
  apply sumList_congr; intro ij _
  dsimp only
  exact Int.mul_add _ _ _

private theorem evalK2Fast_eq (code : Nat) :
    sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) (cert0253Blocks[1]!).toBlockTerm8 (fun i => i)) +
    sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) (cert0253Blocks[2]!).toBlockTerm8 (fun i => i)) +
    (fastConsBaseTerm cert0253Cons[2] (hostAdj8 code) +
     fastConsBaseTerm cert0253Cons[3] (hostAdj8 code) +
     (fastLocBaseTerm cert0253Locs[7] (hostAdj8 code) +
      fastLocBaseTerm cert0253Locs[8] (hostAdj8 code))) +
    sumBucketMax (fastHostBucketsS8 cert0253Fast (hostAdj8 code)) =
      evalK2Fast (gMatFn code) := by
  have hinv_b : ∀ idx, idx < cert0253Blocks.length →
      let b := cert0253Blocks[idx]!
      b.k + 2 * b.a = 8 ∧ FamPermInv b.k b.a b.typeCode b.fam := by
    intro idx hidx
    have hmem : cert0253Blocks[idx] ∈ cert0253Blocks := List.getElem_mem hidx
    have hi := (cert0253_fastInv).1 cert0253Blocks[idx] hmem
    simpa [List.getElem!_eq_getElem?_getD, hidx] using ⟨hi.1, hi.2.2⟩
  have hb1 := block_k2_eq_sumAllPairs code (cert0253Blocks[1]!) qMat_b_1 blockQValid_1 rfl (hinv_b 1 (by decide))
  have hb2 := block_k2_eq_sumAllPairs code (cert0253Blocks[2]!) qMat_b_2 blockQValid_2 rfl (hinv_b 2 (by decide))
  have hcb : ∀ (c : FastCons), (specMeta c.name).1 = 2 →
      fastConsBaseTerm c (hostAdj8 code) =
      sumList allPairs8 (fun ij =>
        let r := ((List.finRange 8).erase ij.1).erase ij.2
        fastConsSingle c (hostAdj8 code) [ij.1, ij.2] r +
        fastConsSingle c (hostAdj8 code) [ij.2, ij.1] r) := by
    intro c hcname
    unfold fastConsBaseTerm
    have hk1 : ((specMeta c.name).1 == 1) = false := by rw [hcname]; rfl
    simp only [hk1, Bool.false_eq_true, ↓reduceIte]
    exact sumList_finRange8_pairs_eq_allPairs8 (fun r0 r1 rem => fastConsSingle c (hostAdj8 code) [r0, r1] rem)
  have hlb : ∀ (l : FastLoc), (specMeta l.name).1 = 2 →
      fastLocBaseTerm l (hostAdj8 code) =
      sumList allPairs8 (fun ij =>
        let r := ((List.finRange 8).erase ij.1).erase ij.2
        fastLocSingle l (hostAdj8 code) [ij.1, ij.2] r +
        fastLocSingle l (hostAdj8 code) [ij.2, ij.1] r) := by
    intro l hlname
    unfold fastLocBaseTerm
    have hk1 : ((specMeta l.name).1 == 1) = false := by rw [hlname]; rfl
    simp only [hk1, Bool.false_eq_true, ↓reduceIte]
    exact sumList_finRange8_pairs_eq_allPairs8 (fun r0 r1 rem => fastLocSingle l (hostAdj8 code) [r0, r1] rem)
  have hc2 := hcb cert0253Cons[2] rfl
  have hc3 := hcb cert0253Cons[3] rfl
  have hl7 := hlb cert0253Locs[7] rfl
  have hl8 := hlb cert0253Locs[8] rfl
  have hbuckets : sumBucketMax (fastHostBucketsS8 cert0253Fast (hostAdj8 code)) =
      sumList allPairs8 (fun ij =>
        let consC := cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some true)
        let locsC := cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some true)
        let consN := cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some false)
        let locsN := cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some false)
        bucketMax { cVal := fastPairBucketFromLists consC locsC (hostAdj8 code) ij.1 ij.2,
                    nVal := fastPairBucketFromLists consN locsN (hostAdj8 code) ij.1 ij.2,
                    chooseC := false }) := by
    unfold fastHostBucketsS8
    exact sumBucketMax_map allPairs8 _
  rw [hb1, hb2, hc2, hc3, hl7, hl8, hbuckets]
  rw [← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add]
  unfold evalK2Fast
  rw [stPairsLt_eq_map_allPairs8, sumList_map]
  apply sumList_congr; intro ij hij_mem
  rcases ij with ⟨i, j⟩
  have hrem_eq := allPairs8_rem_eq (i, j) hij_mem
  have hlen6 := hrem_eq.2
  rcases hrem : ((List.finRange 8).erase i).erase j with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩
  · simp [hrem] at hlen6
  · simp [hrem] at hlen6
  · simp [hrem] at hlen6
  · simp [hrem] at hlen6
  · simp [hrem] at hlen6
  · simp [hrem] at hlen6
  · dsimp only
    have hrem_ji : ((List.finRange 8).erase j).erase i = [a, b, c, d, e, f] := by
      rw [← hrem_eq.1]; exact hrem
    have hnod : ([a, b, c, d, e, f] : List (Fin 8)).Nodup := by
      have hn := ((List.nodup_finRange 8).erase i).erase j
      rw [hrem] at hn; exact hn
    by_cases hg : gMatFn code i.val j.val = true
    · have hg_ji : gMatFn code j.val i.val = true := by
        rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
        exact hg
      simp only [hg, ↓reduceIte]
      have hb1z := block_k2_pair_helper code (cert0253Blocks[1]!) qMat_b_1 blockQValid_1
          famTree_2_5_0 57 sig_2_5_0 qm6_b1_avg 0 rfl rfl rfl rfl rfl
          famTree_2_5_0_lt_nf_57 sig_2_5_0_perm qm6_b1_avg_eq i j [a, b, c, d, e, f] rfl hnod
      have hcond0 : ((if gMatFn code i.val j.val = true then 1 else 0) == 0) = false := by
        rw [hg]; rfl
      simp only [hcond0, Bool.false_eq_true, ↓reduceIte] at hb1z
      have hconsC_z :
          fastPairBucketFromLists (cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some true))
            (cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some true)) (hostAdj8 code) i j = 0 := by
        unfold fastPairBucketFromLists
        have hce : (cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some true)) =
            [cert0253Cons[5], cert0253Cons[7], cert0253Cons[8], cert0253Cons[9],
             cert0253Cons[10], cert0253Cons[12], cert0253Cons[14]] := rfl
        have hle : (cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some true)) =
            [cert0253Locs[0], cert0253Locs[2], cert0253Locs[3], cert0253Locs[4],
             cert0253Locs[6], cert0253Locs[11]] := rfl
        rw [hrem, hrem_ji, hce, hle]
        simp only [sumList, Int.add_zero]
        have zc5 := fastConsSingle_k2_zero code cert0253Cons[5]
        have zc7 := fastConsSingle_k2_zero code cert0253Cons[7]
        have zc8 := fastConsSingle_k2_zero code cert0253Cons[8]
        have zc9 := fastConsSingle_k2_zero code cert0253Cons[9]
        have zc10 := fastConsSingle_k2_zero code cert0253Cons[10]
        have zc12 := fastConsSingle_k2_zero code cert0253Cons[12]
        have zc14 := fastConsSingle_k2_zero code cert0253Cons[14]
        have zl0 := fastLocSingle_k2_zero code cert0253Locs[0]
        have zl2 := fastLocSingle_k2_zero code cert0253Locs[2]
        have zl3 := fastLocSingle_k2_zero code cert0253Locs[3]
        have zl4 := fastLocSingle_k2_zero code cert0253Locs[4]
        have zl6 := fastLocSingle_k2_zero code cert0253Locs[6]
        have zl11 := fastLocSingle_k2_zero code cert0253Locs[11]
        rw [zc5 i j _ rfl (by rw [hg]; rfl), zc5 j i _ rfl (by rw [hg_ji]; rfl),
            zc7 i j _ rfl (by rw [hg]; rfl), zc7 j i _ rfl (by rw [hg_ji]; rfl),
            zc8 i j _ rfl (by rw [hg]; rfl), zc8 j i _ rfl (by rw [hg_ji]; rfl),
            zc9 i j _ rfl (by rw [hg]; rfl), zc9 j i _ rfl (by rw [hg_ji]; rfl),
            zc10 i j _ rfl (by rw [hg]; rfl), zc10 j i _ rfl (by rw [hg_ji]; rfl),
            zc12 i j _ rfl (by rw [hg]; rfl), zc12 j i _ rfl (by rw [hg_ji]; rfl),
            zc14 i j _ rfl (by rw [hg]; rfl), zc14 j i _ rfl (by rw [hg_ji]; rfl),
            zl0 i j _ rfl (by rw [hg]; rfl), zl0 j i _ rfl (by rw [hg_ji]; rfl),
            zl2 i j _ rfl (by rw [hg]; rfl), zl2 j i _ rfl (by rw [hg_ji]; rfl),
            zl3 i j _ rfl (by rw [hg]; rfl), zl3 j i _ rfl (by rw [hg_ji]; rfl),
            zl4 i j _ rfl (by rw [hg]; rfl), zl4 j i _ rfl (by rw [hg_ji]; rfl),
            zl6 i j _ rfl (by rw [hg]; rfl), zl6 j i _ rfl (by rw [hg_ji]; rfl),
            zl11 i j _ rfl (by rw [hg]; rfl), zl11 j i _ rfl (by rw [hg_ji]; rfl)]
        rfl
      have hconsN_z :
          fastPairBucketFromLists (cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some false))
            (cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some false)) (hostAdj8 code) i j = 0 := by
        unfold fastPairBucketFromLists
        have hce : (cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some false)) =
            [cert0253Cons[6], cert0253Cons[11], cert0253Cons[13]] := rfl
        have hle : (cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some false)) =
            [cert0253Locs[1], cert0253Locs[5], cert0253Locs[12]] := rfl
        rw [hrem, hrem_ji, hce, hle]
        simp only [sumList, Int.add_zero]
        have zc6 := fastConsSingle_k2_zero code cert0253Cons[6]
        have zc11 := fastConsSingle_k2_zero code cert0253Cons[11]
        have zc13 := fastConsSingle_k2_zero code cert0253Cons[13]
        have zl1 := fastLocSingle_k2_zero code cert0253Locs[1]
        have zl5 := fastLocSingle_k2_zero code cert0253Locs[5]
        have zl12 := fastLocSingle_k2_zero code cert0253Locs[12]
        rw [zc6 i j _ rfl (by rw [hg]; rfl), zc6 j i _ rfl (by rw [hg_ji]; rfl),
            zc11 i j _ rfl (by rw [hg]; rfl), zc11 j i _ rfl (by rw [hg_ji]; rfl),
            zc13 i j _ rfl (by rw [hg]; rfl), zc13 j i _ rfl (by rw [hg_ji]; rfl),
            zl1 i j _ rfl (by rw [hg]; rfl), zl1 j i _ rfl (by rw [hg_ji]; rfl),
            zl5 i j _ rfl (by rw [hg]; rfl), zl5 j i _ rfl (by rw [hg_ji]; rfl),
            zl12 i j _ rfl (by rw [hg]; rfl), zl12 j i _ rfl (by rw [hg_ji]; rfl)]
        rfl
      let pb : PairBucket :=
        { cVal := fastPairBucketFromLists
            (cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some true))
            (cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some true)) (hostAdj8 code) i j
          nVal := fastPairBucketFromLists
            (cert0253Cons.filter (fun c => (specMeta c.name).2.2 == some false))
            (cert0253Locs.filter (fun l => (specMeta l.name).2.2 == some false)) (hostAdj8 code) i j
          chooseC := false }
      have hbm_z : bucketMax pb = 0 := by
        change intMax pb.cVal pb.nVal = 0
        dsimp only [pb]
        rw [hconsC_z, hconsN_z]; rfl
      have htrue := evalK2PairTrue_eq code i j a b c d e f hrem hg
      change _ + bucketMax pb = _
      rw [hbm_z, Int.add_zero]
      have hreorder : ∀ (b1_ b2_ c2_ c3_ l7_ l8_ : Int),
          b1_ + b2_ + (c2_ + c3_ + (l7_ + l8_)) = b1_ + (b2_ + (c2_ + c3_) + (l7_ + l8_)) := by omega
      rw [hreorder, hb1z, Int.zero_add]
      exact htrue
    · have hg_f : gMatFn code i.val j.val = false := Bool.eq_false_iff.mpr hg
      have hg_ji : gMatFn code j.val i.val = false := by
        rw [gMatFn_eq_hostAdj8 code j i, hostAdj8_symm code j i, ← gMatFn_eq_hostAdj8 code i j]
        exact hg_f
      simp only [hg_f, Bool.false_eq_true, ↓reduceIte]
      have hb2z := block_k2_pair_helper code (cert0253Blocks[2]!) qMat_b_2 blockQValid_2
        famTree_2_5_1 34 sig_2_5_1 qm6_b2_avg 1 rfl rfl rfl rfl rfl
        famTree_2_5_1_lt_nf_34 sig_2_5_1_perm qm6_b2_avg_eq i j [a, b, c, d, e, f] rfl hnod
      have hcond1 : ((if gMatFn code i.val j.val = true then 1 else 0) == 1) = false := by
        rw [hg_f]; rfl
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hb2z
      have zc2 := fastConsSingle_k2_zero code cert0253Cons[2]
      have zc3 := fastConsSingle_k2_zero code cert0253Cons[3]
      have zl7 := fastLocSingle_k2_zero code cert0253Locs[7]
      have zl8 := fastLocSingle_k2_zero code cert0253Locs[8]
      rw [zc2 i j _ rfl (by rw [hg_f]; rfl), zc2 j i _ rfl (by rw [hg_ji]; rfl),
          zc3 i j _ rfl (by rw [hg_f]; rfl), zc3 j i _ rfl (by rw [hg_ji]; rfl),
          zl7 i j _ rfl (by rw [hg_f]; rfl), zl7 j i _ rfl (by rw [hg_ji]; rfl),
          zl8 i j _ rfl (by rw [hg_f]; rfl), zl8 j i _ rfl (by rw [hg_ji]; rfl)]
      rw [hb2z, Int.add_zero, Int.add_zero, Int.add_zero, Int.add_zero, Int.add_zero]
      exact evalK2PairFalse_eq code i j a b c d e f hrem hrem_ji hg_f
  · simp [hrem] at hlen6

/- ========================================================================= -/
/- 4. Top-Level `evalHostFast4_eq`                                           -/
/- ========================================================================= -/

theorem evalHostFast4_eq (code : Nat) :
    evalHostFast4 code = hostTotal8S8 cert0253 (hostAdj8 code) := by
  have htot := (fastHostTotal8S8_eq cert0253Fast (hostAdj8 code) cert0253_fastInv
    (hostAdj8_irrefl code) (hostAdj8_symm code)).symm
  change hostTotal8S8 cert0253 (hostAdj8 code) =
    fastHostBase8S8 cert0253Fast (hostAdj8 code) +
    sumBucketMax (fastHostBucketsS8 cert0253Fast (hostAdj8 code)) at htot
  rw [htot]
  unfold fastHostBase8S8
  have hblocks : fastBlocksS8 cert0253Fast.blocks (hostAdj8 code) =
      sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) (cert0253Blocks[0]!).toBlockTerm8 (fun i => i)) +
      sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) (cert0253Blocks[1]!).toBlockTerm8 (fun i => i)) +
      sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) (cert0253Blocks[2]!).toBlockTerm8 (fun i => i)) +
      sumList [cert0253Blocks[3]!, cert0253Blocks[4]!, cert0253Blocks[5]!, cert0253Blocks[6]!,
               cert0253Blocks[7]!, cert0253Blocks[8]!, cert0253Blocks[9]!]
        (fun b => sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) b.toBlockTerm8 (fun i => i))) +
      sumList (cert0253Blocks.drop 10)
        (fun b => sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) b.toBlockTerm8 (fun i => i))) := by
    rw [fastBlocksS8_eq cert0253Fast.blocks cert0253_fastInv.1 (hostAdj8 code) (hostAdj8_irrefl code) (hostAdj8_symm code)]
    change sumS8 (fun π => sumList (cert0253Blocks.map FastBlock.toBlockTerm8)
        (fun b => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) b (fun i => i))) = _
    rw [sumS8_swap_sumList, sumList_map]
    have hsplit : cert0253Blocks =
        [cert0253Blocks[0]!, cert0253Blocks[1]!, cert0253Blocks[2]!] ++
        [cert0253Blocks[3]!, cert0253Blocks[4]!, cert0253Blocks[5]!, cert0253Blocks[6]!,
         cert0253Blocks[7]!, cert0253Blocks[8]!, cert0253Blocks[9]!] ++
        cert0253Blocks.drop 10 := rfl
    have h1 := congrArg (fun xs => sumList xs (fun x =>
      sumS8 (fun p => evalBlockCore ⟨0, by decide⟩ (relabel8 p (hostAdj8 code)) x.toBlockTerm8 (fun i => i)))) hsplit
    rw [h1, sumList_append, sumList_append]
    simp only [sumList, Int.add_zero]
    omega
  have hcunbr : cert0253Fast.cons.filter (fun c => isUnbranched c.name) =
      [cert0253Cons[0], cert0253Cons[1], cert0253Cons[2], cert0253Cons[3], cert0253Cons[4]] := rfl
  have hlunbr : cert0253Fast.locs.filter (fun l => isUnbranched l.name) =
      [cert0253Locs[7], cert0253Locs[8], cert0253Locs[9], cert0253Locs[10]] := rfl
  rw [hblocks, hcunbr, hlunbr, block0_sumS8_eq_evalB0Fast code, blocks_k4_sumS8_eq_evalB4Fast code,
      blocks_k6_sumS8_eq_evalB6Fast code]
  simp only [sumList, Int.add_zero]
  have hregroup : ∀ (b0 b1 b2 b4 b6 c0 c1 c2 c3 c4 l7 l8 l9 l10 bk : Int),
      (b0 + b1 + b2 + b4 + b6) + (c0 + (c1 + (c2 + (c3 + c4)))) + (l7 + (l8 + (l9 + l10))) + bk =
      b0 + b4 + b6 + (c0 + c1 + c4 + l9 + l10) + (b1 + b2 + (c2 + c3 + (l7 + l8)) + bk) := by omega
  rw [hregroup, evalK1Fast_eq code, evalK2Fast_eq code]
  rfl

theorem hostTotal8S8_neg_of_evalHostFast4 (code : Nat) (h : evalHostFast4 code < 0) :
    hostTotal8S8 cert0253 (hostAdj8 code) < 0 := by
  rw [← evalHostFast4_eq code]
  exact h

end Erdos128
