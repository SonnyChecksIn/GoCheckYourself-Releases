module

public import Erdos128.FastEval2

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

/-!
# Algebraic Equivalence: `evalHostFast4 code = hostTotal8S8 cert0253 (hostAdj8 code)`

Connects every component of `evalHostFast4` (`evalB0Fast`, `evalB4Fast`,
`evalB6Fast`, `evalK1Fast`, `evalK2Fast`) to `fastHostTotal8S8 cert0253Fast (hostAdj8 code)`,
and hence to `hostTotal8S8 cert0253 (hostAdj8 code)` via `fastHostTotal8S8_eq`.
-/

/- ========================================================================= -/
/- 1. General Helpers (`gMatFn`, `V64.getQR`, `sumS8`, `CertQ` unpacking)    -/
/- ========================================================================= -/

theorem blockQValid_getSym (b : FastBlock) (q : QMat) (hq : BlockQValid b q)
    (fy fz : Nat) (hfy : fy < hq.2.choose) (hfz : fz < hq.2.choose) :
    evalSquaresOnCodes b.rawSquares fy fz = qGetSym q fy fz := by
  have hspec := hq.2.choose_spec
  unfold qGetSym
  split
  · rename_i hle
    exact (hspec.2.2 fy fz hle hfz).symm
  · rename_i hgt
    have hle : fz ≤ fy := Nat.le_of_not_ge hgt
    rw [evalSquaresOnCodes_symm b.rawSquares fy fz]
    exact (hspec.2.2 fz fy hle hfy).symm

theorem locQValid_getSym (l : FastLoc) (q : QMat) (hq : LocQValid l q)
    (fy fz : Nat) (hfy : fy < hq.2.choose) (hfz : fz < hq.2.choose) :
    evalSquaresOnCodes l.rawSquares fy fz = qGetSym q fy fz := by
  have hspec := hq.2.choose_spec
  unfold qGetSym
  split
  · rename_i hle
    exact (hspec.2.2 fy fz hle hfz).symm
  · rename_i hgt
    have hle : fz ≤ fy := Nat.le_of_not_ge hgt
    rw [evalSquaresOnCodes_symm l.rawSquares fy fz]
    exact (hspec.2.2 fz fy hle hfy).symm

theorem sliceVec8_map {α β : Type} (d1 : α) (d2 : β) (f : α → β) (v : Fin 8 → α) :
    ∀ (m s : Nat), s + m ≤ 8 → (sliceVec8 d1 v s m).map f = sliceVec8 d2 (fun i => f (v i)) s m
  | 0, _, _ => rfl
  | m + 1, s, hsm => by
    simp only [sliceVec8]
    split
    · rename_i hs
      simp only [List.map_cons]
      congr 1
      exact sliceVec8_map d1 d2 f v m (s + 1) (by omega)
    · omega

theorem block_sumS8_eq_sumPermStep (b : FastBlock) (q : QMat) (hq : BlockQValid b q)
    (hka : b.k + 2 * b.a = 8) (hfam : FamPermInv b.k b.a b.typeCode b.fam)
    (g8 : Fin 8 → Fin 8 → Bool) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8) :
    sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i)) =
      Int.ofNat (factNat b.a * factNat b.a * b.weight) *
        sumPermStep (List.finRange 8) b.k [] (fun rts rem' =>
          if (inducedCodeLen ⟨0, by decide⟩ g8 rts b.k == b.typeCode) = true then
            sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
              sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
                let cy := inducedCodeLen ⟨0, by decide⟩ g8 (rts ++ y) (b.k + b.a)
                let cz := inducedCodeLen ⟨0, by decide⟩ g8 (rts ++ z) (b.k + b.a)
                qGetSym q (b.fam cy) (b.fam cz)))
          else 0) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  let F : List (Fin 8) → Int := fun v8 =>
    if (inducedCodeLen z8 g8 (v8.take b.k) b.k == b.typeCode) = true then
      let y := (v8.drop b.k).take b.a
      let z := (v8.drop (b.k + b.a)).take b.a
      Int.ofNat b.weight * evalSquaresOnCodes b.rawSquares
        (b.fam (inducedCodeLen z8 g8 (v8.take b.k ++ y) (b.k + b.a)))
        (b.fam (inducedCodeLen z8 g8 (v8.take b.k ++ z) (b.k + b.a)))
    else 0
  have hbridge : ∀ π : Fin 8 → Fin 8, IsPerm8 π →
      evalBlockCore z8 (relabel8 π g8) b.toBlockTerm8 id8 = F (sliceVec8 z8 π 0 8) := by
    intro π _
    have hpull_rts : inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 b.k) b.k =
        inducedCodeLen z8 g8 ((sliceVec8 z8 π 0 8).take b.k) b.k := by
      have h1 := inducedCodeLen_pullback z8 g8 π (sliceVec8 z8 id8 0 b.k) b.k (by simp [sliceVec8_length])
      have hmap : (sliceVec8 z8 id8 0 b.k).map π = (sliceVec8 z8 π 0 8).take b.k := by
        rw [sliceVec8_map z8 z8 π id8 b.k 0 (by omega)]
        have hsp : sliceVec8 z8 π 0 8 = sliceVec8 z8 π 0 (b.k + 2 * b.a) := by rw [hka]
        rw [hsp, sliceVec8_append_zero z8 π b.k (2 * b.a)]
        exact (List.take_left' (by simp [sliceVec8_length])).symm
      rw [hmap] at h1
      exact h1.symm
    have hpull_y : inducedCodeLen z8 (relabel8 π g8)
          (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 b.k b.a) (b.k + b.a) =
        inducedCodeLen z8 g8 ((sliceVec8 z8 π 0 8).take b.k ++ (sliceVec8 z8 π 0 8 |>.drop b.k |>.take b.a)) (b.k + b.a) := by
      have h1 := inducedCodeLen_pullback z8 g8 π (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 b.k b.a) (b.k + b.a)
        (by simp [sliceVec8_length])
      have hmap : (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 b.k b.a).map π =
          (sliceVec8 z8 π 0 8).take b.k ++ ((sliceVec8 z8 π 0 8).drop b.k).take b.a := by
        rw [List.map_append, sliceVec8_map z8 z8 π id8 b.k 0 (by omega), sliceVec8_map z8 z8 π id8 b.a b.k (by omega)]
        have hsp : sliceVec8 z8 π 0 8 = sliceVec8 z8 π 0 (b.k + (b.a + b.a)) := by rw [show b.k + (b.a + b.a) = 8 by omega]
        rw [hsp, sliceVec8_append_zero z8 π b.k (b.a + b.a), sliceVec8_append z8 π b.k b.a b.a]
        have hk_len : (sliceVec8 z8 π 0 b.k).length = b.k := by simp [sliceVec8_length]
        have ha_len : (sliceVec8 z8 π b.k b.a).length = b.a := by simp [sliceVec8_length]
        rw [List.take_left' hk_len, List.drop_left' hk_len, List.take_left' ha_len]
      rw [hmap] at h1
      exact h1.symm
    have hpull_z : inducedCodeLen z8 (relabel8 π g8)
          (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 (b.k + b.a) b.a) (b.k + b.a) =
        inducedCodeLen z8 g8 ((sliceVec8 z8 π 0 8).take b.k ++ ((sliceVec8 z8 π 0 8).drop (b.k + b.a)).take b.a) (b.k + b.a) := by
      have h1 := inducedCodeLen_pullback z8 g8 π (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 (b.k + b.a) b.a) (b.k + b.a)
        (by simp [sliceVec8_length])
      have hmap : (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 (b.k + b.a) b.a).map π =
          (sliceVec8 z8 π 0 8).take b.k ++ ((sliceVec8 z8 π 0 8).drop (b.k + b.a)).take b.a := by
        rw [List.map_append, sliceVec8_map z8 z8 π id8 b.k 0 (by omega), sliceVec8_map z8 z8 π id8 b.a (b.k + b.a) (by omega)]
        have hsp : sliceVec8 z8 π 0 8 = sliceVec8 z8 π 0 (b.k + (b.a + b.a)) := by rw [show b.k + (b.a + b.a) = 8 by omega]
        rw [hsp, sliceVec8_append_zero z8 π b.k (b.a + b.a), sliceVec8_append z8 π b.k b.a b.a]
        have hk_len : (sliceVec8 z8 π 0 b.k).length = b.k := by simp [sliceVec8_length]
        have hka_len : (sliceVec8 z8 π 0 b.k ++ sliceVec8 z8 π b.k b.a).length = b.k + b.a := by
          simp [sliceVec8_length]
        have hz_len : (sliceVec8 z8 π (b.k + b.a) b.a).length = b.a := by simp [sliceVec8_length]
        rw [List.take_left' hk_len, ← List.append_assoc, List.drop_left' hka_len, List.take_of_length_le (Nat.le_of_eq hz_len)]
      rw [hmap] at h1
      exact h1.symm
    dsimp only [evalBlockCore]
    rw [FastBlock.evalSquares_eq]
    change (if (inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 b.k) b.k == b.typeCode) = true then
        Int.ofNat b.weight * evalSquaresOnCodes b.rawSquares
          (b.fam (inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 b.k b.a) (b.k + b.a)))
          (b.fam (inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 (b.k + b.a) b.a) (b.k + b.a)))
      else 0) = F (sliceVec8 z8 π 0 8)
    rw [hpull_rts, hpull_y, hpull_z]
  rw [sumS8_eq_fact_mul_sumPermStep 8 (by decide) _ F hbridge]
  rw [show Int.ofNat (factNat (8 - 8)) = 1 from rfl, Int.one_mul]
  have hsplit : 8 = b.k + (b.a + b.a) := by omega
  rw [show sumPermStep (List.finRange 8) 8 [] (fun p _ => F p) =
      sumPermStep (List.finRange 8) (b.k + (b.a + b.a)) [] (fun p _ => F p) by
    congr 1]
  rw [sumPermStep_add (List.finRange 8) b.k (b.a + b.a) (fun p _ => F p)]
  have h_inner : ∀ rts rem', rts.length = b.k → rem'.Nodup →
      sumPermStep rem' (b.a + b.a) [] (fun yz _ => F (rts ++ yz)) =
      Int.ofNat (factNat b.a * factNat b.a * b.weight) *
        (if (inducedCodeLen z8 g8 rts b.k == b.typeCode) = true then
          sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
            sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
              let cy := inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)
              let cz := inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)
              qGetSym q (b.fam cy) (b.fam cz)))
        else 0) := by
    intro rts rem' hrts hnod
    have hconst : sumPermStep rem' (b.a + b.a) [] (fun yz _ => F (rts ++ yz)) =
        sumPermStep rem' (b.a + b.a) [] (fun yz _ =>
          if (inducedCodeLen z8 g8 rts b.k == b.typeCode) = true then
            let y := yz.take b.a
            let z := (yz.drop b.a).take b.a
            Int.ofNat b.weight * qGetSym q
              (b.fam (inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)))
              (b.fam (inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)))
          else 0) := by
      apply sumPermStep_congr
      intro yz _ hyz
      have htake_rts : (rts ++ yz).take b.k = rts := List.take_left' hrts
      have hdrop_y : ((rts ++ yz).drop b.k).take b.a = yz.take b.a := by
        rw [List.drop_left' hrts]
      have hdrop_z : ((rts ++ yz).drop (b.k + b.a)).take b.a = (yz.drop b.a).take b.a := by
        rw [← List.drop_drop, List.drop_left' hrts]
      dsimp only [F]
      rw [htake_rts, hdrop_y, hdrop_z]
      split
      · congr 1
        have hlt := hq.2.choose_spec.2.1
        exact blockQValid_getSym b q hq _ _ (hlt _) (hlt _)
      · rfl
    rw [hconst]
    by_cases htc : (inducedCodeLen z8 g8 rts b.k == b.typeCode) = true
    · simp only [htc, ↓reduceIte]
      have htc_eq : inducedCodeLen z8 g8 rts b.k = b.typeCode := beq_iff_eq.mp htc
      let G : List (Fin 8) → List (Fin 8) → Int := fun y z =>
        if y.length == b.a && z.length == b.a then
          Int.ofNat b.weight * qGetSym q
            (b.fam (inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)))
            (b.fam (inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)))
        else 0
      have hG : ∀ y1 y2 z1 z2, y1.Perm y2 → z1.Perm z2 → G y1 z1 = G y2 z2 := by
        intro y1 y2 z1 z2 hy hz
        have hly : y1.length = y2.length := hy.length_eq
        have hlz : z1.length = z2.length := hz.length_eq
        by_cases hy_len : y1.length = b.a
        · have hy2_len : y2.length = b.a := hly.symm.trans hy_len
          by_cases hz_len : z1.length = b.a
          · have hz2_len : z2.length = b.a := hlz.symm.trans hz_len
            dsimp only [G]
            simp only [hy_len, hy2_len, hz_len, hz2_len, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rw [hfam g8 rts y1 y2 hirr hsym hrts hy_len hy htc_eq,
                hfam g8 rts z1 z2 hirr hsym hrts hz_len hz htc_eq]
          · dsimp only [G]
            have hz2_ne : ¬ z2.length = b.a := fun h => hz_len (hlz.trans h)
            simp [hz_len, hz2_ne]
        · dsimp only [G]
          have hy2_ne : ¬ y2.length = b.a := fun h => hy_len (hly.trans h)
          simp [hy_len, hy2_ne]
      have hG_match : sumPermStep rem' (b.a + b.a) [] (fun yz _ =>
          Int.ofNat b.weight * qGetSym q
            (b.fam (inducedCodeLen z8 g8 (rts ++ yz.take b.a) (b.k + b.a)))
            (b.fam (inducedCodeLen z8 g8 (rts ++ (yz.drop b.a).take b.a) (b.k + b.a)))) =
          sumPermStep rem' (b.a + b.a) [] (fun yz _ => G (yz.take b.a) ((yz.drop b.a).take b.a)) := by
        apply sumPermStep_congr
        intro yz hyz_len _
        have hlen1 : (yz.take b.a).length = b.a := by simp [List.length_take]; omega
        have hlen2 : ((yz.drop b.a).take b.a).length = b.a := by simp [List.length_take, List.length_drop]; omega
        dsimp only [G]
        simp [hlen1, hlen2]
      rw [hG_match, sumPermStep_double_subsets rem' hnod b.a G hG]
      have hsub_eq : sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
            sumList (subsetsWithRem b.a rem2) (fun (z, _) => G y z)) =
          Int.ofNat b.weight * sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
            sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
              qGetSym q
                (b.fam (inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)))
                (b.fam (inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a))))) := by
        rw [← sumList_smul]
        apply sumList_congr
        intro ⟨y, rem2⟩ hy_mem
        have hys := subsetsWithRem_spec b.a rem' hnod (y, rem2) hy_mem
        rw [← sumList_smul]
        apply sumList_congr
        intro ⟨z, r3⟩ hz_mem
        have hzs := subsetsWithRem_spec b.a rem2 hys.2.1 (z, r3) hz_mem
        dsimp only [G]
        simp [hys.1, hzs.1]
      rw [hsub_eq, ← Int.mul_assoc, int_ofNat_mul_eq]
    · simp only [htc, Bool.false_eq_true, ↓reduceIte]
      rw [sumPermStep_zero_fn, Int.mul_zero]
  have houter : sumPermStep (List.finRange 8) b.k [] (fun rts rem' =>
      sumPermStep rem' (b.a + b.a) [] (fun yz _ => F (rts ++ yz))) =
      sumPermStep (List.finRange 8) b.k [] (fun rts rem' =>
        Int.ofNat (factNat b.a * factNat b.a * b.weight) *
          (if (inducedCodeLen z8 g8 rts b.k == b.typeCode) = true then
            sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
              sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
                qGetSym q (b.fam (inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)))
                          (b.fam (inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)))))
          else 0)) := by
    apply sumPermStep_nodup (List.finRange 8) (List.nodup_finRange 8) b.k []
    intro rts rem' hrts hnod _
    simp only [List.length_nil, Nat.zero_add] at hrts
    exact h_inner rts rem' hrts hnod
  rw [houter]
  rw [show (fun rts rem' => Int.ofNat (factNat b.a * factNat b.a * b.weight) * _) =
      (fun rts rem' => (if (inducedCodeLen z8 g8 rts b.k == b.typeCode) = true then
        sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
          sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
            qGetSym q (b.fam (inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)))
                      (b.fam (inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)))))
        else 0) * Int.ofNat (factNat b.a * factNat b.a * b.weight)) from by
    funext rts rem'; exact Int.mul_comm _ _]
  rw [sumPermStep_smul_right, Int.mul_comm]

theorem v64_getQR_extMask6QR (vm : V64 (V64 Int)) (g : Nat → Nat → Bool)
    (revRoots : List Nat) (hlen : revRoots.length = 6) (u v : Nat) :
    let qu := extMask6QR g revRoots u
    let qv := extMask6QR g revRoots v
    V64.getQR (V64.getQR vm qu.1 qu.2) qv.1 qv.2 =
      V64.getNat (V64.getNat vm (extMask6Rev g revRoots u)) (extMask6Rev g revRoots v) := by
  match revRoots with
  | [r5, r4, r3, r2, r1, r0] =>
    simp only [extMask6QR, extMask6Rev]
    have hq1 : ((if g r3 u then 1 else 0) + (if g r4 u then 2 else 0) + (if g r5 u then 4 else 0)) < 8 := by
      split <;> split <;> split <;> omega
    have hr1 : ((if g r0 u then 1 else 0) + (if g r1 u then 2 else 0) + (if g r2 u then 4 else 0)) < 8 := by
      split <;> split <;> split <;> omega
    have hq2 : ((if g r3 v then 1 else 0) + (if g r4 v then 2 else 0) + (if g r5 v then 4 else 0)) < 8 := by
      split <;> split <;> split <;> omega
    have hr2 : ((if g r0 v then 1 else 0) + (if g r1 v then 2 else 0) + (if g r2 v then 4 else 0)) < 8 := by
      split <;> split <;> split <;> omega
    rw [V64.getQR_eq_getNat vm _ _ hq1 hr1]
    rw [V64.getQR_eq_getNat (V64.getNat vm _) _ _ hq2 hr2]
    have hu : 8 * ((if g r3 u then 1 else 0) + (if g r4 u then 2 else 0) + (if g r5 u then 4 else 0)) +
        ((if g r0 u then 1 else 0) + (if g r1 u then 2 else 0) + (if g r2 u then 4 else 0)) =
        (if g r0 u then 1 else 0) + (if g r1 u then 2 else 0) + (if g r2 u then 4 else 0) +
        (if g r3 u then 8 else 0) + (if g r4 u then 16 else 0) + (if g r5 u then 32 else 0) := by
      cases g r3 u <;> cases g r4 u <;> cases g r5 u <;> simp <;> omega
    have hv : 8 * ((if g r3 v then 1 else 0) + (if g r4 v then 2 else 0) + (if g r5 v then 4 else 0)) +
        ((if g r0 v then 1 else 0) + (if g r1 v then 2 else 0) + (if g r2 v then 4 else 0)) =
        (if g r0 v then 1 else 0) + (if g r1 v then 2 else 0) + (if g r2 v then 4 else 0) +
        (if g r3 v then 8 else 0) + (if g r4 v then 16 else 0) + (if g r5 v then 32 else 0) := by
      cases g r3 v <;> cases g r4 v <;> cases g r5 v <;> simp <;> omega
    rw [hu, hv]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exfalso; simp at hlen

/- ========================================================================= -/
/- 2. `evalB0Fast` Equivalence (Block 0, `k = 0`)                            -/
/- ========================================================================= -/

theorem inducedCodeLen_4_eq (code : Nat) (y0 y1 y2 y3 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [y0, y1, y2, y3] 4 =
      inducedCode4 code [y0.val, y1.val, y2.val, y3.val] := by
  change addPairsLt _ _ _ 3 3 (addPairsLt _ _ _ 2 2 (addPairsLt _ _ _ 1 1 0)) = _
  simp only [addPairsLt_step, addPairsLt_zero, nthDef, inducedCode4]
  have p01 : pairBit 0 1 = 0 := rfl
  have p02 : pairBit 0 2 = 1 := rfl
  have p12 : pairBit 1 2 = 2 := rfl
  have p03 : pairBit 0 3 = 3 := rfl
  have p13 : pairBit 1 3 = 4 := rfl
  have p23 : pairBit 2 3 = 5 := rfl
  rw [p01, p02, p12, p03, p13, p23]
  simp only [Nat.reducePow, Nat.zero_add]
  rfl

theorem block0_sumS8_eq_evalB0Fast (code : Nat) :
    sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code))
        (cert0253Blocks[0]!).toBlockTerm8 (fun i => i)) = evalB0Fast code := by
  have hqv : BlockQValid (cert0253Blocks[0]!) qMat_b_0 := blockQValid_0
  have hinv0 := (cert0253_fastInv).1 (cert0253Blocks[0]!) (by
    change cert0253Blocks[0]! ∈ cert0253Blocks
    rw [show cert0253Blocks[0]! = cert0253Blocks[0] from rfl]
    exact List.getElem_mem _)
  rw [block_sumS8_eq_sumPermStep (cert0253Blocks[0]!) qMat_b_0 hqv hinv0.1 hinv0.2.2
        (hostAdj8 code) (hostAdj8_irrefl code) (hostAdj8_symm code)]
  have hb0_k : (cert0253Blocks[0]!).k = 0 := rfl
  have hb0_a : (cert0253Blocks[0]!).a = 4 := rfl
  have hb0_tc : (cert0253Blocks[0]!).typeCode = 0 := rfl
  have hb0_w : (cert0253Blocks[0]!).weight = 20000 := rfl
  have hb0_fam : (cert0253Blocks[0]!).fam = fun cy => famTree_0_4_0.getD 0 (cy >>> 0) := rfl
  rw [hb0_k, hb0_a, hb0_tc, hb0_w]
  change Int.ofNat (factNat 4 * factNat 4 * 20000) *
    (if (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([] : List (Fin 8)) 0 == 0) = true then
      sumList (subsetsWithRem 4 (List.finRange 8)) (fun (y, rem2) =>
        sumList (subsetsWithRem 4 rem2) (fun (z, _) =>
          qGetSym qMat_b_0
            ((cert0253Blocks[0]!).fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([] ++ y) (0 + 4)))
            ((cert0253Blocks[0]!).fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([] ++ z) (0 + 4)))))
    else 0) = evalB0Fast code
  have hic0 : (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([] : List (Fin 8)) 0 == 0) = true := rfl
  rw [hic0]
  simp only [↓reduceIte]
  have hmult : Int.ofNat (factNat 4 * factNat 4 * 20000) = 11520000 := by decide
  rw [hmult]
  unfold evalB0Fast
  rw [stSub4_eq_subsetsWithRem, sumList_map]
  congr 1
  apply sumList_congr
  intro ⟨y, rem4⟩ hy_mem
  have hys := subsetsWithRem_spec 4 (List.finRange 8) (List.nodup_finRange 8) (y, rem4) hy_mem
  dsimp only at hys
  have hlen_rem4 : rem4.length = 4 := by
    have hp := hys.2.2.length_eq
    rw [List.length_append, hys.1, List.length_finRange] at hp
    omega
  rw [← hlen_rem4, subsetsWithRem_self rem4]
  simp only [sumList, Int.add_zero]
  match y with
  | [y0, y1, y2, y3] =>
    match rem4 with
    | [z0, z1, z2, z3] =>
      have hfam_y : (cert0253Blocks[0]!).fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([] ++ [y0, y1, y2, y3]) (0 + 4)) =
          famTree_0_4_0.getD 0 (inducedCode4 code [y0.val, y1.val, y2.val, y3.val]) := by
        rw [hb0_fam, List.nil_append, Nat.zero_add]
        dsimp only
        rw [Nat.shiftRight_zero, inducedCodeLen_4_eq]
      have hfam_z : (cert0253Blocks[0]!).fam (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) ([] ++ [z0, z1, z2, z3]) (0 + 4)) =
          famTree_0_4_0.getD 0 (inducedCode4 code [z0.val, z1.val, z2.val, z3.val]) := by
        rw [hb0_fam, List.nil_append, Nat.zero_add]
        dsimp only
        rw [Nat.shiftRight_zero, inducedCodeLen_4_eq]
      simp only [List.length_cons, List.length_nil]
      dsimp only [List.map]
      rw [hfam_y, hfam_z]
      exact (qm3_b0_eq _ _ (famTree_0_4_0_lt_nf_7 _) (famTree_0_4_0_lt_nf_7 _)).symm
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      exfalso; simp at hlen_rem4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    exfalso; simp at hys

/- ========================================================================= -/
/- 3. Shared Permutation, `MatchSeq`, and `inducedCodeLen` Infrastructure    -/
/- ========================================================================= -/

def toFin8 (x : Nat) : Fin 8 :=
  if h : x < 8 then ⟨x, h⟩ else ⟨0, by decide⟩

theorem toFin8_val {x : Nat} (hx : x < 8) : (toFin8 x).val = x := by
  simp [toFin8, hx]

theorem toFin8_finVal (u : Fin 8) : toFin8 u.val = u := by
  simp [toFin8, u.isLt]

theorem map_toFin8_finVal (xs : List (Fin 8)) : (xs.map Fin.val).map toFin8 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [toFin8_finVal, ih]

def permuteList {α : Type} (d : α) (xs : List α) (p : List Nat) : List α :=
  p.map (fun i => nthDef d xs i)

theorem permuteList_length {α : Type} (d : α) (xs : List α) (p : List Nat) :
    (permuteList d xs p).length = p.length := by
  simp [permuteList]

theorem nthDef_permuteList {α : Type} (d : α) (xs : List α) (p : List Nat) (i : Nat)
    (hi : i < p.length) :
    nthDef d (permuteList d xs p) i = nthDef d xs (nthDef 0 p i) := by
  unfold permuteList
  exact nthDef_map_lt (fun j => nthDef d xs j) d 0 p i hi

def permStepList (rem : List (Fin 8)) : Nat → List (Fin 8) → List (List (Fin 8) × List (Fin 8))
  | 0, acc => [(acc.reverse, rem)]
  | k + 1, acc => rem.flatMap (fun y => permStepList (rem.erase y) k (y :: acc))

theorem sumPermStep_eq_sumList_permStepList (rem : List (Fin 8)) :
    ∀ (k : Nat) (acc : List (Fin 8)) (F : List (Fin 8) → List (Fin 8) → Int),
      sumPermStep rem k acc F = sumList (permStepList rem k acc) (fun pr => F pr.1 pr.2)
  | 0, acc, F => by simp [sumPermStep, permStepList, sumList]
  | k + 1, acc, F => by
    simp only [sumPermStep, permStepList, sumList_concatMap]
    apply sumList_congr
    intro y _
    exact sumPermStep_eq_sumList_permStepList (rem.erase y) k (y :: acc) F

def descFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * descFact (n - 1) k

theorem not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (xs : List α), xs.Nodup → x ∉ xs.erase x
  | [], _ => by simp
  | y :: ys, hnod => by
    simp only [List.erase_cons]
    split
    · rename_i heq
      have hxy := beq_iff_eq.mp heq
      subst hxy
      exact (List.nodup_cons.mp hnod).1
    · rename_i hne
      simp only [List.mem_cons]
      intro h
      rcases h with heq | h'
      · simp [heq] at hne
      · exact not_mem_erase_of_nodup x ys (List.nodup_cons.mp hnod).2 h'

theorem nthDef_mem_of_lt {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat), i < xs.length → nthDef d xs i ∈ xs
  | [], _, hi => by simp at hi
  | x :: _, 0, _ => by simp [nthDef]
  | _ :: xs, i + 1, hi => by
    simp only [nthDef, List.length_cons] at hi ⊢
    exact List.mem_cons_of_mem _ (nthDef_mem_of_lt d xs i (by omega))

theorem descFact_self : ∀ k : Nat, descFact k k = factNat k
  | 0 => rfl
  | k + 1 => by
    simp only [descFact, factNat, Nat.add_sub_cancel]
    rw [descFact_self k]

theorem list_map_const_sum {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp [List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem permStepList_length (rem : List (Fin 8)) :
    ∀ (k : Nat) (acc : List (Fin 8)),
      rem.Nodup → k ≤ rem.length →
      (permStepList rem k acc).length = descFact rem.length k
  | 0, _, _, _ => rfl
  | k + 1, acc, hnod, hle => by
    simp only [permStepList, List.length_flatMap]
    have hmap : (rem.map (fun y => (permStepList (rem.erase y) k (y :: acc)).length)) =
        rem.map (fun _ => descFact (rem.length - 1) k) := by
      apply List.map_congr_left
      intro y hy
      have hlen_er : (rem.erase y).length = rem.length - 1 := List.length_erase_of_mem hy
      have hrec := permStepList_length (rem.erase y) k (y :: acc) (hnod.erase y) (by omega)
      rw [hrec, hlen_er]
    rw [hmap, list_map_const_sum, descFact]

private theorem nodup_flatMap_priv {α β : Type} (f : α → List β) :
    ∀ (xs : List α), xs.Nodup →
      (∀ x ∈ xs, (f x).Nodup) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z, z ∈ f x → z ∈ f y → False) →
      (xs.flatMap f).Nodup
  | [], _, _, _ => .nil
  | x :: xs, hnod, hfnod, hdisj => by
    simp only [List.flatMap_cons]
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hfx := hfnod x (by simp)
    have hrest := nodup_flatMap_priv f xs hxs_nod
      (fun a ha => hfnod a (by simp [ha]))
      (fun a ha b hb hab z za zb => hdisj a (by simp [ha]) b (by simp [hb]) hab z za zb)
    rw [List.nodup_append]
    refine ⟨hfx, hrest, ?_⟩
    intro z hzfx z' hzfxs heq
    subst heq
    rw [List.mem_flatMap] at hzfxs
    obtain ⟨y, hy, hzy⟩ := hzfxs
    have hne : x ≠ y := fun h => hx_not (h ▸ hy)
    exact hdisj x (by simp) y (by simp [hy]) hne z hzfx hzy

theorem permStepList_spec (rem : List (Fin 8)) :
    ∀ (k : Nat) (acc : List (Fin 8)),
      rem.Nodup →
      ((permStepList rem k acc).map Prod.fst).Nodup ∧
      (∀ pr ∈ permStepList rem k acc,
        ∃ suf : List (Fin 8),
          pr.1 = acc.reverse ++ suf ∧
          suf.length = k ∧
          suf.Nodup ∧
          (∀ x ∈ suf, x ∈ rem))
  | 0, acc, _ => by
    simp only [permStepList, List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self, true_and]
    intro pr hpr
    simp only [List.mem_singleton] at hpr
    subst hpr
    exact ⟨[], by simp, rfl, .nil, fun _ h => by simp at h⟩
  | k + 1, acc, hnod => by
    have hih : ∀ y ∈ rem,
        ((permStepList (rem.erase y) k (y :: acc)).map Prod.fst).Nodup ∧
        (∀ pr ∈ permStepList (rem.erase y) k (y :: acc),
          ∃ suf : List (Fin 8),
            pr.1 = (y :: acc).reverse ++ suf ∧
            suf.length = k ∧
            suf.Nodup ∧
            (∀ x ∈ suf, x ∈ rem.erase y)) :=
      fun y _ => permStepList_spec (rem.erase y) k (y :: acc) (hnod.erase y)
    constructor
    · simp only [permStepList, List.map_flatMap]
      apply nodup_flatMap_priv (fun y => (permStepList (rem.erase y) k (y :: acc)).map Prod.fst) rem hnod
      · intro y hy; exact (hih y hy).1
      · intro y1 hy1 y2 hy2 hne z hz1 hz2
        rw [List.mem_map] at hz1 hz2
        obtain ⟨pr1, hpr1, rfl⟩ := hz1
        obtain ⟨pr2, hpr2, heq⟩ := hz2
        obtain ⟨suf1, h1, _⟩ := (hih y1 hy1).2 pr1 hpr1
        obtain ⟨suf2, h2, _⟩ := (hih y2 hy2).2 pr2 hpr2
        rw [h1, h2] at heq
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at heq
        have heq2 := List.append_cancel_left heq
        injection heq2 with hy_eq
        exact hne hy_eq.symm
    · intro pr hpr
      simp only [permStepList, List.mem_flatMap] at hpr
      obtain ⟨y, hy, hpr_y⟩ := hpr
      obtain ⟨suf, h1, hlen, hsnod, hsub⟩ := (hih y hy).2 pr hpr_y
      refine ⟨y :: suf, ?_, by simp [hlen], ?_, ?_⟩
      · rw [h1]; simp [List.reverse_cons, List.append_assoc]
      · refine List.nodup_cons.mpr ⟨?_, hsnod⟩
        intro hym
        exact not_mem_erase_of_nodup y rem hnod (hsub y hym)
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hy
        · exact List.mem_of_mem_erase (hsub x hx')

def idxOfNat {α : Type} [BEq α] (y : α) : List α → Nat
  | [] => 0
  | x :: xs => if x == y then 0 else idxOfNat y xs + 1

theorem idxOfNat_spec {α : Type} [BEq α] [LawfulBEq α] (d : α) (y : α) :
    ∀ (xs : List α), y ∈ xs → idxOfNat y xs < xs.length ∧ nthDef d xs (idxOfNat y xs) = y
  | [], hy => by simp at hy
  | x :: xs, hy => by
    simp only [idxOfNat]
    by_cases hxy : (x == y) = true
    · simp only [hxy, ↓reduceIte, List.length_cons]
      exact ⟨Nat.zero_lt_succ _, (beq_iff_eq.mp hxy)⟩
    · simp only [hxy, List.length_cons]
      have hy' : y ∈ xs := by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · simp at hxy
        · exact hy'
      have ih := idxOfNat_spec d y xs hy'
      exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

theorem nthDef_inj_nodup {α : Type} (d : α) :
    ∀ (xs : List α) (i j : Nat), xs.Nodup → i < xs.length → j < xs.length →
      nthDef d xs i = nthDef d xs j → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | x :: xs, 0, j + 1, hnod, _, hj, heq => by
    exfalso
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hmem : nthDef d xs j ∈ xs := nthDef_mem_of_lt d xs j (by simp at hj; omega)
    simp only [nthDef] at heq
    exact hx_not (heq ▸ hmem)
  | x :: xs, i + 1, 0, hnod, hi, _, heq => by
    exfalso
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hmem : nthDef d xs i ∈ xs := nthDef_mem_of_lt d xs i (by simp at hi; omega)
    simp only [nthDef] at heq
    exact hx_not (heq.symm ▸ hmem)
  | _ :: xs, i + 1, j + 1, hnod, hi, hj, heq => by
    have hxs_nod := (List.nodup_cons.mp hnod).2
    simp only [nthDef] at heq
    have := nthDef_inj_nodup d xs i j hxs_nod (by simp at hi; omega) (by simp at hj; omega) heq
    omega

def findPosList {α : Type} [BEq α] (xs ys : List α) : List Nat :=
  ys.map (fun y => idxOfNat y xs)

theorem findPosList_spec {α : Type} [BEq α] [LawfulBEq α] (d : α) (xs ys : List α)
    (_hxs : xs.Nodup) (hys : ys.Nodup) (hsub : ∀ y ∈ ys, y ∈ xs) :
    (findPosList xs ys).length = ys.length ∧
    (findPosList xs ys).Nodup ∧
    (∀ i ∈ findPosList xs ys, i < xs.length) ∧
    permuteList d xs (findPosList xs ys) = ys := by
  refine ⟨by simp [findPosList], ?_, ?_, ?_⟩
  · unfold findPosList
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons]
      have hy_not : y ∉ ys := (List.nodup_cons.mp hys).1
      have hys_nod := (List.nodup_cons.mp hys).2
      constructor
      · intro hm
        rw [List.mem_map] at hm
        obtain ⟨z, hz, heq⟩ := hm
        have h1 := (idxOfNat_spec d y xs (hsub y (by simp))).2
        have h2 := (idxOfNat_spec d z xs (hsub z (by simp [hz]))).2
        rw [heq, h1] at h2
        exact hy_not (h2 ▸ hz)
      · exact ih hys_nod (fun z hz => hsub z (by simp [hz]))
  · intro i hi
    rw [findPosList, List.mem_map] at hi
    obtain ⟨y, hy, rfl⟩ := hi
    exact (idxOfNat_spec d y xs (hsub y hy)).1
  · unfold permuteList findPosList
    rw [List.map_map]
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, Function.comp_def]
      congr 1
      · exact (idxOfNat_spec d y xs (hsub y (by simp))).2
      · exact ih (List.nodup_cons.mp hys).2 (fun z hz => hsub z (by simp [hz]))

theorem permuteList_nodup_of_nodup {α : Type} (d : α) (ds : List α) (hds : ds.Nodup) :
    ∀ (p : List Nat), p.Nodup → (∀ i ∈ p, i < ds.length) → (permuteList d ds p).Nodup := by
  intro p hnod_p hlt_p
  induction p with
  | nil => exact .nil
  | cons i p' ih =>
    simp only [permuteList, List.map_cons, List.nodup_cons]
    have hi_not : i ∉ p' := (List.nodup_cons.mp hnod_p).1
    constructor
    · intro hm
      rw [List.mem_map] at hm
      obtain ⟨j, hj, heq⟩ := hm
      have hij := nthDef_inj_nodup d ds j i hds (hlt_p j (by simp [hj])) (hlt_p i (by simp)) heq
      exact hi_not (hij ▸ hj)
    · exact ih (List.nodup_cons.mp hnod_p).2 (fun j hj => hlt_p j (by simp [hj]))

theorem permuteList_nodup_inj {α : Type} (d : α) (ds : List α) (hds : ds.Nodup) :
    ∀ (p1 p2 : List Nat),
      p1.length = p2.length →
      (∀ i ∈ p1, i < ds.length) → (∀ i ∈ p2, i < ds.length) →
      permuteList d ds p1 = permuteList d ds p2 → p1 = p2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h1, _, _, _ => by simp at h1
  | _ :: _, [], h1, _, _, _ => by simp at h1
  | i1 :: p1, i2 :: p2, h1, hi1, hi2, heq => by
    simp only [permuteList, List.map_cons] at heq
    injection heq with hhd htl
    have hi1_lt : i1 < ds.length := hi1 i1 (by simp)
    have hi2_lt : i2 < ds.length := hi2 i2 (by simp)
    have hid : i1 = i2 := nthDef_inj_nodup d ds i1 i2 hds hi1_lt hi2_lt hhd
    subst hid
    congr 1
    simp only [List.length_cons] at h1
    exact permuteList_nodup_inj d ds hds p1 p2 (by omega)
      (fun i hi => hi1 i (by simp [hi])) (fun i hi => hi2 i (by simp [hi])) htl

private theorem nodup_map_on_priv {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.Nodup →
      (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
      (xs.map f).Nodup
  | [], _, _ => .nil
  | x :: xs, hnod, hinj => by
    simp only [List.map_cons, List.nodup_cons]
    have hx_not := (List.nodup_cons.mp hnod).1
    have hxs_nod := (List.nodup_cons.mp hnod).2
    constructor
    · intro hm
      rw [List.mem_map] at hm
      obtain ⟨y, hy, heq⟩ := hm
      have hxy := hinj y (by simp [hy]) x (by simp) heq
      exact hx_not (hxy ▸ hy)
    · exact nodup_map_on_priv f xs hxs_nod (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))

theorem sumPermStep_sub_eq_sumList_perms (ds : List (Fin 8)) (k : Nat) (hds_len : ds.length = k)
    (hds_nod : ds.Nodup) (ps : List (List Nat))
    (hps_nod : ps.Nodup) (hps_len : ps.length = factNat k)
    (hps_mem : ∀ p ∈ ps, p.length = k ∧ p.Nodup ∧ ∀ i ∈ p, i < k)
    (hps_comp : ∀ p : List Nat, p.length = k → p.Nodup → (∀ i ∈ p, i < k) → p ∈ ps)
    (F : List (Fin 8) → Int) :
    sumPermStep ds k [] (fun p _ => F p) =
      sumList ps (fun p => F (permuteList ⟨0, by decide⟩ ds p)) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  rw [sumPermStep_eq_sumList_permStepList ds k [] (fun p _ => F p)]
  have hmap : sumList (permStepList ds k []) (fun pr => F pr.1) =
      sumList ((permStepList ds k []).map Prod.fst) F := by
    rw [sumList_map]
  rw [hmap]
  have hperm : ((permStepList ds k []).map Prod.fst).Perm (ps.map (permuteList z8 ds)) := by
    apply perm_of_nodup_subset_len
    · exact (permStepList_spec ds k [] hds_nod).1
    · apply nodup_map_on_priv (permuteList z8 ds) ps hps_nod
      intro q hq p hp heq
      have hq_ok := hps_mem q hq
      have hp_ok := hps_mem p hp
      exact permuteList_nodup_inj z8 ds hds_nod q p
        (by rw [hq_ok.1, hp_ok.1])
        (fun i hi => by rw [hds_len]; exact hq_ok.2.2 i hi)
        (fun i hi => by rw [hds_len]; exact hp_ok.2.2 i hi)
        heq
    · rw [List.length_map, permStepList_length ds k [] hds_nod (by omega),
          hds_len, descFact_self, List.length_map, hps_len]
    · intro rts hrts
      rw [List.mem_map] at hrts
      obtain ⟨pr, hpr, rfl⟩ := hrts
      obtain ⟨suf, heq, hlen, hsnod, hsub⟩ := (permStepList_spec ds k [] hds_nod).2 pr hpr
      simp only [List.reverse_nil, List.nil_append] at heq
      rw [heq] at *
      have hfp := findPosList_spec z8 ds suf hds_nod hsnod hsub
      have hp_in : findPosList ds suf ∈ ps :=
        hps_comp (findPosList ds suf) (by rw [hfp.1, hlen]) hfp.2.1
          (fun i hi => by rw [← hds_len]; exact hfp.2.2.1 i hi)
      rw [List.mem_map]
      exact ⟨findPosList ds suf, hp_in, hfp.2.2.2⟩
  rw [sumList_eq_of_perm hperm, sumList_map]

theorem nodup_perm_of_mem_iff {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y _ => exfalso; have := (hmem y).mpr (by simp); simp at this
  | cons x xs ih =>
    have hx_not := (List.nodup_cons.mp hx).1
    have hxs_nod := (List.nodup_cons.mp hx).2
    have hxy : x ∈ ys := (hmem x).mp (by simp)
    have hperm_ys : (x :: ys.erase x).Perm ys := (List.perm_cons_erase hxy).symm
    have hrec : xs.Perm (ys.erase x) := by
      apply ih (ys.erase x) hxs_nod (hy.erase x)
      intro z
      constructor
      · intro hz
        have hzx : z ≠ x := fun heq => hx_not (heq ▸ hz)
        exact (List.mem_erase_of_ne hzx).mpr ((hmem z).mp (by simp [hz]))
      · intro hz
        have hzx : z ≠ x := fun heq => not_mem_erase_of_nodup x ys hy (heq ▸ hz)
        have hzy : z ∈ ys := List.mem_of_mem_erase hz
        have hzx_cons := (hmem z).mpr hzy
        simp only [List.mem_cons] at hzx_cons
        rcases hzx_cons with rfl | h'
        · exact absurd rfl hzx
        · exact h'
    exact (hrec.cons x).trans hperm_ys

theorem sumPermStep_eq_subsets_allPerms (k : Nat) (_hk : k ≤ 8) (ps : List (List Nat))
    (hps_nod : ps.Nodup) (hps_len : ps.length = factNat k)
    (hps_mem : ∀ p ∈ ps, p.length = k ∧ p.Nodup ∧ ∀ i ∈ p, i < k)
    (hps_comp : ∀ p : List Nat, p.length = k → p.Nodup → (∀ i ∈ p, i < k) → p ∈ ps)
    (F : List (Fin 8) → List (Fin 8) → Int)
    (hF_rem : ∀ rts r1 r2, rts.length = k → rts.Nodup → r1.Nodup → r2.Nodup →
      r1.Perm r2 → F rts r1 = F rts r2) :
    sumPermStep (List.finRange 8) k [] F =
      sumList (subsetsWithRem k (List.finRange 8)) (fun (sub, rem') =>
        sumList ps (fun p => F (permuteList ⟨0, by decide⟩ sub p) rem')) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let compRem (rts : List (Fin 8)) : List (Fin 8) :=
    (List.finRange 8).filter (fun x => !(rts.contains x))
  have hcomp_nod : ∀ rts, (compRem rts).Nodup := fun rts => (List.nodup_finRange 8).filter _
  have hstep1 : sumPermStep (List.finRange 8) k [] F =
      sumPermStep (List.finRange 8) k [] (fun rts _ => F rts (compRem rts)) := by
    apply sumPermStep_nodup (List.finRange 8) (List.nodup_finRange 8) k []
    intro rts rem' hlen hrnod hperm
    simp only [List.length_nil, List.reverse_nil, List.nil_append] at hlen hperm
    have hrts_nod : rts.Nodup := (List.nodup_append.mp (hperm.nodup_iff.mpr (List.nodup_finRange 8))).1
    have hrem_comp : rem'.Perm (compRem rts) := by
      apply nodup_perm_of_mem_iff rem' (compRem rts) hrnod (hcomp_nod rts)
      intro x
      have hx_all : x ∈ List.finRange 8 := List.mem_finRange x
      simp only [compRem, List.mem_filter, hx_all, true_and, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not]
      constructor
      · intro hx_rem hx_rts
        have hnd : (rts ++ rem').Nodup := hperm.nodup_iff.mpr (List.nodup_finRange 8)
        exact (List.nodup_append.mp hnd).2.2 x hx_rts x hx_rem rfl
      · intro hx_not
        have hx_mem : x ∈ rts ++ rem' := hperm.mem_iff.mpr hx_all
        simp only [List.mem_append] at hx_mem
        rcases hx_mem with hx_rts | hx_rem
        · exact absurd hx_rts hx_not
        · exact hx_rem
    exact hF_rem rts rem' (compRem rts) (by simpa using hlen) hrts_nod hrnod (hcomp_nod rts) hrem_comp
  rw [hstep1]
  rw [sumPermStep_eq_sumList_subsetsWithRem (List.finRange 8) k []
        (fun rts _ => F rts (compRem rts)) (List.nodup_finRange 8) (fun _ _ _ _ => rfl)]
  apply sumList_congr
  intro sr hsr
  rcases sr with ⟨sub, rem'⟩
  have hspec := subsetsWithRem_spec k (List.finRange 8) (List.nodup_finRange 8) (sub, rem') hsr
  have hsub_nod : sub.Nodup :=
    (List.nodup_append.mp (hspec.2.2.nodup_iff.mpr (List.nodup_finRange 8))).1
  dsimp only
  rw [sumPermStep_sub_eq_sumList_perms sub k hspec.1 hsub_nod ps hps_nod hps_len hps_mem hps_comp]
  apply sumList_congr
  intro p hp
  have hp_ok := hps_mem p hp
  have hrts_len : (permuteList z8 sub p).length = k := by simp [permuteList, hp_ok.1]
  have hrts_nod : (permuteList z8 sub p).Nodup :=
    permuteList_nodup_of_nodup z8 sub hsub_nod p hp_ok.2.1
      (fun i hi => by rw [hspec.1]; exact hp_ok.2.2 i hi)
  have hrts_perm_sub : (permuteList z8 sub p).Perm sub := by
    apply perm_of_nodup_subset_len (permuteList z8 sub p) sub hrts_nod hsub_nod (by rw [hrts_len, hspec.1])
    intro x hx
    rw [permuteList, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact nthDef_mem_of_lt z8 sub i (by rw [hspec.1]; exact hp_ok.2.2 i hi)
  have hcomp_perm : compRem (permuteList z8 sub p) |>.Perm rem' := by
    apply nodup_perm_of_mem_iff _ rem' (hcomp_nod _) hspec.2.1
    intro x
    have hx_all : x ∈ List.finRange 8 := List.mem_finRange x
    simp only [compRem, List.mem_filter, hx_all, true_and, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, hrts_perm_sub.mem_iff]
    constructor
    · intro hx_not
      have hx_mem : x ∈ sub ++ rem' := hspec.2.2.mem_iff.mpr hx_all
      simp only [List.mem_append] at hx_mem
      rcases hx_mem with hx_sub | hx_rem
      · exact absurd hx_sub hx_not
      · exact hx_rem
    · intro hx_rem hx_sub
      have hnd : (sub ++ rem').Nodup := hspec.2.2.nodup_iff.mpr (List.nodup_finRange 8)
      exact (List.nodup_append.mp hnd).2.2 x hx_sub x hx_rem rfl
  exact hF_rem (permuteList z8 sub p) (compRem (permuteList z8 sub p)) rem'
    hrts_len hrts_nod (hcomp_nod _) hspec.2.1 hcomp_perm

def degInTC (k tc p : Nat) : Nat :=
  (List.range k).foldl (fun acc q => if p != q && adjBit tc p q then acc + 1 else acc) 0

def prefInTC (tc p : Nat) : Nat :=
  (List.range p).foldl (fun acc q => if adjBit tc q p then acc + 2 ^ q else acc) 0

def reqsForTC (k tc : Nat) : List (Nat × Nat) :=
  (List.range k).map (fun p => (degInTC k tc p, prefInTC tc p))

theorem foldl_count_eq_filter_len {α : Type} (P : α → Bool) :
    ∀ (xs : List α) (a : Nat),
      xs.foldl (fun acc v => if P v then acc + 1 else acc) a = a + (xs.filter P).length
  | [], _ => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, List.filter_cons]
    cases P x with
    | true => simp [foldl_count_eq_filter_len P xs (a + 1)]; omega
    | false => simp [foldl_count_eq_filter_len P xs a]

theorem degInList_perm (g : Nat → Nat → Bool) (u : Nat) {xs ys : List Nat}
    (hp : xs.Perm ys) :
    xs.foldl (fun acc v => if g u v then acc + 1 else acc) 0 =
      ys.foldl (fun acc v => if g u v then acc + 1 else acc) 0 := by
  rw [foldl_count_eq_filter_len, foldl_count_eq_filter_len]
  simp [(hp.filter (g u)).length_eq]

private theorem testBit_add_pow_lt (a q i : Nat) (_ha : a < 2 ^ q) (hiq : i < q) :
    ((a + 2 ^ q) >>> i &&& 1 == 1) = ((a >>> i &&& 1 == 1)) := by
  have hpow : 2 ^ q = 2 ^ (q - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hiq)]
  have hsh : (a + 2 ^ q) >>> i = a >>> i + 2 ^ (q - i) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
  have heven : 2 ^ (q - i) % 2 = 0 := by
    have hge : 1 ≤ q - i := by omega
    rw [show q - i = (q - i - 1) + 1 by omega, Nat.pow_succ]
    omega
  rw [hsh]
  simp only [Nat.and_one_is_mod, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]

private theorem testBit_add_pow_eq (a q : Nat) (ha : a < 2 ^ q) :
    ((a + 2 ^ q) >>> q &&& 1 == 1) = true := by
  have hsh : (a + 2 ^ q) >>> q = a >>> q + 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2))]
  have ha0 : a >>> q = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt ha
  rw [hsh, ha0]
  decide

private theorem foldl_pref_spec (tc p : Nat) :
    ∀ m : Nat,
      (List.range m).foldl (fun acc q => if adjBit tc q p then acc + 2 ^ q else acc) 0 < 2 ^ m ∧
      ∀ i < m,
        (((List.range m).foldl (fun acc q => if adjBit tc q p then acc + 2 ^ q else acc) 0 >>> i &&& 1) == 1) =
          adjBit tc i p
  | 0 => ⟨by simp, fun _ hi => by omega⟩
  | m + 1 => by
    have ih := foldl_pref_spec tc p m
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ha : (List.range m).foldl (fun acc q => if adjBit tc q p then acc + 2 ^ q else acc) 0 < 2 ^ m := ih.1
    cases hbit : adjBit tc m p with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · intro i hi
        by_cases him : i < m
        · exact ih.2 i him
        · have hieq : i = m := by omega
          subst hieq
          have ha0 : ((List.range i).foldl (fun acc q => if adjBit tc q p then acc + 2 ^ q else acc) 0) >>> i = 0 := by
            rw [Nat.shiftRight_eq_div_pow]
            exact Nat.div_eq_of_lt ha
          rw [ha0, hbit]
          rfl
    | true =>
      simp only [ite_true]
      constructor
      · rw [Nat.pow_succ, Nat.mul_two]
        omega
      · intro i hi
        by_cases him : i < m
        · rw [testBit_add_pow_lt _ m i ha him]
          exact ih.2 i him
        · have hieq : i = m := by omega
          subst hieq
          rw [hbit]
          exact testBit_add_pow_eq _ i ha

theorem prefInTC_bit (tc p i : Nat) (hip : i < p) :
    ((prefInTC tc p >>> i &&& 1) == 1) = adjBit tc i p :=
  (foldl_pref_spec tc p p).2 i hip

theorem degInTC_eq_sum_range (k tc p : Nat) (hp : p < k) (g : Nat → Nat → Bool)
    (chosen : List Nat) (hcl : chosen.length = k)
    (hadj : ∀ i < k, ∀ j < k, g (nthDef 0 chosen i) (nthDef 0 chosen j) = adjBit tc i j)
    (hirr : ∀ x, g x x = false) :
    degInTC k tc p =
      chosen.foldl (fun acc v => if g (nthDef 0 chosen p) v then acc + 1 else acc) 0 := by
  unfold degInTC
  have h1 : ∀ (m : Nat), m ≤ k →
      (List.range m).foldl (fun acc q => if p != q && adjBit tc p q then acc + 1 else acc) 0 =
        ((List.range m).map (nthDef 0 chosen)).foldl
          (fun acc v => if g (nthDef 0 chosen p) v then acc + 1 else acc) 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ihm =>
      rw [List.range_succ, List.foldl_append, List.map_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
      rw [ihm (by omega)]
      by_cases hpm : p = m'
      · subst hpm
        simp [hirr]
      · have hne : (p != m') = true := bne_iff_ne.mpr hpm
        rw [hne, Bool.true_and, hadj p hp m' (by omega)]
  have h2 := h1 k (Nat.le_refl k)
  have hmap_ch : (List.range k).map (nthDef 0 chosen) = chosen := by
    clear h1 h2 hadj hp
    rw [← hcl]
    have hgen : ∀ (xs : List Nat) (off : Nat),
        (List.range xs.length).map (fun i => nthDef 0 xs i) = xs := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs' ihx =>
        intro _
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        exact ihx 0
    exact hgen chosen 0
  rw [h2, hmap_ch]

theorem inducedCodeLen_eq_of_edges {n : Nat} (z0 : Fin n) (adj1 adj2 : Fin n → Fin n → Bool)
    (v1 v2 : List (Fin n)) (k : Nat)
    (h : ∀ i j, i < j → j < k → adj1 (nthDef z0 v1 i) (nthDef z0 v1 j) = adj2 (nthDef z0 v2 i) (nthDef z0 v2 j)) :
    inducedCodeLen z0 adj1 v1 k = inducedCodeLen z0 adj2 v2 k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [inducedCodeLen]
    have hacc := ih (fun i j hij hjk => h i j hij (by omega))
    have hadd : ∀ m, m ≤ k' →
        addPairsLt z0 adj1 v1 k' m (inducedCodeLen z0 adj1 v1 k') =
          addPairsLt z0 adj2 v2 k' m (inducedCodeLen z0 adj2 v2 k') := by
      intro m hm
      induction m with
      | zero => exact hacc
      | succ m' ihm =>
        simp only [addPairsLt]
        rw [ihm (by omega), h m' k' (by omega) (by omega)]
    exact hadd k' (Nat.le_refl k')

theorem filter_filter_priv {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter p).filter q = xs.filter (fun x => p x && q x)
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [filter_filter_priv p q xs, hq]

theorem filter_subDegsNat_comm (g : Nat → Nat → Bool) (sub rev : List Nat) (v : Nat) :
    ((subDegsNat g sub).filter (fun p => !(rev.contains p.1))).filter (fun p => p.1 != v) =
      (subDegsNat g sub).filter (fun p => !((v :: rev).contains p.1)) := by
  rw [filter_filter_priv]
  congr 1
  funext p
  rw [List.contains_cons]
  cases rev.contains p.1 <;> cases h2 : (p.1 == v)
  · have hne : p.1 ≠ v := fun heq => by simp [heq] at h2
    have hbn : (p.1 != v) = true := bne_iff_ne.mpr hne
    simp [hbn]
  · have hpv : p.1 = v := beq_iff_eq.mp h2
    simp [hpv]
  · simp
  · simp

theorem drop_append_exact {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).drop xs.length = ys
  | [], _ => rfl
  | _ :: xs, ys => drop_append_exact xs ys

theorem drop_map_priv {α β : Type} (f : α → β) :
    ∀ (xs : List α) (n : Nat), (xs.map f).drop n = (xs.drop n).map f
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => drop_map_priv f xs n

theorem nodup_reverse_priv {α : Type} (xs : List α) (h : xs.Nodup) : xs.reverse.Nodup :=
  (List.reverse_perm xs).nodup_iff.mpr h

theorem filter_true_priv {α : Type} : ∀ (xs : List α), xs.filter (fun _ => true) = xs
  | [] => rfl
  | x :: xs => by simp [filter_true_priv xs]

theorem sumList_filter_priv {α : Type} (P : α → Bool) (f : α → Int) :
    ∀ xs : List α, sumList (xs.filter P) f = sumList xs (fun x => if P x then f x else 0)
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, sumList]
    cases P x with
    | false => simp [sumList_filter_priv P f xs]
    | true => simp [sumList, sumList_filter_priv P f xs]

theorem range_drop_succ (k idx : Nat) (h : idx < k) :
    (List.range k).drop idx = idx :: (List.range k).drop (idx + 1) := by
  induction k with
  | zero => omega
  | succ k' ih =>
    rw [List.range_succ]
    by_cases hlt : idx < k'
    · rw [List.drop_append_of_le_length (by simp; omega),
          List.drop_append_of_le_length (by simp; omega), ih hlt]
      rfl
    · have heq : idx = k' := by omega
      subst heq
      have hda := drop_append_exact (List.range idx) [idx]
      simp only [List.length_range] at hda
      rw [hda]
      simp

theorem range_drop_ge (k idx : Nat) (h : k ≤ idx) :
    (List.range k).drop idx = [] :=
  List.drop_of_length_le (by simp [h])

theorem mem_subDegsNat_iff (g : Nat → Nat → Bool) (sub : List Nat) (v d : Nat) :
    (v, d) ∈ subDegsNat g sub ↔
      v ∈ sub ∧ d = sub.foldl (fun acc w => if g v w then acc + 1 else acc) 0 := by
  unfold subDegsNat
  rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, heq⟩
    injection heq with h1 h2
    exact ⟨h1 ▸ hu, h1 ▸ h2.symm⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨v, hv, rfl⟩

theorem nthDef_append_ge {α : Type} (d : α) :
    ∀ (xs ys : List α) (i : Nat), xs.length ≤ i → nthDef d (xs ++ ys) i = nthDef d ys (i - xs.length)
  | [], ys, i, _ => by simp
  | _ :: xs, ys, i + 1, hi => by
    simp only [List.cons_append, List.length_cons, nthDef]
    rw [nthDef_append_ge d xs ys i (by simp at hi; omega)]
    congr 1; omega

theorem matchSeq_sound_aux (code : Nat) (sub : List Nat) :
    ∀ (k tc m idx : Nat) (revRoots chosen : List Nat),
      idx ≤ k →
      k - idx = m →
      revRoots.length = idx →
      revRoots.Nodup →
      (∀ x ∈ revRoots, x ∈ sub) →
      MatchSeq (gMatFn code) ((subDegsNat (gMatFn code) sub).filter (fun p => !(revRoots.contains p.1)))
        ((reqsForTC k tc).drop idx) revRoots chosen →
      chosen.length + idx = k ∧
      (revRoots.reverse ++ chosen).Nodup ∧
      (∀ x ∈ chosen, x ∈ sub) ∧
      (∀ j, idx ≤ j → j < k →
        ∀ i < j, gMatFn code (nthDef 0 (revRoots.reverse ++ chosen) i)
          (nthDef 0 (revRoots.reverse ++ chosen) j) = adjBit tc i j)
  | k, tc, 0, idx, revRoots, chosen, hik, hm, _hlen_rev, hnod_rev, _, hms => by
    have hge : k ≤ idx := by omega
    have hdrop : (reqsForTC k tc).drop idx = [] := by
      unfold reqsForTC
      rw [drop_map_priv, range_drop_ge k idx hge]
      rfl
    rw [hdrop] at hms
    cases chosen with
    | nil =>
      refine ⟨by simp; omega, ?_, fun _ h => by simp at h, fun j hj1 hj2 => by omega⟩
      simpa using nodup_reverse_priv revRoots hnod_rev
    | cons _ _ => simp [MatchSeq] at hms
  | k, tc, m + 1, idx, revRoots, chosen, hik, hm, hlen_rev, hnod_rev, hsub_rev, hms => by
    have hidx : idx < k := by omega
    have hdrop : (reqsForTC k tc).drop idx =
        (degInTC k tc idx, prefInTC tc idx) :: (reqsForTC k tc).drop (idx + 1) := by
      unfold reqsForTC
      rw [drop_map_priv, range_drop_succ k idx hidx, List.map_cons, drop_map_priv]
    rw [hdrop] at hms
    cases chosen with
    | nil => simp [MatchSeq] at hms
    | cons v vs =>
      simp only [MatchSeq] at hms
      rcases hms with ⟨hv_mem, hv_adj, hms_rest⟩
      rw [List.mem_filter] at hv_mem
      have hv_sub : v ∈ sub := ((mem_subDegsNat_iff (gMatFn code) sub v (degInTC k tc idx)).mp hv_mem.1).1
      have hv_not_rev : v ∉ revRoots := by
        intro hmem
        have : revRoots.contains v = true := by simp [List.contains_eq_mem, hmem]
        rw [this] at hv_mem
        simp at hv_mem
      rw [filter_subDegsNat_comm] at hms_rest
      have hsub_rev' : ∀ x ∈ v :: revRoots, x ∈ sub := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv_sub
        · exact hsub_rev x hx'
      have ih := matchSeq_sound_aux code sub k tc m (idx + 1) (v :: revRoots) vs
        (by omega) (by omega) (by simp [hlen_rev]) (List.nodup_cons.mpr ⟨hv_not_rev, hnod_rev⟩)
        hsub_rev' hms_rest
      have happ : (v :: revRoots).reverse ++ vs = revRoots.reverse ++ (v :: vs) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at ih
      refine ⟨by simp at ih ⊢; omega, ih.2.1, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv_sub
        · exact ih.2.2.1 x hx'
      · intro j hj1 hj2 i hij
        by_cases hj_eq : j = idx
        · subst hj_eq
          have hi_rev : i < revRoots.length := by omega
          have hi_rev2 : i < revRoots.reverse.length := by simp [hi_rev]
          rw [nthDef_append_left 0 revRoots.reverse (v :: vs) i hi_rev2]
          have hge_rev : revRoots.reverse.length ≤ j := by simp [hlen_rev]
          rw [nthDef_append_ge 0 revRoots.reverse (v :: vs) j hge_rev]
          rw [show j - revRoots.reverse.length = 0 by simp [hlen_rev]]
          simp only [nthDef]
          rw [hv_adj i hi_rev, prefInTC_bit tc j i hij]
        · exact ih.2.2.2 j (by omega) hj2 i hij

theorem take_succ_eq_append {α : Type} :
    ∀ (xs : List α) (idx : Nat) (d : α), idx < xs.length →
      xs.take (idx + 1) = xs.take idx ++ [nthDef d xs idx]
  | [], idx, _, hi => by simp at hi
  | x :: _, 0, _, _ => rfl
  | x :: xs, idx + 1, d, hi => by
    simp only [List.take_succ_cons, List.cons_append, nthDef]
    congr 1
    exact take_succ_eq_append xs idx d (by simp at hi; omega)

theorem drop_eq_nthDef_cons {α : Type} :
    ∀ (xs : List α) (idx : Nat) (d : α), idx < xs.length →
      xs.drop idx = nthDef d xs idx :: xs.drop (idx + 1)
  | [], idx, _, hi => by simp at hi
  | x :: _, 0, _, _ => rfl
  | _ :: xs, idx + 1, d, hi => by
    simp only [List.drop_succ_cons, nthDef]
    exact drop_eq_nthDef_cons xs idx d (by simp at hi; omega)

theorem nthDef_take_lt {α : Type} (d : α) :
    ∀ (xs : List α) (idx i : Nat), i < idx → idx ≤ xs.length →
      nthDef d (xs.take idx) i = nthDef d xs i
  | _, 0, i, hi, _ => by omega
  | [], _ + 1, _, _, hle => by simp at hle
  | x :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, idx + 1, i + 1, hi, hle => by
    simp only [List.take_succ_cons, nthDef]
    exact nthDef_take_lt d xs idx i (by omega) (by simp at hle; omega)

theorem mem_take_lt_not_nthDef {α : Type} (d : α) :
    ∀ (xs : List α) (idx : Nat), xs.Nodup → idx < xs.length →
      nthDef d xs idx ∉ xs.take idx
  | [], idx, _, hi => by simp at hi
  | x :: xs, 0, _, _ => by simp
  | x :: xs, idx + 1, hnod, hi => by
    simp only [List.take_succ_cons, nthDef, List.mem_cons]
    have hx_not := (List.nodup_cons.mp hnod).1
    have hxs_nod := (List.nodup_cons.mp hnod).2
    rintro (heq | hm)
    · have hmem := nthDef_mem_of_lt d xs idx (by simp at hi; omega)
      exact hx_not (heq ▸ hmem)
    · exact mem_take_lt_not_nthDef d xs idx hxs_nod (by simp at hi; omega) hm

theorem matchSeq_complete_aux (code : Nat) (sub : List Nat) (hsub_nod : sub.Nodup)
    (hsub_len : sub.length = k)
    (tc : Nat) (full : List Nat) (hfull_perm : full.Perm sub)
    (hadj : ∀ i < k, ∀ j < k, gMatFn code (nthDef 0 full i) (nthDef 0 full j) = adjBit tc i j)
    (hirr : ∀ x, gMatFn code x x = false) :
    ∀ (m idx : Nat), k - idx = m → idx ≤ k →
      MatchSeq (gMatFn code)
        ((subDegsNat (gMatFn code) sub).filter (fun p => !((full.take idx).reverse.contains p.1)))
        ((reqsForTC k tc).drop idx) (full.take idx).reverse (full.drop idx)
  | 0, idx, hm, hik => by
    have heq : idx = k := by omega
    subst heq
    have hdrop_req : (reqsForTC idx tc).drop idx = [] := by
      unfold reqsForTC; rw [drop_map_priv, range_drop_ge idx idx (Nat.le_refl _)]; rfl
    have hlen_full : full.length = idx := hfull_perm.length_eq.trans hsub_len
    have hdrop_full : full.drop idx = [] := List.drop_of_length_le (by omega)
    rw [hdrop_req, hdrop_full]
    trivial
  | m + 1, idx, hm, hik => by
    have hidx : idx < k := by omega
    have hlen_full : full.length = k := hfull_perm.length_eq.trans hsub_len
    have hidx_full : idx < full.length := by omega
    have hdrop_req : (reqsForTC k tc).drop idx =
        (degInTC k tc idx, prefInTC tc idx) :: (reqsForTC k tc).drop (idx + 1) := by
      unfold reqsForTC
      rw [drop_map_priv, range_drop_succ k idx hidx, List.map_cons, drop_map_priv]
    have hdrop_full : full.drop idx = nthDef 0 full idx :: full.drop (idx + 1) :=
      drop_eq_nthDef_cons full idx 0 hidx_full
    rw [hdrop_req, hdrop_full]
    simp only [MatchSeq]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨(mem_subDegsNat_iff (gMatFn code) sub (nthDef 0 full idx) (degInTC k tc idx)).mpr ⟨?_, ?_⟩, ?_⟩
      · exact hfull_perm.mem_iff.mp (nthDef_mem_of_lt 0 full idx hidx_full)
      · rw [degInTC_eq_sum_range k tc idx hidx (gMatFn code) full hlen_full hadj hirr]
        exact degInList_perm (gMatFn code) (nthDef 0 full idx) hfull_perm
      · have hfnod : full.Nodup := hfull_perm.nodup_iff.mpr hsub_nod
        have hnot : nthDef 0 full idx ∉ (full.take idx).reverse := by
          rw [List.mem_reverse]
          exact mem_take_lt_not_nthDef 0 full idx hfnod hidx_full
        simp [List.contains_eq_mem, hnot]
    · intro i hi
      have hlen_take : (full.take idx).reverse.length = idx := by
        rw [List.length_reverse, List.length_take]; omega
      rw [hlen_take] at hi
      rw [List.reverse_reverse, nthDef_take_lt 0 full idx i hi (by omega)]
      rw [hadj i (by omega) idx hidx, prefInTC_bit tc idx i hi]
    · rw [filter_subDegsNat_comm]
      have htake_succ : nthDef 0 full idx :: (full.take idx).reverse = (full.take (idx + 1)).reverse := by
        rw [take_succ_eq_append full idx 0 hidx_full, List.reverse_append, List.reverse_singleton]
        rfl
      rw [htake_succ]
      exact matchSeq_complete_aux code sub hsub_nod hsub_len tc full hfull_perm hadj hirr
        m (idx + 1) (by omega) (by omega)

theorem gMatFn_irrefl_lt8 (code x : Nat) (hx : x < 8) : gMatFn code x x = false := by
  unfold gMatFn
  rw [mkGMat_get code x x hx hx]
  exact hostAdj8_irrefl code ⟨x, hx⟩

theorem gMatFn_irrefl (code x : Nat) : gMatFn code x x = false := by
  by_cases hx : x < 8
  · exact gMatFn_irrefl_lt8 code x hx
  · unfold gMatFn GMat.get
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | rfl

theorem nthDef_range_lt : ∀ (k i : Nat), i < k → nthDef 0 (List.range k) i = i
  | 0, _, hi => by omega
  | k' + 1, i, hi => by
    rw [List.range_succ]
    by_cases hik' : i < k'
    · rw [nthDef_append_left 0 (List.range k') [k'] i (by simp [hik'])]
      exact nthDef_range_lt k' i hik'
    · have heq : i = k' := by omega
      subst heq
      have hlen_r : (List.range i).length ≤ i := by simp
      rw [nthDef_append_ge 0 (List.range i) [i] i hlen_r]
      have hl0 : i - (List.range i).length = 0 := by simp
      rw [hl0]
      rfl

theorem matchSeq_sound (code : Nat) (sub : List (Fin 8)) (hsub_nod : sub.Nodup)
    (k tc : Nat) (chosen : List Nat)
    (hsub_len : sub.length = k)
    (htc_id : inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val) ((List.range k).map toFin8) k = tc)
    (_hk8 : k ≤ 8)
    (hms : MatchSeq (gMatFn code) (subDegsNat (gMatFn code) (sub.map Fin.val)) (reqsForTC k tc) [] chosen) :
    chosen.length = k ∧
    chosen.Nodup ∧
    chosen.Perm (sub.map Fin.val) ∧
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) (chosen.map toFin8) k = tc := by
  have hsubN_nod : (sub.map Fin.val).Nodup :=
    nodup_map_on_priv Fin.val sub hsub_nod (fun a _ b _ h => Fin.ext h)
  have hms' : MatchSeq (gMatFn code)
      ((subDegsNat (gMatFn code) (sub.map Fin.val)).filter (fun p => !((([] : List Nat).contains p.1))))
      ((reqsForTC k tc).drop 0) [] chosen := by
    have hft : ((subDegsNat (gMatFn code) (sub.map Fin.val)).filter (fun p => !((([] : List Nat).contains p.1)))) =
        subDegsNat (gMatFn code) (sub.map Fin.val) := by
      simp only [List.contains_nil, Bool.not_false]
      exact filter_true_priv _
    rw [hft, List.drop_zero]
    exact hms
  have hs := matchSeq_sound_aux code (sub.map Fin.val) k tc k 0 [] chosen (Nat.zero_le k) rfl rfl .nil
    (fun _ h => by simp at h) hms'
  simp only [List.reverse_nil, List.nil_append, Nat.add_zero] at hs
  have hlen_ch : chosen.length = k := hs.1
  have hnod_ch : chosen.Nodup := hs.2.1
  have hsub_ch : ∀ x ∈ chosen, x ∈ sub.map Fin.val := hs.2.2.1
  have hperm_ch : chosen.Perm (sub.map Fin.val) := by
    apply perm_of_nodup_subset_len chosen (sub.map Fin.val) hnod_ch hsubN_nod
    · rw [hlen_ch, List.length_map, hsub_len]
    · exact hsub_ch
  refine ⟨hlen_ch, hnod_ch, hperm_ch, ?_⟩
  rw [← htc_id]
  apply inducedCodeLen_eq_of_edges ⟨0, by decide⟩ (hostAdj8 code) (fun u v => adjBit tc u.val v.val)
    (chosen.map toFin8) ((List.range k).map toFin8) k
  intro i j hij hjk
  have hi_lt : i < k := by omega
  have hxi_mem : nthDef 0 chosen i ∈ sub.map Fin.val :=
    hsub_ch _ (nthDef_mem_of_lt 0 chosen i (by rw [hlen_ch]; exact hi_lt))
  have hxj_mem : nthDef 0 chosen j ∈ sub.map Fin.val :=
    hsub_ch _ (nthDef_mem_of_lt 0 chosen j (by rw [hlen_ch]; exact hjk))
  rw [List.mem_map] at hxi_mem hxj_mem
  obtain ⟨ui, _, hui⟩ := hxi_mem
  obtain ⟨uj, _, huj⟩ := hxj_mem
  have hxi8 : nthDef 0 chosen i < 8 := hui ▸ ui.isLt
  have hxj8 : nthDef 0 chosen j < 8 := huj ▸ uj.isLt
  have hn1 : nthDef ⟨0, by decide⟩ (chosen.map toFin8) i = toFin8 (nthDef 0 chosen i) :=
    nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 chosen i (by rw [hlen_ch]; exact hi_lt)
  have hn2 : nthDef ⟨0, by decide⟩ (chosen.map toFin8) j = toFin8 (nthDef 0 chosen j) :=
    nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 chosen j (by rw [hlen_ch]; exact hjk)
  have hr1 : nthDef ⟨0, by decide⟩ ((List.range k).map toFin8) i = toFin8 i := by
    rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 (List.range k) i (by simp [hi_lt]), nthDef_range_lt k i hi_lt]
  have hr2 : nthDef ⟨0, by decide⟩ ((List.range k).map toFin8) j = toFin8 j := by
    rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 (List.range k) j (by simp [hjk]), nthDef_range_lt k j hjk]
  rw [hn1, hn2, hr1, hr2]
  rw [← gMatFn_eq_hostAdj8 code (toFin8 (nthDef 0 chosen i)) (toFin8 (nthDef 0 chosen j))]
  rw [toFin8_val hxi8]; rw [toFin8_val hxj8]; rw [toFin8_val (by omega)]; rw [toFin8_val (by omega)]
  exact hs.2.2.2 j (Nat.zero_le j) hjk i hij

theorem matchSeq_complete (code : Nat) (sub : List (Fin 8)) (hsub_nod : sub.Nodup)
    (k tc : Nat) (full : List (Fin 8))
    (hsub_len : sub.length = k)
    (hfull_perm : full.Perm sub)
    (hic : inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) full k = tc) :
    MatchSeq (gMatFn code) (subDegsNat (gMatFn code) (sub.map Fin.val)) (reqsForTC k tc) [] (full.map Fin.val) := by
  have hsubN_nod : (sub.map Fin.val).Nodup :=
    nodup_map_on_priv Fin.val sub hsub_nod (fun a _ b _ h => Fin.ext h)
  have hfull_len : full.length = k := hfull_perm.length_eq.trans hsub_len
  have hadj : ∀ i < k, ∀ j < k,
      gMatFn code (nthDef 0 (full.map Fin.val) i) (nthDef 0 (full.map Fin.val) j) = adjBit tc i j := by
    intro i hi j hj
    rw [nthDef_map_lt Fin.val 0 ⟨0, by decide⟩ full i (by rw [hfull_len]; exact hi)]
    rw [nthDef_map_lt Fin.val 0 ⟨0, by decide⟩ full j (by rw [hfull_len]; exact hj)]
    rw [gMatFn_eq_hostAdj8 code (nthDef ⟨0, by decide⟩ full i) (nthDef ⟨0, by decide⟩ full j)]
    rw [← hic]
    exact (adjBit_inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) (hostAdj8_irrefl code) (hostAdj8_symm code)
      full k i j hi hj).symm
  have haux := matchSeq_complete_aux code (sub.map Fin.val) hsubN_nod (by simp [hsub_len])
    tc (full.map Fin.val) (hfull_perm.map Fin.val) hadj (gMatFn_irrefl code) k 0 rfl (Nat.zero_le k)
  simp only [List.take_zero, List.reverse_nil, List.drop_zero, List.contains_nil, Bool.not_false] at haux
  rw [filter_true_priv] at haux
  exact haux

/- ========================================================================= -/
/- 4. `allPerms4`, `inducedCode4`, `perm4Code`, and `evalB4Fast` Equivalence -/
/- ========================================================================= -/

def permStepListNat (rem : List Nat) : Nat → List Nat → List (List Nat)
  | 0, acc => [acc.reverse]
  | k + 1, acc => rem.flatMap (fun y => permStepListNat (rem.erase y) k (y :: acc))

theorem permStepListNat_complete :
    ∀ (k : Nat) (rem acc p : List Nat),
      rem.Nodup → p.length = k → p.Nodup → (∀ x ∈ p, x ∈ rem) →
      acc.reverse ++ p ∈ permStepListNat rem k acc
  | 0, rem, acc, [], _, _, _, _ => by simp [permStepListNat]
  | 0, _, _, _ :: _, _, hlen, _, _ => by simp at hlen
  | _ + 1, _, _, [], _, hlen, _, _ => by simp at hlen
  | k + 1, rem, acc, y :: p, hrem, hlen, hpnod, hsub => by
    simp only [permStepListNat, List.mem_flatMap]
    have hy : y ∈ rem := hsub y (by simp)
    have hpnod' := (List.nodup_cons.mp hpnod).2
    have hy_not : y ∉ p := (List.nodup_cons.mp hpnod).1
    have hsub' : ∀ x ∈ p, x ∈ rem.erase y := by
      intro x hx
      have hne : x ≠ y := fun h => hy_not (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hrec := permStepListNat_complete k (rem.erase y) (y :: acc) p (hrem.erase y)
      (by simp at hlen; omega) hpnod' hsub'
    refine ⟨y, hy, ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using hrec

def nodupBoolNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBoolNat xs

theorem nodupBoolNat_sound : ∀ xs : List Nat, nodupBoolNat xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [nodupBoolNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupBoolNat_sound xs h.2⟩

theorem permStepListNat_nodup (rem : List Nat) :
    ∀ (k : Nat) (acc : List Nat), rem.Nodup →
      (permStepListNat rem k acc).Nodup ∧
      ∀ p ∈ permStepListNat rem k acc, ∃ suf, p = acc.reverse ++ suf ∧ suf.length = k ∧ suf.Nodup ∧ (∀ x ∈ suf, x ∈ rem)
  | 0, acc, _ => by
    simp only [permStepListNat, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_self, true_and]
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨[], by simp, rfl, .nil, fun _ h => by simp at h⟩
  | k + 1, acc, hnod => by
    have hih : ∀ y ∈ rem,
        (permStepListNat (rem.erase y) k (y :: acc)).Nodup ∧
        ∀ p ∈ permStepListNat (rem.erase y) k (y :: acc),
          ∃ suf, p = (y :: acc).reverse ++ suf ∧ suf.length = k ∧ suf.Nodup ∧ (∀ x ∈ suf, x ∈ rem.erase y) :=
      fun y _ => permStepListNat_nodup (rem.erase y) k (y :: acc) (hnod.erase y)
    constructor
    · simp only [permStepListNat]
      apply nodup_flatMap_priv (fun y => permStepListNat (rem.erase y) k (y :: acc)) rem hnod
      · intro y hy; exact (hih y hy).1
      · intro y1 hy1 y2 hy2 hne z hz1 hz2
        obtain ⟨suf1, h1, _⟩ := (hih y1 hy1).2 z hz1
        obtain ⟨suf2, h2, _⟩ := (hih y2 hy2).2 z hz2
        rw [h1] at h2
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h2
        have h2' := List.append_cancel_left h2
        injection h2' with hy_eq
        exact hne hy_eq
    · intro p hp
      simp only [permStepListNat, List.mem_flatMap] at hp
      obtain ⟨y, hy, hpy⟩ := hp
      obtain ⟨suf, h1, hlen, hsnod, hsub⟩ := (hih y hy).2 p hpy
      refine ⟨y :: suf, ?_, by simp [hlen], ?_, ?_⟩
      · rw [h1]; simp [List.reverse_cons, List.append_assoc]
      · refine List.nodup_cons.mpr ⟨fun hm => not_mem_erase_of_nodup y rem hnod (hsub y hm), hsnod⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hy
        · exact List.mem_of_mem_erase (hsub x hx')

theorem permStepListNat_length (rem : List Nat) :
    ∀ (k : Nat) (acc : List Nat), rem.Nodup → k ≤ rem.length →
      (permStepListNat rem k acc).length = descFact rem.length k
  | 0, _, _, _ => rfl
  | k + 1, acc, hnod, hle => by
    simp only [permStepListNat, List.length_flatMap]
    have hmap : (rem.map (fun y => (permStepListNat (rem.erase y) k (y :: acc)).length)) =
        rem.map (fun _ => descFact (rem.length - 1) k) := by
      apply List.map_congr_left
      intro y hy
      rw [permStepListNat_length (rem.erase y) k (y :: acc) (hnod.erase y)
        (by rw [List.length_erase_of_mem hy]; omega), List.length_erase_of_mem hy]
    rw [hmap, list_map_const_sum, descFact]

theorem allPerms4_nodup : allPerms4.Nodup := by decide
theorem allPerms4_len : allPerms4.length = 24 := rfl
theorem allPerms4_mem_ok :
    ∀ p ∈ allPerms4, p.length = 4 ∧ p.Nodup ∧ ∀ i ∈ p, i < 4 := by
  have h : allPerms4.all (fun p => (p.length == 4) && nodupBoolNat p && p.all (· < 4)) = true := by decide
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, nodupBoolNat_sound p h1.1.2, h1.2⟩

theorem allPerms4_comp :
    ∀ p : List Nat, p.length = 4 → p.Nodup → (∀ i ∈ p, i < 4) → p ∈ allPerms4 := by
  have hperm : (permStepListNat [0, 1, 2, 3] 4 []).Perm allPerms4 := by
    apply perm_of_nodup_subset_len _ allPerms4 (permStepListNat_nodup [0, 1, 2, 3] 4 [] (by decide)).1
      allPerms4_nodup
    · rw [permStepListNat_length [0, 1, 2, 3] 4 [] (by decide) (by decide)]
      decide
    · intro p hp
      have hchk : ∀ q ∈ permStepListNat [0, 1, 2, 3] 4 [], q ∈ allPerms4 := by
        have hb : (permStepListNat [0, 1, 2, 3] 4 []).all (fun q => allPerms4.contains q) = true := by decide
        intro q hq
        have hbt := List.all_eq_true.mp hb q hq
        simpa [List.contains_eq_mem] using hbt
      exact hchk p hp
  intro p hlen hnod hlt
  have hin : p ∈ permStepListNat [0, 1, 2, 3] 4 [] := by
    have h := permStepListNat_complete 4 [0, 1, 2, 3] [] p (by decide) hlen hnod
      (fun x hx => by have := hlt x hx; simp [List.mem_cons]; omega)
    simpa using h
  exact hperm.mem_iff.mp hin

theorem perm4Comp_eq_permuteList (p q : List Nat) (hq : q.length = 4) :
    perm4Comp p q = permuteList 0 p q := by
  match q with
  | [q0, q1, q2, q3] => rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hq

theorem perm4Comp_ok (p q : List Nat) (hp : p.length = 4 ∧ p.Nodup ∧ ∀ i ∈ p, i < 4)
    (hq : q.length = 4 ∧ q.Nodup ∧ ∀ i ∈ q, i < 4) :
    (perm4Comp p q).length = 4 ∧ (perm4Comp p q).Nodup ∧ ∀ i ∈ perm4Comp p q, i < 4 := by
  rcases hp with ⟨hpl, hpn, hplt⟩
  rcases hq with ⟨hql, hqn, hqlt⟩
  rw [perm4Comp_eq_permuteList p q hql]
  refine ⟨by simp [permuteList, hql], ?_, ?_⟩
  · exact permuteList_nodup_of_nodup 0 p hpn q hqn (fun i hi => by rw [hpl]; exact hqlt i hi)
  · intro x hx
    rw [permuteList, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hplt _ (nthDef_mem_of_lt 0 p i (by rw [hpl]; exact hqlt i hi))

theorem allPerms4_comp_perm (q : List Nat) (hq : q ∈ allPerms4) :
    (allPerms4.map (perm4Comp q)).Perm allPerms4 := by
  have hq_ok := allPerms4_mem_ok q hq
  apply perm_of_nodup_subset_len _ allPerms4
  · apply nodup_map_on_priv (perm4Comp q) allPerms4 allPerms4_nodup
    intro p1 hp1 p2 hp2 heq
    have h1 := allPerms4_mem_ok p1 hp1
    have h2 := allPerms4_mem_ok p2 hp2
    rw [perm4Comp_eq_permuteList q p1 h1.1, perm4Comp_eq_permuteList q p2 h2.1] at heq
    exact permuteList_nodup_inj 0 q hq_ok.2.1 p1 p2 (by rw [h1.1, h2.1])
      (fun i hi => by rw [hq_ok.1]; exact h1.2.2 i hi)
      (fun i hi => by rw [hq_ok.1]; exact h2.2.2 i hi) heq
  · exact allPerms4_nodup
  · simp
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hok := perm4Comp_ok q p hq_ok (allPerms4_mem_ok p hp)
    exact allPerms4_comp (perm4Comp q p) hok.1 hok.2.1 hok.2.2

theorem inducedCode4_eq_inducedCodeLen (tc : Nat) (p : List Nat)
    (hp : p.length = 4) (hlt : ∀ i ∈ p, i < 4) :
    inducedCode4 tc p = inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val) (p.map toFin8) 4 := by
  match p with
  | [p0, p1, p2, p3] =>
    change inducedCode4 tc [p0, p1, p2, p3] =
      addPairsLt _ _ _ 3 3 (addPairsLt _ _ _ 2 2 (addPairsLt _ _ _ 1 1 0))
    simp only [addPairsLt_step, addPairsLt_zero, List.map_cons, List.map_nil, nthDef, inducedCode4]
    have h0 : p0 < 8 := by have := hlt p0 (by simp); omega
    have h1 : p1 < 8 := by have := hlt p1 (by simp); omega
    have h2 : p2 < 8 := by have := hlt p2 (by simp); omega
    have h3 : p3 < 8 := by have := hlt p3 (by simp); omega
    have p01 : pairBit 0 1 = 0 := rfl
    have p02 : pairBit 0 2 = 1 := rfl
    have p12 : pairBit 1 2 = 2 := rfl
    have p03 : pairBit 0 3 = 3 := rfl
    have p13 : pairBit 1 3 = 4 := rfl
    have p23 : pairBit 2 3 = 5 := rfl
    rw [p01, p02, p12, p03, p13, p23]
    simp only [toFin8_val h0, toFin8_val h1, toFin8_val h2, toFin8_val h3, Nat.reducePow, Nat.zero_add]
    rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hp

theorem inducedCodeLen_permute4 (code : Nat) (sub : List (Fin 8)) (p : List Nat)
    (_hsub : sub.length = 4) (hp : p.length = 4) (hlt : ∀ i ∈ p, i < 4) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) (permuteList ⟨0, by decide⟩ sub p) 4 =
      inducedCode4 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) sub 4) p := by
  rw [inducedCode4_eq_inducedCodeLen _ p hp hlt]
  apply inducedCodeLen_eq_of_edges ⟨0, by decide⟩ (hostAdj8 code)
    (fun u v => adjBit (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) sub 4) u.val v.val)
    (permuteList ⟨0, by decide⟩ sub p) (p.map toFin8) 4
  intro i j hij hj4
  have hi4 : i < 4 := by omega
  have hpi : nthDef 0 p i < 4 := hlt _ (nthDef_mem_of_lt 0 p i (by rw [hp]; exact hi4))
  have hpj : nthDef 0 p j < 4 := hlt _ (nthDef_mem_of_lt 0 p j (by rw [hp]; exact hj4))
  rw [nthDef_permuteList ⟨0, by decide⟩ sub p i (by rw [hp]; exact hi4)]
  rw [nthDef_permuteList ⟨0, by decide⟩ sub p j (by rw [hp]; exact hj4)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p i (by rw [hp]; exact hi4)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p j (by rw [hp]; exact hj4)]
  rw [toFin8_val (by omega), toFin8_val (by omega)]
  exact (adjBit_inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code)
    (hostAdj8_irrefl code) (hostAdj8_symm code) sub 4 (nthDef 0 p i) (nthDef 0 p j) hpi hpj).symm

theorem inducedCode4_comp (c : Nat) (p q : List Nat)
    (hp : p.length = 4) (hq : q.length = 4) (hltp : ∀ i ∈ p, i < 4) (hltq : ∀ i ∈ q, i < 4) :
    inducedCode4 (inducedCode4 c p) q = inducedCode4 c (perm4Comp p q) := by
  have hpc : perm4Comp p q = permuteList 0 p q := perm4Comp_eq_permuteList p q hq
  have hcomp_len : (perm4Comp p q).length = 4 := by rw [hpc, permuteList_length, hq]
  have hcomp_lt : ∀ i ∈ perm4Comp p q, i < 4 := by
    intro i hi
    rw [hpc, permuteList, List.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact hltp _ (nthDef_mem_of_lt 0 p j (by rw [hp]; exact hltq j hj))
  rw [inducedCode4_eq_inducedCodeLen _ q hq hltq]
  rw [inducedCode4_eq_inducedCodeLen c (perm4Comp p q) hcomp_len hcomp_lt]
  apply inducedCodeLen_eq_of_edges ⟨0, by decide⟩
    (fun u v => adjBit (inducedCode4 c p) u.val v.val)
    (fun u v => adjBit c u.val v.val)
    (q.map toFin8) ((perm4Comp p q).map toFin8) 4
  intro i j hij hj4
  have hi4 : i < 4 := by omega
  have hqi : nthDef 0 q i < 4 := hltq _ (nthDef_mem_of_lt 0 q i (by rw [hq]; exact hi4))
  have hqj : nthDef 0 q j < 4 := hltq _ (nthDef_mem_of_lt 0 q j (by rw [hq]; exact hj4))
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 q i (by rw [hq]; exact hi4)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 q j (by rw [hq]; exact hj4)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 (perm4Comp p q) i (by rw [hcomp_len]; exact hi4)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 (perm4Comp p q) j (by rw [hcomp_len]; exact hj4)]
  have hci : nthDef 0 (perm4Comp p q) i = nthDef 0 p (nthDef 0 q i) := by
    rw [hpc]; exact nthDef_permuteList 0 p q i (by rw [hq]; exact hi4)
  have hcj : nthDef 0 (perm4Comp p q) j = nthDef 0 p (nthDef 0 q j) := by
    rw [hpc]; exact nthDef_permuteList 0 p q j (by rw [hq]; exact hj4)
  have hpqi : nthDef 0 p (nthDef 0 q i) < 4 := hltp _ (nthDef_mem_of_lt 0 p _ (by rw [hp]; exact hqi))
  have hpqj : nthDef 0 p (nthDef 0 q j) < 4 := hltp _ (nthDef_mem_of_lt 0 p _ (by rw [hp]; exact hqj))
  rw [hci, hcj, toFin8_val (by omega), toFin8_val (by omega), toFin8_val (by omega), toFin8_val (by omega)]
  rw [inducedCode4_eq_inducedCodeLen c p hp hltp]
  have hstep := adjBit_inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit c u.val v.val)
    (fun u => adjBit_irrefl c u.val) (fun u v => adjBit_symm c u.val v.val)
    (p.map toFin8) 4 (nthDef 0 q i) (nthDef 0 q j) hqi hqj
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p (nthDef 0 q i) (by rw [hp]; exact hqi)] at hstep
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p (nthDef 0 q j) (by rw [hp]; exact hqj)] at hstep
  rw [toFin8_val (by omega), toFin8_val (by omega)] at hstep
  exact hstep

theorem extMask4Rev_lt_16 (g : Nat → Nat → Bool) (rev : List Nat) (u : Nat) :
    extMask4Rev g rev u < 16 := by
  unfold extMask4Rev
  split
  · split <;> split <;> split <;> split <;> omega
  · omega

theorem extMask4Rev_bit (g : Nat → Nat → Bool) (a0 a1 a2 a3 u i : Nat) (hi : i < 4) :
    (((extMask4Rev g [a3, a2, a1, a0] u >>> i) &&& 1) == 1) = g (nthDef 0 [a0, a1, a2, a3] i) u := by
  simp only [extMask4Rev]
  rcases i with _ | _ | _ | _ | i'
  · simp only [nthDef]; cases g a0 u <;> cases g a1 u <;> cases g a2 u <;> cases g a3 u <;> rfl
  · simp only [nthDef]; cases g a0 u <;> cases g a1 u <;> cases g a2 u <;> cases g a3 u <;> rfl
  · simp only [nthDef]; cases g a0 u <;> cases g a1 u <;> cases g a2 u <;> cases g a3 u <;> rfl
  · simp only [nthDef]; cases g a0 u <;> cases g a1 u <;> cases g a2 u <;> cases g a3 u <;> rfl
  · omega

theorem extMask4Rev_permute4 (g : Nat → Nat → Bool) (roots : List (Fin 8)) (hr : roots.length = 4)
    (r : List Nat) (hrl : r.length = 4) (hrlt : ∀ i ∈ r, i < 4) (u : Nat) :
    extMask4Rev g ((permuteList ⟨0, by decide⟩ roots r).reverse.map Fin.val) u =
      perm4Mask r (extMask4Rev g (roots.reverse.map Fin.val) u) := by
  match roots, r with
  | [r0, r1, r2, r3], [i0, i1, i2, i3] =>
    simp only [permuteList, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    have hi0 : i0 < 4 := hrlt i0 (by simp)
    have hi1 : i1 < 4 := hrlt i1 (by simp)
    have hi2 : i2 < 4 := hrlt i2 (by simp)
    have hi3 : i3 < 4 := hrlt i3 (by simp)
    have h0 : (nthDef ⟨0, by decide⟩ [r0, r1, r2, r3] i0).val = nthDef 0 [r0.val, r1.val, r2.val, r3.val] i0 := by
      rcases i0 with _ | _ | _ | _ | _ <;> first | omega | rfl
    have h1 : (nthDef ⟨0, by decide⟩ [r0, r1, r2, r3] i1).val = nthDef 0 [r0.val, r1.val, r2.val, r3.val] i1 := by
      rcases i1 with _ | _ | _ | _ | _ <;> first | omega | rfl
    have h2 : (nthDef ⟨0, by decide⟩ [r0, r1, r2, r3] i2).val = nthDef 0 [r0.val, r1.val, r2.val, r3.val] i2 := by
      rcases i2 with _ | _ | _ | _ | _ <;> first | omega | rfl
    have h3 : (nthDef ⟨0, by decide⟩ [r0, r1, r2, r3] i3).val = nthDef 0 [r0.val, r1.val, r2.val, r3.val] i3 := by
      rcases i3 with _ | _ | _ | _ | _ <;> first | omega | rfl
    rw [h0, h1, h2, h3]
    unfold perm4Mask
    simp only [nthDef, extMask4Rev_bit g r0.val r1.val r2.val r3.val u i0 hi0,
      extMask4Rev_bit g r0.val r1.val r2.val r3.val u i1 hi1,
      extMask4Rev_bit g r0.val r1.val r2.val r3.val u i2 hi2,
      extMask4Rev_bit g r0.val r1.val r2.val r3.val u i3 hi3]
    rfl
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ => simp at hr
  | _, [] | _, [_] | _, [_, _] | _, [_, _, _] | _, _ :: _ :: _ :: _ :: _ :: _ => simp at hrl

private theorem pack441_check :
    allNatLt 16 (fun m0 => allNatLt 16 (fun m1 =>
      let c0 := m0 + 16 * m1
      let c1 := c0 + 256
      (c0 &&& 15 == m0) && ((c0 >>> 4) &&& 15 == m1) && (c0 &&& 256 == 0) &&
      (c1 &&& 15 == m0) && ((c1 >>> 4) &&& 15 == m1) && (c1 &&& 256 == 256))) = true := by
  decide

theorem perm4Code_pack (r : List Nat) (m0 m1 m0' m1' : Nat) (e : Bool)
    (hm0 : m0 < 16) (hm1 : m1 < 16)
    (h0 : perm4Mask r m0 = m0') (h1 : perm4Mask r m1 = m1') :
    perm4Code r (m0 + 16 * m1 + (if e then 256 else 0)) =
      m0' + 16 * m1' + (if e then 256 else 0) := by
  have hc := allNatLt_sound 16 _ (allNatLt_sound 16 _ pack441_check m0 hm0) m1 hm1
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  unfold perm4Code
  cases e with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    simp_all
  | true =>
    simp only [↓reduceIte]
    simp_all

theorem sumSubs2_4_congr (s : List Nat) (f g : Nat → Nat → Nat → Nat → Int)
    (h : ∀ x0 x1 y0 y1, f x0 x1 y0 y1 = g x0 x1 y0 y1) :
    sumSubs2_4 s f = sumSubs2_4 s g := by
  unfold sumSubs2_4
  match s with
  | [a, b, c, d] => simp only [h]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem sumSubs2_4_sumList {α : Type} (s : List Nat) (xs : List α)
    (f : α → Nat → Nat → Nat → Nat → Int) :
    sumList xs (fun a => sumSubs2_4 s (f a)) =
      sumSubs2_4 s (fun x0 x1 y0 y1 => sumList xs (fun a => f a x0 x1 y0 y1)) := by
  unfold sumSubs2_4
  match s with
  | [a, b, c, d] =>
    dsimp only
    induction xs with
    | nil => simp [sumList]
    | cons x xs ih =>
      simp only [sumList]
      rw [ih]
      omega
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [sumList, ih]; omega

theorem b4_single_eq (code : Nat) (sub rem4 : List (Fin 8))
    (hsub_len : sub.length = 4) (_hrem_len : rem4.length = 4)
    (hsub_nod : sub.Nodup)
    (tc : Nat) (qMat : QMat) (ft : NatTree) (vm : V192 (V192 Int)) (auts : List (List Nat))
    (htc_id : inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val) ((List.range 4).map toFin8) 4 = tc)
    (hauts_perm : auts.Perm (allPerms4.filter (fun p => inducedCode4 tc p == tc)))
    (hvm_eq : ∀ c1 c2 : Nat, c1 < 512 → c2 < 512 →
      V192.getNat (V192.getNat vm (ft.getD 0 c1)) (ft.getD 0 c2) =
        sumList auts (fun p => qGetSym qMat (ft.getD 0 (perm4Code p c1)) (ft.getD 0 (perm4Code p c2)))) :
    80000 * sumList allPerms4 (fun p =>
      if (inducedCode4 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) sub 4) p == tc) = true then
        sumSubs2_4 (rem4.map Fin.val) (fun x0 x1 y0 y1 =>
          let revRoots := (permuteList ⟨0, by decide⟩ sub p).reverse.map Fin.val
          let cy := extMask4Rev (gMatFn code) revRoots x0 + 16 * extMask4Rev (gMatFn code) revRoots x1 +
            (if gMatFn code x0 x1 then 256 else 0)
          let cz := extMask4Rev (gMatFn code) revRoots y0 + 16 * extMask4Rev (gMatFn code) revRoots y1 +
            (if gMatFn code y0 y1 then 256 else 0)
          qGetSym qMat (ft.getD 0 cy) (ft.getD 0 cz))
      else 0) =
    match matchFirstRootRev (gMatFn code) (reqsForTC 4 tc) (subDegsNat (gMatFn code) (sub.map Fin.val)) [] 0 with
    | none => 0
    | some revRoots =>
      160000 * sumUnordPairs2_4 (rem4.map Fin.val) (fun x0 x1 y0 y1 =>
        let cy := extMask4Rev (gMatFn code) revRoots x0 + 16 * extMask4Rev (gMatFn code) revRoots x1 +
          (if gMatFn code x0 x1 then 256 else 0)
        let cz := extMask4Rev (gMatFn code) revRoots y0 + 16 * extMask4Rev (gMatFn code) revRoots y1 +
          (if gMatFn code y0 y1 then 256 else 0)
        V192.getNat (V192.getNat vm (ft.getD 0 cy)) (ft.getD 0 cz)) := by
  let g := gMatFn code
  let z8 : Fin 8 := ⟨0, by decide⟩
  let csub := inducedCodeLen z8 (hostAdj8 code) sub 4
  cases hm : matchFirstRootRev g (reqsForTC 4 tc) (subDegsNat g (sub.map Fin.val)) [] 0 with
  | none =>
    have hnone : ∀ p ∈ allPerms4, (inducedCode4 csub p == tc) = false := by
      intro p hp
      cases hbeq : inducedCode4 csub p == tc
      · rfl
      · exfalso
        have hp_ok := allPerms4_mem_ok p hp
        have hic : inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p) 4 = tc := by
          rw [inducedCodeLen_permute4 code sub p hsub_len hp_ok.1 hp_ok.2.2]
          exact beq_iff_eq.mp hbeq
        have hperm_sub : (permuteList z8 sub p).Perm sub := by
          apply perm_of_nodup_subset_len
          · exact permuteList_nodup_of_nodup z8 sub hsub_nod p hp_ok.2.1 (fun i hi => by rw [hsub_len]; exact hp_ok.2.2 i hi)
          · exact hsub_nod
          · rw [permuteList_length, hp_ok.1, hsub_len]
          · intro x hx; rw [permuteList, List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
            exact nthDef_mem_of_lt z8 sub i (by rw [hsub_len]; exact hp_ok.2.2 i hi)
        have hms := matchSeq_complete code sub hsub_nod 4 tc (permuteList z8 sub p) hsub_len hperm_sub hic
        obtain ⟨ans, hans⟩ := matchFirstRootRev_complete g (reqsForTC 4 tc) (subDegsNat g (sub.map Fin.val)) []
          ((permuteList z8 sub p).map Fin.val) hms
        change matchFirstRootRev g (reqsForTC 4 tc) (subDegsNat g (sub.map Fin.val)) [] 0 = some ans at hans
        rw [hm] at hans
        contradiction
    have hcongr_zero : sumList allPerms4 (fun p =>
        if (inducedCode4 csub p == tc) = true then
          sumSubs2_4 (rem4.map Fin.val) (fun x0 x1 y0 y1 =>
            let revRoots := (permuteList z8 sub p).reverse.map Fin.val
            let cy := extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0)
            let cz := extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0)
            qGetSym qMat (ft.getD 0 cy) (ft.getD 0 cz))
        else 0) = sumList allPerms4 (fun _ => 0) := by
      apply sumList_congr; intro p hp; simp [hnone p hp]
    dsimp only [csub, g, z8] at hcongr_zero
    rw [hcongr_zero, sumList_const, Int.mul_zero, Int.mul_zero]
  | some revRoots =>
    obtain ⟨chosen, hrev_eq, hms⟩ := matchFirstRootRev_sound g (reqsForTC 4 tc) (subDegsNat g (sub.map Fin.val)) [] revRoots hm
    have hsnd := matchSeq_sound code sub hsub_nod 4 tc chosen hsub_len htc_id (by decide) hms
    have hsubN_nod : (sub.map Fin.val).Nodup :=
      nodup_map_on_priv Fin.val sub hsub_nod (fun a _ b _ h => Fin.ext h)
    let roots := chosen.map toFin8
    have hroots_len : roots.length = 4 := by simp [roots, hsnd.1]
    have hroots_rev : revRoots = roots.reverse.map Fin.val := by
      rw [hrev_eq]
      simp only [List.append_nil, roots, List.map_reverse]
      congr 1
      clear hrev_eq hms hm
      have hmem_sub : ∀ x ∈ chosen, x < 8 := fun x hx => by
        have hm := hsnd.2.2.1.mem_iff.mp hx
        rw [List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm; exact u.isLt
      have hmap_id : ∀ xs : List Nat, (∀ x ∈ xs, x < 8) → xs = (xs.map toFin8).map Fin.val := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, toFin8_val (hxs x (by simp))]
          congr 1
          exact ih (fun z hz => hxs z (by simp [hz]))
      exact hmap_id chosen hmem_sub
    have hfp := findPosList_spec z8 sub roots hsub_nod
      (nodup_map_on_priv toFin8 chosen hsnd.2.1 (fun a ha b hb heq => by
        have ha8 : a < 8 := by
          have hm := hsnd.2.2.1.mem_iff.mp ha
          rw [List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm; exact u.isLt
        have hb8 : b < 8 := by
          have hm := hsnd.2.2.1.mem_iff.mp hb
          rw [List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm; exact u.isLt
        rw [← toFin8_val ha8, ← toFin8_val hb8, heq]))
      (fun u hu => by
        rw [List.mem_map] at hu; obtain ⟨x, hx, rfl⟩ := hu
        have hm := hsnd.2.2.1.mem_iff.mp hx
        rw [List.mem_map] at hm; obtain ⟨v, hv, hvx⟩ := hm
        rw [← hvx, toFin8_finVal]; exact hv)
    let q0 := findPosList sub roots
    have hq0_in : q0 ∈ allPerms4 :=
      allPerms4_comp q0 (by rw [hfp.1, hroots_len]) hfp.2.1 (fun i hi => by rw [← hsub_len]; exact hfp.2.2.1 i hi)
    have hq0_ok := allPerms4_mem_ok q0 hq0_in
    have hq0_perm_roots : permuteList z8 sub q0 = roots := hfp.2.2.2
    have hq0_tc : inducedCode4 csub q0 = tc := by
      rw [← inducedCodeLen_permute4 code sub q0 hsub_len hq0_ok.1 hq0_ok.2.2, hq0_perm_roots]
      exact hsnd.2.2.2
    have hperm_all := allPerms4_comp_perm q0 hq0_in
    rw [← sumList_eq_of_perm hperm_all, sumList_map]
    have hcongr : sumList allPerms4 (fun r =>
        if (inducedCode4 csub (perm4Comp q0 r) == tc) = true then
          sumSubs2_4 (rem4.map Fin.val) (fun x0 x1 y0 y1 =>
            let revR := (permuteList z8 sub (perm4Comp q0 r)).reverse.map Fin.val
            let cy := extMask4Rev g revR x0 + 16 * extMask4Rev g revR x1 + (if g x0 x1 then 256 else 0)
            let cz := extMask4Rev g revR y0 + 16 * extMask4Rev g revR y1 + (if g y0 y1 then 256 else 0)
            qGetSym qMat (ft.getD 0 cy) (ft.getD 0 cz))
        else 0) =
      sumList (allPerms4.filter (fun r => inducedCode4 tc r == tc)) (fun r =>
        sumSubs2_4 (rem4.map Fin.val) (fun x0 x1 y0 y1 =>
          let cy0 := extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0)
          let cz0 := extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0)
          qGetSym qMat (ft.getD 0 (perm4Code r cy0)) (ft.getD 0 (perm4Code r cz0)))) := by
      rw [sumList_filter_priv]
      apply sumList_congr
      intro r hr
      have hr_ok := allPerms4_mem_ok r hr
      rw [← inducedCode4_comp csub q0 r hq0_ok.1 hr_ok.1 hq0_ok.2.2 hr_ok.2.2, hq0_tc]
      split
      · apply sumSubs2_4_congr
        intro x0 x1 y0 y1
        have hperm_comp : permuteList z8 sub (perm4Comp q0 r) = permuteList z8 roots r := by
          rw [← hq0_perm_roots]
          match r with
          | [r0, r1, r2, r3] =>
            change [nthDef z8 sub (nthDef 0 q0 r0), nthDef z8 sub (nthDef 0 q0 r1),
                    nthDef z8 sub (nthDef 0 q0 r2), nthDef z8 sub (nthDef 0 q0 r3)] =
                   [nthDef z8 (permuteList z8 sub q0) r0, nthDef z8 (permuteList z8 sub q0) r1,
                    nthDef z8 (permuteList z8 sub q0) r2, nthDef z8 (permuteList z8 sub q0) r3]
            have e0 := (nthDef_permuteList z8 sub q0 r0 (by rw [hq0_ok.1]; exact hr_ok.2.2 r0 (by simp))).symm
            have e1 := (nthDef_permuteList z8 sub q0 r1 (by rw [hq0_ok.1]; exact hr_ok.2.2 r1 (by simp))).symm
            have e2 := (nthDef_permuteList z8 sub q0 r2 (by rw [hq0_ok.1]; exact hr_ok.2.2 r2 (by simp))).symm
            have e3 := (nthDef_permuteList z8 sub q0 r3 (by rw [hq0_ok.1]; exact hr_ok.2.2 r3 (by simp))).symm
            rw [e0, e1, e2, e3]
          | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
            exfalso; simp at hr_ok
        dsimp only
        rw [hperm_comp, hroots_rev]
        have he0 := extMask4Rev_permute4 g roots hroots_len r hr_ok.1 hr_ok.2.2 x0
        have he1 := extMask4Rev_permute4 g roots hroots_len r hr_ok.1 hr_ok.2.2 x1
        have hf0 := extMask4Rev_permute4 g roots hroots_len r hr_ok.1 hr_ok.2.2 y0
        have hf1 := extMask4Rev_permute4 g roots hroots_len r hr_ok.1 hr_ok.2.2 y1
        rw [perm4Code_pack r _ _ _ _ (g x0 x1) (extMask4Rev_lt_16 _ _ _) (extMask4Rev_lt_16 _ _ _) he0.symm he1.symm]
        rw [perm4Code_pack r _ _ _ _ (g y0 y1) (extMask4Rev_lt_16 _ _ _) (extMask4Rev_lt_16 _ _ _) hf0.symm hf1.symm]
      · rfl
    rw [hcongr, ← sumList_eq_of_perm hauts_perm, sumSubs2_4_sumList]
    have hvm_congr : sumSubs2_4 (rem4.map Fin.val) (fun x0 x1 y0 y1 =>
          sumList auts (fun r =>
            let cy0 := extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0)
            let cz0 := extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0)
            qGetSym qMat (ft.getD 0 (perm4Code r cy0)) (ft.getD 0 (perm4Code r cz0)))) =
        sumSubs2_4 (rem4.map Fin.val) (fun x0 x1 y0 y1 =>
          let cy0 := extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0)
          let cz0 := extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0)
          V192.getNat (V192.getNat vm (ft.getD 0 cy0)) (ft.getD 0 cz0)) := by
      apply sumSubs2_4_congr
      intro x0 x1 y0 y1
      have hcy_lt : extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0) < 512 := by
        have := extMask4Rev_lt_16 g revRoots x0
        have := extMask4Rev_lt_16 g revRoots x1
        split <;> omega
      have hcz_lt : extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0) < 512 := by
        have := extMask4Rev_lt_16 g revRoots y0
        have := extMask4Rev_lt_16 g revRoots y1
        split <;> omega
      exact (hvm_eq _ _ hcy_lt hcz_lt).symm
    rw [hvm_congr]
    rw [sumSubs2_4_eq_unord (rem4.map Fin.val) _ (fun x0 x1 y0 y1 => by
      have hcy_lt : extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0) < 512 := by
        have := extMask4Rev_lt_16 g revRoots x0; have := extMask4Rev_lt_16 g revRoots x1; split <;> omega
      have hcz_lt : extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0) < 512 := by
        have := extMask4Rev_lt_16 g revRoots y0; have := extMask4Rev_lt_16 g revRoots y1; split <;> omega
      rw [hvm_eq _ _ hcy_lt hcz_lt, hvm_eq _ _ hcz_lt hcy_lt]
      apply sumList_congr
      intro r _
      exact qGetSym_symm qMat _ _)]
    rw [← Int.mul_assoc]
    congr 1

theorem inducedCodeLen_6_rev_eq (code : Nat) (rts : List (Fin 8)) (hrts : rts.length = 4)
    (y0 y1 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) (rts ++ [y0, y1]) 6 >>> 6 =
      extMask4Rev (gMatFn code) (rts.reverse.map Fin.val) y0.val +
        16 * extMask4Rev (gMatFn code) (rts.reverse.map Fin.val) y1.val +
        (if gMatFn code y0.val y1.val then 256 else 0) := by
  match rts with
  | [r0, r1, r2, r3] =>
    simpa [List.reverse_cons, List.reverse_nil] using inducedCodeLen_6_shift6 code r0 r1 r2 r3 y0 y1
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    exfalso; simp at hrts

theorem block4_sumS8_eq_vmTerm (code : Nat) (b : FastBlock) (qMat : QMat) (hq : BlockQValid b qMat)
    (hk : b.k = 4) (ha : b.a = 2) (hw : b.weight = 20000)
    (hinv : FamPermInv 4 2 b.typeCode b.fam)
    (ft : NatTree) (hfam : b.fam = fun cy => ft.getD 0 (cy >>> 6))
    (vm : V192 (V192 Int)) (auts : List (List Nat))
    (htc_id : inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit b.typeCode u.val v.val) ((List.range 4).map toFin8) 4 = b.typeCode)
    (hauts_perm : auts.Perm (allPerms4.filter (fun p => inducedCode4 b.typeCode p == b.typeCode)))
    (hvm_eq : ∀ c1 c2 : Nat, c1 < 512 → c2 < 512 →
      V192.getNat (V192.getNat vm (ft.getD 0 c1)) (ft.getD 0 c2) =
        sumList auts (fun p => qGetSym qMat (ft.getD 0 (perm4Code p c1)) (ft.getD 0 (perm4Code p c2)))) :
    sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) b.toBlockTerm8 (fun i => i)) =
      sumList stSub4 (fun (subN, rem4N) =>
        match matchFirstRootRev (gMatFn code) (reqsForTC 4 b.typeCode) (subDegsNat (gMatFn code) subN) [] 0 with
        | none => 0
        | some revRoots =>
          160000 * sumUnordPairs2_4 rem4N (fun x0 x1 y0 y1 =>
            let cy := extMask4Rev (gMatFn code) revRoots x0 + 16 * extMask4Rev (gMatFn code) revRoots x1 +
              (if gMatFn code x0 x1 then 256 else 0)
            let cz := extMask4Rev (gMatFn code) revRoots y0 + 16 * extMask4Rev (gMatFn code) revRoots y1 +
              (if gMatFn code y0 y1 then 256 else 0)
            V192.getNat (V192.getNat vm (ft.getD 0 cy)) (ft.getD 0 cz))) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let g := gMatFn code
  have hka : b.k + 2 * b.a = 8 := by omega
  have hinv' : FamPermInv b.k b.a b.typeCode b.fam := by rw [hk, ha]; exact hinv
  rw [block_sumS8_eq_sumPermStep b qMat hq hka hinv' (hostAdj8 code) (hostAdj8_irrefl code) (hostAdj8_symm code)]
  rw [hk, ha, hw]
  have hmult : Int.ofNat (factNat 2 * factNat 2 * 20000) = 80000 := by decide
  rw [hmult]
  have hf_rem : ∀ (rts r1 r2 : List (Fin 8)), rts.length = 4 → rts.Nodup → r1.Nodup → r2.Nodup →
      r1.Perm r2 →
      (if (inducedCodeLen z8 (hostAdj8 code) rts 4 == b.typeCode) = true then
        sumList (subsetsWithRem 2 r1) (fun (y, rem2) =>
          sumList (subsetsWithRem 2 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (4 + 2)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (4 + 2)))))
      else 0) =
      (if (inducedCodeLen z8 (hostAdj8 code) rts 4 == b.typeCode) = true then
        sumList (subsetsWithRem 2 r2) (fun (y, rem2) =>
          sumList (subsetsWithRem 2 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (4 + 2)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (4 + 2)))))
      else 0) := by
    intro rts r1 r2 hrts_len _ hr1 hr2 hrp
    split
    · rename_i htc_eq
      have htc : inducedCodeLen z8 (hostAdj8 code) rts 4 = b.typeCode := beq_iff_eq.mp htc_eq
      let G (y z : List (Fin 8)) : Int :=
        if y.length = 2 ∧ z.length = 2 then
          qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (4 + 2)))
            (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (4 + 2)))
        else 0
      have hG_perm : ∀ y1 y2 z1 z2, y1.Perm y2 → z1.Perm z2 → G y1 z1 = G y2 z2 := by
        intro y1 y2 z1 z2 hy hz
        dsimp only [G]
        by_cases hy1 : y1.length = 2 <;> by_cases hz1 : z1.length = 2
        · have hy2 : y2.length = 2 := hy.length_eq.symm.trans hy1
          have hz2 : z2.length = 2 := hz.length_eq.symm.trans hz1
          simp only [hy1, hz1, hy2, hz2, and_self, ↓reduceIte]
          have hf1 := hinv (hostAdj8 code) rts y1 y2 (hostAdj8_irrefl code) (hostAdj8_symm code)
            hrts_len hy1 hy htc
          have hf2 := hinv (hostAdj8 code) rts z1 z2 (hostAdj8_irrefl code) (hostAdj8_symm code)
            hrts_len hz1 hz htc
          rw [hf1, hf2]
        · have hz2 : z2.length ≠ 2 := fun h => hz1 (hz.length_eq.trans h)
          simp [hz1, hz2]
        · have hy2 : y2.length ≠ 2 := fun h => hy1 (hy.length_eq.trans h)
          simp [hy1, hy2]
        · have hy2 : y2.length ≠ 2 := fun h => hy1 (hy.length_eq.trans h)
          simp [hy1, hy2]
      have hd1 := sumPermStep_double_subsets r1 hr1 2 G hG_perm
      have hd2 := sumPermStep_double_subsets r2 hr2 2 G hG_perm
      have hp_eq : sumPermStep r1 (2 + 2) [] (fun yz _ => G (yz.take 2) ((yz.drop 2).take 2)) =
          sumPermStep r2 (2 + 2) [] (fun yz _ => G (yz.take 2) ((yz.drop 2).take 2)) :=
        sumPermStep_perm_rem (2 + 2) r1 r2 [] _ hrp (fun _ _ _ _ => rfl)
      have hmul_eq : Int.ofNat (factNat 2 * factNat 2) *
            sumList (subsetsWithRem 2 r1) (fun (y, rem2) => sumList (subsetsWithRem 2 rem2) (fun (z, _) => G y z)) =
          Int.ofNat (factNat 2 * factNat 2) *
            sumList (subsetsWithRem 2 r2) (fun (y, rem2) => sumList (subsetsWithRem 2 rem2) (fun (z, _) => G y z)) := by
        rw [← hd1, ← hd2, hp_eq]
      have h4 : (4 : Int) * sumList (subsetsWithRem 2 r1) (fun (y, rem2) => sumList (subsetsWithRem 2 rem2) (fun (z, _) => G y z)) =
          4 * sumList (subsetsWithRem 2 r2) (fun (y, rem2) => sumList (subsetsWithRem 2 rem2) (fun (z, _) => G y z)) := by
        simpa [factNat] using hmul_eq
      have hG_s1 : sumList (subsetsWithRem 2 r1) (fun (y, rem2) => sumList (subsetsWithRem 2 rem2) (fun (z, _) => G y z)) =
          sumList (subsetsWithRem 2 r1) (fun (y, rem2) => sumList (subsetsWithRem 2 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (4 + 2)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (4 + 2))))) := by
        apply sumList_congr; intro yr hyr
        have hs1 := subsetsWithRem_spec 2 r1 hr1 yr hyr
        apply sumList_congr; intro zr hzr
        have hs2 := subsetsWithRem_spec 2 yr.2 hs1.2.1 zr hzr
        simp [G, hs1.1, hs2.1]
      have hG_s2 : sumList (subsetsWithRem 2 r2) (fun (y, rem2) => sumList (subsetsWithRem 2 rem2) (fun (z, _) => G y z)) =
          sumList (subsetsWithRem 2 r2) (fun (y, rem2) => sumList (subsetsWithRem 2 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (4 + 2)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (4 + 2))))) := by
        apply sumList_congr; intro yr hyr
        have hs1 := subsetsWithRem_spec 2 r2 hr2 yr hyr
        apply sumList_congr; intro zr hzr
        have hs2 := subsetsWithRem_spec 2 yr.2 hs1.2.1 zr hzr
        simp [G, hs1.1, hs2.1]
      rw [← hG_s1, ← hG_s2]
      omega
    · rfl
  rw [sumPermStep_eq_subsets_allPerms 4 (by decide) allPerms4 allPerms4_nodup allPerms4_len
        allPerms4_mem_ok allPerms4_comp _ hf_rem]
  rw [← sumList_smul, stSub4_eq_subsetsWithRem, sumList_map]
  apply sumList_congr
  intro sr hsr
  rcases sr with ⟨sub, rem4⟩
  have hspec := subsetsWithRem_spec 4 (List.finRange 8) (List.nodup_finRange 8) (sub, rem4) hsr
  dsimp only at hspec
  have hsub_nod : sub.Nodup :=
    (List.nodup_append.mp (hspec.2.2.nodup_iff.mpr (List.nodup_finRange 8))).1
  have hrem4_len : rem4.length = 4 := by
    have hp := hspec.2.2.length_eq
    rw [List.length_append, hspec.1, List.length_finRange] at hp
    omega
  dsimp only
  have hcongr_p : sumList allPerms4 (fun p =>
      if (inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p) 4 == b.typeCode) = true then
        sumList (subsetsWithRem 2 rem4) (fun (y, rem2) =>
          sumList (subsetsWithRem 2 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p ++ y) (4 + 2)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p ++ z) (4 + 2)))))
      else 0) =
    sumList allPerms4 (fun p =>
      if (inducedCode4 (inducedCodeLen z8 (hostAdj8 code) sub 4) p == b.typeCode) = true then
        sumSubs2_4 (rem4.map Fin.val) (fun x0 x1 y0 y1 =>
          let revRoots := (permuteList z8 sub p).reverse.map Fin.val
          let cy := extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0)
          let cz := extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0)
          qGetSym qMat (ft.getD 0 cy) (ft.getD 0 cz))
      else 0) := by
    apply sumList_congr
    intro p hp
    have hp_ok := allPerms4_mem_ok p hp
    rw [inducedCodeLen_permute4 code sub p hspec.1 hp_ok.1 hp_ok.2.2]
    split
    · have hrts_len : (permuteList z8 sub p).length = 4 := by simp [permuteList, hp_ok.1]
      have hsub2_eq : sumList (subsetsWithRem 2 rem4) (fun (y, rem2) =>
          sumList (subsetsWithRem 2 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p ++ y) (4 + 2)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p ++ z) (4 + 2))))) =
          sumList (subsetsWithRem 2 rem4) (fun (y, rem2) =>
            match y, rem2 with
            | [x0, x1], [y0, y1] =>
              let revRoots := (permuteList z8 sub p).reverse.map Fin.val
              let cy := extMask4Rev g revRoots x0.val + 16 * extMask4Rev g revRoots x1.val + (if g x0.val x1.val then 256 else 0)
              let cz := extMask4Rev g revRoots y0.val + 16 * extMask4Rev g revRoots y1.val + (if g y0.val y1.val then 256 else 0)
              qGetSym qMat (ft.getD 0 cy) (ft.getD 0 cz)
            | _, _ => 0) := by
        apply sumList_congr; intro yr hyr
        rcases yr with ⟨y, rem2⟩
        have hs1 := subsetsWithRem_spec 2 rem4 hspec.2.1 (y, rem2) hyr
        dsimp only at hs1 ⊢
        have hrem2_len : rem2.length = 2 := by
          have hp2 := hs1.2.2.length_eq
          rw [List.length_append, hs1.1, hrem4_len] at hp2; omega
        have hself := subsetsWithRem_self rem2
        rw [hrem2_len] at hself
        rw [hself]
        simp only [sumList, Int.add_zero]
        match y, rem2 with
        | [x0, x1], [y0, y1] =>
          rw [hfam]
          dsimp only
          rw [inducedCodeLen_6_rev_eq code (permuteList z8 sub p) hrts_len x0 x1,
              inducedCodeLen_6_rev_eq code (permuteList z8 sub p) hrts_len y0 y1]
        | [], _ | [_], _ | _ :: _ :: _ :: _, _ => exfalso; simp at hs1
        | _, [] | _, [_] | _, _ :: _ :: _ :: _ => exfalso; simp at hrem2_len
      rw [hsub2_eq]
      exact sumList_subsetsWithRem_2_4 rem4 hrem4_len (fun x0 x1 y0 y1 =>
        let revRoots := (permuteList z8 sub p).reverse.map Fin.val
        let cy := extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0)
        let cz := extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0)
        qGetSym qMat (ft.getD 0 cy) (ft.getD 0 cz))
    · rfl
  rw [hcongr_p]
  exact b4_single_eq code sub rem4 hspec.1 hrem4_len hsub_nod b.typeCode qMat ft vm auts
    htc_id hauts_perm hvm_eq

def tcs4List : List Nat := [0, 32, 48, 56, 12, 44, 30]

theorem tcs4_id_check :
    tcs4List.all (fun tc =>
      inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val) ((List.range 4).map toFin8) 4 == tc) = true := by
  decide

theorem tcs4_noniso_check :
    tcs4List.all (fun tc1 =>
      tcs4List.all (fun tc2 =>
        tc1 == tc2 || !(allPerms4.any (fun p => inducedCode4 tc1 p == tc2)))) = true := by
  decide

theorem litBs4VMAvg_reqs_check :
    (litBs4VMAvg.zip tcs4List).all (fun ((_, reqs, _, _), tc) => reqs == reqsForTC 4 tc) = true := by
  decide

theorem matchFirstRootRev_b4_disjoint (code : Nat) (sub : List (Fin 8))
    (hsub_len : sub.length = 4) (hsub_nod : sub.Nodup)
    (tc1 tc2 : Nat) (htc1 : tc1 ∈ tcs4List) (htc2 : tc2 ∈ tcs4List) (hne : tc1 ≠ tc2)
    (rev1 rev2 : List Nat)
    (h1 : matchFirstRootRev (gMatFn code) (reqsForTC 4 tc1) (subDegsNat (gMatFn code) (sub.map Fin.val)) [] 0 = some rev1)
    (h2 : matchFirstRootRev (gMatFn code) (reqsForTC 4 tc2) (subDegsNat (gMatFn code) (sub.map Fin.val)) [] 0 = some rev2) :
    False := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let g := gMatFn code
  have hid1 : inducedCodeLen z8 (fun u v => adjBit tc1 u.val v.val) ((List.range 4).map toFin8) 4 = tc1 :=
    beq_iff_eq.mp (List.all_eq_true.mp tcs4_id_check tc1 htc1)
  have hid2 : inducedCodeLen z8 (fun u v => adjBit tc2 u.val v.val) ((List.range 4).map toFin8) 4 = tc2 :=
    beq_iff_eq.mp (List.all_eq_true.mp tcs4_id_check tc2 htc2)
  obtain ⟨c1, _, hms1⟩ := matchFirstRootRev_sound g (reqsForTC 4 tc1) (subDegsNat g (sub.map Fin.val)) [] rev1 h1
  obtain ⟨c2, _, hms2⟩ := matchFirstRootRev_sound g (reqsForTC 4 tc2) (subDegsNat g (sub.map Fin.val)) [] rev2 h2
  have hs1 := matchSeq_sound code sub hsub_nod 4 tc1 c1 hsub_len hid1 (by decide) hms1
  have hs2 := matchSeq_sound code sub hsub_nod 4 tc2 c2 hsub_len hid2 (by decide) hms2
  have hmem_sub8 : ∀ (xs : List Nat), xs.Perm (sub.map Fin.val) → ∀ x ∈ xs, x < 8 := by
    intro xs hperm x hx
    have hm := hperm.mem_iff.mp hx
    rw [List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm; exact u.isLt
  have hfp1 := findPosList_spec z8 sub (c1.map toFin8) hsub_nod
    (nodup_map_on_priv toFin8 c1 hs1.2.1 (fun a ha b hb heq => by
      rw [← toFin8_val (hmem_sub8 c1 hs1.2.2.1 a ha), ← toFin8_val (hmem_sub8 c1 hs1.2.2.1 b hb), heq]))
    (fun u hu => by
      rw [List.mem_map] at hu; obtain ⟨x, hx, rfl⟩ := hu
      have hm := hs1.2.2.1.mem_iff.mp hx; rw [List.mem_map] at hm; obtain ⟨v, hv, hvx⟩ := hm
      rw [← hvx, toFin8_finVal]; exact hv)
  have hfp2 := findPosList_spec z8 sub (c2.map toFin8) hsub_nod
    (nodup_map_on_priv toFin8 c2 hs2.2.1 (fun a ha b hb heq => by
      rw [← toFin8_val (hmem_sub8 c2 hs2.2.2.1 a ha), ← toFin8_val (hmem_sub8 c2 hs2.2.2.1 b hb), heq]))
    (fun u hu => by
      rw [List.mem_map] at hu; obtain ⟨x, hx, rfl⟩ := hu
      have hm := hs2.2.2.1.mem_iff.mp hx; rw [List.mem_map] at hm; obtain ⟨v, hv, hvx⟩ := hm
      rw [← hvx, toFin8_finVal]; exact hv)
  let q1 := findPosList sub (c1.map toFin8)
  let q2 := findPosList sub (c2.map toFin8)
  have hq1_in : q1 ∈ allPerms4 :=
    allPerms4_comp q1 (by rw [hfp1.1, List.length_map, hs1.1]) hfp1.2.1
      (fun i hi => by rw [← hsub_len]; exact hfp1.2.2.1 i hi)
  have hq2_in : q2 ∈ allPerms4 :=
    allPerms4_comp q2 (by rw [hfp2.1, List.length_map, hs2.1]) hfp2.2.1
      (fun i hi => by rw [← hsub_len]; exact hfp2.2.2.1 i hi)
  have hq1_ok := allPerms4_mem_ok q1 hq1_in
  have hq2_ok := allPerms4_mem_ok q2 hq2_in
  have hq1_tc : inducedCode4 (inducedCodeLen z8 (hostAdj8 code) sub 4) q1 = tc1 := by
    rw [← inducedCodeLen_permute4 code sub q1 hsub_len hq1_ok.1 hq1_ok.2.2, hfp1.2.2.2]
    exact hs1.2.2.2
  have hq2_tc : inducedCode4 (inducedCodeLen z8 (hostAdj8 code) sub 4) q2 = tc2 := by
    rw [← inducedCodeLen_permute4 code sub q2 hsub_len hq2_ok.1 hq2_ok.2.2, hfp2.2.2.2]
    exact hs2.2.2.2
  have hperm1 := allPerms4_comp_perm q1 hq1_in
  have hq2_mem : q2 ∈ allPerms4.map (perm4Comp q1) := hperm1.mem_iff.mpr hq2_in
  rw [List.mem_map] at hq2_mem
  obtain ⟨r, hr, hr_eq⟩ := hq2_mem
  have hr_ok := allPerms4_mem_ok r hr
  have htc12 : inducedCode4 tc1 r = tc2 := by
    rw [← hq1_tc, inducedCode4_comp _ q1 r hq1_ok.1 hr_ok.1 hq1_ok.2.2 hr_ok.2.2, hr_eq, hq2_tc]
  have hno := List.all_eq_true.mp (List.all_eq_true.mp tcs4_noniso_check tc1 htc1) tc2 htc2
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.not_eq_true'] at hno
  have hany : allPerms4.any (fun p => inducedCode4 tc1 p == tc2) = true :=
    List.any_eq_true.mpr ⟨r, hr, beq_iff_eq.mpr htc12⟩
  rw [hany] at hno
  cases hno

theorem evalB4Fast_go_eq_sumList (g : Nat → Nat → Bool) (rem4 : List Nat) (sd : List (Nat × Nat))
    (xs : List (Nat × List (Nat × Nat) × Nat × V192 (V192 Int)))
    (hdisj : ∀ e1 ∈ xs, ∀ e2 ∈ xs, e1.1 ≠ e2.1 → ∀ rev1 rev2,
      matchFirstRootRev g e1.2.1 sd [] 0 = some rev1 →
      matchFirstRootRev g e2.2.1 sd [] 0 = some rev2 → False)
    (hnod : (xs.map Prod.fst).Nodup) :
    160000 * evalB4Fast.go g rem4 sd xs =
      sumList xs (fun (idx, reqs, _, vm) =>
        match matchFirstRootRev g reqs sd [] 0 with
        | none => 0
        | some revRoots =>
          let ft := famTreeB4 idx
          160000 * sumUnordPairs2_4 rem4 (fun x0 x1 y0 y1 =>
            let cy := extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0)
            let cz := extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0)
            V192.getNat (V192.getNat vm (ft.getD 0 cy)) (ft.getD 0 cz))) := by
  induction xs with
  | nil => simp [evalB4Fast.go, sumList]
  | cons e rest ih =>
    rcases e with ⟨idx, reqs, tc_, vm⟩
    simp only [List.map_cons, List.nodup_cons] at hnod
    have hdisj_r : ∀ e1 ∈ rest, ∀ e2 ∈ rest, e1.1 ≠ e2.1 → ∀ rev1 rev2,
        matchFirstRootRev g e1.2.1 sd [] 0 = some rev1 →
        matchFirstRootRev g e2.2.1 sd [] 0 = some rev2 → False :=
      fun e1 he1 e2 he2 => hdisj e1 (by simp [he1]) e2 (by simp [he2])
    have ih' := ih hdisj_r hnod.2
    simp only [evalB4Fast.go, sumList]
    cases hm : matchFirstRootRev g reqs sd [] 0 with
    | none =>
      dsimp only
      rw [ih', Int.zero_add]
    | some revRoots =>
      dsimp only
      have hrest_zero : sumList rest (fun (idx', reqs', _, vm') =>
          match matchFirstRootRev g reqs' sd [] 0 with
          | none => 0
          | some revRoots' =>
            let ft := famTreeB4 idx'
            160000 * sumUnordPairs2_4 rem4 (fun x0 x1 y0 y1 =>
              let cy := extMask4Rev g revRoots' x0 + 16 * extMask4Rev g revRoots' x1 + (if g x0 x1 then 256 else 0)
              let cz := extMask4Rev g revRoots' y0 + 16 * extMask4Rev g revRoots' y1 + (if g y0 y1 then 256 else 0)
              V192.getNat (V192.getNat vm' (ft.getD 0 cy)) (ft.getD 0 cz))) = 0 := by
        have hz : ∀ y ∈ rest, (match y with
            | (idx', reqs', _, vm') =>
              match matchFirstRootRev g reqs' sd [] 0 with
              | none => (0 : Int)
              | some revRoots' =>
                let ft := famTreeB4 idx'
                160000 * sumUnordPairs2_4 rem4 (fun x0 x1 y0 y1 =>
                  let cy := extMask4Rev g revRoots' x0 + 16 * extMask4Rev g revRoots' x1 + (if g x0 x1 then 256 else 0)
                  let cz := extMask4Rev g revRoots' y0 + 16 * extMask4Rev g revRoots' y1 + (if g y0 y1 then 256 else 0)
                  V192.getNat (V192.getNat vm' (ft.getD 0 cy)) (ft.getD 0 cz))) = 0 := by
          intro y hy
          rcases y with ⟨idx', reqs', tc', vm'⟩
          have hne : idx ≠ idx' := fun heq => hnod.1 (heq ▸ List.mem_map.mpr ⟨(idx', reqs', tc', vm'), hy, rfl⟩)
          cases hm' : matchFirstRootRev g reqs' sd [] 0 with
          | none => simp [hm']
          | some revRoots' =>
            exfalso
            exact hdisj (idx, reqs, tc_, vm) (by simp) (idx', reqs', tc', vm') (by simp [hy]) hne revRoots revRoots' hm hm'
        rw [sumList_congr hz, sumList_const, Int.mul_zero]
      rw [hrest_zero, Int.add_zero]
      rfl

theorem blocks_k4_sumS8_eq_evalB4Fast (code : Nat) :
    sumList ([cert0253Blocks[3]!, cert0253Blocks[4]!, cert0253Blocks[5]!, cert0253Blocks[6]!,
              cert0253Blocks[7]!, cert0253Blocks[8]!, cert0253Blocks[9]!])
      (fun b => sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) b.toBlockTerm8 (fun i => i))) =
      evalB4Fast (gMatFn code) := by
  have hinv_b : ∀ i, i < cert0253Blocks.length →
      let b := cert0253Blocks[i]!
      b.k + 2 * b.a = 8 ∧ FamPermInv b.k b.a b.typeCode b.fam := by
    intro i hi
    have hmem : cert0253Blocks[i] ∈ cert0253Blocks := List.getElem_mem hi
    have hinv := (cert0253_fastInv).1 cert0253Blocks[i] hmem
    simpa [List.getElem!_eq_getElem?_getD, hi] using ⟨hinv.1, hinv.2.2⟩
  have hid : ∀ tc ∈ tcs4List,
      inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val) ((List.range 4).map toFin8) 4 = tc :=
    fun tc htc => beq_iff_eq.mp (List.all_eq_true.mp tcs4_id_check tc htc)
  have hb3 := block4_sumS8_eq_vmTerm code (cert0253Blocks[3]!) qMat_b_3 blockQValid_3 rfl rfl rfl
    (hinv_b 3 (by decide)).2 famTree_4_6_0 rfl vm8_b3_avg auts4_3 (hid 0 (by decide)) auts4_3_perm vm8_b3_avg_eq
  have hb4 := block4_sumS8_eq_vmTerm code (cert0253Blocks[4]!) qMat_b_4 blockQValid_4 rfl rfl rfl
    (hinv_b 4 (by decide)).2 famTree_4_6_32 rfl vm8_b4_avg auts4_4 (hid 32 (by decide)) auts4_4_perm vm8_b4_avg_eq
  have hb5 := block4_sumS8_eq_vmTerm code (cert0253Blocks[5]!) qMat_b_5 blockQValid_5 rfl rfl rfl
    (hinv_b 5 (by decide)).2 famTree_4_6_48 rfl vm8_b5_avg auts4_5 (hid 48 (by decide)) auts4_5_perm vm8_b5_avg_eq
  have hb6 := block4_sumS8_eq_vmTerm code (cert0253Blocks[6]!) qMat_b_6 blockQValid_6 rfl rfl rfl
    (hinv_b 6 (by decide)).2 famTree_4_6_56 rfl vm8_b6_avg auts4_6 (hid 56 (by decide)) auts4_6_perm vm8_b6_avg_eq
  have hb7 := block4_sumS8_eq_vmTerm code (cert0253Blocks[7]!) qMat_b_7 blockQValid_7 rfl rfl rfl
    (hinv_b 7 (by decide)).2 famTree_4_6_12 rfl vm8_b7_avg auts4_7 (hid 12 (by decide)) auts4_7_perm vm8_b7_avg_eq
  have hb8 := block4_sumS8_eq_vmTerm code (cert0253Blocks[8]!) qMat_b_8 blockQValid_8 rfl rfl rfl
    (hinv_b 8 (by decide)).2 famTree_4_6_44 rfl vm8_b8_avg auts4_8 (hid 44 (by decide)) auts4_8_perm vm8_b8_avg_eq
  have hb9 := block4_sumS8_eq_vmTerm code (cert0253Blocks[9]!) qMat_b_9 blockQValid_9 rfl rfl rfl
    (hinv_b 9 (by decide)).2 famTree_4_6_30 rfl vm8_b9_avg auts4_9 (hid 30 (by decide)) auts4_9_perm vm8_b9_avg_eq
  have htc3 : cert0253Blocks[3]!.typeCode = 0 := rfl
  have htc4 : cert0253Blocks[4]!.typeCode = 32 := rfl
  have htc5 : cert0253Blocks[5]!.typeCode = 48 := rfl
  have htc6 : cert0253Blocks[6]!.typeCode = 56 := rfl
  have htc7 : cert0253Blocks[7]!.typeCode = 12 := rfl
  have htc8 : cert0253Blocks[8]!.typeCode = 44 := rfl
  have htc9 : cert0253Blocks[9]!.typeCode = 30 := rfl
  rw [htc3] at hb3; rw [htc4] at hb4; rw [htc5] at hb5; rw [htc6] at hb6
  rw [htc7] at hb7; rw [htc8] at hb8; rw [htc9] at hb9
  simp only [sumList]
  rw [hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  simp only [Int.add_zero]
  rw [← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add]
  unfold evalB4Fast
  rw [← sumList_smul, stSub4_eq_subsetsWithRem, sumList_map, sumList_map]
  apply sumList_congr
  intro sr hsr
  rcases sr with ⟨sub, rem4⟩
  have hspec := subsetsWithRem_spec 4 (List.finRange 8) (List.nodup_finRange 8) (sub, rem4) hsr
  have hsub_nod : sub.Nodup :=
    (List.nodup_append.mp (hspec.2.2.nodup_iff.mpr (List.nodup_finRange 8))).1
  have hr0 : ([(0, 0), (0, 0), (0, 0), (0, 0)] : List (Nat × Nat)) = reqsForTC 4 0 := by decide
  have hr1 : ([(0, 0), (0, 0), (1, 0), (1, 4)] : List (Nat × Nat)) = reqsForTC 4 32 := by decide
  have hr2 : ([(0, 0), (1, 0), (1, 0), (2, 6)] : List (Nat × Nat)) = reqsForTC 4 48 := by decide
  have hr3 : ([(1, 0), (1, 0), (1, 0), (3, 7)] : List (Nat × Nat)) = reqsForTC 4 56 := by decide
  have hr4 : ([(1, 0), (1, 0), (1, 2), (1, 1)] : List (Nat × Nat)) = reqsForTC 4 12 := by decide
  have hr5 : ([(1, 0), (1, 0), (2, 2), (2, 5)] : List (Nat × Nat)) = reqsForTC 4 44 := by decide
  have hr6 : ([(2, 0), (2, 0), (2, 3), (2, 3)] : List (Nat × Nat)) = reqsForTC 4 30 := by decide
  dsimp only
  have hgo := evalB4Fast_go_eq_sumList (gMatFn code) (rem4.map Fin.val) (subDegsNat (gMatFn code) (sub.map Fin.val))
    litBs4VMAvg
    (fun e1 he1 e2 he2 hne rev1 rev2 m1 m2 => by
      have htc_of : ∀ e ∈ litBs4VMAvg, ∃ tc ∈ tcs4List, e.2.1 = reqsForTC 4 tc ∧
          ((e.1 = 3 ∧ tc = 0) ∨ (e.1 = 4 ∧ tc = 32) ∨ (e.1 = 5 ∧ tc = 48) ∨
           (e.1 = 6 ∧ tc = 56) ∨ (e.1 = 7 ∧ tc = 12) ∨ (e.1 = 8 ∧ tc = 44) ∨ (e.1 = 9 ∧ tc = 30)) := by
        intro e he
        simp only [litBs4VMAvg, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by decide, hr0, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨32, by decide, hr1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨48, by decide, hr2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨56, by decide, hr3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        · exact ⟨12, by decide, hr4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
        · exact ⟨44, by decide, hr5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
        · exact ⟨30, by decide, hr6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
      obtain ⟨tc1, htc1, hreq1, hc1⟩ := htc_of e1 he1
      obtain ⟨tc2, htc2, hreq2, hc2⟩ := htc_of e2 he2
      have htc_ne : tc1 ≠ tc2 := by
        intro heq; subst heq
        rcases hc1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases hc2 with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
        omega
      rw [hreq1] at m1; rw [hreq2] at m2
      exact matchFirstRootRev_b4_disjoint code sub hspec.1 hsub_nod tc1 tc2 htc1 htc2 htc_ne rev1 rev2 m1 m2)
    (by decide)
  rw [hgo]
  simp only [litBs4VMAvg, sumList, Int.add_zero, famTreeB4]
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6]


/- ========================================================================= -/
/- 5. `allPerms6`, `inducedCode6`, `act6`, and `evalB6Fast` Equivalence       -/
/- ========================================================================= -/

theorem allPerms6_len : allPerms6.length = 720 := rfl

theorem allPerms6_mem_ok :
    ∀ p ∈ allPerms6, p.length = 6 ∧ p.Nodup ∧ ∀ i ∈ p, i < 6 := by
  have h : allPerms6.all (fun p => (p.length == 6) && nodupBoolNat p && p.all (· < 6)) = true := by decide
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, nodupBoolNat_sound p h1.1.2, h1.2⟩

theorem allPerms6_comp :
    ∀ p : List Nat, p.length = 6 → p.Nodup → (∀ i ∈ p, i < 6) → p ∈ allPerms6 := by
  have hperm : allPerms6.Perm (permStepListNat [0, 1, 2, 3, 4, 5] 6 []) := by
    apply perm_of_nodup_subset_len allPerms6 (permStepListNat [0, 1, 2, 3, 4, 5] 6 [])
      allPerms6_nodup (permStepListNat_nodup [0, 1, 2, 3, 4, 5] 6 [] (by decide)).1
    · rw [allPerms6_len, permStepListNat_length [0, 1, 2, 3, 4, 5] 6 [] (by decide) (by decide)]
      decide
    · intro p hp
      have hok := allPerms6_mem_ok p hp
      have h := permStepListNat_complete 6 [0, 1, 2, 3, 4, 5] [] p (by decide) hok.1 hok.2.1
        (fun x hx => by have := hok.2.2 x hx; simp [List.mem_cons]; omega)
      simpa using h
  intro p hlen hnod hlt
  have hin : p ∈ permStepListNat [0, 1, 2, 3, 4, 5] 6 [] := by
    have h := permStepListNat_complete 6 [0, 1, 2, 3, 4, 5] [] p (by decide) hlen hnod
      (fun x hx => by have := hlt x hx; simp [List.mem_cons]; omega)
    simpa using h
  exact hperm.mem_iff.mpr hin

theorem perm6Comp_eq_permuteList (p q : List Nat) (hq : q.length = 6) :
    perm6Comp p q = permuteList 0 p q := by
  match q with
  | [q0, q1, q2, q3, q4, q5] => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hq

theorem perm6Comp_ok (p q : List Nat) (hp : p.length = 6 ∧ p.Nodup ∧ ∀ i ∈ p, i < 6)
    (hq : q.length = 6 ∧ q.Nodup ∧ ∀ i ∈ q, i < 6) :
    (perm6Comp p q).length = 6 ∧ (perm6Comp p q).Nodup ∧ ∀ i ∈ perm6Comp p q, i < 6 := by
  rcases hp with ⟨hpl, hpn, hplt⟩
  rcases hq with ⟨hql, hqn, hqlt⟩
  rw [perm6Comp_eq_permuteList p q hql]
  refine ⟨by simp [permuteList, hql], ?_, ?_⟩
  · exact permuteList_nodup_of_nodup 0 p hpn q hqn (fun i hi => by rw [hpl]; exact hqlt i hi)
  · intro x hx
    rw [permuteList, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hplt _ (nthDef_mem_of_lt 0 p i (by rw [hpl]; exact hqlt i hi))

theorem allPerms6_comp_perm (q : List Nat) (hq : q ∈ allPerms6) :
    (allPerms6.map (perm6Comp q)).Perm allPerms6 := by
  have hq_ok := allPerms6_mem_ok q hq
  apply perm_of_nodup_subset_len _ allPerms6
  · apply nodup_map_on_priv (perm6Comp q) allPerms6 allPerms6_nodup
    intro p1 hp1 p2 hp2 heq
    have h1 := allPerms6_mem_ok p1 hp1
    have h2 := allPerms6_mem_ok p2 hp2
    rw [perm6Comp_eq_permuteList q p1 h1.1, perm6Comp_eq_permuteList q p2 h2.1] at heq
    exact permuteList_nodup_inj 0 q hq_ok.2.1 p1 p2 (by rw [h1.1, h2.1])
      (fun i hi => by rw [hq_ok.1]; exact h1.2.2 i hi)
      (fun i hi => by rw [hq_ok.1]; exact h2.2.2 i hi) heq
  · exact allPerms6_nodup
  · simp
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hok := perm6Comp_ok q p hq_ok (allPerms6_mem_ok p hp)
    exact allPerms6_comp (perm6Comp q p) hok.1 hok.2.1 hok.2.2

theorem inducedCode6_eq_inducedCodeLen (tc : Nat) (p : List Nat)
    (hp : p.length = 6) (hlt : ∀ i ∈ p, i < 6) :
    inducedCode6 tc p = inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val) (p.map toFin8) 6 := by
  match p with
  | [p0, p1, p2, p3, p4, p5] =>
    change inducedCode6 tc [p0, p1, p2, p3, p4, p5] =
      addPairsLt _ _ _ 5 5 (addPairsLt _ _ _ 4 4 (addPairsLt _ _ _ 3 3 (addPairsLt _ _ _ 2 2 (addPairsLt _ _ _ 1 1 0))))
    simp only [addPairsLt_step, addPairsLt_zero, List.map_cons, List.map_nil, nthDef, inducedCode6]
    have h0 : p0 < 8 := by have := hlt p0 (by simp); omega
    have h1 : p1 < 8 := by have := hlt p1 (by simp); omega
    have h2 : p2 < 8 := by have := hlt p2 (by simp); omega
    have h3 : p3 < 8 := by have := hlt p3 (by simp); omega
    have h4 : p4 < 8 := by have := hlt p4 (by simp); omega
    have h5 : p5 < 8 := by have := hlt p5 (by simp); omega
    have p01 : pairBit 0 1 = 0 := rfl
    have p02 : pairBit 0 2 = 1 := rfl
    have p12 : pairBit 1 2 = 2 := rfl
    have p03 : pairBit 0 3 = 3 := rfl
    have p13 : pairBit 1 3 = 4 := rfl
    have p23 : pairBit 2 3 = 5 := rfl
    have p04 : pairBit 0 4 = 6 := rfl
    have p14 : pairBit 1 4 = 7 := rfl
    have p24 : pairBit 2 4 = 8 := rfl
    have p34 : pairBit 3 4 = 9 := rfl
    have p05 : pairBit 0 5 = 10 := rfl
    have p15 : pairBit 1 5 = 11 := rfl
    have p25 : pairBit 2 5 = 12 := rfl
    have p35 : pairBit 3 5 = 13 := rfl
    have p45 : pairBit 4 5 = 14 := rfl
    rw [p01, p02, p12, p03, p13, p23, p04, p14, p24, p34, p05, p15, p25, p35, p45]
    simp only [toFin8_val h0, toFin8_val h1, toFin8_val h2, toFin8_val h3, toFin8_val h4, toFin8_val h5,
      Nat.reducePow, Nat.zero_add]
    rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hp

theorem inducedCodeLen_permute6 (code : Nat) (sub : List (Fin 8)) (p : List Nat)
    (_hsub : sub.length = 6) (hp : p.length = 6) (hlt : ∀ i ∈ p, i < 6) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) (permuteList ⟨0, by decide⟩ sub p) 6 =
      inducedCode6 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) sub 6) p := by
  rw [inducedCode6_eq_inducedCodeLen _ p hp hlt]
  apply inducedCodeLen_eq_of_edges ⟨0, by decide⟩ (hostAdj8 code)
    (fun u v => adjBit (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) sub 6) u.val v.val)
    (permuteList ⟨0, by decide⟩ sub p) (p.map toFin8) 6
  intro i j hij hj6
  have hi6 : i < 6 := by omega
  have hpi : nthDef 0 p i < 6 := hlt _ (nthDef_mem_of_lt 0 p i (by rw [hp]; exact hi6))
  have hpj : nthDef 0 p j < 6 := hlt _ (nthDef_mem_of_lt 0 p j (by rw [hp]; exact hj6))
  rw [nthDef_permuteList ⟨0, by decide⟩ sub p i (by rw [hp]; exact hi6)]
  rw [nthDef_permuteList ⟨0, by decide⟩ sub p j (by rw [hp]; exact hj6)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p i (by rw [hp]; exact hi6)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p j (by rw [hp]; exact hj6)]
  rw [toFin8_val (by omega), toFin8_val (by omega)]
  exact (adjBit_inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code)
    (hostAdj8_irrefl code) (hostAdj8_symm code) sub 6 (nthDef 0 p i) (nthDef 0 p j) hpi hpj).symm

theorem inducedCode6_comp (c : Nat) (p q : List Nat)
    (hp : p.length = 6) (hq : q.length = 6) (hltp : ∀ i ∈ p, i < 6) (hltq : ∀ i ∈ q, i < 6) :
    inducedCode6 (inducedCode6 c p) q = inducedCode6 c (perm6Comp p q) := by
  have hpc : perm6Comp p q = permuteList 0 p q := perm6Comp_eq_permuteList p q hq
  have hcomp_len : (perm6Comp p q).length = 6 := by rw [hpc, permuteList_length, hq]
  have hcomp_lt : ∀ i ∈ perm6Comp p q, i < 6 := by
    intro i hi
    rw [hpc, permuteList, List.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact hltp _ (nthDef_mem_of_lt 0 p j (by rw [hp]; exact hltq j hj))
  rw [inducedCode6_eq_inducedCodeLen _ q hq hltq]
  rw [inducedCode6_eq_inducedCodeLen c (perm6Comp p q) hcomp_len hcomp_lt]
  apply inducedCodeLen_eq_of_edges ⟨0, by decide⟩
    (fun u v => adjBit (inducedCode6 c p) u.val v.val)
    (fun u v => adjBit c u.val v.val)
    (q.map toFin8) ((perm6Comp p q).map toFin8) 6
  intro i j hij hj6
  have hi6 : i < 6 := by omega
  have hqi : nthDef 0 q i < 6 := hltq _ (nthDef_mem_of_lt 0 q i (by rw [hq]; exact hi6))
  have hqj : nthDef 0 q j < 6 := hltq _ (nthDef_mem_of_lt 0 q j (by rw [hq]; exact hj6))
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 q i (by rw [hq]; exact hi6)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 q j (by rw [hq]; exact hj6)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 (perm6Comp p q) i (by rw [hcomp_len]; exact hi6)]
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 (perm6Comp p q) j (by rw [hcomp_len]; exact hj6)]
  have hci : nthDef 0 (perm6Comp p q) i = nthDef 0 p (nthDef 0 q i) := by
    rw [hpc]; exact nthDef_permuteList 0 p q i (by rw [hq]; exact hi6)
  have hcj : nthDef 0 (perm6Comp p q) j = nthDef 0 p (nthDef 0 q j) := by
    rw [hpc]; exact nthDef_permuteList 0 p q j (by rw [hq]; exact hj6)
  have hpqi : nthDef 0 p (nthDef 0 q i) < 6 := hltp _ (nthDef_mem_of_lt 0 p _ (by rw [hp]; exact hqi))
  have hpqj : nthDef 0 p (nthDef 0 q j) < 6 := hltp _ (nthDef_mem_of_lt 0 p _ (by rw [hp]; exact hqj))
  rw [hci, hcj, toFin8_val (by omega), toFin8_val (by omega), toFin8_val (by omega), toFin8_val (by omega)]
  rw [inducedCode6_eq_inducedCodeLen c p hp hltp]
  have hstep := adjBit_inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit c u.val v.val)
    (fun u => adjBit_irrefl c u.val) (fun u v => adjBit_symm c u.val v.val)
    (p.map toFin8) 6 (nthDef 0 q i) (nthDef 0 q j) hqi hqj
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p (nthDef 0 q i) (by rw [hp]; exact hqi)] at hstep
  rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p (nthDef 0 q j) (by rw [hp]; exact hqj)] at hstep
  rw [toFin8_val (by omega), toFin8_val (by omega)] at hstep
  exact hstep

def degHist6 (tc : Nat) : Nat :=
  (List.range 6).foldl (fun acc p => acc + 16 ^ degInTC 6 tc p) 0

private theorem foldl_add_nat_shift6 (xs : List Nat) :
    ∀ a : Nat, xs.foldl (fun acc x => acc + x) a = a + xs.foldl (fun acc x => acc + x) 0 := by
  induction xs with
  | nil => intro a; simp
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + x), ih x]
    omega

private theorem foldl_add_nat_perm6 :
    ∀ {xs ys : List Nat}, xs.Perm ys →
      xs.foldl (fun acc x => acc + x) 0 = ys.foldl (fun acc x => acc + x) 0
  | _, _, .nil => rfl
  | _, _, .cons x h => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat_shift6 _ x, foldl_add_nat_shift6 _ x, foldl_add_nat_perm6 h]
  | _, _, .swap z w l => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat_shift6 l (w + z), foldl_add_nat_shift6 l (z + w)]
    omega
  | _, _, .trans h1 h2 => (foldl_add_nat_perm6 h1).trans (foldl_add_nat_perm6 h2)

theorem degInTC_6_inducedCode6 (tc : Nat) (p : List Nat)
    (hp : p.length = 6) (hpn : p.Nodup) (hlt : ∀ x ∈ p, x < 6) (i : Nat) (hi : i < 6) :
    degInTC 6 (inducedCode6 tc p) i = degInTC 6 tc (nthDef 0 p i) := by
  have hp_perm : p.Perm (List.range 6) := by
    apply perm_of_nodup_subset_len p (List.range 6) hpn List.nodup_range (by simp [hp])
    intro x hx
    exact List.mem_range.mpr (hlt x hx)
  have h1 : ∀ (k tc0 u : Nat),
      (List.range k).foldl (fun acc q => if u != q && adjBit tc0 u q then acc + 1 else acc) 0 =
        ((List.range k).filter (adjBit tc0 u)).length := by
    intro k tc0 u
    rw [foldl_count_eq_filter_len, Nat.zero_add]
    congr 1
    induction (List.range k) with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.filter_cons]
      by_cases huq : u = q
      · subst huq; simp [adjBit_irrefl, ih]
      · simp [bne_iff_ne.mpr huq, ih]
  unfold degInTC
  rw [h1 6 (inducedCode6 tc p) i, h1 6 tc (nthDef 0 p i)]
  have heq_f : (List.range 6).filter (adjBit (inducedCode6 tc p) i) =
      (List.range 6).filter (fun q => adjBit tc (nthDef 0 p i) (nthDef 0 p q)) := by
    have hall : ∀ q ∈ List.range 6, adjBit (inducedCode6 tc p) i q = adjBit tc (nthDef 0 p i) (nthDef 0 p q) := by
      intro q hq
      have hq6 := List.mem_range.mp hq
      rw [inducedCode6_eq_inducedCodeLen tc p hp hlt]
      have hs := adjBit_inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val)
        (fun u => adjBit_irrefl tc u.val) (fun u v => adjBit_symm tc u.val v.val)
        (p.map toFin8) 6 i q hi hq6
      have hpi : nthDef 0 p i < 6 := hlt _ (nthDef_mem_of_lt 0 p i (by rw [hp]; exact hi))
      have hpq : nthDef 0 p q < 6 := hlt _ (nthDef_mem_of_lt 0 p q (by rw [hp]; exact hq6))
      rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p i (by rw [hp]; exact hi)] at hs
      rw [nthDef_map_lt toFin8 ⟨0, by decide⟩ 0 p q (by rw [hp]; exact hq6)] at hs
      rw [toFin8_val (by omega), toFin8_val (by omega)] at hs
      exact hs
    have hfilt : ∀ xs : List Nat,
        (∀ q ∈ xs, adjBit (inducedCode6 tc p) i q = adjBit tc (nthDef 0 p i) (nthDef 0 p q)) →
        xs.filter (adjBit (inducedCode6 tc p) i) =
          xs.filter (fun q => adjBit tc (nthDef 0 p i) (nthDef 0 p q)) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons q qs ih =>
        simp only [List.filter_cons, hxs q (by simp)]
        rw [ih (fun r hr => hxs r (by simp [hr]))]
    exact hfilt (List.range 6) hall
  rw [heq_f]
  have hmap_p : (List.range 6).map (nthDef 0 p) = p := by
    match p with
    | [p0, p1, p2, p3, p4, p5] => rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hp
  have hlen_f : ((List.range 6).filter (fun q => adjBit tc (nthDef 0 p i) (nthDef 0 p q))).length =
      (p.filter (adjBit tc (nthDef 0 p i))).length := by
    have hlen_map : ∀ xs : List Nat,
        (xs.filter (fun q => adjBit tc (nthDef 0 p i) (nthDef 0 p q))).length =
          ((xs.map (nthDef 0 p)).filter (adjBit tc (nthDef 0 p i))).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons q qs ih =>
        simp only [List.map_cons, List.filter_cons]
        cases h : adjBit tc (nthDef 0 p i) (nthDef 0 p q) <;> simp [ih]
    rw [hlen_map (List.range 6), hmap_p]
  rw [hlen_f, (hp_perm.filter (adjBit tc (nthDef 0 p i))).length_eq]

theorem degHist6_inducedCode6 (tc : Nat) (p : List Nat)
    (hp : p.length = 6) (hpn : p.Nodup) (hlt : ∀ x ∈ p, x < 6) :
    degHist6 (inducedCode6 tc p) = degHist6 tc := by
  have hp_perm : p.Perm (List.range 6) := by
    apply perm_of_nodup_subset_len p (List.range 6) hpn List.nodup_range (by simp [hp])
    intro x hx; exact List.mem_range.mpr (hlt x hx)
  have hfold_map : ∀ (xs : List Nat) (f : Nat → Nat),
      xs.foldl (fun acc x => acc + f x) 0 = (xs.map f).foldl (fun acc y => acc + y) 0 := by
    intro xs f
    have hgen : ∀ a : Nat, xs.foldl (fun acc x => acc + f x) a = (xs.map f).foldl (fun acc y => acc + y) a := by
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons]; exact ih (a + f x)
    exact hgen 0
  unfold degHist6
  rw [hfold_map (List.range 6) (fun i => 16 ^ degInTC 6 (inducedCode6 tc p) i),
      hfold_map (List.range 6) (fun p => 16 ^ degInTC 6 tc p)]
  have hcongr : (List.range 6).map (fun i => 16 ^ degInTC 6 (inducedCode6 tc p) i) =
      (List.range 6).map (fun i => 16 ^ degInTC 6 tc (nthDef 0 p i)) := by
    apply List.map_congr_left
    intro i hi
    rw [degInTC_6_inducedCode6 tc p hp hpn hlt i (List.mem_range.mp hi)]
  rw [hcongr]
  have hmap_p : (List.range 6).map (nthDef 0 p) = p := by
    match p with
    | [p0, p1, p2, p3, p4, p5] => rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hp
  have hcomp : (List.range 6).map (fun i => 16 ^ degInTC 6 tc (nthDef 0 p i)) =
      p.map (fun q => 16 ^ degInTC 6 tc q) := by
    rw [← hmap_p, List.map_map]; rfl
  rw [hcomp]
  exact foldl_add_nat_perm6 (hp_perm.map (fun q => 16 ^ degInTC 6 tc q))

private theorem bit6_check :
    [false, true].all (fun b0 => [false, true].all (fun b1 => [false, true].all (fun b2 =>
    [false, true].all (fun b3 => [false, true].all (fun b4 => [false, true].all (fun b5 =>
      let v := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
               (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
      ((v >>> 0 &&& 1 == 1) == b0) && ((v >>> 1 &&& 1 == 1) == b1) &&
      ((v >>> 2 &&& 1 == 1) == b2) && ((v >>> 3 &&& 1 == 1) == b3) &&
      ((v >>> 4 &&& 1 == 1) == b4) && ((v >>> 5 &&& 1 == 1) == b5))))))) = true := by
  decide

theorem extMask6Rev_lt_64 (g : Nat → Nat → Bool) (rev : List Nat) (u : Nat) :
    extMask6Rev g rev u < 64 := by
  unfold extMask6Rev
  split
  · split <;> split <;> split <;> split <;> split <;> split <;> omega
  · omega

theorem extMask6Rev_bit (g : Nat → Nat → Bool) (a0 a1 a2 a3 a4 a5 u i : Nat) (hi : i < 6) :
    (((extMask6Rev g [a5, a4, a3, a2, a1, a0] u >>> i) &&& 1) == 1) =
      g (nthDef 0 [a0, a1, a2, a3, a4, a5] i) u := by
  have hmem : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp bit6_check
      (g a0 u) (hmem _)) (g a1 u) (hmem _)) (g a2 u) (hmem _))
      (g a3 u) (hmem _)) (g a4 u) (hmem _)) (g a5 u) (hmem _)
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [extMask6Rev]
  rcases i with _ | _ | _ | _ | _ | _ | _
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
  · omega

theorem extMask6Rev_permute6 (g : Nat → Nat → Bool) (roots : List (Fin 8)) (hr : roots.length = 6)
    (r : List Nat) (hrl : r.length = 6) (hrlt : ∀ i ∈ r, i < 6) (u : Nat) :
    extMask6Rev g ((permuteList ⟨0, by decide⟩ roots r).reverse.map Fin.val) u =
      act6 r (extMask6Rev g (roots.reverse.map Fin.val) u) := by
  match roots, r with
  | [r0, r1, r2, r3, r4, r5], [i0, i1, i2, i3, i4, i5] =>
    simp only [permuteList, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    have hi0 : i0 < 6 := hrlt i0 (by simp)
    have hi1 : i1 < 6 := hrlt i1 (by simp)
    have hi2 : i2 < 6 := hrlt i2 (by simp)
    have hi3 : i3 < 6 := hrlt i3 (by simp)
    have hi4 : i4 < 6 := hrlt i4 (by simp)
    have hi5 : i5 < 6 := hrlt i5 (by simp)
    have hn : ∀ idx, idx < 6 →
        (nthDef ⟨0, by decide⟩ [r0, r1, r2, r3, r4, r5] idx).val =
          nthDef 0 [r0.val, r1.val, r2.val, r3.val, r4.val, r5.val] idx := by
      intro idx hi
      rcases idx with _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
    rw [hn i0 hi0, hn i1 hi1, hn i2 hi2, hn i3 hi3, hn i4 hi4, hn i5 hi5]
    unfold act6
    simp only [nthDef,
      extMask6Rev_bit g r0.val r1.val r2.val r3.val r4.val r5.val u i0 hi0,
      extMask6Rev_bit g r0.val r1.val r2.val r3.val r4.val r5.val u i1 hi1,
      extMask6Rev_bit g r0.val r1.val r2.val r3.val r4.val r5.val u i2 hi2,
      extMask6Rev_bit g r0.val r1.val r2.val r3.val r4.val r5.val u i3 hi3,
      extMask6Rev_bit g r0.val r1.val r2.val r3.val r4.val r5.val u i4 hi4,
      extMask6Rev_bit g r0.val r1.val r2.val r3.val r4.val r5.val u i5 hi5]
    rfl
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _ | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ =>
    simp at hr
  | _, [] | _, [_] | _, [_, _] | _, [_, _, _] | _, [_, _, _, _] | _, [_, _, _, _, _] | _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hrl

theorem inducedCodeLen_7_rev_eq (code : Nat) (rts : List (Fin 8)) (hrts : rts.length = 6)
    (y0 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) (rts ++ [y0]) 7 >>> 15 =
      extMask6Rev (gMatFn code) (rts.reverse.map Fin.val) y0.val := by
  match rts with
  | [r0, r1, r2, r3, r4, r5] =>
    simpa [List.reverse_cons, List.reverse_nil] using inducedCodeLen_7_shift15 code r0 r1 r2 r3 r4 r5 y0
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exfalso; simp at hrts
def tcs6List : List Nat := [0, 16384, 24576, 28672, 4608, 20992, 13056, 30720, 11008, 13184, 15232, 6816, 24580, 28676, 31744, 3840, 20224, 14208, 1184, 7840, 14912, 13248, 15296, 16320, 3440, 14164, 28684, 21004, 21036, 20236, 7672, 28673, 20993, 13057, 30721, 13185, 15233, 14209]

theorem tcs6_id_check :
    tcs6List.all (fun tc =>
      inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val) ((List.range 6).map toFin8) 6 == tc) = true := by
  decide

theorem tcs6_noniso_check :
    tcs6List.all (fun tc1 =>
      tcs6List.all (fun tc2 =>
        tc1 == tc2 || (degHist6 tc1 != degHist6 tc2) ||
        !(allPerms6.any (fun p => inducedCode6 tc1 p == tc2)))) = true := by
  decide

theorem litBs6VMAvg_meta_ok :
    litBs6VMAvg.all (fun (idx, reqs, _, _) =>
      10 ≤ idx && idx < 48 && (reqs == reqsForTC 6 (tcs6List[idx - 10]!))) = true := by
  decide

theorem tcs6List_inj_check :
    (List.range 38).all (fun i =>
      (List.range 38).all (fun j => (i == j) || (tcs6List[i]! != tcs6List[j]!))) = true := by
  decide

theorem litBs6VMAvg_reqs_list_eq :
    litBs6VMAvg.map (fun e => e.2.1) = tcs6List.map (reqsForTC 6) := by
  decide

theorem b6_single_eq (code : Nat) (sub : List (Fin 8)) (u v : Fin 8)
    (hsub_len : sub.length = 6) (hsub_nod : sub.Nodup)
    (tc : Nat) (qMat : QMat) (ft : NatTree) (vm : V64 (V64 Int)) (auts : List (List Nat))
    (htc_id : inducedCodeLen ⟨0, by decide⟩ (fun a b => adjBit tc a.val b.val) ((List.range 6).map toFin8) 6 = tc)
    (hauts_perm : auts.Perm (allPerms6.filter (fun p => inducedCode6 tc p == tc)))
    (hvm_eq : ∀ mu mv : Nat, mu < 64 → mv < 64 →
      V64.getNat (V64.getNat vm mu) mv =
        sumList auts (fun α => qGetSym qMat (ft.getD 0 (act6 α mu)) (ft.getD 0 (act6 α mv)))) :
    40000 * sumList allPerms6 (fun p =>
      if (inducedCode6 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) sub 6) p == tc) = true then
        let revRoots := (permuteList ⟨0, by decide⟩ sub p).reverse.map Fin.val
        qGetSym qMat (ft.getD 0 (extMask6Rev (gMatFn code) revRoots u.val))
                     (ft.getD 0 (extMask6Rev (gMatFn code) revRoots v.val))
      else 0) =
    match matchFirstRootRev (gMatFn code) (reqsForTC 6 tc) (subDegsNat (gMatFn code) (sub.map Fin.val)) [] 0 with
    | none => 0
    | some revRoots =>
      let qu := extMask6QR (gMatFn code) revRoots u.val
      let qv := extMask6QR (gMatFn code) revRoots v.val
      40000 * V64.getQR (V64.getQR vm qu.1 qu.2) qv.1 qv.2 := by
  let g := gMatFn code
  let z8 : Fin 8 := ⟨0, by decide⟩
  let csub := inducedCodeLen z8 (hostAdj8 code) sub 6
  cases hm : matchFirstRootRev g (reqsForTC 6 tc) (subDegsNat g (sub.map Fin.val)) [] 0 with
  | none =>
    have hnone : ∀ p ∈ allPerms6, (inducedCode6 csub p == tc) = false := by
      intro p hp
      cases hbeq : inducedCode6 csub p == tc
      · rfl
      · exfalso
        have hp_ok := allPerms6_mem_ok p hp
        have hic : inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p) 6 = tc := by
          rw [inducedCodeLen_permute6 code sub p hsub_len hp_ok.1 hp_ok.2.2]
          exact beq_iff_eq.mp hbeq
        have hperm_sub : (permuteList z8 sub p).Perm sub := by
          apply perm_of_nodup_subset_len
          · exact permuteList_nodup_of_nodup z8 sub hsub_nod p hp_ok.2.1 (fun i hi => by rw [hsub_len]; exact hp_ok.2.2 i hi)
          · exact hsub_nod
          · rw [permuteList_length, hp_ok.1, hsub_len]
          · intro x hx; rw [permuteList, List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
            exact nthDef_mem_of_lt z8 sub i (by rw [hsub_len]; exact hp_ok.2.2 i hi)
        have hms := matchSeq_complete code sub hsub_nod 6 tc (permuteList z8 sub p) hsub_len hperm_sub hic
        obtain ⟨ans, hans⟩ := matchFirstRootRev_complete g (reqsForTC 6 tc) (subDegsNat g (sub.map Fin.val)) []
          ((permuteList z8 sub p).map Fin.val) hms
        change matchFirstRootRev g (reqsForTC 6 tc) (subDegsNat g (sub.map Fin.val)) [] 0 = some ans at hans
        rw [hm] at hans
        contradiction
    have hcongr_zero : sumList allPerms6 (fun p =>
        if (inducedCode6 csub p == tc) = true then
          let revRoots := (permuteList z8 sub p).reverse.map Fin.val
          qGetSym qMat (ft.getD 0 (extMask6Rev g revRoots u.val)) (ft.getD 0 (extMask6Rev g revRoots v.val))
        else 0) = sumList allPerms6 (fun _ => 0) := by
      apply sumList_congr; intro p hp; simp [hnone p hp]
    dsimp only [csub, g, z8] at hcongr_zero
    rw [hcongr_zero, sumList_const, Int.mul_zero, Int.mul_zero]
  | some revRoots =>
    obtain ⟨chosen, hrev_eq, hms⟩ := matchFirstRootRev_sound g (reqsForTC 6 tc) (subDegsNat g (sub.map Fin.val)) [] revRoots hm
    have hsnd := matchSeq_sound code sub hsub_nod 6 tc chosen hsub_len htc_id (by decide) hms
    let roots := chosen.map toFin8
    have hroots_len : roots.length = 6 := by simp [roots, hsnd.1]
    have hroots_rev : revRoots = roots.reverse.map Fin.val := by
      rw [hrev_eq]
      simp only [List.append_nil, roots, List.map_reverse]
      congr 1
      clear hrev_eq hms hm
      have hmem_sub : ∀ x ∈ chosen, x < 8 := fun x hx => by
        have hm := hsnd.2.2.1.mem_iff.mp hx
        rw [List.mem_map] at hm; obtain ⟨w, _, rfl⟩ := hm; exact w.isLt
      have hmap_id : ∀ xs : List Nat, (∀ x ∈ xs, x < 8) → xs = (xs.map toFin8).map Fin.val := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, toFin8_val (hxs x (by simp))]
          congr 1
          exact ih (fun z hz => hxs z (by simp [hz]))
      exact hmap_id chosen hmem_sub
    have hfp := findPosList_spec z8 sub roots hsub_nod
      (nodup_map_on_priv toFin8 chosen hsnd.2.1 (fun a ha b hb heq => by
        have ha8 : a < 8 := by
          have hm := hsnd.2.2.1.mem_iff.mp ha
          rw [List.mem_map] at hm; obtain ⟨w, _, rfl⟩ := hm; exact w.isLt
        have hb8 : b < 8 := by
          have hm := hsnd.2.2.1.mem_iff.mp hb
          rw [List.mem_map] at hm; obtain ⟨w, _, rfl⟩ := hm; exact w.isLt
        rw [← toFin8_val ha8, ← toFin8_val hb8, heq]))
      (fun w hw => by
        rw [List.mem_map] at hw; obtain ⟨x, hx, rfl⟩ := hw
        have hm := hsnd.2.2.1.mem_iff.mp hx
        rw [List.mem_map] at hm; obtain ⟨v', hv', hvx⟩ := hm
        rw [← hvx, toFin8_finVal]; exact hv')
    let q0 := findPosList sub roots
    have hq0_in : q0 ∈ allPerms6 :=
      allPerms6_comp q0 (by rw [hfp.1, hroots_len]) hfp.2.1 (fun i hi => by rw [← hsub_len]; exact hfp.2.2.1 i hi)
    have hq0_ok := allPerms6_mem_ok q0 hq0_in
    have hq0_perm_roots : permuteList z8 sub q0 = roots := hfp.2.2.2
    have hq0_tc : inducedCode6 csub q0 = tc := by
      rw [← inducedCodeLen_permute6 code sub q0 hsub_len hq0_ok.1 hq0_ok.2.2, hq0_perm_roots]
      exact hsnd.2.2.2
    have hperm_all := allPerms6_comp_perm q0 hq0_in
    rw [← sumList_eq_of_perm hperm_all, sumList_map]
    have hcongr : sumList allPerms6 (fun r =>
        if (inducedCode6 csub (perm6Comp q0 r) == tc) = true then
          let revR := (permuteList z8 sub (perm6Comp q0 r)).reverse.map Fin.val
          qGetSym qMat (ft.getD 0 (extMask6Rev g revR u.val)) (ft.getD 0 (extMask6Rev g revR v.val))
        else 0) =
      sumList (allPerms6.filter (fun r => inducedCode6 tc r == tc)) (fun α =>
        qGetSym qMat (ft.getD 0 (act6 α (extMask6Rev g revRoots u.val)))
                     (ft.getD 0 (act6 α (extMask6Rev g revRoots v.val)))) := by
      rw [sumList_filter_priv]
      apply sumList_congr
      intro r hr
      have hr_ok := allPerms6_mem_ok r hr
      rw [← inducedCode6_comp csub q0 r hq0_ok.1 hr_ok.1 hq0_ok.2.2 hr_ok.2.2, hq0_tc]
      split
      · have hperm_comp : permuteList z8 sub (perm6Comp q0 r) = permuteList z8 roots r := by
          rw [← hq0_perm_roots]
          match r with
          | [r0, r1, r2, r3, r4, r5] =>
            change [nthDef z8 sub (nthDef 0 q0 r0), nthDef z8 sub (nthDef 0 q0 r1),
                    nthDef z8 sub (nthDef 0 q0 r2), nthDef z8 sub (nthDef 0 q0 r3),
                    nthDef z8 sub (nthDef 0 q0 r4), nthDef z8 sub (nthDef 0 q0 r5)] =
                   [nthDef z8 (permuteList z8 sub q0) r0, nthDef z8 (permuteList z8 sub q0) r1,
                    nthDef z8 (permuteList z8 sub q0) r2, nthDef z8 (permuteList z8 sub q0) r3,
                    nthDef z8 (permuteList z8 sub q0) r4, nthDef z8 (permuteList z8 sub q0) r5]
            have e0 := (nthDef_permuteList z8 sub q0 r0 (by rw [hq0_ok.1]; exact hr_ok.2.2 r0 (by simp))).symm
            have e1 := (nthDef_permuteList z8 sub q0 r1 (by rw [hq0_ok.1]; exact hr_ok.2.2 r1 (by simp))).symm
            have e2 := (nthDef_permuteList z8 sub q0 r2 (by rw [hq0_ok.1]; exact hr_ok.2.2 r2 (by simp))).symm
            have e3 := (nthDef_permuteList z8 sub q0 r3 (by rw [hq0_ok.1]; exact hr_ok.2.2 r3 (by simp))).symm
            have e4 := (nthDef_permuteList z8 sub q0 r4 (by rw [hq0_ok.1]; exact hr_ok.2.2 r4 (by simp))).symm
            have e5 := (nthDef_permuteList z8 sub q0 r5 (by rw [hq0_ok.1]; exact hr_ok.2.2 r5 (by simp))).symm
            rw [e0, e1, e2, e3, e4, e5]
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
            exfalso; simp at hr_ok
        dsimp only
        rw [hperm_comp, hroots_rev]
        rw [extMask6Rev_permute6 g roots hroots_len r hr_ok.1 hr_ok.2.2 u.val,
            extMask6Rev_permute6 g roots hroots_len r hr_ok.1 hr_ok.2.2 v.val]
      · rfl
    rw [hcongr, ← sumList_eq_of_perm hauts_perm]
    have hmu : extMask6Rev g revRoots u.val < 64 := extMask6Rev_lt_64 g revRoots u.val
    have hmv : extMask6Rev g revRoots v.val < 64 := extMask6Rev_lt_64 g revRoots v.val
    rw [← hvm_eq _ _ hmu hmv]
    have hrev_len6 : revRoots.length = 6 := by rw [hroots_rev, List.length_map, List.length_reverse, hroots_len]
    dsimp only [g]
    rw [v64_getQR_extMask6QR vm (gMatFn code) revRoots hrev_len6 u.val v.val]

theorem subsetsWithRem_6_perm_2 :
    (subsetsWithRem 6 (List.finRange 8)).Perm
      ((subsetsWithRem 2 (List.finRange 8)).map (fun (rem2, sub) => (sub, rem2))) := by
  apply perm_of_nodup_subset_len
  · have hb : ((subsetsWithRem 6 (List.finRange 8)).map (fun p => p.1.map Fin.val)).Nodup := by decide
    exact (by
      clear hb
      have hb2 : (subsetsWithRem 6 (List.finRange 8)).all (fun _ => true) = true := rfl
      have hnd : nodupBoolNat ((subsetsWithRem 6 (List.finRange 8)).map (fun p =>
          p.1.foldl (fun acc x => acc * 8 + x.val) 0)) = true := by decide
      exact nodup_of_map_nodup (fun p : List (Fin 8) × List (Fin 8) => p.1.foldl (fun acc x => acc * 8 + x.val) 0)
        _ (nodupBoolNat_sound _ hnd))
  · have hnd : nodupBoolNat (((subsetsWithRem 2 (List.finRange 8)).map (fun (rem2, sub) => (sub, rem2))).map
        (fun p => p.1.foldl (fun acc x => acc * 8 + x.val) 0)) = true := by decide
    exact nodup_of_map_nodup (fun p : List (Fin 8) × List (Fin 8) => p.1.foldl (fun acc x => acc * 8 + x.val) 0)
      _ (nodupBoolNat_sound _ hnd)
  · decide
  · intro x hx
    have hall : (subsetsWithRem 6 (List.finRange 8)).all (fun p =>
        ((subsetsWithRem 2 (List.finRange 8)).map (fun (rem2, sub) => (sub, rem2))).contains p) = true := by decide
    have h := List.all_eq_true.mp hall x hx
    simpa [List.contains_eq_mem] using h

theorem block6_sumS8_eq_vmTerm (code : Nat) (b : FastBlock) (qMat : QMat) (hq : BlockQValid b qMat)
    (hk : b.k = 6) (ha : b.a = 1) (hw : b.weight = 20000)
    (hinv : FamPermInv 6 1 b.typeCode b.fam)
    (ft : NatTree) (hfam : b.fam = fun cy => ft.getD 0 (cy >>> 15))
    (vm : V64 (V64 Int)) (auts : List (List Nat))
    (htc_id : inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit b.typeCode u.val v.val) ((List.range 6).map toFin8) 6 = b.typeCode)
    (hauts_perm : auts.Perm (allPerms6.filter (fun p => inducedCode6 b.typeCode p == b.typeCode)))
    (hvm_eq : ∀ mu mv : Nat, mu < 64 → mv < 64 →
      V64.getNat (V64.getNat vm mu) mv =
        sumList auts (fun α => qGetSym qMat (ft.getD 0 (act6 α mu)) (ft.getD 0 (act6 α mv)))) :
    sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) b.toBlockTerm8 (fun i => i)) =
      sumList stSub6 (fun (rem2N, subN) =>
        match rem2N with
        | [u, v] =>
          match matchFirstRootRev (gMatFn code) (reqsForTC 6 b.typeCode) (subDegsNat (gMatFn code) subN) [] 0 with
          | none => 0
          | some revRoots =>
            let qu := extMask6QR (gMatFn code) revRoots u
            let qv := extMask6QR (gMatFn code) revRoots v
            40000 * V64.getQR (V64.getQR vm qu.1 qu.2) qv.1 qv.2
        | _ => 0) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let g := gMatFn code
  have hka : b.k + 2 * b.a = 8 := by omega
  have hinv' : FamPermInv b.k b.a b.typeCode b.fam := by rw [hk, ha]; exact hinv
  rw [block_sumS8_eq_sumPermStep b qMat hq hka hinv' (hostAdj8 code) (hostAdj8_irrefl code) (hostAdj8_symm code)]
  rw [hk, ha, hw]
  have hmult : Int.ofNat (factNat 1 * factNat 1 * 20000) = 20000 := by decide
  rw [hmult]
  have hf_rem : ∀ (rts r1 r2 : List (Fin 8)), rts.length = 6 → rts.Nodup → r1.Nodup → r2.Nodup →
      r1.Perm r2 →
      (if (inducedCodeLen z8 (hostAdj8 code) rts 6 == b.typeCode) = true then
        sumList (subsetsWithRem 1 r1) (fun (y, rem2) =>
          sumList (subsetsWithRem 1 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (6 + 1)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (6 + 1)))))
      else 0) =
      (if (inducedCodeLen z8 (hostAdj8 code) rts 6 == b.typeCode) = true then
        sumList (subsetsWithRem 1 r2) (fun (y, rem2) =>
          sumList (subsetsWithRem 1 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (6 + 1)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (6 + 1)))))
      else 0) := by
    intro rts r1 r2 hrts_len _ hr1 hr2 hrp
    split
    · rename_i htc_eq
      have htc : inducedCodeLen z8 (hostAdj8 code) rts 6 = b.typeCode := beq_iff_eq.mp htc_eq
      let G (y z : List (Fin 8)) : Int :=
        if y.length = 1 ∧ z.length = 1 then
          qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (6 + 1)))
            (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (6 + 1)))
        else 0
      have hG_perm : ∀ y1 y2 z1 z2, y1.Perm y2 → z1.Perm z2 → G y1 z1 = G y2 z2 := by
        intro y1 y2 z1 z2 hy hz
        dsimp only [G]
        by_cases hy1 : y1.length = 1 <;> by_cases hz1 : z1.length = 1
        · have hy2 : y2.length = 1 := hy.length_eq.symm.trans hy1
          have hz2 : z2.length = 1 := hz.length_eq.symm.trans hz1
          simp only [hy1, hz1, hy2, hz2, and_self, ↓reduceIte]
          have hf1 := hinv (hostAdj8 code) rts y1 y2 (hostAdj8_irrefl code) (hostAdj8_symm code)
            hrts_len hy1 hy htc
          have hf2 := hinv (hostAdj8 code) rts z1 z2 (hostAdj8_irrefl code) (hostAdj8_symm code)
            hrts_len hz1 hz htc
          rw [hf1, hf2]
        · have hz2 : z2.length ≠ 1 := fun h => hz1 (hz.length_eq.trans h)
          simp [hz1, hz2]
        · have hy2 : y2.length ≠ 1 := fun h => hy1 (hy.length_eq.trans h)
          simp [hy1, hy2]
        · have hy2 : y2.length ≠ 1 := fun h => hy1 (hy.length_eq.trans h)
          simp [hy1, hy2]
      have hd1 := sumPermStep_double_subsets r1 hr1 1 G hG_perm
      have hd2 := sumPermStep_double_subsets r2 hr2 1 G hG_perm
      have hp_eq : sumPermStep r1 (1 + 1) [] (fun yz _ => G (yz.take 1) ((yz.drop 1).take 1)) =
          sumPermStep r2 (1 + 1) [] (fun yz _ => G (yz.take 1) ((yz.drop 1).take 1)) :=
        sumPermStep_perm_rem (1 + 1) r1 r2 [] _ hrp (fun _ _ _ _ => rfl)
      have hmul_eq : Int.ofNat (factNat 1 * factNat 1) *
            sumList (subsetsWithRem 1 r1) (fun (y, rem2) => sumList (subsetsWithRem 1 rem2) (fun (z, _) => G y z)) =
          Int.ofNat (factNat 1 * factNat 1) *
            sumList (subsetsWithRem 1 r2) (fun (y, rem2) => sumList (subsetsWithRem 1 rem2) (fun (z, _) => G y z)) := by
        rw [← hd1, ← hd2, hp_eq]
      have h1_mul : Int.ofNat (factNat 1 * factNat 1) = 1 := rfl
      rw [h1_mul, Int.one_mul, Int.one_mul] at hmul_eq
      have hG_s1 : sumList (subsetsWithRem 1 r1) (fun (y, rem2) => sumList (subsetsWithRem 1 rem2) (fun (z, _) => G y z)) =
          sumList (subsetsWithRem 1 r1) (fun (y, rem2) => sumList (subsetsWithRem 1 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (6 + 1)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (6 + 1))))) := by
        apply sumList_congr; intro yr hyr
        have hs1 := subsetsWithRem_spec 1 r1 hr1 yr hyr
        apply sumList_congr; intro zr hzr
        have hs2 := subsetsWithRem_spec 1 yr.2 hs1.2.1 zr hzr
        simp [G, hs1.1, hs2.1]
      have hG_s2 : sumList (subsetsWithRem 1 r2) (fun (y, rem2) => sumList (subsetsWithRem 1 rem2) (fun (z, _) => G y z)) =
          sumList (subsetsWithRem 1 r2) (fun (y, rem2) => sumList (subsetsWithRem 1 rem2) (fun (z, _) =>
            qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ y) (6 + 1)))
              (b.fam (inducedCodeLen z8 (hostAdj8 code) (rts ++ z) (6 + 1))))) := by
        apply sumList_congr; intro yr hyr
        have hs1 := subsetsWithRem_spec 1 r2 hr2 yr hyr
        apply sumList_congr; intro zr hzr
        have hs2 := subsetsWithRem_spec 1 yr.2 hs1.2.1 zr hzr
        simp [G, hs1.1, hs2.1]
      rw [← hG_s1, ← hG_s2, hmul_eq]
    · rfl
  rw [sumPermStep_eq_subsets_allPerms 6 (by decide) allPerms6 allPerms6_nodup allPerms6_len
        allPerms6_mem_ok allPerms6_comp _ hf_rem]
  rw [sumList_eq_of_perm subsetsWithRem_6_perm_2, sumList_map]
  rw [stSub6_eq_subsetsWithRem, sumList_map, ← sumList_smul]
  apply sumList_congr
  intro sr hsr
  rcases sr with ⟨rem2, sub⟩
  have hspec := subsetsWithRem_spec 2 (List.finRange 8) (List.nodup_finRange 8) (rem2, sub) hsr
  dsimp only at hspec
  have hsub_nod : sub.Nodup :=
    (List.nodup_append.mp (hspec.2.2.nodup_iff.mpr (List.nodup_finRange 8))).2.1
  have hsub_len : sub.length = 6 := by
    have hp := hspec.2.2.length_eq
    rw [List.length_append, hspec.1, List.length_finRange] at hp; omega
  match rem2 with
  | [u, v] =>
    dsimp only
    have hcongr_p : sumList allPerms6 (fun p =>
        if (inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p) 6 == b.typeCode) = true then
          sumList (subsetsWithRem 1 [u, v]) (fun (y, rem1) =>
            sumList (subsetsWithRem 1 rem1) (fun (z, _) =>
              qGetSym qMat (b.fam (inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p ++ y) (6 + 1)))
                (b.fam (inducedCodeLen z8 (hostAdj8 code) (permuteList z8 sub p ++ z) (6 + 1)))))
        else 0) =
      2 * sumList allPerms6 (fun p =>
        if (inducedCode6 (inducedCodeLen z8 (hostAdj8 code) sub 6) p == b.typeCode) = true then
          let revRoots := (permuteList z8 sub p).reverse.map Fin.val
          qGetSym qMat (ft.getD 0 (extMask6Rev g revRoots u.val))
                       (ft.getD 0 (extMask6Rev g revRoots v.val))
        else 0) := by
      rw [← sumList_smul]
      apply sumList_congr
      intro p hp
      have hp_ok := allPerms6_mem_ok p hp
      rw [inducedCodeLen_permute6 code sub p hsub_len hp_ok.1 hp_ok.2.2]
      split
      · have hrts_len : (permuteList z8 sub p).length = 6 := by simp [permuteList, hp_ok.1]
        have hs1 : subsetsWithRem 1 [u, v] = [([u], [v]), ([v], [u])] := rfl
        have hsu : subsetsWithRem 1 [v] = [([v], [])] := rfl
        have hsv : subsetsWithRem 1 [u] = [([u], [])] := rfl
        rw [hs1]
        simp only [sumList, hsu, hsv, Int.add_zero]
        rw [hfam]
        dsimp only
        rw [inducedCodeLen_7_rev_eq code (permuteList z8 sub p) hrts_len u,
            inducedCodeLen_7_rev_eq code (permuteList z8 sub p) hrts_len v,
            qGetSym_symm qMat (ft.getD 0 (extMask6Rev g _ v.val)) (ft.getD 0 (extMask6Rev g _ u.val))]
        dsimp only [g]
        omega
      · simp
    rw [hcongr_p, ← Int.mul_assoc]
    have h40 : (20000 : Int) * 2 = 40000 := rfl
    rw [h40]
    exact b6_single_eq code sub u v hsub_len hsub_nod b.typeCode qMat ft vm auts
      htc_id hauts_perm hvm_eq
  | [] | [_] | _ :: _ :: _ :: _ =>
    exfalso; simp at hspec

theorem matchFirstRootRev_b6_disjoint (code : Nat) (sub : List (Fin 8))
    (hsub_len : sub.length = 6) (hsub_nod : sub.Nodup)
    (tc1 tc2 : Nat) (htc1 : tc1 ∈ tcs6List) (htc2 : tc2 ∈ tcs6List) (hne : tc1 ≠ tc2)
    (rev1 rev2 : List Nat)
    (h1 : matchFirstRootRev (gMatFn code) (reqsForTC 6 tc1) (subDegsNat (gMatFn code) (sub.map Fin.val)) [] 0 = some rev1)
    (h2 : matchFirstRootRev (gMatFn code) (reqsForTC 6 tc2) (subDegsNat (gMatFn code) (sub.map Fin.val)) [] 0 = some rev2) :
    False := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let g := gMatFn code
  have hid1 : inducedCodeLen z8 (fun u v => adjBit tc1 u.val v.val) ((List.range 6).map toFin8) 6 = tc1 :=
    beq_iff_eq.mp (List.all_eq_true.mp tcs6_id_check tc1 htc1)
  have hid2 : inducedCodeLen z8 (fun u v => adjBit tc2 u.val v.val) ((List.range 6).map toFin8) 6 = tc2 :=
    beq_iff_eq.mp (List.all_eq_true.mp tcs6_id_check tc2 htc2)
  obtain ⟨c1, _, hms1⟩ := matchFirstRootRev_sound g (reqsForTC 6 tc1) (subDegsNat g (sub.map Fin.val)) [] rev1 h1
  obtain ⟨c2, _, hms2⟩ := matchFirstRootRev_sound g (reqsForTC 6 tc2) (subDegsNat g (sub.map Fin.val)) [] rev2 h2
  have hs1 := matchSeq_sound code sub hsub_nod 6 tc1 c1 hsub_len hid1 (by decide) hms1
  have hs2 := matchSeq_sound code sub hsub_nod 6 tc2 c2 hsub_len hid2 (by decide) hms2
  have hmem_sub8 : ∀ (xs : List Nat), xs.Perm (sub.map Fin.val) → ∀ x ∈ xs, x < 8 := by
    intro xs hperm x hx
    have hm := hperm.mem_iff.mp hx
    rw [List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm; exact u.isLt
  have hfp1 := findPosList_spec z8 sub (c1.map toFin8) hsub_nod
    (nodup_map_on_priv toFin8 c1 hs1.2.1 (fun a ha b hb heq => by
      rw [← toFin8_val (hmem_sub8 c1 hs1.2.2.1 a ha), ← toFin8_val (hmem_sub8 c1 hs1.2.2.1 b hb), heq]))
    (fun u hu => by
      rw [List.mem_map] at hu; obtain ⟨x, hx, rfl⟩ := hu
      have hm := hs1.2.2.1.mem_iff.mp hx; rw [List.mem_map] at hm; obtain ⟨v, hv, hvx⟩ := hm
      rw [← hvx, toFin8_finVal]; exact hv)
  have hfp2 := findPosList_spec z8 sub (c2.map toFin8) hsub_nod
    (nodup_map_on_priv toFin8 c2 hs2.2.1 (fun a ha b hb heq => by
      rw [← toFin8_val (hmem_sub8 c2 hs2.2.2.1 a ha), ← toFin8_val (hmem_sub8 c2 hs2.2.2.1 b hb), heq]))
    (fun u hu => by
      rw [List.mem_map] at hu; obtain ⟨x, hx, rfl⟩ := hu
      have hm := hs2.2.2.1.mem_iff.mp hx; rw [List.mem_map] at hm; obtain ⟨v, hv, hvx⟩ := hm
      rw [← hvx, toFin8_finVal]; exact hv)
  let q1 := findPosList sub (c1.map toFin8)
  let q2 := findPosList sub (c2.map toFin8)
  have hq1_in : q1 ∈ allPerms6 :=
    allPerms6_comp q1 (by rw [hfp1.1, List.length_map, hs1.1]) hfp1.2.1
      (fun i hi => by rw [← hsub_len]; exact hfp1.2.2.1 i hi)
  have hq2_in : q2 ∈ allPerms6 :=
    allPerms6_comp q2 (by rw [hfp2.1, List.length_map, hs2.1]) hfp2.2.1
      (fun i hi => by rw [← hsub_len]; exact hfp2.2.2.1 i hi)
  have hq1_ok := allPerms6_mem_ok q1 hq1_in
  have hq2_ok := allPerms6_mem_ok q2 hq2_in
  have hq1_tc : inducedCode6 (inducedCodeLen z8 (hostAdj8 code) sub 6) q1 = tc1 := by
    rw [← inducedCodeLen_permute6 code sub q1 hsub_len hq1_ok.1 hq1_ok.2.2, hfp1.2.2.2]
    exact hs1.2.2.2
  have hq2_tc : inducedCode6 (inducedCodeLen z8 (hostAdj8 code) sub 6) q2 = tc2 := by
    rw [← inducedCodeLen_permute6 code sub q2 hsub_len hq2_ok.1 hq2_ok.2.2, hfp2.2.2.2]
    exact hs2.2.2.2
  have hperm1 := allPerms6_comp_perm q1 hq1_in
  have hq2_mem : q2 ∈ allPerms6.map (perm6Comp q1) := hperm1.mem_iff.mpr hq2_in
  rw [List.mem_map] at hq2_mem
  obtain ⟨r, hr, hr_eq⟩ := hq2_mem
  have hr_ok := allPerms6_mem_ok r hr
  have htc12 : inducedCode6 tc1 r = tc2 := by
    rw [← hq1_tc, inducedCode6_comp _ q1 r hq1_ok.1 hr_ok.1 hq1_ok.2.2 hr_ok.2.2, hr_eq, hq2_tc]
  have hno := List.all_eq_true.mp (List.all_eq_true.mp tcs6_noniso_check tc1 htc1) tc2 htc2
  have hdh : degHist6 tc1 = degHist6 tc2 := by
    rw [← htc12]
    exact (degHist6_inducedCode6 tc1 r hr_ok.1 hr_ok.2.1 hr_ok.2.2).symm
  have hany : allPerms6.any (fun p => inducedCode6 tc1 p == tc2) = true :=
    List.any_eq_true.mpr ⟨r, hr, beq_iff_eq.mpr htc12⟩
  rw [beq_false_of_ne hne, hdh, bne_self_eq_false, hany] at hno
  cases hno

theorem evalB6Fast_go_eq_sumList (g : Nat → Nat → Bool) (u v : Nat) (sd : List (Nat × Nat))
    (xs : List (Nat × List (Nat × Nat) × Nat × V64 (V64 Int)))
    (hdisj : ∀ e1 ∈ xs, ∀ e2 ∈ xs, e1.1 ≠ e2.1 → ∀ rev1 rev2,
      matchFirstRootRev g e1.2.1 sd [] 0 = some rev1 →
      matchFirstRootRev g e2.2.1 sd [] 0 = some rev2 → False)
    (hnod : (xs.map Prod.fst).Nodup) :
    40000 * evalB6Fast.go g u v sd xs =
      sumList xs (fun (_, reqs, _, vm) =>
        match matchFirstRootRev g reqs sd [] 0 with
        | none => 0
        | some revRoots =>
          let qu := extMask6QR g revRoots u
          let qv := extMask6QR g revRoots v
          40000 * V64.getQR (V64.getQR vm qu.1 qu.2) qv.1 qv.2) := by
  induction xs with
  | nil => simp [evalB6Fast.go, sumList]
  | cons e rest ih =>
    rcases e with ⟨idx, reqs, tc_, vm⟩
    simp only [List.map_cons, List.nodup_cons] at hnod
    have hdisj_r : ∀ e1 ∈ rest, ∀ e2 ∈ rest, e1.1 ≠ e2.1 → ∀ rev1 rev2,
        matchFirstRootRev g e1.2.1 sd [] 0 = some rev1 →
        matchFirstRootRev g e2.2.1 sd [] 0 = some rev2 → False :=
      fun e1 he1 e2 he2 => hdisj e1 (by simp [he1]) e2 (by simp [he2])
    have ih' := ih hdisj_r hnod.2
    simp only [evalB6Fast.go, sumList]
    cases hm : matchFirstRootRev g reqs sd [] 0 with
    | none =>
      dsimp only
      rw [ih', Int.zero_add]
    | some revRoots =>
      dsimp only
      have hrest_zero : sumList rest (fun (_, reqs', _, vm') =>
          match matchFirstRootRev g reqs' sd [] 0 with
          | none => 0
          | some revRoots' =>
            let qu := extMask6QR g revRoots' u
            let qv := extMask6QR g revRoots' v
            40000 * V64.getQR (V64.getQR vm' qu.1 qu.2) qv.1 qv.2) = 0 := by
        have hz : ∀ y ∈ rest, (match y with
            | (_, reqs', _, vm') =>
              match matchFirstRootRev g reqs' sd [] 0 with
              | none => (0 : Int)
              | some revRoots' =>
                let qu := extMask6QR g revRoots' u
                let qv := extMask6QR g revRoots' v
                40000 * V64.getQR (V64.getQR vm' qu.1 qu.2) qv.1 qv.2) = 0 := by
          intro y hy
          rcases y with ⟨idx', reqs', tc', vm'⟩
          have hne : idx ≠ idx' := fun heq => hnod.1 (heq ▸ List.mem_map.mpr ⟨(idx', reqs', tc', vm'), hy, rfl⟩)
          cases hm' : matchFirstRootRev g reqs' sd [] 0 with
          | none => simp [hm']
          | some revRoots' =>
            exfalso
            exact hdisj (idx, reqs, tc_, vm) (by simp) (idx', reqs', tc', vm') (by simp [hy]) hne revRoots revRoots' hm hm'
        rw [sumList_congr hz, sumList_const, Int.mul_zero]
      rw [hrest_zero, Int.add_zero]
      rfl

theorem blocks_k6_sumS8_eq_evalB6Fast (code : Nat) :
    sumList (cert0253Blocks.drop 10)
      (fun b => sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π (hostAdj8 code)) b.toBlockTerm8 (fun i => i))) =
      evalB6Fast (gMatFn code) := by
  have hinv_b : ∀ i, i < cert0253Blocks.length →
      let b := cert0253Blocks[i]!
      b.k + 2 * b.a = 8 ∧ FamPermInv b.k b.a b.typeCode b.fam := by
    intro i hi
    have hmem : cert0253Blocks[i] ∈ cert0253Blocks := List.getElem_mem hi
    have hinv := (cert0253_fastInv).1 cert0253Blocks[i] hmem
    simpa [List.getElem!_eq_getElem?_getD, hi] using ⟨hinv.1, hinv.2.2⟩
  have hid : ∀ tc ∈ tcs6List,
      inducedCodeLen ⟨0, by decide⟩ (fun u v => adjBit tc u.val v.val) ((List.range 6).map toFin8) 6 = tc :=
    fun tc htc => beq_iff_eq.mp (List.all_eq_true.mp tcs6_id_check tc htc)
  have hb10 := block6_sumS8_eq_vmTerm code (cert0253Blocks[10]!) qMat_b_10 blockQValid_10 rfl rfl rfl
    (hinv_b 10 (by decide)).2 famTree_6_7_0 rfl vm6_b10_avg auts6_10 (hid 0 (by decide)) auts6_10_perm vm6_b10_avg_eq
  have hb11 := block6_sumS8_eq_vmTerm code (cert0253Blocks[11]!) qMat_b_11 blockQValid_11 rfl rfl rfl
    (hinv_b 11 (by decide)).2 famTree_6_7_16384 rfl vm6_b11_avg auts6_11 (hid 16384 (by decide)) auts6_11_perm vm6_b11_avg_eq
  have hb12 := block6_sumS8_eq_vmTerm code (cert0253Blocks[12]!) qMat_b_12 blockQValid_12 rfl rfl rfl
    (hinv_b 12 (by decide)).2 famTree_6_7_24576 rfl vm6_b12_avg auts6_12 (hid 24576 (by decide)) auts6_12_perm vm6_b12_avg_eq
  have hb13 := block6_sumS8_eq_vmTerm code (cert0253Blocks[13]!) qMat_b_13 blockQValid_13 rfl rfl rfl
    (hinv_b 13 (by decide)).2 famTree_6_7_28672 rfl vm6_b13_avg auts6_13 (hid 28672 (by decide)) auts6_13_perm vm6_b13_avg_eq
  have hb14 := block6_sumS8_eq_vmTerm code (cert0253Blocks[14]!) qMat_b_14 blockQValid_14 rfl rfl rfl
    (hinv_b 14 (by decide)).2 famTree_6_7_4608 rfl vm6_b14_avg auts6_14 (hid 4608 (by decide)) auts6_14_perm vm6_b14_avg_eq
  have hb15 := block6_sumS8_eq_vmTerm code (cert0253Blocks[15]!) qMat_b_15 blockQValid_15 rfl rfl rfl
    (hinv_b 15 (by decide)).2 famTree_6_7_20992 rfl vm6_b15_avg auts6_15 (hid 20992 (by decide)) auts6_15_perm vm6_b15_avg_eq
  have hb16 := block6_sumS8_eq_vmTerm code (cert0253Blocks[16]!) qMat_b_16 blockQValid_16 rfl rfl rfl
    (hinv_b 16 (by decide)).2 famTree_6_7_13056 rfl vm6_b16_avg auts6_16 (hid 13056 (by decide)) auts6_16_perm vm6_b16_avg_eq
  have hb17 := block6_sumS8_eq_vmTerm code (cert0253Blocks[17]!) qMat_b_17 blockQValid_17 rfl rfl rfl
    (hinv_b 17 (by decide)).2 famTree_6_7_30720 rfl vm6_b17_avg auts6_17 (hid 30720 (by decide)) auts6_17_perm vm6_b17_avg_eq
  have hb18 := block6_sumS8_eq_vmTerm code (cert0253Blocks[18]!) qMat_b_18 blockQValid_18 rfl rfl rfl
    (hinv_b 18 (by decide)).2 famTree_6_7_11008 rfl vm6_b18_avg auts6_18 (hid 11008 (by decide)) auts6_18_perm vm6_b18_avg_eq
  have hb19 := block6_sumS8_eq_vmTerm code (cert0253Blocks[19]!) qMat_b_19 blockQValid_19 rfl rfl rfl
    (hinv_b 19 (by decide)).2 famTree_6_7_13184 rfl vm6_b19_avg auts6_19 (hid 13184 (by decide)) auts6_19_perm vm6_b19_avg_eq
  have hb20 := block6_sumS8_eq_vmTerm code (cert0253Blocks[20]!) qMat_b_20 blockQValid_20 rfl rfl rfl
    (hinv_b 20 (by decide)).2 famTree_6_7_15232 rfl vm6_b20_avg auts6_20 (hid 15232 (by decide)) auts6_20_perm vm6_b20_avg_eq
  have hb21 := block6_sumS8_eq_vmTerm code (cert0253Blocks[21]!) qMat_b_21 blockQValid_21 rfl rfl rfl
    (hinv_b 21 (by decide)).2 famTree_6_7_6816 rfl vm6_b21_avg auts6_21 (hid 6816 (by decide)) auts6_21_perm vm6_b21_avg_eq
  have hb22 := block6_sumS8_eq_vmTerm code (cert0253Blocks[22]!) qMat_b_22 blockQValid_22 rfl rfl rfl
    (hinv_b 22 (by decide)).2 famTree_6_7_24580 rfl vm6_b22_avg auts6_22 (hid 24580 (by decide)) auts6_22_perm vm6_b22_avg_eq
  have hb23 := block6_sumS8_eq_vmTerm code (cert0253Blocks[23]!) qMat_b_23 blockQValid_23 rfl rfl rfl
    (hinv_b 23 (by decide)).2 famTree_6_7_28676 rfl vm6_b23_avg auts6_23 (hid 28676 (by decide)) auts6_23_perm vm6_b23_avg_eq
  have hb24 := block6_sumS8_eq_vmTerm code (cert0253Blocks[24]!) qMat_b_24 blockQValid_24 rfl rfl rfl
    (hinv_b 24 (by decide)).2 famTree_6_7_31744 rfl vm6_b24_avg auts6_24 (hid 31744 (by decide)) auts6_24_perm vm6_b24_avg_eq
  have hb25 := block6_sumS8_eq_vmTerm code (cert0253Blocks[25]!) qMat_b_25 blockQValid_25 rfl rfl rfl
    (hinv_b 25 (by decide)).2 famTree_6_7_3840 rfl vm6_b25_avg auts6_25 (hid 3840 (by decide)) auts6_25_perm vm6_b25_avg_eq
  have hb26 := block6_sumS8_eq_vmTerm code (cert0253Blocks[26]!) qMat_b_26 blockQValid_26 rfl rfl rfl
    (hinv_b 26 (by decide)).2 famTree_6_7_20224 rfl vm6_b26_avg auts6_26 (hid 20224 (by decide)) auts6_26_perm vm6_b26_avg_eq
  have hb27 := block6_sumS8_eq_vmTerm code (cert0253Blocks[27]!) qMat_b_27 blockQValid_27 rfl rfl rfl
    (hinv_b 27 (by decide)).2 famTree_6_7_14208 rfl vm6_b27_avg auts6_27 (hid 14208 (by decide)) auts6_27_perm vm6_b27_avg_eq
  have hb28 := block6_sumS8_eq_vmTerm code (cert0253Blocks[28]!) qMat_b_28 blockQValid_28 rfl rfl rfl
    (hinv_b 28 (by decide)).2 famTree_6_7_1184 rfl vm6_b28_avg auts6_28 (hid 1184 (by decide)) auts6_28_perm vm6_b28_avg_eq
  have hb29 := block6_sumS8_eq_vmTerm code (cert0253Blocks[29]!) qMat_b_29 blockQValid_29 rfl rfl rfl
    (hinv_b 29 (by decide)).2 famTree_6_7_7840 rfl vm6_b29_avg auts6_29 (hid 7840 (by decide)) auts6_29_perm vm6_b29_avg_eq
  have hb30 := block6_sumS8_eq_vmTerm code (cert0253Blocks[30]!) qMat_b_30 blockQValid_30 rfl rfl rfl
    (hinv_b 30 (by decide)).2 famTree_6_7_14912 rfl vm6_b30_avg auts6_30 (hid 14912 (by decide)) auts6_30_perm vm6_b30_avg_eq
  have hb31 := block6_sumS8_eq_vmTerm code (cert0253Blocks[31]!) qMat_b_31 blockQValid_31 rfl rfl rfl
    (hinv_b 31 (by decide)).2 famTree_6_7_13248 rfl vm6_b31_avg auts6_31 (hid 13248 (by decide)) auts6_31_perm vm6_b31_avg_eq
  have hb32 := block6_sumS8_eq_vmTerm code (cert0253Blocks[32]!) qMat_b_32 blockQValid_32 rfl rfl rfl
    (hinv_b 32 (by decide)).2 famTree_6_7_15296 rfl vm6_b32_avg auts6_32 (hid 15296 (by decide)) auts6_32_perm vm6_b32_avg_eq
  have hb33 := block6_sumS8_eq_vmTerm code (cert0253Blocks[33]!) qMat_b_33 blockQValid_33 rfl rfl rfl
    (hinv_b 33 (by decide)).2 famTree_6_7_16320 rfl vm6_b33_avg auts6_33 (hid 16320 (by decide)) auts6_33_perm vm6_b33_avg_eq
  have hb34 := block6_sumS8_eq_vmTerm code (cert0253Blocks[34]!) qMat_b_34 blockQValid_34 rfl rfl rfl
    (hinv_b 34 (by decide)).2 famTree_6_7_3440 rfl vm6_b34_avg auts6_34 (hid 3440 (by decide)) auts6_34_perm vm6_b34_avg_eq
  have hb35 := block6_sumS8_eq_vmTerm code (cert0253Blocks[35]!) qMat_b_35 blockQValid_35 rfl rfl rfl
    (hinv_b 35 (by decide)).2 famTree_6_7_14164 rfl vm6_b35_avg auts6_35 (hid 14164 (by decide)) auts6_35_perm vm6_b35_avg_eq
  have hb36 := block6_sumS8_eq_vmTerm code (cert0253Blocks[36]!) qMat_b_36 blockQValid_36 rfl rfl rfl
    (hinv_b 36 (by decide)).2 famTree_6_7_28684 rfl vm6_b36_avg auts6_36 (hid 28684 (by decide)) auts6_36_perm vm6_b36_avg_eq
  have hb37 := block6_sumS8_eq_vmTerm code (cert0253Blocks[37]!) qMat_b_37 blockQValid_37 rfl rfl rfl
    (hinv_b 37 (by decide)).2 famTree_6_7_21004 rfl vm6_b37_avg auts6_37 (hid 21004 (by decide)) auts6_37_perm vm6_b37_avg_eq
  have hb38 := block6_sumS8_eq_vmTerm code (cert0253Blocks[38]!) qMat_b_38 blockQValid_38 rfl rfl rfl
    (hinv_b 38 (by decide)).2 famTree_6_7_21036 rfl vm6_b38_avg auts6_38 (hid 21036 (by decide)) auts6_38_perm vm6_b38_avg_eq
  have hb39 := block6_sumS8_eq_vmTerm code (cert0253Blocks[39]!) qMat_b_39 blockQValid_39 rfl rfl rfl
    (hinv_b 39 (by decide)).2 famTree_6_7_20236 rfl vm6_b39_avg auts6_39 (hid 20236 (by decide)) auts6_39_perm vm6_b39_avg_eq
  have hb40 := block6_sumS8_eq_vmTerm code (cert0253Blocks[40]!) qMat_b_40 blockQValid_40 rfl rfl rfl
    (hinv_b 40 (by decide)).2 famTree_6_7_7672 rfl vm6_b40_avg auts6_40 (hid 7672 (by decide)) auts6_40_perm vm6_b40_avg_eq
  have hb41 := block6_sumS8_eq_vmTerm code (cert0253Blocks[41]!) qMat_b_41 blockQValid_41 rfl rfl rfl
    (hinv_b 41 (by decide)).2 famTree_6_7_28673 rfl vm6_b41_avg auts6_41 (hid 28673 (by decide)) auts6_41_perm vm6_b41_avg_eq
  have hb42 := block6_sumS8_eq_vmTerm code (cert0253Blocks[42]!) qMat_b_42 blockQValid_42 rfl rfl rfl
    (hinv_b 42 (by decide)).2 famTree_6_7_20993 rfl vm6_b42_avg auts6_42 (hid 20993 (by decide)) auts6_42_perm vm6_b42_avg_eq
  have hb43 := block6_sumS8_eq_vmTerm code (cert0253Blocks[43]!) qMat_b_43 blockQValid_43 rfl rfl rfl
    (hinv_b 43 (by decide)).2 famTree_6_7_13057 rfl vm6_b43_avg auts6_43 (hid 13057 (by decide)) auts6_43_perm vm6_b43_avg_eq
  have hb44 := block6_sumS8_eq_vmTerm code (cert0253Blocks[44]!) qMat_b_44 blockQValid_44 rfl rfl rfl
    (hinv_b 44 (by decide)).2 famTree_6_7_30721 rfl vm6_b44_avg auts6_44 (hid 30721 (by decide)) auts6_44_perm vm6_b44_avg_eq
  have hb45 := block6_sumS8_eq_vmTerm code (cert0253Blocks[45]!) qMat_b_45 blockQValid_45 rfl rfl rfl
    (hinv_b 45 (by decide)).2 famTree_6_7_13185 rfl vm6_b45_avg auts6_45 (hid 13185 (by decide)) auts6_45_perm vm6_b45_avg_eq
  have hb46 := block6_sumS8_eq_vmTerm code (cert0253Blocks[46]!) qMat_b_46 blockQValid_46 rfl rfl rfl
    (hinv_b 46 (by decide)).2 famTree_6_7_15233 rfl vm6_b46_avg auts6_46 (hid 15233 (by decide)) auts6_46_perm vm6_b46_avg_eq
  have hb47 := block6_sumS8_eq_vmTerm code (cert0253Blocks[47]!) qMat_b_47 blockQValid_47 rfl rfl rfl
    (hinv_b 47 (by decide)).2 famTree_6_7_14209 rfl vm6_b47_avg auts6_47 (hid 14209 (by decide)) auts6_47_perm vm6_b47_avg_eq
  have htc10 : cert0253Blocks[10]!.typeCode = 0 := rfl
  have htc11 : cert0253Blocks[11]!.typeCode = 16384 := rfl
  have htc12 : cert0253Blocks[12]!.typeCode = 24576 := rfl
  have htc13 : cert0253Blocks[13]!.typeCode = 28672 := rfl
  have htc14 : cert0253Blocks[14]!.typeCode = 4608 := rfl
  have htc15 : cert0253Blocks[15]!.typeCode = 20992 := rfl
  have htc16 : cert0253Blocks[16]!.typeCode = 13056 := rfl
  have htc17 : cert0253Blocks[17]!.typeCode = 30720 := rfl
  have htc18 : cert0253Blocks[18]!.typeCode = 11008 := rfl
  have htc19 : cert0253Blocks[19]!.typeCode = 13184 := rfl
  have htc20 : cert0253Blocks[20]!.typeCode = 15232 := rfl
  have htc21 : cert0253Blocks[21]!.typeCode = 6816 := rfl
  have htc22 : cert0253Blocks[22]!.typeCode = 24580 := rfl
  have htc23 : cert0253Blocks[23]!.typeCode = 28676 := rfl
  have htc24 : cert0253Blocks[24]!.typeCode = 31744 := rfl
  have htc25 : cert0253Blocks[25]!.typeCode = 3840 := rfl
  have htc26 : cert0253Blocks[26]!.typeCode = 20224 := rfl
  have htc27 : cert0253Blocks[27]!.typeCode = 14208 := rfl
  have htc28 : cert0253Blocks[28]!.typeCode = 1184 := rfl
  have htc29 : cert0253Blocks[29]!.typeCode = 7840 := rfl
  have htc30 : cert0253Blocks[30]!.typeCode = 14912 := rfl
  have htc31 : cert0253Blocks[31]!.typeCode = 13248 := rfl
  have htc32 : cert0253Blocks[32]!.typeCode = 15296 := rfl
  have htc33 : cert0253Blocks[33]!.typeCode = 16320 := rfl
  have htc34 : cert0253Blocks[34]!.typeCode = 3440 := rfl
  have htc35 : cert0253Blocks[35]!.typeCode = 14164 := rfl
  have htc36 : cert0253Blocks[36]!.typeCode = 28684 := rfl
  have htc37 : cert0253Blocks[37]!.typeCode = 21004 := rfl
  have htc38 : cert0253Blocks[38]!.typeCode = 21036 := rfl
  have htc39 : cert0253Blocks[39]!.typeCode = 20236 := rfl
  have htc40 : cert0253Blocks[40]!.typeCode = 7672 := rfl
  have htc41 : cert0253Blocks[41]!.typeCode = 28673 := rfl
  have htc42 : cert0253Blocks[42]!.typeCode = 20993 := rfl
  have htc43 : cert0253Blocks[43]!.typeCode = 13057 := rfl
  have htc44 : cert0253Blocks[44]!.typeCode = 30721 := rfl
  have htc45 : cert0253Blocks[45]!.typeCode = 13185 := rfl
  have htc46 : cert0253Blocks[46]!.typeCode = 15233 := rfl
  have htc47 : cert0253Blocks[47]!.typeCode = 14209 := rfl
  rw [htc10] at hb10
  rw [htc11] at hb11
  rw [htc12] at hb12
  rw [htc13] at hb13
  rw [htc14] at hb14
  rw [htc15] at hb15
  rw [htc16] at hb16
  rw [htc17] at hb17
  rw [htc18] at hb18
  rw [htc19] at hb19
  rw [htc20] at hb20
  rw [htc21] at hb21
  rw [htc22] at hb22
  rw [htc23] at hb23
  rw [htc24] at hb24
  rw [htc25] at hb25
  rw [htc26] at hb26
  rw [htc27] at hb27
  rw [htc28] at hb28
  rw [htc29] at hb29
  rw [htc30] at hb30
  rw [htc31] at hb31
  rw [htc32] at hb32
  rw [htc33] at hb33
  rw [htc34] at hb34
  rw [htc35] at hb35
  rw [htc36] at hb36
  rw [htc37] at hb37
  rw [htc38] at hb38
  rw [htc39] at hb39
  rw [htc40] at hb40
  rw [htc41] at hb41
  rw [htc42] at hb42
  rw [htc43] at hb43
  rw [htc44] at hb44
  rw [htc45] at hb45
  rw [htc46] at hb46
  rw [htc47] at hb47
  have hdrop10 : cert0253Blocks.drop 10 = [cert0253Blocks[10]!, cert0253Blocks[11]!, cert0253Blocks[12]!, cert0253Blocks[13]!, cert0253Blocks[14]!, cert0253Blocks[15]!, cert0253Blocks[16]!, cert0253Blocks[17]!, cert0253Blocks[18]!, cert0253Blocks[19]!, cert0253Blocks[20]!, cert0253Blocks[21]!, cert0253Blocks[22]!, cert0253Blocks[23]!, cert0253Blocks[24]!, cert0253Blocks[25]!, cert0253Blocks[26]!, cert0253Blocks[27]!, cert0253Blocks[28]!, cert0253Blocks[29]!, cert0253Blocks[30]!, cert0253Blocks[31]!, cert0253Blocks[32]!, cert0253Blocks[33]!, cert0253Blocks[34]!, cert0253Blocks[35]!, cert0253Blocks[36]!, cert0253Blocks[37]!, cert0253Blocks[38]!, cert0253Blocks[39]!, cert0253Blocks[40]!, cert0253Blocks[41]!, cert0253Blocks[42]!, cert0253Blocks[43]!, cert0253Blocks[44]!, cert0253Blocks[45]!, cert0253Blocks[46]!, cert0253Blocks[47]!] := rfl
  rw [hdrop10]
  simp only [sumList]
  rw [hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38, hb39, hb40, hb41, hb42, hb43, hb44, hb45, hb46, hb47]
  simp only [Int.add_zero]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  rw [← sumList_add]
  unfold evalB6Fast
  rw [← sumList_smul, stSub6_eq_subsetsWithRem, sumList_map, sumList_map]
  apply sumList_congr
  intro sr hsr
  rcases sr with ⟨rem2, sub⟩
  have hspec := subsetsWithRem_spec 2 (List.finRange 8) (List.nodup_finRange 8) (rem2, sub) hsr
  dsimp only at hspec
  have hsub_nod : sub.Nodup :=
    (List.nodup_append.mp (hspec.2.2.nodup_iff.mpr (List.nodup_finRange 8))).2.1
  have hsub_len : sub.length = 6 := by
    have hp := hspec.2.2.length_eq
    rw [List.length_append, hspec.1, List.length_finRange] at hp; omega
  match rem2 with
  | [u, v] =>
    dsimp only
    simp only [List.map_cons, List.map_nil]
    have hgo := evalB6Fast_go_eq_sumList (gMatFn code) u.val v.val (subDegsNat (gMatFn code) (sub.map Fin.val))
      litBs6VMAvg
      (fun e1 he1 e2 he2 hne rev1 rev2 m1 m2 => by
        have hm1 := List.all_eq_true.mp litBs6VMAvg_meta_ok e1 he1
        have hm2 := List.all_eq_true.mp litBs6VMAvg_meta_ok e2 he2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm1 hm2
        have h1_lt : e1.1 - 10 < 38 := by omega
        have h2_lt : e2.1 - 10 < 38 := by omega
        have htc1_mem : tcs6List[e1.1 - 10]! ∈ tcs6List := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1_lt]
          exact List.getElem_mem h1_lt
        have htc2_mem : tcs6List[e2.1 - 10]! ∈ tcs6List := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2_lt]
          exact List.getElem_mem h2_lt
        have hinj := List.all_eq_true.mp (List.all_eq_true.mp tcs6List_inj_check
          (e1.1 - 10) (List.mem_range.mpr h1_lt)) (e2.1 - 10) (List.mem_range.mpr h2_lt)
        have hidx_ne : e1.1 - 10 ≠ e2.1 - 10 := by omega
        simp only [Bool.or_eq_true, beq_iff_eq, hidx_ne, false_or, bne_iff_ne] at hinj
        rw [hm1.2] at m1; rw [hm2.2] at m2
        exact matchFirstRootRev_b6_disjoint code sub hsub_len hsub_nod
          (tcs6List[e1.1 - 10]!) (tcs6List[e2.1 - 10]!) htc1_mem htc2_mem hinj rev1 rev2 m1 m2)
      (by decide)
    rw [hgo]
    have hreqs_eq := litBs6VMAvg_reqs_list_eq
    simp only [litBs6VMAvg, tcs6List, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hreqs_eq
    rcases hreqs_eq with ⟨hr10, hr11, hr12, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31, hr32, hr33, hr34, hr35, hr36, hr37, hr38, hr39, hr40, hr41, hr42, hr43, hr44, hr45, hr46, hr47⟩
    simp only [litBs6VMAvg, sumList, Int.add_zero]
    rw [hr10, hr11, hr12, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31, hr32, hr33, hr34, hr35, hr36, hr37, hr38, hr39, hr40, hr41, hr42, hr43, hr44, hr45, hr46, hr47]

  | [] | [_] | _ :: _ :: _ :: _ =>
    exfalso; simp at hspec

end Erdos128
