module

public import Erdos128.HostIso
public import Erdos128.CensusStep0to5
public import Erdos128.CensusStep6
public import Erdos128.CensusStep7a
public import Erdos128.CensusStep7b
public import Erdos128.CensusStep7c
public import Erdos128.CensusStep7d

@[expose] public section

namespace Erdos128

/-!
# Complete `410`-Host Inductive Classification (`exists_iso_canonHost8`)

Chains `k = 0 → 1 → 2 → 3 → 4 → 5 → 6 → 7 → 8` (`1 → 1 → 2 → 3 → 7 → 14 → 38 → 107 → 410`)
using `stepLevel` and the kernel-checked `stepTree*` tables.
-/

def stepLookup7 (i mask : Nat) : Option Nat :=
  if i < 27 then stepTree7a.get? i mask
  else if i < 54 then stepTree7b.get? i mask
  else if i < 81 then stepTree7c.get? i mask
  else stepTree7d.get? i mask

theorem step7_valid_all :
    ∀ i, i < 107 → ∀ mask, mask < 1 <<< 7 →
      maskIndep 7 (canonCodes7.getD 0 i) mask = true →
      ∃ packed, stepLookup7 i mask = some packed ∧
        checkStepEntry 7 410 canonCodes8 (canonCodes7.getD 0 i) mask packed = true := by
  intro i hi mask hmask hind
  by_cases h27 : i < 27
  · have heq : stepLookup7 i mask = stepTree7a.get? i mask := by simp [stepLookup7, h27]
    rw [heq]
    exact step7a_valid_all i (by omega) h27 mask hmask hind
  · by_cases h54 : i < 54
    · have heq : stepLookup7 i mask = stepTree7b.get? i mask := by simp [stepLookup7, h27, h54]
      rw [heq]
      exact checkStepRange_sound 7 27 54 410 canonCodes7 canonCodes8 stepTree7b step7b_valid i (by omega) h54 mask hmask hind
    · by_cases h81 : i < 81
      · have heq : stepLookup7 i mask = stepTree7c.get? i mask := by simp [stepLookup7, h27, h54, h81]
        rw [heq]
        exact checkStepRange_sound 7 54 81 410 canonCodes7 canonCodes8 stepTree7c step7c_valid i (by omega) h81 mask hmask hind
      · have heq : stepLookup7 i mask = stepTree7d.get? i mask := by simp [stepLookup7, h27, h54, h81]
        rw [heq]
        exact checkStepRange_sound 7 81 107 410 canonCodes7 canonCodes8 stepTree7d step7d_valid i (by omega) hi mask hmask hind

theorem exists_iso_canonHost8
    (g8 : Fin 8 → Fin 8 → Bool)
    (h_irrefl : IsIrrefl 8 g8) (h_symm : IsSymm 8 g8) (h_tf : IsTriFree 8 g8) :
    ∃ (idx : Fin 410) (σ : Fin 8 → Fin 8),
      IsPerm8 σ ∧ ∀ a b : Fin 8, g8 a b = hostAdj8 (canonHost8 idx) (σ a) (σ b) := by
  have h0 : LevelIso 0 g8 (canonCodes0.getD 0 0) (fun a => a) :=
    ⟨fun _ h => by omega, fun _ _ h => by omega, fun _ h => by omega, fun _ _ h => by omega⟩
  obtain ⟨i1, π1, hi1, h1⟩ := stepLevel 0 (by decide) 1 1 canonCodes0 canonCodes1 stepTree0.get?
    (fun i hi => checkStepRange_sound 0 0 1 1 canonCodes0 canonCodes1 stepTree0 step0_valid i (by omega) hi)
    g8 h_irrefl h_symm h_tf 0 (by decide) (fun a => a) h0
  obtain ⟨i2, π2, hi2, h2⟩ := stepLevel 1 (by decide) 1 2 canonCodes1 canonCodes2 stepTree1.get?
    (fun i hi => checkStepRange_sound 1 0 1 2 canonCodes1 canonCodes2 stepTree1 step1_valid i (by omega) hi)
    g8 h_irrefl h_symm h_tf i1 hi1 π1 h1
  obtain ⟨i3, π3, hi3, h3⟩ := stepLevel 2 (by decide) 2 3 canonCodes2 canonCodes3 stepTree2.get?
    (fun i hi => checkStepRange_sound 2 0 2 3 canonCodes2 canonCodes3 stepTree2 step2_valid i (by omega) hi)
    g8 h_irrefl h_symm h_tf i2 hi2 π2 h2
  obtain ⟨i4, π4, hi4, h4⟩ := stepLevel 3 (by decide) 3 7 canonCodes3 canonCodes4 stepTree3.get?
    (fun i hi => checkStepRange_sound 3 0 3 7 canonCodes3 canonCodes4 stepTree3 step3_valid i (by omega) hi)
    g8 h_irrefl h_symm h_tf i3 hi3 π3 h3
  obtain ⟨i5, π5, hi5, h5⟩ := stepLevel 4 (by decide) 7 14 canonCodes4 canonCodes5 stepTree4.get?
    (fun i hi => checkStepRange_sound 4 0 7 14 canonCodes4 canonCodes5 stepTree4 step4_valid i (by omega) hi)
    g8 h_irrefl h_symm h_tf i4 hi4 π4 h4
  obtain ⟨i6, π6, hi6, h6⟩ := stepLevel 5 (by decide) 14 38 canonCodes5 canonCodes6 stepTree5.get?
    (fun i hi => checkStepRange_sound 5 0 14 38 canonCodes5 canonCodes6 stepTree5 step5_valid i (by omega) hi)
    g8 h_irrefl h_symm h_tf i5 hi5 π5 h5
  obtain ⟨i7, π7, hi7, h7⟩ := stepLevel 6 (by decide) 38 107 canonCodes6 canonCodes7 stepTree6.get?
    (fun i hi => checkStepRange_sound 6 0 38 107 canonCodes6 canonCodes7 stepTree6 step6_valid i (by omega) hi)
    g8 h_irrefl h_symm h_tf i6 hi6 π6 h6
  obtain ⟨i8, π8, hi8, h8⟩ := stepLevel 7 (by decide) 107 410 canonCodes7 canonCodes8 stepLookup7
    step7_valid_all g8 h_irrefl h_symm h_tf i7 hi7 π7 h7
  refine ⟨⟨i8, hi8⟩, π8, ⟨fun a b hab => (h8.2.1 a b a.isLt b.isLt).mp hab, fun b => ?_⟩, ?_⟩
  · obtain ⟨a, _, ha⟩ := h8.2.2.1 b b.isLt
    exact ⟨a, ha⟩
  · intro a b
    exact h8.2.2.2 a b a.isLt b.isLt

end Erdos128

end
