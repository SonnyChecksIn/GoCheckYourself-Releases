module

public import Erdos128.HostShard00
public import Erdos128.HostShard01
public import Erdos128.HostShard02
public import Erdos128.HostShard03
public import Erdos128.HostShard04
public import Erdos128.HostShard05
public import Erdos128.HostShard06
public import Erdos128.HostShard07
public import Erdos128.HostShard08
public import Erdos128.HostShard09
public import Erdos128.HostShard10
public import Erdos128.HostShard11
public import Erdos128.HostShard12
public import Erdos128.HostShard13
public import Erdos128.HostShard14
public import Erdos128.HostShard15
public import Erdos128.HostShard16
public import Erdos128.HostShard17
public import Erdos128.HostShard18
public import Erdos128.HostShard19
public import Erdos128.HostShard20
public import Erdos128.HostShard21
public import Erdos128.HostShard22
public import Erdos128.HostShard23
public import Erdos128.HostShard24
public import Erdos128.HostShard25
public import Erdos128.HostShard26
public import Erdos128.HostShard27
public import Erdos128.HostShard28
public import Erdos128.HostShard29
public import Erdos128.HostShard30
public import Erdos128.HostShard31
public import Erdos128.HostShard32
public import Erdos128.HostShard33
public import Erdos128.HostShard34
public import Erdos128.HostShard35
public import Erdos128.HostShard36
public import Erdos128.HostShard37
public import Erdos128.HostShard38
public import Erdos128.HostShard39
public import Erdos128.HostShard40

@[expose] public section

namespace Erdos128

/-!
# Phase 3 End-to-End Unconditional Discharge (`253/10000` Sparse-Half Bound)

Combines all 41 canonical-host shards (`HostShard00..40`, covering `0..409`) with
`cert0253_valid` and `Phase2Wrapper.erdos_128_sparse_half_253_10000_of_410_hosts`.
-/

theorem host410_all_neg :
    ∀ idx : Fin 410, hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  intro idx
  match hq : idx.val / 10 with
  | 0 => exact shard_00_neg idx (by omega) (by omega)
  | 1 => exact shard_01_neg idx (by omega) (by omega)
  | 2 => exact shard_02_neg idx (by omega) (by omega)
  | 3 => exact shard_03_neg idx (by omega) (by omega)
  | 4 => exact shard_04_neg idx (by omega) (by omega)
  | 5 => exact shard_05_neg idx (by omega) (by omega)
  | 6 => exact shard_06_neg idx (by omega) (by omega)
  | 7 => exact shard_07_neg idx (by omega) (by omega)
  | 8 => exact shard_08_neg idx (by omega) (by omega)
  | 9 => exact shard_09_neg idx (by omega) (by omega)
  | 10 => exact shard_10_neg idx (by omega) (by omega)
  | 11 => exact shard_11_neg idx (by omega) (by omega)
  | 12 => exact shard_12_neg idx (by omega) (by omega)
  | 13 => exact shard_13_neg idx (by omega) (by omega)
  | 14 => exact shard_14_neg idx (by omega) (by omega)
  | 15 => exact shard_15_neg idx (by omega) (by omega)
  | 16 => exact shard_16_neg idx (by omega) (by omega)
  | 17 => exact shard_17_neg idx (by omega) (by omega)
  | 18 => exact shard_18_neg idx (by omega) (by omega)
  | 19 => exact shard_19_neg idx (by omega) (by omega)
  | 20 => exact shard_20_neg idx (by omega) (by omega)
  | 21 => exact shard_21_neg idx (by omega) (by omega)
  | 22 => exact shard_22_neg idx (by omega) (by omega)
  | 23 => exact shard_23_neg idx (by omega) (by omega)
  | 24 => exact shard_24_neg idx (by omega) (by omega)
  | 25 => exact shard_25_neg idx (by omega) (by omega)
  | 26 => exact shard_26_neg idx (by omega) (by omega)
  | 27 => exact shard_27_neg idx (by omega) (by omega)
  | 28 => exact shard_28_neg idx (by omega) (by omega)
  | 29 => exact shard_29_neg idx (by omega) (by omega)
  | 30 => exact shard_30_neg idx (by omega) (by omega)
  | 31 => exact shard_31_neg idx (by omega) (by omega)
  | 32 => exact shard_32_neg idx (by omega) (by omega)
  | 33 => exact shard_33_neg idx (by omega) (by omega)
  | 34 => exact shard_34_neg idx (by omega) (by omega)
  | 35 => exact shard_35_neg idx (by omega) (by omega)
  | 36 => exact shard_36_neg idx (by omega) (by omega)
  | 37 => exact shard_37_neg idx (by omega) (by omega)
  | 38 => exact shard_38_neg idx (by omega) (by omega)
  | 39 => exact shard_39_neg idx (by omega) (by omega)
  | 40 => exact shard_40_neg idx (by omega) (by omega)
  | _ + 41 => exfalso; have hlt := idx.isLt; omega

theorem phase3_certificate_valid : Host410CertNegHyp cert0253 :=
  ⟨cert0253_valid, host410_all_neg⟩

theorem erdos_128_sparse_half_253_10000
    (n : Nat)
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ v : Fin n, adj v v = false)
    (h_symm : ∀ u v : Fin n, adj u v = adj v u)
    (h_tf : ∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) :
    ∃ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 ∧
      10000 * ((List.finRange n).foldl (fun acc u =>
        if S u then
          acc + (List.finRange n).countP (fun v => S v && adj u v)
        else acc) 0) ≤ 506 * n * n :=
  erdos_128_sparse_half_253_10000_of_410_hosts cert0253 phase3_certificate_valid
    n adj h_irrefl h_symm h_tf

end Erdos128
