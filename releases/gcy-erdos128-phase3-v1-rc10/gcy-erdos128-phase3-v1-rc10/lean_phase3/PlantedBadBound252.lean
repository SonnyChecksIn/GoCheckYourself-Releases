module

public import Erdos128.Phase3Wrapper

@[expose] public section

namespace PlantedBadBound252

open Erdos128

/-- Planted negative control: attempt to claim `252/10000` (`504 * n * n`) instead of the
    verified `253/10000` (`506 * n * n`) bound from `erdos_128_sparse_half_253_10000`.
    Must fail closed (`EXIT=1`). -/
theorem planted_bad_bound_252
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
        else acc) 0) ≤ 504 * n * n :=
  erdos_128_sparse_half_253_10000 n adj h_irrefl h_symm h_tf

end PlantedBadBound252
