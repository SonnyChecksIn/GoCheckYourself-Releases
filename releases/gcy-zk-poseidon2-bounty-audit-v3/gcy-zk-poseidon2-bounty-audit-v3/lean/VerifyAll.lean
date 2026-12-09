import Poseidon2Spec

open Poseidon2Spec

theorem babybear_d7_bijection :
    sboxBijectionValid pBabyBear 7 1725656503 = true := by
  decide

theorem koalabear_d3_bijection :
    sboxBijectionValid pKoalaBear 3 1420470955 = true := by
  decide

theorem goldilocks_d7_bijection :
    sboxBijectionValid pGoldilocks 7 10540996611094048183 = true := by
  decide

theorem bn254_d5_bijection :
    sboxBijectionValid pBN254 5 17510594297471420177797124596205820070838691520332827474958563349260646796493 = true := by
  decide

theorem all_sbox_cico_sound :
    sboxBijectionValid pBabyBear 7 1725656503 = true ∧
    sboxBijectionValid pKoalaBear 3 1420470955 = true ∧
    sboxBijectionValid pGoldilocks 7 10540996611094048183 = true ∧
    sboxBijectionValid pBN254 5 17510594297471420177797124596205820070838691520332827474958563349260646796493 = true ∧
    cicoDegreeAtLeast 7 21 (2 ^ 58) = true ∧
    cicoDegreeAtLeast 3 28 (2 ^ 44) = true ∧
    cicoDegreeAtLeast 7 30 (2 ^ 84) = true ∧
    cicoDegreeAtLeast 5 64 (2 ^ 148) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms Poseidon2Spec.mod_inv_implies_coprime
#print axioms babybear_d7_bijection
#print axioms bn254_d5_bijection
#print axioms all_sbox_cico_sound
