import P02Classification
import P03Prelaunch

/- Sonny. Reuse four-term detection to repair each five-column kernel. -/
namespace P03
open scoped BigOperators Matrix

abbrev Support5 := Fin 5 → Fin 10
def block5 (s : Support5) : Matrix (Fin 5) (Fin 5) ℤ :=
  fun r j => entry (P02.points r) (s j)

def supportValue {K : Type*} [Field K] (s : Support5) (v : Fin 5 → K) (z : Point) : K :=
  ∑ i, v i * (entry z (s i) : K)

theorem hits_of_support_kernels {K : Type*} [Field K] {n : ℕ} (points : Fin n → Point)
    (hk : ∀ s : Support5, StrictMono s → ∀ v : Fin 5 → K,
      (∀ r, supportValue s v (points r) = 0) → v = 0) : Hits points K := by
  classical
  intro a ha hz
  let S : Finset (Fin 10) := Finset.univ.filter fun j => a j ≠ 0
  have hS : S.card ≤ 5 := ha
  obtain ⟨T, hST, _, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) hS (show 5 ≤ (Finset.univ : Finset (Fin 10)).card by decide)
  let s : Support5 := T.orderEmbOfFin hT
  have hs : StrictMono s := (T.orderEmbOfFin hT).strictMono
  have outside : ∀ j ∉ T, a j = 0 := by
    intro j hj
    by_contra h
    exact hj (hST (by simp [S, h]))
  have hv : ∀ r, supportValue s (fun i => a (s i)) (points r) = 0 := by
    intro r
    have hsum : (∑ i : Fin 5, (entry (points r) (s i) : K) * a (s i)) =
        ∑ j : Fin 10, (entry (points r) j : K) * a j := by
      calc
        _ = ∑ j ∈ T, (entry (points r) j : K) * a j := by
          rw [← Finset.image_orderEmbOfFin_univ T hT, Finset.sum_image]
          exact fun _ _ _ _ h => hs.injective h
        _ = _ := Finset.sum_subset (Finset.subset_univ T) (by
          intro j _ hj
          simp [outside j hj])
    have hr := hz r
    have he : value a ((points r).1 : K) ((points r).2 : K) =
        ∑ j : Fin 10, (entry (points r) j : K) * a j := by
      simp [value, P02.value, entry_cast, mul_assoc, mul_comm, mul_left_comm]
    rw [he, ← hsum] at hr
    simpa [supportValue, mul_comm] using hr
  have hv0 := hk s hs _ hv
  funext j
  by_cases hj : j ∈ T
  · obtain ⟨i, hi⟩ := (T.orderIsoOfFin hT).surjective ⟨j, hj⟩
    have hij : s i = j := congrArg Subtype.val hi
    simpa [hij] using congrFun hv0 i
  · exact outside j hj

theorem repair_kernel {K : Type*} [Field K] (s : Support5) (hs : Function.Injective s)
    (h4 : P02.Hits K) (q v : Fin 5 → K) (z : Point)
    (hq0 : q 0 ≠ 0)
    (hq : ∀ r, supportValue s q (P02.points r) = 0)
    (hqz : supportValue s q z ≠ 0)
    (hv : ∀ r, supportValue s v (P02.points r) = 0)
    (hvz : supportValue s v z = 0) : v = 0 := by
  let t : K := v 0 / q 0
  have he0 : v 0 = t * q 0 := by simp [t, hq0]
  let s4 : Fin 4 → Fin 10 := fun i => s i.succ
  let d : Fin 4 → K := fun i => v i.succ - t * q i.succ
  have hs4 : Function.Injective s4 := hs.comp (Fin.succ_injective 4)
  have hd : embedCoeffs s4 d = 0 := by
    apply h4 _ (embedCoeffs_sparse s4 d)
    intro r
    change value (embedCoeffs s4 d) ((P02.points r).1 : K) ((P02.points r).2 : K) = 0
    rw [value_embedCoeffs]
    have hdiff : supportValue s v (P02.points r) - t * supportValue s q (P02.points r) = 0 := by
      rw [hv r, hq r]; ring
    have hsum : supportValue s v (P02.points r) - t * supportValue s q (P02.points r) =
        ∑ i : Fin 4, (v i.succ - t * q i.succ) * (entry (P02.points r) (s i.succ) : K) := by
      simp only [supportValue, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rw [he0]
      ring
    rw [hsum] at hdiff
    simpa [s4, d, entry_cast, mul_assoc] using hdiff
  have hall : ∀ i : Fin 5, v i = t * q i := by
    intro i
    refine Fin.cases he0 (fun j => ?_) i
    have h := congrFun hd (s4 j)
    rw [embedCoeffs_apply s4 hs4] at h
    exact sub_eq_zero.mp h
  have ht : t = 0 := by
    have hz : supportValue s v z = t * supportValue s q z := by
      simp [supportValue, hall, Finset.mul_sum, mul_assoc]
    rw [hvz] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_right hqz
  funext i
  simp [hall i, ht]

structure BaseCertificate where
  support : Support5
  inverse : Matrix (Fin 5) (Fin 5) ℤ
  scalar : ℤ
  kernel0 : Fin 5 → ℤ
  kernel17 : Fin 5 → ℤ
  kernel19 : Fin 5 → ℤ

def kernelFor (c : BaseCertificate) (p : ℕ) : Fin 5 → ℤ :=
  if p = 0 then c.kernel0 else if p = 17 then c.kernel17 else c.kernel19

def BaseValid (c : BaseCertificate) : Prop :=
  c.inverse * block5 c.support = c.scalar • (1 : Matrix (Fin 5) (Fin 5) ℤ)

def KernelValid (c : BaseCertificate) (p : ℕ) : Prop :=
  (p : ℤ) ∣ c.scalar →
    ¬ (p : ℤ) ∣ kernelFor c p 0 ∧
    ∀ r : Fin 5, (p : ℤ) ∣ ∑ i, kernelFor c p i * entry (P02.points r) (c.support i)

def PointGood (c : BaseCertificate) (p : ℕ) (z : Point) : Prop :=
  ¬ (p : ℤ) ∣ c.scalar ∨
    ¬ (p : ℤ) ∣ ∑ i, kernelFor c p i * entry z (c.support i)

theorem base_certificate_sound {K : Type*} [Field K] (c : BaseCertificate)
    (hc : BaseValid c) (hs : (c.scalar : K) ≠ 0) (v : Fin 5 → K)
    (hv : ∀ r, supportValue c.support v (P02.points r) = 0) : v = 0 := by
  have hi : c.inverse.map (Int.castRingHom K) * (block5 c.support).map (Int.castRingHom K)
      = (c.scalar : K) • (1 : Matrix (Fin 5) (Fin 5) K) := by
    ext i j
    have h := congrArg (Int.castRingHom K) (congrFun (congrFun hc i) j)
    simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] using h
  have hz : ((block5 c.support).map (Int.castRingHom K)).mulVec v = 0 := by
    funext r
    simpa [supportValue, block5, Matrix.mulVec, dotProduct, mul_comm] using hv r
  have h := congrArg (Matrix.mulVec (c.inverse.map (Int.castRingHom K))) hz
  rw [Matrix.mulVec_mulVec, hi, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  funext i
  have hz : (c.scalar : K) * v i = 0 := by simpa using congrFun h i
  exact (mul_eq_zero.mp hz).resolve_left hs

theorem repaired_certificate_sound {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (h4 : P02.Hits K) (c : BaseCertificate) (hs : Function.Injective c.support)
    (hc : BaseValid c) (hk : KernelValid c p) (z : Point) (hg : PointGood c p z)
    (v : Fin 5 → K) (hv : ∀ r, supportValue c.support v (P02.points r) = 0)
    (hvz : supportValue c.support v z = 0) : v = 0 := by
  by_cases hd : (p : ℤ) ∣ c.scalar
  · have hker := hk hd
    have hq0 : ((kernelFor c p 0 : ℤ) : K) ≠ 0 := by
      exact (CharP.intCast_eq_zero_iff K p _).not.mpr hker.1
    have hq : ∀ r, supportValue c.support (fun i => (kernelFor c p i : K)) (P02.points r) = 0 := by
      intro r
      have he := (CharP.intCast_eq_zero_iff K p _).mpr (hker.2 r)
      simpa [supportValue] using he
    have hqz : supportValue c.support (fun i => (kernelFor c p i : K)) z ≠ 0 := by
      have hn := hg.resolve_left (not_not_intro hd)
      have he := (CharP.intCast_eq_zero_iff K p _).not.mpr hn
      simpa [supportValue] using he
    exact repair_kernel c.support hs h4 _ v z hq0 hq hqz hv hvz
  · apply base_certificate_sound c hc _ v hv
    exact (CharP.intCast_eq_zero_iff K p _).not.mpr hd

#print axioms repair_kernel
#print axioms repaired_certificate_sound
end P03
