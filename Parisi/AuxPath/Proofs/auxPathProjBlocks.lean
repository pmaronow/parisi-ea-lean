module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

theorem auxPath_blocks_point (i k : ℕ) (c : ℝ) :
    (c * ((if i + 1 = k then (1:ℝ) else 0) - (if i + 1 = k + 1 then (1:ℝ) else 0))) ^ 2
      = c ^ 2 * (if i + 1 = k then (1:ℝ) else 0) + c ^ 2 * (if i + 1 = k + 1 then (1:ℝ) else 0) := by
  split_ifs with h1 h2 <;> first | (exfalso; omega) | ring

theorem auxPath_blocks_sumA (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i : Fin n, (if i.val + 1 = k then (1:ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single_of_mem (⟨k - 1, by omega⟩ : Fin n) (Finset.mem_univ _)]
  · simp [show k - 1 + 1 = k by omega]
  · intro b _ hb
    show (if b.val + 1 = k then (1:ℝ) else 0) = 0
    split_ifs with h
    · exact absurd (Fin.ext (by show b.val = k - 1; omega)) hb
    · rfl

theorem auxPath_blocks_sumB (n k : ℕ) (hk : k ≤ n) :
    ∑ i : Fin n, (if i.val + 1 = k + 1 then (1:ℝ) else 0) = if k < n then 1 else 0 := by
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem (⟨k, hkn⟩ : Fin n) (Finset.mem_univ _)]
    · simp
    · intro b _ hb
      show (if b.val + 1 = k + 1 then (1:ℝ) else 0) = 0
      split_ifs with h
      · exact absurd (Fin.ext (by show b.val = k; omega)) hb
      · rfl
  · simp only [hkn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    show (if i.val + 1 = k + 1 then (1:ℝ) else 0) = 0
    split_ifs with h
    · exfalso; omega
    · rfl

theorem auxPath_blocks_gen (n : ℕ) (T : Type) [Fintype T] (f : T → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i : Fin n, ∑ y : T,
        (f y * ((if i.val + 1 = k then (1:ℝ) else 0) - (if i.val + 1 = k + 1 then (1:ℝ) else 0))) ^ 2
      = (if k < n then (2:ℝ) else 1) * ∑ y, f y ^ 2 := by
  have step : ∀ i : Fin n, ∑ y : T,
      (f y * ((if i.val + 1 = k then (1:ℝ) else 0) - (if i.val + 1 = k + 1 then (1:ℝ) else 0))) ^ 2
      = (∑ y, f y ^ 2) * (if i.val + 1 = k then (1:ℝ) else 0)
        + (∑ y, f y ^ 2) * (if i.val + 1 = k + 1 then (1:ℝ) else 0) := by
    intro i
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    exact auxPath_blocks_point i.val k (f y)
  simp only [step]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    auxPath_blocks_sumA n k hk1 hkn, auxPath_blocks_sumB n k hkn]
  split_ifs <;> ring

public theorem auxPathProjBlocks : Parisi.auxPathProjBlocksStatement := by
  unfold Parisi.auxPathProjBlocksStatement
  intro d L k hk x
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  unfold Parisi.Local.sqNorm Parisi.auxPathProjCoeff Parisi.Spatial.sizeSq
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add]
  exact auxPath_blocks_gen (Parisi.Spatial.depth d) (Parisi.Torus d L)
    (Parisi.Spatial.centered d L x) k hk1 hkn

end Parisi.AuxPath.Proofs
