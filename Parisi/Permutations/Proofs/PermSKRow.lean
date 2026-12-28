module
public import Parisi.Permutations.Statements.Upper

namespace Parisi.Permutations.Proofs

private lemma sk_mul_le_max (δ x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    δ * x ≤ max δ 0 := by
  rcases le_total 0 δ with hδ | hδ
  · exact le_trans (mul_le_of_le_one_right hδ hx1) (le_max_left δ 0)
  · have h0 : δ * x ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.mpr hδ) hx0]
    exact le_trans h0 (le_max_right δ 0)

public theorem PermSKRow : Parisi.PermSKRowStatement := by
  intro V _ _ A Q c hA hc hQ i
  have hdiag : ∀ x, A x x = 0 := hA.2.2
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hN : 1 ≤ Fintype.card V := hpos
  have hself : permSlope (skK V) A Q i i = 0 := by
    simp [permSlope, skK, hdiag i]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      permSlope (skK V) A Q i j ≤ max (c - 1 / (Fintype.card V : ℝ)) 0 := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hAij : A i j = c := hc i j (Ne.symm hji)
    have hK : skK V i j = 1 / (Fintype.card V : ℝ) := by
      simp [skK, Ne.symm hji, one_div]
    unfold permSlope
    rw [hAij, hK]
    exact sk_mul_le_max (c - 1 / (Fintype.card V : ℝ)) (1 - Q i j)
      (by linarith [(hQ i j).2]) (by linarith [(hQ i j).1])
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hself, zero_add]
  calc ∑ j ∈ Finset.univ.erase i, permSlope (skK V) A Q i j
      ≤ ∑ _j ∈ Finset.univ.erase i, max (c - 1 / (Fintype.card V : ℝ)) 0 :=
        Finset.sum_le_sum hterm
    _ = ((Fintype.card V : ℝ) - 1) * max (c - 1 / (Fintype.card V : ℝ)) 0 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]

end Parisi.Permutations.Proofs
