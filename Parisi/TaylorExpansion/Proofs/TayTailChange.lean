module
public import Parisi.TaylorExpansion.Statements.Conclusion

namespace Parisi.TaylorExpansion.Proofs

private theorem wordCost_pos_aux (C : ℝ) (hC : 0 < C) (n m : ℕ) (hn : 1 ≤ n) :
    0 < Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  apply pow_pos
  apply mul_pos hC
  exact Nat.cast_pos.mpr (by omega)

private theorem wordCost_mono_aux (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) (n m : ℕ) :
    Parisi.Spatial.wordCost c n m ≤ Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  apply pow_le_pow_left₀
  · exact mul_nonneg hc.le (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right hcC (Nat.cast_nonneg _)

private theorem scale_mono_aux (a b A K : ℝ) (ha : 0 < a) (hA : 0 < A) (hab : a ≤ b)
    (h : 0 ≤ a * A * K) : a * A * K ≤ b * A * K := by
  have haA : 0 < a * A := mul_pos ha hA
  have hK : 0 ≤ K := by
    by_contra hK
    have hK' : K < 0 := not_le.mp hK
    have hneg : a * A * K < 0 := mul_neg_of_pos_of_neg haA hK'
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hA.le) hK

public theorem TayTailChange : Parisi.TayTailChangeStatement := by
  intro p d L c C i F m n j R hc hcC hn _ hpos
  unfold Parisi.Spatial.tailSize at hpos ⊢
  have hw : 0 < Parisi.Spatial.wordCost c n m := wordCost_pos_aux c hc n m hn
  have hA : 0 < (1 + 3 * (R:ℝ)) ^ m := pow_pos (by positivity) m
  exact scale_mono_aux _ _ _ _ hw hA (wordCost_mono_aux c C hc hcC n m) hpos

end Parisi.TaylorExpansion.Proofs
