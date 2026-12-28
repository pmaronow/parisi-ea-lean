module
public import Parisi.OddExpansion.Statements.Budgets

namespace Parisi.OddExpansion.Proofs

private lemma wordCost_nonneg_of_pos (C : ℝ) (n m : ℕ) (hC : 0 < C) :
    0 ≤ Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  exact pow_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) _

private lemma shortSize_nonneg (m v : ℕ) : 0 ≤ Parisi.Spatial.shortSize m v := by
  unfold Parisi.Spatial.shortSize
  positivity

private lemma div_natCast_le_of_le (x y : ℝ) (k : ℕ) (h : x ≤ y) :
    x / (k : ℝ) ≤ y / (k : ℝ) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Nat.cast_nonneg k))

public theorem oeOutcome : Parisi.oeOutcomeStatement := by
  intro d L C q E N r m n v R hC hqv hpack
  obtain ⟨h1, h2, h3⟩ := hpack
  dsimp only [Parisi.Spatial.outcome]
  refine ⟨?_, ?_, h3⟩
  · exact le_trans h1 (mul_le_mul_of_nonneg_right hqv (wordCost_nonneg_of_pos C n m hC))
  · exact le_trans h2
      (div_natCast_le_of_le _ _ _ (mul_le_mul_of_nonneg_right hqv (shortSize_nonneg m v)))

end Parisi.OddExpansion.Proofs
