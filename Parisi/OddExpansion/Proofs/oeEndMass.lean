module
public import Parisi.OddExpansion.Statements.Budgets

namespace Parisi.OddExpansion.Proofs

private theorem wordCost_nonneg_of_pos {C : ℝ} (hC : 0 < C) (n m : ℕ) :
    0 ≤ Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  exact pow_nonneg (mul_nonneg hC.le (by positivity)) _

private theorem correction_le_sq {q : ℝ} {v b W : ℝ} (hvb : q ≤ v + b) (hb : 0 ≤ v + b)
    (hW : 0 ≤ W) :
    q * (v + b) * W ≤ (v + b) ^ 2 * W := by
  have hpos : 0 ≤ (v + b) * W := mul_nonneg hb hW
  have h := mul_le_mul_of_nonneg_right hvb hpos
  calc q * (v + b) * W = q * ((v + b) * W) := by ring
    _ ≤ (v + b) * ((v + b) * W) := h
    _ = (v + b) ^ 2 * W := by ring

public theorem oeEndMass : Parisi.oeEndMassStatement := by
  intro d L C q E N r m n v R b hC hqv hE
  obtain ⟨_, _, hsig, _, _, hcorr⟩ := hE
  have hW : 0 ≤ Parisi.Spatial.wordCost C n m := wordCost_nonneg_of_pos hC n m
  have hvb : q ≤ (v : ℝ) + (b : ℝ) :=
    le_trans hqv (le_add_of_nonneg_right (Nat.cast_nonneg b))
  have hb : (0 : ℝ) ≤ (v : ℝ) + (b : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · exact le_trans hsig (mul_le_mul_of_nonneg_right hqv hW)
  · exact le_trans hcorr (correction_le_sq hvb hb hW)

end Parisi.OddExpansion.Proofs
