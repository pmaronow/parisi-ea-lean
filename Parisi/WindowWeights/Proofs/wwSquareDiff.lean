module
public import Parisi.WindowWeights.Statements.Weights

namespace Parisi.WindowWeights.Proofs

private lemma ww_sq_pointwise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have h : 0 ≤ a * b := mul_nonneg ha hb
  nlinarith

public theorem wwSquareDiff : Parisi.wwSquareDiffStatement := by
  intro V _ a b ha hb
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => ww_sq_pointwise (ha y) (hb y)

end Parisi.WindowWeights.Proofs
