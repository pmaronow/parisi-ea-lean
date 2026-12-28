module
public import Parisi.WindowWeights.Statements.Weights

namespace Parisi.WindowWeights.Proofs

private lemma abs_sub_le_add_of_nonneg' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ≤ x + y := by
  rw [abs_le]
  constructor <;> linarith

public theorem wwAbsDiff : Parisi.wwAbsDiffStatement := by
  unfold Parisi.wwAbsDiffStatement
  intro V _ a b ha hb ha1 hb1
  have hsum : (∑ y, |a y - b y|) ≤ ∑ y, (a y + b y) :=
    Finset.sum_le_sum (fun y _ => abs_sub_le_add_of_nonneg' (ha y) (hb y))
  have hsplit : (∑ y, (a y + b y)) = (∑ y, a y) + ∑ y, b y := by
    rw [Finset.sum_add_distrib]
  calc (∑ y, |a y - b y|) ≤ ∑ y, (a y + b y) := hsum
    _ = (∑ y, a y) + ∑ y, b y := hsplit
    _ = 2 := by rw [ha1, hb1]; norm_num

end Parisi.WindowWeights.Proofs
