module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

private theorem mbSq_first (M x t : ℝ) (hx : x ^ 2 = M) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 * t + x) * x ≤ 2 * M + t := by
  have h1 : 0 ≤ (x - t) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  nlinarith [h1, h2, hx]

private theorem mbSq_second (M x p Q t : ℝ) (hx : x ^ 2 = M) (hp : p ^ 2 = Q)
    (hQ : 0 ≤ Q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p * x * t ≤ M / 8 + 2 * Q * t := by
  have ht2 : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]
  have e : (x - 4 * p * t) ^ 2 = M - 8 * (p * x * t) + 16 * Q * t ^ 2 := by
    linear_combination hx + 16 * t ^ 2 * hp
  have h1 : 0 ≤ (x - 4 * p * t) ^ 2 := sq_nonneg _
  have h3 : Q * t ^ 2 ≤ Q * t := mul_le_mul_of_nonneg_left ht2 hQ
  linarith [e, h1, h3]

public theorem MbSquares : Parisi.MbSquaresStatement := by
  intro m M t hM ht0 ht1
  have hx : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  have hp : ((2:ℝ) ^ m) ^ 2 = (4:ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hQ : (0:ℝ) ≤ (4:ℝ) ^ m := by positivity
  refine ⟨mbSq_first M (Real.sqrt M) t hx ht0 ht1, ?_⟩
  exact mbSq_second M (Real.sqrt M) ((2:ℝ) ^ m) ((4:ℝ) ^ m) t hx hp hQ ht0 ht1

end Parisi.MomentBound.Proofs
