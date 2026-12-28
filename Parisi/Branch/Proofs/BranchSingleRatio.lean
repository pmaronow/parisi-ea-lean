module
public import Parisi.Branch.Statements.Density

namespace Parisi.Branch.Proofs

private theorem ratio_alg (c a P S f : ℝ) (hc : c ≠ 0) :
    c * a * f / (c * P * S) = a / P * f / S := by
  rw [mul_assoc c a f, mul_assoc c P S, mul_div_mul_left _ _ hc]
  ring

public theorem BranchSingleRatio : Parisi.BranchSingleRatioStatement := by
  intro n x z a g h1 h2
  show single (x.q z) (x.w a g) (x.M g) (x.s z) (x.m a g)
  unfold single
  intro τ b
  change bw (x.energy z) (extend x.i (τ, b)) =
    bw (x.plus a g) τ * (if b then 1 else x.s z * x.M g τ) / (1 + x.s z * x.m a g)
  unfold bw
  rw [h1 τ b, h2]
  exact ratio_alg _ _ _ _ _ (Real.exp_ne_zero _)

end Parisi.Branch.Proofs
