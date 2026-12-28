module
public import Parisi.Factor.Statements.Comparison

namespace Parisi.Factor.Proofs

public theorem faMetric : Parisi.faMetricStatement := by
  intro V _ n K F L θ v w hF
  unfold Parisi.Local.sqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : Parisi.faCoeff K F θ v i - Parisi.faCoeff K F θ w i
      = Parisi.sign (θ i) * (F (Parisi.faBlock K v i) - F (Parisi.faBlock K w i)) := by
    unfold Parisi.faCoeff
    ring
  have hsq : ∀ b : Bool, Parisi.sign b ^ 2 = 1 := by
    intro b
    cases b <;> norm_num [Parisi.sign]
  rw [Pi.sub_apply, hs, mul_pow, hsq (θ i), one_mul]
  exact hF _ _

end Parisi.Factor.Proofs
