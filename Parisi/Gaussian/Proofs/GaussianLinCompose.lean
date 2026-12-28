module
public import Parisi.Gaussian.Statements.Joint

namespace Parisi.Gaussian.Proofs

open Parisi.Local

private theorem lin_compose_apply (I K : Type) [Fintype I] [Fintype K]
    (A : K → I → ℝ) (u : K → ℝ) (z : I → ℝ) :
    lin u (fun k => lin (A k) z) = lin (fun i => lin u (fun k => A k i)) z := by
  simp only [lin]
  calc ∑ k, u k * ∑ i, A k i * z i
      = ∑ k, ∑ i, u k * (A k i * z i) := by
        simp only [Finset.mul_sum]
    _ = ∑ i, ∑ k, u k * (A k i * z i) := Finset.sum_comm
    _ = ∑ i, (∑ k, u k * A k i) * z i := by
        simp only [Finset.sum_mul, mul_assoc]

public theorem GaussianLinCompose : Parisi.GaussianLinComposeStatement := by
  intro I K _ _ A u
  funext z
  exact lin_compose_apply I K A u z

end Parisi.Gaussian.Proofs
