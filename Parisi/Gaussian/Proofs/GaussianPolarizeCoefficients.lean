module
public import Parisi.Gaussian.Statements.Moments
public import Mathlib.Tactic.Ring

namespace Parisi.Gaussian.Proofs

private theorem polarize_term (x y : ℝ) :
    ((x + y) ^ 2 - x ^ 2 - y ^ 2) / 2 = x * y := by
  ring

public theorem GaussianPolarizeCoefficients : Parisi.GaussianPolarizeCoefficientsStatement := by
  unfold Parisi.GaussianPolarizeCoefficientsStatement
  intro I _ a b
  simp only [Parisi.Local.sqNorm, Parisi.Local.lin, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => polarize_term (a i) (b i)

end Parisi.Gaussian.Proofs
