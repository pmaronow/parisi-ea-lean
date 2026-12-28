module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

private lemma abs_sum_mul_le_of_bound {U : Type} [Fintype U] (p g : U → ℝ) (M : ℝ)
    (hp : ∀ u, 0 ≤ p u) (hs : ∑ u, p u = 1) (hg : ∀ u, |g u| ≤ M) :
    |∑ u, p u * g u| ≤ M := by
  calc |∑ u, p u * g u| ≤ ∑ u, |p u * g u| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u, p u * |g u| := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [abs_mul, abs_of_nonneg (hp u)]
    _ ≤ ∑ u, p u * M :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hg u) (hp u)
    _ = M := by rw [← Finset.sum_mul, hs, one_mul]

public theorem pinRemovalAverage : Parisi.pinRemovalAverageStatement := by
  intro U _ p g M hp hg
  obtain ⟨hp0, hp1⟩ := hp
  show |∑ u, p u * g u| ≤ M
  exact abs_sum_mul_le_of_bound p g M hp0 hp1 hg

end Parisi.PinRemoval.Proofs
