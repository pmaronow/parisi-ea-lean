module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

private theorem sgTriangle_term {I : Type} (s : Finset I) (c f g : I → ℝ) (e : ℝ)
    (hfg : ∀ t ∈ s, |f t - g t| ≤ e) :
    ∑ t ∈ s, |c t * (f t - g t)| ≤ (∑ t ∈ s, |c t|) * e := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hfg t ht) (abs_nonneg (c t))

public theorem sgTriangle : Parisi.sgTriangleStatement := by
  intro I s c f g A e hA he hfg
  have hdiff : (∑ t ∈ s, c t * f t) - ∑ t ∈ s, c t * g t
      = ∑ t ∈ s, c t * (f t - g t) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    exact (mul_sub (c t) (f t) (g t)).symm
  rw [hdiff]
  calc |∑ t ∈ s, c t * (f t - g t)|
      ≤ ∑ t ∈ s, |c t * (f t - g t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ t ∈ s, |c t|) * e := sgTriangle_term s c f g e hfg
    _ ≤ A * e := mul_le_mul_of_nonneg_right hA he

end Parisi.StarGeometry.Proofs
