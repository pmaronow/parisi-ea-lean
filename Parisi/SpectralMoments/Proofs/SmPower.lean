module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

private lemma norm_one_sub_sq_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) :
    ‖1 - w‖ ^ 2 = 2 * (1 - w.re) := by
  have h1 : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw]
    norm_num
  rw [Complex.sq_norm, Complex.normSq_apply]
  rw [Complex.normSq_apply] at h1
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linear_combination h1

private lemma norm_geom_sum_le_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, z ^ i‖ ≤ (n : ℝ) := by
  calc ‖∑ i ∈ Finset.range n, z ^ i‖
      ≤ ∑ i ∈ Finset.range n, ‖z ^ i‖ := norm_sum_le _ _
    _ = ∑ _i ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_pow, hz, one_pow]
    _ = (n : ℝ) := by simp

public theorem SmPower : Parisi.SmPowerStatement := by
  intro z hz n
  have hzn : ‖z ^ n‖ = 1 := by
    rw [norm_pow, hz, one_pow]
  have hz2 : ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := norm_one_sub_sq_of_norm_one hz
  have hzn2 : ‖1 - z ^ n‖ ^ 2 = 2 * (1 - (z ^ n).re) :=
    norm_one_sub_sq_of_norm_one hzn
  have key : 1 - z ^ n = (∑ i ∈ Finset.range n, z ^ i) * (1 - z) :=
    (geom_sum_mul_neg z n).symm
  have hnorm : ‖1 - z ^ n‖ ≤ (n : ℝ) * ‖1 - z‖ := by
    rw [key, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_geom_sum_le_of_norm_one hz n)
      (norm_nonneg _)
  have hsq : ‖1 - z ^ n‖ ^ 2 ≤ ((n : ℝ) * ‖1 - z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, hz2, hzn2] at hsq
  nlinarith [hsq]

end Parisi.SpectralMoments.Proofs
