module
public import Parisi.GrowingComparison.Statements.Scales

namespace Parisi.GrowingComparison.Proofs

public theorem gcLimits : Parisi.gcLimitsStatement := by
  intro d L hd hS
  obtain ⟨⟨hlo, hhi⟩, -⟩ := hS
  have hdpos : (0 : ℝ) < (d.val : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (d.val : ℝ)⁻¹ := inv_pos.mpr hdpos
  have hmul : (d.val : ℝ) * (d.val : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hdpos.ne'
  have hbound : 24 * (d.val : ℝ)⁻¹ ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hd hxpos.le, hmul]
  have hinv_le : (d.val : ℝ)⁻¹ ≤ 1 / 2 := by linarith
  have hfrac_nonneg : (0 : ℝ) ≤ 1 / (2 * (d.val : ℝ)) := by positivity
  unfold Parisi.gcLoss
  refine ⟨by linarith, add_nonneg (by linarith) hxpos.le, by linarith⟩

end Parisi.GrowingComparison.Proofs
