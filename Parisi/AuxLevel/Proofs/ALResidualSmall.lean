module
public import Parisi.AuxLevel.Statements.Gaussian

namespace Parisi.AuxLevel.Proofs

open MeasureTheory

public theorem ALResidualSmall : Parisi.ALResidualSmallStatement := by
  intro J _ i f g hf hg
  unfold Parisi.alBounded at hf hg
  obtain ⟨hfm, Cf, hCf, hfb⟩ := hf
  obtain ⟨hgm, Cg, hCg, hgb⟩ := hg
  unfold Parisi.alSmall
  refine ⟨(hfm.mul (measurable_pi_apply i)).sub hgm, Cf + Cg, by linarith, fun z => ?_⟩
  show |f z * z i - g z| ≤ (Cf + Cg) * (1 + ‖z‖) ^ 2
  have hcoord : |z i| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm z i
  have hX : |f z * z i| ≤ Cf * ‖z‖ := by
    rw [abs_mul]
    exact mul_le_mul (hfb z) hcoord (abs_nonneg _) hCf.le
  obtain ⟨hX1, hX2⟩ := abs_le.mp hX
  obtain ⟨hY1, hY2⟩ := abs_le.mp (hgb z)
  have hQ1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  have hQ2 : ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  have hA : Cf * ‖z‖ ≤ Cf * (1 + ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left hQ2 hCf.le
  have hB : Cg * 1 ≤ Cg * (1 + ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left hQ1 hCg.le
  rw [mul_one] at hB
  have hsplit : (Cf + Cg) * (1 + ‖z‖) ^ 2 = Cf * (1 + ‖z‖) ^ 2 + Cg * (1 + ‖z‖) ^ 2 := by
    ring
  rw [abs_le, hsplit]
  constructor <;> linarith

end Parisi.AuxLevel.Proofs
