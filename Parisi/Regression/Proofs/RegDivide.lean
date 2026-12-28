module
public import Parisi.Regression.Statements.Bounds

namespace Parisi.Regression.Proofs

private lemma regDivide_norm_le (w c x : ℂ) (B : ℝ) (hw : ‖w - c * x‖ ≤ B) :
    ‖c‖ * ‖x‖ ≤ ‖w‖ + B := by
  have h : ‖c * x‖ ≤ ‖w‖ + B := by
    calc ‖c * x‖ = ‖w - (w - c * x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖w‖ + ‖w - c * x‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + B := by linarith
  rwa [norm_mul] at h

private lemma regDivide_exp_mul_exp_neg (A : ℝ) :
    Real.exp A * Real.exp (-A) = 1 := by
  rw [Real.exp_neg]
  exact mul_inv_cancel₀ (Real.exp_ne_zero A)

public theorem RegDivide : Parisi.RegDivideStatement := by
  intro w c x A B hc hw
  have h1 : ‖c‖ * ‖x‖ ≤ ‖w‖ + B := regDivide_norm_le w c x B hw
  have h2 : Real.exp (-A) * ‖x‖ ≤ ‖c‖ * ‖x‖ :=
    mul_le_mul_of_nonneg_right hc (norm_nonneg x)
  have h3 : Real.exp (-A) * ‖x‖ ≤ ‖w‖ + B := le_trans h2 h1
  have hx : ‖x‖ = Real.exp A * (Real.exp (-A) * ‖x‖) := by
    rw [← mul_assoc, regDivide_exp_mul_exp_neg A, one_mul]
  calc ‖x‖ = Real.exp A * (Real.exp (-A) * ‖x‖) := hx
    _ ≤ Real.exp A * (‖w‖ + B) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le

end Parisi.Regression.Proofs
