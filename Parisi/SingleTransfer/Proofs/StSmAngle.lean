module
public import Parisi.SingleTransfer.Statements.Smoothing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

namespace Parisi.SingleTransfer.Proofs

private lemma sin_pos_of_Ioc {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])

private lemma cos_pos_of_Ioc {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩

private lemma self_le_tan_of_Ioc {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    θ ≤ Real.sin θ / Real.cos θ := by
  rw [← Real.tan_eq_sin_div_cos]
  exact Real.le_tan h0.le (by linarith [Real.pi_gt_three])

private lemma ratio_pos_of_Ioc {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    0 < Parisi.ST.Sm.ratio θ := by
  unfold Parisi.ST.Sm.ratio
  exact div_pos (cos_pos_of_Ioc h0 h1) (sin_pos_of_Ioc h0 h1)

private lemma ratio_le_inv_of_Ioc {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Parisi.ST.Sm.ratio θ ≤ θ⁻¹ := by
  have hs : 0 < Real.sin θ := sin_pos_of_Ioc h0 h1
  have hc : 0 < Real.cos θ := cos_pos_of_Ioc h0 h1
  have ht : θ * Real.cos θ ≤ Real.sin θ := by
    have h := self_le_tan_of_Ioc h0 h1
    rw [le_div_iff₀ hc] at h
    exact h
  unfold Parisi.ST.Sm.ratio
  rw [inv_eq_one_div, div_le_div_iff₀ hs h0]
  nlinarith

public theorem StSmAngle : Parisi.StSmAngleStatement := by
  intro θ hθ
  obtain ⟨h0, h1⟩ := Set.mem_Ioc.mp hθ
  exact ⟨sin_pos_of_Ioc h0 h1, ratio_pos_of_Ioc h0 h1, ratio_le_inv_of_Ioc h0 h1⟩

end Parisi.SingleTransfer.Proofs
