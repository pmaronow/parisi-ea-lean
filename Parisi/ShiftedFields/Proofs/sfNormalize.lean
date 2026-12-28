module
public import Parisi.ShiftedFields.Statements.Variation

namespace Parisi.ShiftedFields.Proofs

private lemma sqrt_div_four_sq_eq (γ S : ℝ) (hγ : 0 < γ) (hS : 0 ≤ S) :
    Real.sqrt (S / (4 * γ ^ 2)) = Real.sqrt S / (2 * γ) := by
  have h4 : (4 : ℝ) * γ ^ 2 = (2 * γ) ^ 2 := by ring
  have h2 : 0 ≤ 2 * γ := by linarith
  rw [h4, Real.sqrt_div hS, Real.sqrt_sq h2]

private lemma two_mul_le_of_le_sqrt_div (γ S a : ℝ) (hγ : 0 < γ)
    (ha : a ≤ Real.sqrt S / (2 * γ)) :
    2 * a ≤ Real.sqrt S / γ := by
  have hγ' : γ ≠ 0 := ne_of_gt hγ
  have h : 2 * a ≤ 2 * (Real.sqrt S / (2 * γ)) := by linarith
  have e : 2 * (Real.sqrt S / (2 * γ)) = Real.sqrt S / γ := by
    field_simp
  rw [e] at h
  exact h

public theorem sfNormalize : Parisi.sfNormalizeStatement := by
  unfold Parisi.sfNormalizeStatement
  intro γ M S a hγ hM hS ha
  rw [sqrt_div_four_sq_eq γ S hγ hS] at ha
  have key : 2 * a ≤ Real.sqrt S / γ := two_mul_le_of_le_sqrt_div γ S a hγ ha
  have hMk : M * (2 * a) ≤ M * (Real.sqrt S / γ) := mul_le_mul_of_nonneg_left key hM
  calc M * (2 * a) ≤ M * (Real.sqrt S / γ) := hMk
    _ = M / γ * Real.sqrt S := by ring

end Parisi.ShiftedFields.Proofs
