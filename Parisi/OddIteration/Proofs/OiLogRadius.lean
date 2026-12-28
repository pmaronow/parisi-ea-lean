module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

private theorem ceil_le_two_mul_of_one_le (E : ℝ) (hE : 1 ≤ E) :
    ((⌈E⌉₊ : ℕ) : ℝ) ≤ 2 * E := by
  have h1 : ((⌈E⌉₊ : ℕ) : ℝ) < E + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

private theorem growRadius_affine_le (m R : ℕ) :
    1 + 3 * (growRadius 60 m R : ℝ) ≤
      13 * Real.exp (60 * (m:ℝ)^2) * (1 + (R:ℝ)) := by
  have hE1 : 1 ≤ Real.exp (60 * (m:ℝ)^2) := Real.one_le_exp (by positivity)
  have hc : ((⌈Real.exp (60 * (m:ℝ)^2)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (60 * (m:ℝ)^2) :=
    ceil_le_two_mul_of_one_le _ hE1
  have hR : (0:ℝ) ≤ (R:ℝ) := Nat.cast_nonneg R
  have h2R : (0:ℝ) ≤ 2 + (R:ℝ) := by linarith
  have h2 : ((⌈Real.exp (60 * (m:ℝ)^2)⌉₊ : ℕ) : ℝ) * (2 + (R:ℝ)) ≤
      2 * Real.exp (60 * (m:ℝ)^2) * (2 + (R:ℝ)) :=
    mul_le_mul_of_nonneg_right hc h2R
  have h3 : 0 ≤ Real.exp (60 * (m:ℝ)^2) * (R:ℝ) :=
    mul_nonneg (by linarith) hR
  unfold growRadius
  push_cast
  nlinarith [h2, h3, hE1]

public theorem OiLogRadius : Parisi.oiLogRadiusStatement := by
  unfold Parisi.oiLogRadiusStatement
  intro m R
  have hE : 0 < Real.exp (60 * (m:ℝ)^2) := Real.exp_pos _
  have hR : (0:ℝ) < 1 + (R:ℝ) := by positivity
  have hG : (0:ℝ) ≤ (growRadius 60 m R : ℝ) := Nat.cast_nonneg _
  have hpos : (0:ℝ) < 1 + 3 * (growRadius 60 m R : ℝ) := by linarith
  have h13 : (13 * Real.exp (60 * (m:ℝ)^2) : ℝ) ≠ 0 := by positivity
  have hlog := Real.log_le_log hpos (growRadius_affine_le m R)
  rw [Real.log_mul h13 hR.ne', Real.log_mul (by norm_num : (13:ℝ) ≠ 0) hE.ne',
    Real.log_exp] at hlog
  have h13le : Real.log 13 ≤ 12 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 13 by norm_num)
    linarith
  linarith

end Parisi.OddIteration.Proofs
