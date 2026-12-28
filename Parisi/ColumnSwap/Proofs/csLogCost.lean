module
public import Parisi.ColumnSwap.Statements.Reduction

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private lemma csLog_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

public theorem csLogCost : Parisi.csLogCostStatement := by
  intro d A m b n v R h
  unfold extended regime at h
  obtain ⟨⟨hA, hm, _, _, _, _⟩, hv1, hvA, _⟩ := h
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hv1' : (1:ℝ) ≤ v := by exact_mod_cast hv1
  have hvA' : (v:ℝ) ≤ (A:ℝ) * (m:ℝ)^4 := by exact_mod_cast hvA
  have hApos : (0:ℝ) < A := by linarith
  have hmpos : (0:ℝ) < m := by linarith
  have hvpos : (0:ℝ) < v := by linarith
  have key : 2 * shortSize m v = (v:ℝ) * (2:ℝ)^(4*m+3) := by
    unfold shortSize
    ring
  have hpow : (0:ℝ) < (2:ℝ)^(4*m+3) := by positivity
  rw [key, Real.log_mul hvpos.ne' hpow.ne', Real.log_pow]
  push_cast
  have hlogv : Real.log (v:ℝ) ≤ Real.log A + 4 * Real.log m := by
    have h1 : Real.log (v:ℝ) ≤ Real.log ((A:ℝ) * (m:ℝ)^4) :=
      Real.log_le_log hvpos hvA'
    rw [Real.log_mul hApos.ne' (by positivity), Real.log_pow] at h1
    push_cast at h1
    linarith
  have hAlog : Real.log (A:ℝ) ≤ (A:ℝ) - 1 := Real.log_le_sub_one_of_pos hApos
  have hmlog : Real.log (m:ℝ) ≤ (m:ℝ) - 1 := Real.log_le_sub_one_of_pos hmpos
  have hl2 : Real.log 2 ≤ 1 := csLog_two_le_one
  have hmul : (4*(m:ℝ)+3) * Real.log 2 ≤ (4*(m:ℝ)+3) * 1 :=
    mul_le_mul_of_nonneg_left hl2 (by positivity)
  have hAm : (A:ℝ) ≤ (A:ℝ) * (m:ℝ) := by nlinarith
  have hexp : ((A:ℝ)+11) * (m:ℝ) = (A:ℝ) * (m:ℝ) + 11 * (m:ℝ) := by ring
  linarith

end Parisi.ColumnSwap.Proofs
