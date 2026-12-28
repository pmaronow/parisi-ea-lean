module
public import Parisi.LocalChain.Statements.Offset
public import Mathlib.Analysis.Complex.ExponentialBounds

namespace Parisi.LocalChain.Proofs

private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [h1]
  nlinarith

private lemma two_le_log_of_eight_le {n : ℕ} (hn : 8 ≤ n) : 2 ≤ Real.log (n : ℝ) := by
  have hn' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 8 := by norm_num
  have h8 : 2 ≤ Real.log 8 := by
    rw [Real.le_log_iff_exp_le hpos]
    exact exp_two_lt_eight.le
  exact h8.trans (Real.log_le_log hpos hn')

public theorem LCRankThreshold : Parisi.LCRankThresholdStatement := by
  unfold Parisi.LCRankThresholdStatement
  rw [Filter.eventually_atTop]
  refine ⟨8, fun d hd => ?_⟩
  have hd8 : 8 ≤ d.val := by
    have h := (PNat.coe_le_coe 8 d).mpr hd
    simpa using h
  have hd8' : (8 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast hd8
  exact ⟨by linarith, two_le_log_of_eight_le hd8⟩

end Parisi.LocalChain.Proofs

public theorem Parisi.LCRankThreshold : Parisi.LCRankThresholdStatement :=
  Parisi.LocalChain.Proofs.LCRankThreshold
