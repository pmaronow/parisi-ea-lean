module
public import Parisi.ColumnSwap.Statements.Columns
public import Mathlib.Analysis.Complex.ExponentialBounds

namespace Parisi.ColumnSwap.Proofs

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact Real.exp_one_lt_three.le

private lemma one_le_log_of_three_le (d : Parisi.Dim) (h3 : 3 ≤ d.val) :
    (1 : ℝ) ≤ Real.log (d.val : ℝ) := by
  have hcast : (3 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast h3
  exact one_le_log_three.trans (Real.log_le_log (by norm_num) hcast)

private lemma scalesOK_of_spectrum (d : Parisi.Dim) (L : Parisi.Side)
    (h3 : 3 ≤ d.val) (hS : Parisi.Spatial.SpectrumFacts d L) :
    Parisi.ColumnSwap.scalesOK d := by
  obtain ⟨hEta, -⟩ := hS
  have hdpos : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  have hinv : 0 < 1 / (2 * (d.val : ℝ)) := by positivity
  refine ⟨?_, ?_, one_le_log_of_three_le d h3⟩
  · linarith [hEta.1]
  · linarith [hEta.2]

public theorem csScales : Parisi.csScalesStatement := by
  unfold Parisi.csScalesStatement
  rw [Filter.eventually_atTop]
  refine ⟨3, fun d hd L hS => scalesOK_of_spectrum d L ?_ hS⟩
  exact (PNat.coe_le_coe _ _).2 hd

end Parisi.ColumnSwap.Proofs
