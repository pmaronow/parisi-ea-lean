module
public import Parisi.CavityEvaluation.Statements.Fiber

namespace Parisi.CavityEvaluation.Proofs

private lemma exp_le_exp_abs (y : ℝ) : Real.exp y ≤ Real.exp |y| :=
  Real.exp_le_exp.mpr (le_abs_self y)

private lemma exp_neg_le_exp_abs (y : ℝ) : Real.exp (-y) ≤ Real.exp |y| :=
  Real.exp_le_exp.mpr (neg_le_abs y)

public theorem ceSigned : Parisi.ceSignedStatement := by
  intro ν henv hb
  refine ⟨?_, ?_⟩
  · refine MeasureTheory.Integrable.mono' henv Real.continuous_exp.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos y).le]
    exact (exp_le_exp_abs y).trans (hb y)
  · refine MeasureTheory.Integrable.mono' henv
      (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos (-y)).le]
    exact (exp_neg_le_exp_abs y).trans (hb y)

end Parisi.CavityEvaluation.Proofs
