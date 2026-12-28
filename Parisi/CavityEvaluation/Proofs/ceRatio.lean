module
public import Parisi.CavityEvaluation.Statements.Fiber

namespace Parisi.CavityEvaluation.Proofs

private theorem cosh_add_le_aux (h y : ℝ) :
    Real.cosh (h + y) ≤ Real.exp |y| * Real.cosh h := by
  simp only [Real.cosh_eq, neg_add, Real.exp_add]
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
  have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
  have e1 := Real.exp_pos h
  have e2 := Real.exp_pos (-h)
  nlinarith [mul_le_mul_of_nonneg_left h1 e1.le, mul_le_mul_of_nonneg_left h2 e2.le]

private theorem exp_neg_abs_mul_cosh_le_aux (h y : ℝ) :
    Real.exp (-|y|) * Real.cosh h ≤ Real.cosh (h + y) := by
  simp only [Real.cosh_eq, neg_add, Real.exp_add]
  have h1 : Real.exp (-|y|) ≤ Real.exp y := Real.exp_le_exp.mpr (neg_abs_le y)
  have h2 : Real.exp (-|y|) ≤ Real.exp (-y) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self y))
  have e1 := Real.exp_pos h
  have e2 := Real.exp_pos (-h)
  nlinarith [mul_le_mul_of_nonneg_left h1 e1.le, mul_le_mul_of_nonneg_left h2 e2.le]

public theorem ceRatio : Parisi.ceRatioStatement := by
  unfold Parisi.ceRatioStatement
  intro h y
  have hc : 0 < Real.cosh h := Real.cosh_pos h
  have hu : Parisi.ceU h y = Real.cosh (h + y) / Real.cosh h := by
    unfold Parisi.ceU
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [hu, le_div_iff₀ hc, div_le_iff₀ hc]
  exact ⟨exp_neg_abs_mul_cosh_le_aux h y, cosh_add_le_aux h y⟩

end Parisi.CavityEvaluation.Proofs
