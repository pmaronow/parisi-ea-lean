module
public import Parisi.FiniteRecursion.Statements.Evaluation

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory

private lemma two_cosh_add_eq (h y : ℝ) :
    2 * Real.cosh (h + y) = Real.exp h * Real.exp y + Real.exp (-h) * Real.exp (-y) := by
  rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
  ring

private lemma fun_two_cosh_eq (h : ℝ) :
    (fun y : ℝ => 2 * Real.cosh (h + y)) =
      fun y : ℝ => Real.exp h * Real.exp y + Real.exp (-h) * Real.exp (-y) := by
  funext y
  exact two_cosh_add_eq h y

private lemma integrable_exp_one {ν : Law ℝ}
    (h1 : Integrable (fun y : ℝ => Real.exp ((1 : ℝ) * y)) ν.toMeasure) :
    Integrable (fun y : ℝ => Real.exp y) ν.toMeasure := by
  simpa only [one_mul] using h1

private lemma integrable_exp_neg_one {ν : Law ℝ}
    (h2 : Integrable (fun y : ℝ => Real.exp ((-1 : ℝ) * y)) ν.toMeasure) :
    Integrable (fun y : ℝ => Real.exp (-y)) ν.toMeasure := by
  simpa only [neg_one_mul] using h2

public theorem TwoSigns : Parisi.FiniteRecursion.TwoSignsStatement := by
  intro ν h h1 h2
  have e1 := integrable_exp_one h1
  have e2 := integrable_exp_neg_one h2
  unfold Parisi.Cascade.coshMean
  rw [fun_two_cosh_eq h,
    integral_add (e1.const_mul (Real.exp h)) (e2.const_mul (Real.exp (-h))),
    integral_const_mul, integral_const_mul]
  simp only [one_mul, neg_one_mul]

end Parisi.FiniteRecursion.Proofs
