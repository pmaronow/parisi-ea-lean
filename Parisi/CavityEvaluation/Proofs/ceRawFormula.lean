module
public import Parisi.CavityEvaluation.Statements.Fiber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory ProbabilityTheory
open Parisi.Cascade

private lemma two_cosh_add_eq (h y : ℝ) :
    2 * Real.cosh (h + y) = Real.exp h * Real.exp y + Real.exp (-h) * Real.exp (-y) := by
  rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
  ring

private lemma fun_two_cosh_eq (h : ℝ) :
    (fun y : ℝ => 2 * Real.cosh (h + y)) =
      fun y : ℝ => Real.exp h * Real.exp y + Real.exp (-h) * Real.exp (-y) := by
  funext y
  exact two_cosh_add_eq h y

private lemma integrable_two_cosh {ν : Law ℝ} (h : ℝ)
    (h1 : Integrable (fun y : ℝ => Real.exp y) ν.toMeasure)
    (h2 : Integrable (fun y : ℝ => Real.exp (-y)) ν.toMeasure) :
    Integrable (fun y : ℝ => 2 * Real.cosh (h + y)) ν.toMeasure := by
  rw [fun_two_cosh_eq h]
  exact (h1.const_mul (Real.exp h)).add (h2.const_mul (Real.exp (-h)))

private lemma coshMean_eq_exp {ν : Law ℝ} (h : ℝ)
    (h1 : Integrable (fun y : ℝ => Real.exp y) ν.toMeasure)
    (h2 : Integrable (fun y : ℝ => Real.exp (-y)) ν.toMeasure) :
    Parisi.Cascade.coshMean h ν =
      Real.exp h * (∫ y, Real.exp y ∂ν.toMeasure) +
        Real.exp (-h) * (∫ y, Real.exp (-y) ∂ν.toMeasure) := by
  unfold Parisi.Cascade.coshMean
  rw [fun_two_cosh_eq h,
    integral_add (h1.const_mul (Real.exp h)) (h2.const_mul (Real.exp (-h))),
    integral_const_mul, integral_const_mul]

private lemma two_le_coshMean {ν : Law ℝ} (h : ℝ)
    (h1 : Integrable (fun y : ℝ => Real.exp y) ν.toMeasure)
    (h2 : Integrable (fun y : ℝ => Real.exp (-y)) ν.toMeasure) :
    (2 : ℝ) ≤ Parisi.Cascade.coshMean h ν := by
  unfold Parisi.Cascade.coshMean
  have hc : ∫ _y, (2 : ℝ) ∂ν.toMeasure = 2 := by
    simp
  calc (2 : ℝ) = ∫ _y, (2 : ℝ) ∂ν.toMeasure := hc.symm
    _ ≤ ∫ y, 2 * Real.cosh (h + y) ∂ν.toMeasure :=
      integral_mono (integrable_const (2 : ℝ))
        (integrable_two_cosh h h1 h2)
        (fun y => by
          show (2 : ℝ) ≤ 2 * Real.cosh (h + y)
          linarith [Real.one_le_cosh (h + y)])

public theorem ceRawFormula : Parisi.ceRawFormulaStatement := by
  intro ν h h1 h2
  exact ⟨integrable_two_cosh h h1 h2, two_le_coshMean h h1 h2, coshMean_eq_exp h h1 h2⟩

end Parisi.CavityEvaluation.Proofs
