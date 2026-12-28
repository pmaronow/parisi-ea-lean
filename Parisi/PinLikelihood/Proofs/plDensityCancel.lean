module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

private lemma exp_cancel_aux (a b h : ℝ) :
    Real.exp (-h ^ 2 / 2) * Real.exp ((h ^ 2 - (a * h + b) ^ 2) / 2) =
      Real.exp (-(a * h + b) ^ 2 / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

public theorem plDensityCancel : Parisi.plDensityCancelStatement := by
  unfold Parisi.plDensityCancelStatement
  intro a b h
  unfold Parisi.plAffine
  unfold ProbabilityTheory.gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  linear_combination ((Real.sqrt (2 * Real.pi))⁻¹ * a) * exp_cancel_aux a b h

end Parisi.PinLikelihood.Proofs
