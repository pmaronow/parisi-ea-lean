module
public import Parisi.PinCoefficients.Statements.Translate

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory ProbabilityTheory

private lemma pdf_mul_tilt (t x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (t * x - t ^ 2 / 2) = gaussianPDFReal t 1 x := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma integrable_tilt (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x - t ^ 2 / 2)) (gaussianReal 0 1) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t).mul_const
    (Real.exp (-(t ^ 2 / 2)))
  convert h using 1
  funext x
  rw [← Real.exp_add, sub_eq_add_neg]

private lemma setIntegral_tilt (t : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    ∫ x in S, gaussianPDFReal t 1 x
      = ∫ x in S, Real.exp (t * x - t ^ 2 / 2) ∂(gaussianReal 0 1) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [← integral_indicator hS, ← integral_indicator hS, integral_gaussianReal_eq_integral_smul hv]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, pdf_mul_tilt]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

public theorem PCGridScalar : Parisi.PCGridScalarStatement := by
  intro t
  unfold PC.scalarShift
  dsimp only
  refine ⟨integrable_tilt t, fun S hS => ?_⟩
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_apply_eq_integral _ hv,
    setIntegral_tilt t S hS]

end Parisi.PinCoefficients.Proofs
