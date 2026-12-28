module
public import Parisi.Gaussian.Statements.Moments

namespace Parisi.Gaussian.Proofs

open MeasureTheory ProbabilityTheory

private lemma memLp_two_id_gaussian (v : NNReal) :
    MemLp id 2 (gaussianReal 0 v) :=
  ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v) 2

private lemma integral_id_gaussian_zero (v : NNReal) :
    ∫ x, id x ∂(gaussianReal 0 v) = 0 :=
  ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := v)

private lemma variance_eq_sq_integral (v : NNReal) :
    ProbabilityTheory.variance id (gaussianReal 0 v) = ∫ x, id x ^ 2 ∂(gaussianReal 0 v) :=
  ProbabilityTheory.variance_of_integral_eq_zero
    (μ := gaussianReal 0 v) (X := id) measurable_id.aemeasurable
    (integral_id_gaussian_zero v)

public theorem GaussianScalarSquare : Parisi.GaussianScalarSquareStatement := by
  intro v
  have hmem : MemLp id 2 (gaussianReal 0 v) := memLp_two_id_gaussian v
  have hvar : ProbabilityTheory.variance id (gaussianReal 0 v) = (v : ℝ) :=
    ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := v)
  refine ⟨hmem.integrable_sq, ?_⟩
  exact (variance_eq_sq_integral v).symm.trans hvar

end Parisi.Gaussian.Proofs
