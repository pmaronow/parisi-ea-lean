module
public import Parisi.ShiftedFields.Statements.Scalar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory ProbabilityTheory

private theorem sfGaussianSquare_integrable (s : ℝ) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 s.toNNReal) :=
  (memLp_id_gaussianReal' (μ := 0) (v := s.toNNReal) 2 (by norm_num)).integrable_sq

private theorem sfGaussianSquare_moment (s : ℝ) (hs : 0 ≤ s) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 s.toNNReal = s := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := s.toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal, sub_zero] at h
  rw [h, Real.coe_toNNReal s hs]

public theorem sfGaussianSquare : Parisi.sfGaussianSquareStatement := by
  intro s hs
  exact ⟨sfGaussianSquare_integrable s, sfGaussianSquare_moment s hs⟩

end Parisi.ShiftedFields.Proofs
