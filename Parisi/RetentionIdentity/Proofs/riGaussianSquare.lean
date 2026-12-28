module
public import Parisi.RetentionIdentity.Statements.Bounds

namespace Parisi.RetentionIdentity.Proofs

open MeasureTheory ProbabilityTheory

private lemma riGaussianSquare_second_moment (v : NNReal) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

private lemma riGaussianSquare_integrable (v : NNReal) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
  have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  exact h2.integrable_sq

public theorem riGaussianSquare : Parisi.riGaussianSquareStatement := by
  intro p
  refine ⟨riGaussianSquare_integrable p.γ.toNNReal, ?_⟩
  exact (riGaussianSquare_second_moment p.γ.toNNReal).trans (Real.coe_toNNReal _ p.hγ.le)

end Parisi.RetentionIdentity.Proofs
