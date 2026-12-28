module
public import Parisi.Lower.Statements.Field

namespace Parisi.Lower.Proofs

open MeasureTheory

private lemma integral_one_sub_of_integrable {μ : Measure OrderLaw} [IsProbabilityMeasure μ]
    {g : OrderLaw → ℝ} (hg : Integrable g μ) :
    ∫ ν, ((1 : ℝ) - g ν) ∂μ = 1 - ∫ ν, g ν ∂μ := by
  rw [integral_sub (integrable_const (1 : ℝ)) hg, integral_const]
  simp

private lemma integral_mul_one_sub_of_integrable {μ : Measure OrderLaw} [IsProbabilityMeasure μ]
    {g : OrderLaw → ℝ} (hg : Integrable g μ) (a : ℝ) :
    ∫ ν, a * (1 - g ν) ∂μ = a * (1 - ∫ ν, g ν ∂μ) := by
  rw [integral_const_mul, integral_one_sub_of_integrable hg]

public theorem LowerIntegratePenalty : Parisi.LowerIntegratePenaltyStatement := by
  intro Y f g a hf hg
  have h1 : Integrable (fun ν => (1 : ℝ) - g ν) Y.toMeasure :=
    (integrable_const (1 : ℝ)).sub hg
  have h2 : Integrable (fun ν => a * (1 - g ν)) Y.toMeasure :=
    h1.const_mul a
  have h3 : Integrable (fun ν => f ν - a * (1 - g ν)) Y.toMeasure :=
    hf.sub h2
  refine ⟨h3, ?_⟩
  rw [integral_sub hf h2, integral_mul_one_sub_of_integrable hg a]

end Parisi.Lower.Proofs
