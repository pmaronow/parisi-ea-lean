module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private theorem caAvgIntegral_sum_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {f : Fin n → X → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => ∑ i, f i x) μ :=
  integrable_finsetSum Finset.univ (fun i _ => hf i)

private theorem caAvgIntegral_sum_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {f : Fin n → X → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, ∑ i, f i x ∂μ) = ∑ i, ∫ x, f i x ∂μ :=
  integral_finsetSum Finset.univ (fun i _ => hf i)

public theorem caAvgIntegral : Parisi.caAvgIntegralStatement := by
  unfold Parisi.caAvgIntegralStatement
  intro X _ μ n f hf
  have hs := caAvgIntegral_sum_integrable hf
  have hi := caAvgIntegral_sum_integral hf
  refine ⟨?_, ?_⟩
  · simp only [Parisi.caAvg]
    exact hs.div_const _
  · simp only [Parisi.caAvg]
    rw [integral_div, hi]

end Parisi.CavityApproximation.Proofs
