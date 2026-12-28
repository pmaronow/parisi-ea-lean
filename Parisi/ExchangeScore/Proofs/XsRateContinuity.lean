module
public import Parisi.ExchangeScore.Statements.Tree

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory Filter Topology

private theorem xsMean_continuousOn_of_bounded {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (G : α → ℝ → ℝ) (M : ℝ)
    (hint : ∀ θ : ℝ, Integrable (fun a => G a θ) μ)
    (hbd : ∀ a θ, |G a θ| ≤ M)
    (hcont : ∀ a, ContinuousOn (G a) (Set.Icc (0:ℝ) 1)) :
    ContinuousOn (fun θ => ∫ a, G a θ ∂μ) (Set.Icc (0:ℝ) 1) := by
  intro θ hθ
  unfold ContinuousWithinAt
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrable_const M) ?_
  · exact Eventually.of_forall fun θ' => (hint θ').aestronglyMeasurable
  · exact Eventually.of_forall fun θ' =>
      ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hbd a θ'
  · exact ae_of_all _ fun a => (hcont a θ hθ).tendsto

public theorem XsRateContinuity : Parisi.XsRateContinuityStatement := by
  intro d L hP G M hint hbd hcont
  exact xsMean_continuousOn_of_bounded (Parisi.Spatial.treeLaw d L) G M hint hbd hcont

end Parisi.ExchangeScore.Proofs
