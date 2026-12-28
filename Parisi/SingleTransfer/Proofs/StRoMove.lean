module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private theorem integral_comp_of_preserving {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : α → α} (hT : MeasurePreserving T μ μ) (g : α → ℝ)
    (hg : Integrable g μ) : ∫ x, g (T x) ∂μ = ∫ x, g x ∂μ := by
  have h1 : AEStronglyMeasurable g (Measure.map T μ) := by
    rw [hT.map_eq]
    exact hg.aestronglyMeasurable
  have h2 := integral_map hT.measurable.aemeasurable h1
  rw [hT.map_eq] at h2
  exact h2.symm

public theorem StRoMove : Parisi.StRoMoveStatement := by
  intro d L T hT g hg
  exact ⟨hT.integrable_comp_of_integrable hg, integral_comp_of_preserving hT g hg⟩

end Parisi.SingleTransfer.Proofs
