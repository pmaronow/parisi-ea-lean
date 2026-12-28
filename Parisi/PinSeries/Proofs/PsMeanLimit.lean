module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open MeasureTheory Filter Topology

private theorem psEval_abs_le_const {d : Parisi.Dim} {L : Parisi.Side}
    (U : Parisi.Spatial.Test d L) (M : ℝ) (hM : ∀ σ, |U σ| ≤ M)
    (G : Parisi.Law (Parisi.Spin (Parisi.Torus d L))) :
    ‖Parisi.psEval G U‖ ≤ M := by
  unfold Parisi.psEval
  have hbd : ∀ᵐ σ ∂(Parisi.replicas G).toMeasure, ‖U σ‖ ≤ M :=
    Filter.Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hM σ
  have h := norm_integral_le_of_norm_le_const hbd
  rw [probReal_univ, mul_one] at h
  exact h

public theorem PsMeanLimit : Parisi.PsMeanLimitStatement := by
  intro hTest hTuple hEval X _ μ _ d L G H n U hU hInt hAe
  obtain ⟨-, ⟨M, -, hM⟩, -, -⟩ := hTest d L n U hU

  have hlim : ∀ᵐ x ∂μ, Tendsto (fun r => Parisi.psEval (G r x) U) atTop
      (𝓝 (Parisi.psEval (H x) U)) :=
    hAe.mono fun x hx => hEval hTuple d L (fun r => G r x) (H x) hx n U hU

  have hbd : ∀ r x, ‖Parisi.psEval (G r x) U‖ ≤ M := fun r x =>
    psEval_abs_le_const U M hM (G r x)
  have hbdLim : ∀ᵐ x ∂μ, ‖Parisi.psEval (H x) U‖ ≤ M :=
    hlim.mono fun x hx => le_of_tendsto hx.norm (Filter.Eventually.of_forall fun r => hbd r x)

  have hmeas : AEStronglyMeasurable (fun x => Parisi.psEval (H x) U) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun r => (hInt r).aestronglyMeasurable) hlim

  have hint : Integrable (fun x => Parisi.psEval (H x) U) μ :=
    Integrable.mono' (integrable_const M) hmeas hbdLim
  refine ⟨hint, ?_⟩

  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun r => (hInt r).aestronglyMeasurable) (integrable_const M)
    (fun r => Filter.Eventually.of_forall fun x => hbd r x) hlim

end Parisi.PinSeries.Proofs
