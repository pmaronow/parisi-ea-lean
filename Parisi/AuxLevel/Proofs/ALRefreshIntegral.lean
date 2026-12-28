module
public import Parisi.AuxLevel.Statements.Gaussian

namespace Parisi.AuxLevel.Proofs

open MeasureTheory

private instance standard_isProbabilityMeasure : IsProbabilityMeasure Parisi.standard := by
  unfold Parisi.standard
  infer_instance

private theorem refresh_integral_eq {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (Φ : X × ℝ → X) (hΦ : MeasurePreserving Φ (μ.prod ν) μ)
    (f : X → ℝ) (hf : Integrable f μ) :
    (∫ z, f z ∂μ) = ∫ z, ∫ t, f (Φ (z, t)) ∂ν ∂μ := by
  have hint : Integrable (fun p => f (Φ p)) (μ.prod ν) :=
    hΦ.integrable_comp_of_integrable hf
  calc (∫ z, f z ∂μ)
      = ∫ z, f z ∂(Measure.map Φ (μ.prod ν)) := by
        rw [hΦ.map_eq]
    _ = ∫ p, f (Φ p) ∂(μ.prod ν) := by
        apply integral_map hΦ.measurable.aemeasurable
        rw [hΦ.map_eq]
        exact hf.aestronglyMeasurable
    _ = ∫ z, ∫ t, f (Φ (z, t)) ∂ν ∂μ :=
        integral_prod (fun p => f (Φ p)) hint

public theorem ALRefreshIntegral : Parisi.ALRefreshIntegralStatement := by
  intro J _ _ i href f hf
  have hmp : MeasurePreserving (fun z : (J → ℝ) × ℝ => Function.update z.1 i z.2)
      (((Parisi.iid J).toMeasure).prod Parisi.standard) (Parisi.iid J).toMeasure := href
  exact refresh_integral_eq _ _ _ hmp f hf

end Parisi.AuxLevel.Proofs
