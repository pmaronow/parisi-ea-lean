module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

private instance plStd_isProb : IsProbabilityMeasure Parisi.standard := by
  unfold Parisi.standard
  infer_instance

private theorem plPi_integrable (V : Type) [Fintype V] (f : V → ℝ × ℝ → ℝ)
    (hfi : ∀ y, Integrable (f y) (Parisi.standard.prod Parisi.standard)) :
    Integrable (fun w : V → ℝ × ℝ => ∏ y, f y (w y))
      (Measure.pi fun _ : V => Parisi.standard.prod Parisi.standard) :=
  Integrable.fintype_prod hfi

private theorem plPi_integral (V : Type) [Fintype V] (f : V → ℝ × ℝ → ℝ) :
    (∫ w : V → ℝ × ℝ, ∏ y, f y (w y)
        ∂(Measure.pi fun _ : V => Parisi.standard.prod Parisi.standard)) =
      ∏ y, ∫ w, f y w ∂(Parisi.standard.prod Parisi.standard) :=
  integral_fintype_prod_eq_prod f

public theorem plTensor : Parisi.plTensorStatement := by
  unfold Parisi.plTensorStatement
  intro hZip V _ f _ hfi μ F
  have hMP : MeasurePreserving
      (fun (z : Parisi.plTwin V → ℝ) (y : V) => (z (.inl y), z (.inr y)))
      μ (Measure.pi fun _ : V => Parisi.standard.prod Parisi.standard) :=
    hZip V
  have hG := plPi_integrable V f hfi
  have hFi : Integrable F μ := hMP.integrable_comp_of_integrable hG
  have hAE : AEStronglyMeasurable (fun w : V → ℝ × ℝ => ∏ y, f y (w y))
      (Measure.map (fun (z : Parisi.plTwin V → ℝ) (y : V) => (z (.inl y), z (.inr y))) μ) := by
    rw [hMP.map_eq]
    exact hG.aestronglyMeasurable
  have hchg := integral_map hMP.measurable.aemeasurable hAE
  rw [hMP.map_eq] at hchg
  refine ⟨hFi, ?_⟩
  calc (∫ z, F z ∂μ)
      = ∫ z, (fun w : V → ℝ × ℝ => ∏ y, f y (w y))
          ((fun (z : Parisi.plTwin V → ℝ) (y : V) => (z (.inl y), z (.inr y))) z) ∂μ := rfl
    _ = ∫ w : V → ℝ × ℝ, ∏ y, f y (w y)
          ∂(Measure.pi fun _ : V => Parisi.standard.prod Parisi.standard) := hchg.symm
    _ = ∏ y, ∫ w, f y w ∂(Parisi.standard.prod Parisi.standard) := plPi_integral V f

end Parisi.PinLikelihood.Proofs
