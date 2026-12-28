module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

public theorem plTransferIntegral : Parisi.plTransferIntegralStatement := by
  intro I J K f g hfg H hH hHg
  obtain ⟨hf, hg, heq⟩ := hfg
  have hI : Integrable (H ∘ f) (Parisi.iid I).toMeasure := by
    have h1 : Integrable H ((Parisi.iid J).toMeasure.map g) :=
      (integrable_map_measure hH.aestronglyMeasurable hg.aemeasurable).2 hHg
    rw [← heq] at h1
    exact (integrable_map_measure hH.aestronglyMeasurable hf.aemeasurable).1 h1
  refine ⟨hI, ?_⟩
  calc ∫ z, H (f z) ∂(Parisi.iid I).toMeasure
      = ∫ y, H y ∂((Parisi.iid I).toMeasure.map f) :=
        (integral_map hf.aemeasurable hH.aestronglyMeasurable).symm
    _ = ∫ y, H y ∂((Parisi.iid J).toMeasure.map g) := by rw [heq]
    _ = ∫ z, H (g z) ∂(Parisi.iid J).toMeasure :=
        integral_map hg.aemeasurable hH.aestronglyMeasurable

end Parisi.PinLikelihood.Proofs
