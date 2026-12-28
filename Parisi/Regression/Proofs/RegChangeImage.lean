module
public import Parisi.Regression.Statements.Transfer

namespace Parisi.Regression.Proofs

open MeasureTheory

private theorem regChangeImage_proof : Parisi.RegChangeImageStatement := by
  intro X Y Z E _ _ _ _ _ _ μ ν u v f hu hv hf hmap hint
  have hfm : AEStronglyMeasurable f (μ.map u) := hf.aestronglyMeasurable
  have hfn : AEStronglyMeasurable f (ν.map v) := hf.aestronglyMeasurable
  have hI : Integrable f (μ.map u) :=
    (integrable_map_measure hfm hu.aemeasurable).2 hint
  rw [hmap] at hI
  have hK : Integrable (f ∘ v) ν :=
    (integrable_map_measure hfn hv.aemeasurable).1 hI
  refine ⟨hK, ?_⟩
  rw [← integral_map hu.aemeasurable hfm, ← integral_map hv.aemeasurable hfn, hmap]

public theorem RegChangeImage : Parisi.RegChangeImageStatement :=
  regChangeImage_proof

end Parisi.Regression.Proofs
