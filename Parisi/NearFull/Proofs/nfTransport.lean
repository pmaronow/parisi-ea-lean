module
public import Parisi.NearFull.Statements.Transfer

namespace Parisi.NearFull.Proofs

open MeasureTheory

public theorem nfTransport : Parisi.nfTransportStatement := by
  intro X Y _ _ μ ν f g hf hg
  have hmap : Measure.map f μ = ν := hf.map_eq
  have hg' : Integrable g (Measure.map f μ) := by
    rw [hmap]
    exact hg
  have hfm : AEMeasurable f μ := hf.measurable.aemeasurable
  have hint : Integrable (fun x => g (f x)) μ := hg'.comp_aemeasurable hfm
  have heq : ∫ y, g y ∂(Measure.map f μ) = ∫ x, g (f x) ∂μ :=
    integral_map hfm hg'.aestronglyMeasurable
  refine ⟨hint, ?_⟩
  rw [hmap] at heq
  exact heq.symm

end Parisi.NearFull.Proofs
