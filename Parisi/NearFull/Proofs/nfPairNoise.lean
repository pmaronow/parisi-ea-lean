module
public import Parisi.NearFull.Statements.Transfer

namespace Parisi.NearFull.Proofs

open MeasureTheory

private lemma profileEnsemble_toMeasure_eq (p : Parameters) {V : Type} [Fintype V]
    [DecidableEq V] (K : Profile V) :
    (profileEnsemble p K).toMeasure =
      Measure.map (profileKernel p K).realized (iid (Features V)).toMeasure :=
  rfl

public theorem nfPairNoise : Parisi.nfPairNoiseStatement := by
  intro p V _ _ K i j hR hf hint
  have hint' : Integrable (fun G : Law (Spin V) => Parisi.twoPoint G i j ^ 2)
      (Measure.map (profileKernel p K).realized (iid (Features V)).toMeasure) := by
    rw [← profileEnsemble_toMeasure_eq p K]
    exact hint
  have hexp : Parisi.Local.pairQ p K i j =
      ∫ z, Parisi.twoPoint ((profileKernel p K).realized z) i j ^ 2
        ∂(iid (Features V)).toMeasure := by
    unfold Parisi.Local.pairQ
    rw [profileEnsemble_toMeasure_eq p K]
    exact integral_map hR.aemeasurable hf.aestronglyMeasurable
  exact ⟨hint'.comp_aemeasurable hR.aemeasurable, hexp⟩

end Parisi.NearFull.Proofs
