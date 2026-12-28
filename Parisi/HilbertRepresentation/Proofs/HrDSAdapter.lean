module
public import Parisi.HilbertRepresentation.Statements.Representation
import Parisi.Vendor.DS.OverlapPaper.DovbyshSudakov

namespace Parisi.HilbertRepresentation.Proofs

open MeasureTheory OverlapPaper

private theorem ballSamplingProbability_toMeasure
    (Λ : ProbabilityMeasure (ProbabilityMeasure DSNormBall)) :
    (ballOverlapSamplingProbability Λ).toMeasure =
      (randomSamplingLaw Λ.toMeasure).map (fun p => ballOverlapArray p.2) := rfl

public theorem HrDSAdapter : Parisi.HrDSAdapterStatement := by
  unfold Parisi.HrDSAdapterStatement
  intro hc P hG hx ht
  obtain ⟨Λ, hΛ⟩ := dovbysh_sudakov (P.map hrUpper) hG hx
  refine ⟨Λ, ?_⟩
  rw [← ht, ← hΛ, ballSamplingProbability_toMeasure]
  exact (Measure.map_map hc (measurable_ballOverlapArray.comp measurable_snd)).symm

end Parisi.HilbertRepresentation.Proofs
