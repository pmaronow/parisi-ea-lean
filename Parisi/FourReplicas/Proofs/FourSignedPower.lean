module
public import Parisi.FourReplicas.Statements.Coordinates

namespace Parisi.FourReplicas.Proofs

open MeasureTheory

private lemma continuous_embed' : Continuous Parisi.embed :=
  continuous_subtype_val.subtype_mk (fun q : Parisi.UnitQ => (Parisi.embed q).property)

private lemma integrable_signed_pow (μ : Measure Parisi.Signed) [IsFiniteMeasure μ] (j : ℕ) :
    Integrable (fun x : Parisi.Signed => x.val ^ j) μ :=
  (continuous_subtype_val.pow j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_unitQ_pow (μ : Measure Parisi.UnitQ) [IsFiniteMeasure μ] (j : ℕ) :
    Integrable (fun q : Parisi.UnitQ => q.val ^ j) μ :=
  (continuous_subtype_val.pow j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_onSigned_pow (ν : Parisi.OrderLaw) (j : ℕ) :
    ∫ x, x.val ^ j ∂(Parisi.onSigned ν).toMeasure = Parisi.moment ν j := by
  unfold Parisi.onSigned Parisi.moment
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map (f := fun x : Parisi.Signed => x.val ^ j)
    continuous_embed'.measurable.aemeasurable
    (continuous_subtype_val.pow j).aestronglyMeasurable

public theorem FourSignedPower : Parisi.FourSignedPowerStatement := by
  refine ⟨continuous_embed'.measurable, fun ν j => ⟨?_, ?_, integral_onSigned_pow ν j⟩⟩
  · exact integrable_signed_pow _ j
  · exact integrable_unitQ_pow _ j

end Parisi.FourReplicas.Proofs
