module
public import Parisi.Bands.Statements.Threshold

namespace Parisi.Bands.Proofs

open MeasureTheory Set

private lemma measurable_embed' : Measurable Parisi.embed :=
  Measurable.subtype_mk measurable_subtype_coe

private lemma isOpen_signed_preimage {I : Set ℝ} (hI : IsOpen I) :
    IsOpen {x : Parisi.Signed | x.val ∈ I} :=
  hI.preimage continuous_subtype_val

private lemma onSigned_apply_eq (ν : Parisi.OrderLaw) {I : Set ℝ} (hI : IsOpen I) :
    (Parisi.onSigned ν).toMeasure {x | x.val ∈ I} = ν.toMeasure {q | q.val ∈ I} := by
  have hS : MeasurableSet {x : Parisi.Signed | x.val ∈ I} :=
    (isOpen_signed_preimage hI).measurableSet
  unfold Parisi.onSigned
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_embed' hS]
  rfl

public theorem BandsSignedOpen : Parisi.BandsSignedOpenStatement := by
  refine ⟨measurable_embed', fun ν I hI => ⟨isOpen_signed_preimage hI, onSigned_apply_eq ν hI⟩⟩

end Parisi.Bands.Proofs
