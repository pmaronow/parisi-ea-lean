module
public import Parisi.Typical.Statements.Mixture

namespace Parisi.Typical.Proofs

open MeasureTheory

private lemma embed_continuous : Continuous Parisi.embed := by
  unfold Parisi.embed
  exact Continuous.subtype_mk continuous_subtype_val _

private lemma clamp_signed_continuous :
    Continuous (fun z : Parisi.Signed => Parisi.Typical.clamp z.val) :=
  continuous_projIcc.comp continuous_subtype_val

private lemma clamp_embed (q : Parisi.UnitQ) :
    Parisi.Typical.clamp (Parisi.embed q).val = q := by
  unfold Parisi.Typical.clamp
  exact Set.projIcc_of_mem zero_le_one q.property

public theorem TypicalUndoEmbed : Parisi.TypicalUndoEmbedStatement := by
  unfold Parisi.TypicalUndoEmbedStatement
  intro ν
  have hg : Measurable (fun z : Parisi.Signed => Parisi.Typical.clamp z.val) :=
    clamp_signed_continuous.measurable
  have hf : Measurable Parisi.embed := embed_continuous.measurable
  have hid : (fun z : Parisi.Signed => Parisi.Typical.clamp z.val) ∘ Parisi.embed = id :=
    funext clamp_embed
  apply ProbabilityMeasure.toMeasure_injective
  unfold Parisi.onSigned
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hg hf, hid, Measure.map_id]

end Parisi.Typical.Proofs
