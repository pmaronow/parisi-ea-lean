module
public import Parisi.ShiftedFields.Statements.Pair

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory Parisi Parisi.Local

private lemma sfLinRows_measurable {J : Type} [Fintype J] (A : J → J → ℝ) :
    Measurable (fun z : J → ℝ => fun i => lin (A i) z) := by
  refine Measurable.of_eval fun i => ?_
  unfold lin
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (measurable_pi_apply j))

private lemma sfSplit_measurable' {I : Type} :
    Measurable (sfSplit : (I ⊕ I → ℝ) → (I → ℝ) × (I → ℝ)) := by
  unfold sfSplit
  exact Measurable.prodMk
    (Measurable.of_eval fun j => measurable_pi_apply (Sum.inl j))
    (Measurable.of_eval fun j => measurable_pi_apply (Sum.inr j))

public theorem sfSplitLaw : Parisi.sfSplitLawStatement := by
  intro I _ A B P f g h
  have hf : Measurable f := sfLinRows_measurable (A := A)
  have hg : Measurable g := sfLinRows_measurable (A := B)
  have hs := sfSplit_measurable' (I := I)
  refine ⟨hs.comp hf, hs.comp hg, ?_⟩
  have h' := congrArg ProbabilityMeasure.toMeasure h
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at h'
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ← Measure.map_map hs hf, ← Measure.map_map hs hg, h']

end Parisi.ShiftedFields.Proofs
