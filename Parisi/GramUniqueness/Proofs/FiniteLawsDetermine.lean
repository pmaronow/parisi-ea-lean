module
public import Parisi.GramUniqueness.Statements.Recovery
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

namespace Parisi.GramUniqueness.Proofs

open MeasureTheory

private def flattenArr : Arr ≃ᵐ (ℕ × ℕ → Signed) :=
  (MeasurableEquiv.curry ℕ ℕ Signed).symm

private lemma flattenArr_apply (R : Arr) (p : ℕ × ℕ) : flattenArr R p = R p.1 p.2 := rfl

private lemma restrict_flattenArr (s : Finset (ℕ × ℕ)) (R : Arr) :
    s.restrict (flattenArr R) = coordinates s R := rfl

private lemma map_flattenArr_restrict (μ : Measure Arr) (s : Finset (ℕ × ℕ)) :
    (μ.map flattenArr).map s.restrict = μ.map (coordinates s) := by
  rw [Measure.map_map (Finset.measurable_restrict (X := fun _ : ℕ × ℕ => Signed) s)
    flattenArr.measurable]
  rfl

public theorem FiniteLawsDetermine : Parisi.GramUniqueness.FiniteLawsDetermineStatement := by
  unfold Parisi.GramUniqueness.FiniteLawsDetermineStatement
  intro P Q h
  apply ProbabilityMeasure.toMeasure_injective
  refine flattenArr.measurableEmbedding.map_injective ?_
  refine IsProjectiveLimit.unique (α := fun _ : ℕ × ℕ => Signed)
    (P := fun s => P.toMeasure.map (coordinates s)) ?_ ?_
  · intro s
    exact map_flattenArr_restrict P.toMeasure s
  · intro s
    exact (map_flattenArr_restrict Q.toMeasure s).trans (h s).symm

end Parisi.GramUniqueness.Proofs
