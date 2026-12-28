module
public import Parisi.ExchangeScore.Statements.Tree

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory

private theorem isProbabilityMeasure_treeLaw (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.treeLaw d L) := by
  unfold Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private theorem isProbabilityMeasure_ambient (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
  have : IsProbabilityMeasure (Parisi.Spatial.treeLaw d L) :=
    isProbabilityMeasure_treeLaw d L
  unfold Parisi.Spatial.ambient
  infer_instance

public theorem XsMeasure : Parisi.XsMeasureStatement := by
  intro d L
  exact ⟨isProbabilityMeasure_treeLaw d L, isProbabilityMeasure_ambient d L⟩

end Parisi.ExchangeScore.Proofs
