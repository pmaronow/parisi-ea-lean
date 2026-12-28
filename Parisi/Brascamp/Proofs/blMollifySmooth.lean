module
public import Parisi.Brascamp.Statements.Approximation

namespace Parisi.Brascamp.Proofs

public theorem blMollifySmooth : Parisi.blMollifySmoothStatement := by
  intro I _ r f hr hf
  unfold Parisi.blMollify
  exact (FunctionalInequalities.Energy.Euclidean.LipschitzApproximation.contDiff_mollify
    MeasureTheory.volume (half_pos hr) (hf.comp (Parisi.blRaw I).continuous)).comp
    (Parisi.blRaw I).symm.contDiff

end Parisi.Brascamp.Proofs
