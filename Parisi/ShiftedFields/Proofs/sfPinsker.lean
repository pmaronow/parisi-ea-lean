module
public import Parisi.ShiftedFields.Statements.Variation
public import Parisi.Vendor.TV.StatLean.Minimaxity.ForMathlib.PinskerInequality

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory InformationTheory

private lemma sfHalfGap_eq_tvDist {X : Type} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    Parisi.sfHalfGap Q P = StatLean.Minimaxity.tvDist Q P := by
  rw [StatLean.Minimaxity.tvDist_eq_half_lintegral Q P]
  rfl

public theorem sfPinsker : Parisi.sfPinskerStatement := by
  intro I _ w v
  have _hQ : IsProbabilityMeasure (Parisi.sfFields w) := by infer_instance
  have _hP : IsProbabilityMeasure (Parisi.sfFields v) := by infer_instance
  rw [sfHalfGap_eq_tvDist (Parisi.sfFields w) (Parisi.sfFields v)]
  exact StatLean.Minimaxity.pinsker_tv_le_kl (Parisi.sfFields w) (Parisi.sfFields v)

end Parisi.ShiftedFields.Proofs
