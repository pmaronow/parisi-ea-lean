module
public import Parisi.AtCurvature.Statements.Threshold

public section
namespace Parisi.AtCurvature
open MeasureTheory

theorem selectedPoint_of_fields (fields : FieldIdentitiesStatement) : SelectedPointStatement := by
  intro p hq
  obtain ⟨⟨_, h₂⟩, ⟨_, h₄⟩⟩ := fields p (fixedPoint p)
  exact ⟨hq.1, hq.2.trans h₂, congrArg (p.t * ·) h₄⟩

theorem diracLaw : DiracLawStatement := by
  intro q
  apply ProbabilityMeasure.toMeasure_injective
  exact Eq.refl (Measure.dirac q)

theorem stableOnPair_of_point_chen_dirac (point : SelectedPointStatement)
    (chen : ChenStatement) (atom : DiracLawStatement) : StableOnPairStatement := by
  intro p hq pair hle
  obtain ⟨hi, hfix, hat⟩ := point p hq
  have hweak := hat.symm.trans_le hle
  exact (chen p (fixedPoint p) hi hfix hweak (parisiMeasure p) pair).trans (atom (fixedPoint p))

end Parisi.AtCurvature
