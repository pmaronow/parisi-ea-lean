module
public import Parisi.Lower.Statements.Tests

namespace Parisi.Lower.Proofs

open MeasureTheory

private def squareTestMap (C : Parisi.Local.Radius) : C(Parisi.Overlaps C.val, ℝ) :=
  ⟨fun R => (R 0 1).val ^ 2,
    (continuous_subtype_val.comp ((continuous_apply 1).comp (continuous_apply 0))).pow 2⟩

private theorem squareTest_continuous (C : Parisi.Local.Radius) :
    Continuous (Parisi.Local.secondTest C) :=
  ProbabilityMeasure.continuous_integral_continuousMap (squareTestMap C)

private theorem squareTest_integrable (C : Parisi.Local.Radius)
    (P : Parisi.Law (Parisi.Overlaps C.val)) :
    Integrable (fun R : Parisi.Overlaps C.val => (R 0 1).val ^ 2) P.toMeasure :=
  (squareTestMap C).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

public theorem LowerSquareTest : Parisi.LowerSquareTestStatement := by
  intro C
  exact ⟨squareTest_continuous C, fun P => squareTest_integrable C P⟩

end Parisi.Lower.Proofs
