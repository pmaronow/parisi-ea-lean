module
public import Parisi.Stability.Statements.Moment
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace Parisi.Stability.Proofs

open MeasureTheory

private def unitPowOne : C(Parisi.UnitQ, ℝ) :=
  ⟨fun q => q.val ^ (1 : ℕ), by fun_prop⟩

private lemma moment_one_eq (ν : Parisi.OrderLaw) :
    Parisi.moment ν 1 = ∫ q, unitPowOne q ∂ν.toMeasure :=
  rfl

private lemma continuous_moment_one :
    Continuous (fun ν : Parisi.OrderLaw => Parisi.moment ν 1) := by
  have h := ProbabilityMeasure.continuous_integral_continuousMap (X := Parisi.UnitQ) unitPowOne
  exact h

public theorem stabilityMomentRegular : Parisi.stabilityMomentRegularStatement := by
  intro hW
  have : BorelSpace Parisi.OrderLaw := (hW.1 Parisi.UnitQ).1
  refine ⟨continuous_moment_one, fun Y => ?_⟩
  exact continuous_moment_one.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Parisi.Stability.Proofs
