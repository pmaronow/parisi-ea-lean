module
public import Parisi.AtomicApproximation.Statements.Rounding

namespace Parisi.AtomicApproximation.Proofs

open MeasureTheory Filter Topology
open Parisi SpinGlass

private theorem trialIntegral_tendsto (ν : OrderLaw) (f : C(UnitQ, ℝ)) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂(scalarTrialApproximation ν n).toMeasure) atTop
      (𝓝 (∫ x, f x ∂ν.toMeasure)) := by
  have hc : Continuous fun μ : OrderLaw => ∫ x, f x ∂μ.toMeasure :=
    ProbabilityMeasure.continuous_integral_continuousMap f
  exact (hc.tendsto ν).comp (scalarTrialApproximation_tendsto ν)

public theorem TrialTests : Parisi.AtomicApproximation.TrialTestsStatement := by
  unfold Parisi.AtomicApproximation.TrialTestsStatement Parisi.WeakTests
  intro ν f
  exact (trialIntegral_tendsto ν f).comp tendsto_PNat_val_atTop_atTop

end Parisi.AtomicApproximation.Proofs
