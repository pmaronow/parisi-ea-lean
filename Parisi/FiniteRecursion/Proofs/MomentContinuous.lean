module
public import Parisi.FiniteRecursion.Statements.Closure

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory

private def unitCoord : ContinuousMap Parisi.UnitQ ℝ :=
  ⟨fun q : Parisi.UnitQ => q.val ^ 1, continuous_subtype_val.pow 1⟩

private theorem moment_one_eq (ν : Parisi.OrderLaw) :
    Parisi.moment ν 1 =
      ∫ q, BoundedContinuousFunction.mkOfCompact unitCoord q ∂ν.toMeasure := by
  rfl

public theorem MomentContinuous : Parisi.FiniteRecursion.MomentContinuousStatement := by
  unfold Parisi.FiniteRecursion.MomentContinuousStatement
  have hfun : (fun ν : Parisi.OrderLaw => Parisi.moment ν 1) =
      fun ν => ∫ q, BoundedContinuousFunction.mkOfCompact unitCoord q ∂ν.toMeasure := by
    funext ν
    exact moment_one_eq ν
  rw [hfun]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact unitCoord)

end Parisi.FiniteRecursion.Proofs
