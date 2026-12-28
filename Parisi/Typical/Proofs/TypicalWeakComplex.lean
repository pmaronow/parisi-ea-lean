module
public import Parisi.Typical.Statements.Regression

namespace Parisi.Typical.Proofs

open MeasureTheory Filter Topology

public theorem TypicalWeakComplex : Parisi.TypicalWeakComplexStatement := by
  intro X _ _ _ _ H hH
  refine continuous_iff_continuousAt.mpr fun P => ?_
  have hid : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) (𝓝 P) (𝓝 P) :=
    tendsto_id
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hid
    (BoundedContinuousFunction.mkOfCompact ⟨H, hH⟩)

end Parisi.Typical.Proofs
