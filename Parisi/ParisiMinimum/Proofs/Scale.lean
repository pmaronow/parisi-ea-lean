module
public import Parisi.ParisiMinimum.Statements.Pair
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup

namespace Parisi.ParisiMinimum.Proofs

public theorem Scale : Parisi.ParisiMinimum.ScaleStatement := by
  intro p hu ν hi

  have hf := (SpinGlass.lipschitzWith_one_fixedFieldGridExtension hu ν).continuous.measurable
  have hiff := SpinGlass.integrable_scalarGaussianShift_iff p.γ.toNNReal hf 0
  have havg := SpinGlass.scalarGaussianAverage_eq_standardNormal p.γ.toNNReal hf 0
  unfold SpinGlass.scalarGaussianAverage at havg
  simp only [zero_add, Real.coe_toNNReal p.γ p.hγ.le] at hiff havg
  exact ⟨hiff.mp hi, havg⟩

end Parisi.ParisiMinimum.Proofs
