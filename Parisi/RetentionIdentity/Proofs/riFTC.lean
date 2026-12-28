module
public import Parisi.RetentionIdentity.Statements.Endpoints
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Parisi.RetentionIdentity.Proofs

open MeasureTheory Filter Set Topology

public theorem riFTC : Parisi.riFTCStatement := by
  unfold Parisi.riFTCStatement
  intro F g b hderiv hint hlo hhi

  have hII : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint

  have key : ∫ y in (0 : ℝ)..1, g y = b - 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto one_pos hderiv hII hlo hhi

  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_zero] at key
  exact key.symm

end Parisi.RetentionIdentity.Proofs
