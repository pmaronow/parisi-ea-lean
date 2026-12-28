module
public import Parisi.ProfileLimit.Statements.Concentration

namespace Parisi.ProfileLimit.Proofs

open MeasureTheory

private lemma gap_nonneg (p : Parisi.Parameters) (ν : Parisi.OrderLaw)
    (hmin : Parisi.Minimizes p (Parisi.parisiMeasure p)) :
    0 ≤ Parisi.functional p ν - Parisi.Local.optimum p :=
  sub_nonneg.mpr (hmin ν)

private lemma integral_gap (p : Parisi.Parameters) (μ : Measure Parisi.OrderLaw)
    [IsProbabilityMeasure μ] (hint : Integrable (Parisi.functional p) μ) :
    ∫ ν, (Parisi.functional p ν - Parisi.Local.optimum p) ∂μ
      = (∫ ν, Parisi.functional p ν ∂μ) - Parisi.Local.optimum p := by
  rw [integral_sub hint (integrable_const _), integral_const]
  simp

public theorem plimMinAeq : Parisi.plimMinAeqStatement := by
  unfold Parisi.plimMinAeqStatement
  intro p Y hint hmin hle
  have hg0 : (0 : Parisi.OrderLaw → ℝ) ≤ fun ν => Parisi.functional p ν - Parisi.Local.optimum p :=
    fun ν => gap_nonneg p ν hmin
  have hgint : Integrable (fun ν => Parisi.functional p ν - Parisi.Local.optimum p) Y.toMeasure :=
    hint.sub (integrable_const _)
  have hsub := integral_gap p Y.toMeasure hint
  have hzero : ∫ ν, (Parisi.functional p ν - Parisi.Local.optimum p) ∂Y.toMeasure = 0 :=
    le_antisymm (by linarith) (integral_nonneg hg0)
  have hae := (integral_eq_zero_iff_of_nonneg hg0 hgint).mp hzero
  filter_upwards [hae] with ν hν
  have h0 : Parisi.functional p ν - Parisi.Local.optimum p = 0 := hν
  exact sub_eq_zero.mp h0

end Parisi.ProfileLimit.Proofs
