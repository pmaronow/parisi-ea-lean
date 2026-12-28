module
public import Parisi.AtomicApproximation.Statements.Rounding

namespace Parisi.AtomicApproximation.Proofs

public theorem TrialFinite : Parisi.AtomicApproximation.TrialFiniteStatement := by
  intro ν n
  have hfin := SpinGlass.scalarTrialApproximation_finiteSupport ν n
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  filter_upwards [MeasureTheory.Measure.support_mem_ae
    (μ := (SpinGlass.scalarTrialApproximation ν n : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)))] with x hx
  exact hfin.mem_toFinset.mpr hx

end Parisi.AtomicApproximation.Proofs
