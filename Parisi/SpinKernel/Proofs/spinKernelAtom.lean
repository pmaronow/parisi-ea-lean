module
public import Parisi.SpinKernel.Statements.Finite

namespace Parisi.SpinKernel.Proofs

open MeasureTheory

public theorem spinKernelAtom : Parisi.spinKernelAtomStatement := by
  intro V _ _ H hpos σ
  have hsum : 0 < ∑ y, Real.exp (H y) := hpos
  have hnn : 0 ≤ Real.exp (H σ) / ∑ y, Real.exp (H y) :=
    (div_pos (Real.exp_pos _) hsum).le
  unfold Parisi.boltzmann
  rw [measureReal_def, Measure.coe_toProbabilityMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
  rfl

end Parisi.SpinKernel.Proofs
