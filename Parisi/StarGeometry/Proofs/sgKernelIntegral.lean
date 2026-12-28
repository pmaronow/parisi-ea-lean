module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory ProbabilityTheory

public theorem sgKernelIntegral : Parisi.sgKernelIntegralStatement := by
  intro X Y _ _ G f hG hf
  let κ : Kernel X Y := ⟨fun x => (G x).toMeasure, measurable_subtype_coe.comp hG⟩
  have : IsMarkovKernel κ :=
    ⟨fun x => (inferInstance : IsProbabilityMeasure (G x).toMeasure)⟩
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

end Parisi.StarGeometry.Proofs
