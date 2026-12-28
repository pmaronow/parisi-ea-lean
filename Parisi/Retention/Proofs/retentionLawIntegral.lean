module
public import Parisi.Retention.Statements.Measurable
import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Parisi.Retention.Proofs

open MeasureTheory ProbabilityTheory

public theorem retentionLawIntegral : Parisi.retentionLawIntegralStatement := by
  unfold Parisi.retentionLawIntegralStatement
  intro Ω Y _ _ L f hL hf
  let κ : Kernel Ω Y :=
    ProbabilityTheory.Kernel.mk (fun x => (L x).toMeasure) (measurable_subtype_coe.comp hL)
  have : IsMarkovKernel κ := ⟨fun x => (L x).property⟩
  have hS : StronglyMeasurable (fun x => ∫ y, f (x, y) ∂κ x) :=
    MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := κ) hf.stronglyMeasurable
  exact hS.measurable
