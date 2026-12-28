module
public import Parisi.CavityEvaluation.Statements.Limit
public import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory ProbabilityTheory

private theorem measurable_ceError_of (n : ℕ) (h : ℝ) (hprod : Measurable (Parisi.ceProduct n))
    (hlog : Measurable (Parisi.ceLog n h)) (hlim : Measurable (Parisi.ceLimitLog h)) :
    Measurable (Parisi.ceError n h) := by
  let κ : Kernel (Parisi.Law ℝ) (Fin n → ℝ) := ⟨Parisi.ceProduct n, hprod⟩
  have : IsMarkovKernel κ :=
    ⟨fun ν => inferInstanceAs (IsProbabilityMeasure (Parisi.ceProduct n ν))⟩
  have habs : Measurable (fun t : ℝ => |t|) := (continuous_abs : Continuous fun t : ℝ => |t|).measurable
  have hf : Measurable (fun p : Parisi.Law ℝ × (Fin n → ℝ) =>
      |Parisi.ceLog n h p.2 - Parisi.ceLimitLog h p.1|) :=
    habs.comp ((hlog.comp measurable_snd).sub (hlim.comp measurable_fst))
  have hsm : StronglyMeasurable (fun ν : Parisi.Law ℝ =>
      ∫ x, |Parisi.ceLog n h x - Parisi.ceLimitLog h ν| ∂κ ν) :=
    MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := κ) hf.stronglyMeasurable
  exact hsm.measurable

public theorem ceErrorMeasurable : Parisi.ceErrorMeasurableStatement := by
  unfold Parisi.ceErrorMeasurableStatement
  intro n h hprod hlog hlim
  exact measurable_ceError_of n h hprod hlog hlim

end Parisi.CavityEvaluation.Proofs
