module
public import Parisi.SiteSwap.Statements.Sampling
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace Parisi.SiteSwap.Proofs

open MeasureTheory ProbabilityTheory

noncomputable section

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]

private def mixKernel (k : Ω → ProbabilityMeasure X) (hk : Measurable k) : Kernel Ω X :=
  ⟨fun ω => (k ω).toMeasure, measurable_subtype_coe.comp hk⟩

private theorem mixKernel_apply (k : Ω → ProbabilityMeasure X) (hk : Measurable k) (ω : Ω) :
    mixKernel k hk ω = (k ω).toMeasure :=
  rfl

private instance mixKernel_isMarkov (k : Ω → ProbabilityMeasure X) (hk : Measurable k) :
    IsMarkovKernel (mixKernel k hk) :=
  ⟨fun ω => (k ω).prop⟩

private theorem mix_of_kernel (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Kernel Ω X)
    [IsMarkovKernel κ] {F : X → ℝ} (hF : Measurable F) (hint : Integrable F (κ ∘ₘ μ)) :
    Measurable (fun ω => ∫ x, F x ∂κ ω) ∧
      Integrable (fun ω => ∫ x, F x ∂κ ω) μ ∧
      ∫ x, F x ∂(κ ∘ₘ μ) = ∫ ω, ∫ x, F x ∂κ ω ∂μ := by
  have hsm : StronglyMeasurable (fun ω => ∫ x, F x ∂κ ω) :=
    StronglyMeasurable.integral_kernel hF.stronglyMeasurable
  have hcomp : Integrable F ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact hint
  have hout : Integrable (fun ω => ∫ x, F x ∂κ ω) ((Kernel.const Unit μ) ()) :=
    hcomp.integral_comp
  rw [Kernel.const_apply] at hout
  refine ⟨hsm.measurable, hout, ?_⟩
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hcomp, Kernel.const_apply]

public theorem siteSwapMixture : Parisi.siteSwapMixtureStatement := by
  intro Ω X _ _ μ _ k hk
  have : IsMarkovKernel (mixKernel k hk) := mixKernel_isMarkov k hk
  refine ⟨⟨(mixKernel k hk) ∘ₘ μ, inferInstance⟩, fun F hF hint => ?_⟩
  exact mix_of_kernel μ (mixKernel k hk) hF hint

end

end Parisi.SiteSwap.Proofs
