module
public import Parisi.WindowWeights.Statements.Integrals
public import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Parisi.WindowWeights.Proofs

open MeasureTheory ProbabilityTheory

private theorem integrable_of_bounded_prob {Y : Type} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {f : Y → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ s, |f s| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hC s)

private theorem abs_integral_le_of_bounded_prob {Y : Type} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (f : Y → ℝ)
    (C : ℝ) (hC : ∀ s, |f s| ≤ C) : ‖∫ s, f s ∂μ‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hC s)
  rw [probReal_univ, mul_one] at h
  exact h

private theorem measurable_family_toMeasure {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {K : X → ProbabilityMeasure Y} (hK : Measurable K) :
    Measurable (fun x => (K x).toMeasure) :=
  measurable_subtype_coe.comp hK

public theorem wwBoundedIntegrals : Parisi.wwBoundedIntegralsStatement := by
  unfold Parisi.wwBoundedIntegralsStatement
  intro X Y _ _ P K f C hK hf hC
  have hmeas : Measurable (fun x => (K x).toMeasure) := measurable_family_toMeasure hK
  let κ : ProbabilityTheory.Kernel X Y := ⟨fun x => (K x).toMeasure, hmeas⟩
  have hint : ∀ x, Integrable f (K x).toMeasure := fun x =>
    integrable_of_bounded_prob (K x).toMeasure hf C hC
  have hsm : StronglyMeasurable (fun x => ∫ s, f s ∂κ x) :=
    (hf.stronglyMeasurable).integral_kernel (κ := κ)
  have hmeasInner : Measurable (fun x => ∫ s, f s ∂(K x).toMeasure) := hsm.measurable
  have hbound : ∀ x, ‖∫ s, f s ∂(K x).toMeasure‖ ≤ C := fun x =>
    abs_integral_le_of_bounded_prob (K x).toMeasure f C hC
  refine ⟨hint, hmeasInner, ?_⟩
  exact Integrable.of_bound hmeasInner.aestronglyMeasurable C (ae_of_all _ hbound)

end Parisi.WindowWeights.Proofs
