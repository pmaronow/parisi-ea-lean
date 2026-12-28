module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private lemma residual_diff_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} {A : ℝ} (hf : Measurable f) (hg : Integrable g μ)
    (hh : Integrable h μ) (hbd : ∀ x, |f x - g x| ≤ A * h x) :
    Integrable (fun x => f x - g x) μ := by
  refine Integrable.mono' (hh.const_mul A) (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hbd x

private lemma residual_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} {A : ℝ} (hf : Measurable f) (hg : Integrable g μ)
    (hh : Integrable h μ) (hbd : ∀ x, |f x - g x| ≤ A * h x) :
    Integrable f μ := by
  have hdiff := residual_diff_integrable hf hg hh hbd
  refine (hdiff.add hg).congr (Filter.Eventually.of_forall fun x => ?_)
  exact sub_add_cancel (f x) (g x)

private lemma residual_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} {A M : ℝ} (hf : Measurable f) (hg : Integrable g μ)
    (hh : Integrable h μ) (hM : (∫ x, h x ∂μ) ≤ M) (hA : 0 ≤ A)
    (hbd : ∀ x, |f x - g x| ≤ A * h x) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ A * M := by
  have hfi : Integrable f μ := residual_integrable hf hg hh hbd
  have hdiff : Integrable (fun x => f x - g x) μ := residual_diff_integrable hf hg hh hbd
  have hsub : (∫ x, f x ∂μ) - (∫ x, g x ∂μ) = ∫ x, (f x - g x) ∂μ :=
    (integral_sub hfi hg).symm
  rw [hsub]
  calc |∫ x, (f x - g x) ∂μ|
      ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, A * h x ∂μ :=
        integral_mono hdiff.abs (hh.const_mul A) (fun x => hbd x)
    _ = A * ∫ x, h x ∂μ := integral_const_mul A h
    _ ≤ A * M := mul_le_mul_of_nonneg_left hM hA

public theorem PCResidual : Parisi.PCResidualStatement := by
  intro X _ μ f g h A M hf hg hh hM hA hbd
  exact ⟨residual_integrable hf hg hh hbd, residual_bound hf hg hh hM hA hbd⟩

end Parisi.PinCoefficients.Proofs
