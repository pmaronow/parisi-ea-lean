module
public import Parisi.FiniteRecursion.Statements.Tail

open MeasureTheory Set

namespace Parisi.FiniteRecursion.Proofs

private theorem integral_shift_eq {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f g : X → ℝ) (a : ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x - g x - a) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) - a := by
  have h1 : Integrable (fun x => f x - g x) μ := hf.sub hg
  have h2 : Integrable (fun _ : X => a) μ := integrable_const a
  rw [integral_sub h1 h2, integral_sub hf hg, integral_const, probReal_univ, one_smul]

public theorem AverageBounds : Parisi.FiniteRecursion.AverageBoundsStatement := by
  intro X _ μ _ f g k a hf hg hk hae
  have hh : Integrable (fun x => f x - g x - a) μ := (hf.sub hg).sub (integrable_const a)
  have hint := integral_shift_eq μ f g a hf hg
  have hnn : 0 ≤ ∫ x, (f x - g x - a) ∂μ :=
    integral_nonneg_of_ae (hae.mono fun x hx => hx.1)
  have hle : ∫ x, (f x - g x - a) ∂μ ≤ ∫ x, k x ∂μ :=
    integral_mono_ae hh hk (hae.mono fun x hx => hx.2)
  rw [hint] at hnn hle
  exact ⟨hnn, hle⟩

end Parisi.FiniteRecursion.Proofs
