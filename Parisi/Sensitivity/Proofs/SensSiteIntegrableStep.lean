module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open Parisi MeasureTheory

private theorem sens_site_integrable_of_bounds
    (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (ψ : ℝ → ℝ) (i : V)
    (hψc : Continuous ψ) (hψb : ∀ x, |ψ x| ≤ 2 * |x|)
    (hmagc : Continuous (sensMag (amplitudes p K) (Sum.inl i)))
    (hmag1 : ∀ z, |sensMag (amplitudes p K) (Sum.inl i) z| ≤ 1)
    (hz : Integrable (fun z : Features V → ℝ => z (Sum.inl i))
      (iid (Features V)).toMeasure) :
    Integrable (sensSiteTerm p K ψ i) (sensNoise V) := by
  have h1 : Continuous fun z : Features V → ℝ => ψ (Real.sqrt p.γ * z (Sum.inl i)) :=
    hψc.comp (continuous_const.mul (continuous_apply (Sum.inl i)))
  have hcont : Continuous (sensSiteTerm p K ψ i) := h1.mul hmagc
  have hs : 0 ≤ Real.sqrt p.γ := Real.sqrt_nonneg _
  refine Integrable.mono' ((hz.abs).const_mul (2 * Real.sqrt p.γ))
    hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have habs : |Real.sqrt p.γ * z (Sum.inl i)| = Real.sqrt p.γ * |z (Sum.inl i)| := by
    rw [abs_mul, abs_of_nonneg hs]
  calc ‖sensSiteTerm p K ψ i z‖
      = |ψ (Real.sqrt p.γ * z (Sum.inl i))| * |sensMag (amplitudes p K) (Sum.inl i) z| := by
        rw [Real.norm_eq_abs, sensSiteTerm, abs_mul]
    _ ≤ (2 * |Real.sqrt p.γ * z (Sum.inl i)|) * 1 :=
        mul_le_mul (hψb _) (hmag1 z) (abs_nonneg _) (by positivity)
    _ = (2 * Real.sqrt p.γ) * |z (Sum.inl i)| := by rw [habs]; ring

public theorem SensSiteIntegrableStep : Parisi.SensSiteIntegrableStepStatement := by
  intro hMom hMag hOdd p V _ _ K ψ hψ i
  obtain ⟨hψc, -, hψb⟩ := hOdd ψ hψ
  obtain ⟨hmagc, hmag1, -, -, -, -⟩ := hMag V (amplitudes p K) (Sum.inl i)
  have hz := (hMom (Features V)).1 (Sum.inl i)
  exact sens_site_integrable_of_bounds p V K ψ i hψc hψb hmagc hmag1 hz

end Parisi.Sensitivity.Proofs
