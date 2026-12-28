module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory Set
open Parisi

private theorem siteTerm_refresh {V : Type} [Fintype V] [DecidableEq V]
    (hRefresh : SensRefreshStatement) (p : Parameters) (K : Profile V) (ψ : ℝ → ℝ) (i : V)
    (hInt : Integrable (sensSiteTerm p K ψ i) (sensNoise V))
    (hMeas : Measurable (sensSiteTerm p K ψ i)) :
    ∫ z, sensSiteTerm p K ψ i z ∂sensNoise V =
      ∫ x, ∫ z, sensSiteTerm p K ψ i (Function.update z (Sum.inl i) x) ∂sensNoise V ∂standard := by
  have : IsProbabilityMeasure standard :=
    inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  have hT := hRefresh (Features V) (Sum.inl i)
  have hH : Integrable (fun y : (Features V → ℝ) × ℝ =>
      sensSiteTerm p K ψ i (Function.update y.1 (Sum.inl i) y.2))
      ((iid (Features V)).toMeasure.prod standard) :=
    hT.integrable_comp_of_integrable hInt
  have hmap : ∫ z, sensSiteTerm p K ψ i z ∂(Measure.map
      (fun y : (Features V → ℝ) × ℝ => Function.update y.1 (Sum.inl i) y.2)
      ((iid (Features V)).toMeasure.prod standard)) =
      ∫ y, sensSiteTerm p K ψ i (Function.update y.1 (Sum.inl i) y.2)
        ∂((iid (Features V)).toMeasure.prod standard) :=
    integral_map hT.measurable.aemeasurable hMeas.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  rw [hmap]
  exact integral_prod_symm _ hH

private theorem siteTerm_fiber {V : Type} [Fintype V] [DecidableEq V] (p : Parameters)
    (K : Profile V) (ψ : ℝ → ℝ) (i : V) (hψ0 : ψ 0 = 0) (x : ℝ) :
    ∫ z, sensSiteTerm p K ψ i (Function.update z (Sum.inl i) x) ∂sensNoise V =
      ψ (Real.sqrt p.γ * x) * sensResponse p K i (Real.sqrt p.γ * x) := by
  by_cases hs : Real.sqrt p.γ = 0
  · have hz : ψ (Real.sqrt p.γ * x) = 0 := by rw [hs, zero_mul, hψ0]
    have hzero : ∀ z : Noise V,
        sensSiteTerm p K ψ i (Function.update z (Sum.inl i) x) = 0 := by
      intro z
      unfold sensSiteTerm
      rw [Function.update_self, hz, zero_mul]
    simp only [hzero, integral_zero, hz, zero_mul]
  · have hpin : ∀ z : Noise V,
        sensPin p i (Real.sqrt p.γ * x) z = Function.update z (Sum.inl i) x := by
      intro z
      unfold sensPin
      rw [mul_div_cancel_left₀ x hs]
    have hresp : sensResponse p K i (Real.sqrt p.γ * x) =
        ∫ z, sensMag (amplitudes p K) (Sum.inl i) (Function.update z (Sum.inl i) x)
          ∂sensNoise V := by
      unfold sensResponse
      simp only [hpin]
    have hsite : ∀ z : Noise V,
        sensSiteTerm p K ψ i (Function.update z (Sum.inl i) x) =
          ψ (Real.sqrt p.γ * x) *
            sensMag (amplitudes p K) (Sum.inl i) (Function.update z (Sum.inl i) x) := by
      intro z
      unfold sensSiteTerm
      rw [Function.update_self]
    rw [hresp]
    simp only [hsite]
    rw [integral_const_mul]

public theorem SensRecombineStep : Parisi.SensRecombineStepStatement := by
  intro hRefresh hSite hLaw hMag hResp hOdd p V _ _ K ψ hψ i
  obtain ⟨hψc, hψ0, -⟩ := hOdd ψ hψ
  have : IsProbabilityMeasure standard :=
    inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  have hc : Continuous (fun z : Noise V => Real.sqrt p.γ * z (Sum.inl i)) :=
    continuous_const.mul (continuous_apply (Sum.inl i))
  have hψm : Measurable (fun z : Noise V => ψ (Real.sqrt p.γ * z (Sum.inl i))) :=
    (hψc.comp hc).measurable
  have hHm : Measurable (sensSiteTerm p K ψ i) :=
    hψm.mul (hMag V (amplitudes p K) (Sum.inl i)).1.measurable
  have hInt : Integrable (sensSiteTerm p K ψ i) (sensNoise V) :=
    hSite p V K ψ hψ i
  have hF : Measurable (fun h : ℝ => ψ h * sensResponse p K i h) :=
    hψc.measurable.mul (hResp hMag p V K i).1
  have hfield : ∫ h, ψ h * sensResponse p K i h ∂(gaussianReal 0 p.γ.toNNReal) =
      ∫ x, ψ (Real.sqrt p.γ * x) * sensResponse p K i (Real.sqrt p.γ * x) ∂standard := by
    rw [← (hLaw p).map_eq]
    exact integral_map (hLaw p).measurable.aemeasurable hF.aestronglyMeasurable
  rw [siteTerm_refresh hRefresh p K ψ i hInt hHm]
  simp only [siteTerm_fiber p K ψ i hψ0]
  exact hfield.symm

end Parisi.Sensitivity.Proofs
