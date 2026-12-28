module
public import Parisi.PinLikelihood.Statements.Change

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory
open scoped ENNReal

private theorem plTransport_aux
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℝ) (A : Ω → Ω)
    (hu : Measurable u) (hnn : ∀ z, 0 ≤ u z)
    (hA : MeasurePreserving A (Parisi.plWeighted μ u) μ)
    (H : Ω → ℝ) (hH : Measurable H) (hHi : Integrable H μ) :
    Integrable (fun z => u z * H (A z)) μ ∧
      (∫ z, u z * H (A z) ∂μ) = ∫ z, H z ∂μ := by
  have hA' : MeasurePreserving A (μ.withDensity fun z => ENNReal.ofReal (u z)) μ := hA
  have hf : Measurable (fun z => ENNReal.ofReal (u z)) :=
    ENNReal.measurable_ofReal.comp hu
  have hfin : ∀ᵐ z ∂μ, ENNReal.ofReal (u z) < ∞ :=
    ae_of_all μ fun z => ENNReal.ofReal_lt_top

  have hint : Integrable (H ∘ A) (μ.withDensity fun z => ENNReal.ofReal (u z)) :=
    hA'.integrable_comp_of_integrable hHi
  have hsmul : (fun z => (ENNReal.ofReal (u z)).toReal • (H ∘ A) z)
      = fun z => u z * H (A z) := by
    funext z
    simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (hnn z)]
  have hint' : Integrable (fun z => u z * H (A z)) μ := by
    have h := (integrable_withDensity_iff_integrable_smul' hf hfin).mp hint
    rw [← hsmul]
    exact h

  have hmapH : (∫ z, H (A z) ∂(μ.withDensity fun z => ENNReal.ofReal (u z)))
      = ∫ z, H z ∂μ := by
    have h := integral_map (μ := μ.withDensity fun z => ENNReal.ofReal (u z)) (φ := A)
      hA'.measurable.aemeasurable (f := H) hH.aestronglyMeasurable
    rw [hA'.map_eq] at h
    exact h.symm
  have hdens : (∫ z, H (A z) ∂(μ.withDensity fun z => ENNReal.ofReal (u z)))
      = ∫ z, (ENNReal.ofReal (u z)).toReal • H (A z) ∂μ :=
    integral_withDensity_eq_integral_toReal_smul hf hfin (fun z => H (A z))
  have hfun : (fun z => u z * H (A z))
      = fun z => (ENNReal.ofReal (u z)).toReal • H (A z) := by
    funext z
    rw [ENNReal.toReal_ofReal (hnn z), smul_eq_mul]
  refine ⟨hint', ?_⟩
  rw [hfun]
  exact hdens.symm.trans hmapH

public theorem plTransport : Parisi.plTransportStatement := by
  intro Ω inst μ u A hu hnn hA H hH hHi
  exact plTransport_aux Ω μ u A hu hnn hA H hH hHi

end Parisi.PinLikelihood.Proofs
