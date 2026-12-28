module
public import Parisi.PinCoefficients.Statements.Translate

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

public theorem PCGridChangeVariables : Parisi.PCGridChangeVariablesStatement := by
  intro X _ μ T r hT hr hnn hmap G hG
  have hρ : Measurable (fun x => ENNReal.ofReal (r x)) :=
    ENNReal.measurable_ofReal.comp hr
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (r x) < ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hsmulI : Integrable (fun x => (ENNReal.ofReal (r x)).toReal • G x) μ ↔
      Integrable (fun x => r x * G x) μ :=
    integrable_congr (Filter.Eventually.of_forall fun x => by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hnn x)])
  have hGm : AEStronglyMeasurable G (μ.map T) := hG.aestronglyMeasurable
  have hTm : AEMeasurable T μ := hT.aemeasurable
  have hG' : Integrable G (μ.map T) ↔ Integrable (fun x => r x * G x) μ := by
    rw [hmap, integrable_withDensity_iff_integrable_smul' hρ hfin]
    exact hsmulI
  have hint : Integrable (fun x => G (T x)) μ ↔ Integrable (fun x => r x * G x) μ :=
    (integrable_map_measure hGm hTm).symm.trans hG'
  refine ⟨hint, ?_⟩
  have h1 : ∫ x, G (T x) ∂μ = ∫ y, G y ∂(μ.map T) :=
    (integral_map hTm hGm).symm
  rw [h1, hmap, integral_withDensity_eq_integral_toReal_smul hρ hfin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hnn x)])

end Parisi.PinCoefficients.Proofs
