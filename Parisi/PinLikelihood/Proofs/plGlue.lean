module
public import Parisi.PinLikelihood.Statements.Change

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

public theorem plGlue : Parisi.plGlueStatement := by
  intro hsplit hiid V E _ _ u A hu hiu hA H hH hbd hfib
  have hmp := hsplit hiid V E
  have hG : Measurable (fun z => u z * H (A z)) := hu.mul (hH.comp hA)
  have hGbound : ∀ z, ‖u z * H (A z)‖ ≤ ‖u z‖ := fun z => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hbd _)
  have hGint : Integrable (fun z => u z * H (A z)) (iid (V ⊕ E)).toMeasure :=
    Integrable.mono' hiu.norm hG.aestronglyMeasurable (Filter.Eventually.of_forall hGbound)
  have hHint : Integrable H (iid (V ⊕ E)).toMeasure :=
    (integrable_const (1 : ℝ)).mono' hH.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hbd z)
  have hGpull : Integrable (fun w : (V → ℝ) × (E → ℝ) =>
      u (Sum.elim w.1 w.2) * H (A (Sum.elim w.1 w.2)))
      ((iid V).toMeasure.prod (iid E).toMeasure) :=
    hmp.integrable_comp_of_integrable hGint
  have hHpull : Integrable (fun w : (V → ℝ) × (E → ℝ) => H (Sum.elim w.1 w.2))
      ((iid V).toMeasure.prod (iid E).toMeasure) :=
    hmp.integrable_comp_of_integrable hHint
  have eL : (∫ z, u z * H (A z) ∂(iid (V ⊕ E)).toMeasure) =
      ∫ w : (V → ℝ) × (E → ℝ), u (Sum.elim w.1 w.2) * H (A (Sum.elim w.1 w.2))
        ∂((iid V).toMeasure.prod (iid E).toMeasure) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable
  have eR : (∫ z, H z ∂(iid (V ⊕ E)).toMeasure) =
      ∫ w : (V → ℝ) × (E → ℝ), H (Sum.elim w.1 w.2)
        ∂((iid V).toMeasure.prod (iid E).toMeasure) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hH.aestronglyMeasurable
  rw [eL, eR, integral_prod_symm _ hGpull, integral_prod_symm _ hHpull]
  congr 1
  funext e
  exact hfib e

end Parisi.PinLikelihood.Proofs
