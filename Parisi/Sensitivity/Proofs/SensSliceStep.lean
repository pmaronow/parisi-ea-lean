module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

private instance sensStandard_isProbability : IsProbabilityMeasure Parisi.standard := by
  unfold Parisi.standard
  infer_instance

private theorem sensSlice_of_refresh
    {I : Type} [Fintype I] [DecidableEq I] (j : I)
    (F : (I → ℝ) → ℝ) (hF : Measurable F) (hint : Integrable F (Parisi.iid I).toMeasure)
    (hR : MeasurePreserving (fun y : (I → ℝ) × ℝ => Function.update y.1 j y.2)
      ((Parisi.iid I).toMeasure.prod Parisi.standard) (Parisi.iid I).toMeasure) :
    (∫ z, F z ∂(Parisi.iid I).toMeasure) =
      ∫ z, ∫ x, F (Function.update z j x) ∂Parisi.standard ∂(Parisi.iid I).toMeasure := by
  have hcomp : Integrable (fun y : (I → ℝ) × ℝ => F (Function.update y.1 j y.2))
      ((Parisi.iid I).toMeasure.prod Parisi.standard) :=
    hR.integrable_comp_of_integrable hint
  have hmap := integral_map (μ := (Parisi.iid I).toMeasure.prod Parisi.standard)
    hR.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hR.map_eq] at hmap
  rw [hmap]
  exact integral_prod (fun y : (I → ℝ) × ℝ => F (Function.update y.1 j y.2)) hcomp

public theorem SensSliceStep : Parisi.SensSliceStepStatement := by
  intro hR I _ _ j F hF hint
  exact sensSlice_of_refresh j F hF hint (hR I j)

end Parisi.Sensitivity.Proofs
