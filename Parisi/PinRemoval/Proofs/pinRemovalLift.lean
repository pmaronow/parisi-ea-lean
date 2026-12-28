module
public import Parisi.PinRemoval.Statements.Cut

namespace Parisi.PinRemoval.Proofs

open MeasureTheory

private theorem integrable_of_dominated_fst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X × Y → ℝ) (M : X → ℝ) (hf : Measurable f) (hM : Integrable M μ)
    (hfM : ∀ a, |f a| ≤ M a.1) : Integrable f (μ.prod ν) :=
  Integrable.mono' (hM.comp_fst ν) hf.aestronglyMeasurable
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hfM a)

private theorem abs_integral_prod_sub_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : X × Y → ℝ) (M : X → ℝ) (K : ℝ)
    (hfi : Integrable f (μ.prod ν)) (hgi : Integrable g (μ.prod ν))
    (hM : Integrable M μ)
    (hK : ∀ x, |(∫ y, f (x,y) ∂ν) - ∫ y, g (x,y) ∂ν| ≤ K * M x) :
    |(∫ x, ∫ y, f (x,y) ∂ν ∂μ) - ∫ x, ∫ y, g (x,y) ∂ν ∂μ| ≤ K * ∫ x, M x ∂μ := by
  have hdiff : (∫ x, ∫ y, f (x,y) ∂ν ∂μ) - ∫ x, ∫ y, g (x,y) ∂ν ∂μ
      = ∫ x, ((∫ y, f (x,y) ∂ν) - ∫ y, g (x,y) ∂ν) ∂μ :=
    (integral_sub hfi.integral_prod_left hgi.integral_prod_left).symm
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∫ x, ((∫ y, f (x,y) ∂ν) - ∫ y, g (x,y) ∂ν) ∂μ‖
      ≤ ∫ x, K * M x ∂μ :=
        norm_integral_le_of_norm_le (hM.const_mul K)
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hK x)
    _ = K * ∫ x, M x ∂μ := integral_const_mul K M

public theorem pinRemovalLift : Parisi.pinRemovalLiftStatement := by
  intro X Y _ _ μ ν _ _ f g M K hf hg hM hfM hgM hK
  have hfi : Integrable f (μ.prod ν) := integrable_of_dominated_fst μ ν f M hf hM hfM
  have hgi : Integrable g (μ.prod ν) := integrable_of_dominated_fst μ ν g M hg hM hgM
  rw [integral_prod f hfi, integral_prod g hgi]
  exact abs_integral_prod_sub_le μ ν f g M K hfi hgi hM hK

end Parisi.PinRemoval.Proofs
