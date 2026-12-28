module
public import Parisi.GuerraFinite.Statements.Exchange

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

public theorem GFJointInt : Parisi.GFJointIntStatement := by
  intro V Ω _ _ _ r h m μ _ H hctrl hmeas
  obtain ⟨_, K, hK⟩ := hctrl

  have hfib : ∀ w : Parisi.Law (Parisi.Cascade.Branches r),
      Integrable (fun ω => Parisi.gfJoint h H (w, ω)) μ := by
    intro w
    exact (hK (Parisi.gfRef h w)).1

  have hbound : ∀ w : Parisi.Law (Parisi.Cascade.Branches r),
      (∫ ω, ‖Parisi.gfJoint h H (w, ω)‖ ∂μ) ≤ K := by
    intro w
    have h2 := (hK (Parisi.gfRef h w)).2
    have h3 : (∫ ω, ‖Parisi.gfJoint h H (w, ω)‖ ∂μ) =
        ∫ ω, |Real.log (Parisi.gfExp (Parisi.gfRef h w) H ω)| ∂μ := rfl
    rw [h3]
    exact h2

  have hnorm : Measurable (fun p : Parisi.Law (Parisi.Cascade.Branches r) × Ω =>
      ‖Parisi.gfJoint h H p‖) := hmeas.norm
  have hgm : StronglyMeasurable (fun w : Parisi.Law (Parisi.Cascade.Branches r) =>
      ∫ ω, ‖Parisi.gfJoint h H (w, ω)‖ ∂μ) :=
    hnorm.stronglyMeasurable.integral_prod_right'

  have hint : Integrable (fun w : Parisi.Law (Parisi.Cascade.Branches r) =>
      ∫ ω, ‖Parisi.gfJoint h H (w, ω)‖ ∂μ) (Parisi.Cascade.weightLaw m).toMeasure := by
    refine Integrable.of_bound hgm.aestronglyMeasurable K ?_
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    exact hbound w
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall hfib, ?_⟩
  exact hint

end Parisi.GuerraFinite.Proofs
