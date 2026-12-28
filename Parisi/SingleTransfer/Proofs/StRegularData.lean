module
public import Parisi.SingleTransfer.Statements.Orbit

open scoped ContDiff

namespace Parisi.SingleTransfer.Proofs

private theorem stEnergyGrad_nonneg {I : Type} [Fintype I] [DecidableEq I]
    (g : (I → ℝ) → ℝ) (x : I → ℝ) : 0 ≤ Parisi.Local.energyGrad g x := by
  unfold Parisi.Local.energyGrad
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private theorem stUncurry_measurable {d : Parisi.Dim} {L : Parisi.Side}
    (f : Parisi.ST.Obs d L) (hsmooth : ∀ σ, ContDiff ℝ ∞ fun w => f w σ) :
    Measurable (Function.uncurry f) :=
  measurable_from_prod_countable_left fun σ => (hsmooth σ).continuous.measurable

public theorem StRegularData : Parisi.StRegularDataStatement := by
  intro d L f b hreg
  obtain ⟨_, hsmooth, hmeas, ⟨B, hB⟩, hgrad⟩ := hreg

  have hnonneg : ∀ w, 0 ≤ b w := fun w =>
    le_trans (stEnergyGrad_nonneg _ w) (hgrad w (fun _ => true))
  refine ⟨stUncurry_measurable f hsmooth, ?_, MeasureTheory.integral_nonneg hnonneg⟩
  unfold Parisi.ST.Sizes
  refine ⟨hmeas, max B 0, fun w => ?_⟩
  rw [abs_of_nonneg (hnonneg w)]
  exact le_trans (hB w) (le_max_left B 0)

end Parisi.SingleTransfer.Proofs
