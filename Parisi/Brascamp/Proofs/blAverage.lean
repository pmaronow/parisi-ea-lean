module
public import Parisi.Brascamp.Statements.Limit

open MeasureTheory
open scoped ContDiff

namespace Parisi.Brascamp.Proofs

private theorem energyGrad_continuous_of_contDiff {I : Type} [Fintype I] [DecidableEq I]
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous (Parisi.Local.energyGrad F) := by
  unfold Parisi.Local.energyGrad
  have hd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  exact continuous_finsetSum _ fun _ _ => (hd.clm_apply continuous_const).pow 2

private theorem energyGrad_nonneg_of_any {I : Type} [Fintype I] [DecidableEq I]
    (F : (I → ℝ) → ℝ) (x : I → ℝ) : 0 ≤ Parisi.Local.energyGrad F x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

public theorem blAverage : Parisi.blAverageStatement := by
  intro I _ _ P L f hf hbound
  have hcont : Continuous (Parisi.Local.energyGrad f) :=
    energyGrad_continuous_of_contDiff hf
  have hmeas : AEStronglyMeasurable (Parisi.Local.energyGrad f) P.toMeasure :=
    hcont.aestronglyMeasurable
  have hint : Integrable (Parisi.Local.energyGrad f) P.toMeasure := by
    refine Integrable.mono' (integrable_const (L ^ 2)) hmeas ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (energyGrad_nonneg_of_any f x)]
    exact hbound x
  refine ⟨hint, ?_⟩
  calc (∫ x, Parisi.Local.energyGrad f x ∂P.toMeasure)
      ≤ ∫ _x, L ^ 2 ∂P.toMeasure :=
        integral_mono hint (integrable_const (L ^ 2)) (fun x => hbound x)
    _ = L ^ 2 := by simp

end Parisi.Brascamp.Proofs
