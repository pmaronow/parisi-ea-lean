module
public import Parisi.SingleTransfer.Statements.Variance

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set
open scoped ContDiff

private lemma integrable_sq_of_bound {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsFiniteMeasure μ] {g : Ξ → ℝ} {B : ℝ} (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun x => g x ^ 2) μ := by
  refine Integrable.mono' (integrable_const (B ^ 2)) (hg.pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := abs_le.mp (hB x)
  exact sq_le_sq' h.1 h.2

private lemma energyGrad_continuous {I : Type} [Fintype I] [DecidableEq I]
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous (Parisi.Local.energyGrad F) := by
  unfold Parisi.Local.energyGrad
  have hd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  exact continuous_finsetSum _ fun _ _ => (hd.clm_apply continuous_const).pow 2

private lemma energyGrad_nonneg {I : Type} [Fintype I] [DecidableEq I]
    (F : (I → ℝ) → ℝ) (x : I → ℝ) : 0 ≤ Parisi.Local.energyGrad F x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

public theorem StEnergyInt : Parisi.StEnergyIntStatement := by
  intro d L P f u hf hE hu
  unfold Parisi.ST.Bdd at hf
  obtain ⟨B, hB⟩ := hf
  unfold Parisi.ST.EnergyControl at hE
  obtain ⟨-, hC, hbound⟩ := hE
  have hmeas : Measurable (Parisi.ST.plusEval (Parisi.ST.liftObs f)) :=
    hC.continuous.measurable
  have hbdd : ∀ z, |Parisi.ST.plusEval (Parisi.ST.liftObs f) z| ≤ B :=
    fun z => hB (Parisi.Spatial.noisePart z) (Parisi.Local.allPlus _)
  have hsq : Integrable (fun z => Parisi.ST.plusEval (Parisi.ST.liftObs f) z ^ 2) P.toMeasure :=
    integrable_sq_of_bound hmeas hbdd
  have hgrad : Integrable (Parisi.Local.energyGrad (Parisi.ST.plusEval (Parisi.ST.liftObs f)))
      P.toMeasure := by
    refine Integrable.mono' hu (energyGrad_continuous hC).measurable.aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (energyGrad_nonneg _ z)]
    exact hbound z
  exact ⟨hsq, hgrad, integral_mono hgrad hu (fun z => hbound z)⟩

end Parisi.SingleTransfer.Proofs
