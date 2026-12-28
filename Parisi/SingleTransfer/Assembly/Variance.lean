module
public import Parisi.SingleTransfer.Statements.Variance

public section
open MeasureTheory
namespace Parisi
open Spatial Local Parisi.ST

theorem StAtPlus_of_density (ga : StGaugeActionStatement) (sy : StPathSymStatement)
    (mass : StMassStatement) (iidD : StIidDensityStatement) (density : StDensityStatement)
    (line : StLineStatement) (transfer : StTransferPlusStatement) : StAtPlusStatement := by
  intro p d L hp hm s hs
  have hg : GaugePath p d L s := fun τ => sy p (ga p τ) s
  let P : Law (Inputs d L → ℝ) := ⟨plusMeasure p d L s, mass p d L hp hm s hs hg⟩
  obtain ⟨hU, hcurv, _⟩ := (hp.1 s hs).2 (allPlus (Torus d L))
  refine ⟨P, ⟨_, hU, ?_, density p s P rfl hU (iidD _)⟩, transfer p hp s hs hg P rfl⟩
  intro x v
  rw [one_mul, ← line _ _ hU]
  exact hcurv x v

theorem StScore_of_lip (g : StFieldGaugeStatement) (l : StFieldLipStatement)
    (center : StCenterStatement) : StScoreStatement := by
  intro bl p d L ha s h
  obtain ⟨P, hstrong, ht⟩ := h
  obtain ⟨hi, hv⟩ := (bl _ P 1 one_pos hstrong).2 _ _ (Real.sqrt_nonneg _) (l p d L ha)
  have hn : 0 ≤ nSites d L := Nat.cast_nonneg _
  have hk : 0 ≤ kappa d := (Real.exp_pos _).le
  rw [one_mul, Real.sq_sqrt (mul_nonneg hn hk)] at hv
  exact center p s P ht _ _ (g d L).1 (g d L).2 hi hv

theorem StEnergy_of_integral (meanB : StBoundMeanStatement) (ener : StEnergyIntStatement)
    (center : StCenterStatement) : StEnergyStatement := by
  intro bl p d L hm s hs h f u hb hg hu
  obtain ⟨P, hstrong, ht⟩ := h
  obtain ⟨hi, he⟩ := meanB p hm s hs P ht u hu.1
  obtain ⟨hsq, hint, hle⟩ := ener P f u hb hu hi
  have hv := (bl _ P 1 one_pos hstrong).1 _ hu.2.1 hsq hint
  rw [one_mul] at hv
  exact center p s P ht (liftObs f) _ (fun τ z σ => hg τ (noisePart z) σ)
    hu.2.1.continuous.measurable hsq (hv.trans (hle.trans_eq he))

end Parisi
