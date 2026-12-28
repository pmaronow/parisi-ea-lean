module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open MeasureTheory
open Parisi Parisi.Local

private theorem gaugeNoise_continuous {V : Type} [Fintype V] [DecidableEq V]
    (σ : Spin V) : Continuous (fun z : Noise V => gaugeNoise σ z) :=
  continuous_pi fun j => continuous_const.mul (continuous_apply j)

private theorem sensAvg_continuous {V : Type} [Fintype V] [DecidableEq V]
    (a : Noise V) (f : Noise V → ℝ)
    (hw : ∀ σ : Spin V, Continuous (fun z => spinWeight a z σ))
    (hf : Continuous f) : Continuous (sensAvg a f) := by
  unfold sensAvg sensThermal
  exact continuous_finsetSum _ fun σ _ =>
    (hw σ).mul (hf.comp (gaugeNoise_continuous σ))

private theorem sqNorm_nonneg' {I : Type} [Fintype I] (z : I → ℝ) : 0 ≤ sqNorm z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sqrt_le_one_add' {s : ℝ} (hs : 0 ≤ s) : Real.sqrt s ≤ 1 + s := by
  nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (Real.sqrt s - 1 / 2)]

public theorem SensAvgRegularStep : Parisi.SensAvgRegularStepStatement := by
  unfold Parisi.SensAvgRegularStepStatement Parisi.SensAvgRegularStatement
  intro hW hG hM V _ _ a L f hf
  have hfT : SensTest L f := hf
  have hL : 0 ≤ L := by
    unfold SensTest at hfT
    exact hfT.1
  have hfc : Continuous f := by
    unfold SensTest at hfT
    exact hfT.2.1
  have hWa := hW V a
  have hcont : Continuous (sensAvg a f) := sensAvg_continuous a f hWa.1 hfc
  have hbound : ∀ z, |sensAvg a f z| ≤ L * Real.sqrt (sqNorm z) := fun z =>
    (hWa.2 z).2.2 (fun σ => f (gaugeNoise σ z)) (L * Real.sqrt (sqNorm z))
      (fun σ => hG V L f hfT σ z)
  have hsq : Integrable (fun z : Noise V => sqNorm z) (sensNoise V) :=
    (hM (Features V)).2
  have hmeas : AEStronglyMeasurable (sensAvg a f) (sensNoise V) :=
    hcont.aestronglyMeasurable
  have hint : Integrable (sensAvg a f) (sensNoise V) := by
    refine Integrable.mono' (g := fun z => L * (1 + sqNorm z))
      (((integrable_const (1 : ℝ)).add hsq).const_mul L) hmeas
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    refine (hbound z).trans ?_
    exact mul_le_mul_of_nonneg_left (sqrt_le_one_add' (sqNorm_nonneg' z)) hL
  have hint2 : Integrable (fun z => sensAvg a f z ^ 2) (sensNoise V) := by
    refine Integrable.mono' (g := fun z => L ^ 2 * sqNorm z)
      (hsq.const_mul (L ^ 2)) (hcont.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h2 : Real.sqrt (sqNorm z) ^ 2 = sqNorm z := Real.sq_sqrt (sqNorm_nonneg' z)
    calc sensAvg a f z ^ 2 = |sensAvg a f z| ^ 2 := (sq_abs _).symm
      _ ≤ (L * Real.sqrt (sqNorm z)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hbound z) 2
      _ = L ^ 2 * sqNorm z := by rw [mul_pow, h2]
  exact ⟨hcont, hint, hint2, hbound⟩

end Parisi.Sensitivity.Proofs
