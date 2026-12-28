module
public import Parisi.Concentration.Statements.Entropy
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section

open MeasureTheory Parisi.Local

namespace Parisi.Concentration.Proofs

private theorem energyGrad_measurable {n : ℕ} (Z : (Fin n → ℝ) → ℝ) :
    Measurable (energyGrad Z) := by
  unfold energyGrad
  exact Finset.measurable_sum _ fun i _ => (measurable_fderiv_apply_const ℝ Z _).pow_const 2

private theorem energyGrad_nonneg' {n : ℕ} (Z : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ energyGrad Z x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem pointwise_bound {n : ℕ} (Z : (Fin n → ℝ) → ℝ) (L a : ℝ)
    (hG : ∀ x, energyGrad Z x ≤ L ^ 2)
    (hId : ∀ x, energyGrad (concTilt (a / 2) Z) x = a ^ 2 / 4 * concTilt a Z x * energyGrad Z x)
    (x : Fin n → ℝ) :
    energyGrad (concTilt (a / 2) Z) x ≤ a ^ 2 * L ^ 2 / 4 * concTilt a Z x := by
  have hpos : 0 ≤ concTilt a Z x := (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (hG x) (mul_nonneg (by positivity : (0:ℝ) ≤ a ^ 2 / 4) hpos)
  rw [hId x]
  calc a ^ 2 / 4 * concTilt a Z x * energyGrad Z x
      ≤ a ^ 2 / 4 * concTilt a Z x * L ^ 2 := h
    _ = a ^ 2 * L ^ 2 / 4 * concTilt a Z x := by ring

public theorem ConcEnergy : Parisi.ConcEnergyStatement := by
  intro n Q Z L a hG hB hI hId
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, |concTilt a Z x| ≤ B := hB
  have hpt : ∀ x, energyGrad (concTilt (a / 2) Z) x ≤ a ^ 2 * L ^ 2 / 4 * concTilt a Z x :=
    fun x => pointwise_bound Z L a hG hId x
  have hnn : ∀ x, 0 ≤ energyGrad (concTilt (a / 2) Z) x :=
    fun x => energyGrad_nonneg' _ x
  have hmeas : Measurable (energyGrad (concTilt (a / 2) Z)) := energyGrad_measurable _
  have hgI : Integrable (fun x => a ^ 2 * L ^ 2 / 4 * concTilt a Z x) Q.toMeasure :=
    hI.const_mul _
  have hFI : Integrable (energyGrad (concTilt (a / 2) Z)) Q.toMeasure := by
    refine Integrable.mono' hgI hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hnn x)]
    exact hpt x
  refine ⟨⟨a ^ 2 * L ^ 2 / 4 * B, fun x => ?_⟩, hFI, ?_⟩
  · have hHB : concTilt a Z x ≤ B := (le_abs_self _).trans (hB x)
    exact le_trans (hpt x) (mul_le_mul_of_nonneg_left hHB (by positivity))
  · have hle : ∫ x, energyGrad (concTilt (a / 2) Z) x ∂Q.toMeasure ≤
        ∫ x, a ^ 2 * L ^ 2 / 4 * concTilt a Z x ∂Q.toMeasure :=
      integral_mono hFI hgI hpt
    rw [integral_const_mul] at hle
    calc 2 * ∫ x, energyGrad (concTilt (a / 2) Z) x ∂Q.toMeasure
        ≤ 2 * (a ^ 2 * L ^ 2 / 4 * ∫ x, concTilt a Z x ∂Q.toMeasure) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = a ^ 2 * L ^ 2 / 2 * ∫ x, concTilt a Z x ∂Q.toMeasure := by ring

end Parisi.Concentration.Proofs
