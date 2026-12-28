module
public import Parisi.AuxPath.Statements.Response

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath

private lemma coef_nonneg_of_abs_le {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ 1 + m ∧ 0 ≤ 1 - m := by
  have h := abs_le.mp hm
  constructor <;> linarith [h.1, h.2]

private lemma pairDen_pos_of_abs_le {m : ℝ} (hm : |m| ≤ 1) (t : ℝ) :
    0 < pairDen m t := by
  obtain ⟨h1, h2⟩ := coef_nonneg_of_abs_le hm
  have hA : 0 ≤ (1 + m) * Real.exp t := mul_nonneg h1 (Real.exp_pos t).le
  have hB : 0 ≤ (1 - m) * Real.exp (-t) := mul_nonneg h2 (Real.exp_pos (-t)).le
  unfold pairDen
  rcases lt_or_eq_of_le h1 with h1' | h1'
  · have := mul_pos h1' (Real.exp_pos t)
    linarith
  · have h2' : 0 < 1 - m := by linarith
    have := mul_pos h2' (Real.exp_pos (-t))
    linarith

private lemma pairSlope_zero (m : ℝ) : pairSlope m 0 = m := by
  unfold pairSlope pairDen
  rw [neg_zero, Real.exp_zero]
  rw [show (1 + m) * 1 + (1 - m) * 1 = (2 : ℝ) by ring]
  ring

private lemma pairSlope_abs_le_one {m t : ℝ} (hm : |m| ≤ 1) :
    |pairSlope m t| ≤ 1 := by
  obtain ⟨h1, h2⟩ := coef_nonneg_of_abs_le hm
  have hA : 0 ≤ (1 + m) * Real.exp t := mul_nonneg h1 (Real.exp_pos t).le
  have hB : 0 ≤ (1 - m) * Real.exp (-t) := mul_nonneg h2 (Real.exp_pos (-t)).le
  have hD := pairDen_pos_of_abs_le hm t
  have key : |(1 + m) * Real.exp t - (1 - m) * Real.exp (-t)|
      ≤ (1 + m) * Real.exp t + (1 - m) * Real.exp (-t) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  unfold pairSlope
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
  exact key

public theorem auxPathRespRatio : Parisi.auxPathRespRatioStatement := by
  unfold Parisi.auxPathRespRatioStatement
  intro m hm
  refine ⟨pairSlope_zero m, fun t => ?_⟩
  have hs := pairSlope_abs_le_one (t := t) hm
  have hs' := abs_le.mp hs
  have hsq : pairSlope m t ^ 2 ≤ 1 := by nlinarith [hs'.1, hs'.2]
  have hsq0 : 0 ≤ pairSlope m t ^ 2 := sq_nonneg _
  exact ⟨pairDen_pos_of_abs_le hm t, hs, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Parisi.AuxPath.Proofs
