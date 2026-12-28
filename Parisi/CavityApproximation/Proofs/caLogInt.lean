module
public import Parisi.CavityApproximation.Statements.Moments

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma abs_log_le_dominant (x : ℝ) (hx : 0 < x) :
    |Real.log x| ≤ 2 + x ^ 2 + (x⁻¹) ^ 2 := by
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have h2 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h2
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hi2 : 0 ≤ (x⁻¹) ^ 2 := sq_nonneg x⁻¹
  have h3 : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have h4 : x⁻¹ ≤ 1 + (x⁻¹) ^ 2 := by nlinarith [sq_nonneg (x⁻¹ - 1 / 2)]
  rw [abs_le]
  constructor <;> linarith

public theorem caLogInt : Parisi.caLogIntStatement := by
  intro X _ μ _ f K hb
  obtain ⟨hf, hpos, hsq, hinv⟩ := hb
  have hsq' : Integrable (fun y => f y ^ 2) μ := hsq.1
  have hinv' : Integrable (fun y => (f y)⁻¹ ^ 2) μ := hinv.1
  have hdom : Integrable (fun y => (2 : ℝ) + f y ^ 2 + (f y)⁻¹ ^ 2) μ :=
    ((integrable_const (2 : ℝ)).add hsq').add hinv'
  refine Integrable.mono' hdom (hf.log.aestronglyMeasurable) ?_
  refine ae_of_all μ (fun y => ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_le_dominant (f y) (hpos y)

end Parisi.CavityApproximation.Proofs
