module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

private lemma sqrt_one_sub_pos (x : ℝ) (hx : x ≤ 1/2) :
    0 < Real.sqrt (1 - x) := by
  apply Real.sqrt_pos.mpr
  linarith

private lemma numer_bounds (q r : ℝ) (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ Real.rpow (1 - r ^ 2) (q / 2) ∧ Real.rpow (1 - r ^ 2) (q / 2) ≤ 1 := by
  have hb0 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hb1 : 1 - r ^ 2 ≤ 1 := by nlinarith
  have hz : 0 ≤ q / 2 := by linarith
  exact ⟨Real.rpow_nonneg hb0 _, Real.rpow_le_one hb0 hb1 hz⟩

public theorem plSiteBound : Parisi.plSiteBoundStatement := by
  unfold Parisi.plSiteBoundStatement
  intro hroot q r hq hr0 hr1 hqr
  have hx0 : 0 ≤ q ^ 2 * r ^ 2 := by positivity
  have hpos : 0 < Real.sqrt (1 - q ^ 2 * r ^ 2) := sqrt_one_sub_pos _ hqr
  obtain ⟨hn0, hn1⟩ := numer_bounds q r hq hr0 hr1
  have hmom : Parisi.plMoment q r =
      Real.rpow (1 - r ^ 2) (q / 2) / Real.sqrt (1 - q ^ 2 * r ^ 2) := rfl
  rw [hmom]
  constructor
  · exact div_nonneg hn0 hpos.le
  · calc Real.rpow (1 - r ^ 2) (q / 2) / Real.sqrt (1 - q ^ 2 * r ^ 2)
        ≤ 1 / Real.sqrt (1 - q ^ 2 * r ^ 2) :=
          div_le_div_of_nonneg_right hn1 hpos.le
      _ ≤ Real.exp (q ^ 2 * r ^ 2) := hroot _ hx0 hqr

end Parisi.PinLikelihood.Proofs
