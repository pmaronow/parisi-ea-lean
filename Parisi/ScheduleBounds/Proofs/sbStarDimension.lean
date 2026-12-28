module
public import Parisi.ScheduleBounds.Statements.Schedule

namespace Parisi.ScheduleBounds.Proofs

private theorem sb_rpow_nine_twentieths_le_self (x : ℝ) (hx : 1 ≤ x) :
    Real.rpow x (9/20 : ℝ) ≤ x := by
  have h1 : x ^ (9/20 : ℝ) ≤ x ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [Real.rpow_one] at h1
  exact h1

public theorem sbStarDimension : Parisi.sbStarDimensionStatement := by
  intro d k b hlog hkb hb
  have hx : (1 : ℝ) ≤ Real.log (d.val : ℝ) := hlog
  have hpos : (0 : ℝ) < (d.val : ℝ) := by
    exact_mod_cast PNat.pos d
  have hsub : Real.log (d.val : ℝ) ≤ (d.val : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have hkR : (k : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast hkb
  have hbR : (b : ℝ) ≤ Real.log (d.val : ℝ) :=
    le_trans hb (sb_rpow_nine_twentieths_le_self _ hx)
  have hlt : (k : ℝ) < (d.val : ℝ) := by
    linarith
  exact_mod_cast hlt

end Parisi.ScheduleBounds.Proofs
