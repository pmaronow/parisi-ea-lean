module
public import Parisi.GrowingComparison.Statements.Scales
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Parisi.GrowingComparison.Proofs

private theorem rpow_le_sqrt_of_one_le {x a : ℝ} (hx : 1 ≤ x) (ha : a ≤ 1 / 2) :
    Real.rpow x a ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx ha

private theorem sqrt_le_half_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : Real.sqrt x ≤ x / 2 :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private theorem one_le_sqrt_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  have h := Real.sqrt_le_sqrt hx
  rwa [Real.sqrt_one] at h

public theorem gcLogRange : Parisi.gcLogRangeStatement := by
  unfold Parisi.gcLogRangeStatement Parisi.Spatial.momentRange
  intro d m hlog hmom
  have hpos : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr d.pos
  have hlogle : Real.log (d.val : ℝ) ≤ (d.val : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
  have hx1 : (1 : ℝ) ≤ Real.log (d.val : ℝ) := by linarith
  have hm : (m : ℝ) ≤ Real.rpow (Real.log (d.val : ℝ)) (1 / 6 : ℝ) := hmom.2
  have hm_sqrt : (m : ℝ) ≤ Real.sqrt (Real.log (d.val : ℝ)) :=
    hm.trans (rpow_le_sqrt_of_one_le hx1 (by norm_num))
  refine ⟨by linarith, one_le_sqrt_of_one_le hx1, hm_sqrt, ?_, ?_⟩
  · exact hm_sqrt.trans (sqrt_le_half_of_ge_32 hlog)
  · intro b hb
    exact hb.trans (rpow_le_sqrt_of_one_le hx1 (by norm_num))

end Parisi.GrowingComparison.Proofs
