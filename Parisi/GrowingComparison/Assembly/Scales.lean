module
public import Parisi.GrowingComparison.Statements.Scales

public section
open Filter
namespace Parisi
open Spatial

theorem gcFloor_eq_exp (d : Dim) (m : ℕ) :
    gcFloor d m = Real.exp (Real.log d.val * (-(m : ℝ))) :=
  Real.rpow_def_of_pos (show 0 < (d.val : ℝ) from Nat.cast_pos.mpr d.property) _

theorem gcRank_of_exp (rank : gcRankExpStatement) : gcRankStatement := by
  intro d m b hx hm hb L spec
  have hρ : rho d L ≤ 2 * Real.exp (-(Real.log d.val)^6 / 2) :=
    spec.2.2.2.2.2.2.2.2.2.2.2
  have hn : 0 ≤ rho d L := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [gcFloor_eq_exp]
  exact (mul_le_mul hb hρ hn (Real.sqrt_nonneg _)).trans (rank _ _ hx hm)

theorem gcScales_of_threshold (threshold : gcThresholdStatement) (range : gcLogRangeStatement)
    (bounds : gcBudgetRangeStatement) (cost : gcPinCostStatement) (rank : gcRankStatement)
    (small : gcSmallExpStatement) : gcScalesStatement := by
  intro a U C ha hU hc hu
  refine (threshold a C ha).mono ?_
  intro d hd moment
  obtain ⟨dim, one, hroot, half, pins⟩ := range d _ hd.1 moment
  have hK := bounds d _ C moment.1 half hc hd.2
  have tiny := small _ _ hd.1 half
  rw [← gcFloor_eq_exp d (order a d)] at tiny
  exact ⟨dim, hK.1, hK.2, one, pins,
    fun b h => cost d _ b U C moment.1 hU hu hroot (pins b h),
    fun b h => rank d _ b hd.1 half (pins b h), tiny.1, tiny.2⟩

end Parisi
