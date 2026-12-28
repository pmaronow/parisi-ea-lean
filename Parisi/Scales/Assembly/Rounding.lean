module

public import Parisi.Scales.Statements.Rounding
import Mathlib.Tactic.Linarith

public section
open Filter Topology
namespace Parisi

theorem scalesLinear_of_ratio (h : scalesRatioStatement)
    (htransfer : scalesLinearTransferStatement) : scalesLinearStatement := by
  apply htransfer (fun d => scale d 1) (fun _ => Real.exp_pos _)
  have hr := h 1 zero_lt_one 1
  change Tendsto (fun d : Dim => (d.val : ℝ) ^ (1 : ℝ) / scale d 1) atTop (𝓝 0) at hr
  simpa only [Real.rpow_one] using hr

theorem scalesAddition : scalesAdditionStatement := by
  intro x y hx hy
  have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ x by linarith)
  linarith

theorem scalesRounding_of_linear (hmul : scalesProductStatement) (htop : scalesTopStatement)
    (hlinear : scalesLinearStatement) (hadd : scalesAdditionStatement)
    (hceil : scalesCeilingStatement) : scalesRoundingStatement := by
  intro a ha
  filter_upwards [(htop a ha).eventually_ge_atTop 3, (htop 1 zero_lt_one).eventually_ge_atTop 3,
    hlinear] with d hx hy hd
  rw [← hmul d a 1]
  exact ⟨hx, hadd _ _ hx hy, hceil d.val _ _ hx hd⟩

theorem scalesRounding_of_growth (hg : scalesGrowthStatement)
    (htransfer : scalesLinearTransferStatement) (hceil : scalesCeilingStatement) :
    scalesRoundingStatement :=
  scalesRounding_of_linear hg.1 hg.2.1 (scalesLinear_of_ratio hg.2.2 htransfer)
    scalesAddition hceil

theorem scalesTailSides_of_rounding (h : scalesRoundingStatement) : scalesTailSidesStatement := by
  intro a ha
  filter_upwards [h a ha] with d hd
  refine ⟨⟨⟨3, le_rfl⟩, ?_⟩⟩
  change ((3 : ℕ) : ℝ) ≤ scale d a
  rw [Nat.cast_ofNat]
  exact hd.1

end Parisi
