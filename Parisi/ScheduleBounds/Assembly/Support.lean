module
public import Parisi.ScheduleBounds.Statements.Support
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial

theorem sbFourLeExpTwo : sbFourLeExpTwoStatement := by
  unfold sbFourLeExpTwoStatement
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have h₁ := Real.add_one_le_exp 1
    norm_num at h₁
    exact h₁
  have h' := mul_le_mul h h (by norm_num) (Real.exp_nonneg _)
  rw [← Real.exp_add] at h'
  norm_num at h'
  exact h'

theorem sbRadiusTrajectory_of_step (four : sbFourLeExpTwoStatement)
    (step : sbRadiusStepStatement) : sbRadiusTrajectoryStatement := by
  intro c m j
  induction j with
  | zero => simp [radiusAt]
  | succ j ih =>
    rw [radiusAt]
    obtain ⟨lo, hi⟩ := step four c m _ ih.1
    refine ⟨lo, hi.trans ?_⟩
    let u := (c : ℝ) * (m : ℝ)^2 + 2
    rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add ((j : ℝ) * u) u, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih.2 (Real.exp_nonneg _)

theorem sbSupport_of_trajectory (four : sbFourLeExpTwoStatement) (traj : sbRadiusTrajectoryStatement)
    (logRadius : sbLogFromRadiusStatement) (cost : sbLogCostStatement)
    (counts : sbCountStatement) : sbSupportStatement := by
  intro A c m j hA hm hj
  obtain ⟨lo, hi⟩ := counts A c m j hA hm hj
  obtain ⟨rlo, rhi⟩ := traj c m j
  exact ⟨lo, hi, (logRadius four _ _ rlo rhi).trans (cost A c m j hA hm hj)⟩

theorem sbStages_of_support (support : sbSupportStatement)
    (liftRegime : sbRegimeLiftStatement) : sbStagesStatement := by
  intro d A c m b p hA hc hm hp hsize hb j hj
  obtain ⟨hn, hcap, hlog⟩ := support A c m j hc (by omega) (hj.trans hp)
  exact ⟨hcap, liftRegime d A m b _ _ hA hm hsize hb hn hcap hlog⟩

end Parisi
