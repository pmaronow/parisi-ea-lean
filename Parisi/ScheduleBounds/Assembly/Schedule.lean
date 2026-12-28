module
public import Parisi.ScheduleBounds.Statements.Schedule
public import Parisi.ScheduleBounds.Statements.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial Filter

theorem sbDimLimit : sbDimLimitStatement :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

theorem sbLogLimit_of_dim (dims : sbDimLimitStatement) : sbLogLimitStatement :=
  Real.tendsto_log_atTop.comp dims

theorem sbLogPowerLimit_of_log (logs : sbLogLimitStatement) : sbLogPowerLimitStatement :=
  fun _ hs => (tendsto_rpow_atTop hs).comp logs

theorem sbGrowth_of_logPower (powers : sbLogPowerLimitStatement) : sbGrowthStatement := by
  intro a ha
  have hp : Tendsto (rounds a) atTop atTop :=
    tendsto_nat_ceil_atTop.comp
      ((powers (1/20) (by norm_num)).const_mul_atTop (add_pos ha one_pos))
  refine ⟨hp, tendsto_natCast_atTop_iff.mpr ?_⟩
  exact tendsto_atTop_mono (fun d => show rounds a d ≤ order a d by unfold order; omega) hp

theorem sbOrderProfile_of_bounds (logs : sbLogLimitStatement) (powers : sbLogPowerLimitStatement)
    (growth : sbGrowthStatement) (upper : sbOrderUpperStatement) (power : sbOrderPowerStatement) :
    sbOrderProfileStatement := by
  intro a ha A hA
  have gap := powers (1/6 - 1/20) (by norm_num)
  filter_upwards [Tendsto.eventually_ge_atTop logs 1, (growth a ha).1.eventually_ge_atTop 1,
    gap.eventually_ge_atTop (2*a+6)] with d hx hp hgap
  have hu := upper a d ha hx
  refine ⟨⟨?_, hu.trans ?_⟩, power _ _ _ _ hx hu hA, hu⟩
  · unfold order
    omega
  · have hx' : 0 < Real.log d.val := lt_of_lt_of_le zero_lt_one hx
    refine (mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hx'.le (1/20))).trans ?_
    change (Real.log d.val) ^ (1/6 - 1/20:ℝ) * (Real.log d.val) ^ (1/20:ℝ) ≤
      (Real.log d.val) ^ (1/6:ℝ)
    rw [← Real.rpow_add hx', sub_add_cancel]

theorem sbStarProfile_of_bounds (logs : sbLogLimitStatement) (powers : sbLogPowerLimitStatement)
    (poly : sbStarPolynomialStatement) (pin : sbPinPowerStatement)
    (dim : sbStarDimensionStatement) : sbStarProfileStatement := by
  intro A C hA
  have big := (powers (1/20) (by norm_num)).eventually_ge_atTop (8 * (A : ℝ)^2 * C^8)
  filter_upwards [Tendsto.eventually_ge_atTop logs 1, big] with d hx hy
  intro m hm hu
  obtain ⟨lo, hi⟩ := poly A m hA hm
  have hb := (Nat.cast_le.mpr hi).trans (pin _ C A m hx hu hy)
  exact ⟨dim d _ _ hx lo hb, hi, hb⟩

theorem sbSchedule_of_profiles (orders : sbOrderProfileStatement) (stars : sbStarProfileStatement)
    (stages : sbStagesStatement) : sbScheduleStatement := by
  intro a ha c hc
  obtain ⟨N, hN⟩ := exists_nat_ge ((2*a+6)^20)
  let A := max (c+4) N
  have hcA : c+4 ≤ A := le_max_left _ _
  have hA : 1 ≤ A := by omega
  have hC : (2*a+6)^20 ≤ (A : ℝ) := hN.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨A, hA, ?_⟩
  filter_upwards [orders a ha A hC, stars A (2*a+6) hA] with d ho hs
  obtain ⟨hrange, hsize, hu⟩ := ho
  have hm : 4 ≤ order a d := hrange.1
  obtain ⟨hd, hb, hpin⟩ := hs (order a d) (by omega) hu
  have hp : rounds a d + 1 ≤ order a d := by unfold order; omega
  exact ⟨hrange, hd, hb, hpin, stages d A c _ _ _ hA hcA hm hp hsize hb⟩

end Parisi
