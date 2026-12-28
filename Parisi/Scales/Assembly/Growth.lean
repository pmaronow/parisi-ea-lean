module

public import Parisi.Scales.Statements.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean

public section
open Filter Topology
namespace Parisi

theorem scalesFirstSide : scalesFirstSideStatement := by
  intro a
  refine ⟨fun ⟨L, hL⟩ => ?_⟩
  have h : (3 : ℝ) ≤ scale 1 a :=
    le_trans (by exact_mod_cast L.property) hL
  change (3 : ℝ) ≤ Real.exp (a * ((Real.log ((1 : ℕ) : ℝ)) ^ (21 / 20 : ℝ))) at h
  rw [Nat.cast_one, Real.log_one, Real.zero_rpow (by norm_num : (21 / 20 : ℝ) ≠ 0),
    mul_zero, Real.exp_zero] at h
  norm_num at h

theorem scalesProduct : scalesProductStatement := by
  intro d a b
  unfold scale
  rw [add_mul, Real.exp_add]

theorem scalesPower : scalesPowerStatement := by
  intro d a
  unfold scale
  rw [← Real.exp_nat_mul, ← mul_assoc, mul_comm (d.val : ℝ) a]

theorem scalesLogTop : scalesLogTopStatement :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)

theorem scalesTop_of_logTop (h : scalesLogTopStatement) : scalesTopStatement := by
  intro a ha
  have hp := tendsto_rpow_atTop (show (0 : ℝ) < 21 / 20 by norm_num)
  exact Real.tendsto_exp_atTop.comp ((hp.comp h).const_mul_atTop ha)

theorem scalesLogBound_of_drift (hlog : scalesLogTopStatement)
    (heq : scalesLogRatioStatement) (hdrift : scalesDriftStatement) :
    scalesLogBoundStatement := by
  intro a ha C
  unfold scalesLogTopStatement at hlog
  filter_upwards [hlog.eventually_gt_atTop 0, hlog.eventually (hdrift a ha C)] with d hd hb
  exact (heq d a C hd).trans_le hb

theorem scalesRatio_of_logBound (hlog : scalesLogTopStatement)
    (hbound : scalesLogBoundStatement) : scalesRatioStatement := by
  intro a ha C
  have hbot : Tendsto (fun d : Dim => Real.log (Real.rpow d.val C / scale d a))
      atTop atBot :=
    tendsto_atBot_mono' atTop (hbound a ha C) (tendsto_neg_atTop_atBot.comp hlog)
  refine (Real.tendsto_exp_atBot.comp hbot).congr fun d => Real.exp_log ?_
  exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) C) (Real.exp_pos _)

theorem scalesGrowth_of_comparison (heq : scalesLogRatioStatement)
    (hdrift : scalesDriftStatement) : scalesGrowthStatement :=
  ⟨scalesProduct, scalesTop_of_logTop scalesLogTop,
    scalesRatio_of_logBound scalesLogTop (scalesLogBound_of_drift scalesLogTop heq hdrift)⟩

end Parisi
