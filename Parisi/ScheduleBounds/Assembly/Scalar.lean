module
public import Parisi.ScheduleBounds.Statements.Scalar
public import Parisi.ScheduleBounds.Statements.Iteration
public import Parisi.ScheduleBounds.Statements.Schedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith

public section
namespace Parisi
open Spatial Filter Topology

theorem sbRecurrence_of_iteration (iteration : sbIterationStatement)
    (remainder : sbRemainderStatement) : sbRecurrenceStatement := by
  intro d D p m hd hD hm hr g' f hg hf hstep
  have hd' : 2 ≤ (d.val : ℝ) := by exact_mod_cast hd
  have h0 : 0 ≤ (d.val : ℝ) := Nat.cast_nonneg _
  have hK := add_nonneg (mul_nonneg (show 0 ≤ budget d D m from Real.rpow_nonneg h0 _) hg)
    (Real.rpow_nonneg h0 (D - (m:ℝ)/2))
  have h := iteration _ _ p f hK (Real.rpow_nonneg h0 _) hr hf hstep
  rw [mul_add, add_assoc, ← mul_assoc] at h
  exact h.trans (add_le_add le_rfl (remainder _ D p m hd' hD hm))

theorem sbSmallExponent_of_growth (growth : sbGrowthStatement) : sbSmallExponentStatement := by
  intro a D ha hD
  filter_upwards [(growth a ha).2.eventually_ge_atTop (4*D)] with d hd
  have hm : 0 < (order a d : ℝ) := by linarith
  exact (div_le_iff₀ hm).mpr (by linarith)

theorem sbEtaLimit_of_upper (dims : sbDimLimitStatement) (small : sbSmallExponentStatement) (upper : sbEtaUpperStatement) :
    sbEtaLimitStatement := by
  intro a D ha hD
  have hcube : Tendsto (fun t : ℝ => Real.log t ^ 3 / t ^ (1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (show (0:ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero
  have hb := (small a D ha hD).mono fun d hd => upper d D (order a d) hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcube.comp dims)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem sbSmallFactors_of_limit (dims : sbDimLimitStatement) (small : sbSmallExponentStatement)
    (ratio : sbRatioUpperStatement) (limit : sbEtaLimitStatement) : sbSmallFactorsStatement := by
  intro a D ha hD
  have hinv := (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/4 by norm_num)).comp dims
  have hq : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [small a D ha hD, (limit a D ha hD).eventually (gt_mem_nhds hq),
    hinv.eventually (gt_mem_nhds hq)] with d hsmall heta hinv'
  obtain ⟨heq, hle⟩ := ratio d D (order a d) hsmall
  change budget d D (order a d) * eta d < 1/4 at heta
  have hr : Real.rpow d.val (-1+D/order a d) < 1/4 := hle.trans_lt hinv'
  refine ⟨by linarith only [hr], ?_⟩
  rw [mul_add, heq]
  linarith only [hr, heta]

theorem sbFinalRate_of_ceiling (ceiling : sbCeilingScaleStatement) (cancel : sbScaleCancelStatement) :
    sbFinalRateStatement := by
  intro scales a D ha _hD
  have ht := (scales.2 1 one_pos).2.1 D
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually_ge_atTop 2,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with d hd hratio
  have hv : 0 < scale d 1 := Real.exp_pos _
  change Real.rpow d.val D / scale d 1 < 1/2 at hratio
  have hpoly := (div_lt_iff₀ hv).mp hratio
  have hscale := ceiling a d ha hd
  rw [← scales.1 d a 1] at hscale
  exact cancel d.val D _ _ _ (Nat.cast_pos.mpr d.property) (Real.exp_pos _) hv
    (by linarith only [hpoly]) hscale

theorem sbAbsorb : sbAbsorbStatement := by
  intro w b E hw hb h
  linarith only [h, mul_le_mul_of_nonneg_right hb hw]

theorem sbScalar_of_bounds (recurrence : sbRecurrenceStatement) (factors : sbSmallFactorsStatement)
    (rate : sbFinalRateStatement) (absorb : sbAbsorbStatement) : sbScalarStatement := by
  intro scales a D ha hD
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually_ge_atTop 2,
    factors a D ha hD, rate scales a D ha hD] with d hd hf hr
  refine ⟨recurrence d D (rounds a d) (order a d) hd hD rfl hf.1, ?_⟩
  intro x hx h
  exact (absorb x _ _ hx hf.2 h).trans hr

end Parisi
